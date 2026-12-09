#!/usr/bin/env python3
"""
Bookself reader - the window that opens when you click a book on the shelf.

  * Drag over text to select it. It is copied automatically (Ctrl+V pastes it,
    and middle-click pastes it on X11), or press Ctrl+C.
  * Highlight text (Ctrl+H), or highlight and add a comment (Ctrl+M).
  * Right-click anywhere to drop a sticky note, or edit/delete an annotation.
  * Side panel: a searchable table of contents you can add to and edit, plus a
    list of all your comments.
  * Ctrl+F searches the whole document. Ctrl+S saves annotations and contents
    into the PDF. An untouched copy of the original is kept the first time you save.

Can also be run on its own:  python bookself_reader.py some.pdf
"""
from __future__ import annotations

import bisect
import getpass
import hashlib
import json
import os
import shutil
import sys
from collections import OrderedDict
from pathlib import Path

import fitz  # PyMuPDF
from PySide6.QtCore import QPointF, QRectF, Qt, QTimer, Signal
from PySide6.QtGui import (
    QAction,
    QClipboard,
    QColor,
    QGuiApplication,
    QImage,
    QKeySequence,
    QPainter,
    QPixmap,
)
from PySide6.QtWidgets import (
    QAbstractScrollArea,
    QApplication,
    QFileDialog,
    QHBoxLayout,
    QHeaderView,
    QInputDialog,
    QLabel,
    QLineEdit,
    QListWidget,
    QListWidgetItem,
    QMainWindow,
    QMenu,
    QMessageBox,
    QPushButton,
    QSpinBox,
    QSplitter,
    QTabWidget,
    QToolBar,
    QToolButton,
    QTreeWidget,
    QTreeWidgetItem,
    QVBoxLayout,
    QWidget,
)

CONFIG_DIR = Path.home() / ".config" / "bookself"
POSITIONS_PATH = CONFIG_DIR / "positions.json"
BACKUP_DIR = Path.home() / ".local" / "share" / "bookself" / "backups"

DESK = QColor("#2a2521")
SELECTION = QColor(66, 133, 244, 95)
MATCH = QColor(255, 150, 0, 110)
MATCH_CURRENT = QColor(255, 120, 0, 190)

GAP = 14
MARGIN = 24

HIGHLIGHT_COLORS = {
    "Yellow": (1.0, 0.88, 0.2),
    "Green": (0.45, 0.85, 0.4),
    "Blue": (0.45, 0.7, 1.0),
    "Pink": (1.0, 0.55, 0.75),
}
MARKUP_TYPES = ("Highlight", "Underline", "Squiggly", "StrikeOut")
ANNOT_TYPES = set(MARKUP_TYPES) | {"Text", "FreeText"}

try:
    AUTHOR = getpass.getuser()
except Exception:
    AUTHOR = "reader"


# --- small helpers -------------------------------------------------------------
def annot_rects(a) -> list:
    """Precise hit areas for an annotation (per-line quads for text markup)."""
    if a.type[1] in MARKUP_TYPES:
        v = a.vertices or []
        rects = []
        for i in range(0, len(v) - 3, 4):
            pts = [(q.x, q.y) if hasattr(q, "x") else (q[0], q[1]) for q in v[i:i + 4]]
            xs = [q[0] for q in pts]
            ys = [q[1] for q in pts]
            rects.append(fitz.Rect(min(xs), min(ys), max(xs), max(ys)))
        if rects:
            return rects
    return [fitz.Rect(a.rect)]


def normalize_toc(toc: list) -> list:
    """PDF outlines must start at level 1 and never skip a level going down."""
    out, prev = [], 0
    for lvl, title, page in toc:
        lvl = max(1, min(int(lvl), prev + 1))
        out.append([lvl, title, page])
        prev = lvl
    return out


def subtree_end(toc: list, idx: int) -> int:
    """Index just past entry idx and all of its children."""
    j = idx + 1
    while j < len(toc) and toc[j][0] > toc[idx][0]:
        j += 1
    return j


def load_positions() -> dict:
    try:
        return json.loads(POSITIONS_PATH.read_text())
    except (OSError, ValueError):
        return {}


def save_position(path: str, page: int):
    data = load_positions()
    data[path] = page
    try:
        CONFIG_DIR.mkdir(parents=True, exist_ok=True)
        POSITIONS_PATH.write_text(json.dumps(data))
    except OSError:
        pass


# --- the page view -------------------------------------------------------------
class PageView(QAbstractScrollArea):
    """Continuous-scroll PDF view with text selection, search and annotations."""

    page_changed = Signal(int)
    zoom_changed = Signal(float)
    annotations_changed = Signal(int)
    modified = Signal()
    copied = Signal(int)
    context_requested = Signal(object)
    edit_annot_requested = Signal(int, int)

    def __init__(self):
        super().__init__()
        self.setFocusPolicy(Qt.StrongFocus)
        self.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOn)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarAsNeeded)
        self.viewport().setCursor(Qt.IBeamCursor)

        self.doc: fitz.Document | None = None
        self.zoom = 1.0
        self.fit = True
        self.invert = False
        self.copy_on_select = True
        self.keep_breaks = False

        self.sizes: list[tuple[float, float]] = []
        self.tops: list[float] = []
        self.content_w = 0.0
        self.content_h = 0.0
        self._cur = -1

        self._cache: OrderedDict = OrderedDict()
        self._words: dict[int, list] = {}

        self.anchor: tuple[int, int] | None = None
        self.head: tuple[int, int] | None = None
        self._press: tuple[QPointF, tuple[int, int] | None] | None = None
        self._dragging = False
        self._last_pos = QPointF()
        self._auto = QTimer(self)
        self._auto.setInterval(30)
        self._auto.timeout.connect(self._autoscroll)

        self.matches: list[tuple[int, fitz.Rect]] = []
        self._match_pages: dict[int, list[tuple[int, fitz.Rect]]] = {}
        self.match_i = -1

        self.verticalScrollBar().valueChanged.connect(self._on_scroll)
        self.horizontalScrollBar().valueChanged.connect(lambda _v: self.viewport().update())

    # -- document and layout ------------------------------------------------------
    def set_document(self, doc: fitz.Document):
        self.doc = doc
        self._cache.clear()
        self._words.clear()
        self.clear_selection()
        self.clear_matches()
        self.sizes = [(p.rect.width, p.rect.height) for p in doc]
        self._cur = -1
        self.relayout()

    def relayout(self):
        z = self.zoom
        y = float(MARGIN)
        self.tops = []
        widest = 0.0
        for w, h in self.sizes:
            self.tops.append(y)
            y += h * z + GAP
            widest = max(widest, w * z)
        self.content_h = y - GAP + MARGIN
        self.content_w = widest + 2 * MARGIN
        vp = self.viewport()
        vsb, hsb = self.verticalScrollBar(), self.horizontalScrollBar()
        vsb.setRange(0, max(0, int(self.content_h - vp.height())))
        vsb.setPageStep(vp.height())
        vsb.setSingleStep(48)
        hsb.setRange(0, max(0, int(self.content_w - vp.width())))
        hsb.setPageStep(vp.width())
        hsb.setSingleStep(48)
        vp.update()

    def _fit_zoom(self) -> float:
        if not self.sizes:
            return self.zoom
        vw = self.viewport().width()
        if vw < 100:
            return self.zoom
        w = self.sizes[max(0, self.current_page())][0]
        return max(0.2, min(6.0, (vw - 2 * MARGIN) / max(w, 1)))

    def set_zoom(self, z: float, fit: bool = False):
        z = max(0.2, min(6.0, z))
        page, frac = 0, 0.0
        if self.tops:
            page = self.current_page()
            h = self.sizes[page][1] * self.zoom
            frac = (self.verticalScrollBar().value() - self.tops[page]) / h if h else 0.0
        self.zoom, self.fit = z, fit
        self._cache.clear()
        self.relayout()
        if self.tops:
            self.verticalScrollBar().setValue(int(self.tops[page] + frac * self.sizes[page][1] * z))
        self.zoom_changed.emit(z)
        self.viewport().update()

    def fit_width(self):
        self.set_zoom(self._fit_zoom(), fit=True)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if self.fit and self.sizes:
            z = self._fit_zoom()
            if abs(z - self.zoom) > 0.001:
                self.set_zoom(z, fit=True)
                return
        self.relayout()

    def page_rect(self, pno: int) -> QRectF:
        w, h = self.sizes[pno]
        pw, ph = w * self.zoom, h * self.zoom
        cw = max(self.content_w, self.viewport().width())
        x = (cw - pw) / 2 - self.horizontalScrollBar().value()
        y = self.tops[pno] - self.verticalScrollBar().value()
        return QRectF(x, y, pw, ph)

    def current_page(self) -> int:
        if not self.tops:
            return 0
        y = self.verticalScrollBar().value() + self.viewport().height() * 0.3
        return max(0, min(len(self.tops) - 1, bisect.bisect_right(self.tops, y) - 1))

    def go_to_page(self, pno: int, y: float | None = None):
        if not self.tops:
            return
        pno = max(0, min(pno, len(self.tops) - 1))
        if y is None:
            target = self.tops[pno] - 10
        else:
            target = self.tops[pno] + y * self.zoom - self.viewport().height() * 0.25
        self.verticalScrollBar().setValue(int(target))
        self.viewport().update()

    def _on_scroll(self, _value):
        self.viewport().update()
        pg = self.current_page()
        if pg != self._cur:
            self._cur = pg
            self.page_changed.emit(pg)

    # -- rendering ------------------------------------------------------------------
    def _pixmap(self, pno: int) -> QPixmap:
        dpr = self.devicePixelRatioF()
        key = (pno, round(self.zoom * dpr, 3), self.invert)
        pm = self._cache.get(key)
        if pm is not None:
            self._cache.move_to_end(key)
            return pm
        s = self.zoom * dpr
        pix = self.doc[pno].get_pixmap(matrix=fitz.Matrix(s, s), alpha=False)
        img = QImage(pix.samples, pix.width, pix.height, pix.stride, QImage.Format_RGB888).copy()
        if self.invert:
            img.invertPixels()
        pm = QPixmap.fromImage(img)
        self._cache[key] = pm
        while len(self._cache) > 10:
            self._cache.popitem(last=False)
        return pm

    def _invalidate(self, pno: int):
        for k in [k for k in self._cache if k[0] == pno]:
            del self._cache[k]
        self.viewport().update()

    def paintEvent(self, _event):
        p = QPainter(self.viewport())
        p.fillRect(self.viewport().rect(), DESK)
        if not self.doc or not self.tops:
            return
        top = self.verticalScrollBar().value()
        bottom = top + self.viewport().height()
        pno = max(0, bisect.bisect_right(self.tops, top) - 1)
        z = self.zoom
        while pno < len(self.tops) and self.tops[pno] < bottom:
            r = self.page_rect(pno)
            p.fillRect(r.translated(3, 4), QColor(0, 0, 0, 90))
            pm = self._pixmap(pno)
            p.drawPixmap(r, pm, QRectF(pm.rect()))

            for rect in self.selection_line_rects(pno):
                p.fillRect(QRectF(r.x() + rect.x0 * z, r.y() + rect.y0 * z,
                                  rect.width * z, rect.height * z), SELECTION)
            for idx, rect in self._match_pages.get(pno, []):
                color = MATCH_CURRENT if idx == self.match_i else MATCH
                p.fillRect(QRectF(r.x() + rect.x0 * z, r.y() + rect.y0 * z,
                                  rect.width * z, rect.height * z), color)
            pno += 1

    # -- text and selection -----------------------------------------------------------
    def words(self, pno: int) -> list:
        w = self._words.get(pno)
        if w is None:
            try:
                w = self.doc[pno].get_text("words")
            except Exception:
                w = []
            self._words[pno] = w
        return w

    def _locate(self, pos: QPointF) -> tuple[int, fitz.Point]:
        docy = pos.y() + self.verticalScrollBar().value()
        pno = max(0, min(len(self.tops) - 1, bisect.bisect_right(self.tops, docy) - 1))
        r = self.page_rect(pno)
        return pno, fitz.Point((pos.x() - r.x()) / self.zoom, (pos.y() - r.y()) / self.zoom)

    def word_at(self, pos: QPointF) -> tuple[int, int] | None:
        if not self.tops:
            return None
        pno, pt = self._locate(pos)
        words = self.words(pno)
        best, best_d = None, float("inf")
        for i, w in enumerate(words):
            dx = max(w[0] - pt.x, 0, pt.x - w[2])
            dy = max(w[1] - pt.y, 0, pt.y - w[3])
            d = dx * dx + dy * dy * 4  # favour words on the same line
            if d < best_d:
                best, best_d = i, d
                if d == 0:
                    break
        return (pno, best) if best is not None else None

    def has_selection(self) -> bool:
        return self.anchor is not None and self.head is not None

    def clear_selection(self):
        self.anchor = self.head = None
        self._press = None
        self._dragging = False
        self.viewport().update()

    def _sel_range(self):
        if not self.has_selection():
            return None
        return sorted((self.anchor, self.head))

    def _selected_indices(self, pno: int) -> range:
        sel = self._sel_range()
        if not sel:
            return range(0)
        (p0, i0), (p1, i1) = sel
        if pno < p0 or pno > p1:
            return range(0)
        n = len(self.words(pno))
        start = i0 if pno == p0 else 0
        end = i1 if pno == p1 else n - 1
        return range(start, end + 1)

    def selection_line_rects(self, pno: int) -> list:
        words = self.words(pno)
        out, cur, key = [], None, None
        for i in self._selected_indices(pno):
            w = words[i]
            r = fitz.Rect(w[0], w[1], w[2], w[3])
            k = (w[5], w[6])
            if k == key and cur is not None:
                cur = cur | r
            else:
                if cur is not None:
                    out.append(cur)
                cur, key = r, k
        if cur is not None:
            out.append(cur)
        return out

    def selected_text(self) -> str:
        sel = self._sel_range()
        if not sel:
            return ""
        (p0, _), (p1, _) = sel
        parts, last = [], None
        for pno in range(p0, p1 + 1):
            words = self.words(pno)
            for i in self._selected_indices(pno):
                w = words[i]
                key = (pno, w[5], w[6])
                if last is None:
                    parts.append(w[4])
                elif key == last:
                    parts.append(" " + w[4])
                elif key[:2] == last[:2]:  # same paragraph, next line
                    parts.append(("\n" if self.keep_breaks else " ") + w[4])
                else:
                    parts.append("\n" + w[4])
                last = key
        return "".join(parts)

    def copy_selection(self) -> bool:
        text = self.selected_text()
        if not text:
            return False
        cb = QGuiApplication.clipboard()
        cb.setText(text)
        if cb.supportsSelection():
            cb.setText(text, QClipboard.Selection)
        self.copied.emit(len(text))
        return True

    def _selection_done(self):
        text = self.selected_text()
        if not text:
            return
        cb = QGuiApplication.clipboard()
        if cb.supportsSelection():
            cb.setText(text, QClipboard.Selection)  # middle-click paste
        if self.copy_on_select:
            cb.setText(text)
            self.copied.emit(len(text))

    # -- mouse and keyboard ------------------------------------------------------------
    def mousePressEvent(self, e):
        self.setFocus()
        if e.button() != Qt.LeftButton or not self.tops:
            return
        pos = e.position()
        hit = self.word_at(pos)
        if (e.modifiers() & Qt.ShiftModifier) and self.has_selection() and hit:
            self.head = hit
            self._dragging = True
            self._selection_done()
        else:
            self.anchor = self.head = None
            self._dragging = False
            self._press = (pos, hit)
        self.viewport().update()

    def mouseMoveEvent(self, e):
        if not (e.buttons() & Qt.LeftButton) or not self._press:
            return
        pos = e.position()
        start_pos, start_word = self._press
        if not self._dragging and (pos - start_pos).manhattanLength() > 4 and start_word:
            self._dragging = True
            self.anchor = start_word
        if self._dragging:
            self._last_pos = pos
            self._update_head(pos)
            outside = pos.y() < 0 or pos.y() > self.viewport().height()
            if outside and not self._auto.isActive():
                self._auto.start()
            elif not outside:
                self._auto.stop()

    def _update_head(self, pos):
        hit = self.word_at(pos)
        if hit and hit != self.head:
            self.head = hit
            self.viewport().update()

    def _autoscroll(self):
        y, vh = self._last_pos.y(), self.viewport().height()
        if 0 <= y <= vh:
            self._auto.stop()
            return
        dy = y / 3 if y < 0 else (y - vh) / 3
        vsb = self.verticalScrollBar()
        vsb.setValue(vsb.value() + int(dy))
        self._update_head(self._last_pos)

    def mouseReleaseEvent(self, e):
        self._auto.stop()
        if e.button() == Qt.LeftButton:
            if self._dragging and self.has_selection():
                self._selection_done()
            self._press = None
            self._dragging = False

    def mouseDoubleClickEvent(self, e):
        if e.button() != Qt.LeftButton or not self.tops:
            return
        pos = e.position()
        pno, pt = self._locate(pos)
        annot = self.annot_at(pno, pt)
        if annot:
            self.edit_annot_requested.emit(*annot)
            return
        hit = self.word_at(pos)
        if hit:
            self.anchor = self.head = hit
            self._press = None
            self._selection_done()
            self.viewport().update()

    def wheelEvent(self, e):
        if e.modifiers() & Qt.ControlModifier:
            steps = e.angleDelta().y() / 120
            self.set_zoom(self.zoom * (1.12 ** steps))
            e.accept()
        else:
            super().wheelEvent(e)

    def keyPressEvent(self, e):
        k = e.key()
        vs, hs = self.verticalScrollBar(), self.horizontalScrollBar()
        if k in (Qt.Key_PageDown, Qt.Key_Space):
            vs.setValue(vs.value() + vs.pageStep() - 40)
        elif k == Qt.Key_PageUp:
            vs.setValue(vs.value() - vs.pageStep() + 40)
        elif k == Qt.Key_Down:
            vs.setValue(vs.value() + 60)
        elif k == Qt.Key_Up:
            vs.setValue(vs.value() - 60)
        elif k == Qt.Key_Home:
            vs.setValue(0)
        elif k == Qt.Key_End:
            vs.setValue(vs.maximum())
        elif k == Qt.Key_Left:
            hs.setValue(hs.value() - 60)
        elif k == Qt.Key_Right:
            hs.setValue(hs.value() + 60)
        elif k == Qt.Key_Escape:
            self.clear_selection()
        else:
            super().keyPressEvent(e)

    def contextMenuEvent(self, e):
        if not self.tops:
            return
        pno, pt = self._locate(QPointF(e.pos()))
        self.context_requested.emit({
            "global_pos": e.globalPos(),
            "pno": pno,
            "pt": pt,
            "annot": self.annot_at(pno, pt),
            "has_selection": self.has_selection(),
        })

    # -- search ------------------------------------------------------------------------
    def clear_matches(self):
        self.matches, self._match_pages, self.match_i = [], {}, -1
        self.viewport().update()

    def find(self, text: str) -> int:
        self.clear_matches()
        if not text or not self.doc:
            return 0
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            for pno in range(len(self.sizes)):
                for r in self.doc[pno].search_for(text):
                    self.matches.append((pno, r))
                if len(self.matches) > 5000:
                    break
        finally:
            QApplication.restoreOverrideCursor()
        for i, (pno, r) in enumerate(self.matches):
            self._match_pages.setdefault(pno, []).append((i, r))
        if self.matches:
            self.goto_match(0)
        self.viewport().update()
        return len(self.matches)

    def goto_match(self, i: int):
        if not self.matches:
            return
        self.match_i = i % len(self.matches)
        pno, r = self.matches[self.match_i]
        self.go_to_page(pno, r.y0)

    # -- annotations ---------------------------------------------------------------------
    def annot_at(self, pno: int, pt: fitz.Point) -> tuple[int, int] | None:
        try:
            page = self.doc[pno]
            for a in (page.annots() or []):
                if a.type[1] in ANNOT_TYPES and any(r.contains(pt) for r in annot_rects(a)):
                    return pno, a.xref
        except Exception:
            pass
        return None

    def add_highlight(self, color: tuple, comment: str = "") -> bool:
        sel = self._sel_range()
        if not sel:
            return False
        (p0, _), (p1, _) = sel
        first = True
        for pno in range(p0, p1 + 1):
            rects = self.selection_line_rects(pno)
            if not rects:
                continue
            page = self.doc[pno]
            a = page.add_highlight_annot(quads=[r.quad for r in rects])
            a.set_colors(stroke=color)
            a.set_info(content=comment if first else "", title=AUTHOR)
            a.update()
            first = False
            self._invalidate(pno)
            self.annotations_changed.emit(pno)
        self.clear_selection()
        self.modified.emit()
        return True

    def add_note(self, pno: int, pt: fitz.Point, text: str):
        page = self.doc[pno]
        a = page.add_text_annot(pt, text)
        a.set_info(title=AUTHOR)
        a.update()
        self._invalidate(pno)
        self.annotations_changed.emit(pno)
        self.modified.emit()

    def annot_content(self, pno: int, xref: int) -> str:
        try:
            page = self.doc[pno]
            return page.load_annot(xref).info.get("content", "") or ""
        except Exception:
            return ""

    def set_annot_content(self, pno: int, xref: int, text: str):
        page = self.doc[pno]
        a = page.load_annot(xref)
        a.set_info(content=text)
        a.update()
        self._invalidate(pno)
        self.annotations_changed.emit(pno)
        self.modified.emit()

    def delete_annot(self, pno: int, xref: int):
        page = self.doc[pno]
        page.delete_annot(page.load_annot(xref))
        self._invalidate(pno)
        self.annotations_changed.emit(pno)
        self.modified.emit()


# --- the reader window ------------------------------------------------------------------
class ReaderWindow(QMainWindow):
    closed = Signal(str)

    def __init__(self, path: str, settings: dict | None = None):
        super().__init__()
        self.setAttribute(Qt.WA_DeleteOnClose)
        self.cfg = {"copy_on_select": True, "keep_breaks": False, "highlight_color": "Yellow",
                    "invert": False, "remember_page": True}
        self.cfg.update(settings or {})
        self.path = str(Path(path).resolve())
        self.name = Path(self.path).name
        self.password = ""
        self.dirty = False
        self.toc_dirty = False
        self.toc: list = []
        self._toc_items: dict[int, QTreeWidgetItem] = {}
        self.annots: dict[int, list] = {}
        self._scan_gen = 0
        self._scan_next = 0
        self.last_color = self.cfg["highlight_color"] if self.cfg["highlight_color"] in HIGHLIGHT_COLORS else "Yellow"

        self.doc = self._open_document(self.path)
        self.resize(1180, 860)

        self.view = PageView()
        self.view.copy_on_select = bool(self.cfg["copy_on_select"])
        self.view.keep_breaks = bool(self.cfg["keep_breaks"])
        self.view.invert = bool(self.cfg["invert"])
        self.view.page_changed.connect(self._on_page_changed)
        self.view.zoom_changed.connect(self._on_zoom_changed)
        self.view.annotations_changed.connect(self._on_annots_changed)
        self.view.modified.connect(lambda: self._set_dirty(True))
        self.view.copied.connect(lambda n: self.statusBar().showMessage(f"Copied {n} characters", 3000))
        self.view.context_requested.connect(self._show_context_menu)
        self.view.edit_annot_requested.connect(self.edit_annotation)

        self._build_sidebar()
        self._build_find_bar()

        center = QWidget()
        col = QVBoxLayout(center)
        col.setContentsMargins(0, 0, 0, 0)
        col.setSpacing(0)
        col.addWidget(self.view, 1)
        col.addWidget(self.find_bar)

        self.splitter = QSplitter()
        self.splitter.addWidget(self.sidebar)
        self.splitter.addWidget(center)
        self.splitter.setStretchFactor(1, 1)
        self.splitter.setSizes([310, 870])
        self.splitter.setChildrenCollapsible(False)
        self.setCentralWidget(self.splitter)

        self._build_actions()
        self._apply_style()
        self._load_into_view()
        self._set_dirty(False)

        QTimer.singleShot(0, self._restore_position)

    # -- opening --------------------------------------------------------------------------
    def _open_document(self, path: str) -> fitz.Document:
        doc = fitz.open(path)
        while doc.needs_pass:
            pw, ok = QInputDialog.getText(self, "Password needed", f"Password for {Path(path).name}:",
                                          QLineEdit.Password)
            if not ok or not doc.authenticate(pw):
                if not ok:
                    raise RuntimeError("cancelled")
                QMessageBox.warning(self, "Wrong password", "That password didn't work.")
                continue
            self.password = pw
        return doc

    def _load_into_view(self):
        self.view.set_document(self.doc)
        self.toc = [[e[0], e[1], e[2]] for e in self.doc.get_toc(simple=True)]
        self.spin.blockSignals(True)
        self.spin.setRange(1, max(1, self.doc.page_count))
        self.spin.blockSignals(False)
        self.of_label.setText(f"of {self.doc.page_count}")
        self._rebuild_toc_tree()
        self._start_annot_scan()

    def _restore_position(self):
        page = load_positions().get(self.path, 0) if self.cfg["remember_page"] else 0
        self.view.fit_width()
        self.view.go_to_page(int(page))
        self._on_page_changed(self.view.current_page())
        self.view.setFocus()

    # -- UI construction --------------------------------------------------------------------
    def _build_sidebar(self):
        self.sidebar = QTabWidget()
        self.sidebar.setMinimumWidth(220)

        # Contents
        contents = QWidget()
        cl = QVBoxLayout(contents)
        cl.setContentsMargins(8, 8, 8, 8)
        self.toc_filter = QLineEdit(placeholderText="Search contents")
        self.toc_filter.setClearButtonEnabled(True)
        self.toc_filter.textChanged.connect(self._rebuild_toc_tree)
        self.toc_tree = QTreeWidget()
        self.toc_tree.setColumnCount(2)
        self.toc_tree.setHeaderHidden(True)
        self.toc_tree.setIndentation(14)
        self.toc_tree.header().setStretchLastSection(False)
        self.toc_tree.header().setSectionResizeMode(0, QHeaderView.Stretch)
        self.toc_tree.header().setSectionResizeMode(1, QHeaderView.ResizeToContents)
        self.toc_tree.itemClicked.connect(self._toc_clicked)
        self.toc_tree.itemActivated.connect(self._toc_clicked)
        self.toc_tree.setContextMenuPolicy(Qt.CustomContextMenu)
        self.toc_tree.customContextMenuRequested.connect(self._toc_menu)
        self.toc_empty = QLabel("This PDF has no contents yet.\nScroll to a page and add the first entry.")
        self.toc_empty.setWordWrap(True)
        self.toc_empty.setAlignment(Qt.AlignCenter)
        self.add_toc_btn = QPushButton("Add entry for this page")
        self.add_toc_btn.clicked.connect(lambda: self.add_toc_entry())
        cl.addWidget(self.toc_filter)
        cl.addWidget(self.toc_tree, 1)
        cl.addWidget(self.toc_empty, 1)
        cl.addWidget(self.add_toc_btn)
        self.sidebar.addTab(contents, "Contents")

        # Comments
        comments = QWidget()
        ml = QVBoxLayout(comments)
        ml.setContentsMargins(8, 8, 8, 8)
        self.comment_list = QListWidget()
        self.comment_list.setWordWrap(True)
        self.comment_list.setTextElideMode(Qt.ElideRight)
        self.comment_list.itemClicked.connect(self._comment_clicked)
        self.comment_list.setContextMenuPolicy(Qt.CustomContextMenu)
        self.comment_list.customContextMenuRequested.connect(self._comment_menu)
        self.comment_empty = QLabel("No highlights or notes yet.\nSelect text and press Ctrl+H or Ctrl+M.")
        self.comment_empty.setWordWrap(True)
        self.comment_empty.setAlignment(Qt.AlignCenter)
        ml.addWidget(self.comment_list, 1)
        ml.addWidget(self.comment_empty, 1)
        self.sidebar.addTab(comments, "Comments")

    def _build_find_bar(self):
        self.find_bar = QWidget()
        h = QHBoxLayout(self.find_bar)
        h.setContentsMargins(10, 6, 10, 6)
        self.find_edit = QLineEdit(placeholderText="Find in document")
        self.find_edit.returnPressed.connect(self._find_enter)
        self.find_count = QLabel("")
        prev_b, next_b, close_b = QPushButton("Previous"), QPushButton("Next"), QPushButton("Close")
        prev_b.clicked.connect(lambda: self._find_step(-1))
        next_b.clicked.connect(lambda: self._find_step(1))
        close_b.clicked.connect(self.hide_find)
        h.addWidget(self.find_edit, 1)
        h.addWidget(self.find_count)
        h.addWidget(prev_b)
        h.addWidget(next_b)
        h.addWidget(close_b)
        self.find_bar.hide()
        self._find_text = ""

    def _act(self, text, slot, shortcut=None, checkable=False, checked=False) -> QAction:
        a = QAction(text, self)
        if shortcut:
            a.setShortcut(shortcut)
        if checkable:
            a.setCheckable(True)
            a.setChecked(checked)
            a.toggled.connect(slot)
        else:
            a.triggered.connect(lambda _c=False: slot())
        return a

    def _build_actions(self):
        save = self._act("Save", self.save, QKeySequence.Save)
        save_copy = self._act("Save a copy…", self.save_copy, "Ctrl+Shift+S")
        close = self._act("Close", self.close, "Ctrl+W")
        copy = self._act("Copy", self.copy, QKeySequence.Copy)
        hl = self._act("Highlight", lambda: self.highlight(self.last_color), "Ctrl+H")
        cm = self._act("Highlight with comment…", lambda: self.highlight(self.last_color, True), "Ctrl+M")
        toc_add = self._act("Add contents entry for this page", lambda: self.add_toc_entry(), "Ctrl+T")
        find = self._act("Find…", self.show_find, QKeySequence.Find)
        find_next = self._act("Find next", lambda: self._find_step(1), "F3")
        find_prev = self._act("Find previous", lambda: self._find_step(-1), "Shift+F3")
        side = self._act("Contents panel", self._toggle_sidebar, "Ctrl+B", checkable=True, checked=True)
        zin = self._act("Zoom in", lambda: self.view.set_zoom(self.view.zoom * 1.15), QKeySequence.ZoomIn)
        zout = self._act("Zoom out", lambda: self.view.set_zoom(self.view.zoom / 1.15), QKeySequence.ZoomOut)
        fitw = self._act("Fit width", self.view.fit_width, "Ctrl+0")
        inv = self._act("Invert colors", self._set_invert, "Ctrl+I", checkable=True,
                    checked=bool(self.cfg["invert"]))
        cos = self._act("Copy text when selected", self._set_copy_on_select, checkable=True,
                    checked=bool(self.cfg["copy_on_select"]))
        brk = self._act("Keep line breaks when copying", self._set_keep_breaks, checkable=True,
                    checked=bool(self.cfg["keep_breaks"]))
        goto = self._act("Go to page…", lambda: self.spin.setFocus() or self.spin.selectAll(), "Ctrl+G")

        mb = self.menuBar()
        m = mb.addMenu("File")
        for a in (save, save_copy, close):
            m.addAction(a)
        m = mb.addMenu("Edit")
        for a in (copy, hl, cm, toc_add, find, find_next, find_prev):
            m.addAction(a)
        m = mb.addMenu("View")
        for a in (side, zin, zout, fitw, goto, inv, cos, brk):
            m.addAction(a)

        tb = QToolBar("Main")
        tb.setMovable(False)
        self.addToolBar(tb)
        tb.addAction(side)
        tb.addSeparator()
        self.spin = QSpinBox()
        self.spin.setKeyboardTracking(False)
        self.spin.valueChanged.connect(lambda v: self.view.go_to_page(v - 1))
        self.of_label = QLabel("of 1")
        tb.addWidget(self.spin)
        tb.addWidget(self.of_label)
        tb.addSeparator()
        tb.addAction(zout)
        self.zoom_label = QLabel("100%")
        self.zoom_label.setMinimumWidth(48)
        self.zoom_label.setAlignment(Qt.AlignCenter)
        tb.addWidget(self.zoom_label)
        tb.addAction(zin)
        tb.addAction(fitw)
        tb.addSeparator()
        tb.addAction(copy)

        self.hl_btn = QToolButton()
        self.hl_btn.setText("Highlight")
        self.hl_btn.setPopupMode(QToolButton.MenuButtonPopup)
        menu = QMenu(self.hl_btn)
        for name in HIGHLIGHT_COLORS:
            menu.addAction(name, lambda _c=False, n=name: self.highlight(n))
        self.hl_btn.setMenu(menu)
        self.hl_btn.clicked.connect(lambda: self.highlight(self.last_color))
        tb.addWidget(self.hl_btn)
        tb.addAction(cm)
        tb.addSeparator()
        tb.addAction(find)
        tb.addAction(save)

        self.statusBar().showMessage(f"{self.name}", 4000)

    def _apply_style(self):
        self.setStyleSheet("""
            QMainWindow, QSplitter, QTabWidget::pane { background: #211d1a; }
            QWidget { color: #efe6d4; }
            QMenuBar, QToolBar, QStatusBar { background: #2a2521; border: none; }
            QMenuBar::item:selected, QMenu::item:selected { background: #4a4038; }
            QMenu { background: #2a2521; border: 1px solid #4a4038; }
            QToolBar { spacing: 6px; padding: 4px; }
            QToolButton, QPushButton, QLineEdit, QSpinBox {
                background: #2d2824; border: 1px solid #4a4038; border-radius: 4px; padding: 4px 9px; }
            QToolButton:hover, QPushButton:hover { border-color: #8a7358; }
            QToolButton:checked { background: #4a4038; }
            QLabel { color: #b9ad98; }
            QTabBar::tab { background: #2a2521; padding: 7px 14px; border: none; color: #b9ad98; }
            QTabBar::tab:selected { background: #211d1a; color: #efe6d4; }
            QTreeWidget, QListWidget { background: #1a1714; border: 1px solid #3a322b; border-radius: 4px; }
            QTreeWidget::item, QListWidget::item { padding: 4px 2px; }
            QTreeWidget::item:selected, QListWidget::item:selected { background: #4a4038; color: #efe6d4; }
            QScrollBar:vertical { background: #211d1a; width: 12px; }
            QScrollBar::handle:vertical { background: #4a4038; border-radius: 5px; min-height: 30px; }
            QScrollBar:horizontal { background: #211d1a; height: 12px; }
            QScrollBar::handle:horizontal { background: #4a4038; border-radius: 5px; min-width: 30px; }
            QScrollBar::add-line, QScrollBar::sub-line { height: 0; width: 0; }
        """)

    # -- small view slots ---------------------------------------------------------------------
    def _toggle_sidebar(self, on: bool):
        self.sidebar.setVisible(on)

    def _set_invert(self, on: bool):
        self.view.invert = on
        self.view._cache.clear()
        self.view.viewport().update()

    def _set_copy_on_select(self, on: bool):
        self.view.copy_on_select = on

    def _set_keep_breaks(self, on: bool):
        self.view.keep_breaks = on

    def _on_zoom_changed(self, z: float):
        self.zoom_label.setText(f"{int(round(z * 100))}%")

    def _on_page_changed(self, pno: int):
        self.spin.blockSignals(True)
        self.spin.setValue(pno + 1)
        self.spin.blockSignals(False)
        self._sync_toc(pno)

    def _set_dirty(self, dirty: bool):
        self.dirty = dirty
        self.setWindowTitle(f"{'* ' if dirty else ''}{self.name} - Bookself")

    # -- copying and annotating ------------------------------------------------------------------
    def copy(self):
        if not self.view.copy_selection():
            self.statusBar().showMessage("Select some text first", 3000)

    def highlight(self, color_name: str, with_comment: bool = False):
        if not self.view.has_selection():
            self.statusBar().showMessage("Select some text first", 3000)
            return
        comment = ""
        if with_comment:
            text, ok = QInputDialog.getMultiLineText(self, "Comment", "Your comment:")
            if not ok:
                return
            comment = text.strip()
        self.last_color = color_name
        if not self.view.add_highlight(HIGHLIGHT_COLORS[color_name], comment):
            self.statusBar().showMessage("No selectable text there (scanned page?)", 4000)

    def edit_annotation(self, pno: int, xref: int):
        current = self.view.annot_content(pno, xref)
        text, ok = QInputDialog.getMultiLineText(self, "Comment", "Your comment:", current)
        if ok:
            self.view.set_annot_content(pno, xref, text.strip())

    def _show_context_menu(self, info: dict):
        menu = QMenu(self)
        pno, pt = info["pno"], info["pt"]
        if info["has_selection"]:
            menu.addAction("Copy", self.copy)
            sub = menu.addMenu("Highlight")
            for name in HIGHLIGHT_COLORS:
                sub.addAction(name, lambda _c=False, n=name: self.highlight(n))
            menu.addAction("Highlight with comment…", lambda: self.highlight(self.last_color, True))
            menu.addAction("Use as contents entry…", lambda: self.add_toc_entry(from_selection=True))
            menu.addSeparator()
        if info["annot"]:
            ap, ax = info["annot"]
            menu.addAction("Edit comment…", lambda: self.edit_annotation(ap, ax))
            menu.addAction("Delete annotation", lambda: self.view.delete_annot(ap, ax))
            menu.addSeparator()
        menu.addAction("Add note here…", lambda: self._add_note(pno, pt))
        menu.addAction(f"Add contents entry for page {self.view.current_page() + 1}…",
                       lambda: self.add_toc_entry())
        menu.exec(info["global_pos"])

    def _add_note(self, pno: int, pt):
        text, ok = QInputDialog.getMultiLineText(self, "Note", "Your note:")
        if ok and text.strip():
            self.view.add_note(pno, pt, text.strip())

    # -- find ------------------------------------------------------------------------------------
    def show_find(self):
        self.find_bar.show()
        self.find_edit.setFocus()
        self.find_edit.selectAll()

    def hide_find(self):
        self.find_bar.hide()
        self.view.clear_matches()
        self.find_count.setText("")
        self._find_text = ""
        self.view.setFocus()

    def _find_enter(self):
        text = self.find_edit.text()
        if text != self._find_text:
            self._find_text = text
            n = self.view.find(text)
            self.find_count.setText(f"1 of {n}" if n else "No matches")
        else:
            self._find_step(1)

    def _find_step(self, delta: int):
        if not self._find_text:
            if self.find_bar.isVisible():
                self._find_enter()
            else:
                self.show_find()
            return
        if self.view.matches:
            self.view.goto_match(self.view.match_i + delta)
            self.find_count.setText(f"{self.view.match_i + 1} of {len(self.view.matches)}")

    # -- contents (table of contents) -----------------------------------------------------------------
    def _rebuild_toc_tree(self, *_):
        needle = self.toc_filter.text().strip().casefold()
        self.toc_tree.clear()
        self._toc_items = {}

        keep = set(range(len(self.toc)))
        matched = set(keep)
        if needle:
            matched = {i for i, e in enumerate(self.toc) if needle in str(e[1]).casefold()}
            keep = set(matched)
            for i in matched:
                lvl, j = self.toc[i][0], i - 1
                while j >= 0 and lvl > 1:
                    if self.toc[j][0] < lvl:
                        keep.add(j)
                        lvl = self.toc[j][0]
                    j -= 1

        stack: list[tuple[int, QTreeWidgetItem]] = []
        for i, (lvl, title, page) in enumerate(self.toc):
            if i not in keep:
                continue
            item = QTreeWidgetItem([str(title), str(page) if page >= 1 else ""])
            item.setData(0, Qt.UserRole, i)
            item.setTextAlignment(1, Qt.AlignRight | Qt.AlignVCenter)
            item.setToolTip(0, str(title))
            if needle and i not in matched:
                item.setForeground(0, QColor("#7d7468"))
            while stack and stack[-1][0] >= lvl:
                stack.pop()
            if stack:
                stack[-1][1].addChild(item)
            else:
                self.toc_tree.addTopLevelItem(item)
            stack.append((lvl, item))
            self._toc_items[i] = item

        if needle:
            self.toc_tree.expandAll()
        else:
            self.toc_tree.expandToDepth(0)

        has = bool(self.toc)
        self.toc_tree.setVisible(has)
        self.toc_empty.setVisible(not has)
        self.toc_filter.setEnabled(has)
        if has and not needle and self.view.tops:
            self._sync_toc(self.view.current_page())

    def _sync_toc(self, pno: int):
        cur, best = pno + 1, -1
        for i, (_l, _t, pg) in enumerate(self.toc):
            if 1 <= pg <= cur:
                best = i
        item = self._toc_items.get(best)
        if item:
            self.toc_tree.blockSignals(True)
            self.toc_tree.setCurrentItem(item)
            self.toc_tree.blockSignals(False)
            self.toc_tree.scrollToItem(item)

    def _toc_clicked(self, item: QTreeWidgetItem, _col=0):
        idx = item.data(0, Qt.UserRole)
        page = self.toc[idx][2]
        if page >= 1:
            self.view.go_to_page(page - 1)
            self.view.setFocus()

    def _toc_modified(self, select_idx: int | None = None):
        self.toc = normalize_toc(self.toc)
        self.toc_dirty = True
        self._set_dirty(True)
        self._rebuild_toc_tree()
        item = self._toc_items.get(select_idx) if select_idx is not None else None
        if item:
            self.toc_tree.setCurrentItem(item)

    def add_toc_entry(self, parent: int | None = None, from_selection: bool = False):
        page = self.view.current_page() + 1
        default = ""
        if from_selection:
            default = " ".join(self.view.selected_text().split())[:120]
        title, ok = QInputDialog.getText(self, "Add contents entry",
                                         f"Title for page {page}:", QLineEdit.Normal, default)
        title = title.strip()
        if not ok or not title:
            return
        if parent is not None:
            lvl = self.toc[parent][0] + 1
            pos = subtree_end(self.toc, parent)
        else:
            k = -1
            for i, e in enumerate(self.toc):
                if 1 <= e[2] <= page:
                    k = i
            lvl = self.toc[k][0] if k >= 0 else 1
            pos = k + 1
        self.toc.insert(pos, [lvl, title, page])
        self.sidebar.setCurrentIndex(0)
        self.toc_filter.clear()
        self._toc_modified(pos)
        self.view.clear_selection()

    def _toc_menu(self, pos):
        item = self.toc_tree.itemAt(pos)
        menu = QMenu(self)
        if item:
            idx = item.data(0, Qt.UserRole)
            menu.addAction("Rename…", lambda: self._toc_rename(idx))
            menu.addAction("Set to current page", lambda: self._toc_set_page(idx))
            menu.addAction("Add sub-entry for this page…", lambda: self.add_toc_entry(parent=idx))
            menu.addSeparator()
            menu.addAction("Indent", lambda: self._toc_shift(idx, 1))
            menu.addAction("Outdent", lambda: self._toc_shift(idx, -1))
            menu.addSeparator()
            menu.addAction("Delete entry", lambda: self._toc_delete(idx))
        else:
            menu.addAction(f"Add entry for page {self.view.current_page() + 1}…", lambda: self.add_toc_entry())
        menu.exec(self.toc_tree.viewport().mapToGlobal(pos))

    def _toc_rename(self, idx: int):
        title, ok = QInputDialog.getText(self, "Rename entry", "Title:", QLineEdit.Normal, str(self.toc[idx][1]))
        if ok and title.strip():
            self.toc[idx][1] = title.strip()
            self._toc_modified(idx)

    def _toc_set_page(self, idx: int):
        self.toc[idx][2] = self.view.current_page() + 1
        self._toc_modified(idx)

    def _toc_shift(self, idx: int, delta: int):
        lvl = self.toc[idx][0]
        if delta > 0 and (idx == 0 or lvl > self.toc[idx - 1][0]):
            return  # can only nest under the entry above
        if delta < 0 and lvl <= 1:
            return
        for j in range(idx, subtree_end(self.toc, idx)):
            self.toc[j][0] += delta
        self._toc_modified(idx)

    def _toc_delete(self, idx: int):
        del self.toc[idx]
        self._toc_modified(None)

    # -- comments list ------------------------------------------------------------------------------
    def _start_annot_scan(self):
        self._scan_gen += 1
        self.annots = {}
        self._scan_next = 0
        gen = self._scan_gen
        QTimer.singleShot(0, lambda: self._scan_chunk(gen))

    def _scan_chunk(self, gen: int):
        if gen != self._scan_gen:
            return
        end = min(self._scan_next + 30, self.doc.page_count)
        for pno in range(self._scan_next, end):
            self._scan_page(pno)
        self._scan_next = end
        if end < self.doc.page_count:
            QTimer.singleShot(0, lambda: self._scan_chunk(gen))
        else:
            self._rebuild_comments()

    def _scan_page(self, pno: int):
        items = []
        try:
            page = self.doc[pno]
            for a in (page.annots() or []):
                kind = a.type[1]
                if kind not in ANNOT_TYPES:
                    continue
                rects = annot_rects(a)
                snippet = ""
                if kind in MARKUP_TYPES:
                    ws = []
                    for w in self.view.words(pno):
                        c = fitz.Point((w[0] + w[2]) / 2, (w[1] + w[3]) / 2)
                        if any(r.contains(c) for r in rects):
                            ws.append(w[4])
                    snippet = " ".join(ws)[:140]
                items.append({
                    "pno": pno, "xref": a.xref, "type": kind, "snippet": snippet,
                    "content": (a.info.get("content") or "").strip(), "y": a.rect.y0,
                })
        except Exception:
            pass
        self.annots[pno] = items

    def _on_annots_changed(self, pno: int):
        self._scan_page(pno)
        self._rebuild_comments()

    def _rebuild_comments(self):
        self.comment_list.clear()
        rows = [a for pno in sorted(self.annots) for a in sorted(self.annots[pno], key=lambda a: a["y"])]
        for a in rows:
            head = f"Page {a['pno'] + 1}"
            body = a["snippet"] or ("Note" if a["type"] == "Text" else a["type"])
            text = f"{head}\n{body}"
            if a["content"]:
                text += f"\n\u2192 {a['content']}"
            item = QListWidgetItem(text)
            item.setData(Qt.UserRole, (a["pno"], a["xref"], a["y"]))
            self.comment_list.addItem(item)
        has = bool(rows)
        self.comment_list.setVisible(has)
        self.comment_empty.setVisible(not has)
        self.sidebar.setTabText(1, f"Comments ({len(rows)})" if has else "Comments")

    def _comment_clicked(self, item: QListWidgetItem):
        pno, _xref, y = item.data(Qt.UserRole)
        self.view.go_to_page(pno, y)

    def _comment_menu(self, pos):
        item = self.comment_list.itemAt(pos)
        if not item:
            return
        pno, xref, _y = item.data(Qt.UserRole)
        menu = QMenu(self)
        menu.addAction("Edit comment…", lambda: self.edit_annotation(pno, xref))
        menu.addAction("Delete", lambda: self.view.delete_annot(pno, xref))
        menu.exec(self.comment_list.viewport().mapToGlobal(pos))

    # -- saving ----------------------------------------------------------------------------------------
    def _backup_once(self):
        try:
            BACKUP_DIR.mkdir(parents=True, exist_ok=True)
            dst = BACKUP_DIR / f"{hashlib.sha1(self.path.encode()).hexdigest()[:10]}-{self.name}"
            if not dst.exists():
                shutil.copy2(self.path, dst)
        except OSError:
            pass

    def _write_toc_into_doc(self):
        clean = [[lvl, str(title), max(1, int(page))] for lvl, title, page in normalize_toc(self.toc)]
        self.doc.set_toc(clean)

    def _full_save(self, target: str):
        tmp = target + ".bookself-tmp"
        kwargs = {"garbage": 0, "deflate": True}
        if self.doc.is_encrypted:
            kwargs["encryption"] = fitz.PDF_ENCRYPT_KEEP
        self.doc.save(tmp, **kwargs)
        self.doc.close()
        os.replace(tmp, target)
        self.doc = fitz.open(target)
        if self.doc.needs_pass:
            self.doc.authenticate(self.password)
        page = self.view.current_page()
        self.view.set_document(self.doc)
        self.view.go_to_page(page)
        self._start_annot_scan()

    def save(self) -> bool:
        try:
            if self.toc_dirty:
                self._write_toc_into_doc()
            self._backup_once()
            if self.doc.can_save_incrementally():
                try:
                    self.doc.saveIncr()
                except Exception:
                    self._full_save(self.path)
            else:
                self._full_save(self.path)
        except Exception as exc:
            QMessageBox.warning(
                self, "Couldn't save",
                f"{exc}\n\nTry File > Save a copy… to write your changes somewhere else.")
            return False
        self.toc_dirty = False
        self._set_dirty(False)
        self.statusBar().showMessage("Saved", 3000)
        return True

    def save_copy(self):
        target, _ = QFileDialog.getSaveFileName(self, "Save a copy", str(Path(self.path).with_suffix("")) + " (notes).pdf",
                                                "PDF files (*.pdf)")
        if not target:
            return
        try:
            if self.toc_dirty:
                self._write_toc_into_doc()
            kwargs = {"garbage": 0, "deflate": True}
            if self.doc.is_encrypted:
                kwargs["encryption"] = fitz.PDF_ENCRYPT_KEEP
            self.doc.save(target, **kwargs)
            self.statusBar().showMessage(f"Saved a copy to {target}", 5000)
        except Exception as exc:
            QMessageBox.warning(self, "Couldn't save a copy", str(exc))

    def closeEvent(self, event):
        if self.dirty:
            answer = QMessageBox.question(
                self, "Save changes?",
                f"You have unsaved highlights, notes or contents changes in {self.name}.",
                QMessageBox.Save | QMessageBox.Discard | QMessageBox.Cancel, QMessageBox.Save)
            if answer == QMessageBox.Cancel or (answer == QMessageBox.Save and not self.save()):
                event.ignore()
                return
        if self.cfg["remember_page"]:
            save_position(self.path, self.view.current_page())
        self.view._auto.stop()
        self._scan_gen += 1
        try:
            self.doc.close()
        except Exception:
            pass
        self.closed.emit(self.path)
        super().closeEvent(event)


def main():
    if len(sys.argv) < 2:
        print("usage: bookself_reader.py file.pdf")
        sys.exit(1)
    app = QApplication(sys.argv)
    app.setApplicationName("Bookself")
    try:
        win = ReaderWindow(sys.argv[1])
    except Exception as exc:
        print(f"Could not open {sys.argv[1]}: {exc}")
        sys.exit(1)
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
