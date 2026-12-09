#!/usr/bin/env python3
"""
Bookself - a PDF library that looks like a bookshelf.

  * Each PDF is a spine on a wooden shelf, with its name running down the spine.
  * Hover a book to pull it out and see its cover (page 1).
  * Click a book to open it in the built-in reader (bookself_reader.py) or in an
    external viewer such as Okular. Switch in the Settings tab.

Install on Arch:
    sudo pacman -S pyside6 python-pymupdf
Run (keep bookself.py and bookself_reader.py in the same folder):
    python bookself.py [folder-with-pdfs]

Settings are saved in ~/.config/bookself/config.json.
Covers are cached in ~/.cache/bookself/ so later launches are instant.
"""
from __future__ import annotations

import copy
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import traceback
from dataclasses import dataclass
from pathlib import Path

import fitz  # PyMuPDF
from PySide6.QtCore import QRectF, Qt, QThread, QTimer, Signal
from PySide6.QtGui import (
    QColor,
    QFont,
    QFontMetrics,
    QGuiApplication,
    QImage,
    QKeySequence,
    QLinearGradient,
    QPainter,
    QPen,
    QPixmap,
    QShortcut,
)
from PySide6.QtWidgets import (
    QApplication,
    QCheckBox,
    QComboBox,
    QFileDialog,
    QFrame,
    QGroupBox,
    QHBoxLayout,
    QLabel,
    QLineEdit,
    QListWidget,
    QMainWindow,
    QMenu,
    QMessageBox,
    QPushButton,
    QRadioButton,
    QScrollArea,
    QTabWidget,
    QVBoxLayout,
    QWidget,
)

# The reader lives in its own file. If it can't be loaded we keep the reason, show it
# in Settings, and say so when you open a book, instead of quietly using another viewer.
READER_ERROR = ""
try:
    from bookself_reader import ReaderWindow
except Exception as _exc:  # noqa: BLE001 - any failure should be reported, not hidden
    ReaderWindow = None
    READER_ERROR = f"{type(_exc).__name__}: {_exc}"
    traceback.print_exc()

APP_NAME = "bookself"
CONFIG_PATH = Path.home() / ".config" / APP_NAME / "config.json"
CACHE_DIR = Path.home() / ".cache" / APP_NAME
INDEX_PATH = CACHE_DIR / "index.json"
COVER_DIR = CACHE_DIR / "covers"
BACKUP_DIR = Path.home() / ".local" / "share" / APP_NAME / "backups"
INDEX_VERSION = 2

DEFAULTS = {
    "libraries": [],
    "recursive": True,
    "viewer": "builtin",          # "builtin", or a command such as "okular"
    "title_source": "filename",   # "filename" or "metadata"
    "hover_cover": True,
    "group_by_folder": False,
    "sort": 0,
    "reader": {
        "copy_on_select": True,
        "keep_breaks": False,
        "highlight_color": "Yellow",
        "invert": False,
        "remember_page": True,
    },
}

# --- look and feel ----------------------------------------------------------
WALL = QColor("#211d1a")
BACK_PANEL = QColor("#15120f")
PLANK_TOP = QColor("#7a5636")
PLANK_BOTTOM = QColor("#4d3421")
CREAM = QColor("#efe6d4")
INK = QColor("#1b1612")

MARGIN_X = 40
TOP_PAD = 36
MAX_BOOK_H = 270
PLANK_H = 16
ROW_PITCH = MAX_BOOK_H + PLANK_H + 38
HOVER_LIFT = 14
COVER_H = 330

# Muted binding colours, used when a cover has no strong colour of its own.
PALETTE = [
    "#5b2a2f", "#2f4a43", "#3a3f5c", "#6a4c2a", "#4b3a56",
    "#2e4f5e", "#6b3d2e", "#44502f", "#5a2f4b", "#3b4a3f",
    "#7a3b34", "#2c3e50", "#63552d", "#4a2f3d",
]

SERIF_FAMILIES = ["Source Serif 4", "Noto Serif", "DejaVu Serif", "Liberation Serif", "serif"]
VIEWER_CANDIDATES = ["okular", "zathura", "evince", "papers", "mupdf", "xdg-open"]
HIGHLIGHT_NAMES = ["Yellow", "Green", "Blue", "Pink"]
SORT_MODES = ["Title A to Z", "Recently modified", "Longest first"]

STYLE = """
QMainWindow, QTabWidget::pane, QScrollArea { background: #211d1a; border: none; }
QWidget { color: #efe6d4; }
QLabel { color: #b9ad98; }
QLabel#heading { color: #efe6d4; font-size: 18px; }
QLineEdit, QComboBox, QPushButton {
    background: #2d2824; color: #efe6d4; border: 1px solid #4a4038;
    border-radius: 4px; padding: 6px 10px; }
QPushButton:hover, QComboBox:hover { border-color: #8a7358; }
QPushButton:disabled, QComboBox:disabled, QLineEdit:disabled { color: #6f665a; border-color: #3a322b; }
QComboBox QAbstractItemView { background: #2d2824; selection-background-color: #4a4038; }
QTabBar::tab { background: #2a2521; color: #b9ad98; padding: 8px 20px; border: none; }
QTabBar::tab:selected { background: #211d1a; color: #efe6d4; }
QGroupBox { border: 1px solid #3a322b; border-radius: 6px; margin-top: 16px; padding: 18px 14px 12px 14px; }
QGroupBox::title { subcontrol-origin: margin; left: 12px; padding: 0 6px; color: #efe6d4; }
QCheckBox, QRadioButton { color: #efe6d4; spacing: 8px; padding: 2px 0; }
QCheckBox:disabled, QRadioButton:disabled { color: #6f665a; }
QListWidget { background: #1a1714; border: 1px solid #3a322b; border-radius: 4px; }
QListWidget::item { padding: 5px 4px; }
QListWidget::item:selected { background: #4a4038; color: #efe6d4; }
QScrollBar:vertical { background: #211d1a; width: 12px; }
QScrollBar::handle:vertical { background: #4a4038; border-radius: 5px; min-height: 30px; }
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height: 0; }
"""


# --- config -------------------------------------------------------------------
def load_config() -> dict:
    cfg = copy.deepcopy(DEFAULTS)
    try:
        data = json.loads(CONFIG_PATH.read_text())
    except (OSError, ValueError):
        data = {}
    if not isinstance(data, dict):
        data = {}
    if "libraries" not in data and data.get("library"):  # older single-folder config
        data["libraries"] = [data["library"]]
    data.pop("library", None)
    reader = data.pop("reader", None)
    cfg.update(data)
    if isinstance(reader, dict):
        cfg["reader"].update(reader)
    cfg["libraries"] = [p for p in cfg["libraries"] if isinstance(p, str)]
    return cfg


def save_config(cfg: dict):
    try:
        CONFIG_PATH.parent.mkdir(parents=True, exist_ok=True)
        CONFIG_PATH.write_text(json.dumps(cfg, indent=2))
    except OSError:
        pass


def installed_viewers() -> list[str]:
    return [name for name in VIEWER_CANDIDATES if shutil.which(name)]


# --- data ------------------------------------------------------------------
@dataclass
class Book:
    path: str
    title: str
    pages: int
    color: str
    cover: str  # path to cached cover PNG, or "" if none
    mtime: float
    meta_title: str = ""

    @property
    def folder(self) -> str:
        return os.path.dirname(self.path)

    @property
    def height(self) -> int:
        # Deterministic "random" height so the shelf looks natural but stable.
        r = int(hashlib.sha1(self.title.encode()).hexdigest()[:4], 16) / 0xFFFF
        return int(212 + r * (MAX_BOOK_H - 212))

    @property
    def width(self) -> int:
        return int(max(30, min(78, 26 + min(self.pages, 800) * 0.065)))


def pretty_title(path: Path) -> str:
    return path.stem.replace("_", " ").replace("-", " ").strip() or path.stem


def clean_meta_title(raw: str) -> str:
    """PDF metadata titles are often junk ("Microsoft Word - draft.doc"), so filter them."""
    t = (raw or "").strip()
    low = t.casefold()
    if len(t) < 3 or low in ("untitled", "title", "unknown"):
        return ""
    if low.startswith(("microsoft word", "microsoft powerpoint", "microsoft excel")):
        return ""
    if low.endswith((".doc", ".docx", ".indd", ".tex", ".qxd", ".pdf", ".ppt", ".pptx")):
        return ""
    return t


def pick_color(cover_png: str, title: str) -> str:
    """Spine colour: the cover's dominant colour if it has one, else a binding colour."""
    fallback = PALETTE[int(hashlib.sha1(title.encode()).hexdigest()[:6], 16) % len(PALETTE)]
    if not cover_png:
        return fallback
    img = QImage(cover_png)
    if img.isNull():
        return fallback
    img = img.scaled(24, 24, Qt.IgnoreAspectRatio, Qt.SmoothTransformation)
    img = img.convertToFormat(QImage.Format_RGB32)
    r = g = b = n = 0
    for y in range(img.height()):
        for x in range(img.width()):
            c = QColor(img.pixel(x, y))
            _, s, v, _ = c.getHsv()
            if s > 70 and 40 < v < 245:
                r += c.red()
                g += c.green()
                b += c.blue()
                n += 1
    if n < 70:  # mostly white/grey page: use a binding colour instead
        return fallback
    h, s, v, _ = QColor(r // n, g // n, b // n).getHsv()
    return QColor.fromHsv(max(h, 0), min(s, 190), max(70, min(v, 175))).name()


# --- background scanner --------------------------------------------------------
class Scanner(QThread):
    book_ready = Signal(object)
    progress = Signal(int, int)

    def __init__(self, folders: list[str], recursive: bool):
        super().__init__()
        self.folders = folders
        self.recursive = recursive
        self._abort = False

    def abort(self):
        self._abort = True

    def _load_index(self) -> dict:
        try:
            data = json.loads(INDEX_PATH.read_text())
            if data.get("version") == INDEX_VERSION:
                return data.get("books", {})
        except (OSError, ValueError):
            pass
        return {}

    def _list_files(self) -> list[str]:
        files, seen = [], set()

        def add(path: str):
            real = os.path.realpath(path)
            if real not in seen:
                seen.add(real)
                files.append(path)

        for folder in self.folders:
            if self.recursive:
                for root, dirs, names in os.walk(folder):
                    dirs[:] = [d for d in dirs if not d.startswith(".")]
                    for n in names:
                        if n.lower().endswith(".pdf"):
                            add(os.path.join(root, n))
            else:
                try:
                    for n in os.listdir(folder):
                        if n.lower().endswith(".pdf"):
                            add(os.path.join(folder, n))
                except OSError:
                    pass
        files.sort(key=str.casefold)
        return files

    def run(self):
        COVER_DIR.mkdir(parents=True, exist_ok=True)
        index = self._load_index()
        files = self._list_files()

        total = len(files)
        for i, path in enumerate(files, 1):
            if self._abort:
                return
            try:
                st = os.stat(path)
            except OSError:
                continue

            book = None
            entry = index.get(path)
            if entry and entry.get("mtime") == st.st_mtime and (
                not entry.get("cover") or os.path.exists(entry["cover"])
            ):
                try:
                    book = Book(**entry)
                except TypeError:
                    book = None
            if book is None:
                book = self._build(path, st.st_mtime)
                index[path] = book.__dict__
            self.book_ready.emit(book)
            self.progress.emit(i, total)

        index = {p: e for p, e in index.items() if os.path.exists(p)}
        try:
            INDEX_PATH.write_text(json.dumps({"version": INDEX_VERSION, "books": index}))
        except OSError:
            pass

    def _build(self, path: str, mtime: float) -> Book:
        title = pretty_title(Path(path))
        pages, cover, meta = 0, "", ""
        try:
            with fitz.open(path) as doc:
                pages = doc.page_count
                if not doc.needs_pass:
                    meta = clean_meta_title((doc.metadata or {}).get("title", ""))
                    if pages:
                        page = doc[0]
                        scale = max(0.5, min(3.0, 360 / max(page.rect.width, 1)))
                        pix = page.get_pixmap(matrix=fitz.Matrix(scale, scale), alpha=False)
                        key = hashlib.sha1(f"{path}{mtime}".encode()).hexdigest()
                        cover = str(COVER_DIR / f"{key}.png")
                        pix.save(cover)
        except Exception:
            cover = ""
        return Book(path, title, pages, pick_color(cover, title), cover, mtime, meta)


# --- the shelf ------------------------------------------------------------------
class ShelfView(QWidget):
    open_requested = Signal(str)

    def __init__(self):
        super().__init__()
        self.setMouseTracking(True)
        self.books: list[Book] = []
        self.empty_message = ""
        self.use_meta_title = False
        self.hover_cover = True
        self.group_by_folder = False
        self._rects: list[tuple[Book, QRectF]] = []
        self._row_labels: dict[int, str] = {}
        self._rows = 1
        self._laid_width = -1
        self._hover: int = -1
        self._pix_cache: dict[str, QPixmap] = {}

        self.spine_font = QFont()
        self.spine_font.setFamilies(SERIF_FAMILIES)
        self.spine_font.setWeight(QFont.DemiBold)

    def configure(self, use_meta_title: bool, hover_cover: bool, group_by_folder: bool):
        self.use_meta_title = use_meta_title
        self.hover_cover = hover_cover
        self.group_by_folder = group_by_folder

    def label(self, book: Book) -> str:
        return book.meta_title if (self.use_meta_title and book.meta_title) else book.title

    # layout
    def set_books(self, books: list[Book], empty_message: str = ""):
        self.books = books
        self.empty_message = empty_message
        self._hover = -1
        self.relayout()

    def resizeEvent(self, event):
        if event.size().width() != self._laid_width:
            self.relayout()
        super().resizeEvent(event)

    def relayout(self):
        width = self.width()
        self._laid_width = width
        right = width - MARGIN_X
        x, row = MARGIN_X, 0
        prev_folder = None
        self._rects = []
        self._row_labels = {}
        for book in self.books:
            w = book.width
            wrap = x + w > right and x > MARGIN_X
            new_shelf = (self.group_by_folder and prev_folder is not None
                         and book.folder != prev_folder and x > MARGIN_X)
            if wrap or new_shelf:
                row += 1
                x = MARGIN_X
            if self.group_by_folder and x == MARGIN_X:
                self._row_labels[row] = os.path.basename(book.folder) or book.folder
            prev_folder = book.folder
            surface = TOP_PAD + row * ROW_PITCH + MAX_BOOK_H
            self._rects.append((book, QRectF(x, surface - book.height, w, book.height)))
            x += w + 2
        self._rows = row + 1
        self.setMinimumHeight(TOP_PAD + self._rows * ROW_PITCH + 10)
        self.update()

    def _surface_y(self, row: int) -> float:
        return TOP_PAD + row * ROW_PITCH + MAX_BOOK_H

    # painting
    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHints(QPainter.Antialiasing | QPainter.TextAntialiasing)
        p.fillRect(self.rect(), WALL)
        W = self.width()

        plank_font = QFont(self.spine_font)
        plank_font.setPixelSize(11)
        for row in range(self._rows):
            surface = self._surface_y(row)
            p.fillRect(
                QRectF(MARGIN_X - 16, surface - MAX_BOOK_H - 8, W - 2 * (MARGIN_X - 16), MAX_BOOK_H + 8),
                BACK_PANEL,
            )
            grad = QLinearGradient(0, surface, 0, surface + PLANK_H)
            grad.setColorAt(0, PLANK_TOP)
            grad.setColorAt(1, PLANK_BOTTOM)
            p.fillRect(QRectF(MARGIN_X - 24, surface, W - 2 * (MARGIN_X - 24), PLANK_H), grad)
            p.fillRect(QRectF(MARGIN_X - 24, surface, W - 2 * (MARGIN_X - 24), 2), PLANK_TOP.lighter(125))
            if row in self._row_labels:
                p.setFont(plank_font)
                p.setPen(QColor(239, 230, 212, 190))
                p.drawText(QRectF(MARGIN_X - 12, surface + 2, W / 2, PLANK_H - 2),
                           Qt.AlignLeft | Qt.AlignVCenter, self._row_labels[row])

        if not self.books:
            p.setPen(CREAM)
            f = QFont(self.spine_font)
            f.setPixelSize(16)
            p.setFont(f)
            p.drawText(self.rect().adjusted(40, 0, -40, 0), Qt.AlignCenter | Qt.TextWordWrap, self.empty_message)
            return

        for i, (book, rect) in enumerate(self._rects):
            if i != self._hover:
                self._paint_spine(p, book, rect)
        if 0 <= self._hover < len(self._rects):
            book, rect = self._rects[self._hover]
            lifted = rect.translated(0, -HOVER_LIFT)
            p.fillRect(rect.translated(5, -4), QColor(0, 0, 0, 90))
            self._paint_spine(p, book, lifted)
            if self.hover_cover:
                self._paint_cover(p, book, lifted)

    def _paint_spine(self, p: QPainter, book: Book, r: QRectF):
        base = QColor(book.color)
        grad = QLinearGradient(r.left(), 0, r.right(), 0)
        grad.setColorAt(0.0, base.darker(150))
        grad.setColorAt(0.18, base.lighter(112))
        grad.setColorAt(0.55, base)
        grad.setColorAt(1.0, base.darker(155))
        p.fillRect(r, grad)

        text_color = INK if base.lightness() > 150 else CREAM
        band = QColor(text_color)
        band.setAlpha(110)
        p.setPen(QPen(band, 1.2))
        for dy in (12, 17):
            p.drawLine(r.left() + 3, r.top() + dy, r.right() - 3, r.top() + dy)
            p.drawLine(r.left() + 3, r.bottom() - dy, r.right() - 3, r.bottom() - dy)

        font = QFont(self.spine_font)
        font.setPixelSize(int(max(12, min(16, r.width() * 0.36))))
        p.setFont(font)
        p.setPen(text_color)

        pad = 30
        avail = int(r.height() - 2 * pad)
        text = QFontMetrics(font).elidedText(self.label(book), Qt.ElideRight, avail)

        p.save()
        p.translate(r.center().x(), r.top())
        p.rotate(90)  # text now runs top-to-bottom, like a real spine
        p.drawText(QRectF(pad, -r.width() / 2, avail, r.width()), Qt.AlignLeft | Qt.AlignVCenter, text)
        p.restore()

    def _cover_pixmap(self, book: Book) -> QPixmap | None:
        if not book.cover:
            return None
        pm = self._pix_cache.get(book.cover)
        if pm is None:
            raw = QPixmap(book.cover)
            if raw.isNull():
                return None
            pm = raw.scaledToHeight(COVER_H, Qt.SmoothTransformation)
            self._pix_cache[book.cover] = pm
        return pm

    def _paint_cover(self, p: QPainter, book: Book, spine: QRectF):
        pm = self._cover_pixmap(book)
        cw = pm.width() / pm.devicePixelRatio() if pm else 230
        ch = COVER_H
        x = spine.right() + 14
        if x + cw + 12 > self.width():
            x = spine.left() - 14 - cw
        y = max(8, min(spine.bottom() - ch, self.height() - ch - 36))
        card = QRectF(x, y, cw, ch)

        p.fillRect(card.translated(6, 8), QColor(0, 0, 0, 120))
        if pm:
            p.drawPixmap(card.topLeft(), pm)
        else:
            p.fillRect(card, QColor(book.color))
            p.setPen(CREAM)
            p.drawText(card.adjusted(16, 16, -16, -16), Qt.AlignCenter | Qt.TextWordWrap, self.label(book))
        p.setPen(QPen(QColor(0, 0, 0, 160), 1))
        p.drawRect(card)

        p.setPen(CREAM)
        small = QFont(self.spine_font)
        small.setPixelSize(12)
        p.setFont(small)
        p.drawText(QRectF(x, y + ch + 4, cw, 18), Qt.AlignLeft, f"{book.pages} pages")

    # interaction
    def _book_at(self, pos) -> int:
        for i in range(len(self._rects) - 1, -1, -1):
            _, r = self._rects[i]
            hit = r.adjusted(0, -HOVER_LIFT if i == self._hover else 0, 0, 0)
            if hit.contains(pos):
                return i
        return -1

    def mouseMoveEvent(self, event):
        i = self._book_at(event.position())
        if i != self._hover:
            self._hover = i
            self.setCursor(Qt.PointingHandCursor if i >= 0 else Qt.ArrowCursor)
            self.update()

    def leaveEvent(self, _event):
        if self._hover != -1:
            self._hover = -1
            self.update()

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.LeftButton:
            i = self._book_at(event.position())
            if i >= 0:
                self.open_requested.emit(self._rects[i][0].path)

    def contextMenuEvent(self, event):
        i = self._book_at(event.pos())
        if i < 0:
            return
        book = self._rects[i][0]
        menu = QMenu(self)
        menu.addAction("Open", lambda: self.open_requested.emit(book.path))
        menu.addAction("Show in folder", lambda: subprocess.Popen(
            ["xdg-open", book.folder],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True))
        menu.addAction("Copy path", lambda: QGuiApplication.clipboard().setText(book.path))
        menu.exec(event.globalPos())


# --- settings tab -----------------------------------------------------------------
class SettingsPage(QScrollArea):
    """Edits the shared config dict in place and announces which group changed."""

    changed = Signal(str)  # "library", "viewer", "shelf", "reader" or "cache"

    def __init__(self, config: dict):
        super().__init__()
        self.cfg = config
        self.setWidgetResizable(True)
        self.setFrameShape(QFrame.NoFrame)

        body = QWidget()
        body.setMaximumWidth(780)
        col = QVBoxLayout(body)
        col.setContentsMargins(28, 22, 28, 30)
        col.setSpacing(14)

        heading = QLabel("Settings")
        heading.setObjectName("heading")
        col.addWidget(heading)
        col.addWidget(self._build_library())
        col.addWidget(self._build_opening())
        col.addWidget(self._build_shelf())
        col.addWidget(self._build_reader_defaults())
        col.addWidget(self._build_storage())
        col.addStretch(1)

        wrapper = QWidget()
        row = QHBoxLayout(wrapper)
        row.setContentsMargins(0, 0, 0, 0)
        row.addStretch(1)
        row.addWidget(body, 100)
        row.addStretch(1)
        self.setWidget(wrapper)

    # helpers
    def _group(self, title: str) -> tuple[QGroupBox, QVBoxLayout]:
        box = QGroupBox(title)
        lay = QVBoxLayout(box)
        lay.setSpacing(8)
        return box, lay

    def _note(self, text: str) -> QLabel:
        lab = QLabel(text)
        lab.setWordWrap(True)
        return lab

    def _check(self, text: str, section: dict, key: str, group: str) -> QCheckBox:
        box = QCheckBox(text)
        box.setChecked(bool(section[key]))
        box.toggled.connect(lambda on, s=section, k=key, g=group: self._set(s, k, on, g))
        return box

    def _set(self, section: dict, key: str, value, group: str):
        section[key] = value
        self.changed.emit(group)

    # library
    def _build_library(self) -> QGroupBox:
        box, lay = self._group("Library")
        lay.addWidget(self._note("Folders to show on your shelf."))
        self.folder_list = QListWidget()
        self.folder_list.setMaximumHeight(140)
        self.reload_folders()
        lay.addWidget(self.folder_list)

        row = QHBoxLayout()
        add = QPushButton("Add folder…")
        add.clicked.connect(self.add_folder)
        rem = QPushButton("Remove selected")
        rem.clicked.connect(self._remove_folders)
        row.addWidget(add)
        row.addWidget(rem)
        row.addStretch(1)
        lay.addLayout(row)
        lay.addWidget(self._check("Include subfolders", self.cfg, "recursive", "library"))
        return box

    def reload_folders(self):
        self.folder_list.clear()
        for path in self.cfg["libraries"]:
            self.folder_list.addItem(path)

    def add_folder(self):
        libs = self.cfg["libraries"]
        start = libs[-1] if libs else str(Path.home())
        folder = QFileDialog.getExistingDirectory(self, "Add a folder of PDFs", start)
        if folder and folder not in libs:
            libs.append(folder)
            self.reload_folders()
            self.changed.emit("library")

    def _remove_folders(self):
        chosen = {item.text() for item in self.folder_list.selectedItems()}
        if not chosen:
            return
        self.cfg["libraries"] = [p for p in self.cfg["libraries"] if p not in chosen]
        self.reload_folders()
        self.changed.emit("library")

    # opening books
    def _build_opening(self) -> QGroupBox:
        box, lay = self._group("Opening books")
        self.rb_builtin = QRadioButton("Built-in reader")
        lay.addWidget(self.rb_builtin)
        self.reader_status = self._note("")
        lay.addWidget(self.reader_status)

        self.rb_external = QRadioButton("External viewer")
        lay.addWidget(self.rb_external)
        self.viewer_combo = QComboBox()
        self.viewer_combo.setEditable(True)
        self.viewer_combo.addItems(installed_viewers())
        self.viewer_combo.lineEdit().setPlaceholderText("Command, for example okular or zathura")
        lay.addWidget(self.viewer_combo)
        lay.addWidget(self._note("Pick an installed viewer or type your own command."))

        current = self.cfg["viewer"]
        reader_ok = ReaderWindow is not None
        self.rb_builtin.setEnabled(reader_ok)
        if reader_ok:
            self.reader_status.setText(
                "Select and copy text, highlight, add comments and edit the table of contents.")
        else:
            self.reader_status.setText(
                f"Not available: {READER_ERROR or 'bookself_reader.py was not found'}.\n"
                "Keep bookself_reader.py next to bookself.py. Until then, books open in the external viewer.")

        if current == "builtin" and reader_ok:
            self.rb_builtin.setChecked(True)
        else:
            self.rb_external.setChecked(True)
            if current != "builtin":
                self.viewer_combo.setCurrentText(current)
        self.viewer_combo.setEnabled(self.rb_external.isChecked())

        self.rb_builtin.toggled.connect(self._viewer_changed)
        self.viewer_combo.editTextChanged.connect(self._viewer_changed)
        return box

    def _viewer_changed(self, *_):
        external = self.rb_external.isChecked()
        self.viewer_combo.setEnabled(external)
        if external:
            self.cfg["viewer"] = self.viewer_combo.currentText().strip() or "xdg-open"
        else:
            self.cfg["viewer"] = "builtin"
        self.changed.emit("viewer")

    # shelf
    def _build_shelf(self) -> QGroupBox:
        box, lay = self._group("Shelf")
        row = QHBoxLayout()
        row.addWidget(QLabel("Spine labels"))
        self.title_combo = QComboBox()
        self.title_combo.addItems(["Filename", "PDF title when available"])
        self.title_combo.setCurrentIndex(1 if self.cfg["title_source"] == "metadata" else 0)
        self.title_combo.currentIndexChanged.connect(
            lambda i: self._set(self.cfg, "title_source", "metadata" if i == 1 else "filename", "shelf"))
        row.addWidget(self.title_combo)
        row.addStretch(1)
        lay.addLayout(row)
        lay.addWidget(self._check("Show the cover when hovering over a book", self.cfg, "hover_cover", "shelf"))
        lay.addWidget(self._check("Start a new shelf for each folder", self.cfg, "group_by_folder", "shelf"))
        return box

    # reader defaults
    def _build_reader_defaults(self) -> QGroupBox:
        box, lay = self._group("Reader defaults")
        r = self.cfg["reader"]
        lay.addWidget(self._check("Copy text as soon as I select it", r, "copy_on_select", "reader"))
        lay.addWidget(self._check("Keep line breaks when copying", r, "keep_breaks", "reader"))
        lay.addWidget(self._check("Start with inverted colors for night reading", r, "invert", "reader"))
        lay.addWidget(self._check("Reopen each book on the page I left", r, "remember_page", "reader"))

        row = QHBoxLayout()
        row.addWidget(QLabel("Highlight color"))
        self.color_combo = QComboBox()
        self.color_combo.addItems(HIGHLIGHT_NAMES)
        if r["highlight_color"] in HIGHLIGHT_NAMES:
            self.color_combo.setCurrentText(r["highlight_color"])
        self.color_combo.currentTextChanged.connect(lambda t: self._set(r, "highlight_color", t, "reader"))
        row.addWidget(self.color_combo)
        row.addStretch(1)
        lay.addLayout(row)
        lay.addWidget(self._note("These apply the next time you open a book."))
        return box

    # storage
    def _build_storage(self) -> QGroupBox:
        box, lay = self._group("Storage")
        self.cache_label = self._note("")
        lay.addWidget(self.cache_label)
        row = QHBoxLayout()
        clear = QPushButton("Clear cover cache")
        clear.clicked.connect(lambda: self.changed.emit("cache"))
        backups = QPushButton("Open backups folder")
        backups.clicked.connect(self._open_backups)
        row.addWidget(clear)
        row.addWidget(backups)
        row.addStretch(1)
        lay.addLayout(row)
        lay.addWidget(self._note(
            "Before the reader first saves changes to a book, it keeps an untouched copy in the backups folder."))
        lay.addWidget(self._note(f"Settings file: {CONFIG_PATH}"))
        self.refresh_cache_info()
        return box

    def refresh_cache_info(self):
        count, size = 0, 0
        try:
            for f in COVER_DIR.glob("*.png"):
                count += 1
                size += f.stat().st_size
        except OSError:
            pass
        self.cache_label.setText(f"Cover cache: {count} covers, {size / 1e6:.1f} MB")

    def _open_backups(self):
        BACKUP_DIR.mkdir(parents=True, exist_ok=True)
        subprocess.Popen(["xdg-open", str(BACKUP_DIR)],
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)


# --- main window ----------------------------------------------------------------
class MainWindow(QMainWindow):
    def __init__(self, folder: str | None):
        super().__init__()
        self.setWindowTitle("Bookself")
        self.resize(1180, 820)
        self.config = load_config()
        if folder and folder not in self.config["libraries"]:
            self.config["libraries"].append(folder)
            save_config(self.config)
        self.books: list[Book] = []
        self.scanner: Scanner | None = None
        self.readers: dict[str, QWidget] = {}

        # shelf tab
        self.search = QLineEdit(placeholderText="Search titles")
        self.search.setClearButtonEnabled(True)
        self.search.textChanged.connect(self.refresh_shelf)

        self.sort = QComboBox()
        self.sort.addItems(SORT_MODES)
        self.sort.setCurrentIndex(max(0, min(int(self.config["sort"]), len(SORT_MODES) - 1)))
        self.sort.currentIndexChanged.connect(self._sort_changed)

        add_btn = QPushButton("Add folder")
        add_btn.clicked.connect(self.add_folder)
        rescan = QPushButton("Rescan")
        rescan.clicked.connect(self.start_scan)

        bar = QHBoxLayout()
        bar.setContentsMargins(14, 10, 14, 10)
        bar.addWidget(self.search, 1)
        bar.addWidget(self.sort)
        bar.addWidget(add_btn)
        bar.addWidget(rescan)

        self.shelf = ShelfView()
        self.shelf.open_requested.connect(self.open_pdf)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QScrollArea.NoFrame)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        scroll.setWidget(self.shelf)

        self.status = QLabel("")
        self.status.setContentsMargins(14, 6, 14, 8)

        shelf_page = QWidget()
        col = QVBoxLayout(shelf_page)
        col.setContentsMargins(0, 0, 0, 0)
        col.setSpacing(0)
        col.addLayout(bar)
        col.addWidget(scroll, 1)
        col.addWidget(self.status)

        # settings tab
        self.settings_page = SettingsPage(self.config)
        self.settings_page.changed.connect(self.on_setting_changed)

        self.tabs = QTabWidget()
        self.tabs.setDocumentMode(True)
        self.tabs.addTab(shelf_page, "Shelf")
        self.tabs.addTab(self.settings_page, "Settings")
        self.tabs.currentChanged.connect(self._tab_changed)
        self.setCentralWidget(self.tabs)
        self.setStyleSheet(STYLE)

        QShortcut(QKeySequence("Ctrl+F"), self, activated=self._focus_search)
        QShortcut(QKeySequence("Ctrl+O"), self, activated=self.add_folder)
        QShortcut(QKeySequence("Ctrl+,"), self, activated=lambda: self.tabs.setCurrentIndex(1))

        self._refresh_timer = QTimer(singleShot=True, interval=120)
        self._refresh_timer.timeout.connect(self.refresh_shelf)

        self.apply_shelf_settings()
        if self.config["libraries"]:
            self.start_scan()
        else:
            self.refresh_shelf()
            QTimer.singleShot(0, self.add_folder)

        if self.config["viewer"] == "builtin" and ReaderWindow is None:
            self.status.setText(f"Built-in reader unavailable ({READER_ERROR}). See the Settings tab.")

    # small slots
    def _focus_search(self):
        self.tabs.setCurrentIndex(0)
        self.search.setFocus()

    def _tab_changed(self, index: int):
        if index == 1:
            self.settings_page.refresh_cache_info()

    def _sort_changed(self, index: int):
        self.config["sort"] = index
        save_config(self.config)
        self.refresh_shelf()

    def add_folder(self):
        self.settings_page.add_folder()

    def on_setting_changed(self, group: str):
        save_config(self.config)
        if group == "library":
            self.start_scan()
        elif group == "shelf":
            self.apply_shelf_settings()
            self.refresh_shelf()
        elif group == "cache":
            shutil.rmtree(COVER_DIR, ignore_errors=True)
            try:
                INDEX_PATH.unlink()
            except OSError:
                pass
            self.shelf._pix_cache.clear()
            self.start_scan()
            self.settings_page.refresh_cache_info()

    def apply_shelf_settings(self):
        self.shelf.configure(
            use_meta_title=self.config["title_source"] == "metadata",
            hover_cover=bool(self.config["hover_cover"]),
            group_by_folder=bool(self.config["group_by_folder"]),
        )

    # library
    def start_scan(self):
        if self.scanner and self.scanner.isRunning():
            self.scanner.abort()
            self.scanner.wait()
        folders = [f for f in self.config["libraries"] if os.path.isdir(f)]
        self.books = []
        if not folders:
            self.shelf.set_books([], "Add a folder of PDFs to fill your shelf.\nPress Ctrl+O, or open the Settings tab.")
            self.status.setText("No folders yet")
            return
        self.shelf.set_books([], "Looking for PDFs…")
        self.scanner = Scanner(folders, bool(self.config["recursive"]))
        self.scanner.book_ready.connect(self._on_book)
        self.scanner.progress.connect(self._on_progress)
        self.scanner.finished.connect(self._on_done)
        self.scanner.start()

    def _on_book(self, book: Book):
        self.books.append(book)
        self._refresh_timer.start()

    def _on_progress(self, done: int, total: int):
        if done < total:
            self.status.setText(f"Preparing covers: {done} of {total}")

    def _on_done(self):
        self.refresh_shelf()
        self.settings_page.refresh_cache_info()

    def refresh_shelf(self, *_):
        needle = self.search.text().strip().casefold()
        shown = [
            b for b in self.books
            if needle in b.title.casefold() or needle in b.meta_title.casefold() or needle in b.path.casefold()
        ]
        mode = self.sort.currentIndex()
        if mode == 0:
            shown.sort(key=lambda b: self.shelf.label(b).casefold())
        elif mode == 1:
            shown.sort(key=lambda b: b.mtime, reverse=True)
        else:
            shown.sort(key=lambda b: b.pages, reverse=True)
        if self.config["group_by_folder"]:
            shown.sort(key=lambda b: b.folder.casefold())  # stable: keeps the order above within each folder

        if not self.config["libraries"]:
            msg = "Add a folder of PDFs to fill your shelf.\nPress Ctrl+O, or open the Settings tab."
        elif not self.books:
            msg = "No PDFs found in your folders.\nAdd another folder with Ctrl+O."
        else:
            msg = f"Nothing on the shelf matches \u201c{self.search.text()}\u201d."
        self.shelf.set_books(shown, msg)

        busy = self.scanner is not None and self.scanner.isRunning()
        if not busy and self.config["libraries"]:
            n = len(self.config["libraries"])
            self.status.setText(f"{len(shown)} of {len(self.books)} books  \u2022  {n} folder{'s' if n != 1 else ''}")

    # opening
    def external_command(self) -> list[str]:
        custom = self.config.get("viewer")
        if custom and custom != "builtin":
            return shlex.split(custom)
        found = installed_viewers()
        return [found[0]] if found else ["xdg-open"]

    def open_pdf(self, path: str):
        if self.config.get("viewer", "builtin") == "builtin":
            if ReaderWindow is not None:
                self._open_in_reader(path)
                return
            cmd = self.external_command()
            self.status.setText(
                f"Built-in reader unavailable ({READER_ERROR}). Opened with {cmd[0]} instead.")
        else:
            cmd = self.external_command()

        try:
            subprocess.Popen(cmd + [path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                             start_new_session=True)
        except OSError as exc:
            self.status.setText(f"Could not start {cmd[0]}: {exc}. Change the viewer in Settings.")

    def _open_in_reader(self, path: str):
        existing = self.readers.get(path)
        if existing is not None:
            existing.showNormal()
            existing.raise_()
            existing.activateWindow()
            return
        try:
            win = ReaderWindow(path, copy.deepcopy(self.config["reader"]))
        except Exception as exc:  # noqa: BLE001
            if str(exc) != "cancelled":
                self.status.setText(f"Could not open {Path(path).name}: {exc}")
                traceback.print_exc()
            return
        self.readers[path] = win
        win.closed.connect(lambda p: self.readers.pop(p, None))
        win.show()

    def closeEvent(self, event):
        if self.scanner and self.scanner.isRunning():
            self.scanner.abort()
            self.scanner.wait(3000)
        super().closeEvent(event)


def main():
    app = QApplication(sys.argv)
    app.setApplicationName("Bookself")
    folder = sys.argv[1] if len(sys.argv) > 1 and Path(sys.argv[1]).is_dir() else None
    win = MainWindow(os.path.abspath(folder) if folder else None)
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
