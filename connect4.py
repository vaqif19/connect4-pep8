"""
CONNECT 4 ONLINE  VAQIF ISMAYILOV!
"""

from __future__ import annotations
import json
import math
import queue
import random
import socket
import sys
import threading
from array import array
from typing import Any, Dict, List, Optional, Tuple

try:
    import pygame
except ImportError:  # pragma: no cover
    print("Pygame is required. Install it with:  python -m pip install pygame")
    sys.exit(1)
# --------------------------------------------------------------------------- #
# Constants
# --------------------------------------------------------------------------- #
BASE_W, BASE_H = 1280, 720  # virtual canvas, scaled to the real window
COLS, ROWS = 7, 6
WIN_LENGTH = 4
PAIR_LENGTH = 2
EMPTY = 0
NO_WINNER = 0
PLAYER_ONE = 1
PLAYER_TWO = 2
NO_MOVE = -1
DIRECTIONS = ((0, 1), (1, 0), (1, 1), (1, -1))
# AI scoring weights
SCORE_FOUR = 1000
SCORE_THREE = 8
SCORE_PAIR = 3
SCORE_BLOCK = -9
SCORE_CENTER = 4
LOSE_PENALTY = 10000
REPLY_WEIGHT = 0.5
NOISE_WEIGHT = 0.5
WORST_SCORE = -1e18
# Netüork
ERRNO_PORT_IN_USE = (98, 48, 10048)
ERRNO_PERMISSION = (13, 10013)
BIND_HOST = "0.0.0.0"
LISTEN_BACKLOG = 2
RECV_SIZE = 4096
JOIN_TIMEOUT = 0.3
PROBE_ADDRESS = ("8.8.8.8", 80)
CELL = 82
PAD = 18
BOARD_W = COLS * CELL + 2 * PAD
BOARD_H = ROWS * CELL + 2 * PAD
BOARD_X = (BASE_W - BOARD_W) // 2
BOARD_Y = 150
DISC_R = 33
HOLE_R = 37

DEFAULT_PORT = 5555
HOST_CHARS = (
    "0123456789abcdefghijklmnopqrstuvwxyz" "ABCDEFGHIJKLMNOPQRSTUVWXYZ.-:_"
)
REJECT_MESSAGE = (
    '{"type":"reject","message":' '"This game already has two players."}\n'
)
PROTOCOL_VERSION = 1
CONNECT_TIMEOUT = 6.0
SOCKET_TIMEOUT = 0.5
MAX_NAME = 14
MAX_BUFFER = 65536
START_DELAY = 1.2
RESULT_DELAY = 1.1
AI_THINK_TIME = 0.7

RESOLUTIONS = [(960, 540), (1280, 720), (1600, 900), (1920, 1080)]
FPS_OPTIONS = [30, 60, 120, 144]

# --- LIGHT PASTEL COLOR PALETTE ---
C_BG_TOP = (255, 249, 238)  # warm cream (top of background gradient)
C_BG_BOT = (196, 226, 250)  # soft sky blue (bottom of background gradient)
C_PANEL = (252, 253, 255)  # near-white panels
C_PANEL2 = (228, 239, 252)  # pale blue buttons
C_PANEL2_H = (200, 222, 250)  # button hover tone
C_TEXT = (38, 52, 84)  # dark navy text (readable on light backgrounds)
C_MUTED = (106, 122, 152)  # soft slate-blue secondary text
C_ACCENT = (36, 104, 184)  # ocean blue: titles, focus rings, highlights
C_GOLD = (255, 190, 64)  # warm gold: winning highlights, sparkles
C_SHADOW = (166, 184, 214)  # soft blue-grey drop shadow
C_RED = (255, 125, 145)  # coral pink  (Player 1)
C_RED_D = (208, 72, 100)
C_RED_L = (255, 196, 206)
C_MINT = (112, 218, 178)  # mint green  (Player 2)
C_MINT_D = (40, 150, 112)
C_MINT_L = (206, 250, 232)
C_BOARD = (150, 190, 240)  # light periwinkle board
C_BOARD_L = (108, 150, 214)  # board edge and general borders
C_HOLE_BACK = (248, 251, 255)  # white-ish board holes
C_GREEN = (46, 172, 118)  # success / "on" green
C_WHITE = (255, 255, 255)
C_TRACK = (208, 220, 240)  # slider track
C_TOGGLE_OFF = (190, 202, 224)  # switch in the OFF position

PLAYER_COLORS = {1: (C_RED, C_RED_D, C_RED_L), 2: (C_MINT, C_MINT_D, C_MINT_L)}
PLAYER_NAMES = {1: "Coral", 2: "Mint"}

# --- STYLE SWITCH -----------------------------------------------------------
# The main menu keeps the original "soft" look. Settings, guide, lobby, waiting
# room and game screens use the "sticker" look: lavender/peach
# background with a
# faint grid, thick ink outlines, hard offset shadows and a different font.
_ALT = False
_BASE_KEYS = (
    "C_BG_TOP",
    "C_BG_BOT",
    "C_PANEL",
    "C_PANEL2",
    "C_PANEL2_H",
    "C_TEXT",
    "C_MUTED",
    "C_ACCENT",
    "C_SHADOW",
    "C_BOARD",
    "C_BOARD_L",
    "C_HOLE_BACK",
    "C_TRACK",
    "C_TOGGLE_OFF",
)
_BASE_PAL = {key: globals()[key] for key in _BASE_KEYS}
_ALT_PAL = {
    "C_BG_TOP": (255, 240, 230),  # peach
    "C_BG_BOT": (226, 220, 252),  # lavender
    "C_PANEL": (255, 255, 255),
    "C_PANEL2": (255, 238, 216),  # warm peach buttons
    "C_PANEL2_H": (255, 216, 172),
    "C_TEXT": (44, 36, 92),  # deep indigo ink (text + outlines)
    "C_MUTED": (110, 100, 156),
    "C_ACCENT": (120, 72, 222),  # violet titles / focus
    "C_SHADOW": (184, 170, 240),  # hard offset shadow
    "C_BOARD": (176, 164, 244),  # lavender board
    "C_BOARD_L": (44, 36, 92),  # outlines
    "C_HOLE_BACK": (255, 252, 248),
    "C_TRACK": (226, 218, 250),
    "C_TOGGLE_OFF": (206, 198, 232),
}


def set_alt_style(on: bool) -> None:
    """Switches the active palette (module-level colors) and widget style."""
    global _ALT
    _ALT = on
    globals().update(_ALT_PAL if on else _BASE_PAL)


Board = List[List[int]]

# --------------------------------------------------------------------------- #
# Small helpers
# --------------------------------------------------------------------------- #


def clamp(value: float, lo: float, hi: float) -> float:
    """Limit v to the range lo..hi."""
    return lo if value < lo else hi if value > hi else value


def lerp_color(
    start: Tuple[int, int, int], end: Tuple[int, int, int], amount: float
) -> Tuple[int, int, int]:
    """Blend color a into color b by the fraction t."""
    amount = clamp(amount, 0.0, 1.0)
    return (
        int(start[0] + (end[0] - start[0]) * amount),
        int(start[1] + (end[1] - start[1]) * amount),
        int(start[2] + (end[2] - start[2]) * amount),
    )


_FONTS: Dict[Tuple[int, bool, bool], pygame.font.Font] = {}
_TEXT_CACHE: Dict[
    Tuple[str, int, Tuple[int, int, int], bool, bool], pygame.Surface
] = {}

FONT_CANDIDATES = [
    "dejavusans",
    "liberationsans",
    "notosans",
    "freesans",
    "ubuntu",
    "arial",
    "calibri",
    "tahoma",
    "verdana",
    "trebuchetms",
    "roboto",
    "opensans",
    "helveticaneue",
    "helvetica",
    "arialunicodems",
    "sfnsdisplay",
    "sfnstext",
    "lucidagrande",
    "menlo",
]
_FONT_PATHS: Optional[Tuple[Optional[str], Optional[str]]] = (
    None  # (regular, bold); None = no usable system font
)


def _font_usable(path: Optional[str]) -> bool:
    """True when the font file can render basic Latin letters correctly."""
    if not path:
        return False
    try:
        font = pygame.font.Font(path, 20)
        for char in "Aa":
            surf = font.render(char, True, (255, 255, 255))
            if surf.get_width() <= 0:
                return False
        return True
    except Exception:
        return False


ALT_FONT_CANDIDATES = [
    "poppins",
    "montserrat",
    "nunito",
    "quicksand",
    "comfortaa",
    "ubuntu",
    "notosans",
    "liberationsans",
    "freesans",
    "arial",
]
_FONT_PATHS_ALT: Optional[Tuple[Optional[str], Optional[str]]] = None


def _resolve_fonts() -> Tuple[Optional[str], Optional[str]]:
    """Returns (regular, bold) font paths for the active style."""
    global _FONT_PATHS_ALT
    if not _ALT:
        return _resolve_base_fonts()
    if _FONT_PATHS_ALT is None:
        found = None
        for name in ALT_FONT_CANDIDATES:
            try:
                regular = pygame.font.match_font(name)
            except Exception:
                regular = None
            if not _font_usable(regular):
                continue
            try:
                bold = pygame.font.match_font(name, bold=True)
            except Exception:
                bold = None
            found = (regular, bold if _font_usable(bold) else regular)
            break
        _FONT_PATHS_ALT = found if found else _resolve_base_fonts()
    return _FONT_PATHS_ALT


def _resolve_base_fonts() -> Tuple[Optional[str], Optional[str]]:
    """Finds a usable system font; scans every installed font if needed."""
    global _FONT_PATHS
    if _FONT_PATHS is not None:
        return _FONT_PATHS
    names: List[str] = list(FONT_CANDIDATES)
    try:
        names += [
            font_name
            for font_name in pygame.font.get_fonts()
            if font_name not in names
        ]
    except Exception:
        pass
    for name in names:
        try:
            regular = pygame.font.match_font(name)
        except Exception:
            regular = None
        if not _font_usable(regular):
            continue
        try:
            bold = pygame.font.match_font(name, bold=True)
        except Exception:
            bold = None
        _FONT_PATHS = (regular, bold if _font_usable(bold) else regular)
        return _FONT_PATHS
    _FONT_PATHS = (None, None)
    return _FONT_PATHS


def prep_text(text: str) -> str:
    """Hook for text preprocessing (English text needs none)."""
    return text


def get_font(size: int, bold: bool = False) -> pygame.font.Font:
    """Return a cached font of the given size and weight."""
    key = (size, bold, _ALT)
    font = _FONTS.get(key)
    if font is None:
        regular, bold_path = _resolve_fonts()
        try:
            if regular:
                font = pygame.font.Font(bold_path if bold else regular, size)
                if bold and bold_path == regular:
                    font.set_bold(True)  # no real bold file: synthesize it
            else:
                font = pygame.font.Font(None, int(size * 1.2))
        except Exception:
            font = pygame.font.Font(None, int(size * 1.2))
        _FONTS[key] = font
    return font


def render_text(
    text: str, size: int, color: Tuple[int, int, int], bold: bool = False
) -> pygame.Surface:
    """Return a cached surface with the text rendered on it."""
    key = (text, size, color, bold, _ALT)
    surface = _TEXT_CACHE.get(key)
    if surface is None:
        if len(_TEXT_CACHE) > 500:
            _TEXT_CACHE.clear()
        surface = get_font(size, bold).render(prep_text(text), True, color)
        _TEXT_CACHE[key] = surface
    return surface


def draw_text(
    surf: pygame.Surface,
    text: str,
    size: int,
    color: Tuple[int, int, int],
    pos: Tuple[int, int],
    anchor: str = "center",
    bold: bool = False,
    max_w: Optional[int] = None,
) -> pygame.Rect:
    """Draw text, shrinking the font to fit max_w when it is given."""
    if max_w is not None:
        while (
            size > 11 and get_font(size, bold).size(prep_text(text))[0] > max_w
        ):
            size -= 1
    img = render_text(text, size, color, bold)
    rect = img.get_rect()
    setattr(rect, anchor, (int(pos[0]), int(pos[1])))
    surf.blit(img, rect)
    return rect


def wrap_text(
    text: str, size: int, width: int, bold: bool = False
) -> List[str]:
    """Split text into lines no wider than width pixels."""
    font = get_font(size, bold)
    lines: List[str] = []
    for para in text.split("\n"):
        cur = ""
        for word in para.split():
            trial = (cur + " " + word).strip()
            if font.size(prep_text(trial))[0] <= width:
                cur = trial
            else:
                if cur:
                    lines.append(cur)
                cur = word
        lines.append(cur)
    return lines


def draw_panel(
    surf: pygame.Surface,
    rect: pygame.Rect,
    fill=None,
    border=None,
    radius: int = 14,
) -> None:
    """Draw a rounded panel in the active visual style."""
    fill = C_PANEL if fill is None else fill
    border = C_BOARD_L if border is None else border
    if _ALT:  # sticker look: hard offset shadow + thick ink outline
        rad = max(6, radius - 4)
        pygame.draw.rect(surf, C_SHADOW, rect.move(6, 6), border_radius=rad)
        pygame.draw.rect(surf, fill, rect, border_radius=rad)
        pygame.draw.rect(surf, border, rect, width=3, border_radius=rad)
        return
    # soft drop shadow gives the panels depth
    pygame.draw.rect(surf, C_SHADOW, rect.move(0, 6), border_radius=radius)
    pygame.draw.rect(surf, fill, rect, border_radius=radius)
    pygame.draw.rect(surf, border, rect, width=2, border_radius=radius)


def draw_title(
    surf: pygame.Surface,
    text: str,
    size: int,
    pos: Tuple[int, int],
    max_w: Optional[int] = None,
) -> None:
    """Screen title; the sticker style adds an offset shadow."""
    if _ALT:
        draw_text(
            surf,
            text,
            size,
            C_SHADOW,
            (pos[0] + 3, pos[1] + 4),
            bold=True,
            max_w=max_w,
        )
    draw_text(surf, text, size, C_ACCENT, pos, bold=True, max_w=max_w)


def draw_disc(
    surf: pygame.Surface, cx: int, cy: int, r: int, player: int
) -> None:
    """Draw a player disc centered on (cx, cy)."""
    base, dark, light = PLAYER_COLORS[player]
    if _ALT:  # flat sticker disc: ink outline, inner ring, small shine
        pygame.draw.circle(surf, C_TEXT, (cx, cy), r)
        pygame.draw.circle(surf, base, (cx, cy), r - 4)
        pygame.draw.circle(surf, dark, (cx, cy), max(2, int(r * 0.56)), 3)
        pygame.draw.circle(
            surf,
            light,
            (cx - int(r * 0.34), cy - int(r * 0.34)),
            max(2, int(r * 0.17)),
        )
        return
    pygame.draw.circle(surf, dark, (cx, cy), r)
    pygame.draw.circle(surf, base, (cx, cy), r - 3)
    pygame.draw.circle(
        surf, lerp_color(base, dark, 0.35), (cx, cy), max(2, int(r * 0.66)), 3
    )
    pygame.draw.circle(
        surf,
        light,
        (cx - int(r * 0.3), cy - int(r * 0.33)),
        max(2, int(r * 0.14)),
    )


def cell_center(row: int, col: int) -> Tuple[int, int]:
    """Return the pixel center of a board cell."""
    return (
        BOARD_X + PAD + col * CELL + CELL // 2,
        BOARD_Y + PAD + row * CELL + CELL // 2,
    )


# --------------------------------------------------------------------------- #
# Game rules (shared by local, AI, host and client modes)
# --------------------------------------------------------------------------- #


def new_board() -> Board:
    """Return an empty board (row 0 is the top row)."""
    return [[EMPTY] * COLS for _ in range(ROWS)]


def column_available(board: Board, col: int) -> bool:
    """Return True if the column exists and has room."""
    return 0 <= col < COLS and board[0][col] == EMPTY


def lowest_empty_row(board: Board, col: int) -> int:
    """Return the row a piece lands in, or -1 if full."""
    if not 0 <= col < COLS:
        return -1
    for r in range(ROWS - 1, -1, -1):
        if board[r][col] == EMPTY:
            return r
    return -1


def check_direction(
    board: Board, dr: int, dc: int
) -> Tuple[int, List[Tuple[int, int]]]:
    """Find four in a row along the step (dr, dc)."""
    for r in range(ROWS):
        for c in range(COLS):
            piece = board[r][c]
            if not piece:
                continue
            last = WIN_LENGTH - 1
            er, ec = r + last * dr, c + last * dc
            if not (0 <= er < ROWS and 0 <= ec < COLS):
                continue
            line = [(r + i * dr, c + i * dc) for i in range(WIN_LENGTH)]
            if all(board[rr][cc] == piece for rr, cc in line):
                return piece, line
    return NO_WINNER, []


def check_horizontal(board: Board):
    """Find a horizontal four in a row."""
    return check_direction(board, 0, 1)


def check_vertical(board: Board):
    """Find a vertical four in a row."""
    return check_direction(board, 1, 0)


def check_diagonal_down(board: Board):
    """Find a four in a row on a down-right diagonal."""
    return check_direction(board, 1, 1)


def check_diagonal_up(board: Board):
    """Find a four in a row on an up-right diagonal."""
    return check_direction(board, 1, -1)


def find_winner(board: Board) -> Tuple[int, List[Tuple[int, int]]]:
    """Return the winning player and cells, or (0, [])."""
    for fn in (
        check_horizontal,
        check_vertical,
        check_diagonal_down,
        check_diagonal_up,
    ):
        piece, cells = fn(board)
        if piece:
            return piece, cells
    return NO_WINNER, []


def other_player(player: int) -> int:
    """Return the opponent of the given player."""
    return PLAYER_ONE + PLAYER_TWO - player


def board_full(board: Board) -> bool:
    """Return True when every column is full."""
    return all(board[0][c] != EMPTY for c in range(COLS))


def is_draw(board: Board) -> bool:
    """Return True when the board is full and nobody won."""
    return board_full(board) and find_winner(board)[0] == NO_WINNER


class Game:
    """Authoritative game state. Row 0 is the top row."""

    def __init__(self) -> None:
        """Create a new game in its starting state."""
        self.board: Board = new_board()
        self.current = PLAYER_ONE
        self.winner = NO_WINNER
        self.win_cells: List[Tuple[int, int]] = []
        self.draw = False
        self.moves = 0
        self.last: Optional[Tuple[int, int]] = None

    def reset(self) -> None:
        """Return the game to its starting state."""
        self.board = new_board()
        self.current = PLAYER_ONE
        self.winner = NO_WINNER
        self.win_cells = []
        self.draw = False
        self.moves = 0
        self.last = None

    @property
    def over(self) -> bool:
        """Return True once somebody won or the board is full."""
        return self.winner != NO_WINNER or self.draw

    def switch_turn(self) -> None:
        """Give the move to the other player."""
        self.current = other_player(self.current)

    def validate(self, player: Any, col: Any) -> Optional[str]:
        """Return an error message for a bad move, else None."""
        if self.over:
            return "The game is already over."
        if player != self.current:
            return "It's not your turn."
        if (
            not isinstance(col, int)
            or isinstance(col, bool)
            or not 0 <= col < COLS
        ):
            return "Invalid column."
        if not column_available(self.board, col):
            return "That column is full."
        return None

    def drop(self, player: int, col: int) -> int:
        """Drop a piece, update the result and return its row."""
        row = lowest_empty_row(self.board, col)
        self.board[row][col] = player
        self.moves += 1
        self.last = (row, col)
        winner, cells = find_winner(self.board)
        if winner:
            self.winner, self.win_cells = winner, cells
        elif is_draw(self.board):
            self.draw = True
        else:
            self.switch_turn()
        return row

    def to_dict(self) -> Dict[str, Any]:
        """Return the game state as a JSON-friendly dict."""
        return {
            "board": self.board,
            "current": self.current,
            "winner": self.winner,
            "win_cells": [list(c) for c in self.win_cells],
            "draw": self.draw,
            "moves": self.moves,
            "last": list(self.last) if self.last else None,
        }

    def load(self, data: Dict[str, Any]) -> None:
        """Load and validate a game state from a dict."""
        board = [[int(value) for value in row] for row in data["board"]]
        if (
            len(board) != ROWS
            or any(len(r) != COLS for r in board)
            or any(
                value not in (EMPTY, PLAYER_ONE, PLAYER_TWO)
                for r in board
                for value in r
            )
        ):
            raise ValueError("bad board")
        self.board = board
        self.current = (
            PLAYER_ONE if int(data["current"]) == PLAYER_ONE else PLAYER_TWO
        )
        self.winner = int(data["winner"])
        self.win_cells = [
            (int(cell_row), int(cell_col))
            for cell_row, cell_col in data["win_cells"]
        ]
        self.draw = bool(data["draw"])
        self.moves = int(data["moves"])
        last = data.get("last")
        self.last = (int(last[0]), int(last[1])) if last else None


# --------------------------------------------------------------------------- #
# AI opponent (heuristic, fast)
# --------------------------------------------------------------------------- #


def would_win(board: Board, col: int, player: int) -> bool:
    """Return True if dropping in col wins for player."""
    r = lowest_empty_row(board, col)
    if r < 0:
        return False
    board[r][col] = player
    won = find_winner(board)[0] == player
    board[r][col] = EMPTY
    return won


def _window_score(window: List[int], me: int, opp: int) -> int:
    """Score one four-cell window for the AI."""
    my_count, opp_count, empty_count = (
        window.count(me),
        window.count(opp),
        window.count(EMPTY),
    )
    if my_count == WIN_LENGTH:
        return SCORE_FOUR
    if my_count == WIN_LENGTH - 1 and empty_count == 1:
        return SCORE_THREE
    if my_count == PAIR_LENGTH and empty_count == PAIR_LENGTH:
        return SCORE_PAIR
    if opp_count == WIN_LENGTH - 1 and empty_count == 1:
        return SCORE_BLOCK
    return 0


def evaluate_board(board: Board, me: int, opp: int) -> int:
    """Return a heuristic score of the board for me."""
    score = 0
    mid = COLS // 2
    for r in range(ROWS):
        if board[r][mid] == me:
            score += SCORE_CENTER
        elif board[r][mid] == opp:
            score -= SCORE_CENTER
    for dr, dc in DIRECTIONS:
        for r in range(ROWS):
            for c in range(COLS):
                er, ec = r + (WIN_LENGTH - 1) * dr, c + (WIN_LENGTH - 1) * dc
                if 0 <= er < ROWS and 0 <= ec < COLS:
                    score += _window_score(
                        [
                            board[r + i * dr][c + i * dc]
                            for i in range(WIN_LENGTH)
                        ],
                        me,
                        opp,
                    )
    return score


def ai_choose_move(board_in: Board, me: int) -> int:
    """Pick a column for the computer player."""
    board = [row[:] for row in board_in]
    opp = other_player(me)
    valid = [c for c in range(COLS) if column_available(board, c)]
    if not valid:
        return NO_MOVE
    for c in valid:  # 1. win now
        if would_win(board, c, me):
            return c
    for c in valid:  # 2. block the human's win
        if would_win(board, c, opp):
            return c
    best_col, best_score = valid[0], WORST_SCORE
    for c in valid:  # 3. heuristic with 2-ply look-ahead
        r = lowest_empty_row(board, c)
        board[r][c] = me
        score = float(evaluate_board(board, me, opp))
        if r > 0 and would_win(board, c, opp):
            score -= LOSE_PENALTY  # avoid handing the opponent a win
        reply_best = None
        for oc in range(COLS):
            orow = lowest_empty_row(board, oc)
            if orow < 0:
                continue
            board[orow][oc] = opp
            reply_score = evaluate_board(board, opp, me)
            board[orow][oc] = EMPTY
            reply_best = (
                reply_score
                if reply_best is None
                else max(reply_best, reply_score)
            )
        if reply_best is not None:
            score -= REPLY_WEIGHT * reply_best
        board[r][c] = EMPTY
        score += random.random() * NOISE_WEIGHT
        if score > best_score:
            best_col, best_score = c, score
    return best_col


# --------------------------------------------------------------------------- #
# Networking (TCP, newline-delimited JSON, background threads + event queue)
# --------------------------------------------------------------------------- #


def get_local_ip() -> str:
    """Return this computer's local network IP address."""
    try:
        probe = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        probe.connect(PROBE_ADDRESS)  # no packet is sent for UDP connect
        ip = probe.getsockname()[0]
        probe.close()
        return ip
    except OSError:
        try:
            return socket.gethostbyname(socket.gethostname())
        except OSError:
            return "127.0.0.1"


def describe_os_error(exc: OSError) -> str:
    """Turn an OSError into a short readable reason."""
    if exc.errno in ERRNO_PORT_IN_USE:
        return "that port is already in use"
    if exc.errno in ERRNO_PERMISSION:
        return "permission denied (choose a port above 1024)"
    return exc.strerror or str(exc)


class Network:
    """Owns the sockets. Network threads only push tuples into `events`."""

    def __init__(self) -> None:
        """Create the queue, locks and thread list."""
        self.events: "queue.Queue[tuple]" = queue.Queue()
        self.stop = threading.Event()
        self.lock = threading.Lock()
        self.send_lock = threading.Lock()
        self.conn: Optional[socket.socket] = None
        self.listener: Optional[socket.socket] = None
        self.threads: List[threading.Thread] = []

    @property
    def connected(self) -> bool:
        """Return True while a connection is open."""
        with self.lock:
            return self.conn is not None

    def start_host(self, port: int) -> None:
        """Start listening for a guest on the given port."""
        self._spawn(self._host_loop, (port,))

    def start_connect(self, host: str, port: int) -> None:
        """Start connecting to a host in the background."""
        self._spawn(self._connect_loop, (host, port))

    def _spawn(self, fn, args) -> None:
        """Run fn(*args) in a daemon thread."""
        thread = threading.Thread(target=fn, args=args, daemon=True)
        self.threads.append(thread)
        thread.start()

    def _host_loop(self, port: int) -> None:
        """Accept one guest connection and reject others."""
        srv = None
        try:
            srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            if sys.platform != "win32":
                srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            srv.bind((BIND_HOST, port))
            srv.listen(LISTEN_BACKLOG)
            srv.settimeout(SOCKET_TIMEOUT)
        except OSError as exc:
            if srv:
                srv.close()
            self.events.put(
                (
                    "error",
                    f"Could not start the server on port {port}: "
                    f"{describe_os_error(exc)}.",
                )
            )
            return
        self.listener = srv
        self.events.put(("listening", port))
        while not self.stop.is_set():
            try:
                conn, addr = srv.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            with self.lock:
                busy = self.conn is not None
            if busy:
                try:
                    conn.sendall(REJECT_MESSAGE.encode("utf-8"))
                except OSError:
                    pass
                conn.close()
                continue
            self._attach(conn)
            self.events.put(("accepted", addr[0]))
        try:
            srv.close()
        except OSError:
            pass

    def _connect_loop(self, host: str, port: int) -> None:
        """Try to connect to the host and report errors."""
        try:
            sock = socket.create_connection(
                (host, port), timeout=CONNECT_TIMEOUT
            )
        except socket.gaierror:
            self.events.put(
                (
                    "error",
                    f"Could not find a computer named '{host}'. "
                    "Check the address.",
                )
            )
        except socket.timeout:
            self.events.put(
                (
                    "error",
                    "Connection timed out. Check the IP address and port, "
                    "and make sure the host's firewall / "
                    "router allows the connection.",
                )
            )
        except ConnectionRefusedError:
            self.events.put(
                (
                    "error",
                    "Connection refused. Make sure the host is running "
                    "the game and the port is correct.",
                )
            )
        except OSError as exc:
            self.events.put(
                ("error", f"Could not connect: {describe_os_error(exc)}.")
            )
        else:
            if self.stop.is_set():
                sock.close()
                return
            self._attach(sock)
            self.events.put(("connected",))

    def _attach(self, sock: socket.socket) -> None:
        """Adopt a connected socket and start reading it."""
        sock.settimeout(SOCKET_TIMEOUT)
        try:
            sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except OSError:
            pass
        with self.lock:
            self.conn = sock
        self._spawn(self._reader, (sock,))

    def _reader(self, sock: socket.socket) -> None:
        """Read newline-delimited JSON messages from sock."""
        buf = b""
        reason = "The other player disconnected."
        while not self.stop.is_set():
            try:
                data = sock.recv(RECV_SIZE)
            except socket.timeout:
                continue
            except OSError as exc:
                reason = f"Connection lost: {describe_os_error(exc)}."
                break
            if not data:
                break
            buf += data
            if len(buf) > MAX_BUFFER:
                reason = "Received invalid data from the other player."
                break
            while b"\n" in buf:  # message framing: one JSON document per line
                line, buf = buf.split(b"\n", 1)
                if not line.strip():
                    continue
                try:
                    msg = json.loads(line.decode("utf-8"))
                except (ValueError, UnicodeDecodeError):
                    continue
                if isinstance(msg, dict):
                    self.events.put(("msg", msg))
        with self.lock:
            current = self.conn is sock
            if current:
                self.conn = None
        try:
            sock.close()
        except OSError:
            pass
        if current and not self.stop.is_set():
            self.events.put(("disconnected", reason))

    def send(self, msg: Dict[str, Any]) -> bool:
        """Send one JSON message; return True on success."""
        with self.lock:
            sock = self.conn
        if sock is None:
            return False
        data = (json.dumps(msg) + "\n").encode("utf-8")
        try:
            with self.send_lock:
                sock.sendall(data)
            return True
        except OSError:
            return False

    def close(self) -> None:
        """Stop all threads and close every socket."""
        self.stop.set()
        with self.lock:
            sock, self.conn = self.conn, None
        if sock is not None:
            try:
                sock.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass
            try:
                sock.close()
            except OSError:
                pass
        if self.listener is not None:
            try:
                self.listener.close()
            except OSError:
                pass
        for thread in self.threads:
            if thread is not threading.current_thread():
                thread.join(timeout=JOIN_TIMEOUT)


# --------------------------------------------------------------------------- #
# Settings and procedural audio
# --------------------------------------------------------------------------- #


class Settings:
    """User options for sound and display."""

    def __init__(self) -> None:
        """Set the default option values."""
        self.master = 0.8
        self.music = 0.5
        self.sfx = 0.8
        self.anim = 1.0
        self.res = 1
        self.fullscreen = False
        self.fps = 60
        self.particles = True


class Audio:
    """Generate every sound with math; stay silent without audio."""

    def __init__(self, settings: Settings) -> None:
        """Build the sounds and start the music if possible."""
        self.settings = settings
        self.enabled = False
        self.sounds: Dict[str, pygame.mixer.Sound] = {}
        self.music: Optional[pygame.mixer.Sound] = None
        self.rate, self.channels = 22050, 1
        try:
            if not pygame.mixer.get_init():
                pygame.mixer.init(22050, -16, 1, 512)
            info = pygame.mixer.get_init()
            if info is None or info[1] != -16:
                return
            self.rate, _, self.channels = info
            self.sounds["click"] = self._make(
                self._tone(760, 0.07, 0.45, harm=0.3)
            )
            self.sounds["drop"] = self._make(
                self._tone(190, 0.16, 0.8, slide=-90, harm=0.5)
            )
            self.sounds["error"] = self._make(
                self._tone(130, 0.18, 0.6, harm=0.9)
            )
            self.sounds["win"] = self._make(
                sum(
                    (
                        self._tone(freq, 0.16, 0.5, harm=0.3)
                        for freq in (523, 659, 784, 1047)
                    ),
                    [],
                )
            )
            self.sounds["lose"] = self._make(
                sum(
                    (
                        self._tone(freq, 0.2, 0.5, harm=0.3)
                        for freq in (392, 330, 262)
                    ),
                    [],
                )
            )
            self.music = self._make(self._build_music())
            self.enabled = True
            self.music.play(-1)
            self.apply_volumes()
        except Exception:
            self.enabled = False
            self.sounds = {}
            self.music = None

    def _tone(
        self,
        freq: float,
        dur: float,
        vol: float = 0.5,
        slide: float = 0.0,
        harm: float = 0.0,
    ) -> List[float]:
        """Return samples for a short decaying tone."""
        count = max(1, int(self.rate * dur))
        out: List[float] = []
        ph = 0.0
        attack = self.rate * 0.004
        for i in range(count):
            progress = i / count
            ph += 2 * math.pi * (freq + slide * progress) / self.rate
            env = (1 - progress) ** 2 * min(1.0, i / attack)
            out.append((math.sin(ph) + harm * math.sin(2 * ph)) * env * vol)
        return out

    def _build_music(self) -> List[float]:
        """Return samples for the looping background music."""
        notes = [
            220,
            262,
            330,
            262,
            175,
            220,
            262,
            220,
            262,
            330,
            392,
            330,
            196,
            247,
            294,
            247,
        ]
        out: List[float] = []
        note_len = int(self.rate * 0.5)
        for freq in notes:
            for i in range(note_len):
                progress = i / note_len
                env = math.sin(math.pi * progress) ** 1.5
                ph = 2 * math.pi * freq * i / self.rate
                out.append(
                    (math.sin(ph) * 0.6 + math.sin(ph * 0.5) * 0.4) * env * 0.5
                )
        return out

    def _make(self, samples: List[float]) -> pygame.mixer.Sound:
        """Convert float samples into a pygame Sound."""
        data = array("h")
        for sample in samples:
            value = int(clamp(sample, -1.0, 1.0) * 32767)
            for _ in range(self.channels):
                data.append(value)
        return pygame.mixer.Sound(buffer=data.tobytes())

    def apply_volumes(self) -> None:
        """Apply the volume settings to the music."""
        if self.enabled and self.music is not None:
            self.music.set_volume(
                self.settings.master * self.settings.music * 0.5
            )

    def play(self, name: str) -> None:
        """Play the named sound effect."""
        if not self.enabled:
            return
        sound = self.sounds.get(name)
        if sound is not None:
            try:
                sound.set_volume(self.settings.master * self.settings.sfx)
                sound.play()
            except pygame.error:
                pass


# --------------------------------------------------------------------------- #
# UI widgets
# --------------------------------------------------------------------------- #


class Button:
    """A clickable button."""

    def __init__(
        self,
        rect: Tuple[int, int, int, int],
        text: str,
        accent=C_ACCENT,
        size: int = 26,
    ) -> None:
        """Create a button with a rectangle and a label."""
        self.rect = pygame.Rect(rect)
        self.text = text
        self.accent = accent
        self.size = size
        self.enabled = True
        self.hover = 0.0
        self.dy = 0  # vertical text offset

    def update(self, mouse: Tuple[float, float], dt: float) -> None:
        """Animate the hover effect."""
        target = (
            1.0 if (self.enabled and self.rect.collidepoint(mouse)) else 0.0
        )
        self.hover += (target - self.hover) * min(1.0, dt * 14)

    def hit(self, pos: Tuple[float, float]) -> bool:
        """Return True if pos is on this enabled button."""
        return self.enabled and self.rect.collidepoint(pos)

    def draw(self, surf: pygame.Surface) -> None:
        """Draw the button in the active visual style."""
        hover = self.hover
        if _ALT:  # sticker button: presses into its hard shadow on hover
            fill = lerp_color(C_PANEL2, C_PANEL2_H, hover)
            if self.accent == C_GREEN:
                fill = lerp_color((214, 248, 232), (176, 238, 208), hover)
            elif self.accent == C_RED:
                fill = lerp_color((255, 224, 228), (255, 196, 206), hover)
            elif self.accent == C_ACCENT:
                fill = lerp_color((228, 216, 252), (204, 186, 250), hover)
            if not self.enabled:
                fill = (238, 234, 244)
            offset = int(3 * hover)
            body = self.rect.move(offset, offset)
            pygame.draw.rect(
                surf, C_SHADOW, self.rect.move(5, 5), border_radius=10
            )
            pygame.draw.rect(surf, fill, body, border_radius=10)
            pygame.draw.rect(
                surf,
                C_TEXT if self.enabled else (176, 170, 200),
                body,
                width=3,
                border_radius=10,
            )
            draw_text(
                surf,
                self.text,
                self.size,
                C_TEXT if self.enabled else C_MUTED,
                (body.centerx, body.centery + self.dy),
                bold=True,
                max_w=body.w - 20,
            )
            return
        r = self.rect.inflate(
            int(8 * hover), int(8 * hover)
        )  # subtle grow-on-hover effect
        # soft button shadow
        pygame.draw.rect(surf, C_SHADOW, r.move(0, 4), border_radius=10)
        base = (
            lerp_color(C_PANEL2, C_PANEL2_H, hover)
            if self.enabled
            else (234, 238, 246)
        )
        pygame.draw.rect(surf, base, r, border_radius=10)
        border = (
            lerp_color(C_BOARD_L, self.accent, hover)
            if self.enabled
            else (206, 212, 226)
        )
        pygame.draw.rect(surf, border, r, width=2, border_radius=10)
        draw_text(
            surf,
            self.text,
            self.size,
            C_TEXT if self.enabled else C_MUTED,
            r.center,
            bold=True,
            max_w=r.w - 20,
        )


class TextInput:
    """A single-line text field."""

    def __init__(
        self,
        rect: Tuple[int, int, int, int],
        text: str = "",
        max_len: int = 32,
        allowed: Optional[str] = None,
        placeholder: str = "",
    ) -> None:
        """Create a text field with optional limits."""
        self.rect = pygame.Rect(rect)
        self.text = text
        self.max_len = max_len
        self.allowed = allowed
        self.placeholder = placeholder
        self.active = False

    def handle_key(self, event: pygame.event.Event) -> None:
        """Edit the text from a key press."""
        if not self.active:
            return
        if event.key == pygame.K_BACKSPACE:
            self.text = self.text[:-1]
        elif (
            event.unicode
            and event.unicode.isprintable()
            and len(self.text) < self.max_len
        ):
            if self.allowed is None or event.unicode in self.allowed:
                self.text += event.unicode

    def draw(
        self, surf: pygame.Surface, label: str, blink_time: float
    ) -> None:
        """Draw the field, its label and the caret."""
        draw_text(
            surf,
            label,
            20,
            C_MUTED,
            (self.rect.x, self.rect.y - 6),
            anchor="bottomleft",
            max_w=self.rect.w,
        )
        if _ALT and self.active:
            pygame.draw.rect(
                surf, C_SHADOW, self.rect.move(4, 4), border_radius=8
            )
        pygame.draw.rect(
            surf, C_WHITE, self.rect, border_radius=8
        )  # white input field
        pygame.draw.rect(
            surf,
            C_ACCENT if self.active else C_BOARD_L,
            self.rect,
            width=3 if _ALT else 2,
            border_radius=8,
        )
        img = render_text(
            self.text or self.placeholder,
            24,
            C_TEXT if self.text else (160, 172, 195),
        )
        clip = surf.get_clip()
        surf.set_clip(self.rect.inflate(-16, -4))
        text_x = self.rect.x + 12
        if img.get_width() > self.rect.w - 28:
            text_x = self.rect.right - 14 - img.get_width()
        surf.blit(img, (text_x, self.rect.centery - img.get_height() // 2))
        if self.active and int(blink_time * 2) % 2 == 0:
            cx = min(
                text_x
                + (
                    render_text(self.text, 24, C_TEXT).get_width()
                    if self.text
                    else 0
                ),
                self.rect.right - 10,
            )
            pygame.draw.line(
                surf,
                C_ACCENT,
                (cx + 2, self.rect.y + 10),
                (cx + 2, self.rect.bottom - 10),
                2,
            )
        surf.set_clip(clip)


class FallingDisc:
    """A disc animating down into its cell."""

    def __init__(
        self, row: int, col: int, player: int, gravity: float, bounce: bool
    ) -> None:
        """Set up a disc that falls into row, col."""
        self.row, self.col, self.player = row, col, player
        self.x, self.target = cell_center(row, col)
        self.y = float(BOARD_Y - 44)
        self.vy = 0.0
        self.g = gravity
        self.bounce = bounce
        self.bounced = False
        self.hit = False
        self.hit_handled = False
        self.done = False

    def update(self, dt: float) -> None:
        """Advance the fall by dt seconds."""
        self.vy += self.g * dt
        self.y += self.vy * dt
        if self.y >= self.target:
            self.y = float(self.target)
            self.hit = True
            if self.bounce and not self.bounced and self.vy > 350:
                self.vy = -self.vy * 0.28
                self.bounced = True
            else:
                self.done = True


# --------------------------------------------------------------------------- #
# Application
# --------------------------------------------------------------------------- #

HOWTO = [
    ("h", "The Goal"),
    (
        "p",
        "Connect four of your discs in a straight line - sideways, up "
        "and down, or diagonally - before your rival does. You take "
        "turns sliding a disc into any of the 7 columns, and it drops "
        "to the lowest free slot. If every slot fills up and nobody "
        "has four in a row, the round ends in a tie. Coral (Player 1) "
        "always moves first.",
    ),
    ("h", "Playing the Game"),
    (
        "p",
        "Hover over a column and click to drop your disc. Prefer the "
        "keyboard? Press 1-7, or steer with the Left/Right arrows and "
        "confirm with Enter. Esc pauses the game and F11 switches full "
        "screen on or off.",
    ),
    ("h", "Hosting a Room"),
    (
        "p",
        "Open the Create Room tab, pick a port (5555 by default) and "
        "press Open Room. Your address appears in the room lobby - "
        "send it to your friend. The host controls Coral, the guest "
        "controls Mint, and the host's game double-checks every move.",
    ),
    ("h", "Joining a Room"),
    (
        "p",
        "Open the Join Room tab, enter the host's address and port, "
        "then press Enter Room. On the same Wi-Fi or local network, "
        "use the host's local IP (for example 192.168.1.20). To test "
        "on a single computer, open two windows and connect one of "
        "them to 127.0.0.1.",
    ),
    ("h", "Playing Across the Internet"),
    (
        "p",
        "Rooms work out of the box on a shared local network. For "
        "internet play, the host's router has to forward the chosen "
        "TCP port to the host's computer, and the guest must connect "
        "to the host's public IP (or both players can join the same "
        "VPN, such as Tailscale or ZeroTier). Many home and mobile "
        "connections block incoming traffic or share one public "
        "address (CGNAT), and your firewall might need to let Python "
        "through - so internet play can't be guaranteed on every "
        "network.",
    ),
]

# Settings screen layout: mixer panel on the left, tile grid on the right
SOUND_PANEL = pygame.Rect(90, 110, 470, 480)
FADERS = [("Master", "master"), ("Music", "music"), ("Effects", "sfx")]
FADER_TOP, FADER_BOT = 215, 495
SETTING_TILES = {
    "res": pygame.Rect(600, 110, 285, 150),
    "fps": pygame.Rect(905, 110, 285, 150),
    "fullscreen": pygame.Rect(600, 280, 285, 150),
    "particles": pygame.Rect(905, 280, 285, 150),
    "anim": pygame.Rect(600, 450, 590, 140),
}
TILE_NAMES = {
    "res": "Window Size",
    "fps": "Frame Rate",
    "fullscreen": "Full Screen",
    "particles": "Sparkles",
    "anim": "Motion Level",
}
TILE_TINTS = {
    "res": (255, 238, 216),
    "fps": (214, 248, 232),
    "fullscreen": (255, 224, 228),
    "particles": (228, 216, 252),
    "anim": (255, 247, 205),
}
ANIM_X0, ANIM_W = 640, 400

# Self-playing demo board on the main menu
DEMO_CELL, DEMO_PAD, DEMO_R = 56, 12, 24
DEMO_W, DEMO_H = (
    COLS * DEMO_CELL + 2 * DEMO_PAD,
    ROWS * DEMO_CELL + 2 * DEMO_PAD,
)
DEMO_X, DEMO_Y = 130, 215
DEMO_DROP_T = 0.42


class App:
    """The whole application: screens, input and main loop."""

    def __init__(self) -> None:
        """Initialise pygame, surfaces and game state."""
        pygame.mixer.pre_init(22050, -16, 1, 512)
        pygame.init()
        pygame.display.set_caption("CONNECT 4 ONLINE")
        self.settings = Settings()
        self.window: pygame.Surface = pygame.display.set_mode(
            RESOLUTIONS[self.settings.res], pygame.RESIZABLE
        )
        self.canvas = pygame.Surface((BASE_W, BASE_H)).convert()
        self.scale_buf: Optional[pygame.Surface] = None
        self.view = (1.0, 0, 0)
        self.clock = pygame.time.Clock()
        self.audio = Audio(self.settings)
        self.running = True
        self.t = 0.0
        self.mouse: Tuple[float, float] = (0, 0)

        self._init_surfaces()

        self._init_state()

        self._init_widgets()
        self.go("menu")

    def _init_surfaces(self) -> None:
        """Pre-render backgrounds, board surfaces and overlays."""
        self.bg = self._make_background()
        self.bg_alt = self._make_background(True)
        self.bg_particles = [
            [
                random.uniform(0, BASE_W),
                random.uniform(0, BASE_H),
                random.uniform(2, 6),
                random.uniform(8, 30),
                random.uniform(0, 6.28),
                random.choice([C_RED, C_MINT, C_BOARD_L]),
            ]
            for _ in range(55)
        ]
        self.fx: List[List[Any]] = []
        self.board_surf = self._make_board_surface()
        self.board_surf_alt = self._make_board_surface(True)
        self.ghosts = {
            player: self._make_ghost(player)
            for player in (PLAYER_ONE, PLAYER_TWO)
        }
        set_alt_style(True)
        self.ghosts_alt = {
            player: self._make_ghost(player)
            for player in (PLAYER_ONE, PLAYER_TWO)
        }
        set_alt_style(False)
        self.demo_board_surf = self._make_demo_board()
        self.demo_game = Game()
        self.demo_drop: Optional[List[Any]] = (
            None  # [row, col, player, elapsed]
        )
        self.demo_wait = 0.8
        self.col_hl = pygame.Surface((CELL, BOARD_H), pygame.SRCALPHA)
        pygame.draw.rect(
            self.col_hl,
            (255, 255, 255, 90),
            self.col_hl.get_rect(),
            border_radius=12,
        )  # soft column highlight
        self.dim = pygame.Surface((BASE_W, BASE_H), pygame.SRCALPHA)
        self.dim.fill((232, 240, 252, 205))
        self.dim_light = pygame.Surface((BASE_W, BASE_H), pygame.SRCALPHA)
        self.dim_light.fill((232, 240, 252, 150))

    def _init_state(self) -> None:
        """Set the initial game and lobby state."""
        self.state = "menu"
        self.game = Game()
        self.mode = "local"
        self.my_player: Optional[int] = None
        self.names = ["Player 1", "Player 2"]
        self.net: Optional[Network] = None
        self.anim: Optional[FallingDisc] = None
        self.pending = False
        self.paused = False
        self.end_t = 0.0
        self.ai_timer = 0.0
        self.sel_col: Optional[int] = None
        self.my_name = "Player"
        self.result_hidden = False
        self._howto_cache: Optional[Tuple[int, List[Tuple[str, str]]]] = None
        self.rematch_me = False
        self.rematch_opp = False
        self.error: Optional[Tuple[str, str, str]] = None
        self.toast_msg: Optional[Tuple[str, float]] = None
        self.drag: Optional[str] = None
        self.lobby_mode = "join"
        self.local_ip = "127.0.0.1"
        self.port = DEFAULT_PORT
        self.target_ip = ""
        self.wait_status = ""
        self.opp_name: Optional[str] = None
        self.start_at: Optional[float] = None

    def _init_widgets(self) -> None:
        """Create the text inputs and buttons."""
        cx = BASE_W // 2
        self.in_name = TextInput(
            (254, 312, 290, 46), "Player", MAX_NAME, placeholder="Player name"
        )
        self.in_ip = TextInput(
            (254, 422, 472, 46),
            "127.0.0.1",
            45,
            allowed=HOST_CHARS,
            placeholder="e.g. 192.168.1.20",
        )
        self.in_port = TextInput(
            (564, 312, 162, 46), str(DEFAULT_PORT), 5, allowed="0123456789"
        )
        self.err_btn = Button((cx - 100, 430, 200, 50), "OK")
        self.game_btns = {
            "pause": Button((40, 330, 250, 46), "Pause Game", size=22),
            "again": Button((cx - 130, 400, 260, 46), "Rematch", C_GREEN, 22),
            "rmenu": Button(
                (cx - 130, 454, 260, 46), "Quit to Menu", C_RED, 22
            ),
            "view": Button(
                (cx - 130, 508, 260, 46), "Inspect Board", C_ACCENT, 22
            ),
            "showres": Button(
                (40, 388, 250, 40), "Show Match Result", C_ACCENT, 18
            ),
        }
        self.pause_btns = {
            "resume": Button((cx - 170, 292, 340, 54), "Keep Playing"),
            "restart": Button((cx - 170, 362, 340, 54), "New Round"),
            "pmenu": Button((cx - 170, 432, 340, 54), "Quit to Menu", C_RED),
        }
        self.buttons: Dict[str, Button] = {}

    # ---- pre-rendered surfaces ------------------------------------------- #
    def _make_background(self, alt: bool = False) -> pygame.Surface:
        """Render the gradient background surface."""
        pal = _ALT_PAL if alt else _BASE_PAL
        top, bot = pal["C_BG_TOP"], pal["C_BG_BOT"]
        surface = pygame.Surface((BASE_W, BASE_H)).convert()
        for line_y in range(BASE_H):
            pygame.draw.line(
                surface,
                lerp_color(top, bot, line_y / BASE_H),
                (0, line_y),
                (BASE_W, line_y),
            )
        if alt:  # faint notebook-style grid
            grid = pygame.Surface((BASE_W, BASE_H), pygame.SRCALPHA)
            for line_x in range(0, BASE_W, 48):
                pygame.draw.line(
                    grid, (150, 130, 220, 30), (line_x, 0), (line_x, BASE_H)
                )
            for line_y in range(0, BASE_H, 48):
                pygame.draw.line(
                    grid, (150, 130, 220, 30), (0, line_y), (BASE_W, line_y)
                )
            surface.blit(grid, (0, 0))
        return surface

    def _make_board_surface(self, alt: bool = False) -> pygame.Surface:
        """Render the board with transparent holes."""
        surface = pygame.Surface((BOARD_W, BOARD_H), pygame.SRCALPHA)
        if alt:  # lavender board with thick ink outline
            ink = _ALT_PAL["C_TEXT"]
            pygame.draw.rect(
                surface,
                _ALT_PAL["C_BOARD"],
                (0, 0, BOARD_W, BOARD_H),
                border_radius=14,
            )
            pygame.draw.rect(
                surface,
                ink,
                (0, 0, BOARD_W, BOARD_H),
                width=4,
                border_radius=14,
            )
            for r in range(ROWS):
                for c in range(COLS):
                    cx, cy = (
                        PAD + c * CELL + CELL // 2,
                        PAD + r * CELL + CELL // 2,
                    )
                    pygame.draw.circle(surface, (0, 0, 0, 0), (cx, cy), HOLE_R)
                    pygame.draw.circle(
                        surface, ink + (255,), (cx, cy), HOLE_R + 1, 3
                    )
            return surface
        # soft board shadow
        pygame.draw.rect(
            surface,
            (110, 140, 190, 110),
            (0, 6, BOARD_W, BOARD_H),
            border_radius=20,
        )
        pygame.draw.rect(
            surface, C_BOARD, (0, 0, BOARD_W, BOARD_H), border_radius=20
        )
        pygame.draw.rect(
            surface,
            C_BOARD_L,
            (0, 0, BOARD_W, BOARD_H),
            width=2,
            border_radius=20,
        )
        for r in range(ROWS):
            for c in range(COLS):
                cx, cy = PAD + c * CELL + CELL // 2, PAD + r * CELL + CELL // 2
                pygame.draw.circle(surface, (0, 0, 0, 0), (cx, cy), HOLE_R)
                pygame.draw.circle(
                    surface, (96, 138, 204, 255), (cx, cy), HOLE_R + 1, 2
                )
        return surface

    def _make_ghost(self, player: int) -> pygame.Surface:
        """Render the translucent preview disc."""
        surface = pygame.Surface(
            (DISC_R * 2 + 4, DISC_R * 2 + 4), pygame.SRCALPHA
        )
        draw_disc(surface, DISC_R + 2, DISC_R + 2, DISC_R, player)
        surface.set_alpha(150)
        return surface

    # ---- display ---------------------------------------------------------- #
    def apply_display(self) -> None:
        """Create the window for the current settings."""
        if self.settings.fullscreen:
            self.window = pygame.display.set_mode((0, 0), pygame.FULLSCREEN)
        else:
            self.window = pygame.display.set_mode(
                RESOLUTIONS[self.settings.res], pygame.RESIZABLE
            )
        self.scale_buf = None

    def compute_view(self) -> None:
        """Work out how the canvas is scaled in the window."""
        ww, wh = self.window.get_size()
        sc = min(ww / BASE_W, wh / BASE_H)
        vw, vh = max(1, int(BASE_W * sc)), max(1, int(BASE_H * sc))
        self.view = (sc, (ww - vw) // 2, (wh - vh) // 2)

    def to_virtual(self, pos: Tuple[int, int]) -> Tuple[float, float]:
        """Convert window coordinates to canvas coordinates."""
        sc, ox, oy = self.view
        return (pos[0] - ox) / sc, (pos[1] - oy) / sc

    def present(self) -> None:
        """Scale the canvas onto the window and show it."""
        sc, ox, oy = self.view
        self.window.fill((0, 0, 0))
        vw, vh = max(1, int(BASE_W * sc)), max(1, int(BASE_H * sc))
        if (vw, vh) == (BASE_W, BASE_H):
            self.window.blit(self.canvas, (ox, oy))
        else:
            try:
                if self.scale_buf is None or self.scale_buf.get_size() != (
                    vw,
                    vh,
                ):
                    self.scale_buf = pygame.Surface((vw, vh)).convert()
                pygame.transform.smoothscale(
                    self.canvas, (vw, vh), self.scale_buf
                )
                self.window.blit(self.scale_buf, (ox, oy))
            except (ValueError, pygame.error):
                self.window.blit(
                    pygame.transform.scale(self.canvas, (vw, vh)), (ox, oy)
                )
        pygame.display.flip()

    # ---- state / navigation ---------------------------------------------- #
    def go(self, state: str) -> None:
        """Switch to a screen and build its buttons."""
        self.state = state
        if state == "lobby":
            pygame.key.set_repeat(400, 35)
        else:
            pygame.key.set_repeat()
        cx = BASE_W // 2
        if state != "game":
            self.paused = False
        if state == "menu":
            self._make_menu_buttons()
        elif state == "settings":
            self._make_settings_buttons(cx)
        elif state == "howto":
            self._make_howto_buttons(cx)
        elif state == "lobby":
            self._make_lobby_buttons()
        elif state == "waiting":
            self._make_waiting_buttons(cx)

    def _make_menu_buttons(self) -> None:
        """Create the main menu buttons."""
        gx, gy, tw, th, gap = (
            600,
            215,
            268,
            120,
            14,
        )  # 2 x 2 game-mode tiles
        sw, sh = 174, 92  # row of 3 small buttons below
        sy = gy + 2 * th + 2 * gap
        self.buttons = {
            "play_online": Button(
                (gx, gy, tw, th), "Play Online", C_ACCENT, 30
            ),
            "join": Button(
                (gx + tw + gap, gy, tw, th), "Join Game", C_ACCENT, 30
            ),
            "local": Button(
                (gx, gy + th + gap, tw, th), "Local 2 Players", C_GREEN, 30
            ),
            "ai": Button(
                (gx + tw + gap, gy + th + gap, tw, th),
                "Vs Computer",
                C_RED,
                30,
            ),
            "settings": Button((gx, sy, sw, sh), "Settings", C_ACCENT, 22),
            "howto": Button(
                (gx + sw + gap, sy, sw, sh), "How to Play", C_ACCENT, 22
            ),
            "exit": Button(
                (gx + 2 * (sw + gap), sy, sw, sh), "Exit", C_RED, 22
            ),
        }

    def _make_settings_buttons(self, cx) -> None:
        """Create the settings screen buttons."""
        self.buttons = {"back": Button((cx - 120, 630, 240, 50), "Return")}

    def _make_howto_buttons(self, cx) -> None:
        """Create the guide screen buttons."""
        self.buttons = {"back": Button((cx - 120, 655, 240, 48), "Return")}

    def _make_lobby_buttons(self) -> None:
        """Create the lobby buttons and reset its inputs."""
        self.local_ip = get_local_ip()
        self.buttons = {
            "tab_host": Button((230, 118, 400, 96), "Create Room", size=30),
            "tab_join": Button((650, 118, 400, 96), "Join Room", size=30),
            "go": Button(
                (500, 555, 550, 60),
                "Open Room" if self.lobby_mode == "host" else "Enter Room",
                C_GREEN,
                28,
            ),
            "back": Button((230, 555, 250, 60), "Return", size=24),
        }
        self.in_name.active = True
        self.in_ip.active = self.in_port.active = False

    def _make_waiting_buttons(self, cx) -> None:
        """Create the waiting room buttons."""
        self.buttons = {
            "cancel": Button((cx - 100, 600, 200, 50), "Cancel", C_RED)
        }

    def send_net(self, msg: Dict[str, Any]) -> bool:
        """Send a message to the opponent (no-op when not connected)."""
        net = self.net
        return net.send(msg) if net is not None else False

    def close_net(self, say_bye: bool = True) -> None:
        """Close the connection, saying goodbye if asked."""
        if self.net is not None:
            if say_bye:
                self.send_net({"type": "bye"})
            self.net.close()
            self.net = None

    def leave_to_menu(self) -> None:
        """Disconnect and return to the main menu."""
        self.close_net()
        self.go("menu")

    def show_error(self, title: str, msg: str, next_state: str) -> None:
        """Show an error dialog that leads to next_state."""
        self.error = (title, msg, next_state)
        self.audio.play("error")

    def toast(self, text: str) -> None:
        """Show a short message for a couple of seconds."""
        self.toast_msg = (text, self.t + 2.4)

    # ---- game setup ------------------------------------------------------- #
    def reset_visuals(self) -> None:
        """Clear animations and per-round flags."""
        self.anim = None
        self.fx.clear()
        self.pending = False
        self.paused = False
        self.rematch_me = self.rematch_opp = False
        self.ai_timer = 0.0
        self.end_t = 1e18
        self.sel_col = None
        self.result_hidden = False

    def begin_game(self) -> None:
        """Start a fresh round and open the game screen."""
        self.game.reset()
        self.reset_visuals()
        self.go("game")

    def start_local(self) -> None:
        """Start a two-player game on one screen."""
        self.mode, self.my_player = "local", None
        self.names = ["Player 1", "Player 2"]
        self.begin_game()

    def start_ai(self) -> None:
        """Start a game against the computer."""
        self.mode, self.my_player = "ai", PLAYER_ONE
        self.names = ["You", "Computer"]
        self.begin_game()

    def restart_match(self) -> None:
        """Start a new round in the current mode."""
        self.game.reset()
        self.reset_visuals()

    # ---- lobby ------------------------------------------------------------ #
    def lobby_submit(self) -> None:
        """Validate the lobby form and host or join a room."""
        name = self.in_name.text.strip()[:MAX_NAME] or "Player"
        try:
            port = int(self.in_port.text)
            if not 1 <= port <= 65535:
                raise ValueError
        except ValueError:
            self.show_error(
                "Invalid port",
                "The port must be a number between 1 and 65535 "
                "(default 5555).",
                "lobby",
            )
            return
        self.port = port
        self.my_name = name
        if self.lobby_mode == "host":
            self.mode, self.my_player = "host", PLAYER_ONE
            self.names = [name, "Opponent"]
            self.net = Network()
            self.net.start_host(port)
            self.opp_name = None
            self.start_at = None
            self.wait_status = "Opening the room ..."
            self.go("waiting")
        else:
            ip = self.in_ip.text.strip()
            if not ip or " " in ip or len(ip) > 253:
                self.show_error(
                    "Invalid address",
                    "Enter the host's IP address, for example 192.168.1.20.",
                    "lobby",
                )
                return
            self.target_ip = ip
            self.mode, self.my_player = "client", PLAYER_TWO
            self.names = ["Host", name]
            self.net = Network()
            self.net.start_connect(ip, port)
            self.wait_status = f"Connecting to {ip}:{port} ..."
            self.go("waiting")

    # ---- moves ------------------------------------------------------------ #
    def human_can_move(self) -> bool:
        """Return True if the local player may move now."""
        game = self.game
        if (
            self.paused
            or game.over
            or self.anim is not None
            or self.pending
            or self.state != "game"
        ):
            return False
        if self.mode == "local":
            return True
        if self.mode == "ai":
            return game.current == PLAYER_ONE
        return (
            game.current == self.my_player
            and self.net is not None
            and self.net.connected
        )

    def human_move(self, col: int) -> None:
        """Handle the local player choosing a column."""
        if not self.human_can_move():
            return
        if not column_available(self.game.board, col):
            self.audio.play("error")
            self.toast("No space left in that column")
            return
        if self.mode == "client":
            self.pending = True
            if not self.send_net({"type": "move", "col": col}):
                self.pending = False
        else:
            if (
                self.apply_move(self.game.current, col) is None
                and self.mode == "host"
            ):
                self.broadcast_state()

    def apply_move(self, player: int, col: Any) -> Optional[str]:
        """Apply a move; return an error message or None."""
        err = self.game.validate(player, col)
        if err:
            return err
        row = self.game.drop(player, col)
        self.start_anim(row, col, player)
        return None

    def start_anim(self, row: int, col: int, player: int) -> None:
        """Start the falling-disc animation for a move."""
        if self.anim is not None:
            self.anim = None
        anim_level = self.settings.anim
        if anim_level < 0.05:
            self.audio.play("drop")
            self.on_landed()
            return
        self.anim = FallingDisc(
            row, col, player, 2600 + 1400 * anim_level, anim_level > 0.4
        )

    def on_landed(self) -> None:
        """Handle a disc landing: sounds, result, sparkles."""
        self.anim = None
        game = self.game
        if game.over:
            self.end_t = self.t
            if game.draw:
                self.audio.play("lose")
            else:
                mine = (
                    self.my_player is None
                    or self.my_player == game.winner
                    or (self.mode == "ai" and game.winner == PLAYER_ONE)
                )
                self.audio.play("win" if mine else "lose")
                if self.settings.anim >= 0.05:
                    for r, c in game.win_cells:
                        x_pos, y_pos = cell_center(r, c)
                        self.burst(
                            x_pos, y_pos, PLAYER_COLORS[game.winner][0], 10
                        )
                        self.burst(x_pos, y_pos, C_GOLD, 4)

    def burst(self, x_pos: float, y_pos: float, color, count: int) -> None:
        """Spawn n sparkle particles at (x, y)."""
        count = int(count * self.settings.anim)
        for _ in range(count):
            if len(self.fx) > 240:
                break
            ang = random.uniform(0, math.tau)
            sp = random.uniform(80, 260)
            life = random.uniform(0.4, 0.9)
            self.fx.append(
                [
                    x_pos,
                    y_pos,
                    math.cos(ang) * sp,
                    math.sin(ang) * sp - 60,
                    life,
                    life,
                    color,
                    random.randint(2, 5),
                ]
            )

    def result_visible(self) -> bool:
        """Return True when the result dialog should show."""
        return (
            self.game.over
            and self.anim is None
            and self.t - self.end_t > RESULT_DELAY
        )

    # ---- online messages ---------------------------------------- #
    def broadcast_state(self, restart: bool = False) -> None:
        """Send the full game state to the opponent."""
        if self.net:
            self.send_net(
                {
                    "type": "state",
                    "state": self.game.to_dict(),
                    "restart": restart,
                }
            )

    def apply_state(self, st: Dict[str, Any], restart: bool) -> None:
        """Apply a game state received from the host."""
        new = Game()
        try:
            new.load(st)
        except (KeyError, TypeError, ValueError):
            self.toast("Received an invalid game state")
            return
        old_moves = self.game.moves
        self.game = new
        self.pending = False
        if restart or new.moves == 0:
            self.reset_visuals()
            return
        if new.moves > old_moves and new.last:
            row, col = new.last
            self.start_anim(row, col, new.board[row][col])

    def try_rematch(self) -> None:
        """Restart the match once both players agreed."""
        if self.mode == "host" and self.rematch_me and self.rematch_opp:
            self.restart_match()
            self.broadcast_state(restart=True)

    def host_start_match(self) -> None:
        """Tell the guest to start and open the game."""
        if not (self.net and self.net.connected and self.opp_name):
            return
        self.names = [self.my_name, self.opp_name]
        self.game.reset()
        self.reset_visuals()
        self.send_net(
            {
                "type": "start",
                "names": self.names,
                "state": self.game.to_dict(),
            }
        )
        self.go("game")

    def process_network(self) -> None:
        """Handle all queued network events."""
        while self.net is not None:
            try:
                ev = self.net.events.get_nowait()
            except queue.Empty:
                return
            kind = ev[0]
            if kind == "error":
                self.close_net(False)
                self.show_error("Network error", ev[1], "lobby")
            elif kind == "listening":
                self.wait_status = f"Listening on port {ev[1]}"
            elif kind == "accepted":
                self.wait_status = f"{ev[1]} is trying to connect ..."
            elif kind == "connected":
                self.send_net(
                    {
                        "type": "hello",
                        "name": self.my_name,
                        "version": PROTOCOL_VERSION,
                    }
                )
                self.wait_status = "Connected. Waiting for the host ..."
            elif kind == "disconnected":
                self.on_disconnect(ev[1])
            elif kind == "msg":
                self.on_message(ev[1])

    def on_disconnect(self, reason: str) -> None:
        """React to the opponent leaving or the link failing."""
        if self.state == "waiting" and self.mode == "host":
            self.opp_name = None
            self.start_at = None
            self.wait_status = "Opponent left. Waiting for a new opponent ..."
            return
        self.close_net(False)
        self.show_error(
            "Disconnected", reason, "menu" if self.state == "game" else "lobby"
        )

    def on_message(self, msg: Dict[str, Any]) -> None:
        """Dispatch a message to the host or client handler."""
        mtype = msg.get("type")
        if mtype == "bye":
            self.on_disconnect("Your opponent left the game.")
            return
        if self.mode == "host":
            self.host_message(mtype, msg)
        elif self.mode == "client":
            self.client_message(mtype, msg)

    def host_message(self, mtype: Any, msg: Dict[str, Any]) -> None:
        """Handle a message received by the host."""
        if mtype == "hello":
            if msg.get("version") != PROTOCOL_VERSION:
                self.send_net(
                    {"type": "error", "message": "Version mismatch."}
                )
                return
            self.opp_name = (
                str(msg.get("name", "Opponent"))[:MAX_NAME] or "Opponent"
            )
            self.send_net(
                {"type": "welcome", "name": self.my_name, "player": 2}
            )
            self.wait_status = "Opponent joined!"
        elif mtype == "ready":
            if self.state == "waiting" and self.opp_name:
                self.start_at = self.t + START_DELAY
                self.wait_status = "Both players are ready - starting ..."
        elif mtype == "move":
            if self.state != "game":
                self.send_net(
                    {
                        "type": "error",
                        "message": "The game hasn't started yet.",
                    }
                )
                return
            err = self.apply_move(2, msg.get("col"))
            if err:
                self.send_net({"type": "error", "message": err})
            else:
                self.broadcast_state()
        elif mtype == "rematch":
            self.rematch_opp = True
            self.try_rematch()

    def client_message(self, mtype: Any, msg: Dict[str, Any]) -> None:
        """Handle a message received by the guest."""
        if mtype == "welcome":
            self.names[0] = str(msg.get("name", "Host"))[:MAX_NAME] or "Host"
            self.wait_status = (
                f"Connected to {self.names[0]}. "
                "Waiting for the game to start ..."
            )
            self.send_net({"type": "ready"})
        elif mtype == "start":
            try:
                self.names = [str(name)[:MAX_NAME] for name in msg["names"]][
                    :2
                ]
                self.game.load(msg["state"])
            except (KeyError, TypeError, ValueError):
                self.close_net()
                self.show_error(
                    "Protocol error", "The host sent invalid data.", "lobby"
                )
                return
            self.reset_visuals()
            self.go("game")
        elif mtype == "state" and self.state == "game":
            self.apply_state(msg.get("state", {}), bool(msg.get("restart")))
        elif mtype == "error":
            self.pending = False
            self.audio.play("error")
            self.toast(str(msg.get("message", "Move rejected"))[:60])
        elif mtype == "reject":
            self.close_net(False)
            self.show_error(
                "Connection refused",
                str(
                    msg.get(
                        "message", "The host did not accept the connection."
                    )
                ),
                "lobby",
            )
        elif mtype == "rematch":
            self.rematch_opp = True

    # ---- events ----------------------------------------------------------- #
    def active_buttons(self) -> Dict[str, Button]:
        """Return the buttons usable on the current screen."""
        if self.error:
            return {"ok": self.err_btn}
        if self.state == "game":
            if self.paused:
                return self.pause_btns
            if self.result_visible():
                if not self.result_hidden:
                    return {
                        "again": self.game_btns["again"],
                        "rmenu": self.game_btns["rmenu"],
                        "view": self.game_btns["view"],
                    }
                return {
                    "pause": self.game_btns["pause"],
                    "showres": self.game_btns["showres"],
                }
            return {"pause": self.game_btns["pause"]}
        return self.buttons

    def button_hit(
        self, event: pygame.event.Event, pos: Optional[Tuple[float, float]]
    ) -> Optional[str]:
        """Return the key of the button clicked by e, if any."""
        if (
            pos is not None
            and event.type == pygame.MOUSEBUTTONDOWN
            and event.button == 1
        ):
            for key, button in self.active_buttons().items():
                if button.hit(pos):
                    self.audio.play("click")
                    return key
        return None

    def handle_event(self, event: pygame.event.Event) -> None:
        """Handle one pygame event."""
        if event.type == pygame.QUIT:
            self.running = False
            return
        if event.type == pygame.KEYDOWN and event.key == pygame.K_F11:
            self.settings.fullscreen = not self.settings.fullscreen
            self.apply_display()
            return
        pos = None
        if event.type in (
            pygame.MOUSEMOTION,
            pygame.MOUSEBUTTONDOWN,
            pygame.MOUSEBUTTONUP,
        ):
            pos = self.to_virtual(event.pos)
        key = self.button_hit(event, pos)
        if self.error:
            if key == "ok" or (
                event.type == pygame.KEYDOWN
                and event.key
                in (pygame.K_RETURN, pygame.K_ESCAPE, pygame.K_SPACE)
            ):
                self.on_button("ok")
            return
        if key:
            self.on_button(key)
            return
        if self.state == "settings":
            self.ev_settings(event, pos)
        elif self.state == "lobby":
            self.ev_lobby(event, pos)
        elif self.state == "game":
            self.ev_game(event, pos)
        elif event.type == pygame.KEYDOWN and event.key == pygame.K_ESCAPE:
            if self.state == "waiting":
                self.on_button("cancel")
            elif self.state in ("howto",):
                self.go("menu")

    def ev_lobby(self, event: pygame.event.Event, pos) -> None:
        """Handle events on the lobby screen."""
        inputs = [self.in_name, self.in_port] + (
            [self.in_ip] if self.lobby_mode == "join" else []
        )
        if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1 and pos:
            for i in inputs:
                i.active = i.rect.collidepoint(pos)
        elif event.type == pygame.KEYDOWN:
            if event.key == pygame.K_ESCAPE:
                self.go("menu")
            elif event.key == pygame.K_TAB:
                idx = next(
                    (index for index, i in enumerate(inputs) if i.active), -1
                )
                for i in inputs:
                    i.active = False
                inputs[(idx + 1) % len(inputs)].active = True
            elif event.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                self.lobby_submit()
            else:
                for i in inputs:
                    i.handle_key(event)

    def column_at(self, pos) -> Optional[int]:
        """Return the board column under pos, or None."""
        x_pos, y_pos = pos
        if y_pos < 60 or y_pos > BOARD_Y + BOARD_H:
            return None
        cx = x_pos - (BOARD_X + PAD)
        if 0 <= cx < COLS * CELL:
            return int(cx // CELL)
        return None

    def ev_game(self, event: pygame.event.Event, pos) -> None:
        """Handle events on the game screen."""
        if event.type == pygame.KEYDOWN:
            if event.key == pygame.K_ESCAPE:
                if self.result_visible() and not self.result_hidden:
                    self.result_hidden = True
                else:
                    self.toggle_pause()
            elif self.paused:
                return
            elif pygame.K_1 <= event.key <= pygame.K_7:
                self.human_move(event.key - pygame.K_1)
            elif event.key == pygame.K_LEFT:
                self.sel_col = max(
                    0, (3 if self.sel_col is None else self.sel_col) - 1
                )
            elif event.key == pygame.K_RIGHT:
                self.sel_col = min(
                    COLS - 1, (3 if self.sel_col is None else self.sel_col) + 1
                )
            elif (
                event.key in (pygame.K_RETURN, pygame.K_SPACE, pygame.K_DOWN)
                and self.sel_col is not None
            ):
                self.human_move(self.sel_col)
        elif event.type == pygame.MOUSEMOTION and not self.paused:
            self.sel_col = self.column_at(pos)
        elif (
            event.type == pygame.MOUSEBUTTONDOWN
            and event.button == 1
            and not self.paused
        ):
            col = self.column_at(pos)
            if col is not None:
                self.human_move(col)

    def toggle_pause(self) -> None:
        """Pause or resume the game."""
        self.paused = not self.paused
        if self.paused:
            offline = self.mode in ("local", "ai")
            button = self.pause_btns["restart"]
            button.enabled = offline
            button.text = (
                "New Round" if offline else "New Round (offline only)"
            )

    def fader_cx(self, i: int) -> int:
        """Return the x position of fader i."""
        return SOUND_PANEL.x + int(SOUND_PANEL.w * (2 * i + 1) / 6)

    def fader_rect(self, i: int) -> pygame.Rect:
        """Return the clickable rectangle of fader i."""
        return pygame.Rect(
            self.fader_cx(i) - 34,
            FADER_TOP - 24,
            68,
            FADER_BOT - FADER_TOP + 48,
        )

    def anim_hit_rect(self) -> pygame.Rect:
        """Return the clickable rectangle of the motion slider."""
        r = SETTING_TILES["anim"]
        return pygame.Rect(ANIM_X0 - 20, r.y + 60, ANIM_W + 40, 60)

    def choice_btns(self, key: str) -> Tuple[pygame.Rect, pygame.Rect]:
        """Return the left and right arrow rectangles of a tile."""
        r = SETTING_TILES[key]
        return pygame.Rect(r.x + 16, r.y + 82, 44, 44), pygame.Rect(
            r.right - 60, r.y + 82, 44, 44
        )

    def toggle_geo(self, key: str) -> pygame.Rect:
        """Return the rectangle of a tile's on/off switch."""
        r = SETTING_TILES[key]
        return pygame.Rect(r.centerx - 55, r.y + 70, 110, 40)

    def set_slider_at(self, key: str, pos) -> None:
        """Set a slider setting from the mouse position."""
        if key == "anim":
            value = (pos[0] - ANIM_X0) / ANIM_W
        else:
            value = (FADER_BOT - pos[1]) / (FADER_BOT - FADER_TOP)
        setattr(self.settings, key, round(clamp(value, 0.0, 1.0), 3))
        self.audio.apply_volumes()

    def ev_settings(self, event: pygame.event.Event, pos) -> None:
        """Handle events on the settings screen."""
        settings = self.settings
        if event.type == pygame.KEYDOWN and event.key == pygame.K_ESCAPE:
            self.go("menu")
        elif (
            event.type == pygame.MOUSEBUTTONDOWN and event.button == 1 and pos
        ):
            for i, (_, key) in enumerate(FADERS):
                if self.fader_rect(i).collidepoint(pos):
                    self.drag = key
                    self.set_slider_at(key, pos)
                    return
            if self.anim_hit_rect().collidepoint(pos):
                self.drag = "anim"
                self.set_slider_at("anim", pos)
                return
            for key in ("res", "fps"):
                left, right = self.choice_btns(key)
                for step, rect in ((-1, left), (1, right)):
                    if rect.collidepoint(pos):
                        self.audio.play("click")
                        if key == "res":
                            settings.res = (settings.res + step) % len(
                                RESOLUTIONS
                            )
                            if not settings.fullscreen:
                                self.apply_display()
                        else:
                            idx = (
                                FPS_OPTIONS.index(settings.fps)
                                if settings.fps in FPS_OPTIONS
                                else 1
                            )
                            settings.fps = FPS_OPTIONS[
                                (idx + step) % len(FPS_OPTIONS)
                            ]
            for key in ("fullscreen", "particles"):
                if SETTING_TILES[key].collidepoint(
                    pos
                ):  # the whole tile is a switch
                    self.audio.play("click")
                    setattr(settings, key, not getattr(settings, key))
                    if key == "fullscreen":
                        self.apply_display()
        elif event.type == pygame.MOUSEMOTION and self.drag and pos:
            self.set_slider_at(self.drag, pos)
        elif event.type == pygame.MOUSEBUTTONUP:
            self.drag = None

    def on_button(self, key: str) -> None:
        """Run the action of the button with this key."""
        if key == "ok":
            nxt = self.error[2] if self.error else "menu"
            self.error = None
            self.go(nxt)
        elif key == "play_online":
            self.go("lobby")
        elif key == "host":
            self.lobby_mode = "host"
            self.go("lobby")
        elif key == "join":
            self.lobby_mode = "join"
            self.go("lobby")
        elif key == "local":
            self.start_local()
        elif key == "ai":
            self.start_ai()
        elif key == "settings":
            self.go("settings")
        elif key == "howto":
            self.go("howto")
        elif key == "exit":
            self.running = False
        elif key == "back":
            self.go("menu")
        elif key in ("tab_host", "tab_join"):
            self.lobby_mode = "host" if key == "tab_host" else "join"
            self.go("lobby")
        elif key == "go":
            self.lobby_submit()
        elif key == "cancel":
            self.close_net()
            self.go("lobby")
        elif key == "pause":
            self.toggle_pause()
        elif key == "resume":
            self.paused = False
        elif key == "restart":
            if self.mode in ("local", "ai"):
                self.restart_match()
        elif key == "view":
            self.result_hidden = True
        elif key == "showres":
            self.result_hidden = False
        elif key in ("pmenu", "rmenu"):
            self.leave_to_menu()
        elif key == "again":
            if self.mode in ("local", "ai"):
                self.restart_match()
            elif not self.rematch_me:
                self.rematch_me = True
                if self.net:
                    self.send_net({"type": "rematch"})
                self.try_rematch()

    # ---- update ------------------------------------------------- #
    def update(self, dt: float) -> None:
        """Update timers, particles and the active screen."""
        self.t += dt
        for button in self.active_buttons().values():
            button.update(self.mouse, dt)
        if self.settings.particles:
            for particle in self.bg_particles:
                particle[1] -= particle[3] * dt
                if particle[1] < -10:
                    particle[0], particle[1] = (
                        random.uniform(0, BASE_W),
                        BASE_H + 10,
                    )
        if self.fx:
            for particle in self.fx:
                particle[0] += particle[2] * dt
                particle[1] += particle[3] * dt
                particle[3] += 520 * dt
                particle[4] -= dt
            self.fx = [particle for particle in self.fx if particle[4] > 0]
        if (
            self.state == "waiting"
            and self.start_at is not None
            and self.t >= self.start_at
        ):
            self.start_at = None
            self.host_start_match()
        if self.state == "game":
            self.update_game(dt)
        elif self.state == "menu":
            self.update_demo(dt)

    def update_game(self, dt: float) -> None:
        """Update animations and the computer opponent."""
        anim = self.anim
        if anim is not None:
            anim.update(dt)
            if anim.hit and not anim.hit_handled:
                anim.hit_handled = True
                self.audio.play("drop")
                self.burst(
                    anim.x, anim.target + 20, PLAYER_COLORS[anim.player][0], 8
                )
            if anim.done:
                self.on_landed()
        if (
            self.mode == "ai"
            and not self.paused
            and not self.game.over
            and self.game.current == PLAYER_TWO
            and self.anim is None
        ):
            self.ai_timer += dt
            if self.ai_timer > AI_THINK_TIME:
                self.ai_timer = 0.0
                col = ai_choose_move(self.game.board, 2)
                if col >= 0:
                    self.apply_move(2, col)
        else:
            self.ai_timer = 0.0

    # ---- drawing ------------------------------------------------ #
    def draw_background(self) -> None:
        """Draw the background and floating particles."""
        surface = self.canvas
        surface.blit(self.bg_alt if _ALT else self.bg, (0, 0))
        if self.settings.particles:
            for x_pos, y_pos, r, _, ph, col in self.bg_particles:
                px = x_pos + math.sin(self.t * 0.5 + ph) * 22
                bgc = lerp_color(C_BG_TOP, C_BG_BOT, y_pos / BASE_H)
                pygame.draw.circle(
                    surface,
                    lerp_color(bgc, col, 0.45),
                    (int(px), int(y_pos)),
                    int(r),
                )

    def draw(self) -> None:
        """Draw the current screen."""
        set_alt_style(self.state != "menu")
        self.draw_background()
        fn = {
            "menu": self.draw_menu,
            "settings": self.draw_settings,
            "howto": self.draw_howto,
            "lobby": self.draw_lobby,
            "waiting": self.draw_waiting,
            "game": self.draw_game,
        }[self.state]
        fn()
        if self.error:
            self.draw_error()
        if self.toast_msg:
            text, until = self.toast_msg
            if self.t < until:
                img = render_text(text, 22, C_TEXT, True)
                r = img.get_rect(center=(BASE_W // 2, 700)).inflate(40, 16)
                pygame.draw.rect(self.canvas, C_PANEL, r, border_radius=14)
                pygame.draw.rect(
                    self.canvas, C_ACCENT, r, width=2, border_radius=14
                )
                self.canvas.blit(img, img.get_rect(center=r.center))
            else:
                self.toast_msg = None

    def draw_buttons(self) -> None:
        """Draw the buttons of the current screen."""
        for button in self.active_buttons().values():
            button.draw(self.canvas)

    def _make_demo_board(self) -> pygame.Surface:
        """Render the small demo board for the menu."""
        surface = pygame.Surface((DEMO_W, DEMO_H), pygame.SRCALPHA)
        pygame.draw.rect(
            surface, C_BOARD, (0, 0, DEMO_W, DEMO_H), border_radius=18
        )
        pygame.draw.rect(
            surface,
            C_BOARD_L,
            (0, 0, DEMO_W, DEMO_H),
            width=3,
            border_radius=18,
        )
        for r in range(ROWS):
            for c in range(COLS):
                cx, cy = (
                    DEMO_PAD + c * DEMO_CELL + DEMO_CELL // 2,
                    DEMO_PAD + r * DEMO_CELL + DEMO_CELL // 2,
                )
                pygame.draw.circle(surface, (0, 0, 0, 0), (cx, cy), DEMO_R + 2)
                pygame.draw.circle(
                    surface, (96, 138, 204, 255), (cx, cy), DEMO_R + 3, 2
                )
        return surface

    def demo_center(self, row: int, col: int) -> Tuple[int, int]:
        """Return the pixel center of a demo board cell."""
        return (
            DEMO_X + DEMO_PAD + col * DEMO_CELL + DEMO_CELL // 2,
            DEMO_Y + DEMO_PAD + row * DEMO_CELL + DEMO_CELL // 2,
        )

    def update_demo(self, dt: float) -> None:
        """The computer plays against itself on the menu board, forever."""
        if self.demo_drop is not None:
            self.demo_drop[3] += dt
            if self.demo_drop[3] >= DEMO_DROP_T:
                self.demo_drop = None
            return
        self.demo_wait -= dt
        if self.demo_wait > 0:
            return
        game = self.demo_game
        if game.over:
            self.demo_game = Game()
            self.demo_wait = 0.6
            return
        if game.moves == 0:
            col = random.randrange(COLS)
        else:
            col = ai_choose_move(game.board, game.current)
        if col < 0:
            self.demo_game = Game()
            return
        player = game.current
        row = game.drop(player, col)
        self.demo_drop = [row, col, player, 0.0]
        self.demo_wait = 2.6 if game.over else 0.45

    def draw_demo(self) -> None:
        """Draw the self-playing demo board."""
        surface, game, dr = self.canvas, self.demo_game, self.demo_drop
        pygame.draw.rect(
            surface,
            C_SHADOW,
            (DEMO_X, DEMO_Y + 8, DEMO_W, DEMO_H),
            border_radius=18,
        )
        pygame.draw.rect(
            surface,
            C_HOLE_BACK,
            (DEMO_X, DEMO_Y, DEMO_W, DEMO_H),
            border_radius=18,
        )
        for r in range(ROWS):
            for c in range(COLS):
                piece = game.board[r][c]
                if piece and not (dr and dr[0] == r and dr[1] == c):
                    x_pos, y_pos = self.demo_center(r, c)
                    draw_disc(surface, x_pos, y_pos, DEMO_R, piece)
        if dr:
            row, col, player, elapsed = dr
            x_pos, ty = self.demo_center(row, col)
            y0 = DEMO_Y - 24
            fraction = min(1.0, elapsed / DEMO_DROP_T)
            draw_disc(
                surface,
                x_pos,
                int(y0 + (ty - y0) * fraction * fraction),
                DEMO_R,
                player,
            )
        surface.blit(self.demo_board_surf, (DEMO_X, DEMO_Y))
        if game.winner and dr is None:
            pulse = 0.5 + 0.5 * math.sin(self.t * 8)
            for r, c in game.win_cells:
                x_pos, y_pos = self.demo_center(r, c)
                pygame.draw.circle(
                    surface,
                    lerp_color(C_GOLD, C_WHITE, pulse),
                    (x_pos, y_pos),
                    DEMO_R + 5,
                    4,
                )

    def draw_menu(self) -> None:
        """Draw the main menu."""
        surface = self.canvas
        draw_text(
            surface,
            "CONNECT 4 ONLINE",
            80,
            (170, 200, 238),
            (BASE_W // 2 + 4, 98),
            bold=True,
        )
        draw_text(
            surface,
            "CONNECT 4 ONLINE",
            80,
            C_ACCENT,
            (BASE_W // 2, 94),
            bold=True,
        )
        draw_text(
            surface,
            "Drop. Connect. Win.",
            26,
            C_MUTED,
            (BASE_W // 2, 152),
            bold=True,
        )
        self.draw_demo()
        self.draw_buttons()
        draw_text(
            surface,
            "Python + Pygame",
            16,
            C_MUTED,
            (BASE_W - 16, BASE_H - 12),
            anchor="bottomright",
        )

    def draw_settings(self) -> None:
        """Draw the settings screen."""
        surface, st = self.canvas, self.settings
        draw_title(surface, "Control Panel", 54, (BASE_W // 2, 62))

        self._draw_sound_mixer(st, surface)

        self._draw_setting_choices(st, surface)
        self._draw_setting_toggles(st, surface)
        self._draw_motion_slider(st, surface)

        if st.fullscreen:
            draw_text(
                surface,
                "Window size can only be changed in windowed mode.",
                16,
                C_MUTED,
                (BASE_W // 2, 610),
                max_w=760,
            )
        elif not self.audio.enabled:
            draw_text(
                surface,
                "No audio device was found.",
                16,
                C_MUTED,
                (BASE_W // 2, 610),
                max_w=760,
            )
        self.draw_buttons()

    def _draw_sound_mixer(self, st, surface) -> None:
        """Draw the sound mixer panel with its faders."""
        # --- left: sound mixer with vertical faders ---
        draw_panel(surface, SOUND_PANEL)
        draw_text(
            surface,
            "SOUND MIXER",
            20,
            C_MUTED,
            (SOUND_PANEL.centerx, SOUND_PANEL.y + 30),
            bold=True,
        )
        span = FADER_BOT - FADER_TOP
        for i, (label, key) in enumerate(FADERS):
            cx, value = self.fader_cx(i), getattr(st, key)
            track = pygame.Rect(cx - 6, FADER_TOP, 12, span)
            pygame.draw.rect(surface, C_TRACK, track, border_radius=6)
            fh = int(span * value)
            if fh > 0:
                pygame.draw.rect(
                    surface,
                    C_ACCENT,
                    (cx - 6, FADER_BOT - fh, 12, fh),
                    border_radius=6,
                )
            pygame.draw.rect(surface, C_TEXT, track, width=2, border_radius=6)
            for tick in range(5):
                ty = FADER_TOP + span * tick // 4
                pygame.draw.line(
                    surface, C_MUTED, (cx + 18, ty), (cx + 30, ty), 2
                )
            knob = pygame.Rect(cx - 20, FADER_BOT - fh - 12, 40, 24)
            pygame.draw.rect(
                surface, C_SHADOW, knob.move(3, 3), border_radius=8
            )
            pygame.draw.rect(surface, C_WHITE, knob, border_radius=8)
            pygame.draw.rect(surface, C_TEXT, knob, width=3, border_radius=8)
            draw_text(
                surface,
                f"{int(value * 100)}%",
                24,
                C_ACCENT,
                (cx, FADER_TOP - 34),
                bold=True,
            )
            draw_text(
                surface,
                label,
                22,
                C_TEXT,
                (cx, FADER_BOT + 34),
                bold=True,
                max_w=130,
            )

    def _draw_setting_choices(self, st, surface) -> None:
        """Draw the tile titles and the choice arrows."""
        # --- right: tile grid ---
        for key, rect in SETTING_TILES.items():
            draw_panel(surface, rect, fill=TILE_TINTS[key])
            draw_text(
                surface,
                TILE_NAMES[key],
                22,
                C_TEXT,
                (rect.x + 20, rect.y + 26),
                anchor="midleft",
                bold=True,
                max_w=rect.w - 40,
            )
        for key in ("res", "fps"):
            rect = SETTING_TILES[key]
            txt = (
                f"{RESOLUTIONS[st.res][0]} x {RESOLUTIONS[st.res][1]}"
                if key == "res"
                else f"{st.fps} FPS"
            )
            for r_, sym in zip(self.choice_btns(key), ("<", ">")):
                hov = r_.collidepoint(self.mouse)
                pygame.draw.rect(
                    surface, C_SHADOW, r_.move(3, 3), border_radius=10
                )
                pygame.draw.rect(
                    surface,
                    C_PANEL2_H if hov else C_WHITE,
                    r_,
                    border_radius=10,
                )
                pygame.draw.rect(
                    surface, C_TEXT, r_, width=3, border_radius=10
                )
                draw_text(surface, sym, 26, C_TEXT, r_.center, bold=True)
            draw_text(
                surface,
                txt,
                26,
                C_TEXT,
                (rect.centerx, rect.y + 104),
                bold=True,
                max_w=rect.w - 128,
            )

    def _draw_setting_toggles(self, st, surface) -> None:
        """Draw the on/off switches."""
        for key in ("fullscreen", "particles"):
            rect, on, geo = (
                SETTING_TILES[key],
                getattr(st, key),
                self.toggle_geo(key),
            )
            pygame.draw.rect(
                surface, C_GREEN if on else C_TOGGLE_OFF, geo, border_radius=20
            )
            pygame.draw.rect(surface, C_TEXT, geo, width=3, border_radius=20)
            kx = geo.right - 20 if on else geo.x + 20
            pygame.draw.circle(surface, C_WHITE, (kx, geo.centery), 14)
            pygame.draw.circle(surface, C_TEXT, (kx, geo.centery), 14, 3)
            draw_text(
                surface,
                "ENABLED" if on else "DISABLED",
                20,
                C_TEXT,
                (rect.centerx, rect.y + 126),
                bold=True,
            )

    def _draw_motion_slider(self, st, surface) -> None:
        """Draw the horizontal motion slider."""
        # motion slider (horizontal) in the wide tile
        rect, value = SETTING_TILES["anim"], st.anim
        track = pygame.Rect(ANIM_X0, rect.y + 80, ANIM_W, 12)
        pygame.draw.rect(surface, C_TRACK, track, border_radius=6)
        if value > 0:
            pygame.draw.rect(
                surface,
                C_ACCENT,
                (ANIM_X0, track.y, int(ANIM_W * value), 12),
                border_radius=6,
            )
        pygame.draw.rect(surface, C_TEXT, track, width=2, border_radius=6)
        kx = ANIM_X0 + int(ANIM_W * value)
        pygame.draw.circle(surface, C_WHITE, (kx, track.centery), 14)
        pygame.draw.circle(surface, C_TEXT, (kx, track.centery), 14, 3)
        draw_text(
            surface,
            f"{int(value * 100)}%",
            28,
            C_ACCENT,
            (ANIM_X0 + ANIM_W + 30, track.centery),
            anchor="midleft",
            bold=True,
        )
        draw_text(
            surface,
            "Still",
            18,
            C_MUTED,
            (ANIM_X0, track.bottom + 26),
            anchor="midleft",
        )
        draw_text(
            surface,
            "Lively",
            18,
            C_MUTED,
            (ANIM_X0 + ANIM_W, track.bottom + 26),
            anchor="midright",
        )

    def howto_layout(self) -> Tuple[int, List[Tuple[str, str]]]:
        """Wrap the help text and pick the largest font that fits."""
        if self._howto_cache is None:
            size, rows = 19, []
            for size in (19, 18, 17, 16, 15, 14):
                rows, total = [], 0
                for kind, text in HOWTO:
                    if kind == "h":
                        rows.append(("h", text))
                        total += 6 + (size + 5) + 6
                    else:
                        for line in wrap_text(text, size, 980):
                            rows.append(("p", line))
                            total += size + 4
                if total <= 520:
                    break
            self._howto_cache = (size, rows)
        return self._howto_cache

    def draw_howto(self) -> None:
        """Draw the game guide."""
        surface = self.canvas
        draw_title(surface, "Game Guide", 50, (BASE_W // 2, 50))
        draw_panel(surface, pygame.Rect(120, 90, 1040, 554))
        size, rows = self.howto_layout()
        y_pos = 106
        for kind, text in rows:
            if kind == "h":
                y_pos += 6
                draw_text(
                    surface,
                    text,
                    size + 5,
                    C_ACCENT,
                    (150, y_pos),
                    anchor="topleft",
                    bold=True,
                    max_w=980,
                )
                y_pos += size + 5 + 6
            else:
                draw_text(
                    surface, text, size, C_TEXT, (150, y_pos), anchor="topleft"
                )
                y_pos += size + 4
        self.draw_buttons()

    def draw_lobby(self) -> None:
        """Draw the multiplayer lobby."""
        surface = self.canvas
        host = self.lobby_mode == "host"
        draw_title(surface, "Multiplayer Lobby", 50, (BASE_W // 2, 62))
        cards = self._style_mode_cards()
        right = self._draw_lobby_panels(surface)
        self._draw_address_field(host, surface)
        self._draw_lobby_tips(host, right, surface)
        self.draw_buttons()
        self._draw_mode_captions(cards, surface)

    def _style_mode_cards(self):
        """Style the two mode cards; return them."""
        cards = (
            ("tab_host", "host", "You host - your friend joins you"),
            ("tab_join", "join", "Enter a host's address to hop in"),
        )
        for key, mode, _ in cards:
            button = self.buttons[key]
            button.accent = C_ACCENT if self.lobby_mode == mode else C_BOARD_L
            button.size, button.dy = 30, -12
        return cards

    def _draw_lobby_panels(self, surface):
        """Draw the form and tips panels with the inputs."""
        # body: details form on the left, tips on the right
        left, right = pygame.Rect(230, 240, 520, 280), pygame.Rect(
            770, 240, 280, 280
        )
        draw_panel(surface, left)
        draw_panel(surface, right, fill=(236, 228, 254))
        draw_text(
            surface,
            "YOUR DETAILS",
            18,
            C_MUTED,
            (left.x + 24, left.y + 24),
            anchor="midleft",
            bold=True,
        )
        draw_text(
            surface,
            "GOOD TO KNOW",
            18,
            C_MUTED,
            (right.x + 22, right.y + 24),
            anchor="midleft",
            bold=True,
        )
        self.in_name.draw(surface, "Player name", self.t)
        self.in_port.draw(surface, "Port number", self.t)
        return right

    def _draw_address_field(self, host, surface) -> None:
        """Draw the IP field or the local address."""
        if host:
            r = self.in_ip.rect
            draw_text(
                surface,
                "Your address on this network",
                20,
                C_MUTED,
                (r.x, r.y - 6),
                anchor="bottomleft",
                max_w=r.w,
            )
            draw_text(
                surface,
                self.local_ip,
                34,
                C_ACCENT,
                (r.centerx, r.centery),
                bold=True,
                max_w=r.w,
            )
        else:
            self.in_ip.draw(surface, "Room address (host IP)", self.t)

    def _draw_lobby_tips(self, host, right, surface) -> None:
        """Draw the tips inside the tips panel."""
        tips = [
            (
                "Send your address and port number to the player joining you."
                if host
                else (
                    "Get the address and port from the host - "
                    "they're shown in the room lobby."
                )
            ),
            "Playing across the internet needs port forwarding "
            "(see Game Guide).",
        ]
        y_pos = right.y + 56
        for tip in tips:
            for line in wrap_text(tip, 16, right.w - 44):
                draw_text(
                    surface,
                    line,
                    16,
                    C_TEXT,
                    (right.x + 22, y_pos),
                    anchor="topleft",
                )
                y_pos += 21
            y_pos += 12

    def _draw_mode_captions(self, cards, surface) -> None:
        """Draw the captions and badge on the mode cards."""
        # captions and the "selected" badge go on top of the mode cards
        for key, mode, caption in cards:
            button = self.buttons[key]
            draw_text(
                surface,
                caption,
                17,
                C_MUTED,
                (
                    button.rect.centerx,
                    button.rect.centery + 22 + int(3 * button.hover),
                ),
                max_w=button.rect.w - 30,
            )
            if self.lobby_mode == mode:
                pill = pygame.Rect(
                    button.rect.x + 12, button.rect.y + 12, 82, 22
                )
                pygame.draw.rect(surface, C_ACCENT, pill, border_radius=11)
                draw_text(
                    surface, "SELECTED", 12, C_WHITE, pill.center, bold=True
                )

    def draw_spinner(self, cx: int, cy: int) -> None:
        """Draw the waiting spinner."""
        for i in range(8):
            angle = self.t * 3 - i * math.pi / 4
            col = lerp_color(
                C_BG_BOT, C_ACCENT if i % 2 == 0 else C_RED, 1 - i / 9
            )
            pygame.draw.circle(
                self.canvas,
                col,
                (
                    int(cx + math.cos(angle) * 24),
                    int(cy + math.sin(angle) * 24),
                ),
                7 - i // 2,
            )

    def draw_waiting(self) -> None:
        """Draw the waiting-room screen."""
        surface = self.canvas
        host = self.mode == "host"
        draw_title(
            surface,
            "Room Lobby" if host else "Entering Room",
            52,
            (BASE_W // 2, 62),
        )
        draw_panel(surface, pygame.Rect(290, 110, 700, 470))
        if host:
            self._draw_host_waiting(surface)
        else:
            self._draw_guest_waiting(surface)
        self.draw_spinner(BASE_W // 2, 500)
        self.draw_buttons()

    def _draw_host_waiting(self, surface) -> None:
        """Draw the host view of the waiting room."""
        draw_text(
            surface,
            "Give this address to your opponent",
            24,
            C_MUTED,
            (BASE_W // 2, 160),
            max_w=640,
        )
        draw_text(
            surface,
            f"{self.local_ip}:{self.port}",
            58,
            C_ACCENT,
            (BASE_W // 2, 222),
            bold=True,
            max_w=640,
        )
        note = (
            "Same network: use the address above. Over the internet: "
            "the host's router must forward this TCP "
            "port, and the guest must know the host's public IP address."
        )
        for i, line in enumerate(wrap_text(note, 18, 620)[:3]):
            draw_text(
                surface,
                line,
                18,
                C_MUTED,
                (BASE_W // 2, 276 + i * 22),
                max_w=640,
            )
        draw_text(
            surface,
            self.wait_status,
            24,
            C_TEXT,
            (BASE_W // 2, 360),
            max_w=640,
        )
        if self.opp_name:
            draw_text(
                surface,
                f"{self.opp_name} has joined the room!",
                30,
                C_GREEN,
                (BASE_W // 2, 410),
                bold=True,
                max_w=640,
            )
        else:
            draw_text(
                surface,
                "Nobody has joined yet ...",
                26,
                C_MUTED,
                (BASE_W // 2, 410),
                max_w=640,
            )

    def _draw_guest_waiting(self, surface) -> None:
        """Draw the guest view of the waiting room."""
        draw_text(
            surface,
            f"{self.target_ip}:{self.port}",
            46,
            C_ACCENT,
            (BASE_W // 2, 200),
            bold=True,
            max_w=640,
        )
        for i, line in enumerate(wrap_text(self.wait_status, 26, 620)[:4]):
            draw_text(
                surface,
                line,
                26,
                C_TEXT,
                (BASE_W // 2, 300 + i * 32),
                max_w=640,
            )

    def status_text(self) -> Tuple[str, Tuple[int, int, int]]:
        """Return the status line and its color."""
        game = self.game
        if game.over:
            if game.draw:
                return "Nobody wins - it's a tie!", C_TEXT
            col = PLAYER_COLORS[game.winner][1]
            if (
                self.mode in ("host", "client")
                and game.winner == self.my_player
            ):
                return "You won the round!", col
            if self.mode == "ai":
                return (
                    "You won the round!"
                    if game.winner == PLAYER_ONE
                    else "The computer wins!"
                ), col
            return f"Champion: {self.names[game.winner - 1]}", col
        col = PLAYER_COLORS[game.current][1]
        if self.mode == "local":
            return f"{self.names[game.current - 1]}'s move", col
        if self.mode == "ai":
            return (
                "Your move"
                if game.current == PLAYER_ONE
                else "Computer is planning ..."
            ), col
        if game.current == self.my_player:
            return "Your move - choose a column", col
        return f"{self.names[game.current - 1]} is choosing ...", col

    def draw_player_card(self, player: int, rect: pygame.Rect) -> None:
        """Draw the card for player p."""
        surface, game = self.canvas, self.game
        active = game.current == player and not game.over
        border = C_BOARD_L
        if active:
            border = lerp_color(
                PLAYER_COLORS[player][0],
                PLAYER_COLORS[player][1],
                0.5 + 0.5 * math.sin(self.t * 5),
            )
        if game.winner == player:
            border = C_GOLD
        self._draw_card_header(active, border, game, player, rect, surface)
        if game.winner == player:
            draw_text(
                surface,
                "CHAMPION",
                24,
                C_ACCENT,
                (rect.centerx, rect.y + 122),
                bold=True,
                max_w=rect.w - 24,
            )
        elif active:
            draw_text(
                surface,
                "On the move",
                20,
                PLAYER_COLORS[player][1],
                (rect.centerx, rect.y + 122),
                max_w=rect.w - 24,
            )

    def _draw_card_header(
        self, active, border, game, player, rect, surface
    ) -> None:
        """Draw the card frame, disc and names."""
        draw_panel(surface, rect, border=border)
        pygame.draw.rect(
            surface,
            border,
            rect,
            width=3 if (active or game.winner == player) else 2,
            border_radius=10 if _ALT else 14,
        )
        draw_disc(surface, rect.x + 46, rect.y + 58, 28, player)
        you = (self.my_player == player) or (
            self.mode == "ai" and player == PLAYER_ONE
        )
        text_w = rect.w - 88 - 14
        draw_text(
            surface,
            self.names[player - 1],
            26,
            C_TEXT,
            (rect.x + 86, rect.y + 44),
            anchor="midleft",
            bold=True,
            max_w=text_w,
        )
        draw_text(
            surface,
            f"{PLAYER_NAMES[player]}{' - you' if you else ''}",
            20,
            C_MUTED,
            (rect.x + 86, rect.y + 76),
            anchor="midleft",
            max_w=text_w,
        )

    def draw_result_modal(self) -> None:
        """Draw the end-of-round dialog."""
        surface, game = self.canvas, self.game
        surface.blit(self.dim_light, (0, 0))
        rect = pygame.Rect(BASE_W // 2 - 240, 150, 480, 420)
        draw_panel(surface, rect, border=C_ACCENT)
        cx = rect.centerx
        inner = rect.w - 40
        draw_text(
            surface, "MATCH OVER", 20, C_MUTED, (cx, rect.y + 32), max_w=inner
        )
        if game.draw:
            self._draw_tie_result(cx, inner, rect, surface)
        else:
            self._draw_win_result(cx, game, inner, rect, surface)
        self._update_rematch_button()

    def _draw_tie_result(self, cx, inner, rect, surface) -> None:
        """Draw the text of a tied round."""
        draw_text(
            surface,
            "TIE GAME",
            50,
            C_TEXT,
            (cx, rect.y + 96),
            bold=True,
            max_w=inner,
        )
        draw_text(
            surface,
            "Every slot is filled and nobody connected four.",
            20,
            C_MUTED,
            (cx, rect.y + 170),
            max_w=inner,
        )

    def _draw_win_result(self, cx, game, inner, rect, surface) -> None:
        """Draw the text of a won round."""
        winner = game.winner
        if self.mode == "local":
            head, hcol = (
                f"{self.names[winner - 1]} TAKES IT!",
                PLAYER_COLORS[winner][1],
            )
        else:
            me = self.my_player if self.my_player is not None else 1
            head, hcol = (
                ("YOU WON!", C_GREEN)
                if winner == me
                else ("YOU LOST", C_RED_D)
            )
        draw_text(
            surface, head, 50, hcol, (cx, rect.y + 96), bold=True, max_w=inner
        )
        draw_disc(surface, cx, rect.y + 166, 24, winner)
        draw_text(
            surface,
            f"Champion: {self.names[winner - 1]} ({PLAYER_NAMES[winner]})",
            22,
            C_TEXT,
            (cx, rect.y + 214),
            max_w=inner,
        )
        draw_text(
            surface,
            "Four in a row!",
            18,
            C_MUTED,
            (cx, rect.y + 242),
            max_w=inner,
        )

    def _update_rematch_button(self) -> None:
        """Set the label of the rematch button."""
        again = self.game_btns["again"]
        if self.mode in ("host", "client"):
            if self.rematch_me:
                again.text, again.enabled = "Waiting for opponent ...", False
            elif self.rematch_opp:
                again.text, again.enabled = "Accept Rematch", True
            else:
                again.text, again.enabled = "Rematch", True
        else:
            again.text, again.enabled = "Rematch", True

    def draw_game(self) -> None:
        """Draw the game screen."""
        surface, game = self.canvas, self.game
        text, col = self.status_text()
        draw_text(
            surface, text, 36, col, (BASE_W // 2, 28), bold=True, max_w=640
        )
        self._draw_game_header(game, surface)
        self._draw_link_status(surface)
        self.draw_player_card(PLAYER_ONE, pygame.Rect(40, 150, 250, 160))
        self.draw_player_card(PLAYER_TWO, pygame.Rect(990, 150, 250, 160))
        self._draw_board_backdrop(surface)
        self._draw_discs(game, surface)
        self._draw_hover_preview(game, surface)
        self._draw_winning_line(game, surface)
        self._draw_particles(surface)
        # result modal: centered on the screen
        if self.result_visible() and not self.result_hidden:
            self.draw_result_modal()
        self.draw_buttons()
        self._draw_pause_overlay(surface)

    def _draw_game_header(self, game, surface) -> None:
        """Draw the status line and the move counter."""
        label = {
            "local": "Same screen, 2 players",
            "ai": "You vs Computer",
            "host": "Online - room host",
            "client": "Online - guest player",
        }[self.mode]
        draw_text(
            surface,
            f"{label}   |   Discs played: {game.moves}",
            20,
            C_MUTED,
            (BASE_W // 2, 60),
            max_w=640,
        )

    def _draw_link_status(self, surface) -> None:
        """Draw the online connection indicator."""
        if self.mode in ("host", "client"):
            ok = self.net is not None and self.net.connected
            pygame.draw.circle(
                surface, C_GREEN if ok else C_RED, (1050, 30), 8
            )
            draw_text(
                surface,
                "Link active" if ok else "Link lost",
                20,
                C_TEXT,
                (1066, 30),
                anchor="midleft",
                max_w=170,
            )

    def _draw_board_backdrop(self, surface) -> None:
        """Draw the board shadow and the hole background."""
        # board
        rad, off = (14, 8) if _ALT else (20, 0)
        pygame.draw.rect(
            surface,
            C_SHADOW,
            (BOARD_X + off, BOARD_Y + 10, BOARD_W, BOARD_H),
            border_radius=rad,
        )
        pygame.draw.rect(
            surface,
            C_HOLE_BACK,
            (BOARD_X, BOARD_Y, BOARD_W, BOARD_H),
            border_radius=rad,
        )

    def _draw_discs(self, game, surface) -> None:
        """Draw placed discs, the falling disc and the board."""
        anim = self.anim
        for r in range(ROWS):
            for c in range(COLS):
                piece = game.board[r][c]
                if piece and not (anim and anim.row == r and anim.col == c):
                    x_pos, y_pos = cell_center(r, c)
                    draw_disc(surface, x_pos, y_pos, DISC_R, piece)
        if anim:
            draw_disc(surface, anim.x, int(anim.y), DISC_R, anim.player)
        surface.blit(
            self.board_surf_alt if _ALT else self.board_surf,
            (BOARD_X, BOARD_Y),
        )

    def _draw_hover_preview(self, game, surface) -> None:
        """Draw the column highlight and the preview disc."""
        # hover highlight + preview
        if (
            self.sel_col is not None
            and self.human_can_move()
            and column_available(game.board, self.sel_col)
        ):
            c = self.sel_col
            surface.blit(self.col_hl, (BOARD_X + PAD + c * CELL, BOARD_Y))
            pl = game.current if self.mode != "ai" else 1
            surface.blit(
                (self.ghosts_alt if _ALT else self.ghosts)[pl],
                (cell_center(0, c)[0] - DISC_R - 2, BOARD_Y - 44 - DISC_R - 2),
            )
            lr = lowest_empty_row(game.board, c)
            x_pos, y_pos = cell_center(lr, c)
            pygame.draw.circle(
                surface, PLAYER_COLORS[pl][0], (x_pos, y_pos), HOLE_R - 3, 3
            )

    def _draw_winning_line(self, game, surface) -> None:
        """Highlight the four winning discs."""
        # winning sequence
        if game.winner and self.anim is None and game.win_cells:
            pulse = 0.5 + 0.5 * math.sin(self.t * 7)
            pts = [cell_center(r, c) for r, c in game.win_cells]
            pygame.draw.line(
                surface, lerp_color(C_GOLD, C_WHITE, pulse), pts[0], pts[-1], 8
            )
            for x_pos, y_pos in pts:
                draw_disc(
                    surface, x_pos, y_pos, DISC_R + int(2 * pulse), game.winner
                )
                pygame.draw.circle(
                    surface,
                    lerp_color(C_GOLD, C_WHITE, pulse),
                    (x_pos, y_pos),
                    HOLE_R - 1,
                    4,
                )

    def _draw_particles(self, surface) -> None:
        """Draw the sparkle particles."""
        for x_pos, y_pos, _, _, life, maxlife, color, size in self.fx:
            pygame.draw.circle(
                surface,
                lerp_color(C_BG_BOT, color, life / maxlife),
                (int(x_pos), int(y_pos)),
                size,
            )

    def _draw_pause_overlay(self, surface) -> None:
        """Draw the pause menu on top of the game."""
        if self.paused:
            surface.blit(self.dim, (0, 0))
            draw_panel(surface, pygame.Rect(BASE_W // 2 - 230, 190, 460, 320))
            draw_title(
                surface, "Game Paused", 46, (BASE_W // 2, 232), max_w=400
            )
            if self.mode in ("host", "client"):
                draw_text(
                    surface,
                    "Online matches keep running while you pause.",
                    16,
                    C_MUTED,
                    (BASE_W // 2, 272),
                    max_w=420,
                )
            self.draw_buttons()

    def draw_error(self) -> None:
        """Draw the error dialog."""
        surface = self.canvas
        if self.error is None:
            return
        title, msg, _ = self.error
        surface.blit(self.dim, (0, 0))
        draw_panel(
            surface,
            pygame.Rect(BASE_W // 2 - 310, 200, 620, 300),
            border=C_RED,
        )
        draw_text(
            surface,
            title,
            38,
            C_RED_D,
            (BASE_W // 2, 245),
            bold=True,
            max_w=560,
        )
        for i, line in enumerate(wrap_text(msg, 22, 540)[:4]):
            draw_text(
                surface,
                line,
                22,
                C_TEXT,
                (BASE_W // 2, 306 + i * 28),
                max_w=560,
            )
        self.err_btn.draw(surface)

    # ---- main loop ---------------------------------------------- #
    def run(self) -> None:
        """Run the main loop until the window is closed."""
        try:
            while self.running:
                dt = min(self.clock.tick(self.settings.fps) / 1000.0, 0.05)
                self.compute_view()
                self.mouse = self.to_virtual(pygame.mouse.get_pos())
                for event in pygame.event.get():
                    self.handle_event(event)
                self.process_network()
                self.update(dt)
                self.draw()
                self.present()
        finally:
            self.close_net()
            pygame.quit()


def main() -> None:
    """Create the application and run it."""
    App().run()


if __name__ == "__main__":
    main()
