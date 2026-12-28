"""Play in the real window on Linux, macOS or Windows and keep pictures of the screen, with the mouse pointer.

    python3 SRC/LEAN/test/window.py PROGRAM PICTURES

PROGRAM is the program itself (on a Mac the file in Contents/MacOS). Needs a screen, and on a Mac the permission to send
keys and to record the screen, which the machines of GitHub Actions give. On Linux it needs an X display with a window
manager, and xdotool, wmctrl, xwininfo, xprop, ImageMagick and Pillow.
"""
import os
import pathlib
import subprocess
import sys
import tempfile
import time

program, pictures = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2])
pictures.mkdir(parents=True, exist_ok=True)
MAC, LINUX = sys.platform == "darwin", sys.platform == "linux"
NEW_GAME = (47562, 14000)  # hundredths of the usual window: inside the button "New Game", see `newGameButton` in CODE/Draw.lean
BOARD = (29000, 45000)  # no button here


def need(ok, what):
    if not ok:
        raise SystemExit(f"window.py: {what}")


def until(what, test, seconds=20):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        need(process.poll() is None, f"{what}: the program ended with {process.poll()}")
        if value := test():
            return value
        time.sleep(0.1)
    raise SystemExit(f"window.py: timeout: {what}")


if MAC:
    def script(text):
        done = subprocess.run(["osascript", "-e", text], capture_output=True, text=True, timeout=60)
        if done.returncode:
            print("osascript:", text, "->", done.stderr.strip(), flush=True)
            return None
        return done.stdout.strip()

    def tell(text):
        return script(f'tell application "System Events" to tell (first process whose unix id is {process.pid}) to {text}')

    def place():
        answer = tell("get {position, size} of window 1")
        return [int(n) for n in answer.split(",")] if answer else None

    TITLE = 28  # The title bar, in points.

    def content():
        x, y, w, h = place()
        return x, y + TITLE, w, h - TITLE

    KEYS = {"left": 123, "right": 124, "down": 125, "up": 126, "f1": 122}

    def key(name):
        script(f'tell application "System Events" to key code {KEYS[name]}')

    def mouse(x, y, kinds):
        subprocess.run(["osascript", "-l", "JavaScript", "-e", f"""
            ObjC.import("CoreGraphics");
            for (const kind of {kinds}) {{
                $.CGEventPost(0, $.CGEventCreateMouseEvent(null, kind, $.CGPointMake({x}, {y}), 0));
                delay(0.1);
            }}"""], check=True, timeout=60)

    def move(x, y):
        mouse(x - 3, y, [5])
        mouse(x, y, [5])

    def click(x, y):
        mouse(x, y, [5, 1, 2])  # move, press, release

    def hand():
        return None  # A program cannot ask macOS for the pointer of another one: look at the pictures.

    def front():
        tell("set frontmost to true")

    def shot(name):
        subprocess.run(["screencapture", "-x", "-C", str(pictures / (name + ".png"))], check=True)

    def close():
        script('tell application "System Events" to keystroke "q" using command down')
elif LINUX:
    import ctypes

    def run(*command):
        return subprocess.run(command, capture_output=True, text=True, timeout=60).stdout.strip()

    def window(title="Lean 2048"):
        found = run("xdotool", "search", "--onlyvisible", "--name", f"^{title}$").split()
        return found[0] if found else None

    def content(title="Lean 2048"):
        lines = [line.split(":") for line in run("xwininfo", "-id", window(title)).splitlines()]
        info = {line[0].strip(): line[1].strip() for line in lines if len(line) == 2}
        return [int(info[name]) for name in ("Absolute upper-left X", "Absolute upper-left Y", "Width", "Height")]

    def place():
        return content() if window() else None

    KEYS = {"left": "Left", "right": "Right", "down": "Down", "up": "Up", "f1": "F1"}

    def key(name):
        run("xdotool", "key", KEYS[name])

    def move(x, y):
        run("xdotool", "mousemove", str(x), str(y))

    def click(x, y):
        run("xdotool", "mousemove", str(x), str(y), "sleep", "0.1", "click", "1")

    def front():
        run("xdotool", "windowactivate", "--sync", window())

    class CursorImage(ctypes.Structure):
        _fields_ = [("x", ctypes.c_short), ("y", ctypes.c_short), ("width", ctypes.c_ushort), ("height", ctypes.c_ushort),
                    ("xhot", ctypes.c_ushort), ("yhot", ctypes.c_ushort), ("serial", ctypes.c_ulong),
                    ("pixels", ctypes.POINTER(ctypes.c_ulong)), ("atom", ctypes.c_ulong), ("name", ctypes.c_char_p)]

    os.environ["XCURSOR_CORE"] = "1"  # `hand` compares with the server's own font, not with a theme of the desktop
    x11, fixes = ctypes.CDLL("libX11.so.6"), ctypes.CDLL("libXfixes.so.3")
    x11.XOpenDisplay.restype = ctypes.c_void_p
    fixes.XFixesGetCursorImage.argtypes, fixes.XFixesGetCursorImage.restype = [ctypes.c_void_p], ctypes.POINTER(CursorImage)
    display = x11.XOpenDisplay(None)

    def pointer():
        """The picture of the mouse pointer and its corner on the screen."""
        from PIL import Image
        c = fixes.XFixesGetCursorImage(display).contents
        words = [c.pixels[i] & 0xFFFFFFFF for i in range(c.width * c.height)]
        image = Image.new("RGBA", (c.width, c.height))
        image.putdata([(v >> 16 & 255, v >> 8 & 255, v & 255, v >> 24) for v in words])
        return image, (c.x - c.xhot, c.y - c.yhot)

    def hand():
        """Whether the pointer is the hand of the server's cursor font (glyph 60), made here for comparison."""
        root = x11.XDefaultRootWindow(ctypes.c_void_p(display))
        shown = pointer()[0].tobytes()
        small = x11.XCreateSimpleWindow(ctypes.c_void_p(display), root, 0, 0, 4000, 4000, 0, 0, 0)

        class Attributes(ctypes.Structure):
            _fields_ = [("before", ctypes.c_ulong * 10), ("override", ctypes.c_int), ("colormap", ctypes.c_ulong),
                        ("cursor", ctypes.c_ulong)]
        x11.XChangeWindowAttributes(ctypes.c_void_p(display), small, 1 << 9, ctypes.byref(Attributes(override=1)))
        x11.XDefineCursor(ctypes.c_void_p(display), small, x11.XCreateFontCursor(ctypes.c_void_p(display), 60))
        x11.XMapRaised(ctypes.c_void_p(display), small)
        x11.XSync(ctypes.c_void_p(display), 0)
        time.sleep(0.3)
        wanted = pointer()[0].tobytes()
        x11.XDestroyWindow(ctypes.c_void_p(display), small)
        x11.XSync(ctypes.c_void_p(display), 0)
        time.sleep(0.5)
        return shown == wanted

    def shot(name):
        from PIL import Image
        file = pictures / (name + ".png")
        subprocess.run(["import", "-window", "root", str(file)], check=True)
        image, corner = pointer()
        with Image.open(file) as screen:
            whole = screen.convert("RGBA")
        whole.alpha_composite(image, (max(0, corner[0]), max(0, corner[1])))
        whole.convert("RGB").save(file)

    def close(title="Lean 2048"):
        run("wmctrl", "-i", "-c", hex(int(window(title))))
else:
    import ctypes
    import ctypes.wintypes as w
    user = ctypes.WinDLL("user32")
    user.FindWindowW.restype = w.HWND
    user.FindWindowW.argtypes = [w.LPCWSTR, w.LPCWSTR]
    for name in ("GetClientRect", "ClientToScreen", "SetForegroundWindow", "PostMessageW", "GetDpiForWindow"):
        getattr(user, name).argtypes = [w.HWND] + {"GetClientRect": [ctypes.c_void_p], "ClientToScreen": [ctypes.c_void_p],
                                                   "PostMessageW": [w.UINT, w.WPARAM, w.LPARAM]}.get(name, [])
    user.SetProcessDpiAwarenessContext.argtypes = [ctypes.c_void_p]
    user.SetProcessDpiAwarenessContext(ctypes.c_void_p(-4))

    def window():
        return user.FindWindowW("LeanGtkWindow", "Lean 2048")

    def place():
        return content() if window() else None

    def content():
        size, corner = w.RECT(), w.POINT()
        user.GetClientRect(window(), ctypes.byref(size))
        user.ClientToScreen(window(), ctypes.byref(corner))
        return corner.x, corner.y, size.right, size.bottom

    KEYS = {"left": 0x25, "up": 0x26, "right": 0x27, "down": 0x28, "f1": 0x70}

    def key(name):
        extended = 0 if name == "f1" else 1
        code = user.MapVirtualKeyW(KEYS[name], 0)
        user.keybd_event(KEYS[name], code, extended, 0)
        user.keybd_event(KEYS[name], code, extended | 2, 0)

    def move(x, y):
        user.SetCursorPos(x - 3, y)
        time.sleep(0.1)
        user.SetCursorPos(x, y)

    class CursorInfo(ctypes.Structure):
        _fields_ = [("size", w.DWORD), ("flags", w.DWORD), ("cursor", w.HANDLE), ("place", w.POINT)]

    def cursor():
        info = CursorInfo(size=ctypes.sizeof(CursorInfo))
        user.GetCursorInfo(ctypes.byref(info))
        return info

    def hand():
        """Whether the pointer is a hand. Without a mouse Windows shows none; then the one that the window has set."""
        user.LoadCursorW.restype, user.LoadCursorW.argtypes = w.HANDLE, [w.HANDLE, ctypes.c_void_p]
        user.GetCursor.restype = w.HANDLE
        user.GetWindowThreadProcessId.argtypes = [w.HWND, ctypes.c_void_p]
        info = cursor()
        shown = info.cursor if info.flags == 1 else None
        if shown is None:
            user.PeekMessageW(ctypes.byref(w.MSG()), None, 0, 0, 0)  # gives this thread an input queue to attach
            me, its = ctypes.WinDLL("kernel32").GetCurrentThreadId(), user.GetWindowThreadProcessId(window(), None)
            if user.AttachThreadInput(me, its, True):
                shown = user.GetCursor()
                user.AttachThreadInput(me, its, False)
        names = {user.LoadCursorW(None, 32649): "hand", user.LoadCursorW(None, 32512): "arrow", None: "none"}
        print("pointer:", "shown," if info.flags == 1 else "set but not shown,", names.get(shown, shown), flush=True)
        return None if shown is None else names.get(shown) == "hand"

    def click(x, y):
        user.SetCursorPos(x, y)
        time.sleep(0.1)
        user.mouse_event(2, 0, 0, 0, 0)
        user.mouse_event(4, 0, 0, 0, 0)

    def front():
        user.SetForegroundWindow(window())

    def shot(name):
        path = str((pictures / (name + ".png")).resolve())
        info = cursor()
        pointer = ("" if info.flags != 1 else
                   f"$c = New-Object Windows.Forms.Cursor ([IntPtr]{info.cursor});"
                   f"$c.Draw($g, (New-Object Drawing.Rectangle ({info.place.x} - $c.HotSpot.X), "
                   f"({info.place.y} - $c.HotSpot.Y), $c.Size.Width, $c.Size.Height));")
        subprocess.run(["powershell", "-NoProfile", "-Command",
                        "Add-Type -AssemblyName System.Windows.Forms, System.Drawing;"
                        "$b = [Windows.Forms.Screen]::PrimaryScreen.Bounds;"
                        "$p = New-Object Drawing.Bitmap $b.Width, $b.Height;"
                        "$g = [Drawing.Graphics]::FromImage($p);"
                        "$g.CopyFromScreen($b.Location, [Drawing.Point]::Empty, $b.Size);" + pointer +
                        f"$p.Save('{path}')"], check=True)

    def close():
        user.PostMessageW(window(), 0x10, 0, 0)



def at(spot):
    x, y, width, height = content()
    return x + spot[0] * width // 58000, y + spot[1] * height // 81600


def play():
    """Some moves. One of left and right always moves something in a new game."""
    before = saved.read_text()
    for name in ("left", "right") * 3:
        key(name)
        time.sleep(0.3)
    need(saved.read_text() != before, "the keys did not change the game")


data = pathlib.Path(tempfile.mkdtemp())
saved = data / "game.txt"


def start():
    return subprocess.Popen([str(program)], env=dict(os.environ, LEAN2048_DATA=str(data)))


process = start()
try:
    until("a window", place)
    until("a saved game", saved.exists)
    time.sleep(2)
    front()
    x, y, width, height = content()
    print(f"content {width}x{height} at {x},{y}", flush=True)
    need(abs(width * 816 - height * 580) <= 2 * 816, f"wrong shape: {width}x{height}")
    move(*at(BOARD))
    time.sleep(1)
    shot("1-start")
    need(hand() is not True, "a hand over the board")
    game = saved.read_text()
    for name in ("left", "up", "right", "down") * 6:
        key(name)
        time.sleep(0.3)
    need(saved.read_text() != game, "the keys did not change the saved game")
    move(*at(NEW_GAME))
    time.sleep(1)
    shot("2-played-pointer-on-button")
    need(hand() is not False, "no hand over the button")
    game = saved.read_text()
    click(*at(NEW_GAME))
    until("a new game after the click", lambda: saved.read_text() != game)
    time.sleep(1)
    shot("3-new-game")

    if LINUX:
        about = "About Lean 2048"
        print(run("xprop", "-id", window(), "WM_CLASS"), "| icon:",
              run("xprop", "-id", window(), "-notype", "32c", "_NET_WM_ICON")[:60].replace("\n", " "), flush=True)
        # Holding F1 opens the window and does not close it again.
        run("xdotool", "keydown", "F1", "sleep", "1.5", "keyup", "F1")
        until("the About window", lambda: window(about))
        time.sleep(1)
        print("About:", content(about), flush=True)
        shot("4-about")
        game = saved.read_text()

        def gone(how):
            until(f"no About window after {how}", lambda: not window(about))
            need(window() and process.poll() is None, f"the game went away with the About window after {how}")
            need(saved.read_text() == game, f"{how} did something in the game")
            time.sleep(0.5)

        def opened():
            front()
            key("f1")
            until("the About window again", lambda: window(about))
            time.sleep(0.5)

        run("xdotool", "windowactivate", "--sync", window(about), "key", "Return")
        gone("a key")
        opened()
        x, y, width, height = content(about)
        click(x + width // 2, y + height // 2)
        gone("a click in it")
        opened()
        close(about)
        gone("closing it")
        opened()
        close()
        gone("closing the game")
        front()
        play()
        shot("5-after-about")
    else:
        key("f1")
        time.sleep(1)
        shot("4-about")
        key("f1")  # stays open
        game = saved.read_text()
        key("left")  # only closes the text
        time.sleep(0.5)
        need(saved.read_text() == game, "a key did something under the text about the app")
        play()
    if MAC:
        def middle(what):
            x, y, w, h = [int(n) for n in tell(f"get {{position, size}} of {what}").split(",")]
            return x + w // 2, y + h // 2

        def choose(menu, item, picture):
            click(*middle(f'menu bar item "{menu}" of menu bar 1'))
            time.sleep(1)
            shot(picture)
            click(*middle(f'menu item "{item}" of menu 1 of menu bar item "{menu}" of menu bar 1'))

        for menu in ("Lean 2048", "Game"):
            print(f"menu {menu}:", tell(f'get name of menu items of menu 1 of menu bar item "{menu}" of menu bar 1'), flush=True)
        choose("Lean 2048", "About Lean 2048", "5-app-menu")
        time.sleep(1)
        shot("6-about-from-menu")
        key("left")
        time.sleep(0.5)
        game = saved.read_text()
        choose("Game", "New Game", "7-game-menu")
        until("a new game from the menu", lambda: saved.read_text() != game)
        choose("Lean 2048", "Hide Lean 2048", "7-app-menu-again")
        until("a hidden app", lambda: tell("get visible") == "false")
        tell("set visible to true")
        until("a visible app", lambda: tell("get visible") == "true")
        front()
        time.sleep(1)
        print("resizable:", tell('get value of attribute "AXFullScreenButton" of window 1 is not missing value'),
              flush=True)
    close()
    need(process.wait(timeout=20) == 0, f"exit status {process.returncode}")
    game = saved.read_text()
    process = start()
    until("a window again", place)
    time.sleep(2)
    need(saved.read_text() == game, "opening the game again changed it")
    front()
    shot("8-opened-again")
    play()
    close()
    need(process.wait(timeout=20) == 0, f"exit status {process.returncode} the second time")
    print("window.py: start, keys, pointer, click, About, closing, opening again: OK")
finally:
    try:
        shot("9-last")
    finally:
        if process.poll() is None:
            process.kill()
