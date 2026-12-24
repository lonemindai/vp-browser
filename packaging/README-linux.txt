VP-Browser v0.2 for Linux (64-bit x86)

A small research web browser. It opens its own 800x600 window.

INSTALL FIRST
SDL2. Debian or Ubuntu:   sudo apt install libsdl2-2.0-0

START
  ./run.sh                 the start page
  ./run.sh page.html       a page of your own (a local file)

KEYS
Tab, Shift+Tab       next / previous link or field
Enter                open the link, or submit the form
Backspace            back (in a field: delete)
Shift+Backspace      forward
Arrows, Page Up, Page Down, Home, End    scroll
Esc                  close

LIMITS
- Local files only; the engine has no network code. The lonemind.ai link on the
  start page shows a short note here; only the Windows program fetches that page.
- No JavaScript, and no images other than PNG. Lists, tables and buttons are left out
  of the page.
- It closes by itself after an hour without input.

To check the files:   sha256sum -c SHA256SUMS
Source, what is proved and what is not: https://github.com/lonemindai/vp-browser
Third-party licences: the LICENSES folder.
