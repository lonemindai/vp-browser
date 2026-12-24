VP-Browser v0.2 for Windows

WHAT THIS IS
A small research web browser. VPBrowser.exe is a window; the browser engine
(the file vpb9) is a Linux program that runs inside WSL, the Linux system of
Windows. It is not a native Windows port.

INSTALL FIRST
1. Windows 10 or 11, 64-bit, with .NET Framework 4 (normally already there).
2. WSL with Ubuntu or Debian as the default distribution. If you have none, run
   this in PowerShell and restart:   wsl --install
3. In WSL:
     sudo apt update
     sudo apt install python3 python3-pil xvfb xauth libsdl2-2.0-0 libxtst6 ca-certificates

START
Unpack the whole zip first, then double-click VPBrowser.exe. Starting takes a few
seconds. If a package is missing, the window names it.
The program is not signed, so Windows may warn about an unknown publisher.

KEYS
Tab, Shift+Tab       next / previous link or field
Enter                open the link, or submit the form
Backspace            back (in a field: delete)
Shift+Backspace      forward
Arrows, wheel, Page Up, Page Down, Home, End    scroll
Esc                  close

LIMITS
- It shows the pages in this folder, plus one live page: the lonemind.ai homepage,
  fetched over HTTPS when the program starts. Links on that page do not open.
- No JavaScript, and no images other than PNG. Lists, tables and buttons are left out
  of the page.
- Typed characters are those of a US keyboard.
- It closes by itself after an hour without input.

FILES
SHA256SUMS lists every file. To check, in this folder in WSL:
  sha256sum -c SHA256SUMS
The program changes no Windows settings and installs nothing. While it runs it uses
a temporary folder in WSL and removes it at the end.
Source, what is proved and what is not: https://github.com/lonemindai/vp-browser
Third-party licences: the LICENSES folder.
