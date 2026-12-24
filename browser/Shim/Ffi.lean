/-! VP-B4: the five foreign functions of the window shim `shim/vpshim.c`, the only C in the
browser. Nothing in this file is proved; the C, SDL2, the X server and the Lean runtime are
the trust base (TRUST-BOUNDARY.md). Ownership: every ByteArray argument is borrowed (`@&`),
every ByteArray result is a fresh object owned by Lean. -/
namespace Shim

/-- Open the single window, `w × h` pixels at (0,0). Error if one is open or the size is 0
or above 16384. -/
@[extern "vp_open"] opaque openWin (w h : UInt32) : IO Unit

/-- Fill the window with `canvas` (0xRRGGBB), then each 20-byte record of `cmds` in order,
then present. A record whose fifth field has bit 31 set is an image (VP-B5): its `w × h` RGBA
block starts at byte `field − 2^31` of `pix` and is alpha-blended at `(x, y)`. Error if no
window is open, `cmds.size` is not a multiple of 20, or an image record leaves the window or
the pool (`Nav.frame_records` proves Lean never sends one). -/
@[extern "vp_draw"] opaque draw (canvas : UInt32) (cmds : @& ByteArray) (pix : @& ByteArray) : IO Unit

/-- The window surface as packed RGB24 rows (`w * h * 3` bytes). -/
@[extern "vp_grab"] opaque grab : IO ByteArray

/-- Wait up to `timeoutMs` for one input event; the record format is `Shim.decode`'s. -/
@[extern "vp_next"] opaque next (timeoutMs : UInt32) : IO ByteArray

/-- Destroy the window and shut SDL down (no-op if none is open). -/
@[extern "vp_close"] opaque close : IO Unit

end Shim
