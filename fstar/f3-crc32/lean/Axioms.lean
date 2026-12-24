/- VP-F3 bar 6: axioms of the Lean CRC-32 used in the cross-check, and a kernel check of the
   standard check value CRC-32("123456789") = 0xCBF43926 on the copied definition. -/
import CrcX

theorem Png.crc32_check_value :
    Png.crc32 ⟨#[0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]⟩ 0 9 = 0xCBF43926 := by
  decide +kernel

theorem Png.crc32_empty : Png.crc32 ByteArray.empty 0 0 = 0 := by decide +kernel

#print axioms Png.crcByte
#print axioms Png.crcTable
#print axioms Png.crcGo
#print axioms Png.crc32
#print axioms Png.crc32_check_value
#print axioms Png.crc32_empty
