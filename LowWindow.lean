/- Adapted from Elliot Glazer and contributors, ternary-goldbach
at bfc85f92f9b4bb369dd488316342444b3da4a666 (Apache-2.0).
See Glazer/LICENSE, Glazer/NOTICE and Glazer/THIRD_PARTY.
Modified to exclude 11, 13, 23 and equal summands. -/
import RestrictedGrid

namespace A397903
open SmallGoldbach.Grid SmallGoldbach.Grid.MiniRows
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem windowLow : Coverage 32 2097158 :=
  restrictedLow (w := 1048576) (k := 106) (code := gridHex% "12b012a01270124011f011c011b011801150110010d0104010300fd00fa00f800f400f200ee00e800e600e500e300df00dc00da00d700d600d100d000cb00c700c500c100be00bc00b900b600b200af00ad00ac00a700a4009d009b009a00980091008c008b0089008600850082007f007c00770076007300710070006e006800620061005f005e00590058005500520050004d004a0049004400430040003e00370035003400320031002f002b00280026002300220020001d001c00190016001400130011000e000d00080007000200010000")
    (by decide) (by decide +kernel) (by decide +kernel)

end A397903
