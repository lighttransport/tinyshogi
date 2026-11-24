import Shogi.C.Model
import Shogi.C.Proofs.Probe1
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

theorem encodeW_getD_board (p : Position) {w : List UInt8} (x : Square) :
    (encodeW p w).getD x.val 0 = pieceByte (p.pieceAt x) := by
  rw [encodeW_getD_lt100 (w := w) p x.val (by omega)]
  rw [encode_enc]
  exact enc_getD_board p.pieceAt p.hand p.side (kingByte p .black) (kingByte p .white) x

theorem encodeW_getD_hand (p : Position) {w : List UInt8} (c : Color) (i : Fin 7) :
    (encodeW p w).getD (81 + 7 * c.idx + i.val) 0 = (p.hand c i).toUInt8 := by
  have hc : c.idx < 2 := by cases c <;> decide
  rw [encodeW_getD_lt100 (w := w) p (81 + 7 * c.idx + i.val) (by omega)]
  rw [encode_enc]
  exact enc_getD_hand p.pieceAt p.hand p.side (kingByte p .black) (kingByte p .white) c i

theorem encodeW_side_bytes (p : Position) {w : List UInt8} :
    ((encodeW p w).drop 96).take 4 = le32 p.side.idx := by
  rw [List.take_drop, encodeW_take100 (w := w) p, encode_enc]
  have hs := enc_side p.pieceAt p.hand p.side (kingByte p .black) (kingByte p .white)
  rw [List.take_drop] at hs
  exact hs

end Shogi.C.Proofs
