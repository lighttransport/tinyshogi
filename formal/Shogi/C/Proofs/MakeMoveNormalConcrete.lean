/-
  R5 fid 41: the normal branch instantiated on a live encoded position: a
  non-capturing, non-promoting move into an empty square, no value hypotheses
  left.
-/
import Shogi.C.Proofs.MakeMoveNormalExec
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- The normal branch of `shogi_make_move_internal`, fully concrete: `q` is
    the piece at `from`, `move.piece = 0`, `move.promote = 0`, the move is not
    a drop, and the destination square is empty. -/
theorem exec_bNormal_concrete {s : State} {posBlock moveBlock : Nat} {Bmove B : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 : Nat}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64) :
    ExS Gen.prog s bNormal .normal
      (bNormalS8 s q.code q
        (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) := by
  have hstore : store (bNormalS7 s q.code q
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).mem (.int ⟨8, false⟩)
      (.ptr posBlock src) (u8 0) = .ok (s.mem.write posBlock src (encodeLE 1 0)) :=
    bDrop8_store (s := bNormalS7 s q.code q
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) hpos
      (by rw [hTlen]; omega)
  exact exec_bNormal_full (nh := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove hBlen hsrc hdst hpiece0 hpromote hdrop
    hsrc81 hdst81 hq hcap hZ hB hBl h8 rfl hstore

end Shogi.C.Proofs
