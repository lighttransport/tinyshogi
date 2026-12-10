/-
  R5 fid 41: the king-move board block of a normal move.

  Clearing `src`, setting `dst` to the king and storing the new king square
  are the three byte writes that make the `src`/`dst` board block, plus the
  king-square bytes, match `p.play (.normal s d pr)`.  The non-king board
  stores are in `MakeMoveTail5Final` (`encodeW_clear`/`encodeW_set_piece`).
-/
import Shogi.C.Proofs.R2Reads
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

theorem wr1_append_of_lt {B T : List UInt8} {o : Nat} {b : UInt8} (h : o < B.length) :
    wr1 (B ++ T) o b = B.set o b ++ T := by
  rw [wr1_eq_set _ _ _ (by simp; omega), List.set_append_left _ _ h]

/-- Clearing `src` and setting `dst` to the moved king (plus the king-square
    store at `112 + c.idx`) keeps the `encodeW` shape. -/
theorem encodeW_play_normal_king_board {p : Position} {w T : List UInt8}
    {s d : Square} {pc : Piece}
    (hS : p.Shaped) (hK : KingsUnique p) (hpc : p.pieceAt s = some pc)
    (hcol : pc.color = p.side) (hk : pc.type = .king)
    (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) (hw : w.length = 12) :
    wr1 (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val (pieceByte (some pc)))
        (112 + pc.color.idx) d.val.toUInt8
      = encodeW { p with board := Position.setSq (Position.setSq p.board s none) d (some pc) } w ++ T := by
  obtain ⟨c, t⟩ := pc
  cases hk
  let q : Position :=
    { p with board := Position.setSq (Position.setSq p.board s none) d (some (⟨c, .king⟩ : Piece)) }
  change wr1 (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val (pieceByte (some (⟨c, .king⟩ : Piece))))
        (112 + c.idx) d.val.toUInt8 = encodeW q w ++ T
  have hS1 : (Position.setSq p.board s none).length = 81 := by rw [setSq_length]; exact hS.1
  have hqpiece : ∀ y, q.pieceAt y =
      if y = d then some (⟨c, .king⟩ : Piece) else if y = s then none else p.pieceAt y := by
    intro y
    simp only [q, pieceAt_setSq p (Position.setSq p.board s none) hS1 d (some (⟨c, .king⟩ : Piece)) y,
      pieceAt_setSq p p.board hS.1 s none y]
  have hmv : movedPiece p.side (⟨c, .king⟩ : Piece) false = ⟨c, .king⟩ := by
    simp only [movedPiece, Bool.false_eq_true, ite_false]
    rw [← hcol]
  have hpiece : ∀ x, q.pieceAt x = (p.play (.normal s d false)).pieceAt x := by
    intro x
    rw [hqpiece x, play_normal_pieceAt p hS.1 (pr := false) hpc x, hmv]
  have hks : ∀ c', q.kingSquare c' = kingAfter p s d (⟨c, .king⟩ : Piece) c' := by
    intro c'
    rw [kingSquare_congr (p := q) (q := p.play (.normal s d false)) hpiece c']
    exact play_normal_kingSquare p hS.1 hK hpc hcol hd c'
  have hkA_same : kingAfter p s d (⟨c, .king⟩ : Piece) c = some d := by
    simp [kingAfter]
  have hkA_other : ∀ c', c' ≠ c → kingAfter p s d (⟨c, .king⟩ : Piece) c' = p.kingSquare c' := by
    intro c' hne
    simp [kingAfter, hne]
  have hkq : ∀ c', kingByte q c' = if c = c' then d.val.toUInt8 else kingByte p c' := by
    intro c'
    unfold kingByte
    rw [hks c']
    by_cases h : c = c'
    · subst h; rw [hkA_same]; simp
    · rw [hkA_other c' (fun e => h e.symm), ite_eq_right h]
  have hset : (((encodeW p w).set s.val 0).set d.val (pieceByte (some (⟨c, .king⟩ : Piece)))).set
      (112 + c.idx) d.val.toUInt8 = encodeW q w := by
    rw [encodeW_encW p]
    rw [show (0 : UInt8) = pieceByte (none : Option Piece) by rfl]
    rw [encW_set_boardG _ _ _ _ _ hw s none]
    rw [encW_set_boardG _ _ _ _ _ hw d (some (⟨c, .king⟩ : Piece))]
    rw [encW_set_king _ _ _ _ _ hw c d.val.toUInt8]
    rw [encodeW_encW q]
    apply encW_congr
    · intro y; exact (hqpiece y).symm
    · intro c' i; rfl
    · exact (hkq .black).symm
    · exact (hkq .white).symm
  have hlenB : (encodeW p w).length = 114 := encodeW_length p hw
  have hc : c.idx < 2 := by cases c <;> decide
  rw [wr1_append_of_lt (B := encodeW p w) (by rw [hlenB]; omega)]
  rw [wr1_append_of_lt (B := (encodeW p w).set s.val 0) (by rw [List.length_set, hlenB]; omega)]
  rw [wr1_append_of_lt (B := ((encodeW p w).set s.val 0).set d.val (pieceByte (some (⟨c, .king⟩ : Piece))))
    (by rw [List.length_set, List.length_set, hlenB]; omega)]
  rw [hset]

end Shogi.C.Proofs
