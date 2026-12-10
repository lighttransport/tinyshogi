/-
  R5 fid 41: block-level composition of a normal move's byte stores.

  The branch writes the hand byte (captures), clears `src`; the tail sets `dst`
  to the moved piece and flips the side.  `encodeW_play_normal_nocap` (in
  `MakeMoveTail5Final`) and `encodeW_play_normal_cap` (here) turn that write
  chain into `encodeW (p.play m) w`.  The king case is
  `encodeW_play_normal_king_board` in `MakeMoveTail5King`.
-/
import Shogi.C.Proofs.MakeMoveTail5King
import Shogi.C.Proofs.MakeMoveTail5Final
import Shogi.C.Proofs.MakeMoveNull
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- The branch block of a capturing normal move: hand byte, `src` clear, `dst`
    set to the moved piece and the side flip. -/
theorem encodeW_play_normal_cap {p : Position} {w T : List UInt8} {i : Fin 7}
    {n : Nat} {s d : Square} {pc r : Piece} {pr : Bool}
    (hS : p.Shaped) (hpc : p.pieceAt s = some pc)
    (hpd : p.pieceAt d = some r) (hhand : r.type.unpromote.handIndex = some i)
    (hn : n = p.hand p.side i + 1) (hn256 : n < 256)
    (hk : (movedPiece p.side pc pr).type ≠ .king)
    (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) (hnsd : s ≠ d) :
    (wr1 (wr1 (wr1 (encodeW p w ++ T) (81 + 7 * p.side.idx + i.val) n.toUInt8)
        s.val 0) d.val (pieceByte (some (movedPiece p.side pc pr)))).take 96 ++
      le32 (p.side.opp).idx ++
      (wr1 (wr1 (wr1 (encodeW p w ++ T) (81 + 7 * p.side.idx + i.val) n.toUInt8)
        s.val 0) d.val (pieceByte (some (movedPiece p.side pc pr)))).drop 100
      = encodeW (p.play (.normal s d pr)) w ++ T := by
  have hpcK : pc.type ≠ .king := by
    intro h
    apply hk
    simp only [movedPiece]
    cases pr <;> simp [h, promote_king]
  have hs : ∀ c', p.pieceAt s ≠ some (⟨c', .king⟩ : Piece) := by
    intro c' e
    rw [hpc] at e
    have hpce : pc = ⟨c', .king⟩ := Option.some.inj e
    exact hpcK (by rw [hpce])
  let p1 : Position :=
    { p with hands := p.hands.set p.side i n, board := Position.setSq p.board s none }
  have hS1 : p1.board.length = 81 := by simp [p1, setSq_length, hS.1]
  have h1 : wr1 (wr1 (encodeW p w ++ T) (81 + 7 * p.side.idx + i.val) n.toUInt8) s.val 0
      = encodeW p1 w ++ T := by
    simpa [wr1, p1] using encodeW_hand_clear (p := p) (w := w) (T := T) (c := p.side)
      (i := i) (n := n) (s := s) hS hn256 hs
  have hpd1 : p1.pieceAt d = p.pieceAt d := by
    simp only [p1, Position.pieceAt, Position.setSq, List.getD_eq_getElem?_getD,
      List.getElem?_set]
    rw [ite_eq_right (show ¬ s.val = d.val from fun h => hnsd (Fin.ext h))]
  have hd1 : ∀ c', p1.pieceAt d ≠ some (⟨c', .king⟩ : Piece) := by
    intro c' e
    exact hd c' (by rw [← hpd1]; exact e)
  let p2 : Position :=
    { p1 with board := Position.setSq p1.board d (some (movedPiece p.side pc pr)) }
  have h2 : wr1 (encodeW p1 w ++ T) d.val (pieceByte (some (movedPiece p.side pc pr)))
      = encodeW p2 w ++ T := by
    simpa only [wr1] using encodeW_set_piece (p := p1) (w := w) (T := T) (s := d)
      (pc := movedPiece p.side pc pr) hS1 hk hd1
  have h3 : (encodeW p2 w ++ T).take 96 ++ le32 (p.side.opp).idx ++ (encodeW p2 w ++ T).drop 100
      = encodeW { p2 with side := p.side.opp } w ++ T :=
    encodeW_side p2 w T (p.side.opp)
  rw [h1, h2, h3]
  have hpos : ({ p2 with side := p.side.opp } : Position) =
      { p.play (.normal s d pr) with moveNumber := p.moveNumber } := by
    simp only [p1, p2, Position.play, hpc, hpd, hhand, hn, movedPiece]
  rw [hpos, encodeW_moveNumber]

theorem encodeW_play_normal_king {p : Position} {w T : List UInt8} {s d : Square} {pc : Piece}
    {pr : Bool} (hS : p.Shaped) (hK : KingsUnique p) (hpc : p.pieceAt s = some pc)
    (hcol : pc.color = p.side) (hk : pc.type = .king)
    (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) (hnes : p.pieceAt d = none)
    (hw : w.length = 12) :
    (wr1 (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val (pieceByte (some pc)))
        (112 + pc.color.idx) d.val.toUInt8).take 96 ++
      le32 (p.side.opp).idx ++
      (wr1 (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val (pieceByte (some pc)))
        (112 + pc.color.idx) d.val.toUInt8).drop 100
      = encodeW (p.play (.normal s d pr)) w ++ T := by
  have hmv : movedPiece p.side pc pr = pc := by
    obtain ⟨c, t⟩ := pc
    have hc : p.side = c := hcol.symm
    have ht : t = .king := hk
    cases pr
    · simp [movedPiece, hc]
    · simp [movedPiece, hc, ht, promote_king]
  let q : Position := { p with board := Position.setSq (Position.setSq p.board s none) d (some pc) }
  have h1' : wr1 (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val (pieceByte (some pc)))
        (112 + pc.color.idx) d.val.toUInt8 = encodeW q w ++ T :=
    encodeW_play_normal_king_board (p := p) (w := w) (T := T) (s := s) (d := d)
      (pc := pc) hS hK hpc hcol hk hd hw
  have h2 : (encodeW q w ++ T).take 96 ++ le32 (p.side.opp).idx ++ (encodeW q w ++ T).drop 100
      = encodeW { q with side := p.side.opp } w ++ T :=
    encodeW_side q w T (p.side.opp)
  rw [h1', h2]
  have hpos : ({ q with side := p.side.opp } : Position) =
      { p.play (.normal s d pr) with moveNumber := p.moveNumber } := by
    simp only [q, Position.play, hpc, hnes]
    rw [show ({ color := p.side, type := if pr = true then pc.type.promote else pc.type } : Piece) = pc
      from hmv]
  rw [hpos, encodeW_moveNumber]

end Shogi.C.Proofs
