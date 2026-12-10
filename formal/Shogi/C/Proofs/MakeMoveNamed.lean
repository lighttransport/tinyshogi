/-
  R5 fid 41: named states for the per-case capstone instantiations.

  The fully expanded `bNormalS8 (mmTailStart2 ...) ...` / `mmT5FS' (...) ...`
  terms time out at `whnf` in theorem statements, so the branch and counters
  states of the non-capturing normal branch are named here (like `mmT5FS`).
-/
import Shogi.C.Proofs.MakeMoveSuccess
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- The branch state after `bNormal`'s `src` clear, at the canonical
    prologue/tail-start state (normal, non-capturing move: only the `src`
    clear is written). -/
def mmBranch (posBlock moveBlock n src : Nat) (M : Mem) (Bmove : Block) (sv : Nat)
    (q : Piece) (h g : Nat) : State :=
  bNormalS8 (mmTailStart2 posBlock moveBlock n M Bmove sv) q.code q (h ^^^ g)
    ((mmPostHash posBlock moveBlock n M Bmove sv h g).mem.write posBlock src (encodeLE 1 0))

/-- The counters state (`mmT5FS'`) of the non-capturing branch. -/
def mmFS (posBlock moveBlock n src dst mn : Nat) (M : Mem) (Bmove : Block) (sv nh : Nat)
    (q : Piece) (h g : Nat) : State :=
  mmT5FS' (mmBranch posBlock moveBlock n src M Bmove sv q h g) posBlock dst sv mn nh q.code
    q.type.code

theorem mmBranch_locals0 {posBlock moveBlock n src : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} {q : Piece} :
    (mmBranch posBlock moveBlock n src M Bmove sv q h g).locals 0 = some (posPtr' posBlock) := by
  have hidx0 : List.findIdx? (fun x => x == (0 : Nat)) [0, 1, 2, 3] = some 0 := by decide
  simp [mmBranch, bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2,
    bNormalS1, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry, frameLocals,
    Gen.shogi_make_move_internal, Locals.upd, List.idxOf?, hidx0]

theorem mmBranch_ro {posBlock moveBlock n src : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} {q : Piece} :
    (mmBranch posBlock moveBlock n src M Bmove sv q h g).ro = false := rfl

theorem mmBranch_mem {posBlock moveBlock n src : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} {q : Piece} :
    (mmBranch posBlock moveBlock n src M Bmove sv q h g).mem =
      (mmPostHash posBlock moveBlock n M Bmove sv h g).mem.write posBlock src (encodeLE 1 0) := rfl

theorem mmFS_locals0 {posBlock moveBlock n src dst mn : Nat} {M : Mem} {Bmove : Block}
    {sv nh : Nat} {q : Piece} {h g : Nat} :
    (mmFS posBlock moveBlock n src dst mn M Bmove sv nh q h g).locals 0 =
      some (posPtr' posBlock) := by
  simp [mmFS, mmT5FS', Locals.upd]
  exact mmBranch_locals0

theorem mmFS_ro {posBlock moveBlock n src dst mn : Nat} {M : Mem} {Bmove : Block}
    {sv nh : Nat} {q : Piece} {h g : Nat} :
    (mmFS posBlock moveBlock n src dst mn M Bmove sv nh q h g).ro = false := rfl


theorem mmBranch_mem_posBlock {posBlock moveBlock n src : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} {q : Piece}
    (hpos : (mmPostHash posBlock moveBlock n M Bmove sv h g).mem posBlock =
      some (encodeW p w ++ T)) :
    (mmBranch posBlock moveBlock n src M Bmove sv q h g).mem posBlock =
      some (wr1 (encodeW p w ++ T) src 0) := by
  rw [mmBranch_mem]
  rw [write_some2 posBlock src (encodeLE 1 0) hpos]
  rfl

/-- The `mmFS` block after the non-capturing, non-promoting branch. -/
theorem mmFS_encodeW_nocap {K : Keys} {posBlock moveBlock n src dst mn : Nat} {M : Mem}
    {Bmove : Block} {p : Position} {w T : List UInt8} {sv nh h g : Nat} {q : Piece}
    (hposM : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hS : p.Shaped) (hpc : p.pieceAt ⟨src, hsrc81⟩ = some q)
    (hpd : p.pieceAt ⟨dst, hdst81⟩ = none)
    (hcol : q.color = p.side) (hnking : q.type ≠ .king)
    (hnsd : (⟨src, hsrc81⟩ : Square) ≠ ⟨dst, hdst81⟩)
    (hqc : q.code = (pieceByte (some (movedPiece p.side q false))).toNat)
    (hfresh : Fresh M n) (hBmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length) :
    ∃ T', (mmFS posBlock moveBlock n src dst mn M Bmove (q.color.idx)
        ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) q h g).mem posBlock =
      some (encodeW (p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false))
        (encodeLE 4 (mn + 1) ++ encodeLE 8
          ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
            K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)) ++ T') := by
  have hposSP : (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem posBlock =
      some (encodeW p w ++ T) := by
    rw [mmPostHash_mem]
    have hpos0 := mmPrologueEnd_posBlock_ne_zero hfresh hposM hw
    have hpn := mmPrologueEnd_posBlock_ne_n hfresh hposM
    rw [mmPrologueEnd_mem_pos hpos0 hpn]; exact hposM
  exact mmT5FS'_encodeW_nocap (s := mmBranch posBlock moveBlock n src M Bmove (q.color.idx) q h g)
    (posBlock := posBlock) (dst := dst) (cidx := q.color.idx) (side := q.color.idx) (mn := mn)
    (nh := (h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (qc := q.code) (tc := q.type.code) (p := p) (w := w) (T := T)
    (src := ⟨src, hsrc81⟩) (d := ⟨dst, hdst81⟩) (pc := q) (pr := false)
    (mmBranch_mem_posBlock hposSP) hS hpc hpd
    (by simpa [movedPiece] using hnking)
    (fun c' e => by rw [hpd] at e; cases e) hnsd hqc rfl (by rw [hcol]) hw

end Shogi.C.Proofs
