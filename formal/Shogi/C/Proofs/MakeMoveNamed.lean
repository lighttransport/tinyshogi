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
def mmBranch (posBlock moveBlock n src bh : Nat) (M : Mem) (Bmove : Block) (sv : Nat)
    (q : Piece) (h g : Nat) : State :=
  bNormalS8 (mmPostHash posBlock moveBlock n M Bmove sv h g) q.code q bh
    ((mmPostHash posBlock moveBlock n M Bmove sv h g).mem.write posBlock src (encodeLE 1 0))

/-- The counters state (`mmT5FS'`) of the non-capturing branch. -/
def mmFS (posBlock moveBlock n src bh dst mn : Nat) (M : Mem) (Bmove : Block) (sv nh : Nat)
    (q : Piece) (h g : Nat) : State :=
  mmT5FS' (mmBranch posBlock moveBlock n src bh M Bmove sv q h g) posBlock dst sv mn nh q.code
    q.type.code

theorem mmBranch_locals0 {posBlock moveBlock n src bh : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} {q : Piece} :
    (mmBranch posBlock moveBlock n src bh M Bmove sv q h g).locals 0 = some (posPtr' posBlock) := by
  have hidx0 : List.findIdx? (fun x => x == (0 : Nat)) [0, 1, 2, 3] = some 0 := by decide
  simp [mmBranch, mmPostHash, bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3,
    bNormalS2, bNormalS1, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry, frameLocals,
    Gen.shogi_make_move_internal, Locals.upd, List.idxOf?, hidx0]

theorem mmBranch_ro {posBlock moveBlock n src bh : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} {q : Piece} :
    (mmBranch posBlock moveBlock n src bh M Bmove sv q h g).ro = false := rfl

theorem mmBranch_mem {posBlock moveBlock n src bh : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} {q : Piece} :
    (mmBranch posBlock moveBlock n src bh M Bmove sv q h g).mem =
      (mmPostHash posBlock moveBlock n M Bmove sv h g).mem.write posBlock src (encodeLE 1 0) := rfl

theorem mmFS_locals0 {posBlock moveBlock n src bh dst mn : Nat} {M : Mem} {Bmove : Block}
    {sv nh : Nat} {q : Piece} {h g : Nat} :
    (mmFS posBlock moveBlock n src bh dst mn M Bmove sv nh q h g).locals 0 =
      some (posPtr' posBlock) := by
  simp [mmFS, mmT5FS', Locals.upd]
  exact mmBranch_locals0

theorem mmFS_ro {posBlock moveBlock n src bh dst mn : Nat} {M : Mem} {Bmove : Block}
    {sv nh : Nat} {q : Piece} {h g : Nat} :
    (mmFS posBlock moveBlock n src bh dst mn M Bmove sv nh q h g).ro = false := rfl


theorem mmBranch_mem_posBlock {posBlock moveBlock n src bh : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} {q : Piece}
    (hpos : (mmPostHash posBlock moveBlock n M Bmove sv h g).mem posBlock =
      some (encodeW p w ++ T)) :
    (mmBranch posBlock moveBlock n src bh M Bmove sv q h g).mem posBlock =
      some (wr1 (encodeW p w ++ T) src 0) := by
  rw [mmBranch_mem]
  rw [write_some2 posBlock src (encodeLE 1 0) hpos]
  rfl

/-- The `mmFS` block after the non-capturing, non-promoting branch. -/
theorem mmFS_encodeW_nocap {K : Keys} {posBlock moveBlock n src bh dst mn : Nat} {M : Mem}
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
    ∃ T', (mmFS posBlock moveBlock n src bh dst mn M Bmove (q.color.idx)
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
  exact mmT5FS'_encodeW_nocap (s := mmBranch posBlock moveBlock n src bh M Bmove (q.color.idx) q h g)
    (posBlock := posBlock) (dst := dst) (cidx := q.color.idx) (side := q.color.idx) (mn := mn)
    (nh := (h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (qc := q.code) (tc := q.type.code) (p := p) (w := w) (T := T)
    (src := ⟨src, hsrc81⟩) (d := ⟨dst, hdst81⟩) (pc := q) (pr := false)
    (mmBranch_mem_posBlock hposSP) hS hpc hpd
    (by simpa [movedPiece] using hnking)
    (fun c' e => by rw [hpd] at e; cases e) hnsd hqc rfl (by rw [hcol]) hw

/-- The move-number store keeps the *same* tail. -/
theorem write_encodeW_mn_T {M : Mem} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (h : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) (mn : Nat) :
    (M.write posBlock 100 (encodeLE 4 mn)) posBlock =
      some (encodeW p (encodeLE 4 mn ++ w.drop 4) ++ T) := by
  rw [write_some2 posBlock 100 _ h, encodeLE_len4]
  simp [encodeW, encode_length, hw, List.drop_append, List.length_take, List.length_drop,
    List.append_assoc]

/-- The hash store keeps the *same* tail. -/
theorem write_encodeW_hash_T {M : Mem} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (h : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) (hash : Nat) :
    (M.write posBlock 104 (encodeLE 8 hash)) posBlock =
      some (encodeW p (w.take 4 ++ encodeLE 8 hash) ++ T) := by
  rw [write_some2 posBlock 104 _ h, encodeLE_len8]
  have hA : ((encode p).take 100).length = 100 := by
    rw [List.length_take, encode_length, Nat.min_eq_left (by omega)]
  have hB : (encodeW p w ++ T) = ((encode p).take 100 ++ w) ++ ((encode p).drop 112 ++ T) := by
    rw [encodeW, List.append_assoc]
  rw [hB]
  rw [take_mid (A := (encode p).take 100) (w := w) (D := (encode p).drop 112 ++ T) 100 104
    hA (by omega) (by omega)]
  rw [drop_mid (A := (encode p).take 100) (w := w) (D := (encode p).drop 112 ++ T) 100 112
    hA (by omega) (by omega)]
  rw [show 104 - 100 = 4 by omega, show 112 - 100 = 12 by omega,
    show 12 = w.length by omega, List.drop_length, List.nil_append]
  simp only [encodeW, List.append_assoc]

/-- `mmFS` block after the non-capturing, non-promoting branch, with the same
    tail `T`. -/
theorem mmFS_encodeW_nocap_T {K : Keys} {posBlock moveBlock n src bh dst mn : Nat} {M : Mem}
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
    (mmFS posBlock moveBlock n src bh dst mn M Bmove (q.color.idx)
        ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) q h g).mem posBlock =
      some (encodeW (p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false))
        (encodeLE 4 (mn + 1) ++ encodeLE 8
          ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
            K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)) ++ T) := by
  have hposSP : (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem posBlock =
      some (encodeW p w ++ T) := by
    rw [mmPostHash_mem]
    have hpos0 := mmPrologueEnd_posBlock_ne_zero hfresh hposM hw
    have hpn := mmPrologueEnd_posBlock_ne_n hfresh hposM
    rw [mmPrologueEnd_mem_pos hpos0 hpn]; exact hposM
  let B : List UInt8 := encodeW p w ++ T
  let pb : UInt8 := pieceByte (some (movedPiece p.side q false))
  have hqc' : q.code = pb.toNat := hqc
  let M1 : Mem := (mmBranch posBlock moveBlock n src bh M Bmove (q.color.idx) q h g).mem.write
    posBlock dst (encodeLE 1 q.code)
  let M2 : Mem := M1.write posBlock 96 (encodeLE 4 ((q.color.idx) ^^^ 1))
  have h1 : M1 posBlock = some (wr1 (wr1 B src 0) dst pb) := by
    show ((mmBranch posBlock moveBlock n src bh M Bmove (q.color.idx) q h g).mem.write posBlock dst
      (encodeLE 1 q.code)) posBlock = _
    rw [write_some2 posBlock dst _ (mmBranch_mem_posBlock hposSP), hqc', encodeLE_one_u8]
    rfl
  have hside' : (q.color.idx) ^^^ 1 = p.side.opp.idx := by
    rw [show q.color.idx = p.side.idx by rw [hcol], side_opp_idx]
  have h2 : M2 posBlock = some ((wr1 (wr1 B src 0) dst pb).take 96 ++
      le32 (p.side.opp).idx ++ (wr1 (wr1 B src 0) dst pb).drop 100) := by
    change (M1.write posBlock 96 (encodeLE 4 ((q.color.idx) ^^^ 1))) posBlock = _
    rw [write_some2 posBlock 96 _ h1, encodeLE_len4]
    rw [show (96 + 4 : Nat) = 100 by rfl, hside', le32_eq_encodeLE]
  have h3 : M2 posBlock = some (encodeW (p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false))
      w ++ T) := by
    rw [h2]
    exact congrArg some (encodeW_play_normal_nocap (p := p) (w := w) (T := T)
      (s := ⟨src, hsrc81⟩) (d := ⟨dst, hdst81⟩) (pc := q) (pr := false) hS.1 hpc
      (by simpa [movedPiece] using hnking) hpd
      (fun c' e => by rw [hpd] at e; cases e) hnsd)
  have h4 := write_encodeW_mn_T (M := M2) h3 hw (mn + 1)
  have hw1 : (encodeLE 4 (mn + 1) ++ w.drop 4).length = 12 := by
    rw [List.length_append, encodeLE_len4, List.length_drop, hw]
  have h5 := write_encodeW_hash_T (M := M2.write posBlock 100 (encodeLE 4 (mn + 1))) h4 hw1
    (((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩))
  have htake : (encodeLE 4 (mn + 1) ++ w.drop 4).take 4 = encodeLE 4 (mn + 1) := by
    rw [List.take_append_of_le_length (l₁ := encodeLE 4 (mn + 1)) (i := 4)
      (by simp [encodeLE_len4])]
    exact List.take_of_length_le (by simp [encodeLE_len4])
  show (mmT5FS' (mmBranch posBlock moveBlock n src bh M Bmove (q.color.idx) q h g) posBlock dst
      (q.color.idx) mn _ q.code q.type.code).mem posBlock = _
  change ((M2.write posBlock 100 (encodeLE 4 (mn + 1))).write posBlock 104
    (encodeLE 8 (((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)))) posBlock = _
  rw [h5, htake]


/-- Write length preservation. -/
theorem wr1_len {B : List UInt8} {src : Nat} {b : UInt8} (h : src < B.length) :
    (wr1 B src b).length = B.length := by
  unfold wr1
  rw [List.length_append, List.length_append, List.length_singleton,
    List.length_take, List.length_drop]
  omega

/-- Write commutativity: writes to different offsets commute. -/
theorem wr1_comm {blk : List UInt8} {o1 o2 : Nat} {b1 b2 : UInt8}
    (h : o1 ≠ o2) (ho1 : o1 < blk.length) (ho2 : o2 < blk.length) :
    wr1 (wr1 blk o1 b1) o2 b2 = wr1 (wr1 blk o2 b2) o1 b1 := by
  have ho1' : o1 < (wr1 blk o2 b2).length := by
    rw [wr1_len ho2]
    exact ho1
  have ho2' : o2 < (wr1 blk o1 b1).length := by
    rw [wr1_len ho1]
    exact ho2
  rw [wr1_eq_set _ _ _ ho2', wr1_eq_set _ _ _ ho1',
      wr1_eq_set _ _ _ ho1, wr1_eq_set _ _ _ ho2]
  -- List.set_comm : ∀ {α} (l : List α) (i j : Nat) (a b : α), i ≠ j →
  --   (l.set i a).set j b = (l.set j b).set i a
  rw [List.set_comm]
  <;> assumption



/-- The history-length load at 41080 after the non-capturing branch + counters. -/
theorem mmFS_ev_histlen {K : Keys} {posBlock moveBlock n src bh dst mn : Nat} {M : Mem}
    {Bmove : Block} {p : Position} {w T : List UInt8} {sv nh h g hl : Nat} {q : Piece}
    (hposM : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hS : p.Shaped) (hpc : p.pieceAt ⟨src, hsrc81⟩ = some q)
    (hpd : p.pieceAt ⟨dst, hdst81⟩ = none)
    (hcol : q.color = p.side) (hnking : q.type ≠ .king)
    (hnsd : (⟨src, hsrc81⟩ : Square) ≠ ⟨dst, hdst81⟩)
    (hqc : q.code = (pieceByte (some (movedPiece p.side q false))).toNat)
    (hfresh : Fresh M n) (hBmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hreadM : readBytes M posBlock 41080 8 = .ok (encodeLE 8 hl)) (h64 : hl < 2 ^ 64) :
    EvE Gen.prog (mmFS posBlock moveBlock n src bh dst mn M Bmove (q.color.idx)
        ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) q h g)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl) := by
  have hposFS := mmFS_encodeW_nocap_T (K := K) (mn := mn) (sv := q.color.idx) (bh := bh)
    (nh := (h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) (h := h) (g := g)
    hposM hw hTlen hsrc81 hdst81 hS hpc hpd hcol hnking hnsd hqc hfresh hBmove hBlen
  exact ev_load_histlen_mmT5FS'_of (s := mmBranch posBlock moveBlock n src bh M Bmove (q.color.idx) q h g)
    (sE := mmEntry posBlock moveBlock M)
    (dst := dst) (cidx := 0) (side := q.color.idx) (mn := mn)
    (nh := (h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (qc := q.code) (tc := q.type.code) (hl := hl)
    (p := p) (q := p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false))
    (w := w) (w' := encodeLE 4 (mn + 1) ++ encodeLE 8
      ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
        K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩))
    (T := T) (hl0 := mmFS_locals0) (hro := mmFS_ro) (hposE := hposM) (hposFS := hposFS)
    (hw := hw) (hw' := by simp [encodeLE])
    (hTlen := by
      have h2 := hTlen
      rw [List.length_append, encodeW_length p hw] at h2
      exact h2)
    (h64 := h64) (hread := hreadM)

theorem take5_getD {Bmove : Block} (hBlen : 5 ≤ Bmove.length) {k : Nat} (hk : k < 5) :
    (Bmove.take 5).getD k 0 = Bmove.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk, show k < Bmove.length by omega,
    List.getElem?_eq_getElem (show k < Bmove.length by omega)]

/-- `mmPostHash.mem` agrees with `M` on the live block. -/
theorem mmPostHash_mem_block {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} (hpos0 : posBlock ≠ 0) (hpn : posBlock ≠ n) :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).mem posBlock = M posBlock := by
  rw [mmPostHash_mem]
  exact mmPrologueEnd_mem_pos hpos0 hpn

/-- `mmFS` is the tail lemma's counters state. -/
theorem mmFS_eq {posBlock moveBlock n src bh dst mn : Nat} {M : Mem} {Bmove : Block}
    {sv nh h g : Nat} {q : Piece} :
    mmFS posBlock moveBlock n src bh dst mn M Bmove sv nh q h g =
      mmT5FS' (bNormalS8 (mmPostHash posBlock moveBlock n M Bmove sv h g) q.code q bh
        ((mmPostHash posBlock moveBlock n M Bmove sv h g).mem.write posBlock src (encodeLE 1 0)))
        posBlock dst sv mn nh q.code q.type.code := rfl

end Shogi.C.Proofs
