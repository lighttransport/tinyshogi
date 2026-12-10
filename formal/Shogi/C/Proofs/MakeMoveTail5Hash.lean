/-
  R5 fid 41: hash lift lemmas and the drop mmTail3 case.

  Split out of `MakeMoveTail5` to keep each module cheap to re-elaborate.
-/
import Shogi.C.Proofs.MakeMoveTail5Cases
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

theorem exec_mmTail4_drop {s : State} {posBlock moveBlock : Nat} {Bmove B Bh : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {c : Color} {t : PieceType} {i : Fin 7}
    {to nh0 nb hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 c.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdt : (Bmove.getD 4 0).toNat = t.code)
    (hto : (Bmove.getD 1 0).toNat = to)
    (hti : t.handIndex = some i)
    (hZ : ZobristIn s.mem K)
    (hK : s.mem 8198 = some Bh) (hBl : 2 * 1064 ≤ Bh.length)
    (hto81 : to < 81)
    (hempty : pieceByte (p.pieceAt ⟨to, hto81⟩) = 0)
    (hnb : nb = (p.hand c i).toUInt8.toNat)
    (hcnt1 : 1 ≤ nb) (hcnt18 : nb ≤ 18)
    (h8 : nh0 < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hnking : (⟨c, t⟩ : Piece).type ≠ .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (h64' : nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩) < 2 ^ 64)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩)) ^^^
      K.board ⟨to, hto81⟩ ⟨(⟨c, t⟩ : Piece).code, pieceCode_lt32 ⟨c, t⟩⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bDropS6 s t c nb
        (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bDropS6 s t c nb
        (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) {d : Nat} (h6 : s.locals 6 = some (u8 d)) (hd : d ≠ 0) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  have htail := exec_mmTail5_drop_skip (B := Bh) (s := s) (p := p) (K := K) (c := c) (t := t) (i := i) (sc := sc) (hw := hw) (hl0 := hl0) (hl1 := hl1) (hl5 := hl5) (hl8 := hl8) (hro := hro) (hpos := hpos) (hTlen := hTlen) (hmove := hmove) (hBlen := hBlen) (hpromote := hpromote) (hdt := hdt) (hto := hto) (hti := hti) (hZ := hZ) (hK := hK) (hBl := hBl) (hto81 := hto81) (hempty := hempty) (hnb := hnb) (hcnt1 := hcnt1) (hcnt18 := hcnt18) (h8 := h8) (hne := hne) (hglob := hglob) (hnking := hnking) (hside := hside) (hside' := hside') (hloadSide := hloadSide) (hmn := hmn) (hloadMn := hloadMn) (h3 := h3) (ha := ha) (ha32 := ha32) (h2 := h2) (hr := hr) (hr32 := hr32) (h64' := h64') (hhl := hhl) (hlt := hlt) (hnhRest := hnhRest) (hloadFS := hloadFS) (hcall := hcall) (hmem := hmem) (hl0c := hl0c) (h41c := h41c) (hroc := hroc) (h43 := h43) (hb := hb)
  exact exec_mmTail4 (isdrop := d) h6 (by
    rw [if_pos (by simpa using hd)]
    exact exec_bDrop_concrete (s := s) (p := p) (K := K) (c := c) (t := t) (i := i) (hw := hw) (hl0 := hl0) (hl1 := hl1) (hl5 := hl5) (hl8 := hl8) (hro := hro) (hpos := hpos) (hTlen := hTlen) (hmove := hmove) (hBlen := hBlen) (hpromote := hpromote) (hdt := hdt) (hto := hto) (hti := hti) (hZ := hZ) (hK := hK) (hBl := hBl) (hto81 := hto81) (hempty := hempty) (hnb := hnb) (hcnt1 := hcnt1) (hcnt18 := hcnt18) (h8 := h8)) htail


/-! ## The hash step of `mmTail3` -/

/-- The hash step only changes local 8. -/
theorem mmHash_locals {s : State} {h g j : Nat} (hj : j ≠ 8) :
    { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }.locals j = s.locals j := by
  simp [Locals.upd, hj]

theorem mmHash_mem {s : State} {h g : Nat} :
    { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }.mem = s.mem := rfl

theorem mmHash_ro {s : State} {h g : Nat} :
    { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }.ro = s.ro := rfl

theorem mmHash_locals8 {s : State} {h g : Nat} :
    { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }.locals 8
      = some (.int IntTy.u64 (h ^^^ g)) := by
  simp [Locals.upd]

/-- The counters end state does not depend on the entry's local 8. -/
theorem mmT5FS'_upd8 {s : State} {h g : Nat} {posBlock dst side mn nh qc tc : Nat} :
    mmT5FS' { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }
        posBlock dst side mn nh qc tc
      = mmT5FS' s posBlock dst side mn nh qc tc := by
  simp only [mmT5FS']
  congr 2
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

/-- The counters end state does not depend on the entry's local 8 (structure
    literal form, for rewriting). -/
theorem mmT5FS'_upd8' {s : State} {h g : Nat} {posBlock dst side mn nh qc tc : Nat} :
    mmT5FS' { locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)), mem := s.mem, ro := s.ro }
        posBlock dst side mn nh qc tc
      = mmT5FS' s posBlock dst side mn nh qc tc :=
  mmT5FS'_upd8

/-- A field load at local 0 survives the `mmTail3` hash step. -/
theorem EvE_hash {s : State} {h g : Nat} {ty : Ty} {v : Val} {off : Nat}
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }
      (.load ty (.field (.var 0) off)) v :=
  EvE_load_field_congr (s := s) (s' := { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) })
    (k := 0) rfl (mmHash_locals (by decide)) hload

/-- The history-prefix state built from `mmT5FS'` does not depend on the
    entry's local 8. -/
theorem mmT5HistPre_FS_upd8 {s : State} {h g : Nat}
    {posBlock dst side mn nh qc tc hl cidx : Nat} {hashBytes : Block} :
    mmT5HistPre (mmT5FS' { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }
        posBlock dst side mn nh qc tc) posBlock hl cidx hashBytes
      = mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx hashBytes := by
  rw [mmT5FS'_upd8']

/-- `mmT5FS'` depends on the entry state only through locals other than 8,
    memory and the read-only flag. -/
theorem mmT5FS'_congr {s s' : State} {posBlock dst side mn nh qc tc : Nat}
    (hloc : ∀ j, j ≠ 8 → s'.locals j = s.locals j)
    (hmem : s'.mem = s.mem) (hro : s'.ro = s.ro) :
    mmT5FS' s' posBlock dst side mn nh qc tc = mmT5FS' s posBlock dst side mn nh qc tc := by
  simp only [mmT5FS']
  rw [hmem, hro]
  congr 1
  funext j
  simp only [Locals.upd]
  by_cases hj8 : j = 8
  · by_cases hj40 : j = 40 <;> simp [hj8, hj40]
  · by_cases hj40 : j = 40 <;> simp [hj8, hj40, hloc j hj8]

/-- A field load at the counters end state only depends on the entry's
    non-hash locals, memory and read-only flag. -/
theorem EvE_FS_congr {s s' : State} {posBlock dst side mn nh qc tc : Nat}
    {ty : Ty} {v : Val} {off : Nat}
    (hloc : ∀ j, j ≠ 8 → s'.locals j = s.locals j)
    (hmem : s'.mem = s.mem) (hro : s'.ro = s.ro)
    (h : EvE Gen.prog (mmT5FS' s posBlock dst side mn nh qc tc)
      (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (mmT5FS' s' posBlock dst side mn nh qc tc)
      (.load ty (.field (.var 0) off)) v := by
  refine EvE_load_field_congr (s := mmT5FS' s posBlock dst side mn nh qc tc)
    (s' := mmT5FS' s' posBlock dst side mn nh qc tc) (k := 0) ?_ ?_ h
  · simp only [mmT5FS']; rw [hmem]
  · simp only [mmT5FS', Locals.upd]
    rw [if_neg (by decide : (0:Nat) ≠ 40), if_neg (by decide : (0:Nat) ≠ 8)]
    exact hloc 0 (by decide)

/-- The history-prefix state built from `mmT5FS'` only depends on the entry's
    non-hash locals, memory and read-only flag. -/
theorem mmT5HistPre_FS_congr {s s' : State} {posBlock dst side mn nh qc tc hl cidx : Nat}
    {hashBytes : Block}
    (hloc : ∀ j, j ≠ 8 → s'.locals j = s.locals j)
    (hmem : s'.mem = s.mem) (hro : s'.ro = s.ro) :
    mmT5HistPre (mmT5FS' s' posBlock dst side mn nh qc tc) posBlock hl cidx hashBytes
      = mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx hashBytes := by
  congr 1
  exact mmT5FS'_congr hloc hmem hro

/-- Local 8 of the counters end state is the rest's hash parameter. -/
theorem mmT5FS'_locals8 {s : State} {posBlock dst side mn nh qc tc : Nat} :
    (mmT5FS' s posBlock dst side mn nh qc tc).locals 8 = some (.int IntTy.u64 nh) := by
  simp [mmT5FS', Locals.upd]

/-- Local 8 of the history-prefix state is the entry's local 8. -/
theorem mmT5HistPre_locals8 {s : State} {posBlock hl cidx : Nat} {hashBytes : Block} :
    (mmT5HistPre s posBlock hl cidx hashBytes).locals 8 = s.locals 8 := by
  simp [mmT5HistPre, mmT5HistLenState, Locals.upd]


/-- The counters end state is independent of the drop hash value. -/
theorem mmT5FS_bDropS6_congr {s : State} {t : PieceType} {c : Color} {nb : Nat}
    {nhD nhD' : Nat} {m' : Mem} {posBlock dst side mn nh qc tc : Nat} :
    mmT5FS' (bDropS6 s t c nb nhD' m') posBlock dst side mn nh qc tc
      = mmT5FS' (bDropS6 s t c nb nhD m') posBlock dst side mn nh qc tc := by
  apply mmT5FS'_congr
  · intro j hj
    simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]
  · rfl
  · rfl

/-- The drop-branch state `bDropS6` is independent of the base state's local 8
    (it overwrites local 8 itself). -/
theorem bDropS6_upd8_eq {s : State} {t : PieceType} {c : Color} {v nh : Nat}
    {m' : Mem} {w : Val} :
    bDropS6 { s with locals := s.locals.upd 8 w } t c v nh m'
      = bDropS6 s t c v nh m' := by
  simp only [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

/-- `mmTail3` for the drop branch: the hash step followed by the drop
    composition of `mmTail4`. All tail hypotheses are stated at the entry
    state; the hash step only changes local 8 to `h ^^^ g`. -/
theorem exec_mmTail3_drop {s : State} {posBlock moveBlock : Nat} {Bmove B Bh : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {c : Color} {t : PieceType} {i : Fin 7}
    {to nh0 nb hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 c.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdt : (Bmove.getD 4 0).toNat = t.code)
    (hto : (Bmove.getD 1 0).toNat = to)
    (hti : t.handIndex = some i)
    (hZ : ZobristIn s.mem K)
    (hK : s.mem 8198 = some Bh) (hBl : 2 * 1064 ≤ Bh.length)
    (hto81 : to < 81)
    (hempty : pieceByte (p.pieceAt ⟨to, hto81⟩) = 0)
    (hnb : nb = (p.hand c i).toUInt8.toNat)
    (hcnt1 : 1 ≤ nb) (hcnt18 : nb ≤ 18)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hnking : (⟨c, t⟩ : Piece).type ≠ .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (h64' : (h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩) < 2 ^ 64)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩)) ^^^
      K.board ⟨to, hto81⟩ ⟨(⟨c, t⟩ : Piece).code, pieceCode_lt32 ⟨c, t⟩⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bDropS6 s t c nb
        ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bDropS6 s t c nb
        ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) {d : Nat} (h6 : s.locals 6 = some (u8 d)) (hd : d ≠ 0)
    (hhashS : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_drop (s := { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) })
      (nh0 := h ^^^ g)
      (B := B)
      (p := by first | exact p | (rw [bDropS6_upd8_eq]; exact p) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact p) | (rw [mmHash_mem]; exact p) | (rw [mmHash_ro]; exact p) | exact EvE_hash p | (rw [mmT5HistPre_FS_upd8]; exact p) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) p | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact p) | (rw [mmT5FS_bDropS6_congr]; exact p))
      (K := by first | exact K | (rw [bDropS6_upd8_eq]; exact K) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact K) | (rw [mmHash_mem]; exact K) | (rw [mmHash_ro]; exact K) | exact EvE_hash K | (rw [mmT5HistPre_FS_upd8]; exact K) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) K | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact K) | (rw [mmT5FS_bDropS6_congr]; exact K))
      (c := by first | exact c | (rw [bDropS6_upd8_eq]; exact c) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact c) | (rw [mmHash_mem]; exact c) | (rw [mmHash_ro]; exact c) | exact EvE_hash c | (rw [mmT5HistPre_FS_upd8]; exact c) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) c | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact c) | (rw [mmT5FS_bDropS6_congr]; exact c))
      (t := by first | exact t | (rw [bDropS6_upd8_eq]; exact t) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact t) | (rw [mmHash_mem]; exact t) | (rw [mmHash_ro]; exact t) | exact EvE_hash t | (rw [mmT5HistPre_FS_upd8]; exact t) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) t | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact t) | (rw [mmT5FS_bDropS6_congr]; exact t))
      (i := by first | exact i | (rw [bDropS6_upd8_eq]; exact i) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact i) | (rw [mmHash_mem]; exact i) | (rw [mmHash_ro]; exact i) | exact EvE_hash i | (rw [mmT5HistPre_FS_upd8]; exact i) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) i | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact i) | (rw [mmT5FS_bDropS6_congr]; exact i))
      (sc := by first | exact sc | (rw [bDropS6_upd8_eq]; exact sc) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact sc) | (rw [mmHash_mem]; exact sc) | (rw [mmHash_ro]; exact sc) | exact EvE_hash sc | (rw [mmT5HistPre_FS_upd8]; exact sc) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) sc | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact sc) | (rw [mmT5FS_bDropS6_congr]; exact sc))
      (d := by first | exact d | (rw [bDropS6_upd8_eq]; exact d) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact d) | (rw [mmHash_mem]; exact d) | (rw [mmHash_ro]; exact d) | exact EvE_hash d | (rw [mmT5HistPre_FS_upd8]; exact d) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) d | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact d) | (rw [mmT5FS_bDropS6_congr]; exact d))
      (hw := by first | exact hw | (rw [bDropS6_upd8_eq]; exact hw) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hw) | (rw [mmHash_mem]; exact hw) | (rw [mmHash_ro]; exact hw) | exact EvE_hash hw | (rw [mmT5HistPre_FS_upd8]; exact hw) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hw | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hw) | (rw [mmT5FS_bDropS6_congr]; exact hw))
      (hl0 := by first | exact hl0 | (rw [bDropS6_upd8_eq]; exact hl0) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hl0) | (rw [mmHash_mem]; exact hl0) | (rw [mmHash_ro]; exact hl0) | exact EvE_hash hl0 | (rw [mmT5HistPre_FS_upd8]; exact hl0) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hl0 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hl0) | (rw [mmT5FS_bDropS6_congr]; exact hl0))
      (hl1 := by first | exact hl1 | (rw [bDropS6_upd8_eq]; exact hl1) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hl1) | (rw [mmHash_mem]; exact hl1) | (rw [mmHash_ro]; exact hl1) | exact EvE_hash hl1 | (rw [mmT5HistPre_FS_upd8]; exact hl1) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hl1 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hl1) | (rw [mmT5FS_bDropS6_congr]; exact hl1))
      (hl5 := by first | exact hl5 | (rw [bDropS6_upd8_eq]; exact hl5) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hl5) | (rw [mmHash_mem]; exact hl5) | (rw [mmHash_ro]; exact hl5) | exact EvE_hash hl5 | (rw [mmT5HistPre_FS_upd8]; exact hl5) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hl5 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hl5) | (rw [mmT5FS_bDropS6_congr]; exact hl5))
      (hl8 := by rw [mmHash_locals8])
      (hro := by first | exact hro | (rw [bDropS6_upd8_eq]; exact hro) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hro) | (rw [mmHash_mem]; exact hro) | (rw [mmHash_ro]; exact hro) | exact EvE_hash hro | (rw [mmT5HistPre_FS_upd8]; exact hro) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hro | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hro) | (rw [mmT5FS_bDropS6_congr]; exact hro))
      (hpos := by first | exact hpos | (rw [bDropS6_upd8_eq]; exact hpos) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hpos) | (rw [mmHash_mem]; exact hpos) | (rw [mmHash_ro]; exact hpos) | exact EvE_hash hpos | (rw [mmT5HistPre_FS_upd8]; exact hpos) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hpos | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hpos) | (rw [mmT5FS_bDropS6_congr]; exact hpos))
      (hTlen := by first | exact hTlen | (rw [bDropS6_upd8_eq]; exact hTlen) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hTlen) | (rw [mmHash_mem]; exact hTlen) | (rw [mmHash_ro]; exact hTlen) | exact EvE_hash hTlen | (rw [mmT5HistPre_FS_upd8]; exact hTlen) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hTlen | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hTlen) | (rw [mmT5FS_bDropS6_congr]; exact hTlen))
      (hmove := by first | exact hmove | (rw [bDropS6_upd8_eq]; exact hmove) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hmove) | (rw [mmHash_mem]; exact hmove) | (rw [mmHash_ro]; exact hmove) | exact EvE_hash hmove | (rw [mmT5HistPre_FS_upd8]; exact hmove) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hmove | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hmove) | (rw [mmT5FS_bDropS6_congr]; exact hmove))
      (hBlen := by first | exact hBlen | (rw [bDropS6_upd8_eq]; exact hBlen) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hBlen) | (rw [mmHash_mem]; exact hBlen) | (rw [mmHash_ro]; exact hBlen) | exact EvE_hash hBlen | (rw [mmT5HistPre_FS_upd8]; exact hBlen) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hBlen | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hBlen) | (rw [mmT5FS_bDropS6_congr]; exact hBlen))
      (hpromote := by first | exact hpromote | (rw [bDropS6_upd8_eq]; exact hpromote) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hpromote) | (rw [mmHash_mem]; exact hpromote) | (rw [mmHash_ro]; exact hpromote) | exact EvE_hash hpromote | (rw [mmT5HistPre_FS_upd8]; exact hpromote) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hpromote | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hpromote) | (rw [mmT5FS_bDropS6_congr]; exact hpromote))
      (hdt := by first | exact hdt | (rw [bDropS6_upd8_eq]; exact hdt) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hdt) | (rw [mmHash_mem]; exact hdt) | (rw [mmHash_ro]; exact hdt) | exact EvE_hash hdt | (rw [mmT5HistPre_FS_upd8]; exact hdt) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hdt | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hdt) | (rw [mmT5FS_bDropS6_congr]; exact hdt))
      (hto := by first | exact hto | (rw [bDropS6_upd8_eq]; exact hto) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hto) | (rw [mmHash_mem]; exact hto) | (rw [mmHash_ro]; exact hto) | exact EvE_hash hto | (rw [mmT5HistPre_FS_upd8]; exact hto) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hto | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hto) | (rw [mmT5FS_bDropS6_congr]; exact hto))
      (hti := by first | exact hti | (rw [bDropS6_upd8_eq]; exact hti) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hti) | (rw [mmHash_mem]; exact hti) | (rw [mmHash_ro]; exact hti) | exact EvE_hash hti | (rw [mmT5HistPre_FS_upd8]; exact hti) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hti | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hti) | (rw [mmT5FS_bDropS6_congr]; exact hti))
      (hZ := by first | exact hZ | (rw [bDropS6_upd8_eq]; exact hZ) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hZ) | (rw [mmHash_mem]; exact hZ) | (rw [mmHash_ro]; exact hZ) | exact EvE_hash hZ | (rw [mmT5HistPre_FS_upd8]; exact hZ) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hZ | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hZ) | (rw [mmT5FS_bDropS6_congr]; exact hZ))
      (hK := by first | exact hK | (rw [bDropS6_upd8_eq]; exact hK) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hK) | (rw [mmHash_mem]; exact hK) | (rw [mmHash_ro]; exact hK) | exact EvE_hash hK | (rw [mmT5HistPre_FS_upd8]; exact hK) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hK | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hK) | (rw [mmT5FS_bDropS6_congr]; exact hK))
      (hBl := by first | exact hBl | (rw [bDropS6_upd8_eq]; exact hBl) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hBl) | (rw [mmHash_mem]; exact hBl) | (rw [mmHash_ro]; exact hBl) | exact EvE_hash hBl | (rw [mmT5HistPre_FS_upd8]; exact hBl) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hBl | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hBl) | (rw [mmT5FS_bDropS6_congr]; exact hBl))
      (hto81 := by first | exact hto81 | (rw [bDropS6_upd8_eq]; exact hto81) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hto81) | (rw [mmHash_mem]; exact hto81) | (rw [mmHash_ro]; exact hto81) | exact EvE_hash hto81 | (rw [mmT5HistPre_FS_upd8]; exact hto81) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hto81 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hto81) | (rw [mmT5FS_bDropS6_congr]; exact hto81))
      (hempty := by first | exact hempty | (rw [bDropS6_upd8_eq]; exact hempty) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hempty) | (rw [mmHash_mem]; exact hempty) | (rw [mmHash_ro]; exact hempty) | exact EvE_hash hempty | (rw [mmT5HistPre_FS_upd8]; exact hempty) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hempty | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hempty) | (rw [mmT5FS_bDropS6_congr]; exact hempty))
      (hnb := by first | exact hnb | (rw [bDropS6_upd8_eq]; exact hnb) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hnb) | (rw [mmHash_mem]; exact hnb) | (rw [mmHash_ro]; exact hnb) | exact EvE_hash hnb | (rw [mmT5HistPre_FS_upd8]; exact hnb) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hnb | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hnb) | (rw [mmT5FS_bDropS6_congr]; exact hnb))
      (hcnt1 := by first | exact hcnt1 | (rw [bDropS6_upd8_eq]; exact hcnt1) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hcnt1) | (rw [mmHash_mem]; exact hcnt1) | (rw [mmHash_ro]; exact hcnt1) | exact EvE_hash hcnt1 | (rw [mmT5HistPre_FS_upd8]; exact hcnt1) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hcnt1 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hcnt1) | (rw [mmT5FS_bDropS6_congr]; exact hcnt1))
      (hcnt18 := by first | exact hcnt18 | (rw [bDropS6_upd8_eq]; exact hcnt18) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hcnt18) | (rw [mmHash_mem]; exact hcnt18) | (rw [mmHash_ro]; exact hcnt18) | exact EvE_hash hcnt18 | (rw [mmT5HistPre_FS_upd8]; exact hcnt18) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hcnt18 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hcnt18) | (rw [mmT5FS_bDropS6_congr]; exact hcnt18))
      (h8 := by first | exact h8 | (rw [bDropS6_upd8_eq]; exact h8) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h8) | (rw [mmHash_mem]; exact h8) | (rw [mmHash_ro]; exact h8) | exact EvE_hash h8 | (rw [mmT5HistPre_FS_upd8]; exact h8) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h8 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h8) | (rw [mmT5FS_bDropS6_congr]; exact h8))
      (hne := by first | exact hne | (rw [bDropS6_upd8_eq]; exact hne) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hne) | (rw [mmHash_mem]; exact hne) | (rw [mmHash_ro]; exact hne) | exact EvE_hash hne | (rw [mmT5HistPre_FS_upd8]; exact hne) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hne | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hne) | (rw [mmT5FS_bDropS6_congr]; exact hne))
      (hglob := by first | exact hglob | (rw [bDropS6_upd8_eq]; exact hglob) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hglob) | (rw [mmHash_mem]; exact hglob) | (rw [mmHash_ro]; exact hglob) | exact EvE_hash hglob | (rw [mmT5HistPre_FS_upd8]; exact hglob) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hglob | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hglob) | (rw [mmT5FS_bDropS6_congr]; exact hglob))
      (hnking := by first | exact hnking | (rw [bDropS6_upd8_eq]; exact hnking) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hnking) | (rw [mmHash_mem]; exact hnking) | (rw [mmHash_ro]; exact hnking) | exact EvE_hash hnking | (rw [mmT5HistPre_FS_upd8]; exact hnking) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hnking | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hnking) | (rw [mmT5FS_bDropS6_congr]; exact hnking))
      (hside := by first | exact hside | (rw [bDropS6_upd8_eq]; exact hside) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hside) | (rw [mmHash_mem]; exact hside) | (rw [mmHash_ro]; exact hside) | exact EvE_hash hside | (rw [mmT5HistPre_FS_upd8]; exact hside) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hside | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hside) | (rw [mmT5FS_bDropS6_congr]; exact hside))
      (hside' := by first | exact hside' | (rw [bDropS6_upd8_eq]; exact hside') | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hside') | (rw [mmHash_mem]; exact hside') | (rw [mmHash_ro]; exact hside') | exact EvE_hash hside' | (rw [mmT5HistPre_FS_upd8]; exact hside') | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hside' | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hside') | (rw [mmT5FS_bDropS6_congr]; exact hside'))
      (hloadSide := by first | exact hloadSide | (rw [bDropS6_upd8_eq]; exact hloadSide) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hloadSide) | (rw [mmHash_mem]; exact hloadSide) | (rw [mmHash_ro]; exact hloadSide) | exact EvE_hash hloadSide | (rw [mmT5HistPre_FS_upd8]; exact hloadSide) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hloadSide | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hloadSide) | (rw [mmT5FS_bDropS6_congr]; exact hloadSide))
      (hmn := by first | exact hmn | (rw [bDropS6_upd8_eq]; exact hmn) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hmn) | (rw [mmHash_mem]; exact hmn) | (rw [mmHash_ro]; exact hmn) | exact EvE_hash hmn | (rw [mmT5HistPre_FS_upd8]; exact hmn) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hmn | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hmn) | (rw [mmT5FS_bDropS6_congr]; exact hmn))
      (hloadMn := by first | exact hloadMn | (rw [bDropS6_upd8_eq]; exact hloadMn) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hloadMn) | (rw [mmHash_mem]; exact hloadMn) | (rw [mmHash_ro]; exact hloadMn) | exact EvE_hash hloadMn | (rw [mmT5HistPre_FS_upd8]; exact hloadMn) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hloadMn | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hloadMn) | (rw [mmT5FS_bDropS6_congr]; exact hloadMn))
      (h3 := by first | exact h3 | (rw [bDropS6_upd8_eq]; exact h3) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h3) | (rw [mmHash_mem]; exact h3) | (rw [mmHash_ro]; exact h3) | exact EvE_hash h3 | (rw [mmT5HistPre_FS_upd8]; exact h3) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h3 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h3) | (rw [mmT5FS_bDropS6_congr]; exact h3))
      (ha := by first | exact ha | (rw [bDropS6_upd8_eq]; exact ha) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact ha) | (rw [mmHash_mem]; exact ha) | (rw [mmHash_ro]; exact ha) | exact EvE_hash ha | (rw [mmT5HistPre_FS_upd8]; exact ha) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) ha | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact ha) | (rw [mmT5FS_bDropS6_congr]; exact ha))
      (ha32 := by first | exact ha32 | (rw [bDropS6_upd8_eq]; exact ha32) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact ha32) | (rw [mmHash_mem]; exact ha32) | (rw [mmHash_ro]; exact ha32) | exact EvE_hash ha32 | (rw [mmT5HistPre_FS_upd8]; exact ha32) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) ha32 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact ha32) | (rw [mmT5FS_bDropS6_congr]; exact ha32))
      (h2 := by first | exact h2 | (rw [bDropS6_upd8_eq]; exact h2) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h2) | (rw [mmHash_mem]; exact h2) | (rw [mmHash_ro]; exact h2) | exact EvE_hash h2 | (rw [mmT5HistPre_FS_upd8]; exact h2) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h2 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h2) | (rw [mmT5FS_bDropS6_congr]; exact h2))
      (hr := by first | exact hr | (rw [bDropS6_upd8_eq]; exact hr) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hr) | (rw [mmHash_mem]; exact hr) | (rw [mmHash_ro]; exact hr) | exact EvE_hash hr | (rw [mmT5HistPre_FS_upd8]; exact hr) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hr | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hr) | (rw [mmT5FS_bDropS6_congr]; exact hr))
      (hr32 := by first | exact hr32 | (rw [bDropS6_upd8_eq]; exact hr32) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hr32) | (rw [mmHash_mem]; exact hr32) | (rw [mmHash_ro]; exact hr32) | exact EvE_hash hr32 | (rw [mmT5HistPre_FS_upd8]; exact hr32) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hr32 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hr32) | (rw [mmT5FS_bDropS6_congr]; exact hr32))
      (h64' := by first | exact h64' | (rw [bDropS6_upd8_eq]; exact h64') | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h64') | (rw [mmHash_mem]; exact h64') | (rw [mmHash_ro]; exact h64') | exact EvE_hash h64' | (rw [mmT5HistPre_FS_upd8]; exact h64') | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h64' | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h64') | (rw [mmT5FS_bDropS6_congr]; exact h64'))
      (hhl := by first | exact hhl | (rw [bDropS6_upd8_eq]; exact hhl) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hhl) | (rw [mmHash_mem]; exact hhl) | (rw [mmHash_ro]; exact hhl) | exact EvE_hash hhl | (rw [mmT5HistPre_FS_upd8]; exact hhl) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hhl | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hhl) | (rw [mmT5FS_bDropS6_congr]; exact hhl))
      (hlt := by first | exact hlt | (rw [bDropS6_upd8_eq]; exact hlt) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hlt) | (rw [mmHash_mem]; exact hlt) | (rw [mmHash_ro]; exact hlt) | exact EvE_hash hlt | (rw [mmT5HistPre_FS_upd8]; exact hlt) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hlt | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hlt) | (rw [mmT5FS_bDropS6_congr]; exact hlt))
      (hnhRest := by first | exact hnhRest | (rw [bDropS6_upd8_eq]; exact hnhRest) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hnhRest) | (rw [mmHash_mem]; exact hnhRest) | (rw [mmHash_ro]; exact hnhRest) | exact EvE_hash hnhRest | (rw [mmT5HistPre_FS_upd8]; exact hnhRest) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hnhRest | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hnhRest) | (rw [mmT5FS_bDropS6_congr]; exact hnhRest))
      (hloadFS := by first | exact hloadFS | (rw [bDropS6_upd8_eq]; exact hloadFS) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hloadFS) | (rw [mmHash_mem]; exact hloadFS) | (rw [mmHash_ro]; exact hloadFS) | exact EvE_hash hloadFS | (rw [mmT5HistPre_FS_upd8]; exact hloadFS) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hloadFS | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hloadFS) | (rw [mmT5FS_bDropS6_congr]; exact hloadFS))
      (hcall := by first | exact hcall | (rw [bDropS6_upd8_eq]; exact hcall) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hcall) | (rw [mmHash_mem]; exact hcall) | (rw [mmHash_ro]; exact hcall) | exact EvE_hash hcall | (rw [mmT5HistPre_FS_upd8]; exact hcall) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hcall | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hcall) | (rw [mmT5FS_bDropS6_congr]; exact hcall))
      (hmem := by first | exact hmem | (rw [bDropS6_upd8_eq]; exact hmem) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hmem) | (rw [mmHash_mem]; exact hmem) | (rw [mmHash_ro]; exact hmem) | exact EvE_hash hmem | (rw [mmT5HistPre_FS_upd8]; exact hmem) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hmem | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hmem) | (rw [mmT5FS_bDropS6_congr]; exact hmem))
      (hl0c := by first | exact hl0c | (rw [bDropS6_upd8_eq]; exact hl0c) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hl0c) | (rw [mmHash_mem]; exact hl0c) | (rw [mmHash_ro]; exact hl0c) | exact EvE_hash hl0c | (rw [mmT5HistPre_FS_upd8]; exact hl0c) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hl0c | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hl0c) | (rw [mmT5FS_bDropS6_congr]; exact hl0c))
      (h41c := by first | exact h41c | (rw [bDropS6_upd8_eq]; exact h41c) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h41c) | (rw [mmHash_mem]; exact h41c) | (rw [mmHash_ro]; exact h41c) | exact EvE_hash h41c | (rw [mmT5HistPre_FS_upd8]; exact h41c) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h41c | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h41c) | (rw [mmT5FS_bDropS6_congr]; exact h41c))
      (hroc := by first | exact hroc | (rw [bDropS6_upd8_eq]; exact hroc) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hroc) | (rw [mmHash_mem]; exact hroc) | (rw [mmHash_ro]; exact hroc) | exact EvE_hash hroc | (rw [mmT5HistPre_FS_upd8]; exact hroc) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hroc | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hroc) | (rw [mmT5FS_bDropS6_congr]; exact hroc))
      (h43 := by first | exact h43 | (rw [bDropS6_upd8_eq]; exact h43) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h43) | (rw [mmHash_mem]; exact h43) | (rw [mmHash_ro]; exact h43) | exact EvE_hash h43 | (rw [mmT5HistPre_FS_upd8]; exact h43) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h43 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h43) | (rw [mmT5FS_bDropS6_congr]; exact h43))
      (hb := by first | exact hb | (rw [bDropS6_upd8_eq]; exact hb) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hb) | (rw [mmHash_mem]; exact hb) | (rw [mmHash_ro]; exact hb) | exact EvE_hash hb | (rw [mmT5HistPre_FS_upd8]; exact hb) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hb | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hb) | (rw [mmT5FS_bDropS6_congr]; exact hb))
      (h6 := by first | exact h6 | (rw [bDropS6_upd8_eq]; exact h6) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h6) | (rw [mmHash_mem]; exact h6) | (rw [mmHash_ro]; exact h6) | exact EvE_hash h6 | (rw [mmT5HistPre_FS_upd8]; exact h6) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h6 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h6) | (rw [mmT5FS_bDropS6_congr]; exact h6))
      (hd := by first | exact hd | (rw [bDropS6_upd8_eq]; exact hd) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hd) | (rw [mmHash_mem]; exact hd) | (rw [mmHash_ro]; exact hd) | exact EvE_hash hd | (rw [mmT5HistPre_FS_upd8]; exact hd) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hd | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hd) | (rw [mmT5FS_bDropS6_congr]; exact hd)))

/-! ## Independence of the tail states from the entry's local 8

The `mmTail3` hash step sets local 8 to `h ^^^ g`; every tail state below
overwrites local 8 itself, so it is unaffected by that entry change. -/

theorem bNormalS8_upd8_eq {s : State} {pc : Nat} {q : Piece} {nh : Nat} {m' : Mem} {w : Val} :
    bNormalS8 { s with locals := s.locals.upd 8 w } pc q nh m'
      = bNormalS8 s pc q nh m' := by
  simp only [bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem mmT5FS_upd8_eq {s : State} {posBlock dst cidx side mn nh qc tc : Nat} {w : Val} :
    mmT5FS { s with locals := s.locals.upd 8 w } posBlock dst cidx side mn nh qc tc
      = mmT5FS s posBlock dst cidx side mn nh qc tc := by
  simp only [mmT5FS]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtCapS_upd8_eq {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m3 : Mem} {w : Val} :
    bNtCapS K p { s with locals := s.locals.upd 8 w } nh0 src dst hsrc81 hdst81 q r i hlv18 m3
      = bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m3 := by
  simp only [bNtCapS, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS4, bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtNoCapS_upd8_eq {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m' : Mem} {w : Val} :
    bNtNoCapS K { s with locals := s.locals.upd 8 w } nh0 src hsrc81 q m'
      = bNtNoCapS K s nh0 src hsrc81 q m' := by
  simp only [bNtNoCapS, bNtNoCap, bNtN3, bNtN2, bNtN1,
    bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtNoCapST_upd8_eq {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m' : Mem} {w : Val} :
    bNtNoCapST K { s with locals := s.locals.upd 8 w } nh0 src hsrc81 q dst m'
      = bNtNoCapST K s nh0 src hsrc81 q dst m' := by
  simp only [bNtNoCapST, bNtNoCap, bNtN3, bNtN2, bNtN1,
    bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtCapSP_upd8_eq {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m3 : Mem} {w : Val} :
    bNtCapSP K p { s with locals := s.locals.upd 8 w } nh0 src dst hsrc81 hdst81 q r i hlv18 m3
      = bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m3 := by
  simp only [bNtCapSP, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
    bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtCapSPT_upd8_eq {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m3 : Mem} {w : Val} :
    bNtCapSPT K p { s with locals := s.locals.upd 8 w } nh0 src dst hsrc81 hdst81 q r i hlv18 m3
      = bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m3 := by
  simp only [bNtCapSPT, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
    bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]


end Shogi.C.Proofs
