/-
  R5 fid 41: the in-check call on the history-prefix state, packaged for the
  `mmTail5` capstones.
-/
import Shogi.C.Proofs.MakeMoveTail5Blocks
import Shogi.C.Proofs.InCheckT
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

theorem mmT5HistPre_locals0 {s : State} {posBlock hl cidx : Nat} {hashBytes : Block} :
    (mmT5HistPre s posBlock hl cidx hashBytes).locals 0 = s.locals 0 := by
  simp [mmT5HistPre, mmT5HistLenState, Locals.upd]

theorem mmT5HistPre_locals41 {s : State} {posBlock hl cidx : Nat} {hashBytes : Block} :
    (mmT5HistPre s posBlock hl cidx hashBytes).locals 41 = some (.int IntTy.u64 hl) := by
  simp [mmT5HistPre, mmT5HistLenState, Locals.upd]

theorem mmT5HistPre_ro {s : State} {posBlock hl cidx : Nat} {hashBytes : Block} :
    (mmT5HistPre s posBlock hl cidx hashBytes).ro = s.ro := rfl

/-- The `shogi_is_in_check` call on the history-prefix state, in the shape the
    `mmTail5` capstones expect. -/
theorem exec_mmT5HistPre_call {s : State} {posBlock hl cidx : Nat} {q : Position}
    {wq T hashBytes : List UInt8} {n : Nat}
    (hl0 : (mmT5HistPre s posBlock hl cidx hashBytes).locals 0 = some (posPtr' posBlock))
    (hro : (mmT5HistPre s posBlock hl cidx hashBytes).ro = false)
    (hpos : (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock = some (encodeW q wq ++ T))
    (hwq : wq.length = 12)
    (ht : TablesIn (mmT5HistPre s posBlock hl cidx hashBytes).mem)
    (ha : AllocAt (mmT5HistPre s posBlock hl cidx hashBytes).mem n) :
    ∃ sc, ExS Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes)
        (.call (some 43) 21 [(.var 0),
          (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc ∧
      sc.mem posBlock = (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock ∧
      sc.locals 0 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 0 ∧
      sc.locals 41 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 41 ∧
      sc.ro = false ∧
      sc.locals 43 = some (.int IntTy.u8 (if q.inCheck q.side then 1 else 0)) := by
  have hlen114 : (encodeW q wq ++ T).length = 114 + T.length := by
    rw [List.length_append, encodeW_length q hwq]
  have hloadSide : EvE Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (.int IntTy.u32 q.side.idx) :=
    ev_load_side (s := mmT5HistPre s posBlock hl cidx hashBytes) (posBlock := posBlock)
      (B := encodeW q wq ++ T) (p := q) hl0 hpos (by rw [hlen114]; omega)
      (readBytes_side (M := (mmT5HistPre s posBlock hl cidx hashBytes).mem) hpos rfl hwq)
  exact exec_in_check_call (posBlock := posBlock) hl0 hro hpos hwq hloadSide ht ha

/-- The live position block is none of the Zobrist table blocks. -/
theorem posBlock_not_tablesW {posBlock : Nat} {w T : List UInt8} (hw : w.length = 12)
    {M : Mem} {p : Position} (hm : M posBlock = some (encodeW p w ++ T))
    (hTlen : 114 + T.length = 41088) (h : TablesIn M) :
    posBlock ≠ 8192 ∧ posBlock ≠ 8193 ∧ posBlock ≠ 8194 ∧ posBlock ≠ 8195 ∧ posBlock ≠ 8196 :=
  ⟨posBlock_ne_tableW (T := T) hw hm h.g1 (by rw [hTlen]; decide),
   posBlock_ne_tableW (T := T) hw hm h.g2 (by rw [hTlen]; decide),
   posBlock_ne_tableW (T := T) hw hm h.g3 (by rw [hTlen]; decide),
   posBlock_ne_tableW (T := T) hw hm h.g4 (by rw [hTlen]; decide),
   posBlock_ne_tableW (T := T) hw hm h.g5 (by rw [hTlen]; decide)⟩

theorem tablesIn_mmT5HistPre {s : State} {posBlock dst cidx hl side mn nh qc tc : Nat}
    {hashBytes : Block} (h : TablesIn s.mem)
    (hpb : posBlock ≠ 8192 ∧ posBlock ≠ 8193 ∧ posBlock ≠ 8194 ∧ posBlock ≠ 8195 ∧ posBlock ≠ 8196) :
    TablesIn (mmT5HistPre (mmT5FS s posBlock dst cidx side mn nh qc tc) posBlock hl cidx
      hashBytes).mem := by
  dsimp only [mmT5HistPre, mmT5HistLenState, mmT5FS]
  repeat (first | refine TablesIn.write ?_ hpb | exact h)

theorem tablesIn_mmT5HistPre' {s : State} {posBlock dst cidx hl side mn nh qc tc : Nat}
    {hashBytes : Block} (h : TablesIn s.mem)
    (hpb : posBlock ≠ 8192 ∧ posBlock ≠ 8193 ∧ posBlock ≠ 8194 ∧ posBlock ≠ 8195 ∧ posBlock ≠ 8196) :
    TablesIn (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx
      hashBytes).mem := by
  dsimp only [mmT5HistPre, mmT5HistLenState, mmT5FS']
  repeat (first | refine TablesIn.write ?_ hpb | exact h)

theorem allocAt_mmT5HistPre {s : State} {posBlock dst cidx hl side mn nh qc tc n : Nat}
    {hashBytes : Block} (h : AllocAt s.mem n) (h0 : s.mem 0 = some (encodeLE 8 n))
    (hfree : s.mem n = none) {q : Position} {w T : List UInt8}
    (hm : s.mem posBlock = some (encodeW q w ++ T)) (hw : w.length = 12)
    (hTlen : 114 + T.length = 41088) :
    AllocAt (mmT5HistPre (mmT5FS s posBlock dst cidx side mn nh qc tc) posBlock hl cidx
      hashBytes).mem n := by
  obtain ⟨-, hn0, hn64, -⟩ := h
  have hpos0 : posBlock ≠ 0 := posBlock_ne_tableW (T := T) hw hm h0 (by
    rw [hTlen]
    have h8 : (encodeLE 8 n).length = 8 := by simp [encodeLE]
    rw [h8]; omega)
  have hposn : posBlock ≠ n := by
    intro e
    rw [e, hfree] at hm
    cases hm
  refine ⟨?_, hn0, hn64, ?_⟩
  · dsimp only [mmT5HistPre, mmT5HistLenState, mmT5FS]
    rw [Mem.write_ne (x := 0) (Ne.symm hpos0), Mem.write_ne (x := 0) (Ne.symm hpos0),
      Mem.write_ne (x := 0) (Ne.symm hpos0), Mem.write_ne (x := 0) (Ne.symm hpos0),
      Mem.write_ne (x := 0) (Ne.symm hpos0), Mem.write_ne (x := 0) (Ne.symm hpos0),
      Mem.write_ne (x := 0) (Ne.symm hpos0), Mem.write_ne (x := 0) (Ne.symm hpos0)]
    exact h0
  · dsimp only [mmT5HistPre, mmT5HistLenState, mmT5FS]
    rw [Mem.write_ne (x := n) (Ne.symm hposn), Mem.write_ne (x := n) (Ne.symm hposn),
      Mem.write_ne (x := n) (Ne.symm hposn), Mem.write_ne (x := n) (Ne.symm hposn),
      Mem.write_ne (x := n) (Ne.symm hposn), Mem.write_ne (x := n) (Ne.symm hposn),
      Mem.write_ne (x := n) (Ne.symm hposn), Mem.write_ne (x := n) (Ne.symm hposn)]
    exact hfree

theorem allocAt_mmT5HistPre' {s : State} {posBlock dst cidx hl side mn nh qc tc n : Nat}
    {hashBytes : Block} (h : AllocAt s.mem n) (h0 : s.mem 0 = some (encodeLE 8 n))
    (hfree : s.mem n = none) {q : Position} {w T : List UInt8}
    (hm : s.mem posBlock = some (encodeW q w ++ T)) (hw : w.length = 12)
    (hTlen : 114 + T.length = 41088) :
    AllocAt (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx
      hashBytes).mem n := by
  obtain ⟨-, hn0, hn64, -⟩ := h
  have hpos0 : posBlock ≠ 0 := posBlock_ne_tableW (T := T) hw hm h0 (by
    rw [hTlen]
    have h8 : (encodeLE 8 n).length = 8 := by simp [encodeLE]
    rw [h8]; omega)
  have hposn : posBlock ≠ n := by
    intro e
    rw [e, hfree] at hm
    cases hm
  refine ⟨?_, hn0, hn64, ?_⟩
  · dsimp only [mmT5HistPre, mmT5HistLenState, mmT5FS']
    rw [Mem.write_ne (x := 0) (Ne.symm hpos0), Mem.write_ne (x := 0) (Ne.symm hpos0),
      Mem.write_ne (x := 0) (Ne.symm hpos0), Mem.write_ne (x := 0) (Ne.symm hpos0),
      Mem.write_ne (x := 0) (Ne.symm hpos0), Mem.write_ne (x := 0) (Ne.symm hpos0),
      Mem.write_ne (x := 0) (Ne.symm hpos0)]
    exact h0
  · dsimp only [mmT5HistPre, mmT5HistLenState, mmT5FS']
    rw [Mem.write_ne (x := n) (Ne.symm hposn), Mem.write_ne (x := n) (Ne.symm hposn),
      Mem.write_ne (x := n) (Ne.symm hposn), Mem.write_ne (x := n) (Ne.symm hposn),
      Mem.write_ne (x := n) (Ne.symm hposn), Mem.write_ne (x := n) (Ne.symm hposn),
      Mem.write_ne (x := n) (Ne.symm hposn)]
    exact hfree

end Shogi.C.Proofs
