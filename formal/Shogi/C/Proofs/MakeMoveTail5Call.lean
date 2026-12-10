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

end Shogi.C.Proofs
