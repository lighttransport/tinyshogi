/-
  R5 fid 41: history prefix, block and enabled-check branch.

  Split out of `MakeMoveTail5` to keep each module cheap to re-elaborate.
-/
import Shogi.C.Proofs.MakeMoveTail5Stores
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

def mmT5HistHash : Stmt :=
  (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.var 41) 8)
    (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))

def mmT5HistMover : Stmt :=
  (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.var 41) 1)
    (.cast ⟨8, false⟩ (.var 5)))

/-- State after the history-length, hash and mover stores. -/
def mmT5HistPre (s : State) (posBlock hl cidx : Nat) (hashBytes : Block) : State :=
  { locals := (mmT5HistLenState s posBlock hl).locals,
    mem := ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes).write
             posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx),
    ro := s.ro }

/-- `mmT5HistLen` followed by the hash and mover stores and a continuation. -/
def mmT5HistPrefix (c : Stmt) : Stmt :=
  .seq mmT5HistLen (.seq mmT5HistHash (.seq mmT5HistMover c))

theorem exec_mmT5HistPrefix {s : State} {posBlock hl cidx : Nat} {B hashBytes : Block}
    {c : Stmt} {r : Outcome} {sF : State}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hidx : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8)
    (hcont : ExS Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes) c r sF) :
    ExS Gen.prog s (mmT5HistPrefix c) r sF ∧
      (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock = some
        (((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
            hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).take (32888 + hl) ++
          [UInt8.ofNat cidx] ++
          ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
            hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).drop (32888 + hl + 1)) := by
  have e1 := exec_mmT5HistLen (s := s) (posBlock := posBlock) (hl := hl) (B := B)
    hl0 hro hpos hBlen hload hhl
  obtain ⟨hstep1, hblk1⟩ := e1
  let s1 : State := mmT5HistLenState s posBlock hl
  have hl0s1 : s1.locals 0 = some (posPtr' posBlock) := by
    simp [s1, mmT5HistLenState, Locals.upd]; exact hl0
  have hros1 : s1.ro = false := by simpa [s1, mmT5HistLenState] using hro
  have hposs1 : s1.mem posBlock = some (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088) := by
    simpa [s1] using hblk1
  have hB1len : (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length = B.length := by
    have h8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
    have := take_append_drop_length (B := B) (o := 41080) (k := 8)
      (X := encodeLE 8 (hl + 1)) h8 (by omega)
    simpa using this
  have hhash1 : readBytes s1.mem posBlock 104 8 = .ok hashBytes := by
    change readBytes (s.mem.write posBlock 41080 (encodeLE (IntTy.u64).bytes (hl + 1)))
      posBlock 104 8 = .ok hashBytes
    have hb : s.mem posBlock = some B := hpos
    have hfit : 41080 + (encodeLE (IntTy.u64).bytes (hl + 1)).length ≤ B.length := by
      rw [show (encodeLE (IntTy.u64).bytes (hl + 1)).length = 8 by simp [encodeLE, IntTy.bytes, IntTy.u64]]
      omega
    have hdisj : 104 + 8 ≤ 41080 := by omega
    have hw := readBytes_write_disjoint (m := s.mem) (b := posBlock) (o := 41080)
      (bs := encodeLE (IntTy.u64).bytes (hl + 1)) (o' := 104) (n := 8) hb hfit (Or.inl hdisj)
    rw [hw]
    exact hhash
  have h41s1 : s1.locals 41 = some (.int IntTy.u64 hl) := by
    simp [s1, mmT5HistLenState, Locals.upd]
  have hfit2 : 120 + hl * 8 + 8 ≤ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length := by
    rw [hB1len]; omega
  have e2 := exec_mmT5HistHash (s := s1) (posBlock := posBlock) (idx := hl)
    (B := B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088) (hashBytes := hashBytes)
    hl0s1 h41s1 hros1 hposs1 hfit2 hhash1 hhlen
  obtain ⟨hstep2, hblk2⟩ := e2
  let s2 : State := { s1 with mem := s1.mem.write posBlock (120 + hl * 8) hashBytes }
  have hl0s2 : s2.locals 0 = some (posPtr' posBlock) := by simp [s2, s1]; exact hl0s1
  have hros2 : s2.ro = false := by simpa [s2, s1] using hros1
  have hposs2 : s2.mem posBlock = some
      ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)) := by
    simpa [s2, s1] using hblk2
  have hB2len : ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).length
      = B.length := by
    have hk2 : 120 + hl * 8 + 8 ≤ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length := by
      rw [hB1len]
      have hm : hl * 8 ≤ 4095 * 8 := Nat.mul_le_mul_right 8 (by omega)
      omega
    have := take_append_drop_length (B := B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088)
      (o := 120 + hl * 8) (k := 8) (X := hashBytes) hhlen hk2
    rw [this, hB1len]
  have h41s2 : s2.locals 41 = some (.int IntTy.u64 hl) := by simp [s2, s1]; exact h41s1
  have h5s2 : s2.locals 5 = some (u32 cidx) := by
    simp [s2, s1, mmT5HistLenState, Locals.upd]; exact hl5
  have hvs2 : EvE Gen.prog s2 (.cast ⟨8, false⟩ (.var 5)) (u8 cidx) := by
    have hcast : evalCast IntTy.u8 (.int IntTy.u32 cidx) = .ok (u8 cidx) := by
      simp only [evalCast, u8, IntTy.u8, IntTy.u32, IntTy.modulus, Bool.false_eq_true,
        ↓reduceIte, Nat.reducePow, Nat.mod_eq_of_lt hcidx]
    exact EvE.cast (EvE.var h5s2) hcast
  have hfit3 : 32888 + hl < ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).length := by
    rw [hB2len]; omega
  have e3 := exec_mmT5HistMover (s := s2) (posBlock := posBlock) (idx := hl) (v := cidx)
    (B := (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8))
    hl0s2 h41s2 hros2 hposs2 hfit3 hvs2
  obtain ⟨hstep3, hblk3⟩ := e3
  have hcont' : ExS Gen.prog { s2 with
      mem := s2.mem.write posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx) } c r sF :=
    hcont
  refine ⟨?_, ?_⟩
  · have h := ExS.seq hstep1 (ExS.seq hstep2 (ExS.seq hstep3 hcont'))
    simpa [mmT5HistPrefix, mmT5HistLen, mmT5HistHash, mmT5HistMover] using h
  · simpa [mmT5HistPre, s1, s2] using hblk3

/-- The `history_check` byte when the check call is enabled and returns `b`. -/
theorem exec_mmT5HistCheckIte_true {s : State} {r b : Nat}
    (h2 : s.locals 2 = some (u8 r)) (hr : r ≠ 0) (hr32 : r < 256)
    {sc : State}
    (hcall : ExS Gen.prog s (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s
      (.ite (.cast ⟨32, true⟩ (.var 2))
        (.seq (.call (some 43) 21 [(.var 0),
            (.load (.int ⟨32, false⟩) (.field (.var 0) 96))])
          (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43)))))
        (.set 44 (.const (.int ⟨32, true⟩ 0))))
      .normal { sc with locals := sc.locals.upd 44 (boolVal (b != 0)) } := by
  have hleft : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 2)) (.int IntTy.i32 r) := by
    apply EvE.cast (EvE.var h2)
    simp [evalCast, u8, IntTy.u8, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt,
      Nat.mod_eq_of_lt hr32, Nat.mod_eq_of_lt (by omega : r < 2 ^ 32)]
  apply ExS.ite (vc := .int IntTy.i32 r) (bc := true) hleft (truthy_i32_pos hr)
  simp only [ite_true]
  have hc1 : EvE Gen.prog sc (.const (.int ⟨32, true⟩ 1)) (.int IntTy.i32 1) := EvE.const _
  have h43i : EvE Gen.prog sc (.cast ⟨32, true⟩ (.var 43)) (.int IntTy.i32 b) := by
    apply EvE.cast (EvE.var h43)
    simp [evalCast, u8, IntTy.u8, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
  have hright : truthy (.int IntTy.i32 b) = .ok (b != 0) := rfl
  have hland : EvE Gen.prog sc (.land (.const (.int ⟨32, true⟩ 1))
      (.cast ⟨32, true⟩ (.var 43))) (boolVal (b != 0)) :=
    EvE.land_true hc1 (by simp [truthy, IntTy.i32]) h43i hright
  exact ExS.seq hcall (ExS.set hland)

/-- The `history_check` entry when the check call is enabled: the call, the
    `u8` truncation, and the byte store. -/
theorem exec_mmT5HistCheck_full {s : State} {posBlock idx b r : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h41 : s.locals 41 = some (.int IntTy.u64 idx))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : 36984 + idx < B.length)
    (h2 : s.locals 2 = some (u8 r)) (hr : r ≠ 0) (hr32 : r < 256)
    {sc : State}
    (hcall : ExS Gen.prog s (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = s.mem posBlock)
    (hl0c : sc.locals 0 = s.locals 0) (h41c : sc.locals 41 = s.locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmT5HistCheck .normal
        { sc with
          locals := sc.locals.upd 44 (boolVal (b != 0)),
          mem := sc.mem.write posBlock (36984 + idx)
            (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) } ∧
      ({ sc with
          locals := sc.locals.upd 44 (boolVal (b != 0)),
          mem := sc.mem.write posBlock (36984 + idx)
            (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) }).mem posBlock =
        some (B.take (36984 + idx) ++ [UInt8.ofNat (if b != 0 then 1 else 0)] ++
          B.drop (36984 + idx + 1)) := by
  have hite := exec_mmT5HistCheckIte_true (s := s) (r := r) (b := b) h2 hr hr32 hcall h43 hb
  let sc' : State := { sc with locals := sc.locals.upd 44 (boolVal (b != 0)) }
  have h44 : sc'.locals 44 = some (.int IntTy.i32 (if b != 0 then 1 else 0)) := by
    simp [sc', Locals.upd, boolVal]
  have hd : (if b != 0 then 1 else 0) = 0 ∨ (if b != 0 then 1 else 0) = 1 := by
    cases h : b != 0 <;> simp [h]
  have hv : EvE Gen.prog sc' (.cast ⟨8, false⟩ (.cond (.var 44)
      (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
      (u8 (if b != 0 then 1 else 0)) := by
    have h := ev_cond44 h44 hd
    rcases hd with h0 | h1
    · rw [h0] at h ⊢; simpa [h0] using h
    · rw [h1] at h ⊢; simpa [h1] using h
  have hl0' : sc'.locals 0 = some (posPtr' posBlock) := by
    simp [sc', Locals.upd]; rw [hl0c]; exact hl0
  have h41' : sc'.locals 41 = some (.int IntTy.u64 idx) := by
    simp [sc', Locals.upd]; rw [h41c]; exact h41
  have hposc : sc'.mem posBlock = some B := by
    simp [sc']; rw [hmem]; exact hpos
  have hstore := exec_mmT5HistCheck (s := sc') (posBlock := posBlock) (idx := idx)
    (v := if b != 0 then 1 else 0) (B := B) hl0' h41' hroc hposc hfit hv
  refine ⟨?_, ?_⟩
  · exact ExS.seq hite hstore.1
  · simpa [sc'] using hstore.2

/-- Length of the block after the history-length, hash and mover stores. -/
theorem mmT5HistPre_block_length (B hashBytes : Block) (hl cidx : Nat)
    (hB : 41088 ≤ B.length) (hh : hashBytes.length = 8)
    (hidx : hl < 4096) (hcidx : cidx < 256) :
    (((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).take (32888 + hl) ++
      [UInt8.ofNat cidx] ++
      ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).drop (32888 + hl + 1)).length
    = B.length := by
  have h8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
  have hB1 : (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length = B.length :=
    take_append_drop_length h8 (by omega)
  have hk1 : 120 + hl * 8 + 8 ≤ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length := by
    rw [hB1]; omega
  have hB2 : ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).length
      = B.length := by
    have := take_append_drop_length (B := B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088)
      (o := 120 + hl * 8) (k := 8) (X := hashBytes) hh hk1
    rw [this, hB1]
  have hk2 : 32888 + hl + 1 ≤ ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).length := by
    rw [hB2]; omega
  have := take_append_drop_length (B := ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)))
      (o := 32888 + hl) (k := 1) (X := [UInt8.ofNat cidx]) (by simp) hk2
  rw [this, hB2]

/-- The block after the history-length, hash and mover stores. -/
theorem mmT5HistPre_block {s : State} {posBlock hl cidx : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hidx : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8) :
    (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock = some
      (((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
          hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).take (32888 + hl) ++
        [UInt8.ofNat cidx] ++
        ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
          hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).drop (32888 + hl + 1)) :=
  (exec_mmT5HistPrefix (s := s) (posBlock := posBlock) (hl := hl) (cidx := cidx)
    (B := B) (hashBytes := hashBytes) (c := .skip)
    hl0 hro hpos hBlen hl5 hcidx hload hhl hidx hhash hhlen ExS.skip).2

/-- The whole history block, with the check call as a hypothesis. -/
theorem exec_mmT5HistBlock {s : State} {posBlock hl cidx b r : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hidx : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8)
    (h2 : s.locals 2 = some (u8 r)) (hr : r ≠ 0) (hr32 : r < 256)
    {sc : State}
    (hcall : ExS Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes)
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmT5HistBlock .normal
      { sc with
        locals := sc.locals.upd 44 (boolVal (b != 0)),
        mem := sc.mem.write posBlock (36984 + hl)
          (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) } := by
  have hblk := mmT5HistPre_block (s := s) (posBlock := posBlock) (hl := hl) (cidx := cidx)
    (B := B) (hashBytes := hashBytes) hl0 hro hpos hBlen hl5 hcidx hload hhl hidx hhash hhlen
  have hfitpre : 36984 + hl <
      (((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
          hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).take (32888 + hl) ++
        [UInt8.ofNat cidx] ++
        ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
          hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).drop (32888 + hl + 1)).length := by
    rw [mmT5HistPre_block_length B hashBytes hl cidx hBlen hhlen hidx hcidx]
    omega
  have hblk0 : (mmT5HistPre s posBlock hl cidx hashBytes).locals 0 = some (posPtr' posBlock) := by
    simp [mmT5HistPre, mmT5HistLenState, Locals.upd, hl0]
  have hblk41 : (mmT5HistPre s posBlock hl cidx hashBytes).locals 41 =
      some (.int IntTy.u64 hl) := by
    simp [mmT5HistPre, mmT5HistLenState, Locals.upd]
  have hblkro : (mmT5HistPre s posBlock hl cidx hashBytes).ro = false := by
    simp [mmT5HistPre, mmT5HistLenState, hro]
  have hblk2 : (mmT5HistPre s posBlock hl cidx hashBytes).locals 2 = some (u8 r) := by
    simp [mmT5HistPre, mmT5HistLenState, Locals.upd, h2]
  have hcheck := exec_mmT5HistCheck_full (s := mmT5HistPre s posBlock hl cidx hashBytes)
    (posBlock := posBlock) (idx := hl) (b := b) (r := r) (B := _) hblk0 hblk41 hblkro
    hblk hfitpre hblk2 hr hr32 hcall hmem hl0c h41c hroc h43 hb
  exact (exec_mmT5HistPrefix (s := s) (posBlock := posBlock) (hl := hl) (cidx := cidx)
    (B := B) (hashBytes := hashBytes) (c := mmT5HistCheck) (r := .normal) (sF := _)
    hl0 hro hpos hBlen hl5 hcidx hload hhl hidx hhash hhlen hcheck.1).1

/-- The `if (append_history && history_length < SHOGI_MAX_HISTORY)` condition is
    true. -/
theorem mmT5HistCond_true {s : State} {posBlock hl : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h3 : s.locals 3 = some (u8 a)) (ha : a ≠ 0) (ha32 : a < 256)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hlt : hl < 4096) :
    EvE Gen.prog s mmT5HistCond (boolVal true) := by
  have hleft : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 3)) (.int IntTy.i32 a) := by
    apply EvE.cast (EvE.var h3)
    simp [evalCast, u8, IntTy.u8, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt,
      Nat.mod_eq_of_lt ha32, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]
  have hright : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))) (boolVal true) := by
    have hp : EvE Gen.prog s (.field (.var 0) 41080) (.ptr posBlock 41080) := by
      exact EvE.field (EvE.var hl0) (by
        simp [ptrAddN, posPtr', hpos, show 41080 ≤ B.length by omega])
    have hconst : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))
        (.int IntTy.u64 4096) := by
      apply EvE_of_eval (n := 2)
      simp [evalExpr, evalCast, IntTy.u64, IntTy.i32, IntTy.modulus, IntTy.wrap,
        IntTy.toInt, show ¬ (2147483648 ≤ 4096) by omega,
        Nat.mod_eq_of_lt (by omega : 4096 < 2 ^ 32)]
    apply EvE.bin hload hconst
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, boolVal, hlt]
  exact EvE.land_true hleft (truthy_i32_pos ha) hright (truthy_boolVal true)

/-- The history block runs when the condition holds. -/
theorem exec_mmT5HistIte_true {s : State} {posBlock hl cidx b r : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (h3 : s.locals 3 = some (u8 a)) (ha : a ≠ 0) (ha32 : a < 256)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8)
    (h2 : s.locals 2 = some (u8 r)) (hr : r ≠ 0) (hr32 : r < 256)
    {sc : State}
    (hcall : ExS Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes)
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmT5HistIte .normal
      { sc with
        locals := sc.locals.upd 44 (boolVal (b != 0)),
        mem := sc.mem.write posBlock (36984 + hl)
          (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) } := by
  have hcond := mmT5HistCond_true hl0 h3 ha ha32 hpos hBlen hload hlt
  unfold mmT5HistIte
  apply ExS.ite (bc := true) hcond (truthy_boolVal true)
  exact exec_mmT5HistBlock hl0 hro hpos hBlen hl5 hcidx hload hhl hlt hhash hhlen
    h2 hr hr32 hcall hmem hl0c h41c hroc h43 hb


end Shogi.C.Proofs
