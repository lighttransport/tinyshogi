/-
  R5 (fid 41), part 1: the prologue of `shogi_make_move_internal`.
-/
import Shogi.C.Proofs.ResetHistory
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

/-- Prologue of `shogi_make_move_internal`: copy the first five bytes of the
    position block into the freshly allocated undo record (block `n`). -/
theorem make_move_internal_prologue {s : State} {posBlock n : Nat} {B : Block}
    (hl1 : s.locals 1 = some (posPtr' posBlock))
    (hb : s.mem posBlock = some B) (hB : 5 ≤ B.length)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hpos0 : posBlock ≠ 0) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 4 (.var 1))
        (.seq (.alloc 1 5)
          (.memcpy (.var 1) (.var 4) (.const (.int ⟨64, false⟩ 5))))) .normal s' ∧
      s'.locals 0 = s.locals 0 ∧ s'.mem n = some (B.take 5) ∧ s'.ro = false := by
  let s1 : State := { s with locals := s.locals.upd 4 (posPtr' posBlock) }
  have hset4 : ExS Gen.prog s (.set 4 (.var 1)) .normal s1 := by
    exact ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hf
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl4s2 : s2.locals 4 = some (posPtr' posBlock) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hf.2.1]
  have hposB : s2.mem posBlock = some B := by
    have hlt : posBlock < n := Fresh.lt hf (by rw [hb]; simp)
    simp [s2, s1, Mem.upd_ne hpos0, Mem.upd_ne (by omega : posBlock ≠ n), hb]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (B.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 4)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (hd := EvE.var hl1s2) (hs := EvE.var hl4s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : posBlock < n := Fresh.lt hf (by rw [hb]; simp)
      have hne : ¬ n = posBlock := by omega
      simp [posPtr', hne]
    · have hr : readBytes s2.mem posBlock 0 5 = .ok (B.take 5) := by
        simp [readBytes, hposB, hB]
      exact hr
    · have hwfit : 0 + (B.take 5).length ≤ (List.replicate 5 (0 : UInt8)).length := by
        have hm := Nat.min_le_left 5 B.length
        simpa [List.length_take] using hm
      simp [writeBytes, hnew, hwfit, Mem.write, m3]
      exact Nat.min_le_left 5 B.length
  refine ⟨{ s2 with mem := m3 }, ?_, rfl, ?_, hro2⟩
  · exact ExS.seq hset4 (ExS.seq halloc hmemcpy)
  · change m3 n = some (B.take 5)
    have hlenbs : (B.take 5).length = 5 := by simp [hB]
    rw [show m3 n = (List.replicate 5 (0 : UInt8)).take 0 ++ B.take 5 ++
        (List.replicate 5 (0 : UInt8)).drop (0 + (B.take 5).length) by
      simpa [m3, hlenbs] using write_some2 n 0 (B.take 5) hnew]
    simp [hlenbs]

def makeMoveEarlyCond : Expr :=
  (.lor (.lor (.lor (.lor (.bin .eq none (.var 0) (.const .null))
    (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
      (.const (.int ⟨32, true⟩ 81))))
    (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))))
    (.bin .eq (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 100))
      (.bin .add (some ⟨32, false⟩) (.bin .mul (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647))) (.const (.int ⟨32, false⟩ 2)))
        (.const (.int ⟨32, false⟩ 1)))))
    (.bin .gt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))))

theorem makeMoveEarly_null {s : State} (hl0 : s.locals 0 = some .null) :
    EvE Gen.prog s makeMoveEarlyCond (boolVal true) := by
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, truthy, boolVal]
  unfold makeMoveEarlyCond
  exact EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true hA
    (by simp [truthy, boolVal])) (by simp [truthy, boolVal]))
    (by simp [truthy, boolVal])) (by simp [truthy, boolVal])

example {s : State} (hl0 : s.locals 0 = some .null) :
    evalExpr Gen.prog 20 s makeMoveEarlyCond = .ok (boolVal true) := by
  simp [makeMoveEarlyCond, evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, truthy, boolVal]

def makeMoveEarlyIte : Stmt :=
  (.ite makeMoveEarlyCond
    (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
      (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)

theorem makeMoveEarlyIte_reject {s : State}
    (hcond : EvE Gen.prog s makeMoveEarlyCond (boolVal true)) :
    ExS Gen.prog s makeMoveEarlyIte (.ret (some (u8 0))) s := by
  unfold makeMoveEarlyIte
  apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32, IntTy.wrap,
    IntTy.modulus, IntTy.toInt, boolVal, Res.bind,
    Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32),
    show ¬ (2147483648 ≤ 0) by omega,
    show ¬ (2147483648 ≤ 1) by omega]

theorem makeMoveEarlyIte_null {s : State} (hl0 : s.locals 0 = some .null) :
    ExS Gen.prog s makeMoveEarlyIte (.ret (some (u8 0))) s :=
  makeMoveEarlyIte_reject (makeMoveEarly_null hl0)

theorem make_move_internal_null_reject {s : State} {posBlock n : Nat} {B : Block}
    (hl0 : s.locals 0 = some .null) (hl1 : s.locals 1 = some (posPtr' posBlock))
    (hb : s.mem posBlock = some B) (hB : 5 ≤ B.length)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hpos0 : posBlock ≠ 0) (cont : Stmt) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 4 (.var 1))
        (.seq (.alloc 1 5)
          (.seq (.memcpy (.var 1) (.var 4) (.const (.int ⟨64, false⟩ 5)))
            (.seq makeMoveEarlyIte cont)))) (.ret (some (u8 0))) s' := by
  -- replicate the prologue with explicit intermediate states, so local 0 is visible
  let s1 : State := { s with locals := s.locals.upd 4 (posPtr' posBlock) }
  have hset4 : ExS Gen.prog s (.set 4 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hf
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl4s2 : s2.locals 4 = some (posPtr' posBlock) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hf.2.1]
  have hposB : s2.mem posBlock = some B := by
    have hlt : posBlock < n := Fresh.lt hf (by rw [hb]; simp)
    simp [s2, s1, Mem.upd_ne hpos0, Mem.upd_ne (by omega : posBlock ≠ n), hb]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (B.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 4)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (bytes := B.take 5) (hd := EvE.var hl1s2) (hs := EvE.var hl4s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : posBlock < n := Fresh.lt hf (by rw [hb]; simp)
      have hne : ¬ n = posBlock := by omega
      simp [posPtr', hne]
    · simp [readBytes, hposB, hB]
    · simpa [m3] using (writeBytes_ok hnew (by simp [hB] : 0 + (B.take 5).length ≤
          (List.replicate 5 (0 : UInt8)).length))
  let s3 : State := { s2 with mem := m3 }
  have hprologue : ExS Gen.prog s
      (.seq (.set 4 (.var 1)) (.seq (.alloc 1 5)
        (.memcpy (.var 1) (.var 4) (.const (.int ⟨64, false⟩ 5))))) .normal s3 :=
    ExS.seq hset4 (ExS.seq halloc hmemcpy)
  have hl0s3 : s3.locals 0 = some .null := by simpa [s3, s2, s1, Locals.upd] using hl0
  have hite3 : ExS Gen.prog s3 makeMoveEarlyIte (.ret (some (u8 0))) s3 :=
    makeMoveEarlyIte_null hl0s3
  refine ⟨s3, ?_⟩
  exact ExS.seq hset4 (ExS.seq halloc (ExS.seq hmemcpy (ExS.seq_ret hite3)))

/-- The early-reject condition of fid 41 is false when its five component
    tests are false. This is the success-path counterpart of
    `makeMoveEarly_null`. -/
theorem makeMoveEarly_false_of_fields {s : State}
    (h0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false))
    (h1 : EvE Gen.prog s (.bin .ge (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
      (.const (.int ⟨32, true⟩ 81))) (boolVal false))
    (h2 : EvE Gen.prog s (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (boolVal false))
    (h3 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100))
      (.bin .add (some ⟨32, false⟩) (.bin .mul (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647))) (.const (.int ⟨32, false⟩ 2)))
        (.const (.int ⟨32, false⟩ 1)))) (boolVal false))
    (h4 : EvE Gen.prog s (.bin .gt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))) (boolVal false)) :
    EvE Gen.prog s makeMoveEarlyCond (boolVal false) := by
  unfold makeMoveEarlyCond
  have h01 : EvE Gen.prog s (.lor
      (.bin .eq none (.var 0) (.const .null))
      (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
        (.const (.int ⟨32, true⟩ 81)))) (boolVal false) :=
    EvE.lor_false h0 (by simp [truthy, boolVal]) h1 (by simp [truthy, boolVal])
  have h012 : EvE Gen.prog s (.lor
      (.lor (.bin .eq none (.var 0) (.const .null))
        (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
          (.const (.int ⟨32, true⟩ 81))))
      (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (boolVal false) :=
    EvE.lor_false h01 (by simp [truthy, boolVal]) h2 (by simp [truthy, boolVal])
  have h0123 : EvE Gen.prog s (.lor
      (.lor (.lor (.bin .eq none (.var 0) (.const .null))
        (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
          (.const (.int ⟨32, true⟩ 81))))
        (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))))
      (.bin .eq (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 100))
        (.bin .add (some ⟨32, false⟩) (.bin .mul (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647))) (.const (.int ⟨32, false⟩ 2)))
          (.const (.int ⟨32, false⟩ 1))))) (boolVal false) :=
    EvE.lor_false h012 (by simp [truthy, boolVal]) h3 (by simp [truthy, boolVal])
  exact EvE.lor_false h0123 (by simp [truthy, boolVal]) h4 (by simp [truthy, boolVal])

theorem makeMoveEarlyIte_skip {s : State}
    (hcond : EvE Gen.prog s makeMoveEarlyCond (boolVal false)) :
    ExS Gen.prog s makeMoveEarlyIte .normal s := by
  unfold makeMoveEarlyIte
  apply ExS.ite (bc := false) hcond (by simp [truthy, boolVal])
  exact ExS.skip
