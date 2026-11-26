/-
  R5 (fid 41), part 1: the prologue of `shogi_make_move_internal`.
  The move record is copied from the position block into a freshly
  allocated five-byte block. Axiom-clean.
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
      s'.mem n = some (B.take 5) ∧ s'.ro = false := by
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
  refine ⟨{ s2 with mem := m3 }, ?_, ?_, hro2⟩
  · exact ExS.seq hset4 (ExS.seq halloc hmemcpy)
  · change m3 n = some (B.take 5)
    have hlenbs : (B.take 5).length = 5 := by simp [hB]
    rw [show m3 n = (List.replicate 5 (0 : UInt8)).take 0 ++ B.take 5 ++
        (List.replicate 5 (0 : UInt8)).drop (0 + (B.take 5).length) by
      simpa [m3, hlenbs] using write_some2 n 0 (B.take 5) hnew]
    simp [hlenbs]
