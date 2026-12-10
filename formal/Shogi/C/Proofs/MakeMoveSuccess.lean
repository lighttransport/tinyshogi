/-
  R5 fid 41: the successful `shogi_make_move_internal` path (prologue +
  early-ite skip + a supplied `mmTail3` execution), packaged as `FullRel`.
-/
import Shogi.C.Proofs.MakeMoveTail5Branch
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- Canonical entry state of `shogi_make_move_internal`. -/
def mmEntry (posBlock moveBlock : Nat) (M : Mem) : State :=
  ⟨frameLocals Gen.shogi_make_move_internal.params
    [posPtr' posBlock, posPtr' moveBlock, u8 1, u8 1], M, false⟩

/-- State after the prologue: the undo block is `n` (local 1) and holds a copy
    of the move bytes; local 4 keeps the original move pointer. -/
def mmPrologueEnd (posBlock moveBlock n : Nat) (M : Mem) (Bmove : Block) : State :=
  { mmEntry posBlock moveBlock M with
    locals := ((mmEntry posBlock moveBlock M).locals.upd 4 (posPtr' moveBlock)).upd 1
      (posPtr' n),
    mem := (((M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 0)).write n 0
      (Bmove.take 5)) }

/-- State after the tail's `set 5` (side read). -/
def mmTailStart (posBlock moveBlock n : Nat) (M : Mem) (Bmove : Block) (sv : Nat) : State :=
  { mmPrologueEnd posBlock moveBlock n M Bmove with
    locals := (mmPrologueEnd posBlock moveBlock n M Bmove).locals.upd 5 (u32 sv) }

/-- State after the tail's `set 6` (`is_drop`). -/
def mmTailStart2 (posBlock moveBlock n : Nat) (M : Mem) (Bmove : Block) (sv : Nat) : State :=
  { mmTailStart posBlock moveBlock n M Bmove sv with
    locals := (mmTailStart posBlock moveBlock n M Bmove sv).locals.upd 6
      (u8 (if (Bmove.getD 0 0).toNat = 255 then 1 else 0)) }

theorem mmPrologueEnd_locals0 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block} :
    (mmPrologueEnd posBlock moveBlock n M Bmove).locals 0 = some (posPtr' posBlock) := by
  have hidx0 : List.findIdx? (fun x => x == (0 : Nat)) [0, 1, 2, 3] = some 0 := by decide
  simp [mmPrologueEnd, mmEntry, frameLocals, Gen.shogi_make_move_internal, Locals.upd, List.idxOf?, hidx0]

theorem mmPrologueEnd_locals1 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block} :
    (mmPrologueEnd posBlock moveBlock n M Bmove).locals 1 = some (posPtr' n) := by
  simp [mmPrologueEnd, Locals.upd]

theorem mmPrologueEnd_mem {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    (hBlen : 5 ≤ Bmove.length) :
    (mmPrologueEnd posBlock moveBlock n M Bmove).mem n = some (Bmove.take 5) := by
  have hnew : ((M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 0)) n =
      some (List.replicate 5 0) := by simp [Mem.upd_eq]
  show (((M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 0)).write n 0
    (Bmove.take 5)) n = _
  rw [Mem.write_eq hnew]
  have hlen : (Bmove.take 5).length = 5 := by simp [hBlen]
  rw [show (List.replicate 5 (0 : UInt8)).take 0 ++ Bmove.take 5 ++
      (List.replicate 5 (0 : UInt8)).drop (0 + (Bmove.take 5).length) = Bmove.take 5 by
    rw [hlen]; simp]

theorem mmPrologueEnd_ro {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block} :
    (mmPrologueEnd posBlock moveBlock n M Bmove).ro = false := rfl

theorem mmPrologueEnd_mem_pos {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    (hpos0 : posBlock ≠ 0) (hpn : posBlock ≠ n) :
    (mmPrologueEnd posBlock moveBlock n M Bmove).mem posBlock = M posBlock := by
  simp [mmPrologueEnd, mmEntry, Mem.write_ne hpn, Mem.upd_ne hpos0, Mem.upd_ne hpn]

/-- The prologue of `shogi_make_move_internal`, from the canonical entry state
    to `mmPrologueEnd`. -/
theorem exec_mmPrologue_c {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {c : Stmt} {r : Outcome} {sF : State}
    (hmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0) (hpos0 : posBlock ≠ 0)
    (hfresh : Fresh M n) (h64 : n < 2 ^ 64)
    (hcont : ExS Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove) c r sF) :
    ExS Gen.prog (mmEntry posBlock moveBlock M)
      (.seq (.set 4 (.var 1))
        (.seq (.alloc 1 5)
          (.seq (.memcpy (.var 1) (.var 4) (.const (.int ⟨64, false⟩ 5))) c))) r sF := by
  let s0 : State := mmEntry posBlock moveBlock M
  have hl1 : s0.locals 1 = some (posPtr' moveBlock) := by
    have hidx1 : List.findIdx? (fun x => x == (1 : Nat)) [0, 1, 2, 3] = some 1 := by decide
    simp [s0, mmEntry, frameLocals, Gen.shogi_make_move_internal, List.idxOf?, hidx1]
  let s1 : State := { s0 with locals := s0.locals.upd 4 (posPtr' moveBlock) }
  have hset4 : ExS Gen.prog s0 (.set 4 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hfresh1 : Fresh s1.mem n := by simpa [s1, s0, mmEntry] using hfresh
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hfresh1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl4s2 : s2.locals 4 = some (posPtr' moveBlock) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hfresh.2.1]
  have hposB : s2.mem moveBlock = some Bmove := by
    have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
    simp [s2, s1, s0, mmEntry, Mem.upd_ne hmove0, Mem.upd_ne (by omega : moveBlock ≠ n), hmove]
  let m3 : Mem := s2.mem.write n 0 (Bmove.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 4)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (hd := EvE.var hl1s2) (hs := EvE.var hl4s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) (by simp [s2, s1, s0, mmEntry])
    · have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
      have hne : ¬ n = moveBlock := by omega
      simp [posPtr', hne]
    · have hr : readBytes s2.mem moveBlock 0 5 = .ok (Bmove.take 5) := by
        simp [readBytes, hposB, hBlen]
      exact hr
    · have hwfit : 0 + (Bmove.take 5).length ≤ (List.replicate 5 (0 : UInt8)).length := by
        have hm := Nat.min_le_left 5 Bmove.length
        simpa [List.length_take] using hm
      simp [writeBytes, hnew, hwfit, Mem.write, m3]
      exact Nat.min_le_left 5 Bmove.length
  have hstate : ({ s2 with mem := m3 } : State) = mmPrologueEnd posBlock moveBlock n M Bmove := by
    simp [mmPrologueEnd, mmEntry, s0, s1, s2, m3]
  have hmain := ExS.seq hset4 (ExS.seq halloc (ExS.seq hmemcpy hcont))
  simpa [mmPrologueEnd, mmEntry, s0, s1, s2, m3] using hmain

/-- The successful `shogi_make_move_internal` body: prologue, early-ite skip and
    a supplied `mmTail3` execution, packaged as `FullRel`. -/
theorem make_move_success_of_tail {K : Keys} {M : Mem} {posBlock moveBlock n : Nat}
    {Bmove B : Block} {sc : State} {hl b : Nat} {p : Position} {w T : List UInt8}
    {g : Game} {e : Entry} {sv : Nat}
    (hmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0) (hpos0 : posBlock ≠ 0) (hpn : posBlock ≠ n)
    (hfresh : Fresh M n) (h64 : n < 2 ^ 64)
    (hcond : EvE Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove) makeMoveEarlyCond
      (boolVal false))
    (hside : EvE Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 sv))
    (htail : ExS Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove sv) mmTail3
      (.ret (some true8)) (mmT5Final sc posBlock hl b))
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088)
    (hBenc : B = encodeW p w ++ T) (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hmn : p.moveNumber < 2 ^ 32) (hh : Position.zobrist K p < 2 ^ 64)
    (hglen : g.history.length = hl)
    (hlen : readBytes sc.mem posBlock Gen.off_history_length 8 = .ok (encodeLE 8 (hl + 1)))
    (hhist : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history + 8 * j) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos (g.history.get ⟨j, hj1⟩).key))))
    (hmover : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history_mover + j) 1 =
        .ok (encodeLE 1 (moverByte (g.history.get ⟨j, hj1⟩).mover)))
    (hcheck : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history_check + j) 1 =
        .ok (encodeLE 1 (if (g.history.get ⟨j, hj1⟩).check then 1 else 0)))
    (hhist_new : readBytes sc.mem posBlock (Gen.off_history + 8 * hl) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos e.key))))
    (hmover_new : readBytes sc.mem posBlock (Gen.off_history_mover + hl) 1 =
        .ok (encodeLE 1 (moverByte e.mover)))
    (hcheck_new : e.check = (b != 0))
    (hlt : hl < 4096) :
    ∃ sF, ExS Gen.prog (mmEntry posBlock moveBlock M) Gen.shogi_make_move_internal.body
      (.ret (some (u8 1))) sF ∧ FullRel sF.mem posBlock K ⟨p, g.history ++ [e]⟩ := by
  have hearly : ExS Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove) makeMoveEarlyIte
      .normal (mmPrologueEnd posBlock moveBlock n M Bmove) :=
    makeMoveEarlyIte_skip hcond
  have htailall : ExS Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove) mmTail
      (.ret (some true8)) (mmT5Final sc posBlock hl b) :=
    exec_mmTail_all (sv := sv) hside (hl1 := mmPrologueEnd_locals1)
      (hmove := mmPrologueEnd_mem hBlen) (hlen := by rw [List.length_take]; omega)
      (hrest := by simpa [mmTailStart2, mmTailStart] using htail)
  refine ⟨mmT5Final sc posBlock hl b, ?_, ?_⟩
  · rw [mm_body_decomp]
    exact exec_mmPrologue_c hmove hBlen hmove0 hpos0 hfresh h64 (ExS.seq hearly htailall)
  exact fid41_fullRel_of_mmT5Final K hpos hB hBenc hw hwdef hmn hh hglen hlen hhist hmover
    hcheck hhist_new hmover_new hcheck_new hlt

theorem readBytes_congr_block {m m' : Mem} {b o n : Nat} (h : m b = m' b) :
    readBytes m b o n = readBytes m' b o n := by
  simp only [MiniC.readBytes.eq_def, h]

theorem take5_getD1 {Bmove : Block} (hBlen : 5 ≤ Bmove.length) :
    (Bmove.take 5).getD 1 0 = Bmove.getD 1 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, show 1 < 5 by omega, hBlen,
    List.getElem?_eq_getElem (by omega : 1 < Bmove.length)]

theorem makeMoveEarlyIte_skip_prologue {K : Keys} {M : Mem} {posBlock moveBlock n : Nat}
    {Bmove : Block} {p : Position} {w T : List UInt8} {g : Game}
    (hFull : FullRel M posBlock K g) (hfresh : Fresh M n)
    (hmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hBenc : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hto : (Bmove.getD 1 0).toNat < 81)
    (hmn : p.moveNumber + 1 < 2 ^ 32) :
    ExS Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove) makeMoveEarlyIte
      .normal (mmPrologueEnd posBlock moveBlock n M Bmove) := by
  have hpos0 : posBlock ≠ 0 := by
    intro e
    rw [e, hfresh.1] at hBenc
    have h := congrArg List.length (Option.some.inj hBenc)
    rw [List.length_append, encodeW_length p hw] at h
    have h8 : (encodeLE 8 n).length = 8 := by simp [encodeLE]
    omega
  have hpn : posBlock ≠ n := by
    intro e
    rw [e, hfresh.2.2 n (Nat.le_refl n)] at hBenc
    cases hBenc
  have hmem : (mmPrologueEnd posBlock moveBlock n M Bmove).mem posBlock = M posBlock :=
    mmPrologueEnd_mem_pos hpos0 hpn
  have hpos : (mmPrologueEnd posBlock moveBlock n M Bmove).mem posBlock =
      some (encodeW p w ++ T) := by
    rw [hmem]; exact hBenc
  have hrlen : readBytes (mmPrologueEnd posBlock moveBlock n M Bmove).mem posBlock 41080 8 =
      .ok (encodeLE 8 (min g.history.length maxHistory)) := by
    rw [readBytes_congr_block hmem]
    exact hFull.2.2.2.1
  have hbyte : ((Bmove.take 5).getD 1 0).toNat = (Bmove.getD 1 0).toNat := by
    rw [take5_getD1 hBlen]
  exact makeMoveEarlyIte_skip_of_blocks (s := mmPrologueEnd posBlock moveBlock n M Bmove)
    (hl := min g.history.length maxHistory) (to := (Bmove.getD 1 0).toNat)
    hw hwdef mmPrologueEnd_locals0 mmPrologueEnd_locals1 hTlen hpos
    (mmPrologueEnd_mem hBlen) (by rw [List.length_take]; omega) hbyte hto
    hrlen (by rw [maxHistory]; exact Nat.min_le_right _ _) hmn

theorem mmPrologueEnd_posBlock_ne_zero {posBlock n : Nat} {M : Mem}
    {p : Position} {w T : List UInt8} (hfresh : Fresh M n)
    (hBenc : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) :
    posBlock ≠ 0 := by
  intro e
  rw [e, hfresh.1] at hBenc
  have h := congrArg List.length (Option.some.inj hBenc)
  rw [List.length_append, encodeW_length p hw] at h
  have h8 : (encodeLE 8 n).length = 8 := by simp [encodeLE]
  omega

theorem mmPrologueEnd_posBlock_ne_n {posBlock n : Nat} {M : Mem}
    {p : Position} {w T : List UInt8} (hfresh : Fresh M n)
    (hBenc : M posBlock = some (encodeW p w ++ T)) : posBlock ≠ n := by
  intro e
  rw [e, hfresh.2.2 n (Nat.le_refl n)] at hBenc
  cases hBenc

/-- The side load at 96 at the end of the prologue. -/
theorem ev_load_side_prologue {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {p : Position} {w T : List UInt8} (hfresh : Fresh M n)
    (hBenc : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hTlen : (encodeW p w ++ T).length = 41088) :
    EvE Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (.int IntTy.u32 p.side.idx) := by
  have hpos0 := mmPrologueEnd_posBlock_ne_zero hfresh hBenc hw
  have hpn := mmPrologueEnd_posBlock_ne_n hfresh hBenc
  have hpos : (mmPrologueEnd posBlock moveBlock n M Bmove).mem posBlock =
      some (encodeW p w ++ T) := by
    rw [mmPrologueEnd_mem_pos hpos0 hpn]; exact hBenc
  exact ev_load_side mmPrologueEnd_locals0 hpos (by rw [hTlen]; omega)
    (readBytes_side hpos rfl hw)

/-- State after the tail's `set 8` (`next_hash = h ^^^ g`), starting from the
    canonical prologue/tail-start state. -/
def mmPostHash (posBlock moveBlock n : Nat) (M : Mem) (Bmove : Block) (sv h g : Nat) : State :=
  { mmTailStart2 posBlock moveBlock n M Bmove sv with
    locals := (mmTailStart2 posBlock moveBlock n M Bmove sv).locals.upd 8
      (.int IntTy.u64 (h ^^^ g)) }

theorem mmPostHash_locals0 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).locals 0 = some (posPtr' posBlock) := by
  have hidx0 : List.findIdx? (fun x => x == (0 : Nat)) [0, 1, 2, 3] = some 0 := by decide
  simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry, frameLocals,
    Gen.shogi_make_move_internal, Locals.upd, List.idxOf?, hidx0]

theorem mmPostHash_locals1 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).locals 1 = some (posPtr' n) := by
  simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, Locals.upd]

theorem mmPostHash_locals2 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).locals 2 = some (u8 1) := by
  have hidx2 : List.findIdx? (fun x => x == (2 : Nat)) [0, 1, 2, 3] = some 2 := by decide
  simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry, frameLocals,
    Gen.shogi_make_move_internal, Locals.upd, List.idxOf?, hidx2]

theorem mmPostHash_locals3 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).locals 3 = some (u8 1) := by
  have hidx3 : List.findIdx? (fun x => x == (3 : Nat)) [0, 1, 2, 3] = some 3 := by decide
  simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry, frameLocals,
    Gen.shogi_make_move_internal, Locals.upd, List.idxOf?, hidx3]

theorem mmPostHash_locals5 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).locals 5 = some (u32 sv) := by
  simp [mmPostHash, mmTailStart2, mmTailStart, Locals.upd]

theorem mmPostHash_locals6 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).locals 6 =
      some (u8 (if (Bmove.getD 0 0).toNat = 255 then 1 else 0)) := by
  simp [mmPostHash, mmTailStart2, Locals.upd]

theorem mmPostHash_locals8 {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).locals 8 =
      some (.int IntTy.u64 (h ^^^ g)) := by
  simp [mmPostHash, Locals.upd]

theorem mmPostHash_mem {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).mem =
      (mmPrologueEnd posBlock moveBlock n M Bmove).mem := by
  simp [mmPostHash, mmTailStart2, mmTailStart]

theorem mmPostHash_ro {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} :
    (mmPostHash posBlock moveBlock n M Bmove sv h g).ro = false := rfl

/-- The side load at 96 at the post-hash state. -/
theorem mmPostHash_ev_side {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {p : Position} {w T : List UInt8} {h g sv : Nat} (hfresh : Fresh M n)
    (hBenc : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hTlen : (encodeW p w ++ T).length = 41088) :
    EvE Gen.prog (mmPostHash posBlock moveBlock n M Bmove sv h g)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (.int IntTy.u32 p.side.idx) :=
  EvE_load_field_congr (s := mmPrologueEnd posBlock moveBlock n M Bmove)
    (s' := mmPostHash posBlock moveBlock n M Bmove sv h g) (k := 0)
    (by simp [mmPostHash, mmTailStart2, mmTailStart])
    (by simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry, frameLocals,
      Gen.shogi_make_move_internal, Locals.upd, List.idxOf?])
    (ev_load_side_prologue hfresh hBenc hw hTlen)

/-- The move-number load at 100 at the post-hash state. -/
theorem mmPostHash_ev_mn {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {h g sv : Nat} (hfresh : Fresh M n)
    (hBenc : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hTlen : (encodeW p w ++ T).length = 41088) (hmn : p.moveNumber < 2 ^ 32) :
    EvE Gen.prog (mmPostHash posBlock moveBlock n M Bmove sv h g)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (.int IntTy.u32 p.moveNumber) := by
  have hpos0 := mmPrologueEnd_posBlock_ne_zero hfresh hBenc hw
  have hpn := mmPrologueEnd_posBlock_ne_n hfresh hBenc
  have hpos : (mmPrologueEnd posBlock moveBlock n M Bmove).mem posBlock =
      some (encodeW p w ++ T) := by
    rw [mmPrologueEnd_mem_pos hpos0 hpn]; exact hBenc
  exact EvE_load_field_congr (s := mmPrologueEnd posBlock moveBlock n M Bmove)
    (s' := mmPostHash posBlock moveBlock n M Bmove sv h g) (k := 0)
    (by simp [mmPostHash, mmTailStart2, mmTailStart])
    (by simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry, frameLocals,
      Gen.shogi_make_move_internal, Locals.upd, List.idxOf?])
    (ev_moveNumber (K := K) (s := mmPrologueEnd posBlock moveBlock n M Bmove)
      (p := p) (w := w) (T := T) hw hwdef hmn mmPrologueEnd_locals0 hTlen hpos)

theorem fresh_ne_of_some {m : Mem} {n b : Nat} (hfresh : Fresh m n) (h : m b ≠ none) : n ≠ b := by
  rintro rfl
  exact h (hfresh.2.2 n (Nat.le_refl n))

theorem TablesIn.write_at {m : Mem} (h : TablesIn m) {b o : Nat} {bs : List UInt8}
    (hb : b ≠ 8192 ∧ b ≠ 8193 ∧ b ≠ 8194 ∧ b ≠ 8195 ∧ b ≠ 8196) :
    TablesIn (m.write b o bs) := by
  unfold Mem.write
  cases hm : m b with
  | none => simpa [hm] using h
  | some blk =>
    simpa [hm] using TablesIn.upd_not (blk := List.take o blk ++ bs ++ List.drop (o + bs.length) blk) h hb

theorem ZobristIn.write_at {m : Mem} {K : Keys} (h : ZobristIn m K) {b o : Nat} {bs : List UInt8}
    (hb : b ≠ 8197 ∧ b ≠ 8198 ∧ b ≠ 8199) : ZobristIn (m.write b o bs) K := by
  unfold Mem.write
  cases hm : m b with
  | none => simpa [hm] using h
  | some blk =>
    simpa [hm] using ZobristIn.upd_ne (blk := List.take o blk ++ bs ++ List.drop (o + bs.length) blk) h hb

/-- `TablesIn` survives the prologue. -/
theorem mmPostHash_tablesIn {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} (hT : TablesIn M) (hfresh : Fresh M n) :
    TablesIn (mmPostHash posBlock moveBlock n M Bmove sv h g).mem := by
  have hn0 : n ≠ 0 := hfresh.2.1
  have hn8192 : n ≠ 8192 := fresh_ne_of_some hfresh (by rw [hT.g1]; simp)
  have hn8193 : n ≠ 8193 := fresh_ne_of_some hfresh (by rw [hT.g2]; simp)
  have hn8194 : n ≠ 8194 := fresh_ne_of_some hfresh (by rw [hT.g3]; simp)
  have hn8195 : n ≠ 8195 := fresh_ne_of_some hfresh (by rw [hT.g4]; simp)
  have hn8196 : n ≠ 8196 := fresh_ne_of_some hfresh (by rw [hT.g5]; simp)
  have hmem : (mmPostHash posBlock moveBlock n M Bmove sv h g).mem =
      (((M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8))).write n 0
        (Bmove.take 5)) := by
    simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry]
  rw [hmem]
  have h1 : TablesIn (M.upd 0 (encodeLE 8 (n + 1))) := by
    apply TablesIn.upd_not hT
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  have h2 : TablesIn ((M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8))) := by
    apply TablesIn.upd h1
    simp [Mem.upd_ne hn0, hfresh.2.2 n (Nat.le_refl n)]
  apply TablesIn.write_at h2
  exact ⟨hn8192, hn8193, hn8194, hn8195, hn8196⟩

/-- `ZobristIn` survives the prologue. -/
theorem mmPostHash_zobristIn {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {K : Keys} {sv h g : Nat} (hZ : ZobristIn M K) (hfresh : Fresh M n) :
    ZobristIn (mmPostHash posBlock moveBlock n M Bmove sv h g).mem K := by
  have hn0 : n ≠ 0 := hfresh.2.1
  have hn8197 : n ≠ 8197 := fresh_ne_of_some hfresh (by rcases hZ.2.2.2.1 with ⟨B, hB, _⟩; rw [hB]; simp)
  have hn8198 : n ≠ 8198 := fresh_ne_of_some hfresh (by rcases hZ.2.2.2.2.1 with ⟨B, hB, _⟩; rw [hB]; simp)
  have hn8199 : n ≠ 8199 := fresh_ne_of_some hfresh (by rcases hZ.2.2.2.2.2.1 with ⟨B, hB, _⟩; rw [hB]; simp)
  have hmem : (mmPostHash posBlock moveBlock n M Bmove sv h g).mem =
      (((M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8))).write n 0
        (Bmove.take 5)) := by
    simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry]
  rw [hmem]
  have h1 : ZobristIn (M.upd 0 (encodeLE 8 (n + 1))) K := ZobristIn.upd0 hZ _
  have h2 : ZobristIn ((M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8))) K := by
    apply ZobristIn.upd_ne h1 _
    exact ⟨hn8197, hn8198, hn8199⟩
  exact ZobristIn.write_at h2 ⟨hn8197, hn8198, hn8199⟩

/-- The allocator at the post-hash state hands out `n + 1` (the prologue
    consumed `n`). -/
theorem mmPostHash_allocAt {posBlock moveBlock n : Nat} {M : Mem} {Bmove : Block}
    {sv h g : Nat} (hfresh : Fresh M n) (h64n : n + 1 < 2 ^ 64) :
    AllocAt (mmPostHash posBlock moveBlock n M Bmove sv h g).mem (n + 1) := by
  have hn0 : n ≠ 0 := hfresh.2.1
  have hmem : (mmPostHash posBlock moveBlock n M Bmove sv h g).mem =
      (((M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8))).write n 0
        (Bmove.take 5)) := by
    simp [mmPostHash, mmTailStart2, mmTailStart, mmPrologueEnd, mmEntry]
  have hn1 : n + 1 ≠ 0 := by omega
  have hfree1 : M (n + 1) = none := hfresh.2.2 (n + 1) (by omega)
  refine ⟨?_, hn1, h64n, ?_⟩
  · rw [hmem]
    rw [Mem.write_ne (x := 0) (Ne.symm hn0)]
    simp [Mem.upd_ne (by omega : 0 ≠ n), Mem.upd_eq]
  · rw [hmem]
    rw [Mem.write_ne (x := n + 1) (by omega)]
    simp [Mem.upd_ne (by omega : n + 1 ≠ 0), Mem.upd_ne (by omega : n + 1 ≠ n), hfree1]

/-- Reads outside the three history-prefix stores are unchanged. -/
theorem readBytes_mmT5HistPre_disjoint {s : State} {posBlock hl cidx : Nat}
    {hashBytes B : Block} {o n : Nat}
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096)
    (h1 : o + n ≤ 41080 ∨ 41088 ≤ o)
    (h2 : o + n ≤ 120 + hl * 8 ∨ 120 + hl * 8 + 8 ≤ o)
    (h3 : o + n ≤ 32888 + hl ∨ 32888 + hl + 1 ≤ o) :
    readBytes (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock o n =
      readBytes s.mem posBlock o n := by
  have hlen8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
  have hlenm : (encodeLE (IntTy.u8).bytes cidx).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have h1' : o + n ≤ 41080 ∨ 41080 + (encodeLE 8 (hl + 1)).length ≤ o := by
    rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hlen8]; exact h)
  have h2' : o + n ≤ 120 + hl * 8 ∨ 120 + hl * 8 + hashBytes.length ≤ o := by
    rcases h2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hhlen]; exact h)
  have h3' : o + n ≤ 32888 + hl ∨ 32888 + hl + (encodeLE (IntTy.u8).bytes cidx).length ≤ o := by
    rcases h3 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hlenm]; exact h)
  let B1 : Block := B.take 41080 ++ encodeLE 8 (hl + 1) ++
    B.drop (41080 + (encodeLE 8 (hl + 1)).length)
  let B2 : Block := B1.take (120 + hl * 8) ++ hashBytes ++
    B1.drop (120 + hl * 8 + hashBytes.length)
  have hb1 : (mmT5HistLenState s posBlock hl).mem posBlock = some B1 := by
    show (s.mem.write posBlock 41080 (encodeLE 8 (hl + 1))) posBlock = some B1
    rw [write_some2 posBlock 41080 (encodeLE 8 (hl + 1)) hpos]
  have hlenB1 : B1.length = B.length := by
    rw [show B1 = B.take 41080 ++ encodeLE 8 (hl + 1) ++
      B.drop (41080 + (encodeLE 8 (hl + 1)).length) from rfl]
    exact hlen2 (by simp [encodeLE, IntTy.bytes, IntTy.u64]; omega)
  have hfit2 : 120 + hl * 8 + hashBytes.length ≤ B1.length := by rw [hlenB1]; omega
  have hb2 : ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes)
      posBlock = some B2 := by
    rw [write_some2 posBlock (120 + hl * 8) hashBytes hb1]
  have hlenB2 : B2.length = B1.length := by
    rw [show B2 = B1.take (120 + hl * 8) ++ hashBytes ++
      B1.drop (120 + hl * 8 + hashBytes.length) from rfl]
    exact hlen2 hfit2
  have hfit3 : 32888 + hl + (encodeLE (IntTy.u8).bytes cidx).length ≤ B2.length := by
    rw [hlenm, hlenB2, hlenB1]; omega
  have step3 : readBytes (((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8)
        hashBytes).write posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx)) posBlock o n
      = readBytes ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8)
        hashBytes) posBlock o n :=
    readBytes_write_disjoint (hb := hb2) hfit3 h3'
  have step2 : readBytes ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8)
        hashBytes) posBlock o n = readBytes (mmT5HistLenState s posBlock hl).mem posBlock o n :=
    readBytes_write_disjoint (hb := hb1) hfit2 h2'
  have step1 : readBytes (mmT5HistLenState s posBlock hl).mem posBlock o n
      = readBytes s.mem posBlock o n :=
    readBytes_write_disjoint (hb := hpos) (by simp [encodeLE, IntTy.bytes, IntTy.u64]; omega) h1'
  show readBytes (((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8)
        hashBytes).write posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx)) posBlock o n
      = readBytes s.mem posBlock o n
  rw [step3, step2, step1]

/-- Old history entries read the same before and after the counters + history
    stores, because all those writes are below 114 or above the entry. -/
theorem readBytes_mmT5HistPre_old {s : State} {posBlock dst cidx hl side mn nh qc tc : Nat}
    {p q : Position} {w w' T hashBytes : List UInt8} {o n : Nat}
    (hposS : s.mem posBlock = some (encodeW p w ++ T))
    (hposFS : (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock =
      some (encodeW q w' ++ T))
    (hw : w.length = 12) (hw' : w'.length = 12)
    (hTlen : 114 + T.length = 41088)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096)
    (ho : 114 ≤ o) (h1 : o + n ≤ 41080)
    (h2 : o + n ≤ 120 + hl * 8 ∨ 120 + hl * 8 + 8 ≤ o)
    (h3 : o + n ≤ 32888 + hl ∨ 32888 + hl + 1 ≤ o) :
    readBytes (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx
        hashBytes).mem posBlock o n = readBytes s.mem posBlock o n := by
  have hBlenFS : 41088 ≤ (encodeW q w' ++ T).length := by
    rw [List.length_append, encodeW_length q hw']; omega
  have hsc : readBytes (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl
        cidx hashBytes).mem posBlock o n
      = readBytes (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock o n :=
    readBytes_mmT5HistPre_disjoint (B := encodeW q w' ++ T) hposFS hBlenFS hhlen hlt
      (Or.inl h1) h2 h3
  have hFS : readBytes (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock o n
      = readBytes s.mem posBlock o n := by
    rw [readBytes_encodeW_above hposFS hw' ho (by rw [hTlen]; omega),
      readBytes_encodeW_above hposS hw ho (by rw [hTlen]; omega)]
  rw [hsc, hFS]

theorem readBytes_write_self {m : Mem} {b o : Nat} {blk bs : Block}
    (hb : m b = some blk) (hfit : o + bs.length ≤ blk.length) :
    readBytes (m.write b o bs) b o bs.length = .ok bs := by
  have h := readBytes_write_window (m := m) (b := b) (o := o) (bs := bs) (blk := blk)
    (o' := o) (k := bs.length) hb hfit ⟨by omega, by omega⟩
  simpa using h

theorem readBytes_mmT5HistPre_histlen {s : State} {posBlock hl cidx : Nat} {B hashBytes : Block}
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096) :
    readBytes (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock 41080 8 =
      .ok (encodeLE 8 (hl + 1)) := by
  have hlen8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
  have hlenm : (encodeLE (IntTy.u8).bytes cidx).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  let B1 : Block := B.take 41080 ++ encodeLE 8 (hl + 1) ++
    B.drop (41080 + (encodeLE 8 (hl + 1)).length)
  let B2 : Block := B1.take (120 + hl * 8) ++ hashBytes ++
    B1.drop (120 + hl * 8 + hashBytes.length)
  have hb1 : (mmT5HistLenState s posBlock hl).mem posBlock = some B1 := by
    show (s.mem.write posBlock 41080 (encodeLE 8 (hl + 1))) posBlock = some B1
    rw [write_some2 posBlock 41080 (encodeLE 8 (hl + 1)) hpos]
  have hlenB1 : B1.length = B.length := by
    rw [show B1 = B.take 41080 ++ encodeLE 8 (hl + 1) ++
      B.drop (41080 + (encodeLE 8 (hl + 1)).length) from rfl]
    exact hlen2 (by simp [encodeLE, IntTy.bytes, IntTy.u64]; omega)
  have hfit2 : 120 + hl * 8 + hashBytes.length ≤ B1.length := by rw [hlenB1]; omega
  have hb2 : ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes)
      posBlock = some B2 := by
    rw [write_some2 posBlock (120 + hl * 8) hashBytes hb1]
  have hlenB2 : B2.length = B1.length := by
    rw [show B2 = B1.take (120 + hl * 8) ++ hashBytes ++
      B1.drop (120 + hl * 8 + hashBytes.length) from rfl]
    exact hlen2 hfit2
  have hfit3 : 32888 + hl + 1 ≤ B2.length := by rw [hlenB2, hlenB1]; omega
  -- peel the mover write, then the hash write, then read the histlen store
  rw [show (mmT5HistPre s posBlock hl cidx hashBytes).mem =
    ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes).write
      posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx) from rfl]
  rw [readBytes_write_disjoint (hb := hb2) hfit3 (Or.inr (by omega))]
  rw [readBytes_write_disjoint (hb := hb1) hfit2 (Or.inr (by omega))]
  exact readBytes_write_self hpos (by simp [encodeLE, IntTy.bytes, IntTy.u64]; omega)

theorem readBytes_mmT5HistPre_hash_new {s : State} {posBlock hl cidx : Nat} {B hashBytes : Block}
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096) :
    readBytes (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock (120 + hl * 8) 8 =
      .ok hashBytes := by
  have hlen8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
  have hlenm : (encodeLE (IntTy.u8).bytes cidx).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  let B1 : Block := B.take 41080 ++ encodeLE 8 (hl + 1) ++
    B.drop (41080 + (encodeLE 8 (hl + 1)).length)
  let B2 : Block := B1.take (120 + hl * 8) ++ hashBytes ++
    B1.drop (120 + hl * 8 + hashBytes.length)
  have hb1 : (mmT5HistLenState s posBlock hl).mem posBlock = some B1 := by
    show (s.mem.write posBlock 41080 (encodeLE 8 (hl + 1))) posBlock = some B1
    rw [write_some2 posBlock 41080 (encodeLE 8 (hl + 1)) hpos]
  have hlenB1 : B1.length = B.length := by
    rw [show B1 = B.take 41080 ++ encodeLE 8 (hl + 1) ++
      B.drop (41080 + (encodeLE 8 (hl + 1)).length) from rfl]
    exact hlen2 (by simp [encodeLE, IntTy.bytes, IntTy.u64]; omega)
  have hfit2 : 120 + hl * 8 + hashBytes.length ≤ B1.length := by rw [hlenB1]; omega
  have hb2 : ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes)
      posBlock = some B2 := by
    rw [write_some2 posBlock (120 + hl * 8) hashBytes hb1]
  have hlenB2 : B2.length = B1.length := by
    rw [show B2 = B1.take (120 + hl * 8) ++ hashBytes ++
      B1.drop (120 + hl * 8 + hashBytes.length) from rfl]
    exact hlen2 hfit2
  have hfit3 : 32888 + hl + 1 ≤ B2.length := by rw [hlenB2, hlenB1]; omega
  rw [show (mmT5HistPre s posBlock hl cidx hashBytes).mem =
    ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes).write
      posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx) from rfl]
  rw [readBytes_write_disjoint (hb := hb2) hfit3 (Or.inl (by omega))]
  simpa [hhlen] using readBytes_write_self hb1 hfit2

theorem readBytes_mmT5HistPre_mover_new {s : State} {posBlock hl cidx : Nat} {B hashBytes : Block}
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096) :
    readBytes (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock (32888 + hl) 1 =
      .ok (encodeLE (IntTy.u8).bytes cidx) := by
  have hlen8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
  have hlenm : (encodeLE (IntTy.u8).bytes cidx).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  let B1 : Block := B.take 41080 ++ encodeLE 8 (hl + 1) ++
    B.drop (41080 + (encodeLE 8 (hl + 1)).length)
  let B2 : Block := B1.take (120 + hl * 8) ++ hashBytes ++
    B1.drop (120 + hl * 8 + hashBytes.length)
  have hb1 : (mmT5HistLenState s posBlock hl).mem posBlock = some B1 := by
    show (s.mem.write posBlock 41080 (encodeLE 8 (hl + 1))) posBlock = some B1
    rw [write_some2 posBlock 41080 (encodeLE 8 (hl + 1)) hpos]
  have hlenB1 : B1.length = B.length := by
    rw [show B1 = B.take 41080 ++ encodeLE 8 (hl + 1) ++
      B.drop (41080 + (encodeLE 8 (hl + 1)).length) from rfl]
    exact hlen2 (by simp [encodeLE, IntTy.bytes, IntTy.u64]; omega)
  have hfit2 : 120 + hl * 8 + hashBytes.length ≤ B1.length := by rw [hlenB1]; omega
  have hb2 : ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes)
      posBlock = some B2 := by
    rw [write_some2 posBlock (120 + hl * 8) hashBytes hb1]
  have hlenB2 : B2.length = B1.length := by
    rw [show B2 = B1.take (120 + hl * 8) ++ hashBytes ++
      B1.drop (120 + hl * 8 + hashBytes.length) from rfl]
    exact hlen2 hfit2
  have hfit3 : 32888 + hl + (encodeLE (IntTy.u8).bytes cidx).length ≤ B2.length := by
    rw [hlenm, hlenB2, hlenB1]; omega
  rw [show (mmT5HistPre s posBlock hl cidx hashBytes).mem =
    ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes).write
      posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx) from rfl]
  exact readBytes_write_self hb2 hfit3

/-- Old history entries read the same at `sc` as in the input `FullRel` memory. -/
theorem readBytes_mmT5HistPre_old_of {s : State} {M : Mem} {posBlock dst cidx hl side mn nh qc tc : Nat}
    {p q : Position} {w w' T hashBytes : List UInt8} {o n : Nat}
    (hposS : s.mem posBlock = some (encodeW p w ++ T))
    (hposM : M posBlock = some (encodeW p w ++ T))
    (hposFS : (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock =
      some (encodeW q w' ++ T))
    (hw : w.length = 12) (hw' : w'.length = 12)
    (hTlen : 114 + T.length = 41088)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096)
    (ho : 114 ≤ o) (h1 : o + n ≤ 41080)
    (h2 : o + n ≤ 120 + hl * 8 ∨ 120 + hl * 8 + 8 ≤ o)
    (h3 : o + n ≤ 32888 + hl ∨ 32888 + hl + 1 ≤ o) :
    readBytes (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx
        hashBytes).mem posBlock o n = readBytes M posBlock o n := by
  rw [readBytes_mmT5HistPre_old hposS hposFS hw hw' hTlen hhlen hlt ho h1 h2 h3]
  rw [readBytes_encodeW_above hposS hw ho (by omega),
    readBytes_encodeW_above hposM hw ho (by omega)]

/-- Destruct a successful `Game.play`. -/
theorem game_play_some {g g' : Game} {m : Move} (h : g.play m = some g') :
    g.pos.moveNumber < Sfen.uintMax ∧ m ∈ g.pos.legalMoves ∧
    g' = ⟨g.pos.play m, if g.history.length < maxHistory then
      g.history ++ [⟨(g.pos.play m).key, some g.pos.side,
        (g.pos.play m).inCheck (g.pos.play m).side⟩] else g.history⟩ := by
  unfold Game.play at h
  split at h
  · cases h
  · rename_i hcond
    have hcf : (decide (g.pos.moveNumber ≥ Sfen.uintMax) ||
        !g.pos.legalMoves.contains m) = false := by
      cases hb : (decide (g.pos.moveNumber ≥ Sfen.uintMax) || !g.pos.legalMoves.contains m)
      · rfl
      · exact absurd hb hcond
    rw [Bool.or_eq_false_iff] at hcf
    have hmn : g.pos.moveNumber < Sfen.uintMax := by
      have h1 : ¬ decide (g.pos.moveNumber ≥ Sfen.uintMax) = true := by
        rw [hcf.1]; simp
      rw [decide_eq_false_iff_not] at hcf
      omega
    have hmem : m ∈ g.pos.legalMoves := by
      have h2 : g.pos.legalMoves.contains m = true := by
        have : (!g.pos.legalMoves.contains m) = false := hcf.2
        simpa using this
      simpa using h2
    exact ⟨hmn, hmem, (Option.some.inj h).symm⟩

end Shogi.C.Proofs
