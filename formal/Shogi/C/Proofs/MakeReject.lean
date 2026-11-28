import Shogi.C.Proofs.MakeMoveTail
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

/-
  R5: a rejecting `shogi_make_move_internal` (fid 41) preserves `FullRel`.
  The prologue only touches the allocator and a fresh undo block; the
  early `ret` leaves the live position block intact. Axiom-clean.
-/
theorem make_move_reject_preserves_FullRel {K : Keys} {M : Mem} {p : Position}
    {g : Game} {posBlock moveBlock n : Nat} {Bmove : List UInt8}
    (hFull : FullRel M posBlock K g)
    (hgpos : g.pos = p)
    (hmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0) (hpos0 : posBlock ≠ 0) (hposn : posBlock ≠ n)
    (hfresh : Fresh M n) (h64 : n < 2 ^ 64)
    (hcond : ∀ (L : Locals) (m : Mem), L 0 = some (posPtr' posBlock) →
      L 1 = some (posPtr' n) → m posBlock = M posBlock → m n = some (Bmove.take 5) →
      EvE Gen.prog ⟨L, m, false⟩ makeMoveEarlyCond (boolVal true)) :
    ∃ sF, ExS Gen.prog
      ⟨frameLocals Gen.shogi_make_move_internal.params
        [posPtr' posBlock, posPtr' moveBlock, u8 1, u8 1], M, false⟩
      Gen.shogi_make_move_internal.body (.ret (some (u8 0))) sF ∧
      FullRel sF.mem posBlock K g := by
  let s0 : State := ⟨frameLocals Gen.shogi_make_move_internal.params
    [posPtr' posBlock, posPtr' moveBlock, u8 1, u8 1], M, false⟩
  have hidx0 : List.findIdx? (fun x => x == (0 : Nat)) [0, 1, 2, 3] = some 0 := by decide
  have hidx1 : List.findIdx? (fun x => x == (1 : Nat)) [0, 1, 2, 3] = some 1 := by decide
  have hl0 : s0.locals 0 = some (posPtr' posBlock) := by
    simp [s0, frameLocals, Gen.shogi_make_move_internal, List.idxOf?, hidx0]
  have hl1 : s0.locals 1 = some (posPtr' moveBlock) := by
    simp [s0, frameLocals, Gen.shogi_make_move_internal, List.idxOf?, hidx1]
  have hfresh0 : Fresh s0.mem n := by simpa [s0] using hfresh
  let s1 : State := { s0 with locals := s0.locals.upd 4 (posPtr' moveBlock) }
  have hset4 : ExS Gen.prog s0 (.set 4 (.var 1)) .normal s1 := ExS.set (p := Gen.prog) (i := 4) (EvE.var hl1)
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hfresh0 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl4s2 : s2.locals 4 = some (posPtr' moveBlock) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by simp [s2, Mem.upd_eq]
  have hmvB : s2.mem moveBlock = some Bmove := by
    have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
    have hs0move : s0.mem moveBlock = some Bmove := by simpa [s0] using hmove
    change (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)) moveBlock = some Bmove
    rw [Mem.upd]
    rw [if_neg (by omega : ¬ moveBlock = n)]
    change (if moveBlock = 0 then some (encodeLE 8 (n + 1)) else s0.mem moveBlock) = some Bmove
    rw [if_neg hmove0]
    exact hs0move
  let s3 : State := { s2 with mem := s2.mem.write n 0 (Bmove.take 5) }
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 4)
      (.const (.int ⟨64, false⟩ 5))) .normal s3 := by
    apply ExS.memcpy (bytes := Bmove.take 5) (hd := EvE.var hl1s2) (hs := EvE.var hl4s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) rfl
    · have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
      have hne : ¬ n = moveBlock := by omega
      simp [posPtr', hne]
    · simp [readBytes, hmvB, hBlen]
    · simpa [s3] using (writeBytes_ok hnew (by simp [hBlen] : 0 + (Bmove.take 5).length ≤
          (List.replicate 5 (0 : UInt8)).length))
  have hcond3 : EvE Gen.prog s3 makeMoveEarlyCond (boolVal true) := by
    apply hcond s3.locals s3.mem
    · simpa [s3, s2, s1, Locals.upd] using hl0
    · simpa [s3, Locals.upd] using hl1s2
    · change ((s0.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8))).write n 0 (Bmove.take 5) posBlock = M posBlock
      rw [MiniC.Mem.write_ne hposn]
      simpa [s0] using (show (M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)) posBlock = M posBlock by
        simp [Mem.upd_ne hpos0, Mem.upd_ne hposn])
    · have hbs5 : (Bmove.take 5).length = 5 := by simp [hBlen]
      change (s2.mem.write n 0 (Bmove.take 5)) n = some (Bmove.take 5)
      rw [show (s2.mem.write n 0 (Bmove.take 5)) n =
        (List.take 0 (List.replicate 5 (0 : UInt8)) ++ Bmove.take 5 ++
          List.drop (0 + (Bmove.take 5).length) (List.replicate 5 (0 : UInt8))) by
        simpa [hbs5] using write_some2 n 0 (Bmove.take 5) hnew]
      simp [hbs5]
  have hite : ExS Gen.prog s3 (.ite makeMoveEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s3 := by
    apply ExS.ite (bc := true) hcond3 (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s3, ?_, ?_⟩
  · change ExS Gen.prog s0 Gen.shogi_make_move_internal.body (.ret (some (u8 0))) s3
    dsimp [Gen.shogi_make_move_internal]
    exact ExS.seq hset4 (ExS.seq halloc (ExS.seq hmemcpy (ExS.seq_ret hite)))
  · rcases hFull with ⟨hmn, hh, ⟨T, hT⟩, hlen, hhist, hmover, hcheck⟩
    have hblockEq : s3.mem posBlock = M posBlock := by
      change ((s0.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8))).write n 0 (Bmove.take 5) posBlock = M posBlock
      rw [MiniC.Mem.write_ne hposn]
      simpa [s0] using (show (M.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)) posBlock = M posBlock by
        simp [Mem.upd_ne hpos0, Mem.upd_ne hposn])
    refine FullRel.of_parts hmn hh ⟨T, ?_⟩ ?_ ?_ ?_ ?_
    · rw [hblockEq]; exact hT
    · simpa [readBytes, hblockEq] using hlen
    · intro j hj1 hj2
      simpa [readBytes, hblockEq] using hhist j hj1 hj2
    · intro j hj1 hj2
      simpa [readBytes, hblockEq] using hmover j hj1 hj2
    · intro j hj1 hj2
      simpa [readBytes, hblockEq] using hcheck j hj1 hj2

/-- If a successful `shogi_make_move_internal` execution leaves the live block
    and history fields of the played game, the result is `FullRel`. -/
theorem fid41_fullRel_of_final_facts (K : Keys) {M : Mem} {b : Nat} {g : Game} {sF : State}
    (hpos : g.pos.moveNumber < 2 ^ 32)
    (hh : Position.zobrist K g.pos < 2 ^ 64)
    (hblock : ∃ T, sF.mem b = some (encodeW g.pos
      (encodeLE 4 g.pos.moveNumber ++ encodeLE 8 (Position.zobrist K g.pos)) ++ T))
    (hlen : readBytes sF.mem b Gen.off_history_length 8 =
      .ok (encodeLE 8 (min g.history.length maxHistory)))
    (hhist : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sF.mem b (Gen.off_history + 8 * j) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos (g.history.get ⟨j, hj1⟩).key))))
    (hmv : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sF.mem b (Gen.off_history_mover + j) 1 =
        .ok (encodeLE 1 (moverByte (g.history.get ⟨j, hj1⟩).mover)))
    (hck : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sF.mem b (Gen.off_history_check + j) 1 =
        .ok (encodeLE 1 (if (g.history.get ⟨j, hj1⟩).check then 1 else 0))) :
    FullRel sF.mem b K g :=
  FullRel.of_parts hpos hh hblock hlen hhist hmv hck
