/-
  R5 fid 41: ground facts for the capture path of the normal (non-drop)
  branch of `shogi_make_move_internal`: a real piece of the opposite colour
  is taken, so `bNormal9` runs its legality checks, and `bNormal11`/`bNormal12`
  maintain the board/hand Zobrist keys and the hand count.
-/
import Shogi.C.Proofs.MakeMoveBodyNormal
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-! ## Small cast / arithmetic helpers -/

/-- A non-negative Nat written as an `i32` is the corresponding `.int`. -/
theorem i32_natCast_of_lt {n : Nat} (h : n < 2 ^ 31) :
    i32 (n : Int) = .int IntTy.i32 n := by
  unfold i32
  simp only [IntTy.wrap, IntTy.i32, IntTy.modulus]
  have h0 : (0 : Int) ≤ (n : Int) := by omega
  have h1 : (n : Int) < ↑(2 ^ 32) := by omega
  have hgoal : (↑n : Int) % ↑(2 ^ 32) = ↑n := Int.emod_eq_of_lt h0 h1
  exact (congrArg (fun z => Val.int IntTy.i32 z.toNat) hgoal).trans
    (congrArg (Val.int IntTy.i32) (Int.toNat_natCast n))

theorem color_idx_lt (c : Color) : c.idx < 2 := by cases c <;> decide

theorem color_idx_opp (c : Color) : c.opp.idx = c.idx ^^^ 1 := by cases c <;> rfl

/-- `u32 n` cast to `u32` is itself (for an in-range `n`). -/
theorem cast_u32_u32 {n : Nat} (h : n < 2 ^ 32) :
    evalCast IntTy.u32 (.int IntTy.u32 n) = .ok (.int IntTy.u32 n) := by
  simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt h]

/-- `u32 n` cast to `i32` is `.int i32 n` (for an in-range `n`). -/
theorem cast_i32_u32 {n : Nat} (h : n < 2 ^ 32) :
    evalCast IntTy.i32 (.int IntTy.u32 n) = .ok (.int IntTy.i32 n) := by
  simp [evalCast, IntTy.i32, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt h]

/-- `u8 n` cast to `i32` is `.int i32 n`. -/
theorem cast_i32_u8 {n : Nat} (h : n < 2 ^ 32) :
    evalCast IntTy.i32 (.int IntTy.u8 n) = .ok (.int IntTy.i32 n) := by
  simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus, Nat.mod_eq_of_lt h]

/-- An `i32` constant in range cast to `u32` is itself. -/
theorem cast_u32_i32 {n : Nat} (hn : ¬ (2147483648 ≤ n)) :
    evalCast IntTy.u32 (.int IntTy.i32 n) = .ok (.int IntTy.u32 n) := by
  have h0 : (0 : Int) ≤ (n : Int) := by omega
  have h1 : (n : Int) < (4294967296 : Int) := by omega
  have hmod : (n : Int) % (4294967296 : Int) = (n : Int) := Int.emod_eq_of_lt h0 h1
  simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    if_neg hn, hmod]

/-! ## `bNormal9` (capture legality) -/

theorem truthy_i32_zero : truthy (.int IntTy.i32 0) = .ok false := rfl

theorem truthy_i32_one : truthy (.int IntTy.i32 1) = .ok true := rfl

/-- A piece type whose code is 8 is the king. -/
theorem eq_king_of_code {t : PieceType} (h : t.code = 8) : t = .king := by
  cases t <;> simp [PieceType.code] at h ⊢

/-- State after the `bNormal9` capture path, `shogi_piece_type(captured)`. -/
def bNormal9S1 (s : State) (q : Piece) : State :=
  { s with locals := s.locals.upd 29 (u32 q.type.code) }

/-- State after `moving_type = captured_type` (local 28). -/
def bNormal9S2 (s : State) (q : Piece) : State :=
  { bNormal9S1 s q with
    locals := (bNormal9S1 s q).locals.upd 28 (u32 q.type.code) }

/-- State after the captured-type checks: the opposite-colour piece agrees and
    the type is not the king. -/
def bNormal9S3 (s : State) (q : Piece) : State :=
  { bNormal9S2 s q with
    locals := ((bNormal9S2 s q).locals.upd 30 (u8 q.code)).upd 31 (boolVal false) }

/-- State after `captured_type = shogi_unpromoted_type(captured_type)`. -/
def bNormal9S4 (s : State) (q : Piece) (_i : Fin 7) : State :=
  { bNormal9S3 s q with locals := (bNormal9S3 s q).locals.upd 32 (u32 q.type.unpromote.code) }

/-- Final state of the `bNormal9` capture path (`captured_hand` in 27). -/
def bNormal9S5 (s : State) (q : Piece) (i : Fin 7) : State :=
  { bNormal9S4 s q i with
    locals := ((bNormal9S4 s q i).locals.upd 33 (i32 (i.val : Int))).upd 27 (i32 (i.val : Int)) }

/-- The `bNormal9` capture path executes on the success side: the captured
    piece is real, of the opposite colour, not a king, and its unpromoted
    family has a hand slot whose count is below 18. -/
theorem exec_bNormal9_capture {s : State} {q : Piece} {c : Color} {i : Fin 7} {v : Nat}
    (h26 : s.locals 26 = some (u8 q.code))
    (h5 : s.locals 5 = some (u32 c.idx))
    (hcol : q.color = c.opp)
    (hhand : q.type.unpromote.handIndex = some i)
    (hking : q.type ≠ .king)
    (hbyte : EvE Gen.prog (bNormal9S5 s q i)
      (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))
      (.int IntTy.u8 v))
    (hv18 : v < 18) :
    ExS Gen.prog s bNormal9 .normal (bNormal9S5 s q i) := by
  have hq0 : q.code ≠ 0 := Nat.ne_of_gt (piece_code_pos q)
  have hcode256 : q.code < 256 := piece_code_lt q
  have hcode14 : q.type.code ≤ 14 := piece_type_code_le q
  have hcode32 : q.type.code < 2 ^ 32 := by omega
  have hk8 : q.type.code ≠ 8 := fun h => hking (eq_king_of_code h)
  -- condition on local 26
  have hcast26 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 26)) (.int IntTy.i32 q.code) :=
    EvE.cast (EvE.var h26) (cast_i32_u8 (by have := piece_code_lt q; omega))
  have hcond : EvE Gen.prog s bNormal9Cond (boolVal true) := by
    unfold bNormal9Cond
    apply EvE.bin hcast26 (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ q.code) by omega]
    exact_mod_cast hq0
  -- step 1: shogi_piece_type(captured)
  have hcall29 : ExS Gen.prog s (.call (some 29) 2 [(.var 26)]) .normal
      { s with locals := s.locals.upd 29 (u32 q.type.code) } :=
    callS (fn := Gen.shogi_piece_type) rfl pureS_type (by simp [Gen.shogi_piece_type])
      (run_type q) (EvArgs.cons (EvE.var h26) EvArgs.nil)
  have h29 : (bNormal9S1 s q).locals 29 = some (u32 q.type.code) := by
    simp [bNormal9S1, Locals.upd]
  have e1 : ExS Gen.prog s (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29)))
      .normal (bNormal9S2 s q) :=
    ExS.seq hcall29 (ExS.set (EvE.var h29))
  -- condition 1: captured_type > DRAGON is false
  have h28S2 : (bNormal9S2 s q).locals 28 = some (u32 q.type.code) := by
    simp [bNormal9S2, bNormal9S1, Locals.upd]
  have hcast28 : EvE Gen.prog (bNormal9S2 s q) (.cast ⟨32, false⟩ (.var 28))
      (u32 q.type.code) :=
    EvE.cast (EvE.var h28S2) (cast_u32_u32 hcode32)
  have hcast14 : EvE Gen.prog (bNormal9S2 s q)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))) (u32 14) :=
    EvE.cast (EvE.const _) (cast_u32_i32 (by decide))
  have hcond1 : EvE Gen.prog (bNormal9S2 s q)
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (boolVal false) := by
    apply EvE.bin hcast28 hcast14
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal,
      show ¬ (q.type.code > 14) by omega]
  -- else branch: shogi_piece(color ^ 1, captured_type)
  have h5S2 : (bNormal9S2 s q).locals 5 = some (u32 c.idx) := by
    simp [bNormal9S2, bNormal9S1, Locals.upd]; exact h5
  have hcast5 : EvE Gen.prog (bNormal9S2 s q) (.cast ⟨32, false⟩ (.var 5))
      (u32 c.idx) :=
    EvE.cast (EvE.var h5S2) (cast_u32_u32 (by have := color_idx_lt c; omega))
  have hone : EvE Gen.prog (bNormal9S2 s q)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))) (u32 1) :=
    EvE.cast (EvE.const _) (cast_u32_i32 (by decide))
  have hbxor : EvE Gen.prog (bNormal9S2 s q)
      (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (u32 (c.idx ^^^ 1)) := by
    apply EvE.bin hcast5 hone
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32]
  have hcolor : EvE Gen.prog (bNormal9S2 s q)
      (.cast ⟨32, false⟩
        (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))
      (u32 q.color.idx) := by
    have hlt : c.idx ^^^ 1 < 2 ^ 32 := by
      have h2 : c.idx ^^^ 1 < 2 := by cases c <;> decide
      omega
    have := EvE.cast hbxor (cast_u32_u32 hlt)
    rwa [← color_idx_opp, ← hcol] at this
  have hcall30 : ExS Gen.prog (bNormal9S2 s q)
      (.call (some 30) 0
        [(.cast ⟨32, false⟩
          (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)])
      .normal
      { bNormal9S2 s q with locals := (bNormal9S2 s q).locals.upd 30 (u8 q.code) } :=
    callS (fn := Gen.shogi_piece) rfl pureS_piece (by simp [Gen.shogi_piece])
      (run_piece q.color q.type)
      (EvArgs.cons hcolor (EvArgs.cons (EvE.var h28S2) EvArgs.nil))
  -- set 31 = 0 || (captured != shogi_piece(...)) = false
  have h26S2 : (bNormal9S2 s q).locals 26 = some (u8 q.code) := by
    simp [bNormal9S2, bNormal9S1, Locals.upd]; exact h26
  have h30 : ({ bNormal9S2 s q with
      locals := (bNormal9S2 s q).locals.upd 30 (u8 q.code) } : State).locals 30 =
      some (u8 q.code) := by simp [Locals.upd]
  have h26c : ({ bNormal9S2 s q with
      locals := (bNormal9S2 s q).locals.upd 30 (u8 q.code) } : State).locals 26 =
      some (u8 q.code) := by simp [Locals.upd, h26S2]
  have hne : EvE Gen.prog
      { bNormal9S2 s q with locals := (bNormal9S2 s q).locals.upd 30 (u8 q.code) }
      (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26))
        (.cast ⟨32, true⟩ (.var 30))) (boolVal false) := by
    apply EvE.bin
    · exact EvE.cast (EvE.var h26c) (cast_i32_u8 (by have := piece_code_lt q; omega))
    · exact EvE.cast (EvE.var h30) (cast_i32_u8 (by have := piece_code_lt q; omega))
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ q.code) by omega]
  have hlor : EvE Gen.prog
      { bNormal9S2 s q with locals := (bNormal9S2 s q).locals.upd 30 (u8 q.code) }
      (.lor (.const (.int ⟨32, true⟩ 0))
        (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26))
          (.cast ⟨32, true⟩ (.var 30)))) (boolVal false) :=
    EvE.lor_false (EvE.const _) truthy_i32_zero hne (truthy_boolVal false)
  have e2 : ExS Gen.prog (bNormal9S2 s q)
      (.ite
        (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))
        (.set 31 (.const (.int ⟨32, true⟩ 1)))
        (.seq (.call (some 30) 0
            [(.cast ⟨32, false⟩
              (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5))
                (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)])
          (.set 31 (.lor (.const (.int ⟨32, true⟩ 0))
            (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26))
              (.cast ⟨32, true⟩ (.var 30)))))))
      .normal (bNormal9S3 s q) :=
    ExS.ite (bc := false) hcond1 (truthy_boolVal false) (ExS.seq hcall30 (ExS.set hlor))
  -- condition 2: 0 || captured_type == KING is false
  have h31S3 : (bNormal9S3 s q).locals 31 = some (boolVal false) := by
    simp [bNormal9S3, Locals.upd]
  have h28S3 : (bNormal9S3 s q).locals 28 = some (u32 q.type.code) := by
    simp [bNormal9S3, bNormal9S2, bNormal9S1, Locals.upd]
  have hcast28S3 : EvE Gen.prog (bNormal9S3 s q) (.cast ⟨32, false⟩ (.var 28))
      (u32 q.type.code) :=
    EvE.cast (EvE.var h28S3) (cast_u32_u32 hcode32)
  have hcast8 : EvE Gen.prog (bNormal9S3 s q)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))) (u32 8) :=
    EvE.cast (EvE.const _) (cast_u32_i32 (by decide))
  have heq8 : EvE Gen.prog (bNormal9S3 s q)
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (boolVal false) := by
    apply EvE.bin hcast28S3 hcast8
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal, hk8]
  have hcond2 : EvE Gen.prog (bNormal9S3 s q)
      (.lor (.var 31)
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (boolVal false) :=
    EvE.lor_false (EvE.var h31S3) (truthy_boolVal false) heq8 (truthy_boolVal false)
  have e3 : ExS Gen.prog (bNormal9S3 s q)
      (.ite (.lor (.var 31)
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))))
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      .normal (bNormal9S3 s q) :=
    ExS.ite (bc := false) hcond2 (truthy_boolVal false) ExS.skip
  -- step: shogi_unpromoted_type(captured_type)
  have hcall32 : ExS Gen.prog (bNormal9S3 s q) (.call (some 32) 4 [(.var 28)]) .normal
      { bNormal9S3 s q with
        locals := (bNormal9S3 s q).locals.upd 32 (u32 q.type.unpromote.code) } :=
    callS (fn := Gen.shogi_unpromoted_type) rfl pureS_unpromote
      (by simp [Gen.shogi_unpromoted_type]) (run_unpromote q.type)
      (EvArgs.cons (EvE.var h28S3) EvArgs.nil)
  -- step: hand_index(unpromoted_type)
  have h32S4 : (bNormal9S4 s q i).locals 32 = some (u32 q.type.unpromote.code) := by
    simp [bNormal9S4, Locals.upd]
  have hrunHi : run Gen.fid_hand_index [u32 q.type.unpromote.code] =
      some (some (i32 (i.val : Int))) := by
    have := run_hand_index q.type.unpromote
    rw [hhand] at this
    exact this
  have hcall33 : ExS Gen.prog (bNormal9S4 s q i) (.call (some 33) 13 [(.var 32)])
      .normal
      { bNormal9S4 s q i with locals := (bNormal9S4 s q i).locals.upd 33 (i32 (i.val : Int)) } :=
    callS (fn := Gen.hand_index) rfl pureS_hand_index (by simp [Gen.hand_index])
      hrunHi (EvArgs.cons (EvE.var h32S4) EvArgs.nil)
  have h33 : ({ bNormal9S4 s q i with
      locals := (bNormal9S4 s q i).locals.upd 33 (i32 (i.val : Int)) } : State).locals 33 =
      some (i32 (i.val : Int)) := by simp [Locals.upd]
  have e4 : ExS Gen.prog (bNormal9S3 s q)
      (.seq (.call (some 32) 4 [(.var 28)])
        (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33))))
      .normal (bNormal9S5 s q i) :=
    ExS.seq hcall32 (ExS.seq hcall33 (ExS.set (EvE.var h33)))
  -- condition 3: captured_hand < 0 || hand >= 18 is false
  have hi31 : i.val < 2 ^ 31 := by have := i.isLt; omega
  have h27S5 : (bNormal9S5 s q i).locals 27 = some (.int IntTy.i32 i.val) := by
    have h := (by simp [bNormal9S5, Locals.upd] :
      (bNormal9S5 s q i).locals 27 = some (i32 (i.val : Int)))
    rwa [i32_natCast_of_lt hi31] at h
  have hlt0 : EvE Gen.prog (bNormal9S5 s q i)
      (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0)))
      (boolVal false) := by
    apply EvE.bin (EvE.var h27S5) (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ i.val) by omega, show ¬ ((↑i.val : Int) < 0) by omega]
  have hcastB : EvE Gen.prog (bNormal9S5 s q i)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))
      (.int IntTy.i32 v) :=
    EvE.cast hbyte (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 32)])
  have hge18 : EvE Gen.prog (bNormal9S5 s q i)
      (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))
        (.const (.int ⟨32, true⟩ 18))) (boolVal false) := by
    apply EvE.bin hcastB (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ v) by omega, show ¬ ((↑v : Int) ≥ 18) by omega]
  have hcond3 : EvE Gen.prog (bNormal9S5 s q i)
      (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0)))
        (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))
          (.const (.int ⟨32, true⟩ 18)))) (boolVal false) :=
    EvE.lor_false hlt0 (truthy_boolVal false) hge18 (truthy_boolVal false)
  have e5 : ExS Gen.prog (bNormal9S5 s q i)
      (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0)))
        (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))
          (.const (.int ⟨32, true⟩ 18))))
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      .normal (bNormal9S5 s q i) :=
    ExS.ite (bc := false) hcond3 (truthy_boolVal false) ExS.skip
  rw [bNormal9_decomp]
  refine ExS.ite (bc := true) hcond (by simpa using truthy_boolVal true) ?_
  simp only [if_true]
  exact ExS.seq e1 (ExS.seq (ExS.seq e2 e3) (ExS.seq e4 e5))

/-! ## `bNormal11` (capture board-key hash update) -/

/-- `bNormal11` value expression: `hash ^^^= K.board[to][captured]`. -/
def bNormal11Val : Expr :=
  (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8))
    (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
      (.index (.index (.const (.ptr 8197 0))
        (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))

/-- Generic two-level Zobrist board-key pointer `&K.board[i][pc]`, with the
    index expression and the local holding `pc` as parameters. -/
theorem ev_boardkey_ptr2_gen {s : State} {i pc : Nat} {B : Block} {e : Expr} {j : Nat}
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hf : EvE Gen.prog s e (u8 i))
    (hl : s.locals j = some (u8 pc))
    (hi : i < 81) (hpc : pc < 32) :
    EvE Gen.prog s
      (.index (.index (.const (.ptr 8197 0)) e 256) (.var j) 8)
      (.ptr 8197 (i * 256 + pc * 8)) := by
  have hp0 : EvE Gen.prog s (.const (.ptr 8197 0)) (.ptr 8197 0) := EvE.const _
  have hp1 : EvE Gen.prog s
      (.index (.const (.ptr 8197 0)) e 256)
      (.ptr 8197 (i * 256)) := by
    apply EvE.index (pb := .ptr 8197 0) hp0 hf
    simp [ptrAddN, IntTy.u8, hB, Nat.zero_add]
    omega
  apply EvE.index (pb := .ptr 8197 (i * 256)) hp1 (EvE.var hl)
  simp only [IntTy.u8, Bool.false_eq_true, ↓reduceIte, ptrAddN]
  rw [hB]
  simp only
  have hfit : i * 256 + pc * 8 ≤ B.length := by
    calc i * 256 + pc * 8 ≤ 80 * 256 + 31 * 8 :=
          Nat.add_le_add (Nat.mul_le_mul_right 256 (by omega))
            (Nat.mul_le_mul_right 8 (by omega))
      _ ≤ 81 * 256 := by decide
      _ ≤ B.length := hBl
  exact if_pos hfit

/-- The `bNormal11` hash update `hash ^^^= K.board[to][captured]`. -/
theorem bNormal11Val_concrete {s : State} {dst pc nh0 : Nat} {K : Keys} {B : Block}
    (hZ : ZobristIn s.mem K) (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst))
    (h26 : s.locals 26 = some (u8 pc))
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hdst81 : dst < 81) (hpc : pc < 32) (h64 : nh0 < 2 ^ 64) :
    EvE Gen.prog s bNormal11Val
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) := by
  unfold bNormal11Val
  have hbl : K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩ < 2 ^ 64 := hZ.1 _ _
  have hload : EvE Gen.prog s
      (.load (.int ⟨64, false⟩)
        (.index (.index (.const (.ptr 8197 0))
          (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8))
      (.int IntTy.u64 (K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) :=
    EvE.load (ev_boardkey_ptr2_gen hB hBl hdst h26 hdst81 hpc)
      (hZ.loadBoard ⟨dst, hdst81⟩ ⟨pc, hpc⟩)
  have hcastKey : EvE Gen.prog s
      (.cast ⟨64, false⟩
        (.load (.int ⟨64, false⟩)
          (.index (.index (.const (.ptr 8197 0))
            (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))
      (.int IntTy.u64 (K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) :=
    EvE.cast hload (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hbl])
  have hcast8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 8)) (.int IntTy.u64 nh0) :=
    EvE.cast (EvE.var h8) (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt h64])
  have hinner : EvE Gen.prog s
      (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8))
        (.cast ⟨64, false⟩
          (.load (.int ⟨64, false⟩)
            (.index (.index (.const (.ptr 8197 0))
              (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8))))
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) := by
    apply EvE.bin hcast8 hcastKey
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
  exact EvE.cast hinner (by
    simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h64 hbl)])

/-- The "there is a captured piece" condition of `bNormal9/11/12` is true. -/
theorem bNormalCaptureCond_true {s : State} {e : Expr} {pc : Nat}
    (heq : e = (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26))
      (.const (.int ⟨32, true⟩ 0))))
    (h26 : s.locals 26 = some (u8 pc)) (h0 : pc ≠ 0)
    (hpc : pc < 2 ^ 31) :
    EvE Gen.prog s e (boolVal true) := by
  subst heq
  have hcast : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 26)) (.int IntTy.i32 pc) :=
    EvE.cast (EvE.var h26) (cast_i32_u8 (by omega))
  apply EvE.bin hcast (EvE.const _)
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
    show ¬ (2147483648 ≤ pc) by omega]
  exact_mod_cast h0

/-- `bNormal11` executes its capture hash update when a piece is captured. -/
theorem exec_bNormal11_capture {s : State} {pc nh0 nh : Nat}
    (h26 : s.locals 26 = some (u8 pc)) (h0 : pc ≠ 0)
    (hpc : pc < 2 ^ 31)
    (hval : EvE Gen.prog s bNormal11Val (.int IntTy.u64 nh)) :
    ExS Gen.prog s bNormal11 .normal
      { s with locals := s.locals.upd 8 (.int IntTy.u64 nh) } := by
  have hcond : EvE Gen.prog s bNormal11Cond (boolVal true) :=
    bNormalCaptureCond_true rfl h26 h0 hpc
  rw [bNormal11_decomp]
  refine ExS.ite (bc := true) hcond (truthy_boolVal true) ?_
  simp only [if_true]
  exact ExS.set hval

/-! ## `bNormal12` (capture hand-key update and increment) -/

/-- `bNormal12` first value: the current captured-hand count `before`. -/
def bNormal12A : Expr :=
  (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
    (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))

/-- `bNormal12` hash value: `hash ^^^= K.hand[color][hand][before] ^^^
    K.hand[color][hand][before + 1]`. -/
def bNormal12Val : Expr :=
  (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8))
    (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩)
        (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
          (.var 34) 8))
      (.load (.int ⟨64, false⟩)
        (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
          (.bin .add (some ⟨32, false⟩) (.var 34)
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))

/-- The hand-count store index of `bNormal12`. -/
def bNormal12Idx : Expr :=
  (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)

/-- The incremented hand-count store value of `bNormal12`. -/
def bNormal12StoreVal : Expr :=
  (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))
    (.const (.int ⟨32, true⟩ 1))))

/-- State after `before = hand[color][captured_hand]` (local 34). -/
def bNormal12S1 (s : State) (lv : Nat) : State :=
  { s with locals := s.locals.upd 34 (u32 lv) }

/-- State after the capture hand-key hash update. -/
def bNormal12S2 (s : State) (lv nh : Nat) : State :=
  { bNormal12S1 s lv with locals := (bNormal12S1 s lv).locals.upd 8 (.int IntTy.u64 nh) }

/-- State after the hand-count store. -/
def bNormal12S3 (s : State) (lv nh : Nat) (m' : Mem) : State :=
  { bNormal12S2 s lv nh with mem := m' }

theorem cast_u32_u8 {n : Nat} (h : n < 2 ^ 32) :
    evalCast IntTy.u32 (.int IntTy.u8 n) = .ok (.int IntTy.u32 n) := by
  simp [evalCast, IntTy.u32, IntTy.u8, IntTy.modulus, Nat.mod_eq_of_lt h]

theorem binInt_i32_add {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (hab : a + b < 2 ^ 31) :
    binInt .add IntTy.i32 (.int IntTy.i32 a) (.int IntTy.i32 b) =
      .ok (.int IntTy.i32 (a + b)) := by
  simp [binInt, intOf, arith, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal,
    show ¬ (2147483648 ≤ a) by omega, show ¬ (2147483648 ≤ b) by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 1; congr 1
  have h0 : (0 : Int) ≤ (a : Int) + (b : Int) := by omega
  have h1 : (a : Int) + (b : Int) < 4294967296 := by omega
  have h3 : ((a : Int) + (b : Int)).toNat = a + b := by
    rw [show (a : Int) + (b : Int) = ((a + b : Nat) : Int) by omega, Int.toNat_natCast]
  rw [Int.emod_eq_of_lt h0 h1]
  exact h3

/-- Generic two-level Zobrist hand-key pointer `&K.hand[side][type]`. -/
theorem ev_handkey_ptr2_gen {s : State} {cidx iw j : Nat} {B : Block}
    (hB : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hlj : s.locals j = some (.int IntTy.i32 iw))
    (hc : cidx < 2) (hi : iw < 7) :
    EvE Gen.prog s (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var j) 152)
      (.ptr 8198 (cidx * 1064 + iw * 152)) := by
  have hp0 : EvE Gen.prog s (.const (.ptr 8198 0)) (.ptr 8198 0) := EvE.const _
  have hp1 : EvE Gen.prog s (.index (.const (.ptr 8198 0)) (.var 5) 1064)
      (.ptr 8198 (cidx * 1064)) := by
    apply EvE.index (pb := .ptr 8198 0) hp0 (EvE.var hl5)
    simp [ptrAddN, IntTy.u32, hB, Nat.zero_add]
    omega
  apply EvE.index (pb := .ptr 8198 (cidx * 1064)) hp1 (EvE.var hlj)
  rw [if_pos (show IntTy.i32.signed = true from rfl)]
  rw [i32_toInt_of_lt (by omega : iw < 2 ^ 31)]
  simp only [ptrAdd]
  rw [hB]
  simp only
  rw [if_pos]
  · refine congrArg (fun n => Res.ok (Val.ptr 8198 n)) ?_
    have hnn : (0 : Int) ≤ (↑(cidx * 1064) : Int) + ↑iw * ↑152 := by omega
    have h1 : ((↑(cidx * 1064) : Int) + ↑iw * ↑152) = ((cidx * 1064 + iw * 152 : Nat) : Int) := by
      omega
    apply Int.natCast_inj.mp
    exact (Int.toNat_of_nonneg (a := (↑(cidx * 1064) : Int) + ↑iw * ↑152) hnn).trans h1
  · omega

/-- Generic Zobrist hand-key pointer `&K.hand[side][type][n]`. -/
theorem ev_handkey_ptr3_gen {s : State} {cidx iw nb j k : Nat} {B : Block}
    (hB : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hlj : s.locals j = some (.int IntTy.i32 iw))
    (hlk : s.locals k = some (u32 nb))
    (hc : cidx < 2) (hi : iw < 7) (hn : nb < 19) :
    EvE Gen.prog s (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var j) 152)
      (.var k) 8) (.ptr 8198 (cidx * 1064 + iw * 152 + nb * 8)) := by
  apply EvE.index (pb := .ptr 8198 (cidx * 1064 + iw * 152))
    (ev_handkey_ptr2_gen hB hBl hl5 hlj hc hi) (EvE.var hlk)
  simp only [IntTy.u32, Bool.false_eq_true, ↓reduceIte, ptrAddN]
  rw [hB]
  simp only
  have hfit : cidx * 1064 + iw * 152 + nb * 8 ≤ B.length := by
    calc cidx * 1064 + iw * 152 + nb * 8
      _ ≤ 1 * 1064 + 6 * 152 + 18 * 8 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 1064 (by omega : cidx ≤ 1))
            (Nat.mul_le_mul_right 152 (by omega : iw ≤ 6))) (Nat.mul_le_mul_right 8 (by omega : nb ≤ 18))
      _ ≤ 2 * 1064 := by decide
      _ ≤ B.length := hBl
  exact if_pos hfit

/-- The Zobrist hand-key pointer for the successor count `n + 1`. -/
theorem ev_handkey_ptr3_succ {s : State} {cidx iw nb j k : Nat} {B : Block}
    (hB : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hlj : s.locals j = some (.int IntTy.i32 iw))
    (hlk : s.locals k = some (u32 nb))
    (hc : cidx < 2) (hi : iw < 7) (hn : nb < 18) :
    EvE Gen.prog s (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var j) 152)
      (.bin .add (some ⟨32, false⟩) (.var k)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)
      (.ptr 8198 (cidx * 1064 + iw * 152 + (nb + 1) * 8)) := by
  have hc1 : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))) (u32 1) :=
    EvE.cast (EvE.const _) (cast_u32_i32 (by decide))
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩) (.var k)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (u32 (nb + 1)) := by
    apply EvE.bin (EvE.var hlk) hc1
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : nb + 1 < 2 ^ 32)]
  apply EvE.index (pb := .ptr 8198 (cidx * 1064 + iw * 152))
    (ev_handkey_ptr2_gen hB hBl hl5 hlj hc hi) hadd
  simp only [IntTy.u32, Bool.false_eq_true, ↓reduceIte, ptrAddN]
  rw [hB]
  simp only
  have hfit : cidx * 1064 + iw * 152 + (nb + 1) * 8 ≤ B.length := by
    calc cidx * 1064 + iw * 152 + (nb + 1) * 8
      _ ≤ 1 * 1064 + 6 * 152 + 18 * 8 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 1064 (by omega : cidx ≤ 1))
            (Nat.mul_le_mul_right 152 (by omega : iw ≤ 6)))
            (Nat.mul_le_mul_right 8 (by omega : nb + 1 ≤ 18))
      _ ≤ 2 * 1064 := by decide
      _ ≤ B.length := hBl
  exact if_pos hfit

/-- The `bNormal12A` value: the captured-hand count as a `u32`. -/
theorem bNormal12A_concrete {s : State} {lv : Nat}
    (hbyte : EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))
      (.int IntTy.u8 lv))
    (hlv : lv < 2 ^ 32) :
    EvE Gen.prog s bNormal12A (u32 lv) := by
  unfold bNormal12A
  exact EvE.cast hbyte (cast_u32_u8 hlv)

/-- The `bNormal12` capture hand-key hash update. -/
theorem bNormal12Val_concrete {s : State} {cidx iw nb nh0 : Nat} {K : Keys} {B : Block}
    (hZ : ZobristIn s.mem K) (hB : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (h5 : s.locals 5 = some (u32 cidx))
    (h27 : s.locals 27 = some (.int IntTy.i32 iw))
    (h34 : s.locals 34 = some (u32 nb))
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hc : cidx < 2) (hi : iw < 7) (hn : nb < 18) (h64 : nh0 < 2 ^ 64) :
    EvE Gen.prog s bNormal12Val
      (.int IntTy.u64 (nh0 ^^^ (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb + 1, by omega⟩))) := by
  unfold bNormal12Val
  have hbn : ∀ (c : Fin 2) (t : Fin 7) (n : Fin 19), K.hand c t n < 2 ^ 64 := hZ.2.1
  have hkA : K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, by omega⟩ < 2 ^ 64 := hbn _ _ _
  have hkB : K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb + 1, by omega⟩ < 2 ^ 64 := hbn _ _ _
  have hloadA : EvE Gen.prog s
      (.load (.int ⟨64, false⟩)
        (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
          (.var 34) 8))
      (.int IntTy.u64 (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, by omega⟩)) :=
    EvE.load (ev_handkey_ptr3_gen hB hBl h5 h27 h34 hc hi (by omega))
      (hZ.loadHand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, by omega⟩)
  have hloadB : EvE Gen.prog s
      (.load (.int ⟨64, false⟩)
        (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
          (.bin .add (some ⟨32, false⟩) (.var 34)
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))
      (.int IntTy.u64 (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb + 1, by omega⟩)) :=
    EvE.load (ev_handkey_ptr3_succ hB hBl h5 h27 h34 hc hi hn)
      (hZ.loadHand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb + 1, by omega⟩)
  have hinner : EvE Gen.prog s
      (.bin .bxor (some ⟨64, false⟩)
        (.load (.int ⟨64, false⟩)
          (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
            (.var 34) 8))
        (.load (.int ⟨64, false⟩)
          (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
            (.bin .add (some ⟨32, false⟩) (.var 34)
              (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)))
      (.int IntTy.u64 (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb + 1, by omega⟩)) := by
    apply EvE.bin hloadA hloadB
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
  have hcastInner : EvE Gen.prog s
      (.cast ⟨64, false⟩
        (.bin .bxor (some ⟨64, false⟩)
          (.load (.int ⟨64, false⟩)
            (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
              (.var 34) 8))
          (.load (.int ⟨64, false⟩)
            (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
              (.bin .add (some ⟨32, false⟩) (.var 34)
                (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))
      (.int IntTy.u64 (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb + 1, by omega⟩)) :=
    EvE.cast hinner (by simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hkA hkB)])
  have hcast8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 8)) (.int IntTy.u64 nh0) :=
    EvE.cast (EvE.var h8) (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt h64])
  have houter : EvE Gen.prog s
      (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8))
        (.cast ⟨64, false⟩
          (.bin .bxor (some ⟨64, false⟩)
            (.load (.int ⟨64, false⟩)
              (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
                (.var 34) 8))
            (.load (.int ⟨64, false⟩)
              (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152)
                (.bin .add (some ⟨32, false⟩) (.var 34)
                  (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)))))
      (.int IntTy.u64 (nh0 ^^^ (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb + 1, by omega⟩))) := by
    apply EvE.bin hcast8 hcastInner
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
  exact EvE.cast houter (by simp [evalCast, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h64 (Nat.xor_lt_two_pow hkA hkB))])

/-- The `bNormal12` incremented hand-count store value. -/
theorem bNormal12StoreVal_concrete {s : State} {lv : Nat}
    (hbyte : EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))
      (.int IntTy.u8 lv))
    (hlv31 : lv < 2 ^ 31) (hlv256 : lv + 1 < 256) :
    EvE Gen.prog s bNormal12StoreVal (u8 (lv + 1)) := by
  unfold bNormal12StoreVal
  have hcast : EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))
      (.int IntTy.i32 lv) :=
    EvE.cast hbyte (cast_i32_u8 (by omega : lv < 2 ^ 32))
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))
        (.const (.int ⟨32, true⟩ 1))) (.int IntTy.i32 (lv + 1)) := by
    apply EvE.bin hcast (EvE.const _)
    exact binInt_i32_add hlv31 (by decide) (by omega)
  exact EvE.cast hadd (i32_to_u8 hlv256)

/-- `bNormal12` executes its capture hand update when a piece is captured. -/
theorem exec_bNormal12_capture {s : State} {posBlock off lv nh0 nh : Nat} {m' : Mem}
    (hcond : EvE Gen.prog s bNormal12Cond (boolVal true))
    (hA : EvE Gen.prog s bNormal12A (u32 lv))
    (hBval : EvE Gen.prog (bNormal12S1 s lv) bNormal12Val (.int IntTy.u64 nh))
    (hptr : EvE Gen.prog (bNormal12S2 s lv nh) bNormal12Idx (.ptr posBlock off))
    (hval : EvE Gen.prog (bNormal12S2 s lv nh) bNormal12StoreVal (u8 (lv + 1)))
    (hro : (bNormal12S2 s lv nh).ro = false)
    (hstore : store (bNormal12S2 s lv nh).mem (.int ⟨8, false⟩) (.ptr posBlock off) (u8 (lv + 1))
      = .ok m') :
    ExS Gen.prog s bNormal12 .normal (bNormal12S3 s lv nh m') := by
  rw [bNormal12_decomp]
  refine ExS.ite (bc := true) hcond (truthy_boolVal true) ?_
  simp only [if_true]
  exact ExS.seq (ExS.set hA) (ExS.seq (ExS.set hBval) (ExS.store hptr hval hro hstore))

end Shogi.C.Proofs
