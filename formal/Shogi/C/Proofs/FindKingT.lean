/-
  T7 layer 2, `find_king` refinement over a position block with an arbitrary
  tail: `m posBlock = some (encodeW p w ++ T)`.

  The in-check capstone runs `shogi_is_in_check` on the live 41088-byte block,
  whose first 114 bytes are the position encoding followed by `T`. Every read
  of the program stays inside that 114-byte prefix, so the proofs of
  `FindKing.lean` go through with the tail carried along. This module contains
  the `find_king` half; the attack and in-check layers are next.
-/
import Shogi.C.Proofs.FindKing
set_option maxRecDepth 1000000
open MiniC Shogi Shogi.C

namespace Shogi.C.Proofs
variable {posBlock : Nat}
open MiniC Shogi Shogi.C

/-- A read within the 114-byte position prefix is the same whatever the tail. -/
theorem readBytes_encodeW_append {m : Mem} {p : Position} {w T : List UInt8}
    (hw : w.length = 12) (hm : m posBlock = some (encodeW p w ++ T)) {o n : Nat}
    (h : o + n ≤ 114) :
    readBytes m posBlock o n = .ok ((encodeW p w).drop o |>.take n) := by
  have hl : (encodeW p w).length = 114 := encodeW_length p hw
  have hlen : o + n ≤ (encodeW p w ++ T).length := by
    rw [List.length_append, hl]; omega
  simp only [readBytes, hm, hlen, ite_true]
  rw [List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by simp [hl]; omega)]

/-- Board byte read from a position block with an arbitrary tail. -/
theorem readBoardW_T {m : Mem} {p : Position} {w T : List UInt8} (hw : w.length = 12)
    (hm : m posBlock = some (encodeW p w ++ T)) (k : Nat) (hk : k < 81) :
    readBytes m posBlock k 1 = .ok [pieceByte (p.pieceAt ⟨k, hk⟩)] := by
  rw [readBytes_encodeW_append hw hm (by omega)]
  rw [← encode_board p k hk, ← encodeW_getD_lt100 (w := w) p k (by omega)]
  congr 1
  rw [List.take_one, List.head?_drop]
  simp [List.getD, show k < (encodeW p w).length by rw [encodeW_length p hw]; omega]

theorem ev_cacheW_T {w T : List UInt8} (hw : w.length = 12) (p : Position) (s : State)
    (c : Color) (hm : s.mem posBlock = some (encodeW p w ++ T))
    (h0 : s.locals 0 = some (posPtr' posBlock)) (h1 : s.locals 1 = some (.int IntTy.u32 c.idx)) :
    evalExpr Gen.prog 5 s (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 1) 1))
      = .ok (.int IntTy.u8 (kingByte p c).toNat) := by
  have hl := encodeW_length p hw
  have hci : c.idx < 2 := by cases c <;> decide
  have hr : readBytes s.mem posBlock (112 + c.idx) 1 = .ok [kingByte p c] := by
    rw [readBytes_encodeW_append hw hm (by omega)]
    rw [← encodeW_getD_king p (w := w) hw c]
    congr 1
    rw [List.take_one, List.head?_drop]
    simp [List.getD, show 112 + c.idx < (encodeW p w).length by rw [encodeW_length p hw]; omega]
  have hlenT : 114 ≤ (encodeW p w ++ T).length := by rw [List.length_append, hl]; omega
  simp only [evalExpr, h0, h1, posPtr', Res.bind_eq, Res.bind_ok, ptrAddN, hm, hlenT,
    show 0 + 112 ≤ (encodeW p w ++ T).length by omega, ite_true, Res.bind, IntTy.u32,
    Bool.false_eq_true, ite_false, Nat.zero_add, Nat.mul_one,
    show 112 + c.idx ≤ (encodeW p w ++ T).length by omega, load, Ty.size, IntTy.bytes,
    show (8:Nat) / 8 = 1 by rfl, hr]
  simp [decodeLE, IntTy.u8]

theorem ev_cmpW_T {i j : Nat} {w T : List UInt8} (hw : w.length = 12) (hk : k < 81) (hK : K < 256)
    (hm : s.mem posBlock = some (encodeW p w ++ T))
    (h0 : s.locals 0 = some (posPtr' posBlock)) (h6 : s.locals j = some (.int IntTy.u8 K))
    (h8 : s.locals i = some (.int IntTy.u8 k)) :
    evalExpr Gen.prog 6 s (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
      (.index (.field (.var 0) 0) (.var i) 1))) (.cast ⟨32, true⟩ (.var j)))
      = .ok (boolVal (decide (bb p k = K))) := by
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hr := readBoardW_T hw hm k hk
  have hbb : bb p k = (pieceByte (p.pieceAt ⟨k, hk⟩)).toNat := by simp [bb, hk]
  have hlt := bb_lt p k
  have hlenT : 114 ≤ (encodeW p w ++ T).length := by rw [List.length_append, hlen]; omega
  simp only [evalExpr, h0, h6, h8, posPtr', Res.bind_eq, Res.bind_ok, ptrAddN, hm, hlenT]
  simp only [show 0 + 0 ≤ (encodeW p w ++ T).length by omega, ite_true, Res.bind, IntTy.u8,
    Bool.false_eq_true, ite_false, hm, hlenT, Nat.zero_add, Nat.mul_one,
    show k ≤ (encodeW p w ++ T).length by omega, load, Ty.size, IntTy.bytes,
    show (8:Nat) / 8 = 1 by rfl, hr]
  simp [evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.wrap,
    IntTy.modulus, boolVal, decodeLE, ← hbb]
  have a1 : ¬ (2147483648 ≤ bb p k) := by omega
  have a2 : ¬ (2147483648 ≤ K) := by omega
  rw [Nat.mod_eq_of_lt (show bb p k < 4294967296 by omega),
    Nat.mod_eq_of_lt (show K < 4294967296 by omega)]
  by_cases h : bb p k = K
  · have h' : (pieceByte (p.pieceAt ⟨k, hk⟩)).toNat = K := by omega
    simp [h, h', hbb]
  · have hm1 : (↑(bb p k) : Int) % 4294967296 = ↑(bb p k) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hm2 : (↑K : Int) % 4294967296 = ↑K := Int.emod_eq_of_lt (by omega) (by omega)
    have hinj : (↑(bb p k) : Int) = ↑K ↔ bb p k = K := by
      constructor
      · intro e; exact Int.ofNat.inj e
      · intro e; rw [e]
    simp [a1, a2, hm1, hm2, hinj]




theorem find_king_loopW_T {w T : List UInt8} (hw : w.length = 12) (p : Position) (K ob : Nat)
    (hK : K < 256) :
    ∀ d k (s : State), k + d = 81 →
    s.locals 0 = some (posPtr' posBlock) → s.locals 2 = some (.ptr ob 0) →
    s.locals 6 = some (.int IntTy.u8 K) → s.locals 8 = some (.int IntTy.u8 k) →
    s.mem posBlock = some (encodeW p w ++ T) → s.ro = false →
    (∃ blk, s.mem ob = some blk ∧ 1 ≤ blk.length) →
    match firstFrom p K k with
    | some j => ∃ s', ExS Gen.prog s Gen.find_king_loop0 (.ret (some true8)) s' ∧
        store s.mem (.int IntTy.u8) (.ptr ob 0) (.int IntTy.u8 j) = .ok s'.mem
    | none => ∃ s', ExS Gen.prog s Gen.find_king_loop0 .normal s' ∧ s'.mem = s.mem := by
  intro d
  induction d with
  | zero =>
    intro k s hk h0 h2 h6 h8 hm hro _
    have : k = 81 := by omega
    subst this
    rw [firstFrom_81]
    refine ⟨s, ?_, rfl⟩
    unfold Gen.find_king_loop0
    apply ExS.loop_brk
    exact ExS.ite (EvE_of_eval (ev_lt81 s 81 (by decide) h8)) (by rfl) ExS.brk
  | succ d ih =>
    intro k s hk h0 h2 h6 h8 hm hro hob
    have hk81 : k < 81 := by omega
    have hcond := EvE_of_eval (ev_lt81 s k (by omega) h8)
    have hcmp := EvE_of_eval (ev_cmpW_T (p := p) (s := s) (k := k) (K := K) hw hk81 hK hm h0 h6 h8)
    rw [firstFrom_step p K k hk81]
    by_cases hb : bb p k = K
    · simp only [hb, ite_true]
      obtain ⟨blk, hob1, hl⟩ := hob
      have hst := store_u8_ok hob1 hl k
      refine ⟨{ s with mem := _ }, ?_, hst⟩
      unfold Gen.find_king_loop0
      apply ExS.loop_ret
      refine ExS.ite (bc := true) hcond (by simp [boolVal, truthy, hk81]) ?_
      simp only [ite_true]
      refine ExS.ite (bc := true) hcmp (by simp [boolVal, truthy, hb]) ?_
      simp only [ite_true]
      refine ExS.seq (ExS.store (EvE_of_eval (n := 2) (by simp [evalExpr, h2]))
        (EvE_of_eval (n := 2) (by simp [evalExpr, h8])) hro hst) ?_
      exact ExS.ret (EvE_of_eval (ev_true8 _))
    · simp only [hb, ite_false]
      let s2 : State := { s with locals := s.locals.upd 8 (.int IntTy.u8 (k + 1)) }
      have ihs := ih (k + 1) s2 (by omega) (by simp [s2, Locals.upd, h0]) (by simp [s2, Locals.upd, h2])
        (by simp [s2, Locals.upd, h6]) (by simp [s2, Locals.upd]) hm hro hob
      have hbody : ExS Gen.prog s (.ite (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 8))
          (.const (.int ⟨32, true⟩ 81))) (.ite (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩
          (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var 8) 1))) (.cast ⟨32, true⟩ (.var 6)))
          (.seq (.store (.int ⟨8, false⟩) (.var 2) (.var 8)) (.ret (some (.cast ⟨8, false⟩ (.bin .ne
          (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))) .skip) .brk)
          .normal s := by
        refine ExS.ite (bc := true) hcond (by simp [boolVal, truthy, hk81]) ?_
        simp only [ite_true]
        refine ExS.ite (bc := false) hcmp (by simp [boolVal, truthy, hb]) ?_
        exact ExS.skip
      have hstep : ExS Gen.prog s (.set 8 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 8)) (.const (.int ⟨32, true⟩ 1))))) .normal s2 :=
        ExS.set (EvE_of_eval (ev_succ s k hk81 h8))
      revert ihs
      cases firstFrom p K (k + 1) with
      | some j =>
        intro ⟨s', hs', hst⟩
        exact ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hs', hst⟩
      | none =>
        intro ⟨s', hs', hmem⟩
        exact ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hs', hmem⟩


theorem posBlock_ne_zeroW_T {w T : List UInt8} (hw : w.length = 12) {m : Mem} {p : Position}
    {n : Nat} (h0 : m 0 = some (encodeLE 8 n))
    (hm : m posBlock = some (encodeW p w ++ T)) : posBlock ≠ 0 := by
  intro e
  rw [e] at hm
  simp only [h0] at hm
  have h1 : encodeLE 8 n = encodeW p w ++ T := Option.some.inj hm
  have h2 := congrArg List.length h1
  have h3 : (encodeLE 8 n).length = 8 := by simp [encodeLE]
  rw [h3, List.length_append, encodeW_length p hw] at h2
  omega

theorem find_king_refinesW_T {w T : List UInt8} (hw : w.length = 12)
    (p : Position) (c : Color) (m : Mem) (ob : Nat) (blk : Block)
    (hm : m posBlock = some (encodeW p w ++ T)) (hob : m ob = some blk) (hl : 1 ≤ blk.length) :
    match p.kingSquare c with
    | some sq => ∃ s', ExS Gen.prog ⟨frameLocals Gen.find_king.params
          [posPtr' posBlock, .int IntTy.u32 c.idx, .ptr ob 0], m, false⟩ Gen.find_king.body
          (.ret (some true8)) s' ∧ store m (.int IntTy.u8) (.ptr ob 0) (.int IntTy.u8 sq.val) = .ok s'.mem
    | none => ∃ s', ExS Gen.prog ⟨frameLocals Gen.find_king.params
          [posPtr' posBlock, .int IntTy.u32 c.idx, .ptr ob 0], m, false⟩ Gen.find_king.body
          (.ret (some false8)) s' ∧ s'.mem = m := by
  have hci : c.idx < 2 := by cases c <;> decide
  have hkb : kb c < 256 := by unfold kb; omega
  let L0 := frameLocals Gen.find_king.params [posPtr' posBlock, .int IntTy.u32 c.idx, .ptr ob 0]
  have h0 : L0 0 = some (posPtr' posBlock) := rfl
  have h1 : L0 1 = some (.int IntTy.u32 c.idx) := rfl
  have h2 : L0 2 = some (.ptr ob 0) := rfl
  let s0 : State := ⟨L0, m, false⟩
  let kc := (kingByte p c).toNat
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int IntTy.u8 kc) }
  have hset3 : ExS Gen.prog s0 (.set 3 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 1) 1)))
      .normal s1 := ExS.set (EvE_of_eval (ev_cacheW_T hw p s0 c hm (by simp [s0, h0]) (by simp [s0, h1])))
  have hkc : kc < 256 := UInt8.toNat_lt _
  have h13 : s1.locals 3 = some (.int IntTy.u8 kc) := by simp [s1, Locals.upd]
  have hcall : ∀ (st : State) (d : Nat), st.locals 1 = some (.int IntTy.u32 c.idx) →
      ExS Gen.prog st (.call (some d) 0 [(.var 1), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))])
        .normal { st with mem := st.mem, locals := st.locals.upd d (.int IntTy.u8 (kb c)) } := by
    intro st d hs1
    have hargs : evalArgs Gen.prog 6 st [(.var 1), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))]
        = .ok [.int IntTy.u32 c.idx, .int IntTy.u32 8] := by
      simp [evalArgs, evalExpr, hs1, evalCast, IntTy.wrap, IntTy.modulus, Res.bind]; decide
    have := ExS.call_dst (d := d) (f := 0) (s := st) (EvArgs_of_eval hargs)
      (rfl : Gen.prog 0 = some Gen.shogi_piece) rfl (shogi_piece_king c st.mem st.ro)
    simpa [kb] using this
  revert hset3
  cases hks : p.kingSquare c with
  | some sq =>
    intro hset3
    have hsq := kingSquare_spec hks
    have hkcq : kc = sq.val := kingByte_some hks
    have hbb : bb p sq.val = kb c := by
      simp [bb, sq.isLt, hsq, (pieceByte_king_iff _ c).mpr rfl]
    let s2 : State := { s1 with mem := s1.mem, locals := s1.locals.upd 4 (.int IntTy.u8 (kb c)) }
    have hc2 := hcall s1 4 (by simp [s1, s0, Locals.upd, h1])
    have hcmp := ev_cmpW_T (p := p) (s := s2) (k := sq.val) (K := kb c) (i := 3) (j := 4) hw sq.isLt hkb hm
      (by simp [s2, s1, s0, Locals.upd, h0]) (by simp [s2, Locals.upd])
      (by simp [s2, Locals.upd, h13, hkcq])
    have hland : EvE Gen.prog s2 (.land (.const (.int ⟨32, true⟩ 1)) (.bin .eq (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var 3) 1)))
        (.cast ⟨32, true⟩ (.var 4)))) (boolVal true) :=
      EvE.land_true (EvE.const _) rfl (EvE_of_eval hcmp) (by simp [hbb, boolVal, truthy])
    let s3 : State := { s2 with locals := s2.locals.upd 5 (boolVal true) }
    obtain hst := store_u8_ok hob hl sq.val
    refine ⟨{ s3 with mem := _ }, ?_, hst⟩
    unfold Gen.find_king
    simp only
    refine ExS.seq hset3 (ExS.seq_ret (ExS.seq (s1 := s3) ?_ ?_))
    · refine ExS.ite (bc := true) (EvE_of_eval (ev_lt81 s1 kc hkc h13))
        (by simp [boolVal, truthy, hkcq, sq.isLt]) ?_
      simp only [ite_true]
      exact ExS.seq hc2 (ExS.set hland)
    · refine ExS.ite (vc := boolVal true) (bc := true)
        (EvE_of_eval (n := 2) (by simp [evalExpr, s3, Locals.upd])) (by rfl) ?_
      simp only [ite_true]
      have hm3 : s3.mem = m := rfl
      refine ExS.seq (ExS.store (pa := .ptr ob 0) (v := .int IntTy.u8 sq.val)
        (EvE_of_eval (n := 2) (by simp [evalExpr, s3, s2, s1, s0, Locals.upd, h2]))
        (EvE_of_eval (n := 2) (by simp [evalExpr, s3, s2, Locals.upd, h13, hkcq])) rfl
        (by rw [hm3]; exact hst)) ?_
      exact ExS.ret (EvE_of_eval (ev_true8 _))
  | none =>
    intro hset3
    have hkc255 : kc = 255 := kingByte_none hks
    let sA : State := { s1 with locals := s1.locals.upd 5 (.int IntTy.i32 0) }
    have hite1 : ExS Gen.prog s1 (.ite (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
        (.const (.int ⟨32, true⟩ 81))) (.seq (.call (some 4) 0 [(.var 1), (.cast ⟨32, false⟩
        (.const (.int ⟨32, true⟩ 8)))]) (.set 5 (.land (.const (.int ⟨32, true⟩ 1)) (.bin .eq
        (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
        (.var 3) 1))) (.cast ⟨32, true⟩ (.var 4)))))) (.set 5 (.const (.int ⟨32, true⟩ 0))))
        .normal sA := by
      refine ExS.ite (bc := false) (EvE_of_eval (ev_lt81 s1 kc hkc h13))
        (by simp [boolVal, truthy, hkc255]) ?_
      exact ExS.set (EvE.const _)
    have hite2 : ExS Gen.prog sA (.ite (.var 5) (.seq (.store (.int ⟨8, false⟩) (.var 2) (.var 3))
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 1))
        (.const (.int ⟨32, true⟩ 0))))))) .skip) .normal sA :=
      ExS.ite (vc := .int IntTy.i32 0) (bc := false)
        (EvE_of_eval (n := 2) (by simp [evalExpr, sA, Locals.upd])) (by rfl) ExS.skip
    have hc7 := hcall sA 7 (by simp [sA, s1, s0, Locals.upd, h1])
    let sB : State := { sA with mem := sA.mem, locals := sA.locals.upd 7 (.int IntTy.u8 (kb c)) }
    let sC : State := { sB with locals := sB.locals.upd 6 (.int IntTy.u8 (kb c)) }
    have hset6 : ExS Gen.prog sB (.set 6 (.var 7)) .normal sC :=
      ExS.set (EvE_of_eval (n := 2) (by simp [evalExpr, sB, Locals.upd]))
    let sD : State := { sC with locals := sC.locals.upd 8 (.int IntTy.u8 0) }
    have hset8 : ExS Gen.prog sC (.set 8 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal sD :=
      ExS.set (EvE_of_eval (n := 3) (by simp [evalExpr, evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind, IntTy.u8]))
    have hloop := find_king_loopW_T hw p (kb c) ob hkb 81 0 sD (by omega)
      (by simp [sD, sC, sB, sA, s1, s0, Locals.upd, h0])
      (by simp [sD, sC, sB, sA, s1, s0, Locals.upd, h2])
      (by simp [sD, sC, Locals.upd]) (by simp [sD, Locals.upd]) hm rfl ⟨blk, hob, hl⟩
    rw [firstFrom_kingSquare, hks] at hloop
    obtain ⟨s', hs', hmem⟩ := hloop
    refine ⟨s', ?_, hmem⟩
    unfold Gen.find_king
    exact ExS.seq hset3 (ExS.seq (ExS.seq hite1 hite2) (ExS.seq (ExS.seq hc7 hset6)
      (ExS.seq (ExS.seq hset8 hs') (ExS.ret (EvE_of_eval (n := 5) rfl)))))

end Shogi.C.Proofs
