import Shogi.C.Proofs.Fid18GeomAuxDefs
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

theorem piece_code_color (q : Piece) : q.code / 16 % 2 = q.color.idx := by
  obtain ⟨c, ty⟩ := q
  cases c <;> cases ty <;> decide +kernel

theorem piece_code_mod16 (q : Piece) : q.code % 16 = q.type.code := by
  obtain ⟨c, ty⟩ := q
  cases c <;> cases ty <;> decide +kernel

theorem piece_code_lt256 (q : Piece) : q.code < 256 := by
  obtain ⟨c, ty⟩ := q
  cases c <;> cases ty <;> decide +kernel

theorem piece_code_ne_zero (q : Piece) : q.code ≠ 0 := by
  obtain ⟨c, ty⟩ := q
  cases c <;> cases ty <;> decide

theorem slider_loop_exs (p : Position) (f t : Square) (m : Mem) (hm : m posBlock = some (encode p))
    (rs cs : Int) (d : Nat) (r : Fin 8) (hrdir : rdir r.val = (rs, cs))
    (hrow : (t.row : Int) = ((f.row : Int) + rs) + (d : Int) * rs)
    (hcol : (t.col : Int) = ((f.col : Int) + cs) + (d : Int) * cs)
    (hbnd : ∀ i, i ≤ d → 0 ≤ ((f.row : Int) + rs) + (i : Int) * rs ∧
      ((f.row : Int) + rs) + (i : Int) * rs < 9 ∧
      0 ≤ ((f.col : Int) + cs) + (i : Int) * cs ∧
      ((f.col : Int) + cs) + (i : Int) * cs < 9)
    (hstep : rs ≠ 0 ∨ cs ≠ 0) (hrs : -1 ≤ rs ∧ rs ≤ 1) (hcs : -1 ≤ cs ∧ cs ≤ 1)
    (hti : d < (ray f (rs, cs)).length)
    (s : State) (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl2 : s.locals 2 = some (u8 t.val))
    (hl17 : s.locals 17 = some (i32 rs)) (hl18 : s.locals 18 = some (i32 cs))
    (hl19 : s.locals 19 = some (i32 ((f.row : Int) + rs)))
    (hl21 : s.locals 21 = some (i32 ((f.col : Int) + cs)))
    (hsm : s.mem = m) :
    ∃ s', ExS Gen.prog s
      (.seq Gen.shogi_piece_attacks_square_loop0
        (.ret (some (.cast ⟨8,false⟩ (.bin .ne (some ⟨32,true⟩) (.const (.int ⟨32,true⟩ 1)) (.const (.int ⟨32,true⟩ 0)))))))
      (.ret (some (if walkErr p rs cs t d ((f.row : Int) + rs) ((f.col : Int) + cs) then false8 else true8))) s' ∧
      s'.mem = m := by
  have hloop := ray_walk_loop p m hm rs cs t hstep hrs hcs d
    ((f.row : Int) + rs) ((f.col : Int) + cs) s hrow hcol hbnd hl0 hl2 hl17 hl18 hl19 hl21 hsm
  by_cases hw : walkErr p rs cs t d ((f.row : Int) + rs) ((f.col : Int) + cs) = true
  · obtain ⟨s', hs', hm'⟩ := (if_pos hw).mp hloop
    refine ⟨s', ?_, hm'⟩
    simpa [hw] using (ExS.seq_ret hs')
  · obtain ⟨s', hs', hmem, h19, h21⟩ := (if_neg hw).mp hloop
    refine ⟨s', ?_, hmem⟩
    refine ExS.seq hs' ?_
    apply ExS.ret
    apply EvE_of_eval (n := 3)
    simp [evalExpr, evalBin, evalCast, true8, boolVal, IntTy.i32, IntTy.u8, IntTy.toInt,
      isPtr, evalBinInt, binInt, intOf, Res.bind, hw, IntTy.wrap, IntTy.modulus]

theorem guard0_spec {ty : Nat} {dr dc fwd : Int} {diag straight : Nat}
    (h : guardSpec ty dr dc fwd diag straight = 0) :
    (((diag != 0) ∧ (ty = 6 ∨ ty = 13)) ∨
     ((straight != 0) ∧ (ty = 7 ∨ ty = 14))) ∨
    ((dc = 0 ∧ dr * fwd > 0) ∧ ty = 2) := by
  unfold guardSpec at h
  dsimp at h
  split at h
  · rename_i hv
    simpa [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hv
  · rename_i hv
    omega
theorem guardSpec_le_one (ty : Nat) (dr dc fwd : Int) (diag straight : Nat) :
    guardSpec ty dr dc fwd diag straight ≤ 1 := by
  unfold guardSpec
  dsimp
  let v := (decide (diag != 0) && decide (ty = 6 ∨ ty = 13)) ||
           (decide (straight != 0) && decide (ty = 7 ∨ ty = 14)) ||
           (decide (dc = 0) && decide (dr * fwd > 0) && decide (ty = 2))
  change (if v then 0 else 1) ≤ 1
  by_cases hv : v <;> simp [hv]

theorem guardSpec_lt (ty : Nat) (dr dc fwd : Int) (diag straight : Nat) :
    guardSpec ty dr dc fwd diag straight < 2147483648 := by
  unfold guardSpec
  dsimp
  split <;> decide

theorem eve_u8_of_sig {s : State} {e : Expr} {N k : Nat}
    (h : evalSig (evalExpr Gen.prog N s e) = some (IntTy.u8, k)) :
    EvE Gen.prog s e (u8 k) := by
  apply EvE_of_eval (n := N)
  cases he : evalExpr Gen.prog N s e with
  | ok v =>
    cases v with
    | int t n =>
      simp [evalSig, he] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | ptr b o => simp [evalSig, he] at h
    | null => simp [evalSig, he] at h
    | f64 x => simp [evalSig, he] at h
  | ub => simp [evalSig, he] at h
  | timeout => simp [evalSig, he] at h

theorem eve_i32_of_sig {s : State} {e : Expr} {N k : Nat} (hk : k < 2147483648)
    (h : evalSig (evalExpr Gen.prog N s e) = some (IntTy.i32, k)) :
    EvE Gen.prog s e (i32 (k : Int)) := by
  apply EvE_of_eval (n := N)
  cases he : evalExpr Gen.prog N s e with
  | ok v =>
    cases v with
    | int t n =>
      simp [evalSig, he] at h
      rcases h with ⟨rfl, rfl⟩
      have hmod : ((n : Int) % (4294967296 : Int)).toNat = n := by
        rw [Int.emod_eq_of_lt (a := (n : Int)) (b := (4294967296 : Int)) (by omega) (by omega)]
        simp
      simpa [i32, IntTy.wrap, IntTy.modulus, IntTy.i32] using hmod.symm
    | ptr b o => simp [evalSig, he] at h
    | null => simp [evalSig, he] at h
    | f64 x => simp [evalSig, he] at h
  | ub => simp [evalSig, he] at h
  | timeout => simp [evalSig, he] at h

theorem eve_i32z_of_sig {s : State} {e : Expr} {N : Nat} {z : Int}
    (h : evalSig (evalExpr Gen.prog N s e) = some (IntTy.i32, (z % (4294967296 : Int)).toNat)) :
    EvE Gen.prog s e (i32 z) := by
  apply EvE_of_eval (n := N)
  cases he : evalExpr Gen.prog N s e with
  | ok v =>
    cases v with
    | int t n =>
      simp [evalSig, he] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | ptr b o => simp [evalSig, he] at h
    | null => simp [evalSig, he] at h
    | f64 x => simp [evalSig, he] at h
  | ub => simp [evalSig, he] at h
  | timeout => simp [evalSig, he] at h

theorem sign_diag {dr dc : Int} (habs : (if dr < 0 then -dr else dr) = (if dc < 0 then -dc else dc))
    (hdr : dr ≠ 0) :
    ((if dr > 0 then 1 else if dr < 0 then -1 else 0),
     (if dc > 0 then 1 else if dc < 0 then -1 else 0)) ∈ diagonals := by
  simp [diagonals]
  omega

theorem sign_ortho {dr dc : Int} (hzero : dr = 0 ∨ dc = 0) (hnz : dr ≠ 0 ∨ dc ≠ 0) :
    ((if dr > 0 then 1 else if dr < 0 then -1 else 0),
     (if dc > 0 then 1 else if dc < 0 then -1 else 0)) ∈ orthogonals := by
  simp [orthogonals]
  omega

theorem sign_lance {dr dc fwd : Int} (hfw : fwd = 1 ∨ fwd = -1)
    (hdc : dc = 0) (hdrfwd : dr * fwd > 0) :
    (if dr > 0 then 1 else if dr < 0 then -1 else 0) = fwd ∧
    (if dc > 0 then 1 else if dc < 0 then -1 else 0) = 0 := by
  rcases hfw with rfl | rfl <;> simp [hdc] <;> omega

theorem sq_val_eq (s : Square) : s.val = s.row * 9 + s.col := by
  have h := Nat.div_add_mod s.val 9
  dsimp [Square.row, Square.col] at *
  omega

theorem ptByCode_code (ty : PieceType) : ptByCode ty.code = ty := by cases ty <;> rfl

theorem slide_dir_in_bounds (c : Color) (ty : PieceType) (d : Int × Int)
    (h : d ∈ slideDirs c.fwd ty) :
    -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  cases c <;> cases ty <;> simp [slideDirs, diagonals, orthogonals, Color.fwd] at h ⊢
  all_goals rcases h with rfl | rfl | rfl | rfl <;> simp [Color.fwd] <;> omega

theorem offset_eq_diff {f t : Square} {a b : Int}
    (h : Square.offset f (a, b) = some t) :
    a = (t.row : Int) - f.row ∧ b = (t.col : Int) - f.col := by
  unfold Square.offset Square.mk? at h
  split at h
  · next hpos =>
      rw [Option.some.injEq] at h
      have hv : ((((f.row : Int) + a) * 9 + ((f.col : Int) + b)).toNat) = t.val := by
        simpa using congrArg Fin.val h
      have hto : ((((f.row : Int) + a) * 9 + ((f.col : Int) + b)).toNat : Int) =
          ((f.row : Int) + a) * 9 + ((f.col : Int) + b) := by
        have hnonneg : 0 ≤ ((f.row : Int) + a) * 9 + ((f.col : Int) + b) := by
          rcases hpos with ⟨hr, _, hc, _⟩
          omega
        omega
      have hvi : (((((f.row : Int) + a) * 9 + ((f.col : Int) + b)).toNat : Int)) = (t.val : Int) := by
        exact_mod_cast hv
      rw [hto] at hvi
      have htval : (t.val : Int) = (t.row : Int) * 9 + (t.col : Int) := by
        have hdm := Nat.div_add_mod t.val 9
        dsimp [Square.row, Square.col]
        omega
      rw [htval] at hvi
      have htcol_bnd : (t.col : Int) < 9 := by
        have := t.isLt
        dsimp [Square.col]
        omega
      have htrow_bnd : (t.row : Int) < 9 := by
        have := t.isLt
        dsimp [Square.row]
        omega
      constructor <;> omega
  · contradiction

end Shogi.C.Proofs
