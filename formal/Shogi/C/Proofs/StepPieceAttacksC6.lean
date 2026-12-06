import Shogi.C.Proofs.StepPieceAttacksBase
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

theorem fid15_ev_c6 (code : Nat) (m : Mem) (hcode : code < 128) (dr dc fwd : Int)
    (hdr : -2147483648 ≤ dr ∧ dr < 2147483648) (hdc : -2147483648 ≤ dc ∧ dc < 2147483648)
    (hfwd : fwd = 1 ∨ fwd = -1)
    (hsdr : -8 ≤ dr ∧ dr ≤ 8) (hsdc : -8 ≤ dc ∧ dc ≤ 8) :
    EvE Gen.prog (s15s m code dr dc fwd) c6 (boolVal (sp6 code dr dc fwd)) := by
  have hc : code = 0 ∨ code = 1 ∨ code = 2 ∨ code = 3 ∨ code = 4 ∨ code = 5 ∨ code = 6 ∨ code = 7 ∨ code = 8 ∨ code = 9 ∨ code = 10 ∨ code = 11 ∨ code = 12 ∨ code = 13 ∨ code = 14 ∨ 15 ≤ code := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · rcases hfwd with rfl | rfl
    all_goals
      have hdr_c : dr = -8 ∨ dr = -7 ∨ dr = -6 ∨ dr = -5 ∨ dr = -4 ∨ dr = -3 ∨ dr = -2 ∨ dr = -1 ∨ dr = 0 ∨ dr = 1 ∨ dr = 2 ∨ dr = 3 ∨ dr = 4 ∨ dr = 5 ∨ dr = 6 ∨ dr = 7 ∨ dr = 8 := by omega
      rcases hdr_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have hdc_c : dc = -8 ∨ dc = -7 ∨ dc = -6 ∨ dc = -5 ∨ dc = -4 ∨ dc = -3 ∨ dc = -2 ∨ dc = -1 ∨ dc = 0 ∨ dc = 1 ∨ dc = 2 ∨ dc = 3 ∨ dc = 4 ∨ dc = 5 ∨ dc = 6 ∨ dc = 7 ∨ dc = 8 := by omega
        rcases hdc_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals refine EvE_of_eval (n := 20) ?_; rfl
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
  · refine EvE_of_eval (n := 20) ?_
    simp [sp6, c6, s15s, evalExpr, evalBin, evalBinInt, binInt,
      intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
      IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
      show code ≠ 1 by omega,
      show code ≠ 3 by omega,
      show code ≠ 4 by omega,
      show code ≠ 5 by omega,
      show code ≠ 9 by omega,
      show code ≠ 10 by omega,
      show code ≠ 11 by omega,
      show code ≠ 12 by omega,
      show code ≠ 8 by omega,
      show code ≠ 13 by omega,
      show code ≠ 14 by omega,
      show code % 4294967296 = code by omega, show code % 256 = code by omega,
      i8_toInt_wrap code hcode, fid15_i8_int code hcode,
      show (code : Int) % 256 = code by rw [Int.emod_eq_of_lt (by omega) (by omega)],
      show (code : Int) % 4294967296 = code by rw [Int.emod_eq_of_lt (by omega) (by omega)],
      show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]
end Shogi.C.Proofs