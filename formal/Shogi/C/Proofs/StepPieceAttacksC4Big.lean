import Shogi.C.Proofs.StepPieceAttacksBase
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

theorem fid15_ev_c4_big (code : Nat) (m : Mem) (hcode : code < 128) (hbig : 15 ≤ code)
    (dr dc fwd : Int)
    (hdr : -2147483648 ≤ dr ∧ dr < 2147483648) (hdc : -2147483648 ≤ dc ∧ dc < 2147483648)
    (hfwd : fwd = 1 ∨ fwd = -1)
    (hsdr : -8 ≤ dr ∧ dr ≤ 8) (hsdc : -8 ≤ dc ∧ dc ≤ 8) :
    EvE Gen.prog (s15s m code dr dc fwd) c4 (boolVal (sp4 code dr dc fwd)) := by
  refine EvE_of_eval (n := 20) ?_
  simp [sp4, c4, s15s, evalExpr, evalBin, evalBinInt, binInt,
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
