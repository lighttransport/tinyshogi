import Shogi.C.Proofs.StepPieceAttacksBase
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

theorem fid15_ev_c4_code13    (m : Mem) (dr dc fwd : Int)
    (hdr : -2147483648 ≤ dr ∧ dr < 2147483648) (hdc : -2147483648 ≤ dc ∧ dc < 2147483648)
    (hfwd : fwd = 1 ∨ fwd = -1)
    (hsdr : -8 ≤ dr ∧ dr ≤ 8) (hsdc : -8 ≤ dc ∧ dc ≤ 8) :

    EvE Gen.prog (s15s m 13 dr dc fwd) c4 (boolVal (sp4 13 dr dc fwd)) := by
  refine EvE_of_eval (n := 20) ?_
  simp [sp4, c4, s15s, evalExpr, evalBin, evalBinInt, binInt,
    intOf, isPtr, evalUn, evalCast, IntTy.wrap, IntTy.modulus, i8, i32, u32, u32,
    IntTy.i8, IntTy.i32, IntTy.u32, boolVal, truthy, Res.bind_eq,
    show (2 : Nat) ^ IntTy.i8.width = 256 by rfl, show IntTy.i8.signed = true by rfl]

end Shogi.C.Proofs
