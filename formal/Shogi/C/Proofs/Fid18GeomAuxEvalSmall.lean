import Shogi.C.Proofs.Fid18GeomAuxDefs
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

set_option maxRecDepth 100000

theorem set15_eval_finite : ∀ (dr' dc' : Fin 17),
  evalSig (evalExpr Gen.prog 10 (sTest ((dr'.val : Int) - 8) ((dc'.val : Int) - 8)) set15expr) =
    some (IntTy.u8, if absI ((dr'.val : Int) - 8) = absI ((dc'.val : Int) - 8) then 1 else 0) := by
  decide +kernel


theorem set16_eval_finite : ∀ (dr' dc' : Fin 17),
  evalSig (evalExpr Gen.prog 10 (sTest ((dr'.val : Int) - 8) ((dc'.val : Int) - 8)) set16expr) =
    some (IntTy.u8, if ((dr'.val : Int) - 8 = 0 ∨ (dc'.val : Int) - 8 = 0) then 1 else 0) := by
  decide +kernel

theorem sign_eval_finite : ∀ z : Fin 17,
    evalSig (evalExpr Gen.prog 8 (sSign ((z.val : Int) - 8)) (signExpr 6)) =
      some (IntTy.i32, ((if ((z.val : Int) - 8) > 0 then (1 : Int)
        else if ((z.val : Int) - 8) < 0 then (-1 : Int) else 0) % (4294967296 : Int)).toNat) := by
  decide +kernel

end Shogi.C.Proofs
