import Shogi.C.Proofs.Fid18GeomAuxDefs
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem guard_eval_ty_14 (ty : Fin 16) (h : ty.val = 14) :
    ∀ (dr' dc' : Fin 17) (fwdb : Fin 2) (diagb : Fin 2) (straightb : Fin 2),
  evalSig (evalExpr Gen.prog 12 (guardState ty.val ((dr'.val:Int)-8) ((dc'.val:Int)-8) (if fwdb.val=0 then 1 else -1) diagb.val straightb.val) guardExpr) =
    some (IntTy.i32, guardSpec ty.val ((dr'.val:Int)-8) ((dc'.val:Int)-8) (if fwdb.val=0 then 1 else -1) diagb.val straightb.val) := by
  intro dr' dc' fwdb diagb straightb
  rw [h]
  decide +kernel +revert

end Shogi.C.Proofs
