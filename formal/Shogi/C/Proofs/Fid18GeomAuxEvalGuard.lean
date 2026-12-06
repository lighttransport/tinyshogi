import Shogi.C.Proofs.Fid18GeomAuxEvalTy0
import Shogi.C.Proofs.Fid18GeomAuxEvalTy1
import Shogi.C.Proofs.Fid18GeomAuxEvalTy2
import Shogi.C.Proofs.Fid18GeomAuxEvalTy3
import Shogi.C.Proofs.Fid18GeomAuxEvalTy4
import Shogi.C.Proofs.Fid18GeomAuxEvalTy5
import Shogi.C.Proofs.Fid18GeomAuxEvalTy6
import Shogi.C.Proofs.Fid18GeomAuxEvalTy7
import Shogi.C.Proofs.Fid18GeomAuxEvalTy8
import Shogi.C.Proofs.Fid18GeomAuxEvalTy9
import Shogi.C.Proofs.Fid18GeomAuxEvalTy10
import Shogi.C.Proofs.Fid18GeomAuxEvalTy11
import Shogi.C.Proofs.Fid18GeomAuxEvalTy12
import Shogi.C.Proofs.Fid18GeomAuxEvalTy13
import Shogi.C.Proofs.Fid18GeomAuxEvalTy14
import Shogi.C.Proofs.Fid18GeomAuxEvalTy15
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

theorem guard_eval_finite : ∀ (ty : Fin 16) (dr' dc' : Fin 17) (fwdb : Fin 2) (diagb : Fin 2) (straightb : Fin 2),
  evalSig (evalExpr Gen.prog 12 (guardState ty.val ((dr'.val:Int)-8) ((dc'.val:Int)-8) (if fwdb.val=0 then 1 else -1) diagb.val straightb.val) guardExpr) =
    some (IntTy.i32, guardSpec ty.val ((dr'.val:Int)-8) ((dc'.val:Int)-8) (if fwdb.val=0 then 1 else -1) diagb.val straightb.val) := by
  intro ty
  have hlt : ty.val < 16 := ty.isLt
  have hc : ty.val = 0 ∨ ty.val = 1 ∨ ty.val = 2 ∨ ty.val = 3 ∨ ty.val = 4 ∨ ty.val = 5 ∨ ty.val = 6 ∨ ty.val = 7 ∨ ty.val = 8 ∨ ty.val = 9 ∨ ty.val = 10 ∨ ty.val = 11 ∨ ty.val = 12 ∨ ty.val = 13 ∨ ty.val = 14 ∨ ty.val = 15 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · exact guard_eval_ty_0 ty h0
  · exact guard_eval_ty_1 ty h1
  · exact guard_eval_ty_2 ty h2
  · exact guard_eval_ty_3 ty h3
  · exact guard_eval_ty_4 ty h4
  · exact guard_eval_ty_5 ty h5
  · exact guard_eval_ty_6 ty h6
  · exact guard_eval_ty_7 ty h7
  · exact guard_eval_ty_8 ty h8
  · exact guard_eval_ty_9 ty h9
  · exact guard_eval_ty_10 ty h10
  · exact guard_eval_ty_11 ty h11
  · exact guard_eval_ty_12 ty h12
  · exact guard_eval_ty_13 ty h13
  · exact guard_eval_ty_14 ty h14
  · exact guard_eval_ty_15 ty h15

end Shogi.C.Proofs
