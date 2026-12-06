import Shogi.C.Proofs.FastPath
namespace Shogi.C.Proofs
variable {posBlock : Nat}
open MiniC Shogi Shogi.C Shogi.Tables

set_option maxRecDepth 100000

theorem offline_dir_3 : ∀ k : Fin 81,
    ((List.range (ray k (rdir (3 : Fin 8).val)).length).all fun i => (List.finRange 8).all fun r' =>
      r' == (3 : Fin 8) || (ray ((ray k (rdir (3 : Fin 8).val)).getD i k) (rdir r'.val)).all fun x =>
        !((ray k (rdir (3 : Fin 8).val)).drop (i + 1)).contains x) = true := by
  decide +kernel

end Shogi.C.Proofs
