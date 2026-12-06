import Shogi.C.Proofs.FastPath
namespace Shogi.C.Proofs
variable {posBlock : Nat}
open MiniC Shogi Shogi.C Shogi.Tables

set_option maxRecDepth 100000

theorem offline_all : ∀ k : Fin 81, ∀ r : Fin 8,
    ((List.range (ray k (rdir r.val)).length).all fun i => (List.finRange 8).all fun r' =>
      r' == r || (ray ((ray k (rdir r.val)).getD i k) (rdir r'.val)).all fun x =>
        !((ray k (rdir r.val)).drop (i + 1)).contains x) = true := by
  decide +kernel

end Shogi.C.Proofs
