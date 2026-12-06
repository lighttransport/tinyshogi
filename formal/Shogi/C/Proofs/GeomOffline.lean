import Shogi.C.Proofs.GeomOfflineDir0
import Shogi.C.Proofs.GeomOfflineDir1
import Shogi.C.Proofs.GeomOfflineDir2
import Shogi.C.Proofs.GeomOfflineDir3
import Shogi.C.Proofs.GeomOfflineDir4
import Shogi.C.Proofs.GeomOfflineDir5
import Shogi.C.Proofs.GeomOfflineDir6
import Shogi.C.Proofs.GeomOfflineDir7
namespace Shogi.C.Proofs
variable {posBlock : Nat}
open MiniC Shogi Shogi.C Shogi.Tables

set_option maxRecDepth 100000

theorem offline_all : ∀ k : Fin 81, ∀ r : Fin 8,
    ((List.range (ray k (rdir r.val)).length).all fun i => (List.finRange 8).all fun r' =>
      r' == r || (ray ((ray k (rdir r.val)).getD i k) (rdir r'.val)).all fun x =>
        !((ray k (rdir r.val)).drop (i + 1)).contains x) = true := by
  intro k r
  have hlt : r.val < 8 := r.isLt
  have hc : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hr : r = (0 : Fin 8) := Fin.ext h0
    subst hr
    exact offline_dir_0 k
  · have hr : r = (1 : Fin 8) := Fin.ext h1
    subst hr
    exact offline_dir_1 k
  · have hr : r = (2 : Fin 8) := Fin.ext h2
    subst hr
    exact offline_dir_2 k
  · have hr : r = (3 : Fin 8) := Fin.ext h3
    subst hr
    exact offline_dir_3 k
  · have hr : r = (4 : Fin 8) := Fin.ext h4
    subst hr
    exact offline_dir_4 k
  · have hr : r = (5 : Fin 8) := Fin.ext h5
    subst hr
    exact offline_dir_5 k
  · have hr : r = (6 : Fin 8) := Fin.ext h6
    subst hr
    exact offline_dir_6 k
  · have hr : r = (7 : Fin 8) := Fin.ext h7
    subst hr
    exact offline_dir_7 k

end Shogi.C.Proofs
