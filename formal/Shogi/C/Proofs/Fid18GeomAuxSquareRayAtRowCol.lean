import Shogi.C.Proofs.Fid18GeomAuxSquareRayAtRowColDir0
import Shogi.C.Proofs.Fid18GeomAuxSquareRayAtRowColDir1
import Shogi.C.Proofs.Fid18GeomAuxSquareRayAtRowColDir2
import Shogi.C.Proofs.Fid18GeomAuxSquareRayAtRowColDir3
import Shogi.C.Proofs.Fid18GeomAuxSquareRayAtRowColDir4
import Shogi.C.Proofs.Fid18GeomAuxSquareRayAtRowColDir5
import Shogi.C.Proofs.Fid18GeomAuxSquareRayAtRowColDir6
import Shogi.C.Proofs.Fid18GeomAuxSquareRayAtRowColDir7
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

set_option maxRecDepth 100000

theorem ray_at_of_rowcol : ∀ (f t : Square), f ≠ t →
  ∀ r : Fin 8,
  let dr : Int := (t.row : Int) - f.row
  let dc : Int := (t.col : Int) - f.col
  let rs : Int := if dr > 0 then 1 else if dr < 0 then -1 else 0
  let cs : Int := if dc > 0 then 1 else if dc < 0 then -1 else 0
  let k : Nat := max dr.natAbs dc.natAbs
  let d : Nat := k - 1
  rdir r.val = (rs, cs) →
  (t.row : Int) = ((f.row : Int) + rs) + (d : Int) * rs →
  (t.col : Int) = ((f.col : Int) + cs) + (d : Int) * cs →
  ∀ hk : d < (ray f (rdir r.val)).length, (ray f (rdir r.val))[d]'hk = t
:= by
  intro f t hf r
  dsimp only
  intro hrdir hrow hcol
  have hlt : r.val < 8 := r.isLt
  have hc : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hr : r = (0 : Fin 8) := Fin.ext h0
    subst hr
    exact ray_at_rowcol_dir_0 f t hf hrdir hrow hcol
  · have hr : r = (1 : Fin 8) := Fin.ext h1
    subst hr
    exact ray_at_rowcol_dir_1 f t hf hrdir hrow hcol
  · have hr : r = (2 : Fin 8) := Fin.ext h2
    subst hr
    exact ray_at_rowcol_dir_2 f t hf hrdir hrow hcol
  · have hr : r = (3 : Fin 8) := Fin.ext h3
    subst hr
    exact ray_at_rowcol_dir_3 f t hf hrdir hrow hcol
  · have hr : r = (4 : Fin 8) := Fin.ext h4
    subst hr
    exact ray_at_rowcol_dir_4 f t hf hrdir hrow hcol
  · have hr : r = (5 : Fin 8) := Fin.ext h5
    subst hr
    exact ray_at_rowcol_dir_5 f t hf hrdir hrow hcol
  · have hr : r = (6 : Fin 8) := Fin.ext h6
    subst hr
    exact ray_at_rowcol_dir_6 f t hf hrdir hrow hcol
  · have hr : r = (7 : Fin 8) := Fin.ext h7
    subst hr
    exact ray_at_rowcol_dir_7 f t hf hrdir hrow hcol

end Shogi.C.Proofs
