import Shogi.C.Proofs.Fid18Guard
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

set_option maxRecDepth 100000

theorem ray_at_to_finite : ∀ (f t : Square), f ≠ t →
  let dr : Int := (t.row : Int) - f.row
  let dc : Int := (t.col : Int) - f.col
  let rs : Int := if dr > 0 then 1 else if dr < 0 then -1 else 0
  let cs : Int := if dc > 0 then 1 else if dc < 0 then -1 else 0
  let k : Nat := max dr.natAbs dc.natAbs
  let d : Nat := k - 1
  ((if dr < 0 then -dr else dr) = (if dc < 0 then -dc else dc) ∧ dr ≠ 0) ∨
  (dr = 0 ∧ dc ≠ 0) ∨ (dc = 0 ∧ dr ≠ 0) →
  ∀ r : Fin 8, rdir r.val = (rs, cs) → (ray f (rdir r.val))[d]? = some t
:= by decide +kernel

end Shogi.C.Proofs
