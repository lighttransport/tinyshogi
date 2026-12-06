import Shogi.C.Proofs.Fid18Guard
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
:= by decide +kernel

end Shogi.C.Proofs
