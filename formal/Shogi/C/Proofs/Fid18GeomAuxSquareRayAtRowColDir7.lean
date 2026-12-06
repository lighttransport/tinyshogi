import Shogi.C.Proofs.Fid18Guard
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

set_option maxRecDepth 100000

theorem ray_at_rowcol_dir_7 : ∀ (f t : Square), f ≠ t →
  let dr : Int := (t.row : Int) - f.row
  let dc : Int := (t.col : Int) - f.col
  let rs : Int := if dr > 0 then 1 else if dr < 0 then -1 else 0
  let cs : Int := if dc > 0 then 1 else if dc < 0 then -1 else 0
  let k : Nat := max dr.natAbs dc.natAbs
  let dd : Nat := k - 1
  rdir (7 : Fin 8).val = (rs, cs) →
  (t.row : Int) = ((f.row : Int) + rs) + (dd : Int) * rs →
  (t.col : Int) = ((f.col : Int) + cs) + (dd : Int) * cs →
  ∀ hk : dd < (ray f (rdir (7 : Fin 8).val)).length, (ray f (rdir (7 : Fin 8).val))[dd]'hk = t
:= by decide +kernel

end Shogi.C.Proofs
