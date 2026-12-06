import Shogi.C.Proofs.StepPieceAttacksBase
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

theorem fid15_ev_c4_code12    (m : Mem) (dr dc fwd : Int)
    (hdr : -2147483648 ≤ dr ∧ dr < 2147483648) (hdc : -2147483648 ≤ dc ∧ dc < 2147483648)
    (hfwd : fwd = 1 ∨ fwd = -1)
    (hsdr : -8 ≤ dr ∧ dr ≤ 8) (hsdc : -8 ≤ dc ∧ dc ≤ 8) :

    EvE Gen.prog (s15s m 12 dr dc fwd) c4 (boolVal (sp4 12 dr dc fwd)) := by
  rcases hfwd with rfl | rfl
  all_goals
    have hdr_c : dr = -8 ∨ dr = -7 ∨ dr = -6 ∨ dr = -5 ∨ dr = -4 ∨ dr = -3 ∨ dr = -2 ∨ dr = -1 ∨ dr = 0 ∨ dr = 1 ∨ dr = 2 ∨ dr = 3 ∨ dr = 4 ∨ dr = 5 ∨ dr = 6 ∨ dr = 7 ∨ dr = 8 := by omega
    rcases hdr_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hdc_c : dc = -8 ∨ dc = -7 ∨ dc = -6 ∨ dc = -5 ∨ dc = -4 ∨ dc = -3 ∨ dc = -2 ∨ dc = -1 ∨ dc = 0 ∨ dc = 1 ∨ dc = 2 ∨ dc = 3 ∨ dc = 4 ∨ dc = 5 ∨ dc = 6 ∨ dc = 7 ∨ dc = 8 := by omega
      rcases hdc_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals refine EvE_of_eval (n := 20) ?_; rfl

end Shogi.C.Proofs
