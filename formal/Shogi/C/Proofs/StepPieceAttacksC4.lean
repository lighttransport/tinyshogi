import Shogi.C.Proofs.StepPieceAttacksC4Code0
import Shogi.C.Proofs.StepPieceAttacksC4Code1
import Shogi.C.Proofs.StepPieceAttacksC4Code2
import Shogi.C.Proofs.StepPieceAttacksC4Code3
import Shogi.C.Proofs.StepPieceAttacksC4Code4
import Shogi.C.Proofs.StepPieceAttacksC4Code5
import Shogi.C.Proofs.StepPieceAttacksC4Code6
import Shogi.C.Proofs.StepPieceAttacksC4Code7
import Shogi.C.Proofs.StepPieceAttacksC4Code8
import Shogi.C.Proofs.StepPieceAttacksC4Code9
import Shogi.C.Proofs.StepPieceAttacksC4Code10
import Shogi.C.Proofs.StepPieceAttacksC4Code11
import Shogi.C.Proofs.StepPieceAttacksC4Code12
import Shogi.C.Proofs.StepPieceAttacksC4Code13
import Shogi.C.Proofs.StepPieceAttacksC4Code14
import Shogi.C.Proofs.StepPieceAttacksC4Big
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

theorem fid15_ev_c4 (code : Nat) (m : Mem) (hcode : code < 128) (dr dc fwd : Int)
    (hdr : -2147483648 ≤ dr ∧ dr < 2147483648) (hdc : -2147483648 ≤ dc ∧ dc < 2147483648)
    (hfwd : fwd = 1 ∨ fwd = -1)
    (hsdr : -8 ≤ dr ∧ dr ≤ 8) (hsdc : -8 ≤ dc ∧ dc ≤ 8) :
    EvE Gen.prog (s15s m code dr dc fwd) c4 (boolVal (sp4 code dr dc fwd)) := by
  have hc : code = 0 ∨ code = 1 ∨ code = 2 ∨ code = 3 ∨ code = 4 ∨ code = 5 ∨ code = 6 ∨ code = 7 ∨ code = 8 ∨ code = 9 ∨ code = 10 ∨ code = 11 ∨ code = 12 ∨ code = 13 ∨ code = 14 ∨ 15 ≤ code := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
  · exact fid15_ev_c4_code0 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code1 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code2 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code3 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code4 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code5 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code6 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code7 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code8 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code9 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code10 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code11 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code12 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code13 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_code14 m dr dc fwd hdr hdc hfwd hsdr hsdc
  · exact fid15_ev_c4_big code m hcode hbig dr dc fwd hdr hdc hfwd hsdr hsdc

end Shogi.C.Proofs
