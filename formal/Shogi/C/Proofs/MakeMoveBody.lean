/-
  R5 fid 41: expose the tail of `shogi_make_move_internal.body` after the
  early-reject `ite`, so the success-path store sequence can be proved in
  named pieces. The tail is the literal C body remainder (generated).
-/
import Shogi.C.Proofs.MakeMoveTail
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

/-- The body of `shogi_make_move_internal` after the early-reject `ite`. -/
def mmTail : Stmt :=
  (.seq (.set 5 (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.seq (.set 6 (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 255))) (.const (.int ⟨32, true⟩ 0))))) (.seq (.set 8 (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))) (.seq (.ite (.var 6) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 9 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))) (.seq (.seq (.call (some 11) 13 [(.var 9)]) (.set 10 (.var 11))) (.seq (.ite (.lor (.lor (.lor (.bin .lt (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 0)))) (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 18)))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.call (some 12) 0 [(.var 5), (.var 9)]) (.set 7 (.var 12))) (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.var 13) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1) (.cast ⟨8, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 1)))))))))))) (.seq (.ite (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 81))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1))) (.seq (.seq (.call (some 15) 2 [(.var 7)]) (.set 14 (.var 15))) (.seq (.seq (.ite (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (.set 17 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.var 16))))))) (.ite (.var 17) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.ite (.land (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))) (.const (.int ⟨32, true⟩ 0))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.ite (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.seq (.call (some 18) 5 [(.var 14)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 18)) (.set 24 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) (.seq (.call (some 20) 11 [(.var 5), (.var 19)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 20)) (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) (.seq (.call (some 22) 11 [(.var 5), (.var 21)]) (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22)))))) (.set 23 (.const (.int ⟨32, true⟩ 0)))) (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))))))) (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))))) (.set 25 (.const (.int ⟨32, true⟩ 0)))) (.ite (.var 25) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.set 26 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.seq (.set 27 (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29))) (.seq (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (.set 31 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 30) 0 [(.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)]) (.set 31 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.cast ⟨32, true⟩ (.var 30))))))) (.ite (.lor (.var 31) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.seq (.call (some 32) 4 [(.var 28)]) (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33)))) (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 18)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8)))))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))) .skip) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.set 34 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.var 34) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.bin .add (some ⟨32, false⟩) (.var 34) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1) (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 1))))))) .skip) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1) (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))))))))))))))))) (.seq (.ite (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (.seq (.seq (.call (some 36) 2 [(.var 7)]) (.set 35 (.var 36))) (.seq (.seq (.call (some 37) 5 [(.var 35)]) (.ite (.un .lnot ⟨32, true⟩ (.var 37)) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.call (some 38) 6 [(.var 35)]) (.seq (.call (some 39) 0 [(.var 5), (.var 38)]) (.set 7 (.var 39)))))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8)))))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1) (.var 7)) (.seq (.seq (.call (some 40) 2 [(.var 7)]) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 40)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.load (.int ⟨8, false⟩) (.field (.var 1) 1))) .skip)) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 96) (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 100) (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100))) (.const (.int ⟨32, false⟩ 1))))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 8)) (.seq (.ite (.land (.cast ⟨32, true⟩ (.var 3)) (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096))))) (.seq (.seq (.set 42 (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 41080) (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 42)) (.const (.int ⟨64, false⟩ 1))))) (.set 41 (.var 42)))) (.seq (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.var 41) 8) (.load (.int ⟨64, false⟩) (.field (.var 0) 104))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.var 41) 1) (.cast ⟨8, false⟩ (.var 5))) (.seq (.ite (.cast ⟨32, true⟩ (.var 2)) (.seq (.call (some 43) 21 [(.var 0), (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43))))) (.set 44 (.const (.int ⟨32, true⟩ 0)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 36984) (.var 41) 1) (.cast ⟨8, false⟩ (.cond (.var 44) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))) .skip) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))))))))))))

/-- `shogi_make_move_internal.body` decomposes as prologue + early-reject
    `ite` + `mmTail`. -/
theorem mm_body_decomp :
    Gen.shogi_make_move_internal.body =
      .seq (.set 4 (.var 1)) (.seq (.alloc 1 5)
        (.seq (.memcpy (.var 1) (.var 4) (.const (.int ⟨64, false⟩ 5)))
          (.seq makeMoveEarlyIte mmTail))) := rfl


/-- `mmTail` after its first statement. -/
def mmTail2 : Stmt :=
  (.seq (.set 6 (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 255))) (.const (.int ⟨32, true⟩ 0))))) (.seq (.set 8 (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))) (.seq (.ite (.var 6) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 9 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))) (.seq (.seq (.call (some 11) 13 [(.var 9)]) (.set 10 (.var 11))) (.seq (.ite (.lor (.lor (.lor (.bin .lt (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 0)))) (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 18)))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.call (some 12) 0 [(.var 5), (.var 9)]) (.set 7 (.var 12))) (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.var 13) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1) (.cast ⟨8, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 1)))))))))))) (.seq (.ite (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 81))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1))) (.seq (.seq (.call (some 15) 2 [(.var 7)]) (.set 14 (.var 15))) (.seq (.seq (.ite (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (.set 17 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.var 16))))))) (.ite (.var 17) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.ite (.land (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))) (.const (.int ⟨32, true⟩ 0))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.ite (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.seq (.call (some 18) 5 [(.var 14)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 18)) (.set 24 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) (.seq (.call (some 20) 11 [(.var 5), (.var 19)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 20)) (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) (.seq (.call (some 22) 11 [(.var 5), (.var 21)]) (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22)))))) (.set 23 (.const (.int ⟨32, true⟩ 0)))) (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))))))) (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))))) (.set 25 (.const (.int ⟨32, true⟩ 0)))) (.ite (.var 25) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.set 26 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.seq (.set 27 (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29))) (.seq (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (.set 31 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 30) 0 [(.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)]) (.set 31 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.cast ⟨32, true⟩ (.var 30))))))) (.ite (.lor (.var 31) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.seq (.call (some 32) 4 [(.var 28)]) (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33)))) (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 18)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8)))))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))) .skip) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.set 34 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.var 34) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.bin .add (some ⟨32, false⟩) (.var 34) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1) (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 1))))))) .skip) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1) (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))))))))))))))))) (.seq (.ite (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (.seq (.seq (.call (some 36) 2 [(.var 7)]) (.set 35 (.var 36))) (.seq (.seq (.call (some 37) 5 [(.var 35)]) (.ite (.un .lnot ⟨32, true⟩ (.var 37)) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.call (some 38) 6 [(.var 35)]) (.seq (.call (some 39) 0 [(.var 5), (.var 38)]) (.set 7 (.var 39)))))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8)))))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1) (.var 7)) (.seq (.seq (.call (some 40) 2 [(.var 7)]) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 40)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.load (.int ⟨8, false⟩) (.field (.var 1) 1))) .skip)) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 96) (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 100) (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100))) (.const (.int ⟨32, false⟩ 1))))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 8)) (.seq (.ite (.land (.cast ⟨32, true⟩ (.var 3)) (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096))))) (.seq (.seq (.set 42 (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 41080) (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 42)) (.const (.int ⟨64, false⟩ 1))))) (.set 41 (.var 42)))) (.seq (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.var 41) 8) (.load (.int ⟨64, false⟩) (.field (.var 0) 104))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.var 41) 1) (.cast ⟨8, false⟩ (.var 5))) (.seq (.ite (.cast ⟨32, true⟩ (.var 2)) (.seq (.call (some 43) 21 [(.var 0), (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43))))) (.set 44 (.const (.int ⟨32, true⟩ 0)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 36984) (.var 41) 1) (.cast ⟨8, false⟩ (.cond (.var 44) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))) .skip) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))))))))))))))))

/-- `mmTail` decomposes into the side-read `set 5` and `mmTail2`. -/
theorem mmTail_decomp :
    mmTail = .seq (.set 5 (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) mmTail2 := rfl

/-- The first tail statement (`set 5`, reading the side) executes. -/
theorem exec_mmSideSet {s : State} {sv : Nat}
    (h : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 sv)) :
    ExS Gen.prog s (.set 5 (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      .normal { s with locals := s.locals.upd 5 (u32 sv) } :=
  ExS.set h

/-- `mmTail` executes: read the side, then run `mmTail2`. -/
theorem exec_mmTail_side {s : State} {sv : Nat} {r : Outcome} {sF : State}
    (h : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 sv))
    (hrest : ExS Gen.prog { s with locals := s.locals.upd 5 (u32 sv) } mmTail2 r sF) :
    ExS Gen.prog s mmTail r sF := by
  rw [mmTail_decomp]
  exact ExS.seq (exec_mmSideSet h) hrest

/-- `mmTail3`. -/
def mmTail3 : Stmt :=
  (.seq (.set 8 (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))) (.seq (.ite (.var 6) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 9 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))) (.seq (.seq (.call (some 11) 13 [(.var 9)]) (.set 10 (.var 11))) (.seq (.ite (.lor (.lor (.lor (.bin .lt (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 0)))) (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 18)))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.call (some 12) 0 [(.var 5), (.var 9)]) (.set 7 (.var 12))) (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.var 13) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1) (.cast ⟨8, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 1)))))))))))) (.seq (.ite (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 81))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1))) (.seq (.seq (.call (some 15) 2 [(.var 7)]) (.set 14 (.var 15))) (.seq (.seq (.ite (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (.set 17 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.var 16))))))) (.ite (.var 17) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.ite (.land (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))) (.const (.int ⟨32, true⟩ 0))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.ite (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.seq (.call (some 18) 5 [(.var 14)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 18)) (.set 24 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) (.seq (.call (some 20) 11 [(.var 5), (.var 19)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 20)) (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) (.seq (.call (some 22) 11 [(.var 5), (.var 21)]) (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22)))))) (.set 23 (.const (.int ⟨32, true⟩ 0)))) (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))))))) (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))))) (.set 25 (.const (.int ⟨32, true⟩ 0)))) (.ite (.var 25) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.set 26 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.seq (.set 27 (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29))) (.seq (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (.set 31 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 30) 0 [(.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)]) (.set 31 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.cast ⟨32, true⟩ (.var 30))))))) (.ite (.lor (.var 31) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.seq (.call (some 32) 4 [(.var 28)]) (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33)))) (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 18)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8)))))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))) .skip) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.set 34 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.var 34) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.bin .add (some ⟨32, false⟩) (.var 34) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1) (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 1))))))) .skip) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1) (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))))))))))))))))) (.seq (.ite (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (.seq (.seq (.call (some 36) 2 [(.var 7)]) (.set 35 (.var 36))) (.seq (.seq (.call (some 37) 5 [(.var 35)]) (.ite (.un .lnot ⟨32, true⟩ (.var 37)) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.call (some 38) 6 [(.var 35)]) (.seq (.call (some 39) 0 [(.var 5), (.var 38)]) (.set 7 (.var 39)))))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8)))))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1) (.var 7)) (.seq (.seq (.call (some 40) 2 [(.var 7)]) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 40)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.load (.int ⟨8, false⟩) (.field (.var 1) 1))) .skip)) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 96) (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 100) (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100))) (.const (.int ⟨32, false⟩ 1))))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 8)) (.seq (.ite (.land (.cast ⟨32, true⟩ (.var 3)) (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096))))) (.seq (.seq (.set 42 (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 41080) (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 42)) (.const (.int ⟨64, false⟩ 1))))) (.set 41 (.var 42)))) (.seq (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.var 41) 8) (.load (.int ⟨64, false⟩) (.field (.var 0) 104))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.var 41) 1) (.cast ⟨8, false⟩ (.var 5))) (.seq (.ite (.cast ⟨32, true⟩ (.var 2)) (.seq (.call (some 43) 21 [(.var 0), (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43))))) (.set 44 (.const (.int ⟨32, true⟩ 0)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 36984) (.var 41) 1) (.cast ⟨8, false⟩ (.cond (.var 44) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))) .skip) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))))))))))

/-- `mmTail4`. -/
def mmTail4 : Stmt :=
  (.seq (.ite (.var 6) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 9 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))) (.seq (.seq (.call (some 11) 13 [(.var 9)]) (.set 10 (.var 11))) (.seq (.ite (.lor (.lor (.lor (.bin .lt (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 0)))) (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 18)))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.call (some 12) 0 [(.var 5), (.var 9)]) (.set 7 (.var 12))) (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.var 13) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1) (.cast ⟨8, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 1)))))))))))) (.seq (.ite (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 81))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1))) (.seq (.seq (.call (some 15) 2 [(.var 7)]) (.set 14 (.var 15))) (.seq (.seq (.ite (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (.set 17 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.var 16))))))) (.ite (.var 17) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.ite (.land (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))) (.const (.int ⟨32, true⟩ 0))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.ite (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.seq (.call (some 18) 5 [(.var 14)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 18)) (.set 24 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) (.seq (.call (some 20) 11 [(.var 5), (.var 19)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 20)) (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) (.seq (.call (some 22) 11 [(.var 5), (.var 21)]) (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22)))))) (.set 23 (.const (.int ⟨32, true⟩ 0)))) (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))))))) (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))))) (.set 25 (.const (.int ⟨32, true⟩ 0)))) (.ite (.var 25) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.set 26 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.seq (.set 27 (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29))) (.seq (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (.set 31 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 30) 0 [(.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)]) (.set 31 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.cast ⟨32, true⟩ (.var 30))))))) (.ite (.lor (.var 31) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.seq (.call (some 32) 4 [(.var 28)]) (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33)))) (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 18)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8)))))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))) .skip) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.set 34 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.var 34) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.bin .add (some ⟨32, false⟩) (.var 34) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1) (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 1))))))) .skip) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1) (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))))))))))))))))) (.seq (.ite (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (.seq (.seq (.call (some 36) 2 [(.var 7)]) (.set 35 (.var 36))) (.seq (.seq (.call (some 37) 5 [(.var 35)]) (.ite (.un .lnot ⟨32, true⟩ (.var 37)) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.call (some 38) 6 [(.var 35)]) (.seq (.call (some 39) 0 [(.var 5), (.var 38)]) (.set 7 (.var 39)))))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8)))))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1) (.var 7)) (.seq (.seq (.call (some 40) 2 [(.var 7)]) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 40)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.load (.int ⟨8, false⟩) (.field (.var 1) 1))) .skip)) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 96) (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 100) (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100))) (.const (.int ⟨32, false⟩ 1))))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 8)) (.seq (.ite (.land (.cast ⟨32, true⟩ (.var 3)) (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096))))) (.seq (.seq (.set 42 (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 41080) (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 42)) (.const (.int ⟨64, false⟩ 1))))) (.set 41 (.var 42)))) (.seq (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.var 41) 8) (.load (.int ⟨64, false⟩) (.field (.var 0) 104))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.var 41) 1) (.cast ⟨8, false⟩ (.var 5))) (.seq (.ite (.cast ⟨32, true⟩ (.var 2)) (.seq (.call (some 43) 21 [(.var 0), (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43))))) (.set 44 (.const (.int ⟨32, true⟩ 0)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 36984) (.var 41) 1) (.cast ⟨8, false⟩ (.cond (.var 44) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))) .skip) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))))))))))))))

/-- `mmTail2 = .seq (set 6 is_drop) mmTail3`. -/
theorem mmTail2_decomp : mmTail2 = .seq (.set 6 (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 255))) (.const (.int ⟨32, true⟩ 0))))) mmTail3 := rfl

/-- `mmTail3 = .seq (set 8 next_hash) mmTail4`. -/
theorem mmTail3_decomp : mmTail3 = .seq (.set 8 (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))) mmTail4 := rfl

/-- Reading the `from` field (offset 0) of the encoded move block, as `u8`.
    Counterpart of `ev_move_to`; used by the `set 6` (`is_drop`) step. -/
theorem ev_move_from {s : State} {moveBlock : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hlen : 1 ≤ Bmove.length) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0))
      (.int IntTy.u8 (Bmove.getD 0 0).toNat) := by
  have hp : EvE Gen.prog s (.field (.var 1) 0) (.ptr moveBlock 0) :=
    EvE.field (EvE.var hl1) (by
      have h : (0 : Nat) + 0 ≤ Bmove.length := by omega
      simp [ptrAddN, posPtr', hmove, h])
  apply EvE.load hp
  cases Bmove with
  | nil => simp at hlen
  | cons b0 rest =>
    have h1 : (0 : Nat) + 1 ≤ (b0 :: rest).length := by simp
    simp [load, readBytes, Ty.size, IntTy.bytes, IntTy.u8, hmove, h1, decodeLE, List.getD]


/-- The `set 6` (`is_drop`) statement executes; `is_drop = (from == 255)`. -/
theorem exec_mmIsDrop {s : State} {moveBlock : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hlen : 1 ≤ Bmove.length) :
    ExS Gen.prog s (.set 6 (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 255))) (.const (.int ⟨32, true⟩ 0)))))
      .normal { s with locals := s.locals.upd 6 (u8 (if (Bmove.getD 0 0).toNat = 255 then 1 else 0)) } := by
  refine ExS.set ?_
  have hload := ev_move_from hl1 hmove hlen
  have hcast : EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0)))
      (.int IntTy.i32 (Bmove.getD 0 0).toNat) := by
    apply EvE.cast hload
    simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus]
  have heq : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0)))
      (.const (.int ⟨32, true⟩ 255))) (boolVal ((Bmove.getD 0 0).toNat = 255)) := by
    apply EvE.bin hcast (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus, boolVal, decide_eq_true_eq]
    have hbig : ¬ (2147483648 ≤ (Bmove[0]?.getD 0).toNat) := by
      have : ((Bmove[0]?.getD 0).toNat) < 256 := by
        simpa [List.getD_eq_getElem?_getD] using (UInt8.toNat_lt (Bmove.getD 0 0))
      omega
    rw [if_neg hbig]
    by_cases h : (Bmove[0]?.getD 0).toNat = 255
    · simp [h]
    · simp [h, show ¬ ((↑((Bmove[0]?.getD 0).toNat)) : Int) = 255 by omega]
  have hne : EvE Gen.prog s (.bin .ne (some ⟨32, true⟩)
      (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0)))
        (.const (.int ⟨32, true⟩ 255)))
      (.const (.int ⟨32, true⟩ 0))) (boolVal ((Bmove.getD 0 0).toNat = 255)) := by
    apply EvE.bin heq (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus, boolVal, decide_eq_true_eq]
    by_cases h : (Bmove[0]?.getD 0).toNat = 255 <;> simp [h]
  apply EvE.cast hne
  simp [evalCast, u8, IntTy.u8, IntTy.i32, IntTy.modulus, IntTy.toInt, IntTy.wrap, boolVal]
  by_cases h : (Bmove[0]?.getD 0).toNat = 255 <;> simp [h]

/-- `mmTail2` executes: read `is_drop`, then run `mmTail3`. -/
theorem exec_mmTail2 {s : State} {moveBlock : Nat} {Bmove : Block} {r : Outcome} {sF : State}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hlen : 1 ≤ Bmove.length)
    (hrest : ExS Gen.prog
      { s with locals := s.locals.upd 6 (u8 (if (Bmove.getD 0 0).toNat = 255 then 1 else 0)) }
      mmTail3 r sF) :
    ExS Gen.prog s mmTail2 r sF := by
  rw [mmTail2_decomp]
  exact ExS.seq (exec_mmIsDrop hl1 hmove hlen) hrest


/-- The `set 8` (`next_hash = hash ^^^ side key`) statement executes. -/
theorem exec_mmHash {s : State} {h g : Nat}
    (hhash : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglob : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hh : h < 2 ^ 64) (hg : g < 2 ^ 64) :
    ExS Gen.prog s (.set 8 (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0)))))
      .normal { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) } := by
  refine ExS.set ?_
  apply EvE.bin hhash hglob
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, IntTy.toInt,
    Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hg, Nat.xor_lt_two_pow hh hg]

/-- `mmTail3` executes: compute `next_hash`, then run `mmTail4`. -/
theorem exec_mmTail3 {s : State} {h g : Nat} {r : Outcome} {sF : State}
    (hhash : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglob : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hh : h < 2 ^ 64) (hg : g < 2 ^ 64)
    (hrest : ExS Gen.prog { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) } mmTail4 r sF) :
    ExS Gen.prog s mmTail3 r sF := by
  rw [mmTail3_decomp]
  exact ExS.seq (exec_mmHash hhash hglob hh hg) hrest

/-- `bDrop`. -/
def bDrop : Stmt :=
  (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 9 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))) (.seq (.seq (.call (some 11) 13 [(.var 9)]) (.set 10 (.var 11))) (.seq (.ite (.lor (.lor (.lor (.bin .lt (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 0)))) (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 18)))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.call (some 12) 0 [(.var 5), (.var 9)]) (.set 7 (.var 12))) (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.var 13) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1) (.cast ⟨8, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 1))))))))))))

/-- `bNormal`. -/
def bNormal : Stmt :=
  (.seq (.ite (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 81))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1))) (.seq (.seq (.call (some 15) 2 [(.var 7)]) (.set 14 (.var 15))) (.seq (.seq (.ite (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (.set 17 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.var 16))))))) (.ite (.var 17) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.ite (.land (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))) (.const (.int ⟨32, true⟩ 0))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) (.seq (.seq (.ite (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.seq (.call (some 18) 5 [(.var 14)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 18)) (.set 24 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) (.seq (.call (some 20) 11 [(.var 5), (.var 19)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 20)) (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) (.seq (.call (some 22) 11 [(.var 5), (.var 21)]) (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22)))))) (.set 23 (.const (.int ⟨32, true⟩ 0)))) (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))))))) (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))))) (.set 25 (.const (.int ⟨32, true⟩ 0)))) (.ite (.var 25) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.set 26 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.seq (.set 27 (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29))) (.seq (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (.set 31 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 30) 0 [(.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)]) (.set 31 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.cast ⟨32, true⟩ (.var 30))))))) (.ite (.lor (.var 31) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.seq (.call (some 32) 4 [(.var 28)]) (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33)))) (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 18)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8)))))) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))) .skip) (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.set 34 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.var 34) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.bin .add (some ⟨32, false⟩) (.var 34) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1) (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 1))))))) .skip) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1) (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))))))))))))))))

/-- `mmTail5`. -/
def mmTail5 : Stmt :=
  (.seq (.ite (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (.seq (.seq (.call (some 36) 2 [(.var 7)]) (.set 35 (.var 36))) (.seq (.seq (.call (some 37) 5 [(.var 35)]) (.ite (.un .lnot ⟨32, true⟩ (.var 37)) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.call (some 38) 6 [(.var 35)]) (.seq (.call (some 39) 0 [(.var 5), (.var 38)]) (.set 7 (.var 39)))))) .skip) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8)))))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1) (.var 7)) (.seq (.seq (.call (some 40) 2 [(.var 7)]) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 40)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.load (.int ⟨8, false⟩) (.field (.var 1) 1))) .skip)) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 96) (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (.seq (.store (.int ⟨32, false⟩) (.field (.var 0) 100) (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100))) (.const (.int ⟨32, false⟩ 1))))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 8)) (.seq (.ite (.land (.cast ⟨32, true⟩ (.var 3)) (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096))))) (.seq (.seq (.set 42 (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 41080) (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 42)) (.const (.int ⟨64, false⟩ 1))))) (.set 41 (.var 42)))) (.seq (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.var 41) 8) (.load (.int ⟨64, false⟩) (.field (.var 0) 104))) (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.var 41) 1) (.cast ⟨8, false⟩ (.var 5))) (.seq (.ite (.cast ⟨32, true⟩ (.var 2)) (.seq (.call (some 43) 21 [(.var 0), (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43))))) (.set 44 (.const (.int ⟨32, true⟩ 0)))) (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 36984) (.var 41) 1) (.cast ⟨8, false⟩ (.cond (.var 44) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))) .skip) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))))))))

/-- `mmTail4 = .seq (if is_drop then drop-branch else normal-branch) mmTail5`. -/
theorem mmTail4_decomp :
    mmTail4 = .seq (.ite (.var 6) bDrop bNormal) mmTail5 := rfl

/-- Branch on `is_drop` (local 6): the selected branch executes. -/
theorem exec_mmBranch {s : State} {isdrop : Nat} {s1 : State}
    (h6 : s.locals 6 = some (u8 isdrop))
    (hbranch : ExS Gen.prog s (if (isdrop != 0) then bDrop else bNormal) .normal s1) :
    ExS Gen.prog s (.ite (.var 6) bDrop bNormal) .normal s1 := by
  apply ExS.ite (vc := u8 isdrop) (bc := (isdrop != 0)) (EvE.var h6)
  · simp [truthy, u8]
  · simpa using hbranch

/-- `mmTail4` executes: select the drop/normal branch, then run `mmTail5`. -/
theorem exec_mmTail4 {s : State} {isdrop : Nat} {s1 : State} {r : Outcome} {sF : State}
    (h6 : s.locals 6 = some (u8 isdrop))
    (hbranch : ExS Gen.prog s (if (isdrop != 0) then bDrop else bNormal) .normal s1)
    (hrest : ExS Gen.prog s1 mmTail5 r sF) :
    ExS Gen.prog s mmTail4 r sF := by
  rw [mmTail4_decomp]
  exact ExS.seq (exec_mmBranch h6 hbranch) hrest

/-- `bDrop1` (branch statement 1/8). -/
def bDrop1 : Stmt :=
  (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)

/-- `bDrop2` (branch statement 2/8). -/
def bDrop2 : Stmt :=
  (.set 9 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4))))

/-- `bDrop3` (branch statement 3/8). -/
def bDrop3 : Stmt :=
  (.seq (.call (some 11) 13 [(.var 9)]) (.set 10 (.var 11)))

/-- `bDrop4` (branch statement 4/8). -/
def bDrop4 : Stmt :=
  (.ite (.lor (.lor (.lor (.bin .lt (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 0)))) (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 18)))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)

/-- `bDrop5` (branch statement 5/8). -/
def bDrop5 : Stmt :=
  (.seq (.call (some 12) 0 [(.var 5), (.var 9)]) (.set 7 (.var 12)))

/-- `bDrop6` (branch statement 6/8). -/
def bDrop6 : Stmt :=
  (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))))

/-- `bDrop7` (branch statement 7/8). -/
def bDrop7 : Stmt :=
  (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.var 13) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)))))))

/-- `bDrop8` (branch statement 8/8). -/
def bDrop8 : Stmt :=
  (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1) (.cast ⟨8, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 1)))))

/-- `bDrop` decomposes into its 8 top-level statements. -/
theorem bDrop_decomp :
    bDrop = .seq bDrop1 (.seq bDrop2 (.seq bDrop3 (.seq bDrop4 (.seq bDrop5 (.seq bDrop6 (.seq bDrop7 (bDrop8))))))) := rfl

/-- `bNormal1` (branch statement 1/13). -/
def bNormal1 : Stmt :=
  (.ite (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 81))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)

/-- `bNormal2` (branch statement 2/13). -/
def bNormal2 : Stmt :=
  (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1)))

/-- `bNormal3` (branch statement 3/13). -/
def bNormal3 : Stmt :=
  (.seq (.call (some 15) 2 [(.var 7)]) (.set 14 (.var 15)))

/-- `bNormal4` (branch statement 4/13). -/
def bNormal4 : Stmt :=
  (.seq (.ite (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (.set 17 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.var 16))))))) (.ite (.var 17) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip))

/-- `bNormal5` (branch statement 5/13). -/
def bNormal5 : Stmt :=
  (.ite (.land (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))) (.const (.int ⟨32, true⟩ 0))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)

/-- `bNormal6` (branch statement 6/13). -/
def bNormal6 : Stmt :=
  (.seq (.ite (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.seq (.call (some 18) 5 [(.var 14)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 18)) (.set 24 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) (.seq (.call (some 20) 11 [(.var 5), (.var 19)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 20)) (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) (.seq (.call (some 22) 11 [(.var 5), (.var 21)]) (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22)))))) (.set 23 (.const (.int ⟨32, true⟩ 0)))) (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))))))) (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))))) (.set 25 (.const (.int ⟨32, true⟩ 0)))) (.ite (.var 25) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip))

/-- `bNormal7` (branch statement 7/13). -/
def bNormal7 : Stmt :=
  (.set 26 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1)))

/-- `bNormal8` (branch statement 8/13). -/
def bNormal8 : Stmt :=
  (.set 27 (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))

/-- `bNormal9` (branch statement 9/13). -/
def bNormal9 : Stmt :=
  (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29))) (.seq (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (.set 31 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 30) 0 [(.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)]) (.set 31 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.cast ⟨32, true⟩ (.var 30))))))) (.ite (.lor (.var 31) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.seq (.call (some 32) 4 [(.var 28)]) (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33)))) (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 18)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)))) .skip)

/-- `bNormal10` (branch statement 10/13). -/
def bNormal10 : Stmt :=
  (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8))))))

/-- `bNormal11` (branch statement 11/13). -/
def bNormal11 : Stmt :=
  (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))) .skip)

/-- `bNormal12` (branch statement 12/13). -/
def bNormal12 : Stmt :=
  (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0))) (.seq (.set 34 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.var 34) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.bin .add (some ⟨32, false⟩) (.var 34) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1) (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 1))))))) .skip)

/-- `bNormal13` (branch statement 13/13). -/
def bNormal13 : Stmt :=
  (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1) (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))))

/-- `bNormal` decomposes into its 13 top-level statements. -/
theorem bNormal_decomp :
    bNormal = .seq bNormal1 (.seq bNormal2 (.seq bNormal3 (.seq bNormal4 (.seq bNormal5 (.seq bNormal6 (.seq bNormal7 (.seq bNormal8 (.seq bNormal9 (.seq bNormal10 (.seq bNormal11 (.seq bNormal12 (bNormal13)))))))))))) := rfl

/-- Read an arbitrary byte field (offset `off`) of the move block as `u8`.
    Generalises `ev_move_to`/`ev_move_from`. -/
theorem ev_move_byte {s : State} {moveBlock off : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hlen : off + 1 ≤ Bmove.length) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) off))
      (.int IntTy.u8 (Bmove.getD off 0).toNat) := by
  have hp : EvE Gen.prog s (.field (.var 1) off) (.ptr moveBlock off) :=
    EvE.field (EvE.var hl1) (by
      have h : off ≤ Bmove.length := by omega
      simp [ptrAddN, posPtr', hmove, Nat.zero_add, h])
  apply EvE.load hp
  have hr : readBytes s.mem moveBlock off 1 = .ok ((Bmove.drop off).take 1) := by
    simp [readBytes, hmove, hlen]
  simp only [load, Ty.size, IntTy.bytes, IntTy.u8, hr]
  have hoff : off < Bmove.length := by omega
  rw [List.drop_eq_getElem_cons hoff]
  simp only [List.take_succ_cons, List.take_zero, List.nil_append, decodeLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff]
  simp [decodeLE]

/-- `bDrop1`: the promote-on-drop reject skips (a drop has `promote = 0`). -/
theorem exec_bDrop1 {s : State} {moveBlock : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hlen : 4 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0) :
    ExS Gen.prog s bDrop1 .normal s := by
  unfold bDrop1
  have hload := ev_move_byte (off := 3) hl1 hmove (by omega : 3 + 1 ≤ Bmove.length)
  rw [hpromote] at hload
  have hcast : EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3)))
      (.int IntTy.i32 0) :=
    EvE.cast hload (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  have hne : EvE Gen.prog s (.bin .ne (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3)))
      (.const (.int ⟨32, true⟩ 0))) (boolVal false) :=
    EvE.bin hcast (EvE.const _) (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal])
  apply ExS.ite (bc := false) hne (by simp [truthy, boolVal])
  exact ExS.skip

/-- `bDrop2`: `drop_type = move.drop`. -/
theorem exec_bDrop2 {s : State} {moveBlock : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hlen : 5 ≤ Bmove.length) :
    ExS Gen.prog s bDrop2 .normal { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } := by
  unfold bDrop2
  refine ExS.set ?_
  have hload := ev_move_byte (off := 4) hl1 hmove (by omega : 4 + 1 ≤ Bmove.length)
  exact EvE.cast hload (by
    simp [evalCast, u32, IntTy.u32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (by have := UInt8.toNat_lt (Bmove.getD 4 0); omega)])

/-- `bDrop3`: `__t2 = hand_index(drop_type)`, then `hand = __t2`. -/
theorem exec_bDrop3 {s : State} {t : PieceType} (h9 : s.locals 9 = some (u32 t.code)) :
    ExS Gen.prog s bDrop3 .normal
      { s with locals := (s.locals.upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) } := by
  unfold bDrop3
  have hcall : ExS Gen.prog s (.call (some 11) 13 [(.var 9)]) .normal
      { s with locals := s.locals.upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) } :=
    callS (fn := Gen.hand_index) rfl pureS_hand_index (by simp [Gen.hand_index]) (run_hand_index t)
      (EvArgs.cons (EvE.var h9) EvArgs.nil)
  have hset : ExS Gen.prog
      { s with locals := s.locals.upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) }
      (.set 10 (.var 11)) .normal
      { s with locals := (s.locals.upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) } :=
    ExS.set (EvE.var (by simp [Locals.upd]))
  exact ExS.seq hcall hset

/-- `bDrop5`: `__t3 = shogi_piece(color, drop_type)`, then `moving_piece = __t3`. -/
theorem exec_bDrop5 {s : State} {c : Color} {t : PieceType}
    (h5 : s.locals 5 = some (u32 c.idx)) (h9 : s.locals 9 = some (u32 t.code)) :
    ExS Gen.prog s bDrop5 .normal
      { s with locals := (s.locals.upd 12 (u8 (Piece.code ⟨c, t⟩))).upd 7 (u8 (Piece.code ⟨c, t⟩)) } := by
  unfold bDrop5
  have hcall : ExS Gen.prog s (.call (some 12) 0 [(.var 5), (.var 9)]) .normal
      { s with locals := s.locals.upd 12 (u8 (Piece.code ⟨c, t⟩)) } :=
    callS (fn := Gen.shogi_piece) rfl pureS_piece (by simp [Gen.shogi_piece]) (run_piece c t)
      (EvArgs.cons (EvE.var h5) (EvArgs.cons (EvE.var h9) EvArgs.nil))
  have hset : ExS Gen.prog { s with locals := s.locals.upd 12 (u8 (Piece.code ⟨c, t⟩)) }
      (.set 7 (.var 12)) .normal
      { s with locals := (s.locals.upd 12 (u8 (Piece.code ⟨c, t⟩))).upd 7 (u8 (Piece.code ⟨c, t⟩)) } :=
    ExS.set (EvE.var (by simp [Locals.upd]))
  exact ExS.seq hcall hset

/-- `bDrop6`: `before = hand[color][hand_index]` (value `EvE` supplied, as with
    the other store/read helpers). -/
theorem exec_bDrop6 {s : State} {nb : Nat}
    (hload : EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)) (.int IntTy.u8 nb))
    (hnb : nb < 2 ^ 32) :
    ExS Gen.prog s bDrop6 .normal { s with locals := s.locals.upd 13 (u32 nb) } := by
  unfold bDrop6
  refine ExS.set ?_
  exact EvE.cast hload (by simp [evalCast, u32, IntTy.u32, IntTy.u8, IntTy.modulus, Nat.mod_eq_of_lt hnb])

/-- `bDrop7`: `next_hash` hand-key update (full value `EvE` supplied). -/
theorem exec_bDrop7 {s : State} {nh : Nat}
    (hval : EvE Gen.prog s (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
        (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.var 13) 8))
        (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152)
          (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))
      (.int IntTy.u64 nh)) :
    ExS Gen.prog s bDrop7 .normal { s with locals := s.locals.upd 8 (.int IntTy.u64 nh) } := by
  unfold bDrop7
  exact ExS.set hval

/-- `bDrop8`: store the moving piece into the hand (pointer/value/store supplied). -/
theorem exec_bDrop8 {s : State} {posBlock off v : Nat} {m' : Mem}
    (hptr : EvE Gen.prog s (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1) (.ptr posBlock off))
    (hval : EvE Gen.prog s (.cast ⟨8, false⟩ (.bin .sub (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))
      (.const (.int ⟨32, true⟩ 1)))) (u8 v)) (hro : s.ro = false)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock off) (u8 v) = .ok m') :
    ExS Gen.prog s bDrop8 .normal { s with mem := m' } := by
  unfold bDrop8
  exact ExS.store hptr hval hro hstore

/-- `toInt` of an in-range signed 32-bit representation is the value itself. -/
theorem i32_toInt_of_lt {iw : Nat} (h : iw < 2 ^ 31) : IntTy.toInt IntTy.i32 iw = (↑iw : Int) := by
  simp only [IntTy.toInt, IntTy.i32]
  rw [if_neg (by simp only [true_and]; omega)]

/-- Pointer arithmetic for the indexed hand byte `hand[color][idx]` (offset
    `81 + 7*color + idx`) in the position block. -/
theorem ev_hand_index {s : State} {posBlock cidx iw : Nat} {p : Position} {w T : List UInt8}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl5 : s.locals 5 = some (u32 cidx))
    (hl10 : s.locals 10 = some (.int IntTy.i32 iw))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hc : cidx < 2) (hi : iw < 7) :
    EvE Gen.prog s (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)
      (.ptr posBlock (81 + 7 * cidx + iw)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) 81) (.ptr posBlock 81) :=
    EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  have hp1 : EvE Gen.prog s (.index (.field (.var 0) 81) (.var 5) 7) (.ptr posBlock (81 + cidx * 7)) := by
    apply EvE.index (pb := .ptr posBlock 81) hp0 (EvE.var hl5)
    simp [ptrAdd, ptrAddN, IntTy.u32, IntTy.toInt, hpos, hTlen, show 81 + cidx * 7 ≤ 41088 by omega, Nat.zero_add]
  apply EvE.index (pb := .ptr posBlock (81 + cidx * 7)) hp1 (EvE.var hl10)
  rw [if_pos (show IntTy.i32.signed = true from rfl)]
  rw [i32_toInt_of_lt (by omega : iw < 2 ^ 31)]
  simp only [Int.mul_one, ptrAdd]
  rw [hpos]
  simp only
  rw [if_pos]
  · congr 1
    congr 1
    have hnn : (0 : Int) ≤ (↑(81 + cidx * 7) : Int) + ↑iw * ↑1 := by omega
    have h1 : ((↑(81 + cidx * 7) : Int) + ↑iw * ↑1) = ((81 + 7 * cidx + iw : Nat) : Int) := by omega
    apply Int.natCast_inj.mp
    exact (Int.toNat_of_nonneg (a := (↑(81 + cidx * 7) : Int) + ↑iw * ↑1) hnn).trans h1
  · simp only [hTlen]; omega

/-- Reading the indexed hand byte `hand[color][idx]` (value equals the hand
    count). This supplies `exec_bDrop6`'s value `EvE`. -/
theorem ev_hand_byte {s : State} {posBlock cidx iw : Nat} {p : Position} {w T : List UInt8}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl5 : s.locals 5 = some (u32 cidx))
    (hl10 : s.locals 10 = some (.int IntTy.i32 iw))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hc : cidx < 2) (hi : iw < 7) (c : Color) (i : Fin 7)
    (hcidx : cidx = c.idx) (hiw : iw = i.val) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))
      (.int IntTy.u8 ((p.hand c i).toUInt8).toNat) := by
  have hp := ev_hand_index hw hl0 hl5 hl10 hpos hTlen hc hi
  apply EvE.load hp
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hoff : 81 + 7 * cidx + iw < (encodeW p w).length := by rw [hlen]; omega
  have hr : readBytes s.mem posBlock (81 + 7 * cidx + iw) 1 = .ok [(p.hand c i).toUInt8] := by
    unfold readBytes
    rw [hpos]; simp only
    rw [if_pos (by rw [hTlen]; omega)]
    rw [show (encodeW p w ++ T).drop (81 + 7 * cidx + iw) = (encodeW p w).drop (81 + 7 * cidx + iw) ++ T by
      rw [List.drop_append_of_le_length (i := 81 + 7 * cidx + iw) (by rw [hlen]; omega)]]
    rw [List.take_append_of_le_length (i := 1) (by rw [List.length_drop]; rw [hlen]; omega)]
    rw [List.drop_eq_getElem_cons hoff]
    simp only [List.take_succ_cons, List.take_zero, List.nil_append]
    congr 1
    rw [show (encodeW p w)[81 + 7 * cidx + iw] = (p.hand c i).toUInt8 by
      have h := encodeW_getD_hand (w := w) p c i
      rw [← hcidx, ← hiw] at h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some] at h
      exact h]
  simp [load, Ty.size, IntTy.bytes, IntTy.u8, hr, decodeLE, Nat.add_zero, Nat.mul_zero]

/-- Concrete `bDrop6`: `before` is the actual hand count `hand[color][idx]`. -/
theorem exec_bDrop6_concrete {s : State} {posBlock cidx iw : Nat} {p : Position} {w T : List UInt8}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl5 : s.locals 5 = some (u32 cidx))
    (hl10 : s.locals 10 = some (.int IntTy.i32 iw))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hc : cidx < 2) (hi : iw < 7) (c : Color) (i : Fin 7)
    (hcidx : cidx = c.idx) (hiw : iw = i.val) :
    ExS Gen.prog s bDrop6 .normal
      { s with locals := s.locals.upd 13 (u32 ((p.hand c i).toUInt8).toNat) } :=
  exec_bDrop6 (ev_hand_byte hw hl0 hl5 hl10 hpos hTlen hc hi c i hcidx hiw)
    (by have := UInt8.toNat_lt ((p.hand c i).toUInt8); omega)

/-- `bDrop1 ∘ bDrop2`: promote-reject skip then read `drop_type`. -/
theorem exec_bDrop12 {s : State} {moveBlock : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 4 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0) (hBlen2 : 5 ≤ Bmove.length) :
    ExS Gen.prog s (.seq bDrop1 bDrop2) .normal
      { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } :=
  ExS.seq (exec_bDrop1 hl1 hmove hBlen hpromote) (exec_bDrop2 hl1 hmove hBlen2)

/-- `bDrop1 ∘ bDrop2 ∘ bDrop3` (right-nested, matching the body), computing
    `hand = hand_index(drop_type)`. -/
theorem exec_bDrop123 {s : State} {moveBlock : Nat} {Bmove : Block} {t : PieceType}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 4 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0) (hBlen2 : 5 ≤ Bmove.length)
    (hdt : (Bmove.getD 4 0).toNat = t.code) :
    ExS Gen.prog s (.seq bDrop1 (.seq bDrop2 bDrop3)) .normal
      { { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with
        locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11
          (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10
          (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) } := by
  refine ExS.seq (exec_bDrop1 hl1 hmove hBlen hpromote) (ExS.seq (exec_bDrop2 hl1 hmove hBlen2) ?_)
  exact exec_bDrop3 (s := { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) })
    (by rw [hdt]; simp [Locals.upd])


/-- The `bDrop4` bounds-check condition. -/
def bDrop4Cond : Expr :=
  (.lor (.lor (.lor (.bin .lt (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 0)))) (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 18)))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))) (.const (.int ⟨32, true⟩ 0))))

/-- `bDrop4 = .ite bDrop4Cond <reject> .skip`. -/
theorem bDrop4_decomp : bDrop4 = .ite bDrop4Cond (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip := rfl

/-- `bDrop4` skips on the success path (bounds check false). -/
theorem exec_bDrop4_skip {s : State} (hcond : EvE Gen.prog s bDrop4Cond (boolVal false)) :
    ExS Gen.prog s bDrop4 .normal s := by
  rw [bDrop4_decomp]
  apply ExS.ite (bc := false) hcond (by simp [truthy, boolVal])
  exact ExS.skip

/-- `bDrop1 ∘ bDrop2 ∘ bDrop3 ∘ bDrop4` (right-nested), with the `bDrop4`
    bounds-check skipping. -/
theorem exec_bDrop1234 {s : State} {moveBlock : Nat} {Bmove : Block} {t : PieceType}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 4 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0) (hBlen2 : 5 ≤ Bmove.length)
    (hdt : (Bmove.getD 4 0).toNat = t.code)
    (hcond : EvE Gen.prog
      { { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with
        locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11
          (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10
          (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) }
      bDrop4Cond (boolVal false)) :
    ExS Gen.prog s (.seq bDrop1 (.seq bDrop2 (.seq bDrop3 bDrop4))) .normal
      { { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with
        locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11
          (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10
          (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) } := by
  refine ExS.seq (exec_bDrop1 hl1 hmove hBlen hpromote)
    (ExS.seq (exec_bDrop2 hl1 hmove hBlen2)
      (ExS.seq (exec_bDrop3 (s := { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) })
        (by rw [hdt]; simp [Locals.upd])) (exec_bDrop4_skip hcond)))

/-- `bDrop1..bDrop5` (right-nested), ending with the `shogi_piece` call. -/
theorem exec_bDrop_to5 {s : State} {moveBlock : Nat} {Bmove : Block} {t : PieceType}
    {c : Color} {r : Outcome} {sF : State}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 4 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0) (hBlen2 : 5 ≤ Bmove.length)
    (hdt : (Bmove.getD 4 0).toNat = t.code)
    (h5 : s.locals 5 = some (u32 c.idx))
    (hcond : EvE Gen.prog { { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) } bDrop4Cond (boolVal false))
    (hrest : ExS Gen.prog { { { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) } with locals := (({ { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) }).locals.upd 12 (u8 (Piece.code ⟨c, t⟩))).upd 7 (u8 (Piece.code ⟨c, t⟩)) } (.seq bDrop6 (.seq bDrop7 bDrop8)) r sF) :
    ExS Gen.prog s (.seq bDrop1 (.seq bDrop2 (.seq bDrop3 (.seq bDrop4 (.seq bDrop5 (.seq bDrop6 (.seq bDrop7 bDrop8))))))) r sF := by
  have h5' : ({ { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) }).locals 5 = some (u32 c.idx) := by simp [Locals.upd]; exact h5
  have h9' : ({ { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) }).locals 9 = some (u32 t.code) := by simp only [Locals.upd]; exact congrArg (fun n => some (u32 n)) hdt
  refine ExS.seq (exec_bDrop1 hl1 hmove hBlen hpromote)
    (ExS.seq (exec_bDrop2 hl1 hmove hBlen2)
      (ExS.seq (exec_bDrop3 (s := { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) }) (by rw [hdt]; simp [Locals.upd]))
        (ExS.seq (exec_bDrop4_skip (s := { { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) }) hcond)
          (ExS.seq (exec_bDrop5 (s := { { s with locals := s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat) } with locals := ((s.locals.upd 9 (u32 (Bmove.getD 4 0).toNat)).upd 11 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1))).upd 10 (i32 (match t.handIndex with | some i => (i.val : Int) | none => -1)) }) h5' h9') hrest))))

/-- The `bDrop7` hash-update value expression. -/
def bDrop7Val : Expr := (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.var 13) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152) (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))

/-- The `bDrop8` hand-index expression. -/
def bDrop8Idx : Expr := (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)

/-- The `bDrop8` decremented-count value expression. -/
def bDrop8Val : Expr := (.cast ⟨8, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.const (.int ⟨32, true⟩ 1))))

theorem bDrop7_decomp : bDrop7 = .set 8 bDrop7Val := rfl

theorem bDrop8_decomp : bDrop8 = .store (.int ⟨8, false⟩) bDrop8Idx bDrop8Val := rfl

/-- `bDrop7 ∘ bDrop8`: hash hand-key update then hand store. -/
theorem exec_bDrop78 {s : State} {nh posBlock off v : Nat} {m' : Mem}
    (h7val : EvE Gen.prog s bDrop7Val (.int IntTy.u64 nh))
    (h8ptr : EvE Gen.prog { s with locals := s.locals.upd 8 (.int IntTy.u64 nh) } bDrop8Idx (.ptr posBlock off))
    (h8val : EvE Gen.prog { s with locals := s.locals.upd 8 (.int IntTy.u64 nh) } bDrop8Val (u8 v))
    (h8ro : ({ s with locals := s.locals.upd 8 (.int IntTy.u64 nh) }).ro = false)
    (h8store : store ({ s with locals := s.locals.upd 8 (.int IntTy.u64 nh) }).mem (.int ⟨8, false⟩) (.ptr posBlock off) (u8 v) = .ok m') :
    ExS Gen.prog s (.seq bDrop7 bDrop8) .normal { { s with locals := s.locals.upd 8 (.int IntTy.u64 nh) } with mem := m' } :=
  ExS.seq (exec_bDrop7 h7val) (exec_bDrop8 h8ptr h8val h8ro h8store)

/-- `bDrop6 ∘ bDrop7 ∘ bDrop8`, parameterised on the post-`bDrop6` state. -/
theorem exec_bDrop678 {st s6 : State} {nh posBlock off v : Nat} {m' : Mem}
    (h6 : ExS Gen.prog st bDrop6 .normal s6)
    (h7val : EvE Gen.prog s6 bDrop7Val (.int IntTy.u64 nh))
    (h8ptr : EvE Gen.prog { s6 with locals := s6.locals.upd 8 (.int IntTy.u64 nh) } bDrop8Idx (.ptr posBlock off))
    (h8val : EvE Gen.prog { s6 with locals := s6.locals.upd 8 (.int IntTy.u64 nh) } bDrop8Val (u8 v))
    (h8ro : ({ s6 with locals := s6.locals.upd 8 (.int IntTy.u64 nh) }).ro = false)
    (h8store : store ({ s6 with locals := s6.locals.upd 8 (.int IntTy.u64 nh) }).mem
      (.int ⟨8, false⟩) (.ptr posBlock off) (u8 v) = .ok m') :
    ExS Gen.prog st (.seq bDrop6 (.seq bDrop7 bDrop8)) .normal
      { { s6 with locals := s6.locals.upd 8 (.int IntTy.u64 nh) } with mem := m' } :=
  ExS.seq h6 (exec_bDrop78 h7val h8ptr h8val h8ro h8store)

/-- The `bNormal1` bounds-check condition (from valid, not a drop). -/
def bNormal1Cond : Expr :=
  (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 81))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4))) (.const (.int ⟨32, true⟩ 0))))

theorem bNormal1_decomp : bNormal1 = .ite bNormal1Cond (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip := rfl

theorem exec_bNormal1_skip {s : State} (hcond : EvE Gen.prog s bNormal1Cond (boolVal false)) :
    ExS Gen.prog s bNormal1 .normal s := by
  rw [bNormal1_decomp]
  apply ExS.ite (bc := false) hcond (by simp [truthy, boolVal])
  exact ExS.skip

/-- The `bNormal2` value: `moving_piece = board[from]`. -/
def bNormal2Val : Expr :=
  (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1))

theorem bNormal2_decomp : bNormal2 = .set 7 bNormal2Val := rfl

theorem exec_bNormal2 {s : State} {v : Nat}
    (hval : EvE Gen.prog s bNormal2Val (.int IntTy.u8 v)) :
    ExS Gen.prog s bNormal2 .normal { s with locals := s.locals.upd 7 (.int IntTy.u8 v) } := by
  rw [bNormal2_decomp]
  exact ExS.set hval

/-- `bNormal8`: `captured_hand = -1` (no capture default). -/
theorem exec_bNormal8 {s : State} :
    ExS Gen.prog s bNormal8 .normal { s with locals := s.locals.upd 27 (i32 (-1)) } := by
  unfold bNormal8
  refine ExS.set ?_
  apply EvE_of_eval (n := 5)
  simp [evalExpr, evalUn, arith, intOf, i32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal]

/-- The `bNormal7` value expression. -/
def bNormal7Val : Expr :=
  (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))

theorem bNormal7_decomp : bNormal7 = .set 26 bNormal7Val := rfl

theorem exec_bNormal7 {s : State} {v : Val}
    (hval : EvE Gen.prog s bNormal7Val v) :
    ExS Gen.prog s bNormal7 .normal { s with locals := s.locals.upd 26 v } := by
  rw [bNormal7_decomp]
  exact ExS.set hval

/-- The `bNormal10` value expression. -/
def bNormal10Val : Expr :=
  (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8)))))

theorem bNormal10_decomp : bNormal10 = .set 8 bNormal10Val := rfl

theorem exec_bNormal10 {s : State} {v : Val}
    (hval : EvE Gen.prog s bNormal10Val v) :
    ExS Gen.prog s bNormal10 .normal { s with locals := s.locals.upd 8 v } := by
  rw [bNormal10_decomp]
  exact ExS.set hval

/-- The `bNormal5` condition. -/
def bNormal5Cond : Expr :=
  (.land (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))) (.const (.int ⟨32, true⟩ 0))) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2)))))

theorem bNormal5_decomp : bNormal5 = .ite bNormal5Cond (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip := rfl

theorem exec_bNormal5 {s : State} {vc : Val} {bc : Bool} {r : Outcome} {s' : State}
    (hc : EvE Gen.prog s bNormal5Cond vc) (hbc : truthy vc = .ok bc)
    (h : ExS Gen.prog s (if bc then (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) else .skip) r s') :
    ExS Gen.prog s bNormal5 r s' := by
  rw [bNormal5_decomp]
  exact ExS.ite hc hbc h

/-- The `bNormal9` condition. -/
def bNormal9Cond : Expr :=
  (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0)))

theorem bNormal9_decomp : bNormal9 = .ite bNormal9Cond (.seq (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29))) (.seq (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (.set 31 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 30) 0 [(.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)]) (.set 31 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.cast ⟨32, true⟩ (.var 30))))))) (.ite (.lor (.var 31) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.seq (.call (some 32) 4 [(.var 28)]) (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33)))) (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 18)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)))) .skip := rfl

theorem exec_bNormal9 {s : State} {vc : Val} {bc : Bool} {r : Outcome} {s' : State}
    (hc : EvE Gen.prog s bNormal9Cond vc) (hbc : truthy vc = .ok bc)
    (h : ExS Gen.prog s (if bc then (.seq (.seq (.call (some 29) 2 [(.var 26)]) (.set 28 (.var 29))) (.seq (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (.set 31 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 30) 0 [(.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))), (.var 28)]) (.set 31 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.cast ⟨32, true⟩ (.var 30))))))) (.ite (.lor (.var 31) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)) (.seq (.seq (.call (some 32) 4 [(.var 28)]) (.seq (.call (some 33) 13 [(.var 32)]) (.set 27 (.var 33)))) (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 27) (.const (.int ⟨32, true⟩ 0))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 18)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)))) else .skip) r s') :
    ExS Gen.prog s bNormal9 r s' := by
  rw [bNormal9_decomp]
  exact ExS.ite hc hbc h

/-- The `bNormal11` condition. -/
def bNormal11Cond : Expr :=
  (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0)))

theorem bNormal11_decomp : bNormal11 = .ite bNormal11Cond (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))) .skip := rfl

theorem exec_bNormal11 {s : State} {vc : Val} {bc : Bool} {r : Outcome} {s' : State}
    (hc : EvE Gen.prog s bNormal11Cond vc) (hbc : truthy vc = .ok bc)
    (h : ExS Gen.prog s (if bc then (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 26) 8)))))) else .skip) r s') :
    ExS Gen.prog s bNormal11 r s' := by
  rw [bNormal11_decomp]
  exact ExS.ite hc hbc h

/-- The `bNormal12` condition. -/
def bNormal12Cond : Expr :=
  (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26)) (.const (.int ⟨32, true⟩ 0)))

theorem bNormal12_decomp : bNormal12 = .ite bNormal12Cond (.seq (.set 34 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.var 34) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.bin .add (some ⟨32, false⟩) (.var 34) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1) (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 1))))))) .skip := rfl

theorem exec_bNormal12 {s : State} {vc : Val} {bc : Bool} {r : Outcome} {s' : State}
    (hc : EvE Gen.prog s bNormal12Cond vc) (hbc : truthy vc = .ok bc)
    (h : ExS Gen.prog s (if bc then (.seq (.set 34 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1)))) (.seq (.set 8 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.var 34) 8)) (.load (.int ⟨64, false⟩) (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 27) 152) (.bin .add (some ⟨32, false⟩) (.var 34) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8))))))) (.store (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1) (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 27) 1))) (.const (.int ⟨32, true⟩ 1))))))) else .skip) r s') :
    ExS Gen.prog s bNormal12 r s' := by
  rw [bNormal12_decomp]
  exact ExS.ite hc hbc h

/-- The `bNormal13` board-store index/value expressions. -/
def bNormal13Idx : Expr :=
  (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1)

def bNormal13Val : Expr :=
  (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))

theorem bNormal13_decomp : bNormal13 = .store (.int ⟨8, false⟩) bNormal13Idx bNormal13Val := rfl

theorem exec_bNormal13 {s : State} {posBlock off : Nat} {vv : Val} {m' : Mem}
    (hptr : EvE Gen.prog s bNormal13Idx (.ptr posBlock off))
    (hval : EvE Gen.prog s bNormal13Val vv) (hro : s.ro = false)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock off) vv = .ok m') :
    ExS Gen.prog s bNormal13 .normal { s with mem := m' } := by
  rw [bNormal13_decomp]
  exact ExS.store hptr hval hro hstore

/-- `bNormal3`: `moving_type = shogi_piece_type(moving_piece)`. -/
theorem exec_bNormal3 {s : State} {q : Piece} (h7 : s.locals 7 = some (u8 q.code)) :
    ExS Gen.prog s bNormal3 .normal
      { s with locals := (s.locals.upd 15 (u32 q.type.code)).upd 14 (u32 q.type.code) } := by
  unfold bNormal3
  have hcall : ExS Gen.prog s (.call (some 15) 2 [(.var 7)]) .normal
      { s with locals := s.locals.upd 15 (u32 q.type.code) } :=
    callS (fn := Gen.shogi_piece_type) rfl pureS_type (by simp [Gen.shogi_piece_type]) (run_type q)
      (EvArgs.cons (EvE.var h7) EvArgs.nil)
  have hset : ExS Gen.prog { s with locals := s.locals.upd 15 (u32 q.type.code) }
      (.set 14 (.var 15)) .normal
      { s with locals := (s.locals.upd 15 (u32 q.type.code)).upd 14 (u32 q.type.code) } :=
    ExS.set (EvE.var (by simp [Locals.upd]))
  exact ExS.seq hcall hset

theorem bNormal4_decomp : bNormal4 = .seq (.ite (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (.set 17 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.var 16))))))) (.ite (.var 17) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) := rfl

theorem exec_bNormal4 {s : State} {s1 s2 : State} {r : Outcome}
    (hA : ExS Gen.prog s (.ite (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (.set 17 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor (.const (.int ⟨32, true⟩ 0)) (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.cast ⟨32, true⟩ (.var 16))))))) .normal s1)
    (hB : ExS Gen.prog s1 (.ite (.var 17) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) r s2) :
    ExS Gen.prog s bNormal4 r s2 := by
  rw [bNormal4_decomp]
  exact ExS.seq hA hB

theorem bNormal6_decomp : bNormal6 = .seq (.ite (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.seq (.call (some 18) 5 [(.var 14)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 18)) (.set 24 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) (.seq (.call (some 20) 11 [(.var 5), (.var 19)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 20)) (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) (.seq (.call (some 22) 11 [(.var 5), (.var 21)]) (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22)))))) (.set 23 (.const (.int ⟨32, true⟩ 0)))) (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))))))) (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))))) (.set 25 (.const (.int ⟨32, true⟩ 0)))) (.ite (.var 25) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) := rfl

theorem exec_bNormal6 {s : State} {s1 s2 : State} {r : Outcome}
    (hA : ExS Gen.prog s (.ite (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.seq (.call (some 18) 5 [(.var 14)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 18)) (.set 24 (.const (.int ⟨32, true⟩ 1))) (.seq (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) (.seq (.call (some 20) 11 [(.var 5), (.var 19)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 20)) (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) (.seq (.call (some 22) 11 [(.var 5), (.var 21)]) (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22)))))) (.set 23 (.const (.int ⟨32, true⟩ 0)))) (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))))))) (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))))) (.set 25 (.const (.int ⟨32, true⟩ 0)))) .normal s1)
    (hB : ExS Gen.prog s1 (.ite (.var 25) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) r s2) :
    ExS Gen.prog s bNormal6 r s2 := by
  rw [bNormal6_decomp]
  exact ExS.seq hA hB

/-- `bNormal1 ∘ bNormal2 ∘ bNormal3` (right-nested): bounds skip, read
    `moving_piece = board[from]`, compute `moving_type`. -/
theorem exec_bNormal123 {s : State} {q : Piece} {v : Nat}
    (h1c : EvE Gen.prog s bNormal1Cond (boolVal false))
    (h2v : EvE Gen.prog s bNormal2Val (.int IntTy.u8 v)) (hv : v = q.code) :
    ExS Gen.prog s (.seq bNormal1 (.seq bNormal2 bNormal3)) .normal
      { { s with locals := s.locals.upd 7 (.int IntTy.u8 v) } with
        locals := ((s.locals.upd 7 (.int IntTy.u8 v)).upd 15 (u32 q.type.code)).upd 14 (u32 q.type.code) } := by
  refine ExS.seq (exec_bNormal1_skip h1c) (ExS.seq (exec_bNormal2 h2v) ?_)
  exact exec_bNormal3 (s := { s with locals := s.locals.upd 7 (.int IntTy.u8 v) })
    (by simp [Locals.upd, hv, u8])
