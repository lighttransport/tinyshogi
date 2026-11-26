/-
  Fid 40 capstone: `reset_history` produces `FullRel` for `Game.init p`.

  The king-scan prefix (`ResetScan.lean`) restores the encoded position block;
  the tail (`FullRel.lean`) writes the cached hash and the initial history
  entry. The list-level `TailPrefix.lean` fact shows the 114-byte encoded
  prefix survives the tail. Axiom-clean.
-/
import Shogi.C.Proofs.TailPrefix
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

theorem reset_history_refines (K : Keys) {M : Mem} (hZ : ZobristIn M K)
    (p : Position) (hs : p.Shaped) (hmat : p.materialOk = true) (hks : KingsUnique p)
    (hmn : p.moveNumber < 2 ^ 32)
    {posBlock : Nat} {w T : List UInt8} (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hm : M posBlock = some (encodeW p w ++ T))
    (hWlen : (encodeW p w ++ T).length = 41088)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.reset_history.params [posPtr' posBlock], M, false⟩
      Gen.reset_history.body .normal s' ∧ FullRel s'.mem posBlock K (Game.init p) := by
  let hash := Position.zobrist K p
  let sK := Classical.choose (reset_history_king_scan p hs hks hw hWlen hm)
  have hKspec := Classical.choose_spec (reset_history_king_scan p hs hks hw hWlen hm)
  have hmemFull := hKspec.2.2.2.2.1
  have hparts := hKspec.2.2.2.2.2
  have hroK := hKspec.2.2.1
  have hl0K := hKspec.2.2.2.1
  let s' := Classical.choose (reset_history_tail_refines K hZ p hs hmat hw hm hWlen hglob
    (s0 := sK) hmemFull hroK hl0K)
  have hTspec := Classical.choose_spec (reset_history_tail_refines K hZ p hs hmat hw hm hWlen hglob
    (s0 := sK) hmemFull hroK hl0K)
  have eTail := hTspec.1
  have hH := hTspec.2.1
  have hL := hTspec.2.2.1
  have hHi := hTspec.2.2.2.1
  have hMv := hTspec.2.2.2.2.1
  have hCk := hTspec.2.2.2.2.2.1
  have hBlock := hTspec.2.2.2.2.2.2
  refine ⟨s', ?_, ?_⟩
  · obtain ⟨sa, sb, sc, hst0, hst1, hset1p, hloopp⟩ := hparts
    let tailStmt : Stmt :=
      (.seq (.seq (.call (some 6) 39 [(.var 0)])
        (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 6)))
        (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 41080)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
          (.seq (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.const (.int ⟨32, true⟩ 0)) 8)
            (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
            (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.const (.int ⟨32, true⟩ 0)) 1)
              (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 2))))
              (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 36984) (.const (.int ⟨32, true⟩ 0)) 1)
                (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))))))))
    have eTail' : ExS Gen.prog sK tailStmt .normal s' := by
      simpa [tailStmt, sK, s'] using eTail
    have hfullAux : ExS Gen.prog ⟨frameLocals Gen.reset_history.params [posPtr' posBlock], M, false⟩
        (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 0)) 1)
            (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255))))
          (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 1)) 1)
            (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255))))
            (.seq ((Stmt.set 1 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))).seq Gen.reset_history_loop0)
              tailStmt))) .normal s' := by
      exact ExS.seq hst0 (ExS.seq hst1 (ExS.seq (ExS.seq hset1p hloopp) eTail'))
    simpa [tailStmt, Gen.reset_history, Gen.off_hash, Gen.off_history_length, Gen.off_history,
      Gen.off_history_mover, Gen.off_history_check] using hfullAux
  · have hboardlt : Position.zobristBoard K p < 2 ^ 64 := by
      rw [Position.zobristBoard_eq_xor]
      apply XorList.xorList_lt_two_pow
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact hZ.boardKey_lt p i
    have hh : hash < 2 ^ 64 := by
      dsimp [hash, Position.zobrist]
      cases p.side with
      | black => exact Nat.xor_lt_two_pow hboardlt (zobristHand_lt hZ p)
      | white =>
        have hbh := Nat.xor_lt_two_pow hboardlt (zobristHand_lt hZ p)
        have hside : K.side < 2 ^ 64 := by rcases hZ with ⟨_, _, hh', _, _, _, _, _, _⟩; exact hh'
        exact Nat.xor_lt_two_pow hbh hside
    have hpos : ∃ T', s'.mem posBlock = some
        (encodeW p (encodeLE 4 p.moveNumber ++ encodeLE 8 hash) ++ T') := by
      refine ⟨(resetTailBlock (encodeW p w ++ T) hash).drop 114, ?_⟩
      calc
        s'.mem posBlock = some (resetTailBlock (encodeW p w ++ T) hash) := hBlock
        _ = some ((resetTailBlock (encodeW p w ++ T) hash).take 114 ++
              (resetTailBlock (encodeW p w ++ T) hash).drop 114) := by
              rw [List.take_append_drop]
        _ = some (encodeW p w ++ (resetTailBlock (encodeW p w ++ T) hash).drop 114) := by
              rw [tailPrefix p hw hash hwdef hWlen]
        _ = some (encodeW p (encodeLE 4 p.moveNumber ++ encodeLE 8 hash) ++
              (resetTailBlock (encodeW p w ++ T) hash).drop 114) := by rw [hwdef]
    have hlen : readBytes s'.mem posBlock Gen.off_history_length 8 =
        .ok (encodeLE 8 (min (Game.init p).history.length maxHistory)) := by
      simpa [Game.init, maxHistory] using hL
    have hhist0 : ∀ j (hj1 : j < (Game.init p).history.length) (hj2 : j < maxHistory),
        readBytes s'.mem posBlock (Gen.off_history + 8 * j) 8 =
          .ok (encodeLE 8 (Position.zobrist K (keyPos ((Game.init p).history.get ⟨j, hj1⟩).key))) := by
      intro j hj1 hj2
      have hj0 : j = 0 := by simp [Game.init] at hj1; omega
      subst j
      simpa [Game.init, zobrist_keyPos_key] using hHi
    have hmover0 : ∀ j (hj1 : j < (Game.init p).history.length) (hj2 : j < maxHistory),
        readBytes s'.mem posBlock (Gen.off_history_mover + j) 1 =
          .ok (encodeLE 1 (moverByte ((Game.init p).history.get ⟨j, hj1⟩).mover)) := by
      intro j hj1 hj2
      have hj0 : j = 0 := by simp [Game.init] at hj1; omega
      subst j
      simpa [Game.init, moverByte] using hMv
    have hcheck0 : ∀ j (hj1 : j < (Game.init p).history.length) (hj2 : j < maxHistory),
        readBytes s'.mem posBlock (Gen.off_history_check + j) 1 =
          .ok (encodeLE 1 (if ((Game.init p).history.get ⟨j, hj1⟩).check then 1 else 0)) := by
      intro j hj1 hj2
      have hj0 : j = 0 := by simp [Game.init] at hj1; omega
      subst j
      simpa [Game.init] using hCk
    exact FullRel.of_parts hmn hh hpos hlen hhist0 hmover0 hcheck0
