/- Run with `lake env lean tools/AxiomCheck.lean`; tools/axiomcheck.sh fails
   if any theorem depends on an axiom other than propext, Classical.choice,
   Quot.sound (in particular `sorryAx` or `Lean.ofReduceBool`). -/
import Shogi
import Shogi.C.Proofs.StepPieceAttacksSpec
import Lean
open Lean

/- Automatically audit every declaration in the `Shogi`/`MiniC` namespaces
   (F9): unlike the hand-maintained `#print axioms` list below, this catches
   newly added theorems without an edit here. Root-level helpers from the
   project are still covered by the explicit list. -/
run_cmd do
  let env ← getEnv
  let allowed : NameSet := {`propext, `Classical.choice, `Quot.sound}
  let mut bad : Array (Name × Name) := Array.empty
  let mut cnt : Nat := 0
  for (n, _ci) in env.constants.toList do
    if n.getRoot = `Shogi || n.getRoot = `MiniC then
      cnt := cnt + 1
      let axs ← collectAxioms n
      for a in axs do
        if !allowed.contains a then
          bad := bad.push (n, a)
  logInfo ("axiomcheck: scanned " ++ toString cnt ++ " Shogi/MiniC declarations, " ++
    toString bad.size ++ " use a non-standard axiom")
  for (n, a) in bad do
    logInfo ("  " ++ toString n ++ " depends on " ++ toString a)
  if !bad.isEmpty then
    throwError "axiomcheck: non-standard axiom in a Shogi/MiniC declaration"

#print axioms Shogi.Usi.parse_print
#print axioms Shogi.Usi.square_fileRank
#print axioms Shogi.PieceType.handIndex_ofHandIndex
#print axioms Shogi.PieceType.unpromote_promote
#print axioms Shogi.Position.legalMoves_iff
#print axioms Shogi.Position.legalAux_stable
#print axioms Shogi.Position.legalMoves_safe
#print axioms Shogi.Position.legalMoves_target
#print axioms Shogi.Position.legalMoves_forced
#print axioms Shogi.Position.legalMoves_drop
#print axioms Shogi.Position.reachable_inv
#print axioms Shogi.Position.reachable_kings
#print axioms Shogi.RuleTests.perft1
#print axioms Shogi.C.Proofs.shogi_piece_refines
#print axioms Shogi.C.Proofs.shogi_piece_type_total
#print axioms Shogi.C.Proofs.shogi_piece_color_total
#print axioms Shogi.C.Proofs.shogi_piece_type_refines
#print axioms Shogi.C.Proofs.shogi_piece_color_refines
#print axioms Shogi.C.Proofs.shogi_is_promoted_refines
#print axioms Shogi.C.Proofs.shogi_can_promote_refines
#print axioms Shogi.C.Proofs.promoted_type_refines
#print axioms Shogi.C.Proofs.shogi_unpromoted_type_refines
#print axioms Shogi.C.Proofs.hand_index_refines
#print axioms Shogi.C.Proofs.piece_letter_refines
#print axioms Shogi.C.Proofs.row_of_refines
#print axioms Shogi.C.Proofs.col_of_refines
#print axioms Shogi.C.Proofs.square_at_refines
#print axioms Shogi.C.Proofs.on_board_refines
#print axioms Shogi.C.Proofs.in_promotion_zone_refines
#print axioms Shogi.C.Proofs.forced_promotion_refines
#print axioms MiniC.fuel_mono_step
#print axioms Shogi.C.Proofs.step_attack_probes_refine
#print axioms Shogi.C.Proofs.step_attack_probe_count_refine
#print axioms Shogi.C.Proofs.attack_rays_refine
#print axioms Shogi.C.Proofs.attack_ray_length_refine
#print axioms Shogi.C.Proofs.attack_ray_masks_refine
#print axioms Shogi.Tables.probes_uncapped
#print axioms Shogi.Position.legalAux_stable
#print axioms Shogi.Position.reachable_material
#print axioms Shogi.Position.reachable_materialOk
#print axioms Shogi.Position.play_familyCount
#print axioms Shogi.Sfen.parse_print
#print axioms Shogi.Sfen.parse_print_reachable
#print axioms Shogi.C.Proofs.find_king_refines
#print axioms Shogi.C.Proofs.step_square_attacked_refines
#print axioms Shogi.Tables.probesAgree_all
#print axioms Shogi.Position.attacked_eq
#print axioms Shogi.Position.slide_eq_ray
#print axioms Shogi.C.Proofs.square_attacked_refines
#print axioms Shogi.C.Proofs.shogi_is_in_check_refines
#print axioms Shogi.C.Proofs.add_move_spec
#print axioms Shogi.C.Proofs.add_normal_move_spec
#print axioms Shogi.C.Proofs.add_step_spec
#print axioms Shogi.C.Proofs.add_slide_spec
#print axioms Shogi.C.Proofs.add_pseudo_drops_spec
#print axioms Shogi.C.Proofs.dropsC_spec
#print axioms Shogi.C.Proofs.generate_pseudo_spec
#print axioms Shogi.C.Proofs.pseudoC_spec
#print axioms Shogi.C.Proofs.make_probe_spec
#print axioms Shogi.C.Proofs.unmake_spec
#print axioms Shogi.C.Proofs.probe_roundtrip
#print axioms Shogi.C.Proofs.king_safety_spec
#print axioms Shogi.C.Proofs.ksRec_inCheck
#print axioms Shogi.C.Proofs.same_king_ray_spec
#print axioms Shogi.C.Proofs.ksRec_pinned
#print axioms Shogi.C.Proofs.ksRec_valid
#print axioms Shogi.C.Proofs.fastpath_unpinned
#print axioms Shogi.C.Proofs.fastpath_along
#print axioms Shogi.C.Proofs.fastpath_pinned
#print axioms Shogi.C.Proofs.fastpath_sound
#print axioms Shogi.C.Proofs.skip_sound
#print axioms Shogi.C.Proofs.cKeep_eq
#print axioms Shogi.C.Proofs.np_spec
#print axioms Shogi.C.Proofs.pd_spec
#print axioms Shogi.C.Proofs.iter_fast
#print axioms Shogi.C.Proofs.probe_path
#print axioms Shogi.C.Proofs.probe_path_drop
#print axioms Shogi.C.Proofs.iter_slow
#print axioms Shogi.C.Proofs.iter_one
#print axioms Shogi.C.Proofs.reachable_kingsUnique
#print axioms Shogi.C.Proofs.probe_roundtrip_reachable
#print axioms Shogi.C.Proofs.legal_loop
#print axioms Shogi.C.Proofs.generate_pseudo_wrap
#print axioms Shogi.C.Proofs.pseudoC_moves
#print axioms Shogi.C.Proofs.keepBytes_perm
#print axioms Shogi.C.Proofs.legal_prologue
#print axioms Shogi.C.Proofs.legal_call_pseudo
#print axioms Shogi.C.Proofs.legal_count_init
#print axioms Shogi.C.Proofs.legal_safety
#print axioms Shogi.C.Proofs.legal_return
#print axioms Shogi.C.Proofs.legal_index_init
#print axioms Shogi.C.Proofs.buf_bridge
#print axioms Shogi.C.Proofs.generate_legal_main
#print axioms Shogi.C.Proofs.generate_legal_refines
#print axioms Shogi.C.Proofs.checkingPawnDrop_unique
#print axioms Shogi.C.Proofs.checkingPawnDrops_le_one
#print axioms Shogi.C.Proofs.dropMoves_nodup
#print axioms Shogi.pseudoMoves_le_7200
#print axioms Shogi.C.Proofs.shogi_position_copy_active_spec
#print axioms Shogi.C.Proofs.shogi_generate_legal_spec
#print axioms Shogi.unplay_normal
#print axioms Shogi.unplay_drop
#print axioms Shogi.unplay_pseudo_drop
#print axioms Shogi.attackSquares_ne_self
#print axioms Shogi.unplay_pseudo_normal
#print axioms Shogi.ray_ne_self_finite
#print axioms Shogi.square_offset_ne_self
#print axioms Shogi.stepOffsets_ne_zero_color
#print axioms Shogi.slideTargets_sub
#print axioms Shogi.boardMoves_mem_attack
#print axioms Shogi.C.Proofs.shogi_generate_legal_mut_spec
#print axioms Shogi.unplay_pseudo
#print axioms Shogi.pawn_attackSquares_mem
#print axioms Shogi.square_offset_injective
#print axioms Shogi.pawn_drop_attack_unique
#print axioms Shogi.C.Proofs.at_most_one_checking_pawn_drop_in
#print axioms Shogi.C.Proofs.at_most_one_checking_pawn_drop_in_drop
#print axioms Shogi.C.Proofs.recCharge_sum_le
#print axioms Shogi.C.Proofs.recCharge_sum_eq
#print axioms Shogi.C.Proofs.recCharge_sum_le_tight
#print axioms Shogi.C.Proofs.sum_charge_le
#print axioms Shogi.C.Proofs.RecSpec_discharge
#print axioms Shogi.Game.init_wf
#print axioms Shogi.Game.occurrences_spec
#print axioms Shogi.Game.repetition_none_of_lt_four
#print axioms Shogi.Game.guard_eq
#print axioms Shogi.Game.play_wf
#print axioms Shogi.Position.reachable_opp_not_in_check
#print axioms Shogi.C.reachable_rulesInv
#print axioms Shogi.C.RulesInv.kingsUnique
#print axioms Shogi.C.shogi_generate_legal_mut_correct
#print axioms Shogi.C.encodeW_length
#print axioms Shogi.C.encode_length
#print axioms Shogi.XorList.xorList_self
#print axioms Shogi.XorList.foldl_eq_xorList
#print axioms Shogi.Position.zobrist
#print axioms Shogi.Position.zobristBoard_eq_xor
#print axioms Shogi.Position.zobrist_side_flip
#print axioms MiniC.ExS_ext
#print axioms MiniC.ExS_mem_ext
#print axioms Shogi.C.Proofs.same_move_spec
#print axioms Shogi.C.Proofs.shogi_generate_pseudo_spec
#print axioms Shogi.C.Proofs.shogi_generate_pseudo_for_color_spec
#print axioms Shogi.C.Proofs.boardFamCount_81
#print axioms Shogi.C.Proofs.hand_index_compose
#print axioms Shogi.C.Proofs.board_helper_calls
#print axioms Shogi.C.Proofs.boardFamCount_succ
#print axioms Shogi.C.Proofs.byteFam_bound
#print axioms Shogi.C.Proofs.slot_index
#print axioms Shogi.C.Proofs.slot_load
#print axioms Shogi.C.Proofs.array_write_other
#print axioms Shogi.C.Proofs.loop0_body
#print axioms Shogi.C.Proofs.loop0_runs
#print axioms Shogi.C.Proofs.hand_byte_val
#print axioms Shogi.C.Proofs.ev_hand_byte0
#print axioms Shogi.C.Proofs.ev_hand_byte1
#print axioms Shogi.C.Proofs.slot_load_u
#print axioms Shogi.C.Proofs.loop1_body
#print axioms Shogi.C.Proofs.loop1_runs
#print axioms Shogi.C.Proofs.validate_material_spec
#print axioms Shogi.C.Proofs.slide_geom_finite
#print axioms Shogi.C.Proofs.guard_ev
#print axioms walkErr_slide
#print axioms walkErr_eq_rayWalk_aux
#print axioms Shogi.C.Proofs.rayWalk_clear
#print axioms Shogi.Position.mem_slide_go_at
#print axioms Shogi.C.Proofs.ray_nodup_finite
#print axioms Shogi.C.Proofs.ray_index_finite
#print axioms Shogi.C.Proofs.ray_suffix_finite
#print axioms Shogi.C.Proofs.ray_walk_loop
#print axioms Shogi.C.Proofs.step_piece_attacks_spec
#print axioms Shogi.C.Proofs.shogi_piece_attacks_square_spec
