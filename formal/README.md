# tinyshogi — formal specification and verification (Lean 4)

This directory holds a Lean 4 specification of the shogi rules implemented by
`src/shogi.c`, proofs about it, and (in progress) machine-checked proofs that
the C code refines the specification. The full plan, with milestones T0–T12,
is in [PLAN.md](PLAN.md).

Policy: `lake build` with no `sorry`, no Mathlib, no `native_decide`, no
`bv_decide`. Every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound` (checked by `tools/axiomcheck.sh`).

## Build and check

```sh
cd formal
lake build                       # spec, kernel-checked fixtures, MiniC
python3 tools/c2lean.py --check  # Shogi/C/Gen.lean matches src/shogi.c
./tools/axiomcheck.sh            # axiom policy
python3 tools/cdiff.py --n 2000  # compiled C (ASan/UBSan) == Lean spec
```

Requirements: elan (installs the toolchain in `lean-toolchain`) and clang.

Clean `lake build` (from a cold cache) takes about 75 minutes on a single
machine (112 jobs, measured 2026-12-02); incremental builds are fast. CI
budget is 60 minutes, so the expensive jobs run only on demand.

## Status

| Milestone | Scope | Status |
|---|---|---|
| T0 | scaffold, vendored MiniC, forked `c2lean.py`, CI, axiom check | **done** |
| T1 | pieces, positions, SFEN, USI | **done**: executable spec matching the C (incl. its tolerances). `Sfen.parse_print` (round trip for every well-formed position, including the 512-byte limit, `strtoul` and hand-count rules) and `parse_print_reachable`. `Usi.parse_print` |
| T2 | attacks, pseudo moves, legality, uchifuzume | **done**: executable spec. `legalMoves_iff` (fuel-free legality incl. the recursive uchifuzume rule), `legalAux_stable` (the recursion budget is adequate), king safety, no king or self capture, forced promotion, drop rules (hand, empty square, dead row, nifu) |
| T3 | invariants | **done**: `reachable_inv` (shape, no dead pieces), `reachable_kings` (exactly one king per side), `play_familyCount` / `reachable_material` (each unpromoted family is exactly a full set, so `validate_material` holds). make/unmake round trip: four-way tested (below), **todo** as a C proof; **spec-level round trip done** (`Shogi/PlayInverse.lean`): `unplay` restores `encode`-level position after any pseudo-legal move (`unplay_pseudo_drop`, `unplay_pseudo_normal`), with geometry lemmas proving a square never attacks itself. |
| T4 | perft, kernel speed | perft 1 kernel-checked (about 10 s). perft 2–5 compiled (`cdiff`, C tests). One fixture per rule is kernel-checked (5–25 s each) |
| T5 | MiniC/translator extensions | **done for the rules core**: E5 `alloc`, E7 `memcpy`/`memset`, E8 `ctz`. Translator: A-normal form (calls hoisted, short-circuit kept), memory locals, by-value structs, struct results, initialisers, enum typedefs (asserted by the probe), `_Bool`, `NULL`, `abs`, comma, `sizeof`, `static const` and after-init globals (bytes dumped by the probe), `switch` with `break`. Fuel monotonicity (`MiniC.Fuel`). 60/72 functions translate. The remaining 12 are SFEN/USI text I/O (libc `ctype`, `strtok_r`, `snprintf`), `shogi_init` (atomics) and printing |
| T6 | Lean → C tables | **done**: `src/shogi_tables.h` is generated from `Shogi/Tables.lean`; `*_refine` prove that the bytes clang emits equal the Lean tables; `probes_uncapped` (the 10-entry cap never drops an attacker). perft and NPS unchanged |
| T7 | helpers, attacks | layer 1 **done**: 17 helper refinements (piece bytes, types, promotion, hand index, squares, zone, `forced_promotion` = `deadRow`), every input. Layer 2: **`find_king_refines`** (symbolic, every position: the C search returns the spec's king square, stores it through `*square`, or returns 0 with memory unchanged). **`step_square_attacked_refines`** (symbolic, every position/target/attacker: returns 1 iff the spec's single-step attack holds; through `table_probes` and `probesAgree_all`, the probe table is exactly the spec's step geometry). **`square_attacked_refines`** (symbolic: the C attack detector returns exactly the spec's `attacked`, for every position, target and attacker; via `attacked_eq` and the decoded ray tables). **`shogi_is_in_check_refines`** (the C check test is exactly `Position.inCheck`; it composes `find_king` and `square_attacked` through a local allocated in memory). `shogi_piece_attacks_square`: four-way tested |
| T8–T10 | generators, make/unmake, legality, repetition | translated (`Shogi/C/Gen.lean`: move generation, king safety, probe make/unmake, `generate_legal_mut_internal` with the uchifuzume recursion, make/unmake with hash and history, repetition, declaration). The MiniC models agree with C and the spec (T11). Symbolic refinement proofs, every position: **`dropsC_spec`** (`add_pseudo_drops` appends exactly `dropMoves`, in order, hand counts < 256); **`pseudoC_spec`** (`generate_pseudo_for_color` appends a permutation of `pseudoMoves`: horse/dragon slides come before steps; the 7200-move buffer cut is modelled exactly and never triggers (`pseudoMoves_le_7200`)); **`make_probe_spec`** (`make_legal_probe` leaves `encode (p.play m)` in the position block for every pseudo-legal move of a shaped position with at most one king per colour, and records the undo data); **`unmake_spec`** / **`probe_roundtrip`** (`unmake_legal_probe` restores `encode p`). **`king_safety_spec`** (`king_safety_prepare` builds the 84-byte record `ksRec`), with **`ksRec_inCheck`** (its `in_check` byte is `Position.inCheck`), **`ksRec_valid`** and **`ksRec_pinned`** (valid/king bytes, and `pinned[s]` = `pinnedSpec`: on some ray from the king, `s` is the first piece and an attacker slider is next); **`same_king_ray_spec`** (`same_king_ray` = `sameKingRay`, every king/from/to). Fast path of the legality filter: **`fastpath_sound`** (spec level: not in check, a non-king piece that is unpinned, or pinned and moving along the pin ray, never leaves the king attacked; ray geometry kernel-checked in `Geom.lean`, about 5 min), **`np_spec`** (the loop's `needs_probe` code computes `needsProbeC` from the record), **`skip_sound`** (`needsProbeC = false` implies the move is legal) and **`cKeep_eq`** (the C's two-path per-move decision equals the spec's `legalAux` test, given the recursive reply count). Loop iterations: **`iter_fast`** (fast path: copy, flags, `add_move`, `continue`) and **`probe_path`** (moves other than pawn drops: probe, check test, unprobe, keep exactly the legal ones; position restored). Memory frames for `square_attacked`/`shogi_is_in_check` via a generic no-write lemma (`NoWrite.lean`). **`probe_path_drop`** (pawn drops: kept exactly when legal and, if checking, the opponent has a reply, given `RecSpec` for the recursive call). Combined: **`iter_one`** (one iteration of the C loop appends a pseudo-legal move exactly when the spec's `legalAux` test keeps it, position unchanged). **`legal_loop`** (the whole filtering loop: over the pseudo-legal moves in the C's array it appends exactly `keepBytes`, the spec-kept moves, and leaves the position unchanged, given `RecSpec`, with bounded allocation per iteration). **`reachable_kingsUnique`** (positions reached by legal play satisfy `KingsUnique`). Glue: **`generate_pseudo_wrap`**, **`pseudoC_moves`** (the C's pseudo bytes are a move list that is a permutation of `pseudoMoves`) and **`keepBytes_perm`** (its kept moves are a permutation of `legalAux`). Body segments of `generate_legal_mut_internal`: **`legal_prologue`** (empty 7200-move pseudo buffer), **`legal_call_pseudo`** (fills it with `pseudoC`), **`legal_count_init`** (empty output buffer), **`legal_safety`** (mover and `ksRec`, allocator state preserved), **`legal_return`** (returned count = stored moves, capped). **`generate_legal_refines`** (whole function: with an output array of ≥ 7200 moves, `generate_legal_mut_internal(…, 1)` returns, writes the bytes of a reordering of `legalAux (fuel+1) p` and returns its length; assumes `RecSpec` for the pawn-drop replies and ≤ 7200 pseudo moves). **todo** (pseudo generation into the 7200-move buffer, `king_safety_prepare`, return count), the 7200-move bound proved by `pseudoMoves_le_7200`, the induction over the recursion (`RecSpec_discharge`, DONE), full make/unmake with hash and history, repetition |
| T11 | differential testing | **done**: C (ASan/UBSan) vs spec on SFEN, legal moves, random walks, perft, game results (repetition, perpetual check, declaration). The **MiniC model of the C** vs compiled C vs spec on attacks, full legal-move generation, make-move (position and 64-bit Zobrist hash), and make/unmake round trips (both paths). python-shogi 1.1.1 with `--oracle` |

### Entry points (M6, 2026-11-18)

`Shogi/C/Proofs/EntryPoints.lean` proves **`shogi_position_copy_active_spec`**
(fid 37): the full 14-step `ExS` chain of the C copy, the frame property
(every block other than `dst` is unchanged), and the copied bytes at every
field the rules core reads (board, hand, side, move_number, hash, king
squares, clamped history length, history keys, mover/check, stored length).
`shogi_generate_legal_mut_spec` (fid 36) wraps `generate_legal_refines` and
carries the uchifuzume `RecSpec` hypothesis *locally* as its induction
hypothesis; `Shogi.C.Proofs.RecSpec_discharge` proves that sub-spec outright
(strong induction on `pawnsInHands`, decreasing allocation budget, axiom-clean).
They are composed by `Shogi.C.Main.shogi_generate_legal_mut_correct` (R1),
which states the fid 36 result with no `hrec`/`RecSpec` hypothesis.
`shogi_generate_legal_spec`
(fid 38) proves the wrapper around it: guard, fresh 41088-byte work block, the
fid 37 copy call, the internal-generator call and the returned count, under
an explicit `CopyGenSpec` hypothesis for that call. Discharging `CopyGenSpec`
requires generalising `generate_legal_refines` from the 114-byte `encode p`
prefix to a full 41088-byte block with the same field prefix; it is the remaining
gap. All three entry-point theorems are axiom-clean (three standard axioms,
no `sorry`/`native_decide`).

**Known gap (2026-11-19 review, PLAN.md F2/R2).** Every position-block
theorem (fid 35/36 and the layers below) assumes the block is exactly the
114-byte `encode p`, whose `move_number` and `hash` bytes are zero. A real
`ShogiPosition` is 41088 bytes with a non-zero hash, so these results do not
yet cover positions the engine builds. R2 closes this gap with a
block-extension lemma for MiniC and an encoding that is parametric in those
12 bytes.

### Findings

* **Pseudo-move buffer margin** (measured 2026-11-16, `tools/maxpseudo.py` +
  `tools/maxpseudo.c`): over positions satisfying the provable material
  invariants (each unpromoted family a full set across board and both hands,
  one king per side), the maximum of `generate_pseudo` found by greedy/random
  walks, corpus mining, and batched local search is **591**
  (e.g. `R8/2S1K1SS1/4B4/9/9/9/9/9/1L1L2k1L b 18PL3NS3GBRng 1`); the best
  game-reachable position found in play is 520. `SHOGI_MAX_MOVES` was raised
  to 7200 (M5), and `Shogi.MoveCount.pseudoMoves_le_7200` proves that the
  buffer never truncates; the old `h600` bound is gone.
* **python-shogi 1.1.1** allows a pawn-drop mate when the only piece that could
  capture the pawn is pinned (e.g. `9/9/gN7/P3+s4/4+p4/3g1L+s1p/k1p5p/3+PPP3/KG2r4
  w 3pSs2P 45`, `P*9h`). After the drop it reports checkmate itself. tinyshogi
  and the spec reject the drop. This position is now a kernel-checked fixture.
* **tinygltf `c2lean.py`** crashed on enumerators with implicit values, and
  translated a `for` condition before its init declaration. Both are fixed
  here and should go upstream.
* **Vendored `Hoare.lean`** referenced `C.store` after the namespace rename and
  had never compiled. Fixed.

## Layout

| File | Contents |
|---|---|
| `Shogi/Basic.lean` | colours, piece types (C codes), pieces, squares, moves, promotion zone, dead rows |
| `Shogi/Position.lean` | positions, hands, start position, material and king counts |
| `Shogi/Sfen.lean` | SFEN parse/print matching `shogi_position_from_sfen` / `write_sfen` |
| `Shogi/Usi.lean` | USI move parse/print, `parse_print` |
| `Shogi/Rules.lean` | attacks, pseudo-legal moves, drops, promotion, legality with uchifuzume, perft |
| `Shogi/Game.lean`, `Shogi/Declaration.lean` | history, sennichite with perpetual check, declaration, game result |
| `Shogi/Theorems.lean` | theorems about the rules (T2/T3) |
| `Shogi/SfenTheorems.lean` | SFEN round trip (T1) |
| `Shogi/Tables.lean` | attack tables (Lean source of `src/shogi_tables.h`) |
| `Shogi/Tests.lean`, `Shogi/RuleTests.lean` | kernel-checked fixtures |
| `Shogi/C/Model.lean` | abstraction: spec position ↦ `ShogiPosition` bytes, MiniC memory |
| `Shogi/AttackSpec.lean` | target-centred form of `attacked` (rays from the target) |
| `Shogi/TablesSpec.lean` | the probe table equals the spec's step-attack geometry (kernel-checked) |
| `Shogi/C/Proofs/Helpers.lean`, `Tables.lean`, `FindKing.lean`, `StepAttack.lean`, `SquareAttack.lean`, `InCheck.lean` | C refinement proofs (`FindKing.lean` sets up the method for loops over the board) |
| `Shogi/C/Proofs/AddMove.lean` … `DropsSpec.lean`, `Pseudo1`–`5`, `PseudoSpec.lean` | move generators: buffer model, `add_step`/`add_slide`/`add_pseudo_drops`, `generate_pseudo_for_color`, relation to `pseudoMoves` |
| `Shogi/C/Proofs/PlaySpec.lean`, `Probe1`–`9`, `Unmake.lean` | `Position.play` as byte edits, `make_legal_probe` / `unmake_legal_probe` |
| `Shogi/C/Proofs/KS1`–`3.lean`, `SameRay.lean` | `king_safety_prepare` (check and pin detection), `same_king_ray` |
| `Shogi/C/Proofs/FastPath.lean`, `Geom.lean`, `Geom2.lean`, `FastGlue.lean`, `NeedsProbe.lean` | soundness of the legality filter's no-probe fast path |
| `Shogi/C/Proofs/LegalIter.lean`, `LegalProbe.lean`, `LegalIter2.lean`, `LegalLoop.lean`, `NoWrite.lean`, `KingsUniq.lean` | the legality loop |
| `Shogi/C/Proofs/EntryPoints.lean` | public entry points: `shogi_generate_legal_mut` (fid 36, wraps the generator) and `shogi_position_copy_active` (fid 37, full copy spec) |
| `MiniC/Fuel.lean` | interpreter fuel monotonicity (tinyshogi addition) |
| `tools/GenTables.lean` | untrusted Lean → C emitter |
| `Shogi/C/Gen.lean` | **generated** from `src/shogi.c` by `tools/c2lean.py` — do not edit |
| `MiniC/*.lean` | MiniC semantics and proof rules, vendored from tinygltf (MIT, `MiniC/LICENSE-MIT`) |
| `CDiff.lean`, `tools/cdiff.py`, `tools/cdiff_c.c` | differential testing |

## What is trusted

The Lean kernel; the MiniC semantics (`MiniC/Semantics.lean`); `tools/c2lean.py`
and clang's front end; an LP64 little-endian target; the C compiler (proofs do
not reach machine code). See PLAN.md §6 for the full list, including what is not
modelled.

tinyshogi's additions to the MiniC semantics (all trusted, all exercised by the
four-way `cdiff`):

| Ext | Construct | Semantics, and what it does not detect |
|---|---|---|
| E5 | `Stmt.alloc` | fresh zero-filled block for an address-taken, array or struct local. The next block number lives in block 0. Blocks are never freed, so use after return and reads of uninitialised locals are **not** UB in the model |
| E7 | `Stmt.memcpy`, `Stmt.memset` | C semantics on byte ranges; overlapping `memcpy` is UB |
| E8 | `UnOp.ctz` | lowest set bit; `ctz 0` is UB |

Translator lowerings (validated by `--check`, `cdiff` and the four-way runs):
calls are hoisted out of expressions into statements, with `&&`, `||` and `?:`
expanded into `if` so short-circuiting is kept. Postfix `++`/`--` become
temporaries. By-value struct parameters are copied by the callee on entry.
Struct results go through a hidden first parameter. Struct assignment and
initialisation become `memcpy` or per-field stores. `static const` local
arrays are re-initialised per call (they are read-only). Global table bytes,
layouts and the enum representation are measured by a probe compiled with the
same clang.

## Attribution

`MiniC/` and `tools/c2lean.py` come from the `formal/` directory of
[syoyo/tinygltf](https://github.com/syoyo/tinygltf) (`release` @ `97789b3`,
MIT licence). Each file states its origin and what was changed.


## Status addendum (2026-11-30, R4–R7)

The sections above describe the T0–T11 baseline. Later work adds the following
axiom-clean proofs; all new modules are imported by `Shogi.lean` and covered by
`lake build` (112 jobs), `tools/axiomcheck.sh` (three standard axioms only),
`python3 tools/c2lean.py --check` and `./tools/check_all.sh`.

| Area | Module | Result |
|---|---|---|
| R2/R4a | `Shogi/C/Proofs/FullRel.lean` | `ZobristIn`, `FullRel`, `position_hash_refines_full` (exact memory preservation), `history_writes_facts`, `reset_history_tail_refines`, `fullRel_init_of_fields` |
| R4 | `ResetScan.lean`, `TailPrefix.lean`, `ResetHistory.lean` | **fid 40 complete**: `reset_history_loop0_runs` (81-square king scan), `tailPrefix` (114-byte prefix preserved by the tail), and `reset_history_refines` yielding `FullRel` for `Game.init p` via `FullRel.of_parts` |
| R5 (partial) | `MakeMove.lean`, `MakeMoveTail.lean`, `MakeReject.lean` | fid 41 undo-record copy (`make_move_internal_prologue`), the null-position early-reject path, and reject-path `FullRel` preservation (`make_move_reject_preserves_FullRel`) with the final-facts packaging theorem `fid41_fullRel_of_final_facts`. Byte-store helpers for every live field (move number, cached hash, side toggle, board, hand, history hash/mover/check/length), their `readBytes`/frame facts, the fid 42 wrapper-call lemmas, and the fid 42/43/45/46/47 early-reject executions plus the fid 47 success path. The full fid 41 make success path and the remaining fid 42–47 success paths are still open |
| R6 (partial) | `Repetition.lean`, `DeclarationFid.lean` | `NoCollision`, `noCollision_init`, both fid 51 early-reject legs and `repetitionEarly_false_of_valid`, the full-body fid 51 reject execution (`repetition_result_reject`), the fid 50 early-reject legs (null, valid colour, bad colour), the full-body fid 50 reject execution, declaration-points/`declarationWin` spec lemmas, and the `Game.result` / `Game.repetition` branch spec lemmas. The repetition/hash loops, the C-to-spec declaration values and the game-result capstone are still open |
| R7 | `Shogi.lean`, `tools/` | Every new proof module is imported by `Shogi.lean`, so `lake build` checks all of them; `tools/check_all.sh` bundles `lake build`, `axiomcheck.sh`, `c2lean --check`, the C/Lean differential smoke test and `git diff --check`. F9 is resolved: `AxiomCheck.lean` now walks the environment and audits every `Shogi`/`MiniC` declaration (about 7000) for non-standard axioms automatically, in addition to the explicit `#print axioms` list for root-level helpers |

No `sorry`, `native_decide`, `bv_decide` or Mathlib is used. Several large
generated bodies remain **tested only** by `cdiff`; the table above is the
authoritative list of symbolic C-refinement proofs.
