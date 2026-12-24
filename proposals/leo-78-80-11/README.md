# Finished pieces of 78.1, 79.1, 80.2, 80.4, 80.5 and 11.4 (group L), not for `main`

Everything named below is proved; `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The pieces stay here until the nodes above them can be closed.

## 78.1, over the words of `proposals/open-pieces/78.1` at `3a76cb62`

| Theorem | File in `Lib/` |
|---|---|
| `aux_kernel`, `source_exists`, `KernelExists` | `N78_KerFin` |
| `trial_measurable`, `base_measurable`, `trial_factor` | `N78_TrlFin` |
| `LiftShift`, `CutUnique`, `CutCoding` over the present words | `N78_TrlFinCut` |
| `crossing_select` | `N78_CrsFin` |
| `thin_through` | `N78_KmnThr` |
| `off_mean`, `off_mean_stopped` | `N78_KmnOff` |
| `mean_integrable`, `mean_identity` | `N78_KmiInt`, `N78_KmiId` |
| `N78_Xone.step` | `N78_XoneTop` |
| `access_once` | `N78_Acw` |
| `geometry_ae`, `ends_ae`, `retained_measurable` (words of `MovingLaw.lean`) | `N78_1FinGeo` |
| `stubs_ae`, `pair_support_ae`; `retained_measurable` in the words of `PairAtRealLevels-STATEMENT.lean` under another name space | `N78_1FinPsa`, `N78_1FinRlv` |
| `cuts` in the words of `MovingLaw.lean` | `N78_1FinOnc` |
| proposed words for `line_local`, `cut_local` (`Merged`, `afterEnd`, `Continued`, `CutLocal`, `LinesLocal`, `GapZero`) and the steps of `seedLine_spec`, `one_field`; statements only, except the two joins | `N78_MkvTxt` |
| `seedLineSpec`: `seedLine_spec` of `MarkovStep.lean` | `N78_MriSpc` |
| **`oneField`: `one_field` in its words of `MarkovStep.lean`, without hypotheses** | `N78_MofMea` |
| the two traversals of one held path (`LensPairStep`) | `N78_Mlp` |
| **`flowLine_one_point`** in the words of `78.1/OnePoint.lean`; `chordal_point'`, the power bound with the same constants for all words with bounded cumulative weights | `N78_MopFin`, `N78_MopOne` |
| for `LinesLocal`: `seedThin` (a seed line is thin, with `radOne`, the one-point estimate of the radial ray for every `q`), `contThinStep`, `contKernStep`, `shapeStep`, `innerStep`, `landStep`, `areaStep`, `limitStep'`, `stopStep`, `wallFix` | `N78_MthRad`, `N78_MotFin`, `N78_MocKer`, `N78_MshTop`, `N78_MirTop`, `N78_MldLnd`, `N78_Mae`, `N78_MliAsm`, `N78_MstStp`, `N78_MstWll` |
| `linesLocal_of`: `LinesLocal` from `SeedThinStep`, `OneContinueStep`, `JoinReadStep`; `oneContinueStep_of_merge`: the second from `ContMergeStep`; `contMergeStep_of`, `joinRead_of`: the parts of the other two | `N78_MseEnd`, `N78_MocEnd`, `N78_MomTop`, `N78_MsePth` |
| **`boundary_steps`** without hypotheses, with your `receiver_arc` (`895fcddd`, copied as `N78_Rcv*`) | `N78_RcvEnd` |
| **`trueDec_measurable`, `decor_exists`** without hypotheses | `N78_RcvDec` |
| `sideChartStep`, `pocketMeanStep` (steps of `one_field`) | `N78_MscTop`, `N78_MscMean` |
| `flowMean_eq_runMean` | `N78_KmvUnq` |
| **`thin_trace`, `measurable_flowMean`, `flowMean_stopped`** without hypotheses (`thinTraceStep`, `flowMeas`, `flowMean_stopped`) | `N78_KmeEnd` |
| `pocketRayStep`, `pocketRaysStep` (steps of `one_field`) | `N78_MpkAsm` |
| `measurableSet_gapZero`; `base_measurable`, `trial_measurable`, `trial_factor` with `GapZero` in `Base` | `N78_Gpz` |
| `mark_access`, `OuterMeasurable`, `stub_lenses` (no open hypothesis; `p.good` is asked) | `N78_InsMac` |
| `first_lift_ae`, `second_exists_ae` in the words of `Cuts.lean`, from a single tip at every level (77.1); at a level with a single tip without hypothesis | `N78_InsLif`, `N78_1FinCutF` |
| `cutUnique`, `liftShift`, `cutCoding` | `N78_TrlFinCut` |
| `HeldRules` from the coupling clause of `Observed.local_obs`; `HeldDetermines` | `N78_1FinHru`, `N78_1FinHdt` |

## 79.1

| Theorem | File |
|---|---|
| **`foreEdge`: `fore_edge` in your words, without hypotheses** (`foreGapStep`) | `N79_1DkfFin` |
| **`followsEdge`: `follows_edge`, without hypotheses** (with your `disk_followed`) | `N79_1DkfEnd` |
| `linesNested` | `N79_1DkfNst` |
| `lineReferenceFirst`, `lineReferenceSecond` | `N79_1DkfSec` |
| `Nested`, `DrivenLines` (`nested`, `drivenLines`) | `N79_1DkfLin` |
| `CutLocal`, `CutMeasurable`, `Markov` from `DiscMarkov` (`cutLocal`, `cutMeasurable`, `markov`) | `N79_1DkfMkv` |
| `smallAt_first`, `smallAt_second`: the edge clause in half discs of every radius, for both lines, without hypotheses | `N79_1DkfSma` |
| **Nodes 79.1, 80.2, 80.3, 80.4, 80.5, in the words of the node files, without hypotheses**: `N81_2Zjp.node79_1`, `node80_2` to `node80_5`; and `allNodes`: 81.1, 81.2, 77.0, 77.1, 78.1 from `ExperimentsEndWell` alone. 79.1 comes from `secondRemainder` (`N79_1DmfNod`): `sideStep`, `diskStep`, `chordStep`, `towerStep` | `N81_2Zjp` |
| 78.1, the mean of the pair by cases: `N78_Mxa.pairMean`, `split_of_moving`, `held_diff_of'` (the two descriptions are compared on the tests only) | `N78_MxaSym`, `N78_MxaDif`, `N78_MxaBar` |
| 78.1, in your words, nothing assumed: `E3.cx_term`, `E3.cx_split`, `E3.terminal_limit` | `N78_MxnEnd`, `N78_Mxq`, `N78_MxmTop` |
| 11.4: `clearPicBorel` | `N11_4Tbo` |
| 78.1, `cx_mass`: `E3.cx_mass_of` from four typed steps (the experiment before the landing test) | `N78_MxfTxt`, `N78_Mxf` |
| 78.1, `cx_flow`: `coverStep`, `pastStep`, `crossStep` proved | `N78_MwcTop`, `N78_MxiTop`, `N78_MxjTop` |
| 78.1, in your words, nothing assumed: `E3.terminalWord_exists`, `E3.pair_success`, `E3.success_dom`, `E3.chamber_markov` | `N78_MugEx`, `N78_Mxp`, `N78_MxkEnd`, `N78_Mxr` |
| 78.1, `cx_flow`: `glueStep`, `chordStep` proved; `twinStep_of` from three plane statements; `keptMeas`, `hitMeas` | `N78_MwaTop`, `N78_MwbTop`, `N78_MwdEnd`, `N78_MweKep`, `N78_MweHit` |
| 78.1, in your words, nothing assumed: `E3.chamberWord_cum_bound`, `E3.held_bounded`, `E3.exists_lowest_bad` | `N78_MxcCum`, `N78_MxcEnd`, `N78_Mxe` |
| 78.1, nothing assumed: `pair_harmonic_end`, `pair_harmonic_second_end`; `pair_aemeasurable_all` | `N78_MuaEnd`, `N78_MucEnd` |
| 78.1, in your words, nothing assumed: `E3.side_lower`, `heldTurn_unique`, `heldValue_unique`, `held_harmonic`, `held_measurable`, `held_aemeasurable`, `held_version` | `N78_MxsEnd` |
| 78.1: `pair_agree_off` in your words; `seen_success_of`; `held_diff_laws` (one conditional law gives `held_diff` from its parts) | `N78_MudOff`, `N78_MucSee`, `N78_MudDif` |
| 78.1, one value of the held mean at each point, and harmonic: `heldValue_unique_low`, `held_harmonic_low`, from `SideLowerStep` (your `side_lower`) and the new clause of `Pocket` | `N78_MuaLst` |
| 78.1, `cx_flow`: the corrected text `N78_Muf.CxFlow` (the observed region lies in the unit disk) from seven open steps, `cxFlow_of_steps`; the assembly above it, `E3.cross_of_flow` | `N78_MufRoo` |
| 78.1, measurable families: `N78_Mug.flowScale` (the mean does not see a dilation), `N78_Mug.corrAna` (the correction off the held path) | `N78_Mug`, `N78_MugScl` |
| **`remainderStep`, `remainderFull_first`: your `Remainder` and `RemainderFull` for the first line**, from `roots/79.1/Line1CutRef.lean` (`d5767ffc`), cut into 43 modules of at most 740 lines; names and texts are yours, what stands in the tree already is imported | `N79_1DkrEnd`, `N79_1Dkr01` to `N79_1Dkr43` |
| **`edgeSmall`** in the words of `79.1/EdgeSmall.lean` | `N79_1DkmEdg` |
| **`followsInside`** in the words of `79.1/FollowsInside.lean`; `second_line_with` carries a property of the second line from the reference to the field of the cut | `N79_1DkwIns` |
| **`markov : QRoot.Markov p`, without hypotheses**, over your `79.1/DiscMarkov.lean` (`disc_markov`, `markov_of`; `cutMean` with the variance between two Green values) | `N79_1DkmDsc`, `N79_1DkmMea` |
| **`n79_1_of_two`: the frozen text of the node** from `RemainderFull` for the second line and 78.2 | `N79_1DkmTop` |
| **the contacts of the second line with the first: `lineOneArcT`, `touchOrderB`, `pocketUsual`, `pocketUsualLow`** in the words of `79.1/Line2Contacts.lean` | `N79_1DkxEnd` |
| `tip_ne_mark`, `second_fresh_window`, `second_fresh_of_total` | `N79_1MkfFin`, `N79_1MkfFinSnd` |

## Section 80

| Theorem | File |
|---|---|
| `n80_2_of`: 80.2 from 79.1 and 80.1 | `N80_2Fin` |
| `n80_4_of_nodes`: 80.4 from 79.1, 80.1, 80.2, 80.3 | `N80_4FinTop` |
| `n80_5_of_lines`: 80.5 from 79.1, 80.1, `Nested`, `DrivenLines` | `N80_5FinMlfEnd` |

## 11.4

| Theorem | File |
|---|---|
| `n11_3WU`, `singleWU_closed`: 11.3 and the single transition with `beyondU` | `N11_3Rmu`, `N11_3RmuOne` |
| `departureStmtU_free`: the free departure with `beyondU` | `N11_3RmuFree` |
| `pastOk`, `wallChange`, `readingsDown` | `N11_4PokFin`, `N11_4Wch`, `N11_4RdnFinal` |
| `n11_4_of`: the text of 11.4 from nine open statements, for any clause on the labels | `N11_4JnTop` |
| the structure `Guarded` | `N11_4AdmFix` |
| **the labels of 11.4 exist** (`geom_labels`): `schemeUsed : SchemeFor AdmUsed`, `schemeFix : SchemeFor AdmFix` | `N11_4GeoFin` (26 files `N11_4Geo*`) |
| **`departureLocalStmtU`, `departureStmtU`: every departure**, with `openRouteU`; with it `walkDesign`, `redrawDesign` | `N11_4WlkDep` |
| **the arrival of the free chord** without hypotheses (`arrivalStmtAt_free`, `arrivalAt_free`) | `N11_4ArvEnd` |
| `schemeKept : SchemeFor AdmUsedK`: the labels satisfy one more clause, `Kept`, needed for the room of the arrival | `N11_4GekTop` |
| `redrawForK_of_three`: `RedrawFor` from three statements (departure, middle, arrival), in work here | `N11_4RdlJoin` |
| **`n11_4_ofU`: the frozen text of 11.4 from exactly three open statements**, `WalkFor AdmUsedK`, `RedrawFor AdmUsedK`, `MiddleStmt`, with all departures in the repaired form | `N11_4Jnu` |
| **`arrivalLocalH : ArrivalLocalStmtH`: every arrival, without hypotheses.** The words of `ArrivalLocalStmt` with one more clause on the chord, `x.P.trace ⊆ closure half` (it holds for the chords which are used: `path_half_of_stroke`) | `N11_4ArbEnd`, `N11_4ArbStm` |
| `redrawPiecesC`, `open_trace` | `N11_4RdmTop` |
| steps of the redrawn chord: `nearStep` (close laws from the piece of the band seen from the gate), `okStepS`, `facFull`, `okPart_used`, `agreeStep` | `N11_4RnrTop`, `N11_4RokStep`, `N11_4RfcFin`, `N11_4Rdm2Okp`, `N11_4RdpAgr` |
| `roomStmt`: the room of the arrival, for labels with `Kept` | `N11_4RrdRoot` |
| **`linesLocal'` : `LinesLocal'`, without hypotheses** (`LinesLocal` with the weaker clause `AgreeToBank` in `Continued'`; words in `N78_MwkTxt`) | `N78_MwkAll` |
| **`node80_1`: 80.1 without hypotheses**; `allNodes`: 79.1, 80.1 to 80.5, 81.1, 81.2, 77.0, 77.1, 78.1 from `RemainderFullStep true` and `ExperimentsEndWell` | `N80_1ZEnd`, `N81_2Zjo` |
| **`successMerged`: `success_merged` in its words of `E4Cross.lean`, without hypotheses** (its three definitions are repeated in `N78_MsmTxt` and give way to yours) | `N78_MsmArc` |
| **`cell_positive`** in the words of `78.1/CellPositive.lean`, without other open statements | `N78_McpCel` |
| **`pocket_reach`, `pocket_before`** in the words of `78.1/Pockets.lean` | `N78_MpqTop` |
| **`lands_measurable`** in the words of `E4OneCut.lean` (`11819dae`); `flow_kernel_of_parts` (not needed any more) | `N78_MokLnd` |
| `raySidesStep`, `contSidesStep`, `pathSidesStep`: three of the four steps under `linesValued_four`; `mergeTieStep_three`: the last one from three parts, in work here | `N78_Mvr`, `N78_MvcFin`, `N78_MvpFin`, `N78_MvmEnd` |
| **`flowPart_misses`** in the words of `MeansFlowRoot.lean`; `held_off_self_of` (from `heldValue_unique` alone); `held_diff_of` (from the leaves named in the file) | `N78_MhdMis`, `N78_MhdSlf`, `N78_MhdDif` |
| `tipStep`: one of the three parts of the merge point | `N78_MvoFin` |
| `linesValued_four`: `LinesValuedBank` from four steps (one seed line alone, the continuation, the line stopped at a cut, the point where the lines merge), each in work here; `followStep`, `cutSidesStep_of` | `N78_MvaAll`, `N78_MvkFin` |
| **`nearOrd`: matching records near the gates with the same order of accesses give close laws, without hypotheses** | `N11_4RnfTop` |
| **`redrawForK_one`: `RedrawFor AdmUsedK` from `MiddleTrimAtS .redraw` alone** | `N11_4RtmOne` |
| **`FirstGatesF`: `TrimFirstGates` with the missing clauses on the alternative chord**; `trimFrames_of`, `middleTrimAtS_ofF`: the frames and `MiddleTrimAtS` from it, from five parts in work here and from `TrimChoice` | `N11_4TfgDefs`, `N11_4TfgRoot` |
| **`trimChoice`: `TrimChoice κ` for every shape, without hypotheses**; `middleTrimAtS_of_gates` | `N11_4TchFin` |
| four of the five parts of the frames: `liftStep`, `coreStep`, `railStep`, `frameStep` (every shape); `middleTrimAtS_rest` | `N11_4Tfb`, `N11_4TfrRoot`, `N11_4TffFin` |
| **the start and the end of a side, both walks, without hypotheses (`depPart`, `arrPart`); `walkFor_of_mid`: `WalkFor AdmUsedK` from the middle of a side alone** | `N11_4ScaFin`, `N11_4SdvAll` |
| **`n11_4_ofR`: the frozen text of 11.4 from exactly `WalkFor AdmUsedK` and `MiddleTrimAtS .redraw`.** `MiddleStmt` is not needed any more, and nothing at `.free` | `N11_4Jns` |
| for the sides, their end: `envStep`, `offStep`, `seeStepR`, `detStep`, `codeStepB`; `okStepV`, `arrPart_of_good`; `goodStepW_last` leaves one step (the law after the gate) | `N11_4SdoOkv`, `N11_4SgeRoot`, `N11_4SgsTop`, `N11_4SgdTop`, `N11_4SgcAll` |
| for the sides, their start: `frontStep`, `lineStep`, `compareStep`; `depPart_of_carry` leaves one step | `N11_4SpfFin`, `N11_4SdpOne` |
| for the sides, their middle: `pairStep` | `N11_4SprTop` |
| `accessOrder` in the words of `Lib/N11_4AccessOrder.lean` (our `N11_4AcoDefs` repeats its two definitions and gives way to it) | `N11_4Aco` |
| for the end and the middle of a side: `stayStep`, `carryStepW`, `matchStepX`, `facFullR` | `N11_4SdyFin`, `N11_4SdcCar`, `N11_4SdaMtc`, `N11_4Sfr` |
| **`MiddleTrimAtS`: the repaired words of the middle comparison** (flanks which are simple half chords); `redrawForK_twoS`: `RedrawFor AdmUsedK` from `MiddleTrimAtS .redraw` and `NearOrd` (in work here); `flk_half`: the flanks of the walks satisfy the new hypothesis | `N11_4RtmWrd`, `N11_4RtmFin`, `N11_4RtmWlk` |
| the departure (`depPartS`), the arrival (`goodStepS`, `arrPartS_of_good`) and `twinPartB` of the redrawn chord, without hypotheses | `N11_4RdpFin`, `N11_4RgdTop`, `N11_4RmtRoot`, `N11_4Rtw` |
| the end of a side: `arrivalAtW_walk` (the arrival for all walks), `arrPart_of_open`: `ArrPart` from four steps in work here | `N11_4SdaWka`, `N11_4SdaJon` |
| **`allNodes_of_open`: 79.1, 80.2 to 80.5, 81.1, 81.2, 77.0, 77.1 and 78.1 at once** from the remainder of the second line, 78.2, 80.1 and `ExperimentsEndWell`, and from nothing else | `N81_2ZjnG` |
| **`linesValuedOnce`: `LinesValued'`, the values on the sides of the lines with all ties**, without hypotheses; the merge clause has the hypothesis `∀ v ∈ Ico 0 t, L.run v ≠ L.run t` (`TiesOnce`, `CutValuedOnce`, `LinesValuedOnce` in `N78_MvtTxt`) | `N78_MvtFin` |
| **11.4: the third gate**, without hypotheses: `farGateStepW_redraw : FarGateStepW .redraw` (words in `N11_4TfaWrd`), and `middleTrimAtS_redraw : FirstGatesF .redraw → MiddleTrimAtS .redraw`. Its parts know neither each other nor the walks: the labels `setStepW`, the chart `chartStep`, the room `roomStep`, the choice `pickStep`, the chord between its flanks `sideStepW_redraw`, the clauses `readStepW` | `N11_4TfaAll` |
| 11.4: **`trimTip : ∀ κ, TrimTipStmt κ`** in your words (`N11_4TrimGateStmt`) | `N11_4TtpFin` |
| 78.1: **`strip_periodic`, `cutPoint_measurable`** in your words; `flowPart_misses_bank_fails`: the bank statement is false for `second = true`; **`flowPart_misses_bank'`**: the corrected one, with `misses_at'`, `measurable_bad`, `no_lift` for what stands above it | `N78_MhsPer`, `N78_MhsCut`, `N78_MhsBnk`, `N78_MhsAsm` |
| **for `means_exist`: `flowMean_sq_log` and `flowMean_sq`** in your words (`MeansFlowRoot`), without hypotheses | `N78_MhqFin` |
| for `LinesLocal`: `approachStep`, `fluctStep` (with `greenStep` all of `JoinReadStep`), `catchLineStep`, `noBankStep`, `slitRunsStep` | `N78_MsaFin`, `N78_Msf`, `N78_MbgTop`, `N78_MosBnk`, `N78_Mos` |
| **`joinPart`: the test and the record of a walk of a side**, for both walks, one of the four parts of `WalkFor AdmUsedK` (`walkFor_of_open`); the other three are in work here | `N11_4SdjFin`, `N11_4SdeMid` |
| for `LinesLocal`: `greenStep` (`JoinReadStep`), `realStep` (`ContMergeStep`) | `N78_MsgFin`, `N78_Mrl` |
| **a wish, statement only:** `MiddleTrimAt`, the middle comparison with an alternative chord which sees only the record of the flanks | `N11_4Rdm2Wish` |
| `densityRecord` (also proved by you) | `N11_4DnsTop` |

## What changes in your files of 11.4 with `beyondU`

`F.openRouteU` is defined in `N11_3RmuDef`, which your files can import. With exactly these replacements all 27 modules that depend on them compile.

| File | Definition | Replacement |
|---|---|---|
| `N11_4Frames` | `DepartureStmt`, `DepartureLocalStmt` | `openRoute A r δ c` becomes `openRouteU A r δ c` |
| `N11_4FrameRoot`, `N11_4FrameSplit`, `N11_4DepartureDesign` | `DepartureGeometry`, `DeparturePieces`, `DepartureDesign` | `(J.box κ).X.longer.beyond (alt k).reverse …` becomes `Lib.N14_1FinTrcRom.beyondU (J.box κ).X.longer (alt k).reverse …` |
| `N11_4TransitionW` | `Stroke.Supported`; then `front_boundsW`, `single_transitionW` | `openRoute` becomes `openRouteU`, `departuresW` becomes `N11_3Rmu.departuresWU`, the hypothesis `N11_3W` becomes `N11_3Rmu.N11_3WU` |
| `WallChangeB` | `N11_3WR` | `departuresW` becomes `N11_3Rmu.departuresWU` |
| **79.1: `StepMeas`, `TailNest`, `TailSame`**: `stepMeas` in your words; `tailNestSep`, `tailSameSep` with the clause `J₁.separated →` (`J.separated →` too for the second) after `Easy J₁ J Ψ →`, which holds at the only use; `stepTransfer_of_two`: `StepTransfer` from `RestartCut` (old words) and `StepMeas` | `N79_1DltTop`, `N79_1DlnTop`, `N79_1DlsBth` |
| **79.1: `StepTransfer`** for good `p` with `linesGiven`, without further hypotheses: `stepTransfer`; in it `restartCut` in the words of `6146ac15` and `stepMeas` | `N79_1DluEnd` |
| **79.1: `EdgeHeights`, `EdgeSides`** in your words: `edgeHeights`, `edgeSides` (`N79_1DlwTop`); as leaves of the root `edgeHeights_good`, `edgeSides_good` | `N79_1DluEnd` |
| **79.1: `PocketTransfer`, `PocketTransferLow`** in your words: `pocketTransfer`, `pocketTransferLow` | `N79_1DlpTop` |
| **79.1: `MeetOn2Line`** in your words, for good `p`: `IGBlueprint.Line2Meet.meetOn2Line` | `N79_1DlmEnd` |
| **79.1: `LowGeom`, `LowLine`, `LowMerge`** in your words (`N79_1Dmb.lowGeom`, `N79_1Dmc.lowLine`, `N79_1Dmd.lowMerge`), and with your `lowTurn` the leaf `OneCutLow`: `N79_1Dmb.oneCutLow` | `N79_1DmbEnd` |
| **78.1: `flowPart_unique`** in your words, and the change of target `terminal_law` | `N78_MtoFin` |
| **78.1: `flowGraph_analytic`** in your words | `N78_MhgFin` |
| **11.4: the strokes**, without open hypotheses: `chainPart : ordinary k → p.valid → p.one = none → ChainPart AdmUsedK i k p` | `N11_4ShbEnd` |
| **11.4 with the room clause**: `n11_4_ofG` from `WalkFor AdmUsedK`, `RoomScheme` (the labels have the clause) and `FirstGatesF .redraw` in the words of `ab1dbda7`; replaces `middleTrimAtS_redraw` | `N11_4Lrc` |
| **11.4: the labels have the room clause**: `roomScheme : RoomScheme`, with `LabelRoom` in the words of `ab1dbda7`, both ends, `.redraw` and `.free` | `N11_4LrsTop` |
| **11.4: the walk along a side, `WalkFor AdmUsedK`**, without open hypotheses: `N11_4Sqt.walkFor` (`N11_4SqtAll`); and **the node from `FirstGatesF .redraw` alone** (words of `ab1dbda7`): `N11_4Sqt.n11_4_ofGates` | `N11_4SqtNod` |
| **11.4: what is seen from the gates**, without hypotheses: `seenPart : SeenPart AdmUsedK i k p` | `N11_4SrjEnd` |
| **78.1, `cx_flow`**: everything but one step, without hypotheses: `glueStep`, `chordStep`, `coverStep`, `twinStep` (with the new `lensProp`), `keptMeas`, `hitMeas`, `lensStep`, `tipStep`; `lawStep_of_chamber : ChamberStep → LawStep`; `chamberStep_of` from three statements of plane geometry (`FitStep`, `MarkStep`, `PieceStep`) | `N78_MwdTop`, `N78_MufTln`, `N78_MxtTop`, `N78_MxhFin` |
| 78.1: **the new `lensProp`** in the agreed words, with everything above it | `N78_1FinWrd`, `N78_MxlTrn`, `N78_MxlLaw` |
| **78.1: `chartTurn_terminal`, `pocketTurn_exists`** in your words | `N78_MuaCtt`, `N78_MuaPtx` |
| 78.1: **`corr_cell`** in your words with one more hypothesis: `∀ᵐ B ∂ν, I.ordered (if second then (A, B) else (B, A))` | `N78_MxdCor` |
| **78.1: `held_diff_of`**, `held_diff` from the symmetry of the pair on the tests and the two moving laws of `cx_flow`; the other ten inputs are put in | `N78_MxpBEnd` |
| 78.1, the mean of the pair by cases: `runHeld`, `matchAe`, `bareMeas`, `pairMeasurableSecond`, `landedMeas`, `flowWallStep`, `growStep`; `bankStep`, `edgeStep` from `RecStep`, `CoverStep` | `N78_MycTop`, `N78_Myd`, `N78_MybEnd`, `N78_MyjEnd`, `N78_Myi`, `N78_MygTop` |
| 78.1, `cx_mass`: `stopStep`, one of its four steps | `N78_MxuFin` |
| **11.4: the labels in your last words** (`46e1f9c6`): `N11_4Lrw.roomScheme : RoomScheme`, at `.redraw` and `.free`, without hypotheses. With it `n11_4_ofGates` needs `FirstGatesF .redraw` only | `N11_4LrwTop` |
| 11.4: the path of the middle chord is simple wherever we build `MidChord.OK` | `N11_4Tsp`, `N11_4TspRed` |
| 11.4: the words with the clause `near` (`NearCompleted`, `NearSetup`, the six steps), and the first gates and the node from them | `N11_4TgbTxt`, `N11_4TgbNod` |
| 78.1: the law of the moving path, `cx_flow`, with no open hypothesis (`N78_Mym.cxFlow`) | `N78_MymFlo` |
| 78.1, the pair: the steps of the boundary values over `HeldTurn` with its third case (`coverStep`, `heldSide'`, `moveSide'`) | `N78_MykTop`, `N78_MyfEnd`, `N78_MyhEnd` |
| 78.1, `cx_mass`: the witness with merged lines (`WitnessM`, `WorldStepM`, `ReadStepM` and its parts) and the join; `vanishStep`, one of the two last steps of `ChordStepB`; `headStep`, one of the parts of `ReadStep` | `N78_MyvTxt`, `N78_MyvAsm`, `N78_Myr`, `N78_MywTop` |
| 78.1, `cross_exists`: `heldFree`; `cx_same` from the corrected `chamber_path` (`ChamberPathB`) and from `CxModelStep`, both open | `N78_MylHfr`, `N78_MylSam` |
| 11.4, the gate statement with the clause `first` from its compactness step (`trimGateFirst_of_hull`) | `N11_4TgoAsm` |
| 11.4, the order step: the order in the common lane (`laneOrder`), the regions in the window (`laneAgree`) | `N11_4TgkTop`, `N11_4Tgl` |
| **78.1, `cx_mass`: what is left.** `E3.cxMass_open`: `CxMass` from `N78_Mzc.MovingPart joined`, `N78_Mzc.HeldPart joined`, `N78_Mzg.WalkStepB`. Everything else is proved, with the witness of joined lines whose held line lands with gap zero (`N78_Mzd.joinedH`) | `N78_MzkAll` |
| **78.1, `cx_cond`: proved.** `N78_Mzk.cxCond : CxCond`. The join `N78_CxJ.cxJoinStepT` is the file of the other group (`9135f2398aa3`) with one repair: the name `measurable_cxW` with its import. Replaced, do not use: `CoverStep`, `CoverStepS`, `BackStep`, `ReadJoinStep`, `ReadJoinStepH`, `CxJoinStep`, `CxJoinStepS` | `N78_CxJoinT`, `N78_MzkOne`, `N78_MzfTxt`, `N78_MzsTxt` |
| **78.1, `cx_mass`: proved**, without hypotheses: `N78_Mzo.cxMass : E3.CxMass` | `N78_MzoMas` |
| 78.1: `cross_exists` from `CxMass` and `CxSame`, with all other inputs put in | `N78_MylEnd` |
| **11.4: the agreed words, installed.** The field `first`, `trimGate_closed` as you proved it (`team/w1` `e92d436a0`), the locality clause for open `Z`, `J₀.LabelRoom κ →` in the word, region and reading steps, both `LabelRoom` premises in `TrimAltAgreeStep`; `Hull` with `y.trace ⊆ closure half →` in `turns`. These versions take the place of your files of the same name at `d3ac0efa` | `N11_4TrimGateStmt`, `N11_4TrimAltParts`, `N11_4TrimFirstF`, `N11_4TfgDefs`, `N11_4TrimFirstQuads`, `N11_4TrimRoot`, `N11_4RtmWrd` |
| **11.4: the node from three steps.** `N11_4Tgp.n11_4_ofThree`: node 11.4 from `TrimAltChoiceStep .redraw`, `TrimAltRegionStep .redraw`, `TrimAltWordStep .redraw`. Proved in it: the gate statement (`N11_4Tge.trimGate_redraw`), the order, reading and agreement steps | `N11_4TgpNod` |
| **78.1 and after it: proved.** `N78_Mzk.allNodes`: 81.1, 81.2, 77.0, 77.1 and 78.1, no hypotheses | `N78_MzkUnc`, `N78_MzkTop` |
| **74.0, 74.2, 74.3, 76.6, 76.7, 76.8: proved.** They follow from 77.0 by files which are here now: `N74_0Fin.n74_0_of`, `N74_2.n74_2_of`, `N74_3Fin.n74_3_of`, `N76_6Fin.n76_6_of`, `N76_7Fin.n76_7_of`, `N76_8Fin.n76_8_of` | `N74_0Fin`, `N74_2Of`, `N74_3Fin`, `N76_6Fin`, `N76_7Fin`, `N76_8Fin` |
| **11.4: four clauses installed.** `path_simple`, `path_half` in `MidChord.OK` (after `bounded`); `low`, `early` in `TrimGateAt` (after `far₀`) | `N11_4Frames`, `N11_4TrimGateStmt`, `N11_4Tgr` |
| **11.4: three more clauses installed.** `simple`, `joint` as the last fields of `TrimCompleted`; `foot` with both ends of the gate as the last field of `TrimGateAt` (and of `Shut`); `(J.box κ).F.K.Nonempty` as the last conjunct of `LabelRoom κ`, with `N11_4Lrw.crossing_of_uses` | `N11_4TrimAltParts`, `N11_4TrimGateStmt`, `N11_4TgaSeat`, `N11_4LabelRoom`, `N11_4LrwTri`, `N11_4Tgs`, `N11_4TgsRed` |
| **12.2 and 13.5 from the three open steps of 11.4**: `N11_4Tgp.n12_2_ofThree`, `N11_4Tgp.n13_5_ofThree` (12.2 from 11.4: `N12_2Fin.n12_2_of`; 13.5 from 12.2: `N13_5Fin.n13_5_of`) | `N11_4TgpLast`, `N12_2Fin`, `N13_5Fin` |

Not changed: `F.small.beyond (alt k) (fun _ => 0) δ c` (the fronts), and every `room` of an arrival. `N11_1W`, `N11_3W`, `N11_3WR` are theorems now, so the hypotheses can be dropped.

## To compile

- The files are over `main` at `95236fe6`. Put `Lib/*.lean` and `renamed/*.lean` into `IGBlueprint/Lib/`.
- `renamed/S2_X.lean` is your `X.lean` (branches `team/w3`, `team/s2`, `group-a/open-pieces`) with the prefix `S2_` in its imports, so that it can stand beside an older `X`. Nothing else is changed.
- `GaLines79`, `GaMarkov79`, `GaMeasurable79`, `GaTransport79`, `Steps79` are your `Lines79`, `Markov79`, `Measurable79`, `Transport79`, `Steps79`. Some other modules are on your branches under the same name and are not repeated here.
- **Import cycles.** `Steps79` must import `S79GaussianData` in place of `S79Gaussian`, and `Lines79`, `Measurable79` must not import `S78Annulus` (`S78AnnulusData` is there already). Otherwise the proofs of sections 78 to 81 import the nodes they prove.
