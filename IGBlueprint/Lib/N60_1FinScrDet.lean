import IGBlueprint.Lib.N60_1FinDefs
import IGBlueprint.Lib.N15_3Ret
import IGBlueprint.Lib.N15_1Screen

/-!
# Node 60.1: a visited boundary point is screened (deterministic part)

`screen_stage`: let `t₀` be the first visit of the real point `x ≠ 0` by the trace `η` of a generated stage of infinite lifetime. If the path
restarted at `t₀` is screened from its opening (`EndScreen`), then for `t > t₀` the point `x` is not on the boundary of a component of
`half \ η[0,t]` next to the pole. The unzipping chart sends only the tip `0` to `x` (`N15_3Ret.tip_only`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_3Ret (rawT rawT_mono rawT_zero)
open QuantumZipper (fwdMapInv fwdHull fwdMap)
open QuantumZipper.RS (shiftDrive)

local notation "HH" => QuantumZipper.H

theorem rawT_surj {u : unitInterval} (hu : (u : ℝ) < 1) : ∃ s, rawT s = u := by
  have h1 : 0 < 1 - (u : ℝ) := by linarith
  have h0 : 0 ≤ (u : ℝ) / (1 - u) := div_nonneg u.2.1 h1.le
  refine ⟨⟨(u : ℝ) / (1 - u), h0⟩, Subtype.ext ?_⟩
  show (u : ℝ) / (1 - u) / (1 + (u : ℝ) / (1 - u)) = u
  field_simp
  ring

theorem rawT_lt (s : ℝ≥0) : (rawT s : ℝ) < 1 := by
  show (s : ℝ) / (1 + s) < 1
  exact (div_lt_one (by positivity)).2 (by linarith [s.2])

theorem rawT_le_iff {s s' : ℝ≥0} : rawT s ≤ rawT s' ↔ s ≤ s' := by
  refine ⟨fun h => ?_, rawT_mono⟩
  have h' : (s : ℝ) / (1 + s) ≤ (s' : ℝ) / (1 + s') := h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h'
  have : (s : ℝ) ≤ s' := by nlinarith
  exact this

/-- The trace of a part of a curve given by a raw parametrization. -/
theorem raw_part {p : RawCurve} (hL : 0 < Curve.clock p 1) {F : ℝ≥0 → ℂ} (hF : ∀ s, p (rawT s) = pt (F s)) (r : ℝ≥0) :
    ((Curve.ofRaw p).part 0 (N4_3Rep.Phi p (rawT r))).trace = pt '' (F '' Icc 0 r) := by
  have hI := (N4_3Rep.Phi p (rawT r)).2
  rw [N15_1.trace_part _ le_rfl hI.1 hI.2]
  ext q
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have huI : u ∈ unitInterval := ⟨hu0, hu1.trans hI.2⟩
    rcases hu1.lt_or_eq with h | h
    · obtain ⟨s, hs⟩ := N4_3Rep.Phi_surj p hL ⟨u, huI⟩
      have hsr : s < rawT r := by
        by_contra hn
        have h2 : (N4_3Rep.Phi p (rawT r) : ℝ) ≤ N4_3Rep.Phi p s := N4_3Rep.Phi_mono p (not_lt.1 hn)
        rw [hs] at h2
        exact absurd h (not_lt.2 h2)
      have hs1 : (s : ℝ) < 1 := lt_trans hsr (rawT_lt r)
      obtain ⟨v, rfl⟩ := rawT_surj hs1
      rw [N15_3P.run_ofRaw_eq hL huI hs, hF]
      exact ⟨_, ⟨v, ⟨bot_le, rawT_le_iff.1 hsr.le⟩, rfl⟩, rfl⟩
    · rw [N15_3P.run_ofRaw_eq hL huI (s := rawT r) (Subtype.ext h.symm), hF]
      exact ⟨_, ⟨r, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨N4_3Rep.Phi p (rawT v), ⟨(N4_3Rep.Phi p (rawT v)).2.1, N4_3Rep.Phi_mono p (rawT_mono hv.2)⟩, ?_⟩
    rw [N15_3P.run_ofRaw_eq hL (N4_3Rep.Phi p (rawT v)).2 rfl, hF]

theorem sBall_nhds {x : Sph} {ε : ℝ} (hε : 0 < ε) : sBall x ε ∈ 𝓝 x := by
  have h := (N15_1.continuous_sdist x).continuousAt (x := x)
  have h0 : sdist x x = 0 := by
    have h1 := CurveBorel.norm_vec_sub x x
    rw [sub_self, norm_zero] at h1
    rw [CurveBorel.sdist_eq, show CurveBorel.sarg x x = 0 by linarith]
    simp
  exact h.preimage_mem_nhds (Iio_mem_nhds (by rw [h0]; exact hε))

/-- **The screen at a visited boundary point.** -/
theorem screen_stage {w : Word} {a : Stage} (hg : a.generated) (hfr : a.toDrive.frozen w) (hw0 : a.W 0 = 0) (hl : a.life = ⊤)
    {x : ℝ} (hx : x ≠ 0) {t0 : ℝ≥0} (ht0 : a.η t0 = x) (hmin : ∀ s, s < t0 → a.η s ≠ x)
    (hE : EndScreen (StageMarkov.rpath w t0 a)) {t : ℝ≥0} (hlt : t0 < t) {V : Set Sph}
    (hV : IsComp (half \ pt '' (a.η '' Icc 0 t)) V) (hVp : pole ∈ closure V) : realPt x ∉ closure V := by
  intro hVx
  have hW : Continuous a.W := hfr.1
  have hVc : ∀ s i, Continuous (a.V s i) := hfr.2.1
  set Wr := a.toDrive.realDriver with hWr
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hLT : InteractingSLE.IsLoewnerTrace Wr (fun s : ℝ => a.η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have hηc : Continuous a.η :=
    continuousOn_univ.1 (hγ.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have ht0pos : 0 < t0 := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    have : (x : ℂ) = 0 := by rw [← ht0, ← h]; exact hγ.1
    exact hx (by exact_mod_cast this)
  have htr : (0 : ℝ) < t0 := ht0pos
  set η₀ : ℝ≥0 → ℂ := fun s => InteractingSLE.loewnerTip (shiftDrive Wr t0) s with hη₀
  have hshift : ∀ s : ℝ≥0, η₀ s ∈ QuantumZipper.Hbar ∧
      extendFrom HH (fwdMapInv Wr t0) (η₀ s) = a.η (t0 + s) := fun s => by
    obtain ⟨h1, h2, -⟩ := hLT.extendFrom_shift_tip hcW hW0 t0.2 s.2
    refine ⟨h1, ?_⟩
    refine h2.trans ?_
    show a.η ((t0 : ℝ) + s).toNNReal = _
    rw [← NNReal.coe_add, Real.toNNReal_coe]
  have hgen := (N15_3.gen_shift hW hw0 hg hl t0).1
  have hη00 : η₀ 0 = 0 := hgen.1
  have h0 : extendFrom HH (fwdMapInv Wr t0) 0 = x := by
    have e := (hshift 0).2
    rw [hη00, add_zero, ht0] at e
    exact e
  set S : Set ℂ := a.η '' Icc 0 t0 with hS
  have hfill : InteractingSLE.IsFilling (fwdHull Wr t0) S := (N15_3P.tip_stage hW hw0 hg hl t0).1
  have hSc : IsCompact S := isCompact_Icc.image hηc
  have hdiff : pt '' S \ {realPt x} = pt '' (a.η '' Ico 0 t0) := by
    ext q
    constructor
    · rintro ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, hne⟩
      refine ⟨a.η s, ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h => hne ?_⟩, rfl⟩, rfl⟩
      rw [h, ht0]
      rfl
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨⟨a.η s, ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩, rfl⟩, fun h => hmin s hs.2 (OnePoint.coe_injective h)⟩
  have hxc : IsConnected (pt '' S \ {realPt x}) := by
    rw [hdiff, image_image]
    exact (isConnected_Ico ht0pos).image _ (OnePoint.continuous_coe.comp hηc).continuousOn
  have hp0 : ∃ p ∈ pt '' S \ {realPt x}, p ∉ half := by
    refine ⟨pt 0, ⟨⟨0, ⟨0, ⟨le_rfl, ht0pos.le⟩, hγ.1⟩, rfl⟩, fun h => ?_⟩, ?_⟩
    · have e : (0 : ℂ) = x := OnePoint.coe_injective h
      exact hx (by exact_mod_cast e.symm)
    · rw [N1_1.pt_mem_half_iff]
      simp
  -- the component lies outside the hull
  have hVsub : V ⊆ half \ pt '' (a.η '' Icc 0 t) := by
    obtain ⟨z, -, rfl⟩ := hV
    exact connectedComponentIn_subset _ _
  have hVconn : IsConnected V := by
    obtain ⟨z, hz, rfl⟩ := hV
    exact isConnected_connectedComponentIn_iff.2 hz
  have hUc := N15_3Ret.isComp_fill hfill
  have hVU : V ⊆ pt '' (HH \ fwdHull Wr t0) := by
    obtain ⟨R, hR⟩ := (N15_3P.hull_bounded hW ht0pos).subset_closedBall (0 : ℂ)
    have hN : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole := by
      refine ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨y, -, hy⟩
      exact OnePoint.coe_ne_infty y hy
    obtain ⟨q, hqN, hqV⟩ := mem_closure_iff_nhds.1 hVp _ hN
    obtain ⟨y, hyH, rfl⟩ := (hVsub hqV).1
    have hyU : pt y ∈ pt '' (HH \ fwdHull Wr t0) := ⟨y, ⟨hyH, fun h => hqN ⟨y, hR h, rfl⟩⟩, rfl⟩
    have hsub : V ⊆ half \ pt '' S := fun q hq =>
      ⟨(hVsub hq).1, fun h => (hVsub hq).2 (image_mono (image_mono (Icc_subset_Icc_right hlt.le)) h)⟩
    obtain ⟨z, hz, hUe⟩ := hUc
    rw [hUe] at hyU ⊢
    rw [connectedComponentIn_eq hyU]
    exact hVconn.isPreconnected.subset_connectedComponentIn hqV hsub
  -- its picture under the zipping map
  set F := N6_3Inv.uzChart Wr t0 with hF
  have hFc : Continuous F := N6_3Inv.continuous_uzChart hLT hcW hW0 htr
  set V0 : Set ℂ := pt ⁻¹' V with hV0
  have hV0U : V0 ⊆ HH \ fwdHull Wr t0 := fun y hy => by
    obtain ⟨y', hy', e⟩ := hVU hy
    rwa [← OnePoint.coe_injective e]
  have hVe : pt '' V0 = V := by
    rw [hV0, image_preimage_eq_of_subset]
    exact fun q hq => by obtain ⟨y, -, rfl⟩ := hVU hq; exact ⟨y, rfl⟩
  have hV0c : IsConnected V0 := by
    rw [← hVe] at hVconn
    refine ⟨hVconn.nonempty.of_image, ?_⟩
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 hVconn.isPreconnected
  set V' : Set Sph := pt '' (fwdMap Wr t0 '' V0) with hV'
  have hV'c : IsPreconnected V' :=
    (hV0c.isPreconnected.image _ ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hcW t0.2).continuousOn.mono hV0U)).image _
      OnePoint.continuous_coe.continuousOn
  have hback : ∀ y ∈ V0, fwdMapInv Wr t0 (fwdMap Wr t0 y) = y := fun y hy =>
    QuantumZipper.RS.fwdMapInv_fwdMap hcW hW0 t0.2 (hV0U hy)
  have hmapH : ∀ y ∈ V0, fwdMap Wr t0 y ∈ HH := fun y hy => QuantumZipper.FwdHolo.mapsTo_fwdMap hcW t0.2 (hV0U hy)
  have hFV : V ⊆ F '' V' := by
    rw [← hVe]
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    exact (N6_3Inv.uzChart_pt hcW hW0 t0.2 (hmapH y hy)).trans (congrArg pt (hback y hy))
  have hFcl : closure V ⊆ F '' closure V' :=
    closure_minimal (hFV.trans (image_mono subset_closure)) (isClosed_closure.isCompact.image hFc).isClosed
  have hV'half : V' ⊆ half := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, hmapH y hy, rfl⟩
  have hpole' : pole ∈ closure V' := by
    obtain ⟨q, hq, e⟩ := hFcl hVp
    induction q using OnePoint.rec with
    | infty => exact hq
    | coe z => exact absurd e (OnePoint.coe_ne_infty _)
  have h0' : pt 0 ∈ closure V' := by
    obtain ⟨q, hq, e⟩ := hFcl hVx
    induction q using OnePoint.rec with
    | infty => exact absurd e.symm (OnePoint.coe_ne_infty _)
    | coe z =>
      have hzc : pt z ∈ closure half := closure_mono hV'half hq
      have hz : z ∈ QuantumZipper.Hbar := N1_1.mem_closure_half hzc
      have e1 : extendFrom HH (fwdMapInv Wr t0) (N6_3Inv.foldI z) = x := OnePoint.coe_injective e
      have e2 : N6_3Inv.foldI z = z := Complex.ext rfl (abs_of_nonneg (show (0 : ℝ) ≤ z.im from hz))
      rw [e2] at e1
      have := N15_3Ret.tip_only hLT hcW hW0 htr hSc hfill hxc hp0 h0 hz e1
      rw [← this]
      exact hq
  -- the restarted path
  obtain ⟨p, hrp, hp⟩ := N15_3Ret.rpath_raw (w := w) (t := t0) hW hVc hw0 hg hl
  have hpT : ∀ s, p (rawT s) = pt (η₀ s) := fun s => hp s _
  have hp0' : p 0 = pt 0 := by
    rw [← rawT_zero, hpT, hη00]
  set r : ℝ≥0 := t - t0 with hr
  obtain ⟨v, hv, hvK⟩ := hLT.exists_mem_diff hcW hW0 t0.2 (show (t0 : ℝ) < t from hlt)
  have hvH : 0 < (a.η v.toNNReal).im := hvK.1.1
  have hvt : (t0 : ℝ) < v := hv.1
  have hvu : v ≤ (t : ℝ) := hv.2
  have hvt' : 0 ≤ v - t0 := by linarith
  have hv0 : 0 ≤ v := by linarith [t0.2]
  set s' : ℝ≥0 := (v - t0).toNNReal with hs'
  have hs'v : t0 + s' = v.toNNReal := by
    rw [← NNReal.coe_inj, NNReal.coe_add, hs', Real.coe_toNNReal (v - t0) hvt', Real.coe_toNNReal v hv0]
    ring
  have hs'u : s' ≤ r := by
    rw [← NNReal.coe_le_coe, hs', Real.coe_toNNReal (v - t0) hvt', hr, NNReal.coe_sub hlt.le]
    linarith
  have hz' : η₀ s' ≠ 0 := by
    intro h
    have e := (hshift s').2
    rw [h, h0, hs'v] at e
    rw [← e] at hvH
    simp at hvH
  have hpos : 0 < Curve.clock p (rawT s') := by
    rcases (N4_3Rep.clock_nonneg p (rawT s')).lt_or_eq with h | h
    · exact h
    · have : p (rawT s') = p 0 := (N4_3Rep.eq_of_clock_eq p unitInterval.nonneg' (by rw [N4_3Rep.clock_zero]; exact h)).symm
      rw [hpT, hp0'] at this
      exact absurd (OnePoint.coe_injective this) hz'
  have hpos1 : 0 < Curve.clock p (rawT r) := hpos.trans_le (N4_3Rep.clock_mono p (rawT_mono hs'u))
  have hL : 0 < Curve.clock p 1 := hpos1.trans_le (N4_3Rep.clock_mono p unitInterval.le_one')
  have hv1pos : (0 : ℝ) < N4_3Rep.Phi p (rawT r) := by
    rw [N4_3Rep.Phi_coe p hL]
    exact div_pos hpos1 hL
  obtain ⟨ε, hε, -, hscr⟩ := hE _ ⟨hv1pos, (N4_3Rep.Phi p (rawT r)).2.2⟩
  have hV'dis : V' ⊆ half \ ((StageMarkov.rpath w t0 a).part 0 (N4_3Rep.Phi p (rawT r))).trace := by
    intro q hq
    refine ⟨hV'half hq, ?_⟩
    rw [hrp, raw_part hL hpT]
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hq
    rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
    have e1 : η₀ s = fwdMap Wr t0 y := OnePoint.coe_injective e
    have e2 := (hshift s).2
    have hcz : ContinuousWithinAt (fwdMapInv Wr t0) HH (fwdMap Wr t0 y) :=
      QuantumZipper.E6.continuousOn_fwdMapInv_H hcW hW0 t0.2 _ (hmapH y hy)
    rw [e1, extendFrom_eq (subset_closure (hmapH y hy)) hcz.tendsto, hback y hy] at e2
    refine (hVsub (show pt y ∈ V from hy)).2 ⟨y, ⟨t0 + s, ⟨bot_le, ?_⟩, e2.symm⟩, rfl⟩
    calc t0 + s ≤ t0 + r := by gcongr; exact hs.2
      _ = t := add_tsub_cancel_of_le hlt.le
  obtain ⟨q0, hq0⟩ : V'.Nonempty := (hV0c.nonempty.image _).image _
  have hcomp := hV'c.subset_connectedComponentIn hq0 hV'dis
  have hdis := hscr _ ⟨q0, hV'dis hq0, rfl⟩ (closure_mono hcomp hpole')
  obtain ⟨q, hq1, hq2⟩ := mem_closure_iff_nhds.1 h0' _ (sBall_nhds (x := pt 0) hε)
  exact Set.disjoint_left.1 hdis (hcomp hq2) hq1

/-- **A visited boundary point of a generated path is screened.** -/
theorem screened_raw {w : Word} {a : Stage} (hg : a.generated) (hfr : a.toDrive.frozen w) (hw0 : a.W 0 = 0) (hl : a.life = ⊤)
    {x : ℝ} (hx : x ≠ 0) {t0 : ℝ≥0} (ht0 : a.η t0 = x) (hmin : ∀ s, s < t0 → a.η s ≠ x)
    (hE : EndScreen (StageMarkov.rpath w t0 a)) : Screened (Curve.ofRaw (PathMeasurable.raw a)) x pole := by
  intro s hs t ht hst hsx hpt V hV hVp
  set p := PathMeasurable.raw a with hpdef
  have hgood := PathMeasurable.good_of_generated hg
  have hpT : ∀ s, p (rawT s) = pt (a.η s) := fun s => by
    rw [hpdef, PathMeasurable.raw_apply, if_pos hgood]
    have hq : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
      field_simp
      ring
    have h1 := rawT_lt s
    show Stage.fromTime a ((s : ℝ) / (1 + s)) = _
    have h1' : (s : ℝ) / (1 + s) < 1 := h1
    unfold Stage.fromTime
    simp only [hl, h1', hq, Real.toNNReal_coe]
    simp
  have hp1 : p 1 = pole := by
    rw [hpdef, PathMeasurable.raw_apply, if_pos hgood]
    simp [Stage.fromTime, Stage.endPoint, hl]
  have h00 : a.η 0 = 0 := by
    have h := hg.1
    rw [hl] at h
    exact h.1
  have hL : 0 < Curve.clock p 1 := N6_3.clock_pos_of_ne (u := 1) (by
    rw [hp1, ← rawT_zero, hpT]
    exact fun h => OnePoint.coe_ne_infty _ h.symm)
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨t, ht⟩
  obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj p hL ⟨s, hs⟩
  have hvu : v < u := by
    by_contra hn
    have h2 : (N4_3Rep.Phi p u : ℝ) ≤ N4_3Rep.Phi p v := N4_3Rep.Phi_mono p (not_lt.1 hn)
    rw [hu, hv] at h2
    exact absurd hst (not_lt.2 h2)
  have hu1 : (u : ℝ) < 1 := by
    by_contra hn
    have hu1 : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.1 hn))
    refine hpt ?_
    rw [N15_1.trace_part _ le_rfl ht.1 ht.2]
    exact ⟨t, ⟨ht.1, le_rfl⟩, by rw [N15_3P.run_ofRaw_eq hL ht hu, hu1, hp1]⟩
  obtain ⟨t', rfl⟩ := rawT_surj hu1
  obtain ⟨s', rfl⟩ := rawT_surj (lt_trans hvu hu1)
  have hst' : s' < t' := by
    by_contra hn
    exact absurd hvu (not_lt.2 (rawT_mono (not_lt.1 hn)))
  rw [N15_3P.run_ofRaw_eq hL hs hv, hpT] at hsx
  have hsx' : a.η s' = x := OnePoint.coe_injective hsx
  have h0s : t0 ≤ s' := not_lt.1 fun h => hmin _ h hsx'
  have e : (t : ℝ) = N4_3Rep.Phi p (rawT t') := by rw [hu]
  rw [e, raw_part hL hpT] at hV
  exact screen_stage hg hfr hw0 hl hx ht0 hmin hE (h0s.trans_lt hst') hV hVp

end IGBlueprint.Lib.N60_1Fin
