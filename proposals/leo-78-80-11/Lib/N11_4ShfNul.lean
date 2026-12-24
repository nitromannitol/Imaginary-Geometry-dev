import IGBlueprint.Lib.N5_2EntryAvoid
import IGBlueprint.Lib.N2_8Four
import IGBlueprint.Lib.N6_3Seeded
import InteractingSLE.Spec.Supplement.G12Low

/-! # Node 11.4, whole strokes: a point of the line which is alive is almost surely not hit

`polar`: for `0 < k ≤ 4` and an ordered word, a point of the line, not `0`, at which the cumulated weight is `> -2` is almost surely not on the chord,
also when the points before it are dead. For `k < 4` this is `N5_2.ae_chordal_avoid_right_mark`. At `k = 4` the bound `k < 4` is used in the library for the
injectivity of the trace only, for which `N2_8Four.aux25_le` is there (`low_mark` is the proof of `Supp7.G12Low.ae_trace_ne_right_low_mark` with it). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
open InteractingSLE.Supp7.G12 (rhoY)

section Evolution
variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

/-- **A mark which is alive behind dead points** is not visited, `κ ≤ 4`. -/
theorem low_mark [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) {k j₀ : Fin nR}
    (hkjx : xR k < xR j₀) (hnext : ∀ j, xR j < xR j₀ → xR j ≤ xR k)
    (hS' : ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i ≤ -2)
    (hS : κ / 2 - 4 < ∑ i ∈ univ.filter (fun i => xR i ≤ xR j₀), ρR i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ xR j₀ := by
  classical
  set S := ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i with hSdef
  have hy : 0 < xR j₀ := lt_of_le_of_lt (hord.2.2.2 k) hkjx
  have hkj : k ≤ j₀ := not_lt.1 fun hjk => absurd hkjx (not_lt.2 (hord.2.2.1 hjk.le))
  have hbp : 0 < lowBp κ S (rhoY xR ρR j₀) := by
    have := sum_le_eq_sum_lt_add_rhoY (xR := xR) (ρR := ρR) j₀
    simp only [lowBp]
    linarith
  rcases (hord.2.2.2 k).lt_or_eq with hxk | hxk0
  swap
  · -- `x_k = 0`: the seed is a threshold, the lifetime vanishes
    have hseed : ForceWord.ThresholdCondition ρL ρR 0 xL xR := by
      right
      have e : univ.filter (fun i => xR i = 0) = univ.filter (fun i => xR i < xR j₀) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi; rw [hi]; exact hy
        · intro hi; exact le_antisymm (hxk0 ▸ hnext i hi) (hord.2.2.2 i)
      rw [e]
      exact hS'
    filter_upwards [hE.2.2.2.2, hη] with ω hp hηω t ht
    have hζ : ζ ω = 0 := by
      by_contra hne
      have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by rw [ENNReal.coe_zero]; exact pos_iff_ne_zero.2 hne
      have := hp.isForcePath.not_threshold h0
      have hw : W 0 ω = 0 := hp.isForcePath.w_zero
      have hL : (fun i => VL i 0 ω) = xL := funext hp.isForcePath.vL_zero
      have hR : (fun i => VR i 0 ω) = xR := funext hp.isForcePath.vR_zero
      simp only [hw, hL, hR] at this
      exact this hseed
    rw [hζ, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at ht
    rw [ht, hηω.1]
    exact_mod_cast hy.ne
  have hinj := N2_8Four.aux25_le hκ hκ4 hE
  have hlim := hE.ae_tendsto_threshold hκ
  have hbud := ae_lowBudget_bounded (S := S) hκ hord hE hkj hkjx hxk hS' hbp
  filter_upwards [hinj, hlim, hE.2.2.2.2, hη, hbud] with ω h1 h2 h3 h4 h5
  intro t₁ ht₁ he₁
  have hF := h3.isForcePath
  -- the first visit `t₀`
  set Sv : Set ℝ≥0 := {t | (t : ℝ≥0∞) ≤ ζ ω} ∩ η ω ⁻¹' {(xR j₀ : ℂ)} with hSv
  have hζc : IsClosed {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} := isClosed_le ENNReal.continuous_coe continuous_const
  have hSc : IsClosed Sv := h4.2.1.preimage_isClosed_of_isClosed hζc isClosed_singleton
  have hSne : Sv.Nonempty := ⟨t₁, ht₁, he₁⟩
  set t₀ := sInf Sv with ht₀def
  have ht₀S : t₀ ∈ Sv := hSc.csInf_mem hSne (OrderBot.bddBelow Sv)
  have ht₀ζ : (t₀ : ℝ≥0∞) ≤ ζ ω := ht₀S.1
  have hvis₀ : η ω t₀ = xR j₀ := ht₀S.2
  have hfirst : ∀ s < t₀, η ω s ≠ xR j₀ := fun s hs he =>
    absurd (csInf_le (OrderBot.bddBelow Sv) ⟨(ENNReal.coe_le_coe.2 hs.le).trans ht₀ζ, he⟩) (not_le.2 hs)
  have hltζ : ∀ s : ℝ≥0, s < t₀ → (s : ℝ≥0∞) < ζ ω := fun s hs =>
    (ENNReal.coe_lt_coe.2 hs).trans_le ht₀ζ
  obtain ⟨hupos, hopos⟩ := gap_pos_of_first_visit hF hord h4 hkjx hnext hS' ht₀ζ hvis₀ hfirst
  -- the picture and the almost-sure budget bound
  obtain ⟨q, hq0, hqt₀, C, hpic⟩ := lowPic_of_first_visit hκ hF hord h4 (h1 _ h4)
    (fun T hT hζ => let ⟨w₀, vL₀, vR₀, hl, _⟩ := h2 T hT hζ; ⟨w₀, vL₀, vR₀, hl⟩) hkjx hnext rfl hS' ht₀ζ hvis₀
    hfirst
  obtain ⟨K, hK⟩ := h5 q C t₀ hpic
  set q' : ℝ≥0 := (q : ℝ).toNNReal with hq'def
  have hq'N : (q' : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have hq't₀ : q' < t₀ := by rw [← NNReal.coe_lt_coe, hq'N]; exact hqt₀
  have hK0 : 0 ≤ K := by
    have := hK q' le_rfl hq't₀
    rwa [intervalIntegral.integral_same] at this
  -- the budget before `q`
  have hlifeq : G11.IsMarkLife (W · ω) (VR j₀ · ω) (ζ ω) q' :=
    ⟨hltζ q' hq't₀, fun u hu => hupos u (lt_of_le_of_lt hu hq't₀)⟩
  have hiq := intervalIntegrable_pairBudget hF (k := k) (j₀ := j₀) (hltζ q' hq't₀)
    (fun r hr => hopos r (lt_of_le_of_lt hr hq't₀)) (fun r hr => hupos r (lt_of_le_of_lt hr hq't₀))
  set Bq := ∫ x in (0 : ℝ)..q', G12.pairBudget (W · ω) (VR k · ω) (VR j₀ · ω) x
  refine absurd hvis₀ (G12.trace_ne_of_budget_lt hF hkj (hord.2.2.2 k) hkjx h4 ht₀ζ (C := Bq + K)
    fun s hs hst₀ => ?_)
  rcases le_total s q' with hsq | hqs
  · have := intervalIntegral.integral_mono_interval (μ := volume) le_rfl s.coe_nonneg
      (by exact_mod_cast hsq) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx =>
        G12.pairBudget_nonneg hF hkj hlifeq ⟨hx.1.le, hx.2⟩)) hiq
    linarith
  · have his := intervalIntegrable_pairBudget hF (k := k) (j₀ := j₀) (hltζ s hst₀)
      (fun r hr => hopos r (lt_of_le_of_lt hr hst₀)) (fun r hr => hupos r (lt_of_le_of_lt hr hst₀))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hiq (hiq.symm.trans his)
    have hKs := hK s hqs hst₀
    have e : ∫ x in (q' : ℝ)..s, lowBudget W VR k j₀ ω x =
        ∫ x in (q' : ℝ)..s, G12.pairBudget (W · ω) (VR k · ω) (VR j₀ · ω) x := rfl
    rw [e] at hKs
    linarith

end Evolution

/-- **A living point is not hit**, on the right. -/
theorem polar_right {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) {R : ℝ} (hR : 0 < R) (hweight : -2 < w.cum .right R) :
    ∀ᵐ c ∂chordal k w, realPt R ∉ c.trace := by
  rw [← N6_3.chordal_more hk.1 hw]
  set u := N6_3.seeded w with hu'
  have hu : u.ordered := N6_3.ordered_more hw
  have hwt : -2 < u.cum .right R := by rw [N6_3.cum_more]; exact hweight
  have hcover : ∃ j : Fin u.right.length, u.xR j < R := ⟨⟨0, Nat.zero_lt_succ _⟩, hR⟩
  have hcr : crit k ≤ -2 := by unfold crit; linarith [hk.2]
  obtain ⟨e, X, hRun, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hu
  have hXm := hRun.1
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hk.1 hu
    rw [← hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal k u = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hk.1 hu) hXm.aemeasurable
  rw [he]
  apply (ae_map_iff hX (N15_3.measurableSet_mem_trace' (realPt R)).compl).2
  obtain ⟨-, ⟨F, B, hP, hE⟩, hgen⟩ := hRun
  have : IsProbabilityMeasure e.law := hP
  have hS : -2 < ∑ i ∈ univ.filter (fun i => u.xR i ≤ R), u.ρR i := by
    change -2 < ∑ i : Fin u.right.length, if |u.xR i| ≤ R then u.ρR i else 0 at hwt
    simp_rw [abs_of_nonneg (hu.2.2.2 _)] at hwt
    rw [Finset.sum_filter]; exact hwt
  have hS2 : k / 2 - 4 < ∑ i ∈ univ.filter (fun i => u.xR i ≤ R), u.ρR i := lt_of_le_of_lt hcr hS
  have hη : ∀ᵐ ω ∂e.law, IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η := hgen.mono fun _ h => h.2.1
  have hae : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (R : ℂ) := by
    by_cases hS' : -2 < ∑ i ∈ univ.filter (fun i => u.xR i < R), u.ρR i
    · exact G12.ae_trace_ne_of_rightCovered2 hk.1 hu hE hη hR hS2 ⟨hcover, hS'⟩
    have hmark : ∃ j, u.xR j = R := by
      by_contra hn
      push Not at hn
      refine hS' (lt_of_lt_of_eq hS (Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl))
      exact ⟨fun h => lt_of_le_of_ne h (hn i), le_of_lt⟩
    obtain ⟨j₀, hj₀⟩ := hmark
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (univ.filter fun i => u.xR i < R) u.xR
      ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcover.choose_spec⟩⟩
    have h := low_mark (k := k₀) (j₀ := j₀) hk.1 hk.2 hu hE hη (by rw [hj₀]; exact (Finset.mem_filter.1 hk₀).2)
      (fun j hj => hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← hj₀]; exact hj⟩)) (by rw [hj₀]; exact not_lt.1 hS')
      (by rw [hj₀]; exact hS2)
    rw [hj₀] at h
    exact h
  filter_upwards [hae, hgen] with ω hh hg h
  obtain ⟨t, ht, he⟩ := N5_2.finite_point_of_stage_trace hg.2 h
  exact hh t ht he

/-- **A living point is not hit.** -/
theorem polar {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) (s : Side) {R : ℝ} (hR : 0 < R) (hweight : -2 < w.cum s R) :
    ∀ᵐ c ∂chordal k w, realPt (s.sign * R) ∉ c.trace := by
  cases s
  · have h := polar_right hk (N15_3.ordered_swap hw) hR (by rw [N15_3.cum_swap_right]; exact hweight)
    rw [N15_3.chordal_swap hk.1 hw] at h
    filter_upwards [ae_of_ae_map (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable h] with c hc he
    apply hc
    obtain ⟨t, ht, he⟩ := he
    refine ⟨t, ht, ?_⟩
    rw [N1_3.run_cmap, he, N5_4.mirror_realPt]
    simp [Side.sign]
  · simpa [Side.sign] using polar_right hk hw hR hweight

/-- **No living mark is hit.** -/
theorem ae_polar {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, ∀ s : Side, ∀ x ∈ w.marks, 0 < s.sign * x → -2 < w.cum s (s.sign * x) → realPt x ∉ a.path.trace := by
  have h0 : ∀ s : Side, ∀ᵐ c ∂chordal k w, ∀ x ∈ w.marks, 0 < s.sign * x → -2 < w.cum s (s.sign * x) → realPt x ∉ c.trace := fun s => by
    refine (Filter.eventually_all_finite (N4_5J.marks_fin w)).2 fun x _ => ?_
    by_cases h : 0 < s.sign * x ∧ -2 < w.cum s (s.sign * x)
    · filter_upwards [polar hk hw s h.1 h.2] with c hc _ _
      rwa [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> simp [Side.sign], one_mul] at hc
    · exact Eventually.of_forall fun c h1 h2 => absurd ⟨h1, h2⟩ h
  have h1 : ∀ᵐ c ∂chordal k w, ∀ s : Side, ∀ x ∈ w.marks, 0 < s.sign * x → -2 < w.cum s (s.sign * x) → realPt x ∉ c.trace := by
    filter_upwards [h0 .left, h0 .right] with c hl hr s
    cases s
    exacts [hl, hr]
  exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw) h1

end IGBlueprint.Lib.N11_4Shf
