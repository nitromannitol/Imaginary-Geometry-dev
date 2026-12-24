import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N21_1PairWindowRestart
/-!
# The gap of a radial line moves at once

For a radial line with one force point of weight `ρ > -2`, almost surely the gap between the driver and the force
point takes, before every positive time, a value in any given dense set: it cannot be constant on an initial
interval, since the Brownian driver is not affine there. With this, restarting at first hitting times of gap values
reaches every time `t > 0`. Also: a point of the open disk is not on the line before a short time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1GapMoves

open IGBlueprint

/-- the times `(n+1)⁻¹` -/
def tn (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

lemma tn_pos (n : ℕ) : 0 < tn n := by unfold tn; positivity

lemma exists_tn_lt {t : ℝ≥0} (ht : 0 < t) : ∃ n, tn n < t := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t by exact_mod_cast ht)
  refine ⟨n, ?_⟩
  rw [← NNReal.coe_lt_coe]
  simpa [tn, one_div] using hn

/-- a Brownian motion does not satisfy `B t = 2 B (t/2)` -/
theorem ae_brownian_ne_double {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : InteractingSLE.IsFilteredBrownianReal F B P) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, B t ω ≠ 2 * B (t / 2) ω := by
  obtain ⟨hBr, hAd, hInd⟩ := hB
  have hpre := hBr.toIsPreBrownianReal
  have : IsProbabilityMeasure P := hpre.isGaussianProcess.isProbabilityMeasure
  have hs : t / 2 ≤ t := half_le_self (zero_le)
  set X : Ω → ℝ := B (t / 2) with hXd
  set Z : Ω → ℝ := B t - B (t / 2) with hZd
  have hXm : AEMeasurable X P := (hpre.hasLaw_eval (t / 2)).aemeasurable
  have hZl := hpre.hasLaw_sub t (t / 2)
  have hZm : AEMeasurable Z P := hZl.aemeasurable
  have hXF : MeasurableSpace.comap X inferInstance ≤ F (t / 2) := (hAd (t / 2)).comap_le
  have hind : IndepFun Z X P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (hInd (t / 2) t hs) hXF
  have hv : nndist (t : ℝ≥0).1 (t / 2 : ℝ≥0).1 ≠ 0 := by
    rw [Ne, nndist_eq_zero]
    intro h
    have h' : t = t / 2 := Subtype.ext h
    exact (half_lt_self ht).ne h'.symm
  have hna : NullSingletonClass (P.map Z) := by
    rw [hZd, hZl.map_eq]; exact nullSingletonClass_gaussianReal hv
  have hjoint : P.map (fun ω => (Z ω, X ω)) = (P.map Z).prod (P.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZm hXm).1 hind
  have hdiag : ((P.map Z).prod (P.map X)) {y : ℝ × ℝ | y.1 = y.2} = 0 := by
    rw [Measure.prod_apply_symm (measurableSet_eq_fun measurable_fst measurable_snd)]
    have h0 : ∀ x : ℝ, (P.map Z) ((fun z => (z, x)) ⁻¹' {y : ℝ × ℝ | y.1 = y.2}) = 0 := by
      intro x
      have e : (fun z => (z, x)) ⁻¹' {y : ℝ × ℝ | y.1 = y.2} = {x} := by ext z; simp
      rw [e]; exact measure_singleton x
    simp only [h0, lintegral_zero]
  have h1 : ∀ᵐ ω ∂P, Z ω ≠ X ω := by
    rw [← hjoint] at hdiag
    rw [Measure.map_apply_of_aemeasurable (hZm.prodMk hXm)
      (measurableSet_eq_fun measurable_fst measurable_snd)] at hdiag
    exact measure_eq_zero_iff_ae_notMem.1 hdiag
  filter_upwards [h1] with ω hω h
  apply hω
  simp only [hZd, hXd, Pi.sub_apply]
  linarith

/-- the deterministic step: if the gap is constant on `[0,t]` then the driver is affine there -/
theorem double_of_const {q μ w v ρ : ℝ} (hq : 0 < q) {r : Radial} {B : Angle}
    (hr : r.solves q μ (CircleWord.reciprocal w v ρ) B) (hB0 : B 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ r.life)
    (hc : ∀ s ≤ t, r.V 0 s + 2 * π - r.W s = r.V 0 0 + 2 * π - r.W 0) : B t = 2 * B (t / 2) := by
  set c : ℝ := r.V 0 0 + 2 * π - r.W 0 with hcd
  set i : (CircleWord.reciprocal w v ρ).Idx := ⟨0, Nat.one_pos⟩ with hid
  have hsub : Subsingleton (CircleWord.reciprocal w v ρ).Idx := by
    show Subsingleton (Fin 1)
    infer_instance
  have hgap : ∀ s : ℝ≥0, r.gap (CircleWord.reciprocal w v ρ) i s = r.V 0 s + 2 * π - r.W s := by
    intro s
    simp [Radial.gap, CircleWord.offset, CircleWord.turns, CircleWord.reciprocal, hid]
  have hcot : ∀ s ≤ t, cotInt (r.gap (CircleWord.reciprocal w v ρ) i) s = s * Real.cot (c / 2) := by
    intro s hs
    unfold cotInt
    have e : EqOn (fun u : ℝ => Real.cot (r.gap (CircleWord.reciprocal w v ρ) i u.toNNReal / 2))
        (fun _ => Real.cot (c / 2)) (uIcc (0 : ℝ) s) := by
      intro u hu
      rw [uIcc_of_le s.coe_nonneg] at hu
      have hu' : u.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hs
      show Real.cot (_ / 2) = _
      rw [hgap, hc _ hu']
    rw [intervalIntegral.integral_congr e]
    simp
  have hW : ∀ s ≤ t, r.W s = w + Real.sqrt q * B s + q * μ * s - ρ * (s * Real.cot (c / 2)) / 2 := by
    intro s hs
    have h := (hr.2 s ((ENNReal.coe_le_coe.2 hs).trans ht)).2.2.2
    have hsum : (∑ j : (CircleWord.reciprocal w v ρ).Idx,
        (CircleWord.reciprocal w v ρ).ρ j * cotInt (r.gap (CircleWord.reciprocal w v ρ) j) s)
        = ρ * (s * Real.cot (c / 2)) := by
      have : (Finset.univ : Finset (CircleWord.reciprocal w v ρ).Idx) = {i} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => Subsingleton.elim _ _⟩
      rw [this, Finset.sum_singleton, hcot s hs]
      rfl
    rw [hsum] at h
    exact h
  have hV : ∀ s ≤ t, r.V 0 s = v + s * Real.cot (c / 2) := by
    intro s hs
    have h := ((hr.2 s ((ENNReal.coe_le_coe.2 hs).trans ht)).2.2.1 i).2
    rw [hcot s hs] at h
    exact h
  have h2 : t / 2 ≤ t := half_le_self (zero_le)
  have h0 : (0 : ℝ≥0) ≤ t := zero_le
  have E : ∀ s ≤ t, v + s * Real.cot (c / 2) + 2 * π
      - (w + Real.sqrt q * B s + q * μ * s - ρ * (s * Real.cot (c / 2)) / 2) = c := by
    intro s hs
    rw [← hV s hs, ← hW s hs]
    exact hc s hs
  have E0 := E 0 h0
  have E1 := E t le_rfl
  have E2 := E (t / 2) h2
  rw [hB0] at E0
  have hhalf : ((t / 2 : ℝ≥0) : ℝ) = (t : ℝ) / 2 := by push_cast; ring
  rw [hhalf] at E2
  simp only [NNReal.coe_zero, zero_mul, mul_zero, add_zero, zero_div, sub_zero] at E0
  have key : Real.sqrt q * B t = Real.sqrt q * (2 * B (t / 2)) := by linear_combination (-1) * E1 + 2 * E2 - E0
  exact mul_left_cancel₀ (Real.sqrt_pos.2 hq).ne' key

/-- the sample times in `[0, (n+1)⁻¹]` -/
def sq (n m : ℕ) : ℝ≥0 := min (tn n) (TopologicalSpace.denseSeq ℝ≥0 m)

/-- the gap leaves its initial value before every time `(n+1)⁻¹` -/
def Moves (r : Radial) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, r.V 0 (sq n m) + 2 * π - r.W (sq n m) ≠ r.V 0 0 + 2 * π - r.W 0

open Classical in
lemma measurableSet_moves : MeasurableSet {r : Radial | Moves r} := by
  have hc : Measurable fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
    comap_measurable _
  have hW : ∀ t : ℝ≥0, Measurable fun r : Radial => r.W t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp hc)
  have hV : ∀ t : ℝ≥0, Measurable fun r : Radial => r.V 0 t := fun t =>
    (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp hc)))
  have e : {r : Radial | Moves r} = ⋂ n : ℕ, ⋃ m : ℕ,
      {r : Radial | r.V 0 (sq n m) + 2 * π - r.W (sq n m) = r.V 0 0 + 2 * π - r.W 0}ᶜ := by
    ext r; simp [Moves]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => (measurableSet_eq_fun ?_ ?_).compl
  · exact ((hV _).add_const _).sub (hW _)
  · exact ((hV _).add_const _).sub (hW _)

/-- **The gap moves at once.** -/
theorem ae_gap_moves {q μ w v ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (ha : (CircleWord.reciprocal w v ρ).ordered) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), r.valid ∧ r.life ≠ 0 ∧
      ∀ t : ℝ≥0, 0 < t → ∀ D : Set ℝ, Ioo 0 (2 * π) ⊆ closure D →
        ∃ s < t, r.V 0 s + 2 * π - r.W s ∈ D := by
  set a : CircleWord := CircleWord.reciprocal w v ρ with had
  have hkill : ¬ a.killed := by
    have hle : ∀ x : ℝ, -2 < a.atGap x := by
      intro x
      have hsub : Subsingleton a.Idx := by
        show Subsingleton (Fin 1)
        infer_instance
      have hu : (Finset.univ : Finset a.Idx) = {⟨0, Nat.one_pos⟩} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => Subsingleton.elim _ _⟩
      unfold CircleWord.atGap
      rw [hu, Finset.sum_singleton]
      split
      · exact hρ
      · norm_num
    rintro (h | h)
    · exact absurd h (not_le.2 (hle _))
    · exact absurd h (not_le.2 (hle _))
  have hval := IGBlueprint.Lib.N21_1Pair.ae_radial_valid_all (μ := μ) hq ha
  have hcuts := IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := μ) hq ha hkill
  have hlaw : RadialLaw q μ a (radial q μ a) :=
    Classical.epsilon_spec (IGBlueprint.Lib.N21_1Pair.existsUnique_radialLaw_all (μ := μ) hq ha).exists
  obtain ⟨e, F, X, B, hsde, hlawX⟩ := hlaw
  obtain ⟨hP, hXm, hBM, hAd, hsol⟩ := hsde
  have hbm : ∀ᵐ ω ∂e.law, ∀ n : ℕ, B (tn n) ω ≠ 2 * B (tn n / 2) ω :=
    ae_all_iff.2 fun n => ae_brownian_ne_double hBM (tn_pos n)
  have hB0 : ∀ᵐ ω ∂e.law, B 0 ω = 0 := hBM.1.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hvalX : ∀ᵐ ω ∂e.law, 0 < (X ω).life := by
    have h := hcuts
    rw [← hlawX.2] at h
    exact (ae_of_ae_map hlawX.1 h).mono fun _ hω => hω.2.1
  have hmove : ∀ᵐ ω ∂e.law, Moves (X ω) := by
    filter_upwards [hsol, hbm, hB0, hvalX] with ω hω h1 h2 h3 n
    set r : Radial := X ω with hrd
    by_contra hcon
    push Not at hcon
    have hgc : Continuous fun s => r.V 0 s + 2 * π - r.W s :=
      ((hω.1.2.1 0).add continuous_const).sub hω.1.1
    have hconst : ∀ s ≤ tn n, r.V 0 s + 2 * π - r.W s = r.V 0 0 + 2 * π - r.W 0 := by
      have hm : Continuous fun s : ℝ≥0 => r.V 0 (min (tn n) s) + 2 * π - r.W (min (tn n) s) :=
        hgc.comp (continuous_const.min continuous_id)
      have h := Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) hm
        (continuous_const (y := r.V 0 0 + 2 * π - r.W 0)) (by
          rintro _ ⟨m, rfl⟩; exact hcon m)
      intro s hs
      have := congrFun h s
      simpa [min_eq_right hs] using this
    have hm : 0 < min (tn n : ℝ≥0∞) r.life := lt_min (by exact_mod_cast tn_pos n) h3
    obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hm
    obtain ⟨k, hk⟩ := exists_tn_lt (show 0 < s by exact_mod_cast hs0)
    have hkl : (tn k : ℝ≥0∞) ≤ r.life :=
      ((ENNReal.coe_le_coe.2 hk.le).trans (hs.trans_le (min_le_right _ _)).le)
    have hkn : tn k ≤ tn n :=
      hk.le.trans (by exact_mod_cast (hs.trans_le (min_le_left _ _)).le)
    exact h1 k (double_of_const hq hω h2 hkl fun u hu => hconst u (hu.trans hkn))
  have hmove' : ∀ᵐ r ∂radial q μ a, Moves r := by
    rw [← hlawX.2]
    exact (ae_map_iff hlawX.1 measurableSet_moves).2 hmove
  filter_upwards [hval, hcuts, hmove'] with r hv hc hm
  refine ⟨hv.1, hc.2.1.ne', fun t ht D hD => ?_⟩
  set g : ℝ≥0 → ℝ := fun s => r.V 0 s + 2 * π - r.W s with hgd
  have hgc : Continuous g := ((hc.1.2 0).add continuous_const).sub hc.1.1
  obtain ⟨s₁, hs1, hs1t, hs1l⟩ : ∃ s₁ : ℝ≥0, 0 < s₁ ∧ s₁ < t ∧ (s₁ : ℝ≥0∞) ≤ r.life := by
    have hm : 0 < min (t : ℝ≥0∞) r.life := lt_min (by exact_mod_cast ht) hc.2.1
    obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hm
    exact ⟨s, by exact_mod_cast hs0, by exact_mod_cast (hs.trans_le (min_le_left _ _)),
      (hs.trans_le (min_le_right _ _)).le⟩
  have hgI : ∀ s ≤ s₁, g s ∈ Icc 0 (2 * π) := by
    intro s hs
    have h := hc.2.2 s ((ENNReal.coe_le_coe.2 hs).trans hs1l)
    have h' := h.2 ⟨0, by simp [Radial.atCut, a, CircleWord.reciprocal]⟩
    simpa [hgd, CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, Radial.atCut, a,
      CircleWord.reciprocal] using h'
  obtain ⟨n, hn⟩ := exists_tn_lt hs1
  obtain ⟨m, hm'⟩ := hm n
  have hsq : sq n m ≤ s₁ := (min_le_left _ _).trans hn.le
  have hne : g 0 ≠ g (sq n m) := Ne.symm hm'
  have hlt : min (g 0) (g (sq n m)) < max (g 0) (g (sq n m)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have h0I := hgI 0 zero_le
  have hsI := hgI _ hsq
  have hsubI : Ioo (min (g 0) (g (sq n m))) (max (g 0) (g (sq n m))) ⊆ Ioo 0 (2 * π) := fun y hy =>
    ⟨(le_min h0I.1 hsI.1).trans_lt hy.1, hy.2.trans_le (max_le h0I.2 hsI.2)⟩
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 hlt
  obtain ⟨d, hdI, hdD⟩ := mem_closure_iff.1 (hD (hsubI hy)) _ isOpen_Ioo hy
  have hivt : uIcc (g 0) (g (sq n m)) ⊆ g '' uIcc 0 (sq n m) := intermediate_value_uIcc hgc.continuousOn
  obtain ⟨s', hs', he⟩ := hivt (show d ∈ uIcc (g 0) (g (sq n m)) from ⟨hdI.1.le, hdI.2.le⟩)
  rw [uIcc_of_le (zero_le)] at hs'
  refine ⟨s', (hs'.2.trans hsq).trans_lt hs1t, ?_⟩
  show g s' ∈ D
  rw [he]; exact hdD

/-- **A point of the open disk is not on the line before a short time.** -/
theorem exists_notMem_trace {r : Radial} (hv : r.valid) (hl : r.life ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ s : ℝ≥0, 0 < s ∧ ∀ t ≤ s, z ∉ r.trace t := by
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < r.life := pos_iff_ne_zero.2 hl
  have htip : r.tip 0 = cis (r.W 0) := N20_2.radialTip_time_zero (hv.2 0 h0)
  have hn : ‖r.tip 0‖ = 1 := by
    rw [htip]; unfold cis; rw [mul_comm]; exact Complex.norm_exp_I_mul_ofReal _
  have hc : ContinuousWithinAt r.tip {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} 0 := hv.1 0 h0
  have hev : ∀ᶠ t in 𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) < r.life}] (0 : ℝ≥0), ‖z‖ < ‖r.tip t‖ :=
    (hc.norm).eventually (lt_mem_nhds (show ‖z‖ < ‖r.tip 0‖ by rw [hn]; exact hz))
  have hop : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} := isOpen_Iio.preimage ENNReal.continuous_coe
  rw [hop.nhdsWithin_eq h0] at hev
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hev.and (hop.eventually_mem h0))
  refine ⟨(ε / 2).toNNReal, Real.toNNReal_pos.2 (half_pos hε), fun t ht => ?_⟩
  rintro ⟨u, hu, e⟩
  have hu' : (u : ℝ) ≤ ε / 2 := by
    have := (hu.2.trans ht)
    exact (Real.le_toNNReal_iff_coe_le (half_pos hε).le).1 this
  have hd : dist u 0 < ε := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg u.coe_nonneg]; linarith
  have := (h hd).1
  rw [e] at this
  exact lt_irrefl _ this

end IGBlueprint.Lib.N79_1GapMoves
