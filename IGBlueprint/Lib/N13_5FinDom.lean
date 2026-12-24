import IGBlueprint.Lib.N13_5FinDefs
import IGBlueprint.Lib.N13_4Fin

/-!
# Node 13.5: a stationary law is dominated by the law of the profile

`fW`: the weight of a path at its own end segments, a measurable function. `cond_le`: the mass of a set under a law with
the conditional laws of 13.3 is at most a multiple of the mean of its mass under the laws `U`. `unif`: the integrals of a
continuous function under the laws `U` are close to the integral under the limit law, uniformly over all end segments.
`dom`: step 2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace IGBlueprint.Lib.N13_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N13_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k n : ℝ} {p : Profile}

/-- The weight of a path at its own end segments. -/
def fW (k n : ℝ) (p : Profile) (x : Curve) : ℝ := if x ∈ Md then whole.W p k (takeStubs n x) x else 1

theorem measurable_fW (hp : p.valid) (hw : p.one = none) (hn : 0 < n) : Measurable (fW k n p) := by
  have h := meas_real (measurableSet_d1 (n := n)) (f := fun z => whole.W p k z.1 z.2)
    (fun x a hx ha hl => by
      have e : ∀ {z : StubPair × Curve}, z ∈ D1 n → whole.admitted z.1 n z.2 := fun {z} hz => by
        have := adm_none hz.1 hn; rwa [hz.2] at this
      exact (dens_lim hp hw k (e ha) (U := fun _ => whole) (fun i => e (hx i)) (approaches_self whole)
        (((continuous_fst.comp continuous_fst).tendsto _).comp hl)
        (((continuous_snd.comp continuous_fst).tendsto _).comp hl) ((continuous_snd.tendsto _).comp hl)).1) 1
  convert h.comp ((measurable_stubs n).prodMk measurable_id) using 1
  funext x
  symm
  show (if (takeStubs n x, x) ∈ D1 n then _ else _) = fW k n p x
  unfold fW
  by_cases hx : x ∈ Md
  · rw [ite_eq_left hx, ite_eq_left ⟨hx, rfl⟩]; rfl
  · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]

/-- The mass of a set under one conditional law, where the weight is bounded. -/
theorem norm_le (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n) {e : StubPair} (he : e.inside half n)
    {b c : ℝ≥0∞} (hc : c ≤ whole.R p k e univ) {B : ℝ} (hb : b = ENNReal.ofReal B) {F : Set Curve} (hF : MeasurableSet F) :
    normalize (whole.R p k e) (F ∩ {x | fW k n p x ≤ B}) ≤ c⁻¹ * (b * whole.U p k e F) := by
  obtain ⟨-, -, ha, -, -, -, -, -, hac⟩ := part_two good_none hp hw hk he
  have hS : MeasurableSet (F ∩ {x | fW k n p x ≤ B}) := hF.inter (measurableSet_le (measurable_fW hp hw hn) measurable_const)
  unfold normalize
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 hc) ?_
  unfold Channel.R weight
  rw [withDensity_apply _ hS]
  calc ∫⁻ x in F ∩ {x | fW k n p x ≤ B}, ENNReal.ofReal (whole.W p k e x) ∂whole.U p k e
      ≤ ∫⁻ _ in F ∩ {x | fW k n p x ≤ B}, b ∂whole.U p k e := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (hac.ae_le ha), ae_restrict_mem hS] with x hx hxS
        have h1 : fW k n p x = whole.W p k e x := by
          unfold fW; rw [ite_eq_left (show x ∈ Md from hx.2.2.1), hx.2.2.2.2]
        have h2 : fW k n p x ≤ B := hxS.2
        rw [h1] at h2
        rw [hb]; exact ENNReal.ofReal_le_ofReal h2
    _ = b * whole.U p k e (F ∩ {x | fW k n p x ≤ B}) := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul_right (measure_mono inter_subset_left) _

/-- **The mass of a set under a law with the given conditional laws.** -/
theorem cond_le (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n) {ν : Measure Curve}
    (hm : ∀ᵐ x ∂ν, Middle x) (hν : whole.conditioned p k n ν) {b c : ℝ≥0∞}
    (hc : ∀ e : StubPair, e.inside half n → c ≤ whole.R p k e univ) {B : ℝ} (hb : b = ENNReal.ofReal B) {F : Set Curve}
    (hF : MeasurableSet F) {u : ℝ≥0∞} (hu : ∀ e : StubPair, e.inside half n → whole.U p k e F ≤ u) :
    ν F ≤ ν {x | B < fW k n p x} + c⁻¹ * (b * u) * ν univ := by
  set S := F ∩ {x | fW k n p x ≤ B} with hSd
  have hS : MeasurableSet S := hF.inter (measurableSet_le (measurable_fW hp hw hn) measurable_const)
  have h1 : ν S = ∫⁻ x, normalize (whole.R p k (takeStubs n x)) S ∂ν := by
    have := hν.1.2.2.2.2 univ S MeasurableSet.univ hS
    simpa using this
  have h2 : ν S ≤ c⁻¹ * (b * u) * ν univ := by
    rw [h1, ← lintegral_const]
    refine lintegral_mono_ae (hm.mono fun x hx => ?_)
    have he : (takeStubs n x).inside half n := (adm_none hx hn).2.1
    exact (norm_le hk hp hw hn he (hc _ he) hb hF).trans (by gcongr; exact hu _ he)
  refine (measure_mono (t := {x | B < fW k n p x} ∪ S) fun x hx => ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl h2))
  rcases lt_or_ge B (fW k n p x) with h | h
  · exact .inl h
  · exact .inr ⟨hx, h⟩

/-- **Uniform closeness of the laws `U` to their limit.** -/
theorem unif (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (f : Curve →ᵇ ℝ≥0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ n₀ : ℝ, ∀ n, n₀ ≤ n → ∀ e : StubPair, e.inside half n →
      ∫⁻ x, f x ∂whole.U p k e ≤ ∫⁻ x, f x ∂N13_4Fin.lawL p hp k + δ := by
  by_contra hcon
  push Not at hcon
  choose m hm e he hlt using fun j : ℕ => hcon (j : ℝ)
  have hf : Continuous fun x => (f x : ℝ) := NNReal.continuous_coe.comp f.continuous
  have h1 := N13_4Fin.U_seq hk hp hw (tendsto_atTop_mono hm tendsto_natCast_atTop_atTop) he hf (C := nndist f 0)
    (fun x => by rw [NNReal.abs_eq]; exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f x)
  have p1 := fun j => N13_4Fin.U_prob hk hp hw (he j)
  have p2 := N13_4Fin.lawL_prob hk hp hw
  have h2 : ∀ μ : Measure Curve, IsProbabilityMeasure μ → ENNReal.ofReal (∫ x, (f x : ℝ) ∂μ) = ∫⁻ x, f x ∂μ := fun μ _ => by
    rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral, ENNReal.ofReal_toReal]
    exact (BoundedContinuousFunction.lintegral_lt_top_of_nnreal μ f).ne
  have h3 := ENNReal.tendsto_ofReal h1
  rw [h2 _ p2] at h3
  have h4 : ∫⁻ x, f x ∂N13_4Fin.lawL p hp k < ∫⁻ x, f x ∂N13_4Fin.lawL p hp k + δ :=
    ENNReal.lt_add_right (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ f).ne hδ.ne'
  obtain ⟨j, hj⟩ := (h3.eventually (gt_mem_nhds h4)).exists
  rw [h2 _ (p1 j)] at hj
  exact lt_asymm hj (hlt j)

theorem clear_ev (p : Profile) : ∀ᶠ n : ℝ in atTop, p.clearEnds n := by
  have : ∀ᶠ n : ℝ in atTop, ∀ s, ∀ i, |Real.log ((p.wall s).pos i)| < n := by
    refine eventually_all.2 fun s => eventually_all.2 fun i => eventually_gt_atTop _
  filter_upwards [this, eventually_gt_atTop 0] with n h1 h2
  exact ⟨h2, h1⟩

/-- **Step 2.** -/
theorem dom (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : Dom k p := by
  intro ν hν hC
  obtain ⟨hP, hm⟩ := N13_4Fin.stat_facts hw hν
  have pL := N13_4Fin.lawL_prob hk hp hw
  refine Measure.AbsolutelyContinuous.trans ?_ (N13_4Fin.limU_equiv hk hp hw).1
  obtain ⟨c, hc, n₁, H1⟩ := N13_4Fin.mass hk hp hw
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  -- closed null sets
  have key : ∀ F : Set Curve, IsClosed F → N13_4Fin.lawL p hp k F = 0 → ν F = 0 := fun F hF hF0 => by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    rw [zero_add]
    have hε2 : 0 < (ε : ℝ) / 2 := by positivity
    obtain ⟨B, hB, n₂, H2⟩ := N13_4Fin.weights hk hp hw ν hν _ hε2
    set M := (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal B with hM
    have hMt : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) ENNReal.ofReal_ne_top
    have hM0 : M ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.2 hB).ne'
    set δ := ENNReal.ofReal (ε / 2) / M / 2 with hδ
    have hδ0 : 0 < δ := ENNReal.div_pos (ENNReal.div_pos (ENNReal.ofReal_pos.2 hε2).ne' hMt).ne' (by norm_num)
    have ha := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (N13_4Fin.lawL p hp k)
    rw [hF0] at ha
    obtain ⟨j, hj⟩ := (ha.eventually (gt_mem_nhds hδ0)).exists
    obtain ⟨n₃, H3⟩ := unif hk hp hw (hF.apprSeq j) hδ0
    obtain ⟨n, hn, hn1, hn2, hn3⟩ := ((clear_ev p).and ((eventually_ge_atTop n₁).and
      ((eventually_ge_atTop n₂).and (eventually_ge_atTop n₃)))).exists
    have h5 := cond_le hk hp hw hn.1 hm (hC n hn) (c := ENNReal.ofReal c) (fun e he => H1 n hn1 e he) (B := B) rfl
      hF.measurableSet (u := δ + δ) fun e he =>
        (HasOuterApproxClosed.measure_le_lintegral hF _ j).trans ((H3 n hn3 e he).trans (add_le_add hj.le le_rfl))
    have h6 : ν {x | B < fW k n p x} ≤ ENNReal.ofReal (ε / 2) := by
      refine (measure_mono_ae (hm.mono fun x hx hxB => ?_)).trans (H2 n hn2)
      have h7 : B < fW k n p x := hxB
      unfold fW at h7
      rwa [ite_eq_left (show x ∈ Md from hx)] at h7
    refine h5.trans ?_
    rw [measure_univ, mul_one, ← mul_assoc, ← hM, hδ, ENNReal.add_halves, ENNReal.mul_div_cancel hM0 hMt]
    refine (add_le_add h6 le_rfl).trans ?_
    rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [hN.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν N)]
  simp only [ENNReal.iSup_eq_zero]
  exact fun F hFN hF => key F hF (measure_mono_null hFN hN0)

end IGBlueprint.Lib.N13_5Fin
