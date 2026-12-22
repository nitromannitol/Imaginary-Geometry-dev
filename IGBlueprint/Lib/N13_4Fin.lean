import IGBlueprint.Lib.N13_4FinDefs
import IGBlueprint.Lib.N13_4FinNu
import IGBlueprint.Lib.N13_4FinDns

/-!
# Node 13.4: uniform control on removal of the stubs

`limit`, `mass`, `weights`: the three steps of `N13_4FinDefs`. `n13_4`: the node, with no hypothesis.

Both bounds on the weights come from the same remark: away from the marks of the first chart the product of powers is between
two constants (`resB_le`). For the laws `U` this holds on an event of high probability by the closeness estimate of one chord
(`U_clear`), and for a stationary law by the band test of node 10.9 and by small disks at the nonzero marks (`clear_det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {p : Profile} {k : ℝ}

/-- Step 1. -/
theorem limit (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : Limit k p := ⟨_, part_one hk hp hw⟩

/-- A stationary law is a probability measure on middle paths. -/
theorem stat_facts (hw : p.one = none) {ν : Measure Curve} (hν : p.stationary k ν) :
    IsProbabilityMeasure ν ∧ ∀ᵐ x ∂ν, Middle x := by
  obtain ⟨J, ⟨hJp, hJo, hm0, hG1, -⟩, -⟩ := hν
  refine ⟨?_, hm0.mono fun M h => (N9_4Fin.isMiddle_iff hw).1 h⟩
  rw [← hJo]; exact (Measure.isProbabilityMeasure_map_iff hG1.1).2 hJp

/-- The weight of an attachment. -/
theorem W_xi (hp : p.valid) (hw : p.one = none) {n : ℝ} {e : StubPair} (he : e.inside half n) {A B h₁ h₂ : SphereMap}
    {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ} (T : Two id e A B a b h₁ h₂ r₁ r₂) {C : Curve} (hC : Middle C) :
    whole.W p k e (e.attach (C.map B)) = p.density k (e.attach (C.map B)) *
      Real.exp (-N7_2Fin.resB k (yy b h₂ C) (T.S₁ (dS p hp none)) (T.σ₁ (dV p hp k none))) :=
  (T.weight_xi (G := whole) (fun s h => by cases h) he (image_id _) (data_none hp hw) hC).1

/-- Step 2. -/
theorem mass (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : Mass k p := by
  have hD := data_none (k := k) hp hw
  obtain ⟨h, hh, hh1, n₁, H1⟩ := U_clear hk (σ := dV p hp k none) hD.ge (ε := 1 / 4) (by norm_num)
  obtain ⟨c, hc, n₂, H2⟩ := dens_low hk hp hw
  set K := Kr k (dV p hp k none) * Real.log (48 / h) with hK
  set c' := c * Real.exp (-K) with hc'
  have hc0 : 0 < c' := mul_pos hc (Real.exp_pos _)
  refine ⟨c' * (1 / 2), by positivity, max n₁ n₂, fun n hn e he => ?_⟩
  obtain ⟨a, b, h₁, h₂, r₁, r₂, T, hT⟩ := H1 n ((le_max_left _ _).trans hn) e he
  have hG : whole.good := fun s h => by cases h
  have hU := T.U_eq hG he (image_id _) hk hD
  have hmid := T.law_mid hk hD.ge
  obtain ⟨-, -, hxi⟩ := T.aem_xi hmid
  have hP := U_prob hk hp hw he
  obtain ⟨-, -, -, -, -, -, hWm, -, hac⟩ := part_two hG hp hw hk he
  have hWU : AEMeasurable (whole.W p k e) (whole.U p k e) := hWm.mono_ac hac
  -- small weights are rare
  have hbad : whole.U p k e {x | whole.W p k e x < c'} ≤ ENNReal.ofReal (1 / 2) := by
    have h1 : whole.U p k e {x | whole.W p k e x < c'} =
        T.law k (dV p hp k none) ((fun C => e.attach (C.map (h₁ ∘ exchange ∘ h₂))) ⁻¹' {x | whole.W p k e x < c'}) := by
      have hn : NullMeasurableSet {x | whole.W p k e x < c'} (whole.U p k e) := hWU.nullMeasurable measurableSet_Iio
      rw [hU] at hn ⊢
      exact Measure.map_apply₀ hxi hn
    have h2 : T.law k (dV p hp k none) ((fun C => e.attach (C.map (h₁ ∘ exchange ∘ h₂))) ⁻¹' {x | p.density k x < c}) ≤
        ENNReal.ofReal (1 / 4) := by
      refine (Measure.le_map_apply hxi _).trans ?_
      rw [← hU]; exact H2 n ((le_max_right _ _).trans hn) e he
    rw [h1]
    refine (measure_mono_ae (hmid.mono fun C hC hCb => ?_)).trans ((measure_union_le _ _).trans ((add_le_add h2 hT).trans ?_))
    · by_contra hcon
      have hcon := not_or.1 hcon
      have h3 : c ≤ p.density k (e.attach (C.map (h₁ ∘ exchange ∘ h₂))) := not_lt.1 hcon.1
      have h4 : Clr h (yy b h₂ C) (T.S₁ (dS p hp none)) := by
        by_contra h5; exact hcon.2 ⟨hC, h5⟩
      have h5 := (abs_le.1 (resB_le (k := k) T (σ := dV p hp k none) (yy_mid T.sb T.s₂ hC) hh hh1 h4)).2
      have h6 : whole.W p k e (e.attach (C.map (h₁ ∘ exchange ∘ h₂))) < c' := hCb
      rw [W_xi hp hw he T hC] at h6
      refine absurd h6 (not_lt.2 ?_)
      exact mul_le_mul h3 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (hc.le.trans h3)
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hgood : ENNReal.ofReal (1 / 2) ≤ whole.U p k e {x | ENNReal.ofReal c' ≤ ENNReal.ofReal (whole.W p k e x)} := by
    have h1 : (1 : ℝ≥0∞) ≤ whole.U p k e {x | ENNReal.ofReal c' ≤ ENNReal.ofReal (whole.W p k e x)} + ENNReal.ofReal (1 / 2) := by
      calc (1 : ℝ≥0∞) = whole.U p k e univ := measure_univ.symm
        _ ≤ whole.U p k e ({x | ENNReal.ofReal c' ≤ ENNReal.ofReal (whole.W p k e x)} ∪ {x | whole.W p k e x < c'}) := by
          refine measure_mono fun x _ => ?_
          rcases lt_or_ge (whole.W p k e x) c' with h | h
          · exact .inr h
          · exact .inl (ENNReal.ofReal_le_ofReal h)
        _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl hbad)
    have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [← h2] at h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hR : whole.R p k e univ = ∫⁻ x, ENNReal.ofReal (whole.W p k e x) ∂whole.U p k e := by
    show (whole.U p k e).withDensity _ univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hR, ENNReal.ofReal_mul hc0.le]
  exact (mul_le_mul_right hgood _).trans (mul_meas_ge_le_lintegral₀ hWU.ennreal_ofReal _)

/-- A path rarely comes close to one of the nonzero marks. -/
theorem hit_all {ν : Measure Curve} [IsProbabilityMeasure ν] (hm : ∀ᵐ x ∂ν, Middle x) (S : N7_2Fin.Shp) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ν (⋃ i : Σ s, Fin (S.n s), Hit (S.x i.1 i.2) δ) ≤ ENNReal.ofReal ε := by
  have : Fintype (Σ s, Fin (S.n s)) := Fintype.ofFinite _
  set N : ℝ := Fintype.card (Σ s, Fin (S.n s)) + 1 with hN
  have hN0 : 0 < N := by positivity
  choose d hd h1 using fun i : Σ s, Fin (S.n s) => hit_small hm (N7_2Fin.ray_ne (S.mem i.1 i.2)) (div_pos hε hN0)
  obtain ⟨⟨δ, hδ⟩, h2⟩ := Finite.exists_ge fun i => (⟨d i, hd i⟩ : {t : ℝ // 0 < t})
  refine ⟨δ, hδ, (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (measure_mono fun c hc => ?_).trans (h1 i)).trans ?_)⟩
  · obtain ⟨w, hw, h⟩ := hc
    exact ⟨w, ball_subset_ball (h2 i) hw, h⟩
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, div_le_iff₀ hN0, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    rw [hN, Finset.card_univ]; linarith

/-- Step 3. -/
theorem weights (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : Weights k p := by
  intro ν hν ε hε
  obtain ⟨hP, hm⟩ := stat_facts hw hν
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨κ, hκ, n₁, H1⟩ := band_all hk hp hw hε3
  obtain ⟨δ, hδ, H2⟩ := hit_all hm (dS p hp none) hε3
  obtain ⟨D, hD0, H3⟩ := dens_high (k := k) hp hm hε3
  obtain ⟨h, hh, hh1, n₂, H4⟩ := clear_det (S := dS p hp none) hκ hδ
  set K := Kr k (dV p hp k none) * Real.log (48 / h) with hK
  refine ⟨D * Real.exp K, by positivity, max (max n₁ n₂) 352, fun n hn => ?_⟩
  have hn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₃ : 352 ≤ n := (le_max_right _ _).trans hn
  have hG : whole.good := fun s h => by cases h
  refine (measure_mono_ae (t := ({x | ¬ Ev κ n x} ∪ ⋃ i : Σ s, Fin ((dS p hp none).n s), Hit ((dS p hp none).x i.1 i.2) δ) ∪
    {x | D < p.density k x}) (hm.mono fun x hx hxb => ?_)).trans ?_
  · by_contra hcon
    simp only [mem_union, not_or, mem_ofPred_eq, not_not, not_lt] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    have hadm := N13_3Fin.adm_none hx (by linarith : 0 < n)
    have he : (takeStubs n x).inside half n := hadm.2.1
    obtain ⟨a, b, h₁, h₂, r₁, r₂, T, -, hN, -, -⟩ := two_near (by linarith [Real.add_one_le_exp n]) he
    obtain ⟨C, hC, hxC⟩ := exists_mid hG (image_id _) T hadm
    have h4 := H4 n hn₂ hx T hN c1 (fun s i w hw hwx => c2 (mem_iUnion.2 ⟨⟨s, i⟩, w, hw, hwx⟩)) C hC hxC
    have h5 := (abs_le.1 (resB_le (k := k) T (σ := dV p hp k none) (yy_mid T.sb T.s₂ hC) hh hh1 h4)).1
    have h6 := W_xi (k := k) hp hw he T hC
    rw [hxC] at h6
    have hxb : D * Real.exp K < whole.W p k (takeStubs n x) x := hxb
    rw [h6] at hxb
    refine absurd hxb (not_lt.2 ?_)
    exact mul_le_mul c3 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hD0.le
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add (H1 n hn₁ ν hν) H2)) H3).trans ?_)
    rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Node 13.4.** -/
theorem n13_4 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    (∃ μ, IsProbabilityMeasure μ ∧ Equivalent μ (p.Q k) ∧ ∀ f : ℝ → StubPair,
       (∀ᶠ n : ℝ in atTop, (f n).inside half n) →
       WeakFor Curve.fd atTop (fun n => whole.U p k (f n)) μ) ∧
    ∀ ν, p.stationary k ν → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n : ℝ in atTop, 1-ε ≤ ν.real {x | let e := takeStubs n x
        whole.W p k e x ≤ B ∧ ENNReal.ofReal (1/B) ≤ whole.R p k e univ} :=
  of_steps (limit hk hp hw) (mass hk hp hw) (weights hk hp hw) fun _ hν =>
    ⟨(stat_facts hw hν).1, fun _ hn => (stat_facts hw hν).2.mono fun _ hx => (N13_3Fin.adm_none hx hn).2.1⟩

end IGBlueprint.Lib.N13_4Fin
