import IGBlueprint.Lib.N4_3Rep
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The constant-clock representative is measurable

* One matching of cost `ε` moves truncated variations by at most `2ε` in the mesh
  (`tv_le_of_match`). With continuity in time (`continuous_tv`) and right continuity in the mesh
  (`tv_le_of_forall_gt`), two raw curves of matching cost zero have, at every time `t`, a time `s`
  with the same point and the same clock (`exists_match_point`, `t = 1 ↦ s = 1`).
* Hence two constant-clock raw curves of matching cost zero are equal (`eq_of_match`), and `ofRaw`
  is injective on the set `CS` of constant-clock raw curves.
* Truncated variations are lower semicontinuous in the curve, so the clock is Borel and `CS` is
  Borel (countably many times suffice by continuity of the clock).
* Lusin–Souslin: `rep ⁻¹' B = ofRaw '' (B ∩ CS)` is Borel (`measurable_rep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.CurveRepMeasurable

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

/-! ### Truncated variations: mesh, matchings, semicontinuity -/

theorem tv_anti (p : RawCurve) (t : I) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) :
    Curve.truncatedVariation p t δ₂ ≤ Curve.truncatedVariation p t δ₁ := by
  rw [tv_eq, tv_eq]
  refine csSup_le (tvSet_nonempty p t δ₂) ?_
  rintro _ ⟨n, u, hu, h0, hn, rfl⟩
  refine le_trans ?_ (le_csSup (tvSet_bdd p t h1) ⟨n, u, hu, h0, hn, rfl⟩)
  exact Finset.sum_le_sum fun i _ => max_le_max (by linarith) le_rfl

/-- Right continuity in the mesh, as an inequality. -/
theorem tv_le_of_forall_gt (p : RawCurve) (t : I) {δ M : ℝ} (hδ : 0 < δ)
    (h : ∀ δ' > δ, Curve.truncatedVariation p t δ' ≤ M) : Curve.truncatedVariation p t δ ≤ M := by
  rw [tv_eq]
  refine csSup_le (tvSet_nonempty p t δ) ?_
  rintro _ ⟨n, u, hu, h0, hn, rfl⟩
  refine le_of_forall_pos_lt_add fun η hη => ?_
  have hpos : 0 < η / ((n : ℝ) + 1) := by positivity
  have hmem : (∑ i ∈ Finset.range n,
      max (sdist (p (u i)) (p (u (i+1))) - (δ + η / ((n : ℝ) + 1))) 0) ∈
      tvSet p t (δ + η / ((n : ℝ) + 1)) := ⟨n, u, hu, h0, hn, rfl⟩
  have hM : (∑ i ∈ Finset.range n,
      max (sdist (p (u i)) (p (u (i+1))) - (δ + η / ((n : ℝ) + 1))) 0) ≤ M :=
    (le_csSup (tvSet_bdd p t (by linarith)) hmem).trans (h _ (by linarith))
  have hterm : ∀ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0 ≤
      max (sdist (p (u i)) (p (u (i+1))) - (δ + η / ((n : ℝ) + 1))) 0 + η / ((n : ℝ) + 1) := by
    intro i _
    refine max_le ?_ ?_
    · have := le_max_left (sdist (p (u i)) (p (u (i+1))) - (δ + η / ((n : ℝ) + 1))) 0
      linarith
    · have := le_max_right (sdist (p (u i)) (p (u (i+1))) - (δ + η / ((n : ℝ) + 1))) 0
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hn' : (n : ℝ) * (η / ((n : ℝ) + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **One matching** of cost `ε` costs at most `2ε` of mesh. -/
theorem tv_le_of_match {p q : RawCurve} {e : I ≃o I} {ε δ : ℝ} (hδ : 0 < δ)
    (he : ∀ u, sdist (p u) (q (e u)) ≤ ε) (t : I) :
    Curve.truncatedVariation q (e t) (δ + 2 * ε) ≤ Curve.truncatedVariation p t δ := by
  rw [tv_eq, tv_eq]
  refine csSup_le (tvSet_nonempty q (e t) (δ + 2 * ε)) ?_
  rintro _ ⟨n, u, hu, h0, hn, rfl⟩
  have hmem : (∑ i ∈ Finset.range n,
      max (sdist (p (e.symm (u i))) (p (e.symm (u (i+1)))) - δ) 0) ∈ tvSet p t δ := by
    refine ⟨n, fun i => e.symm (u i), e.symm.monotone.comp hu, ?_, ?_, rfl⟩
    · show e.symm (u 0) = 0
      rw [h0]; exact N1_2.orderIso_zero e.symm
    · show e.symm (u n) = t
      rw [hn, OrderIso.symm_apply_apply]
  refine le_trans ?_ (le_csSup (tvSet_bdd p t hδ) hmem)
  refine Finset.sum_le_sum fun i _ => max_le_max ?_ le_rfl
  have h1 := he (e.symm (u i))
  have h2 := he (e.symm (u (i+1)))
  rw [OrderIso.apply_symm_apply] at h1 h2
  rw [sdist_comm] at h1
  have t1 := sdist_triangle (q (u i)) (p (e.symm (u i))) (q (u (i+1)))
  have t2 := sdist_triangle (p (e.symm (u i))) (p (e.symm (u (i+1)))) (q (u (i+1)))
  linarith

theorem tv_le_of_match' {p q : RawCurve} {e : I ≃o I} {ε δ : ℝ} (hδ : 0 < δ)
    (he : ∀ u, sdist (p u) (q (e u)) ≤ ε) (s : I) :
    Curve.truncatedVariation p (e.symm s) (δ + 2 * ε) ≤ Curve.truncatedVariation q s δ := by
  have he' : ∀ u, sdist (q u) (p (e.symm u)) ≤ ε := fun u => by
    have h := he (e.symm u)
    rw [OrderIso.apply_symm_apply, sdist_comm] at h
    exact h
  exact tv_le_of_match (p := q) (q := p) (e := e.symm) hδ he' s

theorem continuous_sdist : Continuous fun z : Sph × Sph => sdist z.1 z.2 := by
  have e : (fun z : Sph × Sph => sdist z.1 z.2) =
      fun z => 2 * Real.arcsin (‖vec z.1 - vec z.2‖ / 2) := by
    funext z
    rw [IGBlueprint.Lib.CurveBorel.sdist_eq, norm_vec_sub, mul_div_cancel_left₀ _ two_ne_zero]
  rw [e]
  exact continuous_const.mul (Real.continuous_arcsin.comp
    (((vec_continuous.comp continuous_fst).sub (vec_continuous.comp continuous_snd)).norm.div_const
      2))

/-- Truncated variations are lower semicontinuous in the curve. -/
theorem lsc_tv (t : I) {δ : ℝ} (hδ : 0 < δ) :
    LowerSemicontinuous fun p : RawCurve => Curve.truncatedVariation p t δ := by
  intro p y hy
  change y < sSup (tvSet p t δ) at hy
  obtain ⟨_, ⟨n, u, hu, h0, hn, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (tvSet_nonempty p t δ) hy
  have hc : Continuous fun p' : RawCurve =>
      ∑ i ∈ Finset.range n, max (sdist (p' (u i)) (p' (u (i+1))) - δ) 0 := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_sdist.comp ((continuous_eval_const (u i)).prodMk
      (continuous_eval_const (u (i+1))))).sub continuous_const).max continuous_const
  filter_upwards [(hc.tendsto p).eventually (lt_mem_nhds hlt)] with p' hp'
  exact hp'.trans_le (le_csSup (tvSet_bdd p' t hδ) ⟨n, u, hu, h0, hn, rfl⟩)

theorem measurable_tv (t : I) (n : ℕ) : Measurable fun p : RawCurve => N4_3Rep.tv p t n :=
  (lsc_tv t (dn_pos n)).measurable

theorem measurable_clock (t : I) : Measurable fun p : RawCurve => Curve.clock p t := by
  have e : (fun p : RawCurve => Curve.clock p t) = fun p => ∑' n, term p t n :=
    funext fun p => clock_eq p t
  rw [e]
  refine Measurable.tsum fun n => ?_
  have hv := measurable_tv t n
  show Measurable fun p => dn n * (N4_3Rep.tv p t n / (1 + N4_3Rep.tv p t n))
  exact measurable_const.mul (hv.div (measurable_const.add hv))

/-! ### Matching points -/

/-- **Matching points.** For raw curves of matching cost zero, every time `t` has a time `s` with the
same point and the same truncated variations, and `s = 1` when `t = 1`. -/
theorem exists_match_point {p q : RawCurve} (hm : matchCost p q = 0) (t : I) :
    ∃ s : I, p t = q s ∧ (∀ n, N4_3Rep.tv p t n = N4_3Rep.tv q s n) ∧ (t = 1 → s = 1) := by
  have hex : ∀ k : ℕ, ∃ e : I ≃o I, mc p q e < 1 / ((k : ℝ) + 1) := fun k =>
    exists_mc_lt (by rw [hm]; positivity)
  choose e he using hex
  have hcost : ∀ k u, sdist (p u) (q (e k u)) ≤ 1 / ((k : ℝ) + 1) := fun k u =>
    (le_mc p q (e k) u).trans (he k).le
  obtain ⟨s, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun k => e k t)
    (fun k => mem_univ _)
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hev : ∀ η > 0, ∀ᶠ k in atTop, 2 * (1 / ((φ k : ℝ) + 1)) < η := fun η hη =>
    (hε.const_mul 2).eventually (gt_mem_nhds (by linarith : (2 : ℝ) * 0 < η))
  refine ⟨s, ?_, fun n => ?_, fun ht1 => ?_⟩
  · have hq : Tendsto (fun k => q (e (φ k) t)) atTop (𝓝 (q s)) :=
      (q.continuous.tendsto s).comp hlim
    have hp : Tendsto (fun k => q (e (φ k) t)) atTop (𝓝 (p t)) := by
      refine tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hε)
      rw [dist_comm]
      exact (dist_le_sdist _ _).trans (hcost (φ k) t)
    exact tendsto_nhds_unique hp hq
  · have hδ := dn_pos n
    apply le_antisymm
    · unfold N4_3Rep.tv
      refine tv_le_of_forall_gt p t hδ fun δ' hδ' => ?_
      have hT : Tendsto (fun k => Curve.truncatedVariation q (e (φ k) t) (dn n)) atTop
          (𝓝 (Curve.truncatedVariation q s (dn n))) :=
        ((continuous_tv q hδ).tendsto s).comp hlim
      refine ge_of_tendsto hT ?_
      filter_upwards [hev (δ' - dn n) (by linarith)] with k hk
      calc Curve.truncatedVariation p t δ'
          ≤ Curve.truncatedVariation p t (dn n + 2 * (1 / ((φ k : ℝ) + 1))) :=
            tv_anti p t (add_pos_of_pos_of_nonneg hδ (by positivity)) (by linarith)
        _ = Curve.truncatedVariation p ((e (φ k)).symm (e (φ k) t))
              (dn n + 2 * (1 / ((φ k : ℝ) + 1))) := by
            rw [OrderIso.symm_apply_apply]
        _ ≤ Curve.truncatedVariation q (e (φ k) t) (dn n) :=
            tv_le_of_match' hδ (hcost (φ k)) _
    · unfold N4_3Rep.tv
      refine tv_le_of_forall_gt q s hδ fun δ' hδ' => ?_
      have hT : Tendsto (fun k => Curve.truncatedVariation q (e (φ k) t) δ') atTop
          (𝓝 (Curve.truncatedVariation q s δ')) :=
        ((continuous_tv q (by linarith)).tendsto s).comp hlim
      refine le_of_tendsto hT ?_
      filter_upwards [hev (δ' - dn n) (by linarith)] with k hk
      calc Curve.truncatedVariation q (e (φ k) t) δ'
          ≤ Curve.truncatedVariation q (e (φ k) t) (dn n + 2 * (1 / ((φ k : ℝ) + 1))) :=
            tv_anti q _ (add_pos_of_pos_of_nonneg hδ (by positivity)) (by linarith)
        _ ≤ Curve.truncatedVariation p t (dn n) := tv_le_of_match hδ (hcost (φ k)) t
  · subst ht1
    have hc : ∀ k, (fun _ : ℕ => (1 : I)) k = ((fun k => e k (1 : I)) ∘ φ) k := fun k =>
      (N1_2.orderIso_one _).symm
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr hc)

/-! ### Uniqueness of the constant-clock representative -/

/-- Constant-clock raw curves. -/
def CS : Set RawCurve := {p | ∀ t : I, Curve.clock p t = (t : ℝ) * Curve.clock p 1}

theorem cs_iff {p : RawCurve} : p ∈ CS ↔ ∀ t : I, Curve.clock p t = (t : ℝ) * Curve.clock p 1 :=
  Iff.rfl

theorem clock_eq_of_tv {p q : RawCurve} {t s : I} (h : ∀ n, N4_3Rep.tv p t n = N4_3Rep.tv q s n) :
    Curve.clock p t = Curve.clock q s := by
  rw [clock_eq, clock_eq]
  exact tsum_congr fun n => by unfold term; rw [h n]

theorem const_of_cs {r : RawCurve} (hr : r ∈ CS) (h : Curve.clock r 1 = 0) (a : I) : r a = r 0 :=
  (eq_of_clock_eq r (show (0 : ℝ) ≤ (a : ℝ) from a.2.1)
    (by rw [clock_zero, cs_iff.1 hr a, h, mul_zero])).symm

/-- **Uniqueness**: constant-clock raw curves of matching cost zero are equal. -/
theorem eq_of_match {p q : RawCurve} (hp : p ∈ CS) (hq : q ∈ CS) (hm : matchCost p q = 0) :
    p = q := by
  obtain ⟨s1, -, h1, hs1⟩ := exists_match_point hm 1
  rw [hs1 rfl] at h1
  have hL := clock_eq_of_tv h1
  obtain ⟨s0, h00, -, -⟩ := exists_match_point hm 0
  ext t
  obtain ⟨s, hpq, ht, -⟩ := exists_match_point hm t
  have hc := clock_eq_of_tv ht
  rw [cs_iff.1 hp t, cs_iff.1 hq s, hL] at hc
  by_cases hL0 : Curve.clock q 1 = 0
  · rw [const_of_cs hp (hL.trans hL0) t, h00, const_of_cs hq hL0 s0, const_of_cs hq hL0 t]
  · have hts : t = s := Subtype.ext (mul_right_cancel₀ hL0 hc)
    rw [hpq, ← hts]

theorem injOn_ofRaw : InjOn Curve.ofRaw CS := fun p hp q hq h =>
  eq_of_match hp hq (matchCost_eq_zero_of_eqvGen
    (Quot.eqvGen_exact h))

/-! ### Measurability -/

theorem measurableSet_CS : MeasurableSet CS := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense I
  have e : CS = ⋂ t ∈ D, {p : RawCurve | Curve.clock p t = (t : ℝ) * Curve.clock p 1} := by
    ext p
    simp only [mem_iInter, mem_setOf_eq, cs_iff]
    refine ⟨fun h t _ => h t, fun h => ?_⟩
    have := Continuous.ext_on hDd (continuous_clock p)
      (continuous_subtype_val.mul continuous_const) (fun t ht => h t ht)
    exact fun t => congrFun this t
  rw [e]
  exact MeasurableSet.biInter hDc fun t _ =>
    measurableSet_eq_fun (measurable_clock t) ((measurable_clock 1).const_mul _)

theorem rep_mem (c : Curve) : c.rep ∈ CS := (Classical.epsilon_spec (hasRep c)).2

theorem preimage_rep (B : Set RawCurve) : Curve.rep ⁻¹' B = Curve.ofRaw '' (B ∩ CS) := by
  ext c
  constructor
  · intro hc
    exact ⟨c.rep, ⟨hc, rep_mem c⟩, N1_2.ofRaw_rep (hasRep c)⟩
  · rintro ⟨p, ⟨hpB, hpC⟩, rfl⟩
    have h : (Curve.ofRaw p).rep = p :=
      injOn_ofRaw (rep_mem _) hpC (N1_2.ofRaw_rep (hasRep _))
    show (Curve.ofRaw p).rep ∈ B
    rw [h]
    exact hpB

/-- **The constant-clock representative is measurable.** -/
theorem measurable_rep : Measurable Curve.rep := by
  haveI : PolishSpace RawCurve := inferInstance
  intro B hB
  rw [preimage_rep]
  exact (hB.inter measurableSet_CS).image_of_continuousOn_injOn continuous_ofRaw.continuousOn
    (injOn_ofRaw.mono inter_subset_right)

end IGBlueprint.Lib.CurveRepMeasurable
