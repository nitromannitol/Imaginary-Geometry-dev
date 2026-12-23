import IGBlueprint.Lib.N54_2FinTwo
import IGBlueprint.Lib.N52_1FinHeiTop
import IGBlueprint.Lib.N28_1Fin
import IGBlueprint.Lib.N22_1Local

/-!
# Node 54.2: the steps on one ray

`order_step`, `height_step`: the steps 1 and 2, from 29.5 and from 52.1 for two copies of one ray.
`first_step`: the step 4, from 28.1. `zero_one_step`: the step 5, from the mixing in 24.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe rayDecode_rayCode measurable_rayCode ae_map_of_ae')

variable {p : Seed}

theorem good_of {e : PlaneRay} (h : Nice e) : rayDecode (rayCode e) = e := rayDecode_rayCode h.full.st.1

/-- **Step 1.** -/
theorem order_step (hp : p.good) (hk : p.q < 4) : Order p := by
  obtain ⟨Φ, S, F⟩ := exists_frame hp hk
  have hd : 0 < p.r / p.σ := div_pos (r_pos hp) (σ_pos hp hk)
  have h1 := ae_clean (N29_5Closed.n29_5_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) hp hk (frame_pair hp F 0 (p.r / p.σ / 2))
    (show p.r / p.σ / 2 - 0 ∈ Ioo 0 (p.r / p.σ) from ⟨by linarith, by linarith⟩)
  exact h1.mono fun e he => ⟨he.nice, he.fine, he.below⟩

/-- A property of the canonical ray of a sample is a property of the law. -/
theorem ray_of_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hP : StdAe P) {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} (T : N29_8Fin.Smp P p θ h γ e j)
    {Q : PlaneRay → Prop} (k : Fin 2) (hQ : ∀ᵐ x ∂P, Q (e x k)) : ∀ᵐ e ∂p.rayLaw, Q e := by
  have hPp := T.prob
  have hm := T.meas_e k
  have hlaw : P.map (hm.mk _) = p.rayLaw := by
    rw [← Measure.map_congr hm.ae_eq_mk, ← N24_5.Closed.map_fst_entrance T.good, ← (T.law k).2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (T.law k).1]
    rfl
  rw [← hlaw]
  refine ae_map_of_ae' hm.measurable_mk hP (by rw [hlaw]; exact N22_1Local.stdAe_rayLaw T.good) ?_
  filter_upwards [hQ, hm.ae_eq_mk] with x h1 h2
  rwa [← h2]

/-- **Step 2.** -/
theorem height_step (hp : p.good) (hk : p.q < 4) : Height p := by
  have hr := r_pos hp
  obtain ⟨Φ, S, F⟩ := exists_frame hp hk
  have hg := frame_pair hp F 0 0
  obtain ⟨e, j, T⟩ := N29_8Fin.exists_smp hp hk hg
  refine ray_of_ae std_plaw T 0 ?_
  filter_upwards [N52_1Fin.n52_1 p (plaw p) ![0, 0] id (fun h => ![S 0 h, S 0 h]) hp hk hg, T.nice, T.seq] with x b1 b5 b6 m hm hF
  have s0 : S 0 x = ((e x 0).addIndex (j x 0)).sequence := b6 0
  have hmr : 0 < (m : ℝ) * p.r := mul_pos (by exact_mod_cast hm) hr
  have h1 := (b1 0 m (by
    show (0 : ℝ) * p.σ + ((0 : ℤ) : ℝ) * p.r < 0 * p.σ + (m : ℝ) * p.r
    push_cast; linarith)).2.2.1
  have hD : (sheets p 0 (S 0 x) 0).offset - (sheets p 0 (S 0 x) m).offset = m * p.r := by
    show (-0 * p.σ - ((0 : ℤ) : ℝ) * p.r) - (-0 * p.σ - (m : ℝ) * p.r) = _
    push_cast; ring
  by_contra hcon
  have h2 : range (sheets p 0 (S 0 x) 0).pos ∩ range (sheets p 0 (S 0 x) m).pos = ∅ := h1 (by
    show 2 * lp p.q ≤ (sheets p 0 (S 0 x) 0).offset - (sheets p 0 (S 0 x) m).offset
    rw [hD]; exact not_lt.1 hcon)
  obtain ⟨s, t, hst⟩ := hF
  have q : ∀ i : ℤ, (sheets p 0 (S 0 x) i).pos = deck (j x 0 + i) ∘ (e x 0).tipLog := fun i => by
    rw [s0]; exact logLine_pos (b5 0).2.log.toTipProps (j x 0) i ⊤ rfl p 0
  rw [q, q] at h2
  refine (eq_empty_iff_forall_notMem.1 h2) (deck (j x 0) ((e x 0).tipLog s)) ⟨⟨s, by rw [add_zero]; rfl⟩, t, ?_⟩
  rw [hst, Function.comp_apply, Function.comp_apply, deck_two, add_comm]

/-- If the ray meets a later translate, then it meets the next one. -/
theorem folds_le {e : PlaneRay} (he : Fine e) (hb : Below e.tipLog (deck 1 ∘ e.tipLog)) {m n : ℤ} (hm : 0 ≤ m) (hmn : m ≤ n)
    (h : Folds e n) : Folds e m := by
  obtain ⟨s, t, hst⟩ := h
  have h1 : Below e.tipLog (deck m ∘ e.tipLog) := by
    have := below_deck he.line hb hm; rwa [deck_zero_fun] at this
  obtain ⟨u, hu⟩ := middle_real he.line (N29_2.properLine_deck he.line m) (N29_2.properLine_deck he.line n) h1
    (below_deck he.line hb hmn) hst
  exact ⟨s, u, hu.symm⟩

/-- **Step 4.** -/
theorem first_step (hp : p.good) (hk : p.q < 4) (hr : p.r < 2 * lp p.q) : First p := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  have hav : p.ρ < avoid p.q := by
    rw [N54_1Fin.half_lam ⟨hp.1, hk⟩] at hr
    have h1 : (p.ρ + 2) * lam p.q < p.q / 2 * lam p.q := hr
    have h2 := lt_of_mul_lt_mul_right h1 hl.le
    show p.ρ < p.q / 2 - 2
    linarith
  obtain ⟨⟨Z, -, hZ⟩, -⟩ := N28_1Fin.n28_1_of p hp hk hav
  filter_upwards [hZ, order_step hp hk] with e he ⟨_, hf, hb⟩
  obtain ⟨s, u, -, hc, -⟩ := he.1 0
  have h1 : Complex.exp (e.tipLog u) = Complex.exp (e.tipLog (Z 0 e)) := by rw [hf.exp, hf.exp]; exact hc.2.1
  obtain ⟨k, hk⟩ := exp_eq_deck h1
  rcases lt_trichotomy k 0 with h2 | h2 | h2
  · refine folds_le hf hb zero_le_one (show (1 : ℤ) ≤ -k by omega) ⟨Z 0 e, u, deck_inj (i := k) ?_⟩
    rw [← hk, Function.comp_apply, deck_two, neg_add_cancel]; simp [deck]
  · rw [h2] at hk
    exact absurd (hf.line.inj (hk.trans (by simp [deck]))) hc.1.ne
  · exact folds_le hf hb zero_le_one (show (1 : ℤ) ≤ k by omega) ⟨u, Z 0 e, hk⟩

/-- The folds are the same after a change of scale. -/
theorem folds_dyadic {e : PlaneRay} (he : e.generated) (m : ℤ) : Folds (dyadicRay e) m ↔ Folds e m := by
  obtain ⟨k, -, h⟩ := tipLog_viewedAt he (Real.log 2)
  have key : ∀ s t, (dyadicRay e).tipLog s = deck m ((dyadicRay e).tipLog t) ↔
      e.tipLog (s + Real.log 2) = deck m (e.tipLog (t + Real.log 2)) := fun s t => by
    rw [show (dyadicRay e).tipLog s = _ from h s, show (dyadicRay e).tipLog t = _ from h t]
    unfold deck
    constructor <;> intro h1 <;> linear_combination h1
  constructor
  · rintro ⟨s, t, hst⟩; exact ⟨_, _, (key s t).1 hst⟩
  · rintro ⟨s, t, hst⟩
    refine ⟨s - Real.log 2, t - Real.log 2, (key _ _).2 ?_⟩
    rw [sub_add_cancel, sub_add_cancel]; exact hst

/-- **Step 5.** -/
theorem zero_one_step (hp : p.good) (hk : p.q < 4) : ZeroOne p := by
  intro m hm
  let P := entrance p
  have hPp : IsProbabilityMeasure P := N24_5.Closed.isProb_entrance hp
  have hfst : P.map Prod.fst = p.rayLaw := N24_5.Closed.map_fst_entrance hp
  let A₀ : Set PlaneRay := {e | (rayCode e, rayCode e) ∈ MB m}
  have hA₀ : MeasurableSet A₀ := (measurable_MB m).preimage (measurable_rayCode.prodMk measurable_rayCode)
  have hiff : ∀ᵐ e ∂p.rayLaw, e ∈ A₀ ↔ Folds e m := by
    filter_upwards [ae_ray_nice hp hk] with e he
    have h1 := mem_MB (n := m) (z := (rayCode e, rayCode e)) (by rw [good_of he.1]; exact he.2) (by rw [good_of he.1]; exact he.2)
    rw [good_of he.1] at h1
    exact h1
  let A : Set (PlanePair p) := {y | y.1 ∈ A₀}
  have hA : MeasurableSet A := hA₀.preimage measurable_fst
  obtain ⟨hT, hmix⟩ : Mixing P (dyadicJoint p) := N24_5.Closed.n24_4 p hp
  have hfst' : ∀ {Q : PlaneRay → Prop}, (∀ᵐ e ∂p.rayLaw, Q e) → ∀ᵐ y ∂P, Q y.1 := fun hQ => by
    rw [← hfst] at hQ; exact ae_of_ae_map measurable_fst.aemeasurable hQ
  have hpush : ∀ {Q : PlanePair p → Prop}, (∀ᵐ y ∂P, Q y) → ∀ᵐ y ∂P, Q (dyadicJoint p y) := fun hQ => by
    rw [← hT.2] at hQ; exact ae_of_ae_map hT.1 hQ
  have hinv : ∀ᵐ y ∂P, (dyadicJoint p y ∈ A ↔ y ∈ A) := by
    filter_upwards [hfst' hiff, hpush (hfst' hiff), hfst' (ae_ray_nice hp hk)] with y h1 h2 h3
    exact h2.trans ((folds_dyadic h3.2.gen m).trans h1.symm)
  have hit : ∀ n : ℕ, ∀ᵐ y ∂P, ((dyadicJoint p)^[n] y ∈ A ↔ y ∈ A) := fun n => by
    induction n with
    | zero => exact ae_of_all _ fun _ => Iff.rfl
    | succ n ih =>
      filter_upwards [hpush ih, hinv] with y h1 h2
      rw [Function.iterate_succ_apply]
      exact h1.trans h2
  have hreal : ∀ n : ℕ, P.real (A ∩ (dyadicJoint p)^[n] ⁻¹' A) = P.real A := fun n => by
    refine measureReal_congr ?_
    filter_upwards [hit n] with y hy
    exact propext ⟨fun h => h.1, fun h => ⟨h, hy.2 h⟩⟩
  have hlim := hmix A A hA hA
  simp only [hreal] at hlim
  have hsq : P.real A = P.real A * P.real A := tendsto_nhds_unique tendsto_const_nhds hlim
  have h0 : P.real A ≠ 0 := fun h0 => hm (by
    have h1 : P A = 0 := (measureReal_eq_zero_iff).1 h0
    have h2 : ∀ᵐ e ∂p.rayLaw, e ∉ A₀ := by
      rw [← hfst]
      exact (ae_map_iff measurable_fst.aemeasurable hA₀.compl).2 (measure_eq_zero_iff_ae_notMem.1 h1)
    filter_upwards [h2, hiff] with e h3 h4 h5
    exact h3 (h4.2 h5))
  have h1 : P.real A = 1 := by
    have := mul_left_cancel₀ h0 (hsq.symm.trans (mul_one _).symm); exact this
  have h2 : ∀ᵐ y ∂P, y ∈ A := by
    have h2 : P A = 1 := (ENNReal.toReal_eq_one_iff _).1 h1
    exact measure_eq_zero_iff_ae_notMem.1 ((prob_compl_eq_zero_iff hA).2 h2) |>.mono fun y hy => not_not.1 hy
  have h3 : ∀ᵐ e ∂p.rayLaw, e ∈ A₀ := by
    rw [← hfst]; exact (ae_map_iff measurable_fst.aemeasurable hA₀).2 h2
  filter_upwards [h3, hiff] with e h4 h5 using h5.1 h4

end IGBlueprint.Lib.N54_2Fin
