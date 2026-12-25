import MoT.S03A1AJ
import MoT.S03A1AE

/-!
# A1a, part K: the rate on a small disk

`molDens_wick`: the density is `e^{γ h(ρ)}` times a Wick exponential times a bounded weight which depends neither on
the average nor on the scale. `loc_rate`: the masses for two averages at the scales `s ≤ s' ≤ s+1` differ in
`L¹` by at most `C M e^{-β s}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerC Ker pair IsGauss)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

variable {U : Window} {K g : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {φ φ' : ℂ → ℝ} {P : Measure (Fld U)} {z₀ : ℂ} {r q B γ : ℝ}

/-- The weight. -/
def wt (γ : ℝ) (g : ℂ → ℂ → ℝ) (z₀ : ℂ) (r q : ℝ) (t : ℂ) : ℝ :=
  Real.exp (γ ^ 2 / 2 * (g t t - 2 * kap g (ctr z₀ r) t + (q + logEnergy bulkBump + g (ctr z₀ r) (ctr z₀ r))))

theorem molDens_wick (H : Loc U K g a z₀ r q B) (hP : IsGauss U K P id) (Hφ : IsMoll φ) (Hφ' : IsMoll φ') {s s' : ℝ}
    (h1 : 2 * Real.exp (-s) ≤ r / 2) (h2 : s ≤ s') (i : Fin 3) {t : ℂ} (ht : t ∈ Metric.closedBall z₀ r) (h : Fld U) :
    molDens γ (pf φ φ' i) h (ps s s' i) t =
      wt γ g z₀ r q t * (Real.exp (γ * h (rh U z₀ r q)) * wick γ P (wf φ φ' (rh U z₀ r q) s s' i t) h) := by
  have hg : (ps s s' i, t) ∈ good U := (H.test_ball ((exp_ps h2 i).trans h1) ht).trans H.ball
  rw [molDens_eq, ite_eq_left hg]
  unfold wick wt
  rw [wf_cov H hP Hφ Hφ' h1 h2 i i ht ht, dl_self (moll_pf Hφ Hφ' i), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold wf
  ring

theorem wt_pos (t : ℂ) : 0 < wt γ g z₀ r q t := Real.exp_pos _

theorem Loc.kap_cont (H : Loc U K g a z₀ r q B) : ContinuousOn (kap g (ctr z₀ r)) (Metric.closedBall z₀ r) := by
  have hs : Metric.closedBall z₀ r ⊆ points U := (Metric.closedBall_subset_closedBall (by linarith [H.r_pos])).trans H.ball
  unfold kap
  refine ContinuousOn.add (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun t ht => ?_)) ?_
  · rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    rw [mem_closedBall_iff_norm, norm_ctr H.r_pos] at ht
    linarith [H.r_pos]
  · exact H.split.gc.comp (f := fun t => (t, ctr z₀ r)) (by fun_prop) fun t ht =>
      ⟨hs ht, H.ball (H.ctr_ball (Metric.mem_closedBall_self (Real.exp_pos _).le))⟩

theorem Loc.wt_cont (H : Loc U K g a z₀ r q B) : ContinuousOn (wt γ g z₀ r q) (Metric.closedBall z₀ r) := by
  have hs : Metric.closedBall z₀ r ⊆ points U := (Metric.closedBall_subset_closedBall (by linarith [H.r_pos])).trans H.ball
  have hg : ContinuousOn (fun t => g t t) (Metric.closedBall z₀ r) :=
    H.split.gc.comp (f := fun t => (t, t)) (by fun_prop) fun t ht => ⟨hs ht, hs ht⟩
  unfold wt
  exact (((hg.sub (H.kap_cont.const_mul 2 |>.congr fun _ _ => rfl)).add continuousOn_const).const_mul _ |>.congr fun _ _ => rfl).rexp

theorem Loc.wt_bdd (H : Loc U K g a z₀ r q B) : ∃ E : ℝ, 0 ≤ E ∧ ∀ t ∈ Metric.closedBall z₀ r, wt γ g z₀ r q t ≤ E := by
  obtain ⟨E, hE⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn (H.wt_cont (γ := γ))
  exact ⟨E, (norm_nonneg _).trans (hE z₀ (Metric.mem_closedBall_self H.r_pos.le)), fun t ht => (le_abs_self _).trans (hE t ht)⟩

/-- The rate of the convergence of the areas. -/
def brate (γ : ℝ) : ℝ := rate γ 1 2 / 2

theorem brate_pos (hγ : γ ∈ Ioo 0 2) : 0 < brate γ :=
  half_pos (rate_pos hγ.1.le one_pos (by nlinarith [hγ.1, hγ.2]))

theorem near_diag (s : ℝ) (S : Set ℂ) (hS : volume S < ∞) :
    ∫ p : ℂ × ℂ, dlt s p.1 p.2 ∂((volume.restrict S).prod (volume.restrict S)) ≤ 16 * π * volume.real S * Real.exp (-2 * s) := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hm : MeasurableSet {p : ℂ × ℂ | ‖p.1 - p.2‖ < 4 * Real.exp (-s)} :=
    measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const
  have e : ∀ p : ℂ × ℂ, dlt s p.1 p.2 = {p : ℂ × ℂ | ‖p.1 - p.2‖ < 4 * Real.exp (-s)}.indicator 1 p := fun p => by
    unfold dlt; rw [indicator_apply]; rfl
  simp_rw [e]
  rw [integral_indicator_one hm]
  refine (QuantumZipper.TwoRadiusC.measureReal_near_diag_le_C hS (by positivity)).trans (le_of_eq ?_)
  have : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [this]; ring

/-- **The rate on a small disk.** -/
theorem loc_rate (hγ : γ ∈ Ioo 0 2) (H : Loc U K g a z₀ r q B) (hP : IsGauss U K P id) (Hφ : IsMoll φ) (Hφ' : IsMoll φ') :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s, s₀ ≤ s → ∀ s' ∈ Icc s (s + 1), ∀ (f : ℂ → ℝ) (M : ℝ), Measurable f → (∀ z, |f z| ≤ M) →
      (∀ z ∉ Metric.closedBall z₀ r, f z = 0) →
      Integrable (fun p : ℂ × Fld U => f p.1 * molDens γ φ p.2 s p.1) (volume.prod P) ∧
      Integrable (fun p : ℂ × Fld U => f p.1 * molDens γ φ' p.2 s' p.1) (volume.prod P) ∧
      ∫ h, |(∫ z, f z * molDens γ φ h s z) - ∫ z, f z * molDens γ φ' h s' z| ∂P ≤ C * M * Real.exp (-brate γ * s) := by
  classical
  have hprob := hP.prob
  obtain ⟨C, s₀, hC, hs₀, hr₀, hT⟩ := loc_thick H hP Hφ Hφ'
  obtain ⟨E, hE0, hE⟩ := H.wt_bdd (γ := γ)
  set S := Metric.closedBall z₀ r with hS
  have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hSv : volume S < ∞ := measure_closedBall_lt_top
  set m := (volume : Measure ℂ).restrict S with hm
  have hfin : IsFiniteMeasure m := ⟨by rwa [hm, Measure.restrict_apply_univ]⟩
  set Q := volume.real S + 16 * π * volume.real S with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set D := rcst γ 1 2 C Q + 2 * Real.exp (4 * γ ^ 2 * C) * Q with hD
  have hD0 : 0 ≤ D := add_nonneg (rcst_nonneg hQ0) (by positivity)
  refine ⟨E * D, s₀, mul_nonneg hE0 hD0, fun s hs s' hs' f M hf hM hf0 => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 : 2 * Real.exp (-s) ≤ r / 2 := le_trans (by gcongr) hr₀
  obtain ⟨T, G, Yv, Yc⟩ := hT s hs s' hs'
  set F : ℂ → ℝ := S.indicator fun t => f t * wt γ g z₀ r q t with hF
  have hFm : Measurable F := by
    have h3 : Measurable (S.indicator (wt γ g z₀ r q)) := by
      refine measurable_of_restrict_of_restrict_compl hSm ?_ ?_
      · convert (continuousOn_iff_continuous_domRestrict.1 (H.wt_cont (γ := γ))).measurable using 1
        funext q; exact indicator_of_mem q.2 _
      · convert measurable_const (a := (0 : ℝ)) using 1
        funext q; exact indicator_of_notMem q.2 _
    have h4 : F = fun t => f t * S.indicator (wt γ g z₀ r q) t := by
      funext t; rw [hF]; simp only [indicator_apply]; split_ifs <;> simp
    rw [h4]; exact hf.mul h3
  have hFb : ∀ t, |F t| ≤ M * E := fun t => by
    rw [hF]; simp only [indicator_apply]
    split_ifs with h
    · rw [abs_mul, abs_of_pos (wt_pos _)]
      exact mul_le_mul (hM t) (hE t h) (wt_pos _).le hM0
    · rw [abs_zero]; positivity
  have hmem : ∀ᵐ t ∂m, t ∈ S := ae_restrict_mem hSm
  obtain ⟨c1, c2, c3⟩ := T.thick_rate_const (m := m) hmem hγ.1 one_pos (d := 2) (by nlinarith [hγ.1, hγ.2]) hC (hs₀.trans hs)
    (K := Q) (M := M * E) hQ0
    (by rw [hm, measureReal_restrict_apply_univ, hQ]; have : 0 ≤ 16 * π * volume.real S := by positivity
        linarith)
    ((near_diag s S hSv).trans (mul_le_mul_of_nonneg_right (by rw [hQ]; linarith [measureReal_nonneg (μ := volume) (s := S)]) (Real.exp_pos _).le))
    hFm hFb (by positivity) (S03F1.measurable_eval (rh U z₀ r q))
    ((S03F1.isGauss_iff_gau.1 hP).mean H.split.ker trivial) G Yv Yc
  -- the densities
  have key : ∀ i : Fin 3, ∀ t ∈ S, ∀ h : Fld U, f t * molDens γ (pf φ φ' i) h (ps s s' i) t =
      F t * (Real.exp (γ * h (rh U z₀ r q)) * wick γ P (wf φ φ' (rh U z₀ r q) s s' i t) h) := by
    intro i t ht h
    rw [molDens_wick H hP Hφ Hφ' h1 hs'.1 i ht h, hF, indicator_of_mem ht, mul_assoc]
  have hpr : m.prod P = (volume.prod P).restrict (S ×ˢ univ) := by
    rw [hm, Measure.restrict_prod_eq_prod_univ]
  have hint : ∀ i : Fin 2, Integrable (fun p : ℂ × Fld U => f p.1 * molDens γ (pf φ φ' i.succ) p.2 (ps s s' i.succ) p.1)
      (volume.prod P) := by
    intro i
    have h3 : IntegrableOn (fun p : ℂ × Fld U => f p.1 * molDens γ (pf φ φ' i.succ) p.2 (ps s s' i.succ) p.1)
        (S ×ˢ univ) (volume.prod P) := by
      have h4 := c3 i
      rw [hpr] at h4
      refine h4.congr ?_
      filter_upwards [ae_restrict_mem (hSm.prod MeasurableSet.univ)] with p hp
      exact (key i.succ p.1 hp.1 p.2).symm
    refine h3.integrable_of_forall_notMem_eq_zero fun p hp => ?_
    rw [hf0 p.1 fun h => hp ⟨h, mem_univ _⟩, zero_mul]
  have e1 := hint 0
  have e2 := hint 1
  refine ⟨e1, e2, ?_⟩
  have hset : ∀ i : Fin 3, ∀ h : Fld U, ∫ z, f z * molDens γ (pf φ φ' i) h (ps s s' i) z =
      ∫ t, F t * (Real.exp (γ * h (rh U z₀ r q)) * wick γ P (wf φ φ' (rh U z₀ r q) s s' i t) h) ∂m := by
    intro i h
    rw [hm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun z hz => by rw [hf0 z hz, zero_mul]]
    exact setIntegral_congr_fun hSm fun t ht => key i t ht h
  have hle : ∀ᵐ h ∂P, |(∫ z, f z * molDens γ φ h s z) - ∫ z, f z * molDens γ φ' h s' z| =
      |∫ t, F t * (Real.exp (γ * h (rh U z₀ r q)) * wdiff γ P (wf φ φ' (rh U z₀ r q) s s') t h) ∂m| := by
    filter_upwards [(c3 0).prod_left_ae, (c3 1).prod_left_ae] with h a1 a2
    have b1 := hset 1 h
    have b2 := hset 2 h
    change ∫ z, f z * molDens γ φ h s z = _ at b1
    change ∫ z, f z * molDens γ φ' h s' z = _ at b2
    rw [b1, b2]
    congr 1
    refine (integral_sub a1 a2).symm.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
    simp only [wdiff]
    change _ * (_ * wick γ P (wf φ φ' (rh U z₀ r q) s s' 1 t) h) - _ * (_ * wick γ P (wf φ φ' (rh U z₀ r q) s s' 2 t) h) = _
    ring
  rw [integral_congr_ae hle]
  refine c2.trans (le_of_eq ?_)
  unfold brate
  ring

end MoT.S03A1A
