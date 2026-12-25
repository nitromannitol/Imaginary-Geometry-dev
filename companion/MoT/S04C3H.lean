import MoT.S04C3G

/-!
# 4.C3o, part H: moments of order `q` with `b q < 2 d` of the limit measure of a compact set (abstract)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S04C3

open MoT.S03A5 MoT.S03A2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {dens : Ω → ℝ → X → ℝ} {A : Set X} {ν : Measure X} [IsLocallyFiniteMeasure ν] {R : X → ℝ} {b d : ℝ}

/-- The averaged approximants. -/
theorem mass_mom {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ C : ℝ} (hY : LF P Y K s₀ b C) {m : ℝ × X → ℝ} (hmC : ∀ i, 0 ≤ m i ∧ m i ≤ C)
    {q : ℝ} (hq : 1 ≤ q) {B : Set X} {D : ℝ≥0∞} (hD : ∀ s, s₀ ≤ s → ∫⁻ ω, (∫⁻ x in B, wk Y P (s, x) ω ∂ν) ^ q ∂P ≤ D)
    {j : ℕ} (hj : s₀ ≤ 2 ^ j) : ∫⁻ ω, mass Y m P ν (kap j) B ω ^ q ∂P ≤ ENNReal.ofReal |C| ^ q * D := by
  have hP := hY.prob
  have hq0 : 0 ≤ q := by linarith
  have mJ : Measurable fun p : Ω × ℝ => ∫⁻ t in B, wk Y P (p.2, t) p.1 ∂ν := by
    have h1 : Measurable fun p : (Ω × ℝ) × X => wk Y P (p.1.2, p.2) p.1.1 :=
      hY.meas_wk.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact h1.lintegral_prod_right'
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal |C| ^ q * (∫⁻ s, ∫⁻ t in B, wk Y P (s, t) ω ∂ν ∂kap j) ^ q ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0]
        refine ENNReal.rpow_le_rpow ?_ hq0
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun s => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun t => mul_le_mul' (ENNReal.ofReal_le_ofReal ((hmC _).2.trans (le_abs_self C))) le_rfl
    _ ≤ ∫⁻ ω, ENNReal.ofReal |C| ^ q * ∫⁻ s, (∫⁻ t in B, wk Y P (s, t) ω ∂ν) ^ q ∂kap j ∂P :=
        lintegral_mono fun ω => mul_le_mul' le_rfl (jensen (mJ.comp measurable_prodMk_left).aemeasurable hq)
    _ = ENNReal.ofReal |C| ^ q * ∫⁻ s, ∫⁻ ω, (∫⁻ t in B, wk Y P (s, t) ω ∂ν) ^ q ∂P ∂kap j := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top),
          lintegral_lintegral_swap (mJ.pow_const q).aemeasurable]
    _ ≤ ENNReal.ofReal |C| ^ q * ∫⁻ _, D ∂kap j :=
        mul_le_mul' le_rfl (lintegral_mono_ae ((kap_ae j).mono fun s hs => hD s (hj.trans hs)))
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Fatou for the masses of a ball. -/
theorem ball_mom {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ C : ℝ} (hY : LF P Y K s₀ b C) (hKA : K ⊆ A) {m : ℝ × X → ℝ} (hm : Measurable m)
    (hmC : ∀ i, 0 ≤ m i ∧ m i ≤ C)
    (hd : ∀ s ≥ s₀, ∀ t ∈ K, ∀ ω, ENNReal.ofReal (dens ω s t) = ENNReal.ofReal (m (s, t)) * wk Y P (s, t) ω)
    (hdm : ∀ ω t, Measurable fun s => dens ω s t) (hd0 : ∀ ω s t, 0 ≤ dens ω s t) {M : Ω → Measure X} (hM : Lim P dens A ν M)
    {q : ℝ} (hq : 0 < q) {z : X} {r : ℝ} (hsub : Metric.closedBall z r ⊆ K) {D : ℝ≥0∞} {j₀ : ℕ} (hj₀ : ∀ j ≥ j₀, s₀ ≤ 2 ^ j)
    (h : ∀ j ≥ j₀, ∫⁻ ω, mass Y m P ν (kap j) (Metric.ball z r) ω ^ q ∂P ≤ D) : ∫⁻ ω, M ω (Metric.ball z r) ^ q ∂P ≤ D := by
  have hBm : MeasurableSet (Metric.ball z r) := Metric.isOpen_ball.measurableSet
  obtain ⟨seq, h1, h2⟩ := hM
  have hle : ∀ᵐ ω ∂P, M ω (Metric.ball z r) ^ q ≤ liminf (fun j => mass Y m P ν (kap (j + j₀)) (Metric.ball z r) ω ^ q) atTop := by
    filter_upwards [h2] with ω hω
    have h3 := vg_open hω (G := Metric.ball z r) Metric.isOpen_ball
      ((isCompact_closedBall z r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
      (Metric.closure_ball_subset_closedBall.trans (hsub.trans hKA))
    have h4 : liminf (fun j => seq ω j (Metric.ball z r)) atTop = liminf (fun j => seq ω (j + j₀) (Metric.ball z r)) atTop :=
      (liminf_nat_add _ _).symm
    rw [h4] at h3
    have h5 : liminf (fun j => mass Y m P ν (kap (j + j₀)) (Metric.ball z r) ω ^ q) atTop =
        liminf (fun j => mass Y m P ν (kap (j + j₀)) (Metric.ball z r) ω) atTop ^ q := by
      have := (ENNReal.orderIsoRpow q hq).liminf_apply (f := atTop) (u := fun j => mass Y m P ν (kap (j + j₀)) (Metric.ball z r) ω)
      simpa using this.symm
    rw [h5]
    refine ENNReal.rpow_le_rpow (h3.trans (liminf_le_liminf (Eventually.of_forall fun j => ?_))) hq.le
    have e1 := congrArg (fun μ : Measure X => μ (Metric.ball z r)) (h1 ω (j + j₀) _ (Metric.ball_subset_closedBall.trans (hsub.trans hKA)) hBm)
    simp only [Measure.restrict_apply_self, withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_self] at e1
    rw [e1, hY.mass_avd hm]
    refine setLIntegral_mono' hBm fun t ht => ?_
    exact (avg_eq hY hm (fun i => (hmC i).1) hd (hj₀ (j + j₀) (by omega)) (hsub (Metric.ball_subset_closedBall ht)) ω hdm hd0).1
  refine (lintegral_mono_ae hle).trans ((lintegral_liminf_le fun j => (hY.meas_mass hm _ _).pow_const q).trans ?_)
  refine liminf_le_of_le (by isBoundedDefault) fun x hx => ?_
  obtain ⟨j, hj⟩ := hx.exists
  exact hj.trans (h _ (by omega))

/-- **Moments of high order of a compact set.** -/
theorem kit_high (H : Kit P dens A ν R b d) (hdm : ∀ ω t, Measurable fun s => dens ω s t) (hd0 : ∀ ω s t, 0 ≤ dens ω s t)
    {q : ℝ} (hq : 1 ≤ q) (hq' : b * q < 2 * d) {K : Set X} (hKA : K ⊆ A) (hK : IsCompact K) {M : Ω → Measure X} (hM : Lim P dens A ν M)
    (hMm : AEMeasurable M P) : ∫⁻ ω, M ω K ^ q ∂P < ⊤ := by
  have hP := H.prob
  have hq0 : 0 < q := by linarith
  obtain ⟨δ, hδ, hδA⟩ := hK.exists_cthickening_subset_open H.openA hKA
  obtain ⟨Y, m, s₀, C, hY, hm, hmC, hd, -⟩ := H.loc _ hδA hK.cthickening
  obtain ⟨c, hc, hν⟩ := H.vol
  obtain ⟨C', T, hC', -, hmom⟩ := mom_all hY hc hν H.atomless hq hq'
  set ρ := max T (-Real.log δ) with hρ
  set r := Real.exp (-ρ) with hr
  have hrδ : r ≤ δ := by
    rw [hr, ← Real.exp_log hδ, Real.exp_le_exp]
    linarith [le_max_right T (-Real.log δ)]
  set D := ENNReal.ofReal |C| ^ q * (C' * ex (-(expo b d q * ρ))) with hD
  have hD' : D < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) (ENNReal.mul_lt_top hC' (ex_lt _))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ∀ j ≥ j₀, s₀ ≤ 2 ^ j := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt s₀ (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, fun j hj => hn.le.trans (pow_le_pow_right₀ one_le_two hj)⟩
  have ball : ∀ z ∈ K, ∫⁻ ω, M ω (Metric.ball z r) ^ q ∂P ≤ D := fun z hz => by
    have hsub : Metric.closedBall z r ⊆ Metric.cthickening δ K := fun y hy =>
      Metric.mem_cthickening_of_dist_le y z δ _ hz ((Metric.mem_closedBall.1 hy).trans hrδ)
    refine ball_mom hY hδA hm hmC hd hdm hd0 hM hq0 hsub hj₀ fun j hj => mass_mom hY hmC hq (fun s hs => ?_) (hj₀ j hj)
    refine hmom ρ (le_max_left _ _) s hs _ (Metric.ball_subset_closedBall.trans hsub) Metric.isOpen_ball.measurableSet fun x hx y hy => ?_
    have := dist_triangle_right x y z
    linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
  have mB : ∀ z, AEMeasurable (fun ω => M ω (Metric.ball z r)) P := fun z =>
    (Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp_aemeasurable hMm
  obtain ⟨I, hIK, hIc⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z r) fun z _ => Metric.ball_mem_nhds z (Real.exp_pos _)
  calc _ ≤ ∫⁻ ω, (I.card : ℝ≥0∞) ^ (q - 1) * ∑ z ∈ I, M ω (Metric.ball z r) ^ q ∂P := lintegral_mono fun ω =>
        (ENNReal.rpow_le_rpow ((measure_mono hIc).trans (measure_biUnion_finset_le _ _)) hq0.le).trans
          (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hq)
    _ = (I.card : ℝ≥0∞) ^ (q - 1) * ∑ z ∈ I, ∫⁻ ω, M ω (Metric.ball z r) ^ q ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)),
          lintegral_finsetSum' _ fun z _ => (mB z).pow_const q]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _))
        (ENNReal.sum_lt_top.2 fun z hz => (ball z (hIK z hz)).trans_lt hD')

end MoT.S04C3
