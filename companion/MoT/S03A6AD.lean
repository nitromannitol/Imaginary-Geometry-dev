import MoT.S03A6AC
import MoT.S03A2G

/-!
# 3.A6a, part D: the domain has no real points (conclusion)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A6A

open MoT.Anc MoT.S03A5 MoT.S03A1B MoT.S03F1 MoT.S03A1A MoT.S03A2 MoT.S03S2

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

theorem small_ball {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) (h1 : 1 ≤ Var[X; P]) (δ : ℝ) :
    P {ω | |X ω| ≤ δ} ≤ ENNReal.ofReal (2 * δ) := by
  have e : {ω | |X ω| ≤ δ} = X ⁻¹' Icc (-δ) δ := by
    ext ω; show |X ω| ≤ δ ↔ -δ ≤ X ω ∧ X ω ≤ δ; exact abs_le
  have hv : Var[X; P].toNNReal ≠ 0 := by
    intro h; rw [Real.toNNReal_eq_zero] at h; linarith
  rw [e, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc, hX.map_eq_gaussianReal, h0, gaussianReal_apply _ hv]
  calc _ ≤ ∫⁻ _ in Icc (-δ) δ, 1 := by
        refine lintegral_mono fun x => ?_
        unfold gaussianPDF
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal, Real.coe_toNNReal _ (by linarith)]
        have h2 : 1 ≤ √(2 * π * Var[X; P]) := Real.one_le_sqrt.2 (by nlinarith [Real.pi_gt_three])
        refine (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ h2)).trans (Real.exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by linarith)
    _ = _ := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring

/-- Centered Gaussian variables of variance at least one do not tend to `0`. -/
theorem not_tendsto (hX : ∀ n, HasGaussianLaw (X n) P) (h0 : ∀ n, ∫ ω, X n ω ∂P = 0) {N₀ : ℕ} (h1 : ∀ n ≥ N₀, 1 ≤ Var[X n; P]) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  rw [ae_iff]
  simp only [not_not]
  have k : Tendsto (fun δ : ℝ => ENNReal.ofReal (2 * δ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => ENNReal.ofReal (2 * δ)) (𝓝 0) (𝓝 (ENNReal.ofReal (2 * 0))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto k ?_) zero_le
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hsub : {ω | Tendsto (fun n => X n ω) atTop (𝓝 0)} ⊆ ⋃ N : ℕ, ⋂ n ≥ N, {ω | |X n ω| ≤ δ} := fun ω hω => by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hω δ hδ)
      refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ?_⟩
      have := hN n hn
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    have hmono : Monotone fun N : ℕ => ⋂ n ≥ N, {ω | |X n ω| ≤ δ} := fun N N' h =>
      biInter_subset_biInter_left fun n hn => le_trans h hn
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun N => (measure_mono (biInter_subset_of_mem (show max N N₀ ≥ N from le_max_left _ _))).trans ?_
    exact small_ball (hX _) (h0 _) (h1 _ (le_max_right _ _)) δ

/-- Summable variances. -/
theorem tendsto_of_var (hX : ∀ n, HasGaussianLaw (X n) P) (h0 : ∀ n, ∫ ω, X n ω ∂P = 0) (h1 : ∀ n, Var[X n; P] ≤ 4 * (1 / 2) ^ n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have m : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (X n ω ^ 2)) P := fun n => ((hX n).aemeasurable.pow_const 2).ennreal_ofReal
  have b : ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * (1 / 2) ^ n) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hX n).memLp_two.integrable_sq (ae_of_all _ fun ω => sq_nonneg _),
      ← variance_of_integral_eq_zero (hX n).aemeasurable (h0 n)]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  have fin : ∫⁻ ω, ∑' n, ENNReal.ofReal (X n ω ^ 2) ∂P ≠ ⊤ := by
    rw [lintegral_tsum m]
    refine ((ENNReal.tsum_le_tsum b).trans_lt ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum m) fin] with ω hω
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  have h4 : Tendsto (fun n => X n ω ^ 2) atTop (𝓝 0) := by
    refine h3.congr fun n => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
  rw [Real.sqrt_zero] at h5
  refine squeeze_zero_norm (fun n => le_of_eq ?_) h5
  rw [Function.comp, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

end

/-- The difference of the averages above and below `x`. -/
def dif (W : Window) (x L s : ℝ) (h : Fld W) : ℝ := h (avT W (up x s) (s + L)) - h (avT W (dn x s) (s + L))

variable {U : Window} {g : ℂ → ℂ → ℝ} {μ : Measure (Fld U)}

theorem dif_supp {W : Window} {x L s : ℝ} (hL : 0 ≤ L) (hW : Metric.closedBall (x : ℂ) (2 * Real.exp (-s)) ⊆ points W) :
    Metric.closedBall (up x s) (Real.exp (-(s + L))) ⊆ points W ∧ Metric.closedBall (dn x s) (Real.exp (-(s + L))) ⊆ points W := by
  constructor <;> intro z hz <;> refine hW ?_ <;> rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  · exact up_near (S := s + L) (by linarith) (Or.inl hz)
  · exact up_near (S := s + L) (by linarith) (Or.inr hz)

theorem dif_restrict {B : Window} (hBU : B ≤ U) {x L s : ℝ} (hL : 0 ≤ L) (hB : Metric.closedBall (x : ℂ) (2 * Real.exp (-s)) ⊆ points B)
    (h : Fld U) : dif B x L s (restrictField B h) = dif U x L s h := by
  obtain ⟨h1, h2⟩ := dif_supp hL hB
  have k : ∀ t, Metric.closedBall t (Real.exp (-(s + L))) ⊆ points B → restrictField B h (avT B t (s + L)) = h (avT U t (s + L)) := fun t ht => by
    rw [Lib.N2_3R.restrictField_apply hBU, (avT_spec ht).1]; rfl
  unfold dif
  rw [k _ h1, k _ h2]

theorem small_scale {W : Window} {x : ℝ} (hx : (x : ℂ) ∈ points W) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁ : ℝ, ∀ s ≥ s₁, 2 * Real.exp (-s) ≤ ε ∧ Metric.closedBall (x : ℂ) (2 * Real.exp (-s)) ⊆ points W := by
  obtain ⟨δ, hδ, hW⟩ := Metric.isOpen_iff.1 (isOpen_points W) x hx
  obtain ⟨s₁, h1⟩ := eventually_atTop.1 (exp_neg_lt (lt_min hδ hε))
  exact ⟨s₁, fun s hs => ⟨((h1 s hs).trans_le (min_le_right _ _)).le,
    (Metric.closedBall_subset_ball ((h1 s hs).trans_le (min_le_left _ _))).trans hW⟩⟩

/-- A continuous function does not matter. -/
theorem dif_add {B : Window} {x L : ℝ} (hL : 0 ≤ L) (hx : (x : ℂ) ∈ points B) {u : ℂ → ℝ} (hu : ContinuousOn u (points B)) {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (h : Fld B) : Tendsto (fun n => dif B x L (s n) (h + regular B u) - dif B x L (s n) h) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (hu.continuousAt ((isOpen_points B).mem_nhds hx)) (ε / 4) (by positivity)
  obtain ⟨s₁, h1⟩ := small_scale hx (half_pos hδ)
  filter_upwards [hs.eventually_ge_atTop s₁] with n hn
  obtain ⟨a1, a2⟩ := h1 _ hn
  obtain ⟨b1, b2⟩ := dif_supp hL a2
  have k : ∀ t, Metric.closedBall t (Real.exp (-(s n + L))) ⊆ points B →
      (∀ z ∈ Metric.closedBall t (Real.exp (-(s n + L))), ‖z - x‖ ≤ 2 * Real.exp (-s n)) → |regular B u (avT B t (s n + L)) - u x| ≤ ε / 4 := fun t ht hn' => by
    obtain ⟨c1, c2, c3, c4⟩ := avT_spec ht
    rw [reg_apply hu, c1]
    refine mean_near c3.continuous c4 (fun w => mul_nonneg (by positivity) (dns_bulk.nonneg _)) ?_ hu (c2.trans ht) fun w hw => ?_
    · have := S03A1B.integral_atScale bulkBump t (s n + L) fun _ => 1
      simpa [dns_bulk.mass] using this
    · have := hn' w (c2 hw)
      exact (hc (by rw [dist_eq_norm]; linarith)).le
  have k1 := abs_le.1 (k _ b1 fun z hz => up_near (S := s n + L) (by linarith) (Or.inl (by simpa [dist_eq_norm] using hz)))
  have k2 := abs_le.1 (k _ b2 fun z hz => up_near (S := s n + L) (by linarith) (Or.inr (by simpa [dist_eq_norm] using hz)))
  have e : dif B x L (s n) (h + regular B u) - dif B x L (s n) h = regular B u (avT B (up x (s n)) (s n + L)) - regular B u (avT B (dn x (s n)) (s n + L)) := by
    unfold dif
    show (h _ + regular B u _) - (h _ + regular B u _) - _ = _
    ring
  rw [e, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- **The domain has no real points.** -/
theorem no_real (hg : Cts U g) (hμ : IsGauss U (lk 1 g) μ id) (hl : LocGFF U μ) (x : ℝ) : (x : ℂ) ∉ points U := by
  intro hx
  obtain ⟨z, r, hz, hc, hd⟩ := hl
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
  have hBU : ballW (z i) (r i) ≤ U := Metric.ball_subset_closedBall.trans (hz i)
  have hxB : (x : ℂ) ∈ points (ballW (z i) (r i)) := hi
  have hP := hμ.prob
  obtain ⟨L, hL, hD⟩ := bulk_diff
  obtain ⟨s₁, hs₁⟩ := small_scale hxB one_pos
  have ex : ∀ k : ℕ, ∃ s : ℝ, s₁ ≤ s ∧ (k : ℝ) ≤ s ∧ Var[dif U x L s; μ] ≤ 4 * (1 / 2) ^ k := fun k => by
    obtain ⟨s₀, h1⟩ := edge_diff hg hx hL (e := (1 / 2) ^ k) (by positivity)
    refine ⟨max s₀ (max s₁ k), (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _), ?_⟩
    set s := max s₀ (max s₁ k)
    obtain ⟨b1, b2⟩ := dif_supp hL ((hs₁ s ((le_max_left _ _).trans (le_max_right _ _))).2.trans hBU)
    have h2 := h1 s (le_max_left _ _)
    rw [show Var[dif U x L s; μ] = _ from (diff_gauss hg hμ (avT U (up x s) (s + L)) (avT U (dn x s) (s + L))).2.2,
      (avT_spec b1).1, (avT_spec b2).1]
    exact h2
  choose s c1 c2 c3 using ex
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono c2 tendsto_natCast_atTop_atTop
  have T : ∀ᵐ h ∂μ, Tendsto (fun k => dif U x L (s k) h) atTop (𝓝 0) :=
    tendsto_of_var (fun k => (diff_gauss hg hμ _ _).1) (fun k => (diff_gauss hg hμ _ _).2.1) c3
  have N : ∀ᵐ h ∂μ.map (restrictField (ballW (z i) (r i))), ¬ Tendsto (fun k => dif (ballW (z i) (r i)) x L (s k) h) atTop (𝓝 0) := by
    have : LocallyCompactSpace (points (ballW (z i) (r i))) := (ballW (z i) (r i)).isOpen.locallyCompactSpace
    refine dom_event (A := points (ballW (z i) (r i))) (E := id)
      (Good := fun h => ¬ Tendsto (fun k => dif (ballW (z i) (r i)) x L (s k) h) atTop (𝓝 0)) (ballW (z i) (r i)).isOpen.measurableSet
      subset_rfl subset_closure measurable_id (fun h u hu hh ht => hh ?_) (fun Ω _ P Z hZ => ?_) (domGFF_iff.1 (hd i))
    · have := ht.sub (dif_add hL hxB hu hs h)
      simpa using this
    · have G : IsGauss (ballW (z i) (r i)) (zbK (z i) (r i)) P Z := zb_gauss (gff_iff_zb.1 hZ).2
      have eK : zbK (z i) (r i) = lk 0 fun a b => -zbg (z i) (r i) a b := by
        funext a b; rw [zbK_eq]; unfold lk; ring
      rw [eK] at G
      have hg0 : Cts (ballW (z i) (r i)) fun a b => -zbg (z i) (r i) a b := (split_zb (z i) (r i)).gc
      obtain ⟨s₀, h1⟩ := hD _ _ hg0 x hxB
      obtain ⟨N₀, hN⟩ := eventually_atTop.1 (hs.eventually_ge_atTop s₀)
      refine not_tendsto (X := fun k ω => dif (ballW (z i) (r i)) x L (s k) (Z ω)) (fun k => (diff_gauss hg0 G _ _).1)
        (fun k => (diff_gauss hg0 G _ _).2.1) (N₀ := N₀) fun k hk => ?_
      obtain ⟨b1, b2⟩ := dif_supp hL (hs₁ _ (c1 k)).2
      have h2 := h1 (s k) (hN k hk)
      rw [show Var[fun ω => dif (ballW (z i) (r i)) x L (s k) (Z ω); P] = _ from
        (diff_gauss hg0 G (avT _ (up x (s k)) (s k + L)) (avT _ (dn x (s k)) (s k + L))).2.2, (avT_spec b1).1, (avT_spec b2).1]
      exact h2
  have N' := ae_of_ae_map (Lib.N2_3R.measurable_restrictField hBU).aemeasurable N
  obtain ⟨h, h1, h2⟩ := (T.and N').exists
  refine h2 (h1.congr fun k => ?_)
  exact (dif_restrict hBU hL (hs₁ _ (c1 k)).2 h).symm

end MoT.S03A6A
