import IGBlueprint.Lib.N78_MyjBnd
import IGBlueprint.Lib.N78_MyjVal
import IGBlueprint.Lib.N78_MubFlw
import IGBlueprint.Lib.N18_1FinDisc
import IGBlueprint.Lib.N42_1FinWalkP
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.ChartChoice
import InteractingSLE.Spec.Sec7.LocalExtKJoint

/-!
# Node 78.1, `FlowWallStep`: `flowMean` along a simple curve has the heights of the word on the real line off the curve

Without a run `flowMean` is `Word.mean`. With a run the means at the times before the closing are harmonic and bounded, uniformly in time
(`mean_bound`), on a half ball at the real point, and have the height of the word on its diameter (`N78_MyjVal.stage_wall`). So the maximum principle
in the half ball gives an estimate which does not depend on the time (`stage_near`), and this one passes to the limit at the closing time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myj

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Kmv
open InteractingSLE
open QuantumZipper (H fwdHull fwdMap logDerivFwd)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N18_1Fin (toClose)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open IGBlueprint.Lib.N4_5K (offTr)

variable {k : ℝ} {w : Word} {a : Stage} {c : Curve}

/-- The heights do not change on an interval without a mark. -/
theorem heights_const (k : ℝ) (w : Word) {x δ : ℝ} (hδ : ∀ y ∈ ball x δ, y ∉ w.marks) {y : ℝ} (hy : y ∈ ball x δ) :
    w.heights k y = w.heights k x := by
  have hx : x ∈ ball x δ := mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 hy))
  have key : ∀ m ∈ w.marks, (y < m ↔ x < m) := fun m hm => by
    have hc := (convex_ball x δ).ordConnected
    constructor
    · intro h; by_contra h'
      exact hδ m (hc.out hy hx ⟨h.le, not_lt.1 h'⟩) hm
    · intro h; by_contra h'
      exact hδ m (hc.out hx hy ⟨h.le, not_lt.1 h'⟩) hm
  have h0 := key 0 (Or.inl rfl)
  have hL : ∀ i, (y < w.xL i ↔ x < w.xL i) := fun i => key _ (Or.inr (Or.inl ⟨i, rfl⟩))
  have hR : ∀ i, (w.xR i ≤ y ↔ w.xR i ≤ x) := fun i => by
    have := key _ (Or.inr (Or.inr ⟨i, rfl⟩))
    rw [← not_lt, ← not_lt, this]
  unfold Word.heights forceBoundaryData
  simp only [h0, hL, hR]

/-- **The means are bounded near a free real point, uniformly in time.** -/
theorem mean_bound (k : ℝ) (w : Word) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : Stage), Facts w a → ∀ (t : ℝ≥0) (x ρ : ℝ), 0 < ρ →
    Disjoint (ball (x : ℂ) ρ) (fwdHull (drv a) t) → ∀ z ∈ ball (x : ℂ) (ρ / 4) ∩ H, |N4_5W.stageMean k w a t z| ≤ M := by
  obtain ⟨C, hC, hlog⟩ := log_bound
  refine ⟨|LocalExt.bheBound k w.ρL w.ρR| + |QuantumZipper.chiC k| * C, by positivity, fun a hF t x ρ hρ hd z hz => ?_⟩
  have hW : Continuous (drv a) := cont_drv hF
  have hW0 : drv a 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact hF.zero
  have h1 := hlog _ hW hW0 t t.coe_nonneg x ρ hρ hd z hz
  have hzK : z ∈ H \ fwdHull (drv a) t := ⟨hz.2, fun h => Set.disjoint_left.1 hd (ball_subset_ball (by linarith) hz.1) h⟩
  have hm : fwdMap (drv a) t z ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.coe_nonneg hzK
  have hu := N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () t
  have h2 : |N2_2Integrand.uExt k w (fun _ : Unit => a) () t (fwdMap (drv a) t z)| ≤ |LocalExt.bheBound k w.ρL w.ρR| := by
    rw [Impl.eqOn_of_isBoundedHarmonicExtension (((Set.finite_range _).union (Set.finite_range _)).insert 0)
      (LocalExt.isBoundedHarmonicExtension_bheAt k w.ρL w.ρR _ _) hu hm]
    exact (LocalExt.abs_bheAt_le _ _ _ _ _ hm).trans (le_abs_self _)
  show |N2_2Integrand.uExt k w (fun _ : Unit => a) () t (fwdMap (drv a) t z) - QuantumZipper.chiC k * (logDerivFwd (drv a) t z).im| ≤ _
  refine (abs_sub _ _).trans (add_le_add h2 ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- **The means are near the height, uniformly in time.** -/
theorem stage_near (k : ℝ) (w : Word) {x δ : ℝ} (hδ : 0 < δ) (hm : ∀ y ∈ ball x δ, y ∉ w.marks) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < δ / 4 ∧ ∀ (a : Stage) (c : Curve), Facts w a → IsRunOf w c a → ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      Disjoint (ball (x : ℂ) δ) (fwdHull (drv a) t) → ∀ z ∈ closedBall (x : ℂ) r ∩ H, |N4_5W.stageMean k w a t z - w.heights k x| ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := mean_bound k w
  set B : ℝ := M + |w.heights k x| + 1 with hB
  have hB0 : 0 < B := by positivity
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨r, hr0, hr, hsm⟩ := N18_1Fin.half_disc_small (x := x) hδ4 (div_pos hε hB0)
  refine ⟨r, hr0, hr, fun a c hF h t ht hd z hz => ?_⟩
  have hW : Continuous (drv a) := cont_drv hF
  have hharm := Sec7.SideHeight.harmonicOnNhd_couplingMean (κ := k) hW t.coe_nonneg (N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () t).1
  have hzb : z ∈ ball (x : ℂ) (δ / 4) ∩ H := ⟨closedBall_subset_ball hr hz.1, hz.2⟩
  have half : ∀ s : ℝ, |s| = 1 → s * (N4_5W.stageMean k w a t z - w.heights k x) ≤ ε := fun s hs => by
    have h1 := N18_1Fin.half_disc (x := x) hδ4 (u := fun ζ => (s / B) • (N4_5W.stageMean k w a t ζ - w.heights k x)) ?_ ?_ ?_ hzb
    · have h2 := h1.trans (hsm z hz)
      rw [smul_eq_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hB0] at h2
      exact h2
    · intro ζ hζ
      have h2 := hharm ζ ⟨hζ.2, fun hh => Set.disjoint_left.1 hd (ball_subset_ball (by linarith) hζ.1) hh⟩
      exact (h2.sub (InnerProductSpace.harmonicAt_const _)).const_smul
    · intro ζ hζ
      have h2 := hM a hF t x δ hδ hd ζ hζ
      have h3 : |N4_5W.stageMean k w a t ζ - w.heights k x| ≤ B := (abs_sub _ _).trans (by rw [hB]; linarith)
      refine (le_abs_self _).trans ?_
      rw [smul_eq_mul, abs_mul, abs_div, hs, abs_of_pos hB0, one_div, inv_mul_le_iff₀ hB0, mul_one]
      exact h3
    · intro y hy η hη
      have hyb : y ∈ ball x δ := by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hyd : Disjoint (ball (y : ℂ) (δ / 2)) (fwdHull (drv a) t) := by
        refine hd.mono_left (ball_subset_ball' ?_)
        rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re]
        have : dist y x < δ / 4 := by rw [← mem_ball, Real.ball_eq_Ioo]; exact hy
        linarith
      have h2 := stage_wall (k := k) hF h ht (hm y hyb) (by positivity) hyd
      rw [heights_const k w hm hyb] at h2
      have h3 := ((h2.sub_const (w.heights k x)).const_smul (s / B))
      rw [sub_self, smul_zero] at h3
      exact h3.eventually (eventually_le_nhds hη)
  rw [abs_le]
  have h1 := half 1 (by simp)
  have h2 := half (-1) (by simp)
  constructor <;> linarith

/-- **`flowMean` along a simple curve has the heights of the word on the real line off the curve.** -/
theorem flow_wall (k : ℝ) (w : Word) (hs : c.Simple) {x : ℝ} (hx : (x : ℂ) ∉ c.finiteTrace) (hb : x ∉ w.marks) :
    Tendsto (flowMean k w c) (𝓝[H] (x : ℂ)) (𝓝 (w.heights k x)) := by
  by_cases he : ∃ a, IsRunOf w c a
  swap
  · refine ((N37_3.mean_spec k w).2.2 x hb).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold flowMean
    rw [ite_eq_left hz, dite_eq_right he]
  obtain ⟨a, h⟩ := he
  have hF := N78_Mub.facts_of_run h hs
  have hl := N78_Mub.life_pos h hs
  have hL := N78_Mub.lims_of_run (k := k) h hs
  obtain rfl : a.path = c := h.2.2.2
  -- a ball at the point without marks and off the curve
  have hfin : (w.marks : Set ℝ).Finite := ((Set.finite_range _).union (Set.finite_range _)).insert 0
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl x hb
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.1 (ChartChoice.isClosed_finiteTrace a.path).isOpen_compl (x : ℂ) hx
  set δ := min δ₁ δ₂ with hδd
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hm : ∀ y ∈ ball x δ, y ∉ w.marks := fun y hy => h1 (ball_subset_ball (min_le_left _ _) hy)
  have hoff : ball (x : ℂ) δ ∩ H ⊆ H \ a.path.finiteTrace := fun z hz => ⟨hz.2, h2 (ball_subset_ball (min_le_right _ _) hz.1)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr0, hr, hnear⟩ := stage_near k w hδ hm (half_pos hε)
  filter_upwards [inter_mem_nhdsWithin H (closedBall_mem_nhds (x : ℂ) hr0)] with z hz
  have hzN : z ∈ ball (x : ℂ) δ ∩ H := ⟨closedBall_subset_ball (by linarith) hz.2, hz.1⟩
  have hne : (toClose a z).NeBot := close_neBot hF hl hz.1
  have hlim := N78_Mvc.lim_flow hF h hl hL (z := z) (hoff hzN)
  have hle : |flowMean k w a.path z - w.heights k x| ≤ ε / 2 := by
    refine le_of_tendsto ((hlim.sub_const _).abs) ?_
    filter_upwards [N18_1Fin.eventually_lt_close (a := a) z] with t ht
    refine hnear a a.path hF h t (ht.trans_le (min_le_left _ _)) ?_ z ⟨hz.2, hz.1⟩
    have hd := N4_5CompactMeanLimit.disjoint_hull hF.gen (convex_ball_inter_H (x : ℂ) δ).isPreconnected hoff hzN ht
    exact Set.disjoint_left.2 fun ζ hζ hK => Set.disjoint_left.1 hd ⟨hζ, hK.1⟩ hK
  rw [Real.dist_eq]
  linarith

end IGBlueprint.Lib.N78_Myj
