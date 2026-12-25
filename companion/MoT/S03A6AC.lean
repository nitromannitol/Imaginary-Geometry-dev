import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import MoT.S03A6AW
import MoT.S03A1BG
import MoT.S03A6AA

/-!
# 3.A6a, part C: the domain has no real points

The covariance `-log|z-w| - log|z-w̄| + g` on `U` and a law which is locally a GFF plus a continuous function exclude each other near a real
point `x ∈ U`: there the field would be symmetric up to a continuous function. In numbers: the difference `D_s` of the averages over two small
disks around `x ± i e^{-s}` of radius `e^{-s-L}` has variance tending to `0` for the first (`edge_diff`), and at least `1` for the zero boundary
field (`zb_diff`); continuous functions do not matter.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A6A

open MoT.Anc MoT.S03A5 MoT.S03A1B MoT.S03F1 MoT.S03A1A

variable {U : Window} {g : ℂ → ℂ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}

/-- The average over the disk around `t` of radius `e^{-S}`. -/
def avT (U : Window) (t : ℂ) (S : ℝ) : Test U := asTest U (atScale bulkBump t S)

theorem avT_spec {t : ℂ} {S : ℝ} (hU : Metric.closedBall t (Real.exp (-S)) ⊆ points U) :
    (avT U t S : ℂ → ℝ) = atScale bulkBump t S ∧ tsupport (atScale bulkBump t S) ⊆ Metric.closedBall t (Real.exp (-S)) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale bulkBump t S) ∧ HasCompactSupport (atScale bulkBump t S) := by
  have h1 : tsupport (atScale bulkBump t S) ⊆ Metric.closedBall t (Real.exp (-S)) := closure_minimal (fun w hw => by
    rw [atScale_eq] at hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact bulk_near fun h0 => hw (by simp only [h0, mul_zero])) Metric.isClosed_closedBall
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale bulkBump t S) := by
    rw [atScale_eq]
    exact contDiff_const.mul (isMoll_bulkBump.smooth.comp ((contDiff_id.sub contDiff_const).const_smul (Real.exp S)))
  have h3 : HasCompactSupport (atScale bulkBump t S) := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h1
  exact ⟨asTest_co h2 h3 (h1.trans hU), h1, h2, h3⟩

/-- The difference of two averages is Gaussian; its variance. -/
theorem diff_gauss {σ : ℝ} (hg : Cts U g) (H : IsGauss U (lk σ g) P h) (φ ψ : Test U) :
    HasGaussianLaw (fun ω => h ω φ - h ω ψ) P ∧ ∫ ω, (h ω φ - h ω ψ) ∂P = 0 ∧
      Var[fun ω => h ω φ - h ω ψ; P] = (pair (lk σ (sy U g)) φ φ - pair (lk σ (sy U g)) φ ψ) +
        (pair (lk σ (sy U g)) ψ ψ - pair (lk σ (sy U g)) ψ φ) := by
  have hP := H.prob
  have G := gauss_Yp (lam := 1) hg H
  have e : ∀ φ : Test U, Yp 1 h φ = fun ω => h ω φ := fun φ => funext fun ω => one_mul _
  have c : ∀ φ ψ : Test U, cov[fun ω => h ω φ, fun ω => h ω ψ; P] = pair (lk σ (sy U g)) φ ψ := fun φ ψ => by
    have := covK_Yp (lam := 1) hg H φ ψ
    unfold covK at this
    rw [e, e] at this
    rw [this]; ring
  have m : ∀ φ : Test U, ∫ ω, h ω φ ∂P = 0 := fun φ => by have := cent_Yp (lam := 1) hg H φ; rwa [e] at this
  have L : ∀ φ : Test U, MemLp (fun ω => h ω φ) 2 P := fun φ => by have := (G.hasGaussianLaw_eval φ).memLp_two; rwa [e] at this
  refine ⟨?_, ?_, ?_⟩
  · have := G.hasGaussianLaw_eval (φ - ψ)
    rw [e] at this
    simpa only [map_sub] using this
  · rw [integral_sub ((L φ).integrable one_le_two) ((L ψ).integrable one_le_two), m, m, sub_zero]
  · have := variance_sub (L φ) (L ψ)
    rw [show (fun ω => h ω φ - h ω ψ) = (fun ω => h ω φ) - fun ω => h ω ψ from rfl, this, ← covariance_self (L φ).aemeasurable,
      ← covariance_self (L ψ).aemeasurable, c, c, c, ← c ψ φ, covariance_comm, c]
    ring

/-- Continuity of the rest of the kernel. -/
theorem sy_near (hg : Cts U g) {x : ℂ} (hx : x ∈ points U) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ z w, ‖z - x‖ ≤ δ → ‖w - x‖ ≤ δ → |sy U g z w - sy U g x x| ≤ e := by
  have h1 : ContinuousAt (fun p : ℂ × ℂ => (g p.1 p.2 + g p.2 p.1) / 2) (x, x) :=
    (cts_symm hg).continuousAt (((isOpen_points U).prod (isOpen_points U)).mem_nhds ⟨hx, hx⟩)
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 e he
  obtain ⟨δ', hδ', h3⟩ := Metric.isOpen_iff.1 (isOpen_points U) x hx
  refine ⟨min δ δ' / 2, by positivity, fun z w hz hw => ?_⟩
  have m1 := min_le_left δ δ'
  have m2 := min_le_right δ δ'
  have m3 : 0 < min δ δ' := lt_min hδ hδ'
  have hzU : z ∈ points U := h3 (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have hwU : w ∈ points U := h3 (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have h4 := h2 (x := (z, w)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt (by linarith) (by linarith))
  classical
  unfold sy
  rw [ite_eq_left ⟨hzU, hwU⟩, ite_eq_left ⟨hx, hx⟩]
  exact h4.le

/-- The two centres. -/
def up (x s : ℝ) : ℂ := x + Real.exp (-s) • Complex.I
def dn (x s : ℝ) : ℂ := x + Real.exp (-s) • (-Complex.I)

theorem up_near {x s S : ℝ} (hS : s ≤ S) {z : ℂ} (hz : ‖z - up x s‖ ≤ Real.exp (-S) ∨ ‖z - dn x s‖ ≤ Real.exp (-S)) :
    ‖z - x‖ ≤ 2 * Real.exp (-s) := by
  have h1 : Real.exp (-S) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  have h2 : ∀ y : ℂ, ‖y‖ = 1 → ‖z - (x + Real.exp (-s) • y)‖ ≤ Real.exp (-S) → ‖z - x‖ ≤ 2 * Real.exp (-s) := fun y hy h => by
    calc ‖z - x‖ = ‖(z - (x + Real.exp (-s) • y)) + Real.exp (-s) • y‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul, hy, Real.norm_of_nonneg (Real.exp_pos _).le]; linarith
  rcases hz with h | h
  · exact h2 _ Complex.norm_I h
  · exact h2 _ (by rw [norm_neg, Complex.norm_I]) h

theorem at_near {y z : ℂ} {L : ℝ} (hz : atScale bulkBump y L z ≠ 0) : ‖z - y‖ ≤ Real.exp (-L) := by
  rw [atScale_eq] at hz
  exact bulk_near (right_ne_zero_of_mul hz)

/-- The profile around `y`, `‖y‖ = 1`. -/
theorem prof_at {y : ℂ} (hy : ‖y‖ = 1) {L : ℝ} (hL : 0 ≤ L) : Dns (atScale bulkBump y L) := by
  refine ⟨?_, fun z => mul_nonneg (by positivity) (dns_bulk.nonneg _), ?_, fun z hz => ?_⟩
  · unfold atScale; exact continuous_const.mul (dns_bulk.cont.comp (by fun_prop))
  · have := S03A1B.integral_atScale bulkBump y L fun _ => 1
    simpa [dns_bulk.mass] using this
  · have h1 := at_near hz
    have h2 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := norm_add_le (z - y) y
    rw [sub_add_cancel, hy] at this; linarith

theorem atScale_at (y : ℂ) (L x s : ℝ) : atScale (atScale bulkBump y L) x s = atScale bulkBump (x + Real.exp (-s) • y) (s + L) := by
  funext w
  simp only [atScale_eq]
  have e : Real.exp (s + L) • (w - (x + Real.exp (-s) • y)) = Real.exp L • (Real.exp s • (w - x) - y) := by
    have e1 : Real.exp (s + L) = Real.exp L * Real.exp s := by rw [← Real.exp_add, add_comm]
    have e2 : Real.exp (-s) • y = (Real.exp s)⁻¹ • y := by rw [Real.exp_neg]
    rw [e1, mul_smul, ← sub_sub, smul_sub (Real.exp s), e2, smul_inv_smul₀ (Real.exp_pos s).ne']
  rw [e, Real.exp_add]; ring

theorem bulk_star (z : ℂ) : bulkBump (star z) = bulkBump z := by
  unfold bulkBump radialMollifier
  simp only [norm_mul, norm_star]

theorem atScale_star (y : ℂ) (L : ℝ) (z : ℂ) : atScale bulkBump y L (star z) = atScale bulkBump (star y) L z := by
  simp only [atScale_eq]
  rw [← bulk_star, star_smul, star_trivial, star_sub, star_star]

/-- **The edge kernel**: the variance of the difference is small. -/
theorem edge_diff (hg : Cts U g) {x : ℝ} (hx : (x : ℂ) ∈ points U) {L : ℝ} (hL : 0 ≤ L) {e : ℝ} (he : 0 < e) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, let K := pair (lk 1 (sy U g)); let a := atScale bulkBump (up x s) (s + L); let b := atScale bulkBump (dn x s) (s + L)
      (K a a - K a b) + (K b b - K b a) ≤ 4 * e := by
  obtain ⟨δ, hδ, h1⟩ := sy_near hg hx he
  refine ⟨Real.log (2 / δ), fun s hs => ?_⟩
  have h2 : 2 * Real.exp (-s) ≤ δ := by
    rw [ge_iff_le, Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hδ] at hs
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos s)]; linarith
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  have hI' : ‖-Complex.I‖ = 1 := by rw [norm_neg, hI]
  have sI : star Complex.I = -Complex.I := Complex.conj_I
  have sI' : star (-Complex.I) = Complex.I := by rw [star_neg, sI, neg_neg]
  have E : ∀ y y' : ℂ, ‖y‖ = 1 → ‖y'‖ = 1 → |pair (lk 1 (sy U g)) (atScale (atScale bulkBump y L) x s) (atScale (atScale bulkBump y' L) x s) -
      (2 * s - Lam (atScale bulkBump y L) (atScale bulkBump y' L) 0 - Lam (atScale bulkBump y L) (atScale bulkBump (star y') L) 0 +
        sy U g x x)| ≤ e := fun y y' hy hy' => by
    have N : ∀ y : ℂ, ‖y‖ = 1 → ∀ z, atScale bulkBump y L z ≠ 0 → ‖(x : ℂ) + Real.exp (-s) • z - x‖ ≤ δ := fun y hy z hz => by
      have a1 := at_near hz
      have a2 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have := norm_add_le (z - y) y
      rw [sub_add_cancel, hy] at this
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.exp_pos (-s)]
    have := pair_prof (σ := 1) (prof_at hy hL) (prof_at hy' hL) (measurable_sy hg) (t := (x : ℂ)) (u := (x : ℂ))
      (Or.inr (Complex.conj_ofReal x)) (s := s) (c := sy U g x x) (e := e) fun z w hz hw => h1 _ _ (N y hy z hz) (N y' hy' w hw)
    simp only [atScale_star] at this
    rw [sub_self, smul_zero, one_mul] at this
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact this
  have k1 := abs_le.1 (E _ _ hI hI)
  have k2 := abs_le.1 (E _ _ hI hI')
  have k3 := abs_le.1 (E _ _ hI' hI')
  have k4 := abs_le.1 (E _ _ hI' hI)
  simp only [atScale_at, sI, sI'] at k1 k2 k3 k4
  show (_ - _) + (_ - _) ≤ _
  unfold up dn
  linarith [k1.2, k2.1, k3.2, k4.1]

/-- **The zero boundary kernel**: the variance of the difference is at least one. -/
theorem bulk_diff : ∃ L : ℝ, 0 ≤ L ∧ ∀ (U : Window) (g : ℂ → ℂ → ℝ), Cts U g → ∀ x : ℝ, (x : ℂ) ∈ points U →
    ∃ s₀ : ℝ, ∀ s ≥ s₀, let K := pair (lk 0 (sy U g)); let a := atScale bulkBump (up x s) (s + L); let b := atScale bulkBump (dn x s) (s + L)
      1 ≤ (K a a - K a b) + (K b b - K b a) := by
  obtain ⟨B, hB, pφ⟩ := dns_bulk.prof
  refine ⟨2 * B + 84, by positivity, fun U g hg x hx => ?_⟩
  set L := 2 * B + 84 with hL
  obtain ⟨δ, hδ, h1⟩ := sy_near hg hx one_pos
  refine ⟨Real.log (2 / δ), fun s hs => ?_⟩
  have h2 : 2 * Real.exp (-s) ≤ δ := by
    rw [ge_iff_le, Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hδ] at hs
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos s)]; linarith
  have hS : s ≤ s + L := by linarith
  have near : ∀ y z, y = up x s ∨ y = dn x s → bulkBump (Real.exp (s + L) • (z - y)) ≠ 0 → ‖z - x‖ ≤ δ := fun y z hy hz =>
    (up_near hS (by rcases hy with rfl | rfl
                    · exact Or.inl (bulk_near hz)
                    · exact Or.inr (bulk_near hz))).trans h2
  have D : ∀ y, y = up x s ∨ y = dn x s →
      |pair (lk 0 (sy U g)) (atScale bulkBump y (s + L)) (atScale bulkBump y (s + L)) - (s + L + sy U g x x)| ≤ 2 * B + 80 + 1 := fun y hy =>
    pair_box pφ (measurable_sy hg) le_rfl (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) fun z w hz hw =>
      h1 _ _ (near y z hy hz) (near y w hy hw)
  have hud : ‖up x s - dn x s‖ = 2 * Real.exp (-s) := by
    rw [show up x s - dn x s = (2 * Real.exp (-s) : ℝ) • Complex.I by unfold up dn; rw [mul_smul, two_smul]; module, norm_smul,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
  have O : ∀ y y', y = up x s ∨ y = dn x s → y' = up x s ∨ y' = dn x s → ‖y - y'‖ = 2 * Real.exp (-s) →
      pair (lk 0 (sy U g)) (atScale bulkBump y (s + L)) (atScale bulkBump y' (s + L)) ≤ s + sy U g x x + 2 := fun y y' hy hy' hyy => by
    have hid : ∀ a z : ℂ, Real.exp (s + L) • (a + Real.exp (-(s + L)) • z - a) = z := fun a z => by
      rw [add_sub_cancel_left, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have k := pair_prof (σ := 0) dns_bulk dns_bulk (measurable_sy hg) (Or.inl rfl) (t := y) (u := y') (s := s + L) (c := sy U g x x) (e := 1)
      fun z w hz hw => h1 _ _ (near y _ hy (by rwa [hid])) (near y' _ hy' (by rwa [hid]))
    have hv : ‖Real.exp (s + L) • (y - y')‖ = 2 * Real.exp L := by
      rw [norm_smul, hyy, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add, Real.exp_neg]
      field_simp
    have hL1 : L + 1 ≤ Real.exp L := Real.add_one_le_exp L
    have hv40 : 40 ≤ ‖Real.exp (s + L) • (y - y')‖ := by rw [hv]; linarith
    have k2 := lam_far dns_bulk dns_bulk hv40
    have k3 : 40 / ‖Real.exp (s + L) • (y - y')‖ ≤ 1 := (div_le_one (by linarith)).2 hv40
    have k4 : L ≤ Real.log ‖Real.exp (s + L) • (y - y')‖ := by
      rw [hv, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      linarith [Real.log_nonneg one_le_two]
    linarith [(abs_le.1 k).2, (abs_le.1 k2).1]
  have k1 := (abs_le.1 (D _ (Or.inl rfl))).1
  have k2 := (abs_le.1 (D _ (Or.inr rfl))).1
  have k3 := O _ _ (Or.inl rfl) (Or.inr rfl) hud
  have k4 := O _ _ (Or.inr rfl) (Or.inl rfl) (by rw [norm_sub_rev]; exact hud)
  show 1 ≤ (_ - _) + (_ - _)
  linarith

end MoT.S03A6A
