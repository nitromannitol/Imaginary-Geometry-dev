import IGBlueprint.Lib.N14_1FinTrcFwdJou
import IGBlueprint.Lib.N13_1FinSem
import IGBlueprint.Lib.ExtBeffaraPair

/-!
# The forward comparison: a gate at a cut, uniform in the chart

`Φ` is a chart of the region on one side of a cut; the cut is the image of `[-1, 1]`. Everything is measured by functions on the
sphere with a bounded energy, so nothing depends on the region.

* `far_off`: a connected set with the end `∞`, on which `u` vanishes while `u = 1` on the cut, keeps a distance from `[-1, 1]`
  which depends on the energy only.
* `centre`: if another function separates the images of the two rails, the chart has at the centre of the gate a derivative
  which is not small.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N9_3Fin (ext continuous_ext)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {Φ : SphereMap} {u : ℂ → ℝ} {E : ℝ}

/-- A test function with energy at most `E`. -/
structure Tfn (u : ℂ → ℝ) (E : ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u
  supp : HasCompactSupport u
  cost : ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E

theorem Tfn.nonneg (h : Tfn u E) : 0 ≤ E := (integral_nonneg fun _ => sq_nonneg _).trans h.cost

theorem Tfn.cont (h : Tfn u E) : Continuous (ext u) := continuous_ext h.smooth.continuous h.supp

theorem closed_pt {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := N6_1.pt_mem_closure_half' hz

theorem ext_eq (hΦ : Sem Φ) {z : ℂ} (hz : 0 < z.im) : ext u (Φ (pt z)) = u (localCoord Φ z) := by
  rw [hΦ.pt_eq hz]; rfl

theorem injL (hΦ : Sem Φ) : InjOn (localCoord Φ) H := fun z hz w hw e => by
  have h1 : Φ (pt z) = Φ (pt w) := by rw [hΦ.pt_eq hz, hΦ.pt_eq hw, e]
  exact OnePoint.coe_injective (hΦ.injh ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)

/-! ### Sets which stay away from the cut -/

/-- The point of the half circle around `q`. -/
def cir (q t y : ℝ) : ℂ := q + Complex.exp ⟨t, y⟩

theorem cir_im (q t y : ℝ) : (cir q t y).im = Real.exp t * Real.sin y := by simp [cir, Complex.exp_im]

theorem cir_cont (q t : ℝ) : Continuous fun y => cir q t y := by
  have : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  exact continuous_const.add (Complex.continuous_exp.comp this)

/-- **A half circle on which the function varies little.** -/
theorem circle (hΦ : Sem Φ) (hu : Tfn u E) (q : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ y₁ ∈ Icc 0 π, ∀ y₂ ∈ Icc 0 π,
      (ext u (Φ (pt (cir q t y₁))) - ext u (Φ (pt (cir q t y₂)))) ^ 2 ≤ π * (E / (b - a)) := by
  have hm : ∀ s ∈ bx a b, 0 < ((q : ℂ) + Complex.exp s).im := fun s hs => by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hs.2.1 hs.2.2)
  have hG : DifferentiableOn ℂ (fun s => localCoord Φ ((q : ℂ) + Complex.exp s)) (bx a b) :=
    hΦ.diff.comp ((differentiable_const _).add Complex.differentiable_exp).differentiableOn hm
  have hi : InjOn (fun s => localCoord Φ ((q : ℂ) + Complex.exp s)) (bx a b) := fun s hs s' hs' e => by
    have h1 := add_left_cancel (injL hΦ (hm s hs) (hm s' hs') e)
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hs.2.1, Real.pi_pos]) hs.2.2.le
      (by linarith [hs'.2.1, Real.pi_pos]) hs'.2.2.le h1
  obtain ⟨t, ht, h⟩ := quiet hG hi hu.smooth hu.supp hu.cost hab
  refine ⟨t, ht, ?_⟩
  have hc : ContinuousOn (fun y => ext u (Φ (pt (cir q t y)))) (Icc 0 π) := by
    refine hu.cont.comp_continuousOn (hΦ.cont.comp (OnePoint.continuous_coe.comp (cir_cont q t)).continuousOn fun y hy => ?_)
    refine closed_pt ?_
    rw [cir_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
  have key : ∀ p ∈ Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) π,
      (ext u (Φ (pt (cir q t p.1))) - ext u (Φ (pt (cir q t p.2)))) ^ 2 ≤ π * (E / (b - a)) := by
    rintro ⟨y₁, y₂⟩ ⟨h1, h2⟩
    have e1 : ∀ y ∈ Ioo (0 : ℝ) π, ext u (Φ (pt (cir q t y))) = u (localCoord Φ ((q : ℂ) + Complex.exp ⟨t, y⟩)) :=
      fun y hy => ext_eq hΦ (hm ⟨t, y⟩ ⟨ht, hy⟩)
    simp only [e1 y₁ h1, e1 y₂ h2]
    exact h y₁ h1 y₂ h2
  have h5 : ContinuousOn (fun p : ℝ × ℝ => (ext u (Φ (pt (cir q t p.1))) - ext u (Φ (pt (cir q t p.2)))) ^ 2)
      (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) :=
    ((hc.comp continuousOn_fst fun p hp => hp.1).sub (hc.comp continuousOn_snd fun p hp => hp.2)).pow 2
  have h6 : closure (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) π) = Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π := by
    rw [closure_prod_eq, closure_Ioo Real.pi_pos.ne]
  intro y₁ h1 y₂ h2
  exact ContinuousWithinAt.closure_le
    (f := fun p : ℝ × ℝ => (ext u (Φ (pt (cir q t p.1))) - ext u (Φ (pt (cir q t p.2)))) ^ 2)
    (g := fun _ => π * (E / (b - a))) (x := (y₁, y₂)) (h6 ▸ ⟨h1, h2⟩)
    ((h5 _ ⟨h1, h2⟩).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) continuousWithinAt_const key

/-- A connected set with the point `∞` and a point in a disk meets the boundary half circle. -/
theorem meets {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) (hp : pole ∈ K) {q t : ℝ} {z : ℂ} (hz : pt z ∈ K)
    (hd : ‖z - q‖ < Real.exp t) : ∃ y ∈ Icc 0 π, pt (cir q t y) ∈ K := by
  have h1 : IsOpen (pt '' ball (q : ℂ) (Real.exp t)) := OnePoint.isOpenMap_coe _ isOpen_ball
  have h2 : IsOpen (pt '' closedBall (q : ℂ) (Real.exp t))ᶜ :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  by_contra hno
  push Not at hno
  have h3 : K ⊆ pt '' ball (q : ℂ) (Real.exp t) ∪ (pt '' closedBall (q : ℂ) (Real.exp t))ᶜ := by
    intro p hpK
    by_cases h4 : p ∈ pt '' closedBall (q : ℂ) (Real.exp t)
    · obtain ⟨v, hv, rfl⟩ := h4
      left
      refine ⟨v, ?_, rfl⟩
      rw [mem_ball, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hv
      refine hv.lt_of_ne fun e => ?_
      have h5 : 0 ≤ (v - q).im := by
        have := N6_3Fin.closure_half_coe (hKc hpK)
        simpa using this
      have hvq : v - q ≠ 0 := fun h => by rw [h, norm_zero] at e; exact (Real.exp_pos t).ne e
      refine hno (v - q).arg ⟨Complex.arg_nonneg_iff.2 h5, Complex.arg_le_pi _⟩ ?_
      have h6 : cir q t (v - q).arg = v := by
        have h7 : (⟨t, (v - q).arg⟩ : ℂ) = Complex.log (v - q) := by
          apply Complex.ext
          · rw [Complex.log_re, e, Real.log_exp]
          · rw [Complex.log_im]
        unfold cir
        rw [h7, Complex.exp_log hvq]; ring
      rw [h6]; exact hpK
    · exact Or.inr h4
  obtain ⟨p, -, h4, h5⟩ := hK _ _ h1 h2 h3 ⟨pt z, hz, z, by rwa [mem_ball, dist_eq_norm], rfl⟩
    ⟨pole, hp, by rintro ⟨v, -, e⟩; exact OnePoint.coe_ne_infty v e⟩
  exact h5 (image_mono ball_subset_closedBall h4)

/-- The distance from the cut. -/
def rad (E : ℝ) : ℝ := Real.exp (-(π * E + 1))

theorem rad_pos (E : ℝ) : 0 < rad E := Real.exp_pos _

/-- **Far sets stay away from the cut.** -/
theorem far_off (hΦ : Sem Φ) (hu : Tfn u E) {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) (hp : pole ∈ K)
    (h0 : ∀ p ∈ K, ext u (Φ p) = 0) (h1 : ∀ x : ℝ, |x| ≤ 1 → ext u (Φ (realPt x)) = 1) {z : ℂ} (hz : pt z ∈ K) {q : ℝ}
    (hq : |q| ≤ 1) : rad E ≤ ‖z - q‖ := by
  by_contra h
  have hE := hu.nonneg
  have hl : 0 < π * E + 1 := by positivity
  obtain ⟨t, ht, hv⟩ := circle hΦ hu q (a := -(π * E + 1)) (b := 0) (by linarith)
  obtain ⟨y, hy, hyK⟩ := meets hK hKc hp hz ((not_le.1 h).trans (Real.exp_lt_exp.2 ht.1))
  have ht1 : Real.exp t < 1 := by rw [Real.exp_lt_one_iff]; exact ht.2
  have ht0 := Real.exp_pos t
  have hq' := abs_le.1 hq
  obtain ⟨y', hy', h2⟩ : ∃ y' ∈ Icc 0 π, ext u (Φ (pt (cir q t y'))) = 1 := by
    rcases le_total 0 q with h3 | h3
    · refine ⟨π, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩
      have : cir q t π = ((q - Real.exp t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cir, Complex.exp_re, Complex.exp_im]; ring
      rw [this]
      exact h1 _ (abs_le.2 ⟨by linarith, by linarith⟩)
    · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
      have : cir q t 0 = ((q + Real.exp t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cir, Complex.exp_re, Complex.exp_im]
      rw [this]
      exact h1 _ (abs_le.2 ⟨by linarith, by linarith⟩)
  have h3 := hv y' hy' y hy
  rw [h2, h0 _ hyK, sub_zero, one_pow, show 0 - -(π * E + 1) = π * E + 1 by ring, ← mul_div_assoc, le_div_iff₀ hl] at h3
  linarith

/-! ### The derivative at the centre -/

/-- **A chain of Koebe steps.** -/
theorem chain (m K : ℝ) (hm : 0 < m) : ∃ C : ℝ, 0 < C ∧ ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ H → InjOn ψ H → ∀ z w : ℂ,
    m ≤ z.im → m ≤ w.im → ‖z‖ ≤ K → ‖w‖ ≤ K → ‖deriv ψ z‖ ≤ C * ‖deriv ψ w‖ := by
  open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE UnzipInvariance in
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * |K| / m)
  set c : ℝ := max 1 (koebeStepConst ^ 2) with hc
  have c1 : 1 ≤ c := le_max_left _ _
  refine ⟨c ^ (n + 1), by positivity, fun ψ hd hi z w hz hw hzK hwK => ?_⟩
  set p : ℕ → ℂ := fun j => z + ((j / (n + 1 : ℝ) : ℝ) : ℂ) * (w - z) with hp
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have him : ∀ j ≤ n + 1, m ≤ (p j).im := fun j hj => by
    have h1 : (p j).im = (1 - j / (n + 1 : ℝ)) * z.im + j / (n + 1 : ℝ) * w.im := by
      simp only [hp, Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]; ring
    have h2 : (j : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one hn1]; exact_mod_cast hj
    have h3 : 0 ≤ (j : ℝ) / (n + 1) := by positivity
    rw [h1]; nlinarith
  have hst : ∀ j, dist (p (j + 1)) (p j) ≤ m / 2 := fun j => by
    have h1 : p (j + 1) - p j = ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * (w - z) := by
      simp only [hp]; push_cast; ring
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖w - z‖ ≤ 2 * |K| := (norm_sub_le _ _).trans (by linarith [le_abs_self K])
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hn1 two_pos]
    rw [div_lt_iff₀ hm] at hn
    nlinarith
  have key : ∀ j ≤ n + 1, ‖deriv ψ z‖ ≤ c ^ j * ‖deriv ψ (p j)‖ := by
    intro j
    induction j with
    | zero => intro _; simp [hp]
    | succ j ih =>
      intro hj
      have h1 := him j (by omega)
      have h2 := (deriv_ratio_le_two hd hi (z := p j) (w := p (j + 1)) (u := p (j + 1)) (by linarith)
        ((hst j).trans (by linarith)) (by rw [dist_self]; linarith [him (j + 1) hj])).2
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have h1 := key (n + 1) le_rfl
  have h2 : p (n + 1) = w := by
    simp only [hp]
    push_cast
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hn1.ne'
    rw [div_self this]; ring
  rwa [h2] at h1

end IGBlueprint.Lib.N14_1FinTrcFwd
