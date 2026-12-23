import IGBlueprint.Curves
import IGBlueprint.Geometry
import IGBlueprint.Lib.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Node 11.4: the conformal rectangle of a Jordan quadrilateral

A bounded Jordan region of the plane with four boundary points has a conformal map from a rectangle
`(-M, M) × (0, 1)` taking the two long sides to two opposite boundary arcs. If the other two arcs are
far apart then `M` is bounded below (Rengel), and the derivative at the centre is bounded below by the
distance to the boundary (Schwarz). Both bounds give the gates their uniform constants.

The map of the disk onto the rectangle is the Schwarz--Christoffel integral of the product of the four
factors `(1 - z / p)^(-1/2)`, whose argument is constant on each of the four boundary arcs.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Complex Filter MeasureTheory
open scoped Topology ComplexConjugate ENNReal

namespace IGBlueprint.Lib.N11_4RectChart

open IGBlueprint

def openRect (M : ℝ) : Set ℂ := {z | |z.re| < M ∧ z.im ∈ Ioo 0 1}

def closedRect (M : ℝ) : Set ℂ := {z | |z.re| ≤ M ∧ z.im ∈ Icc 0 1}

/-- The boundary value of the chart at the real point `u`, in the plane. -/
def edge (f : SphereMap) (u : ℝ) : ℂ := value (f (realPt u))

/-! ## The integral of four inverse square roots -/

/-- The point of the circle at angle `θ`. -/
def ex (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

lemma norm_ex (θ : ℝ) : ‖ex θ‖ = 1 := norm_exp_ofReal_mul_I θ

lemma continuous_ex : Continuous ex := by unfold ex; fun_prop

lemma hasDerivAt_ex (θ : ℝ) : HasDerivAt ex (ex θ * I) θ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I
  exact h.cexp

lemma ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [← Complex.exp_add]; push_cast; ring_nf

lemma ex_two_pi : ex (2 * Real.pi) = 1 := by
  unfold ex; push_cast; exact exp_two_pi_mul_I

lemma ex_add_two_pi (s : ℝ) : ex (s + 2 * Real.pi) = ex s := by
  rw [ex_add, ex_two_pi, mul_one]

lemma ex_mul_conj_ex (s t : ℝ) : ex s * conj (ex t) = ex (s - t) := by
  unfold ex
  rw [← exp_conj, ← Complex.exp_add]
  congr 1
  simp [conj_ofReal]
  ring

variable (p : Fin 4 → ℂ)

/-- The factor of one corner. -/
def fac (j : Fin 4) (z : ℂ) : ℂ := (1 - z * conj (p j)) ^ (-(1 / 2) : ℂ)

def gS (z : ℂ) : ℂ := ∏ j, fac p j z

/-- The intersection of the four half planes. -/
def dom : Set ℂ := {z | ∀ j, (z * conj (p j)).re < 1}

def FS (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * gS p ((t : ℂ) * z)

lemma isOpen_dom : IsOpen (dom p) := by
  have : dom p = ⋂ j, {z : ℂ | (z * conj (p j)).re < 1} := by ext z; simp [dom]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

lemma smul_mem_dom {z : ℂ} (hz : z ∈ dom p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) * z ∈ dom p := by
  intro j
  rw [mul_assoc, re_ofReal_mul]
  rcases le_or_gt ((z * conj (p j)).re) 0 with h | h
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht.1 h) one_pos
  · exact lt_of_le_of_lt (mul_le_of_le_one_left h.le ht.2) (hz j)

lemma slit {z : ℂ} (hz : z ∈ dom p) (j : Fin 4) : 1 - z * conj (p j) ∈ slitPlane := by
  left
  rw [sub_re, one_re]
  exact sub_pos.2 (hz j)

lemma differentiableOn_gS : DifferentiableOn ℂ (gS p) (dom p) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold gS
  refine DifferentiableAt.fun_finset_prod fun j _ => ?_
  unfold fac
  exact DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) (slit p hz j)

lemma gS_ne_zero {z : ℂ} (hz : z ∈ dom p) : gS p z ≠ 0 := by
  unfold gS
  refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
  unfold fac
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => slitPlane_ne_zero (slit p hz j) h.1

lemma hasDerivAt_FS {z₀ : ℂ} (hz₀ : z₀ ∈ dom p) : HasDerivAt (FS p) (gS p z₀) z₀ := by
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 ((isOpen_dom p).mem_nhds hz₀)
  set K : Set ℂ := (fun q : ℝ × ℂ => (q.1 : ℂ) * q.2) '' (Icc (0 : ℝ) 1 ×ˢ closedBall z₀ ε) with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall z₀ ε)).image (by fun_prop)
  have hKU : K ⊆ dom p := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact smul_mem_dom p (hball hz) ht
  have hg := differentiableOn_gS p
  have hg' : ContinuousOn (deriv (gS p)) (dom p) :=
    (hg.deriv (isOpen_dom p)).continuousOn
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hg.continuousOn.mono hKU)
  obtain ⟨C', hC'⟩ := hKc.exists_bound_of_continuousOn (hg'.mono hKU)
  have hIoc : uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hmemK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall z₀ ε, (t : ℂ) * z ∈ K :=
    fun t ht z hz => ⟨(t, z), ⟨ht, hz⟩, rfl⟩
  have hcont : ∀ z ∈ closedBall z₀ ε,
      ContinuousOn (fun t : ℝ => z * gS p ((t : ℂ) * z)) (Icc 0 1) := fun z hz =>
    continuousOn_const.mul (hg.continuousOn.comp (by fun_prop)
      fun t ht => hKU (hmemK t ht z hz))
  have hcont' : ContinuousOn
      (fun t : ℝ => gS p ((t : ℂ) * z₀) + (t : ℂ) * z₀ * deriv (gS p) ((t : ℂ) * z₀)) (Icc 0 1) := by
    have hm : MapsTo (fun t : ℝ => (t : ℂ) * z₀) (Icc 0 1) (dom p) :=
      fun t ht => smul_mem_dom p hz₀ ht
    exact (hg.continuousOn.comp (by fun_prop) hm).add
      (ContinuousOn.mul (by fun_prop) (hg'.comp (by fun_prop) hm))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume) (a := 0) (b := 1) (x₀ := z₀) (s := ball z₀ ε)
    (F := fun z (t : ℝ) => z * gS p ((t : ℂ) * z))
    (F' := fun z (t : ℝ) => gS p ((t : ℂ) * z) + (t : ℂ) * z * deriv (gS p) ((t : ℂ) * z))
    (bound := fun _ => |C| + (‖z₀‖ + ε) * |C'|)
    (ball_mem_nhds z₀ hε)
    (by
      filter_upwards [closedBall_mem_nhds z₀ hε] with z hz
      rw [hIoc]
      exact ((hcont z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hcont z₀ (mem_closedBall_self hε.le)).intervalIntegrable_of_Icc zero_le_one)
    (by
      rw [hIoc]
      exact (hcont'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      refine ae_of_all _ fun t ht z hz => ?_
      rw [hIoc] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hz' := ball_subset_closedBall hz
      have h1 := hC _ (hmemK t ht' z hz')
      have h2 := hC' _ (hmemK t ht' z hz')
      have hzn : ‖z‖ ≤ ‖z₀‖ + ε := by
        have := norm_le_norm_add_norm_sub' z z₀
        rw [mem_closedBall, dist_eq_norm] at hz'
        linarith
      have htz : ‖(t : ℂ) * z‖ ≤ ‖z₀‖ + ε := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht'.1]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ht'.2) hzn
      refine (norm_add_le _ _).trans (add_le_add (h1.trans (le_abs_self _)) ?_)
      rw [norm_mul]
      exact mul_le_mul htz (h2.trans (le_abs_self _)) (norm_nonneg _)
        (add_nonneg (norm_nonneg _) hε.le))
    intervalIntegrable_const
    (by
      refine ae_of_all _ fun t ht z hz => ?_
      rw [hIoc] at ht
      have hmem : (t : ℂ) * z ∈ dom p :=
        hKU (hmemK t (Ioc_subset_Icc_self ht) z (ball_subset_closedBall hz))
      have hd : HasDerivAt (gS p) (deriv (gS p) ((t : ℂ) * z)) ((t : ℂ) * z) :=
        (hg.differentiableAt ((isOpen_dom p).mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => (t : ℂ) * w) (t : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (t : ℂ)
      have := (hasDerivAt_id z).mul (hd.comp z hlin)
      refine this.congr_deriv ?_
      simp only [id, Function.comp_apply]
      ring)
  have hval : ∫ t in (0 : ℝ)..1,
      (gS p ((t : ℂ) * z₀) + (t : ℂ) * z₀ * deriv (gS p) ((t : ℂ) * z₀)) = gS p z₀ := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s : ℂ) * gS p ((s : ℂ) * z₀))
        (gS p ((t : ℂ) * z₀) + (t : ℂ) * z₀ * deriv (gS p) ((t : ℂ) * z₀)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hmem := smul_mem_dom p hz₀ ht
      have hd : HasDerivAt (gS p) (deriv (gS p) ((t : ℂ) * z₀)) ((t : ℂ) * z₀) :=
        (hg.differentiableAt ((isOpen_dom p).mem_nhds hmem)).hasDerivAt
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z₀) z₀ t := by
        simpa using h0.mul_const z₀
      have := h0.mul (hd.comp t hlin)
      refine this.congr_deriv ?_
      simp only [Function.comp_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont'.intervalIntegrable_of_Icc zero_le_one)]
    simp
  exact hval ▸ key.2

/-! ## Behaviour up to the circle -/

variable {p}

lemma mem_dom_of_norm_le (hp : ∀ j, ‖p j‖ = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : ∀ j, z ≠ p j) :
    z ∈ dom p := by
  intro j
  have hn : ‖z * conj (p j)‖ ≤ 1 := by rw [norm_mul, norm_conj, hp j, mul_one]; exact hz
  refine lt_of_le_of_ne (le_trans (re_le_norm _) hn) fun h => hne j ?_
  have h1 : ‖z * conj (p j)‖ = 1 := le_antisymm hn (h ▸ re_le_norm _)
  have h2 : z * conj (p j) = 1 := by
    have h3 := Complex.sq_norm (z * conj (p j))
    rw [h1, normSq_apply, h] at h3
    have him : (z * conj (p j)).im = 0 := by
      have : (z * conj (p j)).im * (z * conj (p j)).im = 0 := by nlinarith
      exact mul_self_eq_zero.1 this
    exact Complex.ext (by simpa using h) (by simpa using him)
  have h4 : conj (p j) * p j = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hp j]; simp
  calc z = z * (conj (p j) * p j) := by rw [h4, mul_one]
    _ = p j := by rw [← mul_assoc, h2, one_mul]

lemma norm_one_sub (hp : ∀ j, ‖p j‖ = 1) (j : Fin 4) (w : ℂ) :
    ‖1 - w * conj (p j)‖ = ‖p j - w‖ := by
  have h4 : p j * conj (p j) = 1 := by rw [mul_conj, normSq_eq_norm_sq, hp j]; simp
  have : 1 - w * conj (p j) = (p j - w) * conj (p j) := by rw [sub_mul, h4]
  rw [this, norm_mul, norm_conj, hp j, mul_one]

lemma norm_fac (hp : ∀ j, ‖p j‖ = 1) (j : Fin 4) (w : ℂ) :
    ‖fac p j w‖ = ‖p j - w‖ ^ (-(1 / 2) : ℝ) := by
  unfold fac
  have : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_cpow_real, norm_one_sub hp]

/-- Near the circle only one factor can be large. -/
lemma exists_norm_gS_le (hp : ∀ j, ‖p j‖ = 1) (hinj : Function.Injective p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, (∀ j, w ≠ p j) → ∀ m : ℝ, 0 < m → (∀ j, m ≤ ‖p j - w‖) →
      ‖gS p w‖ ≤ C * m ^ (-(1 / 2) : ℝ) := by
  have hsep : ∃ δ > 0, ∀ i j, i ≠ j → δ ≤ ‖p i - p j‖ := by
    set S : Finset ℝ := (Finset.univ.filter fun q : Fin 4 × Fin 4 => q.1 ≠ q.2).image
      fun q => ‖p q.1 - p q.2‖ with hS
    have hmem : ∀ i j, i ≠ j → ‖p i - p j‖ ∈ S := fun i j h =>
      Finset.mem_image.2 ⟨(i, j), by simpa using h, rfl⟩
    have hne : S.Nonempty := ⟨_, hmem 0 1 (by decide)⟩
    refine ⟨S.min' hne, ?_, fun i j h => S.min'_le _ (hmem i j h)⟩
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 (S.min'_mem hne)
    rw [← hqe, gt_iff_lt, norm_pos_iff, sub_ne_zero]
    exact fun h => (Finset.mem_filter.1 hq).2 (hinj h)
  obtain ⟨δ, hδ, hsep⟩ := hsep
  set b : ℝ := (δ / 2) ^ (-(1 / 2) : ℝ) with hb
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  refine ⟨b ^ 3, pow_nonneg hb0 _, fun w hw m hm hmin => ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun j => ‖p j - w‖)
    Finset.univ_nonempty
  have hbound : ∀ j ∈ Finset.univ.erase k, ‖fac p j w‖ ≤ b := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
    have h1 : δ ≤ ‖p j - p k‖ := hsep j k hjk
    have h2 : ‖p j - p k‖ ≤ ‖p j - w‖ + ‖p k - w‖ := by
      have := norm_sub_le (p j - w) (p k - w)
      simpa using this
    have h3 : ‖p k - w‖ ≤ ‖p j - w‖ := hk j (Finset.mem_univ _)
    rw [norm_fac hp]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hk' : ‖fac p k w‖ ≤ m ^ (-(1 / 2) : ℝ) := by
    rw [norm_fac hp]
    exact Real.rpow_le_rpow_of_nonpos hm (hmin k) (by norm_num)
  have hprod : ‖gS p w‖ = ‖fac p k w‖ * ∏ j ∈ Finset.univ.erase k, ‖fac p j w‖ := by
    rw [gS, norm_prod, Finset.mul_prod_erase _ (fun j => ‖fac p j w‖) (Finset.mem_univ k)]
  have hrest : ∏ j ∈ Finset.univ.erase k, ‖fac p j w‖ ≤ b ^ 3 := by
    have := Finset.prod_le_prod₀ (fun j _ => norm_nonneg (fac p j w)) hbound
    rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin] at this
  rw [hprod, mul_comm (b ^ 3)]
  exact mul_le_mul hk' hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Real.rpow_nonneg hm.le _)

lemma continuousOn_FS (hp : ∀ j, ‖p j‖ = 1) (hinj : Function.Injective p) :
    ContinuousOn (FS p) (closedBall 0 1) := by
  intro z₀ hz₀
  obtain ⟨C, hC0, hC⟩ := exists_norm_gS_le hp hinj
  have hIoc : uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hz1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z‖ ≤ 1 := fun z hz => by simpa using hz
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (t : ℂ) * z ∈ dom p ∧ (∀ j, (t : ℂ) * z ≠ p j) ∧ ∀ j, 1 - t ≤ ‖p j - (t : ℂ) * z‖ := by
    intro z hz t ht0 ht1
    have hn : ‖(t : ℂ) * z‖ ≤ t := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_right ht0 (hz1 z hz)
    have hm : ∀ j, 1 - t ≤ ‖p j - (t : ℂ) * z‖ := by
      intro j
      have := norm_sub_norm_le (p j) ((t : ℂ) * z)
      rw [hp j] at this
      linarith
    have hne : ∀ j, (t : ℂ) * z ≠ p j := by
      intro j h
      have := hm j
      rw [h, sub_self, norm_zero] at this
      linarith
    exact ⟨mem_dom_of_norm_le hp (hn.trans ht1.le) hne, hne, hm⟩
  have hae : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → 0 ≤ t ∧ t < 1 := by
    have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by
      simp [ae_iff]
    filter_upwards [h1] with t ht hm
    rw [hIoc] at hm
    exact ⟨hm.1.le, lt_of_le_of_ne hm.2 ht⟩
  have hint : IntervalIntegrable (fun t : ℝ => C * (1 - t) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    have h : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h' := (h.comp_sub_left 1).symm
    simp only [sub_self, sub_zero] at h'
    exact h'.const_mul C
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun t => C * (1 - t) ^ (-(1 / 2) : ℝ)) ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hIoc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ContinuousOn.aestronglyMeasurable (continuousOn_const.mul
      ((differentiableOn_gS p).continuousOn.comp (by fun_prop) fun t ht => ?_)) measurableSet_Ioo
    exact (hmem z hz t ht.1.le ht.2).1
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [hae] with t ht htm
    obtain ⟨ht0, ht1⟩ := ht htm
    obtain ⟨-, hne, hm⟩ := hmem z hz t ht0 ht1
    rw [norm_mul]
    calc ‖z‖ * ‖gS p ((t : ℂ) * z)‖
        ≤ 1 * (C * (1 - t) ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul (hz1 z hz) (hC _ hne _ (sub_pos.2 ht1) hm) (norm_nonneg _) zero_le_one
      _ = C * (1 - t) ^ (-(1 / 2) : ℝ) := one_mul _
  · filter_upwards [hae] with t ht htm
    obtain ⟨ht0, ht1⟩ := ht htm
    refine ContinuousWithinAt.mul continuousWithinAt_id ?_
    have hmem0 := (hmem z₀ hz₀ t ht0 ht1).1
    have hg : ContinuousAt (gS p) ((t : ℂ) * z₀) :=
      (differentiableOn_gS p).continuousOn.continuousAt ((isOpen_dom p).mem_nhds hmem0)
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => (t : ℂ) * z) hg
      (by fun_prop : ContinuousWithinAt (fun z : ℂ => (t : ℂ) * z) (closedBall 0 1) z₀)

/-! ## The four arcs -/

lemma fac_ex {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 2 * Real.pi) :
    (1 - ex φ) ^ (-(1 / 2) : ℂ)
      = (((2 * Real.sin (φ / 2)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ex (-(φ - Real.pi) / 4) := by
  have hs : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set r := 2 * Real.sin (φ / 2) with hr
  have hr0 : 0 < r := by positivity
  set ψ := (φ - Real.pi) / 2 with hψ
  have h : 1 - ex φ = (r : ℂ) * ex ψ := by
    have hφ : φ = 2 * (φ / 2) := by ring
    have hψ' : ψ = φ / 2 - Real.pi / 2 := by rw [hψ]; ring
    have hsin : Real.sin ψ = -Real.cos (φ / 2) := by rw [hψ', Real.sin_sub_pi_div_two]
    have hcos : Real.cos ψ = Real.sin (φ / 2) := by rw [hψ', Real.cos_sub_pi_div_two]
    have hc : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      conv_lhs => rw [hφ]
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    have hs2 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      conv_lhs => rw [hφ]
      rw [Real.sin_two_mul]
    unfold ex
    rw [exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, hsin, hcos,
      hc, hs2, hr]
    push_cast
    ring
  have hne : ex ψ ≠ 0 := Complex.exp_ne_zero _
  have hlog : Complex.log (ex ψ) = (ψ : ℂ) * I := by
    refine Complex.log_exp ?_ ?_ <;> simp [hψ] <;> linarith [Real.pi_pos]
  rw [h, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr0.ne') hne),
    Complex.log_ofReal_mul hr0 hne, hlog, Real.rpow_def_of_pos hr0]
  unfold ex
  rw [ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [hψ]
  push_cast
  ring

/-- Four angles in order within one turn. -/
structure Angles where
  a : Fin 4 → ℝ
  h01 : a 0 < a 1
  h12 : a 1 < a 2
  h23 : a 2 < a 3
  h30 : a 3 < a 0 + 2 * Real.pi

namespace Angles

variable (A : Angles)

def pt4 (j : Fin 4) : ℂ := ex (A.a j)

/-- The ends of the four arcs. -/
def b : Fin 5 → ℝ := ![A.a 0, A.a 1, A.a 2, A.a 3, A.a 0 + 2 * Real.pi]

lemma b_lt (k : Fin 4) : A.b k.castSucc < A.b k.succ := by
  have := A.h01; have := A.h12; have := A.h23; have := A.h30
  fin_cases k <;> simpa [b]

lemma norm_pt4 (j : Fin 4) : ‖A.pt4 j‖ = 1 := norm_ex _

/-- On an open arc each angle is at a fixed number of turns from the corner angle. -/
lemma phase_mem {k : Fin 4} {θ : ℝ} (hθ : θ ∈ Ioo (A.b k.castSucc) (A.b k.succ)) (j : Fin 4) :
    θ - A.a j + (if k < j then 2 * Real.pi else 0) ∈ Ioo 0 (2 * Real.pi) := by
  have := A.h01; have := A.h12; have := A.h23; have := A.h30
  obtain ⟨h1, h2⟩ := hθ
  fin_cases k <;> fin_cases j <;> simp [b] at h1 h2 ⊢ <;> constructor <;> linarith

lemma ex_ne_pt4 {k : Fin 4} {θ : ℝ} (hθ : θ ∈ Ioo (A.b k.castSucc) (A.b k.succ)) (j : Fin 4) :
    ex θ ≠ A.pt4 j := by
  intro h
  have hm := A.phase_mem hθ j
  have h1 : ex (θ - A.a j + (if k < j then 2 * Real.pi else 0)) = 1 := by
    have h2 : ex (θ - A.a j) = 1 := by
      rw [← ex_mul_conj_ex, h, pt4, ex_mul_conj_ex, sub_self]; simp [ex]
    split_ifs
    · rw [ex_add_two_pi, h2]
    · rw [add_zero, h2]
  set φ := θ - A.a j + (if k < j then 2 * Real.pi else 0) with hφ
  unfold ex at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h3 : φ = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hπ := Real.pi_pos
  have h4 : (0 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith [hm.1]
  have h5 : (n : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [hm.2]
  have h6 : (0 : ℤ) < n := by exact_mod_cast h4
  have h7 : n < (1 : ℤ) := by exact_mod_cast h5
  omega

/-- The constant direction of the first side. -/
def dir : ℂ := ex ((∑ j, A.a j) / 4)

def rho (k : Fin 4) (θ : ℝ) : ℝ :=
  ∏ j : Fin 4, (2 * Real.sin ((θ - A.a j + (if k < j then 2 * Real.pi else 0)) / 2))
    ^ (-(1 / 2) : ℝ)

lemma rho_pos {k : Fin 4} {θ : ℝ} (hθ : θ ∈ Ioo (A.b k.castSucc) (A.b k.succ)) :
    0 < A.rho k θ := by
  refine Finset.prod_pos fun j _ => Real.rpow_pos_of_pos ?_ _
  have hm := A.phase_mem hθ j
  have := Real.sin_pos_of_pos_of_lt_pi (x := (θ - A.a j + (if k < j then 2 * Real.pi else 0)) / 2)
    (by linarith [hm.1]) (by linarith [hm.2])
  positivity

lemma gS_arc {k : Fin 4} {θ : ℝ} (hθ : θ ∈ Ioo (A.b k.castSucc) (A.b k.succ)) :
    gS A.pt4 (ex θ) * (ex θ * I) = A.dir * I ^ (k : ℕ) * (A.rho k θ : ℂ) := by
  set φ : Fin 4 → ℝ := fun j => θ - A.a j + (if k < j then 2 * Real.pi else 0) with hφ
  have hfac : ∀ j, fac A.pt4 j (ex θ)
      = (((2 * Real.sin (φ j / 2)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ex (-(φ j - Real.pi) / 4) := by
    intro j
    have hm := A.phase_mem hθ j
    have h1 : ex θ * conj (A.pt4 j) = ex (φ j) := by
      rw [pt4, ex_mul_conj_ex, hφ]
      dsimp only
      split_ifs
      · rw [ex_add_two_pi]
      · rw [add_zero]
    rw [fac, h1, fac_ex hm.1 hm.2]
  have hsum : ∑ j, -(φ j - Real.pi) / 4
      = -θ + (∑ j, A.a j) / 4 - Real.pi / 2 + (k : ℕ) * (Real.pi / 2) := by
    simp only [hφ, Fin.sum_univ_four]
    fin_cases k <;> simp <;> ring
  have hex : ∏ j, ex (-(φ j - Real.pi) / 4) = ex (∑ j, -(φ j - Real.pi) / 4) := by
    simp only [Fin.prod_univ_four, Fin.sum_univ_four, ex_add]
  have hI : ex (Real.pi / 2) = I := by
    unfold ex; push_cast; exact exp_pi_div_two_mul_I
  have hIk : ex ((k : ℕ) * (Real.pi / 2)) = I ^ (k : ℕ) := by
    rw [← hI]
    unfold ex
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have h0 : ex (-θ) * ex θ = 1 := by
    rw [← ex_add, neg_add_cancel]; simp [ex]
  have hm : ex (-(Real.pi / 2)) * I = 1 := by
    conv_lhs => rw [← hI, ← ex_add, neg_add_cancel]
    simp [ex]
  rw [gS, Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib, hex, hsum]
  have hrho : ∏ j, (((2 * Real.sin (φ j / 2)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = (A.rho k θ : ℂ) := by
    rw [rho, ofReal_prod]
  rw [hrho, sub_eq_add_neg (-θ + _), ex_add, ex_add, ex_add, hIk, dir]
  linear_combination ((A.rho k θ : ℂ) * ex ((∑ j, A.a j) / 4) * I ^ (k : ℕ)
    * (ex (-(Real.pi / 2)) * I)) * h0 + ((A.rho k θ : ℂ) * ex ((∑ j, A.a j) / 4) * I ^ (k : ℕ)) * hm

def gam (θ : ℝ) : ℂ := FS A.pt4 (ex θ)

lemma injective_pt4 : Function.Injective A.pt4 := by
  intro i j h
  by_contra hne
  have h1 : ex (A.a i - A.a j) = 1 := by
    rw [← ex_mul_conj_ex]
    change A.pt4 i * conj (A.pt4 j) = 1
    rw [h, pt4, ex_mul_conj_ex, sub_self]; simp [ex]
  unfold ex at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h3 : A.a i - A.a j = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hb : |A.a i - A.a j| < 2 * Real.pi ∧ A.a i ≠ A.a j := by
    have := A.h01; have := A.h12; have := A.h23; have := A.h30
    revert hne
    fin_cases i <;> fin_cases j <;> intro hne <;> first
      | exact absurd rfl hne
      | exact ⟨abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩, by
          intro h; simp at h; linarith⟩
  have hπ := Real.pi_pos
  have h4 : |(n : ℝ)| < 1 := by
    have h5 := hb.1
    rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h5
    by_contra hc
    push Not at hc
    nlinarith
  have h6 : |n| < 1 := by exact_mod_cast h4
  have h7 : n = 0 := Int.abs_lt_one_iff.1 h6
  exact hb.2 (by rw [h7] at h3; simpa [sub_eq_zero] using h3)

lemma continuous_gam : Continuous A.gam :=
  (continuousOn_FS A.norm_pt4 A.injective_pt4).comp_continuous continuous_ex
    fun θ => by simp [norm_ex]

lemma hasDerivAt_gam {k : Fin 4} {θ : ℝ} (hθ : θ ∈ Ioo (A.b k.castSucc) (A.b k.succ)) :
    HasDerivAt A.gam (A.dir * I ^ (k : ℕ) * (A.rho k θ : ℂ)) θ := by
  have hmem : ex θ ∈ dom A.pt4 :=
    mem_dom_of_norm_le A.norm_pt4 (norm_ex θ).le (A.ex_ne_pt4 hθ)
  rw [← A.gS_arc hθ]
  exact (hasDerivAt_FS A.pt4 hmem).comp θ (hasDerivAt_ex θ)

lemma dir_ne_zero : A.dir ≠ 0 := Complex.exp_ne_zero _

/-- The signed length along the arc `k`. -/
def hh (k : Fin 4) (θ : ℝ) : ℂ := (A.gam θ - A.gam (A.b k.castSucc)) / (A.dir * I ^ (k : ℕ))

lemma continuous_hh (k : Fin 4) : Continuous (A.hh k) :=
  (A.continuous_gam.sub continuous_const).div_const _

lemma hasDerivAt_hh {k : Fin 4} {θ : ℝ} (hθ : θ ∈ Ioo (A.b k.castSucc) (A.b k.succ)) :
    HasDerivAt (A.hh k) (A.rho k θ : ℂ) θ := by
  have hd : A.dir * I ^ (k : ℕ) ≠ 0 := mul_ne_zero A.dir_ne_zero (pow_ne_zero _ I_ne_zero)
  have := ((A.hasDerivAt_gam hθ).sub_const (A.gam (A.b k.castSucc))).div_const (A.dir * I ^ (k : ℕ))
  refine this.congr_deriv ?_
  exact mul_div_cancel_left₀ _ hd

lemma hh_im (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Icc (A.b k.castSucc) (A.b k.succ)) :
    (A.hh k θ).im = 0 := by
  have hd : ∀ x ∈ Ioo (A.b k.castSucc) (A.b k.succ),
      HasDerivAt (fun θ => (A.hh k θ).im) 0 x := fun x hx => by
    have := imCLM.hasFDerivAt.comp_hasDerivAt x (A.hasDerivAt_hh hx)
    simpa [Function.comp_def] using this
  have hne : A.b k.castSucc ≠ A.b k.succ := (A.b_lt k).ne
  have hm : (A.b k.castSucc + A.b k.succ) / 2 ∈ Ioo (A.b k.castSucc) (A.b k.succ) := by
    have := A.b_lt k
    constructor <;> linarith
  set c := (A.hh k ((A.b k.castSucc + A.b k.succ) / 2)).im
  have h1 : EqOn (fun θ => (A.hh k θ).im) (fun _ => c) (Ioo (A.b k.castSucc) (A.b k.succ)) :=
    fun x hx => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hx hm
  have h2 : EqOn (fun θ => (A.hh k θ).im) (fun _ => c) (Icc (A.b k.castSucc) (A.b k.succ)) := by
    rw [← closure_Ioo hne]
    exact h1.closure (continuous_im.comp (A.continuous_hh k)) continuous_const
  have h3 : (A.hh k (A.b k.castSucc)).im = c := h2 (left_mem_Icc.2 (A.b_lt k).le)
  have h4 : (A.hh k θ).im = c := h2 hθ
  rw [h4, ← h3]
  simp [hh]

lemma strictMonoOn_hh (k : Fin 4) :
    StrictMonoOn (fun θ => (A.hh k θ).re) (Icc (A.b k.castSucc) (A.b k.succ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_re.comp (A.continuous_hh k)).continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have := reCLM.hasFDerivAt.comp_hasDerivAt x (A.hasDerivAt_hh hx)
  have h' : HasDerivAt (fun θ => (A.hh k θ).re) (A.rho k x) x := by simpa [Function.comp_def] using this
  rw [h'.deriv]
  exact A.rho_pos hx

/-- The length of the arc `k` of the image. -/
def len (k : Fin 4) : ℝ := (A.hh k (A.b k.succ)).re

lemma hh_left (k : Fin 4) : (A.hh k (A.b k.castSucc)).re = 0 := by simp [hh]

lemma len_pos (k : Fin 4) : 0 < A.len k := by
  have := A.strictMonoOn_hh k (left_mem_Icc.2 (A.b_lt k).le) (right_mem_Icc.2 (A.b_lt k).le)
    (A.b_lt k)
  simpa [hh_left, len] using this

lemma hh_mem (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Icc (A.b k.castSucc) (A.b k.succ)) :
    (A.hh k θ).re ∈ Icc 0 (A.len k) := by
  have hm := (A.strictMonoOn_hh k).monotoneOn
  constructor
  · have := hm (left_mem_Icc.2 (A.b_lt k).le) hθ hθ.1
    simpa [hh_left] using this
  · exact hm hθ (right_mem_Icc.2 (A.b_lt k).le) hθ.2

lemma hh_lt (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Ico (A.b k.castSucc) (A.b k.succ)) :
    (A.hh k θ).re < A.len k :=
  A.strictMonoOn_hh k (Ico_subset_Icc_self hθ) (right_mem_Icc.2 (A.b_lt k).le) hθ.2

lemma gam_eq (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Icc (A.b k.castSucc) (A.b k.succ)) :
    A.gam θ = A.gam (A.b k.castSucc) + A.dir * I ^ (k : ℕ) * ((A.hh k θ).re : ℂ) := by
  have h : A.hh k θ = ((A.hh k θ).re : ℂ) :=
    Complex.ext (by simp) (by rw [A.hh_im k hθ, ofReal_im])
  rw [← h, hh, mul_div_cancel₀ _ (mul_ne_zero A.dir_ne_zero (pow_ne_zero _ I_ne_zero))]
  ring

lemma gam_succ (k : Fin 4) :
    A.gam (A.b k.succ) = A.gam (A.b k.castSucc) + A.dir * I ^ (k : ℕ) * (A.len k : ℂ) :=
  A.gam_eq k (right_mem_Icc.2 (A.b_lt k).le)

lemma gam_one : A.gam (A.a 1) = A.gam (A.a 0) + A.dir * A.len 0 := by
  have := A.gam_succ 0
  simpa [b] using this

lemma gam_two : A.gam (A.a 2) = A.gam (A.a 0) + A.dir * (A.len 0 + I * A.len 1) := by
  have := A.gam_succ 1
  have e1 : A.b (1 : Fin 4).succ = A.a 2 := rfl
  have e2 : A.b (1 : Fin 4).castSucc = A.a 1 := rfl
  rw [e1, e2, A.gam_one] at this
  rw [this]
  simp
  ring

lemma gam_three :
    A.gam (A.a 3) = A.gam (A.a 0) + A.dir * (A.len 0 + I * A.len 1 - A.len 2) := by
  have := A.gam_succ 2
  have e1 : A.b (2 : Fin 4).succ = A.a 3 := rfl
  have e2 : A.b (2 : Fin 4).castSucc = A.a 2 := rfl
  rw [e1, e2, A.gam_two] at this
  rw [this]
  have : (I : ℂ) ^ ((2 : Fin 4) : ℕ) = -1 := by
    change I ^ 2 = -1
    exact I_sq
  rw [this]
  ring

/-- The four sides close up, so opposite sides have the same length. -/
lemma len_two_three : A.len 2 = A.len 0 ∧ A.len 3 = A.len 1 := by
  have := A.gam_succ 3
  have e1 : A.b (3 : Fin 4).succ = A.a 0 + 2 * Real.pi := rfl
  have e2 : A.b (3 : Fin 4).castSucc = A.a 3 := rfl
  have e3 : A.gam (A.a 0 + 2 * Real.pi) = A.gam (A.a 0) := by rw [gam, gam, ex_add_two_pi]
  have h3 : (I : ℂ) ^ ((3 : Fin 4) : ℕ) = -I := by
    change I ^ 3 = -I
    rw [pow_succ, I_sq]; ring
  rw [e1, e2, e3, A.gam_three, h3] at this
  have h : A.dir * (((A.len 0 : ℂ) - A.len 2) + I * ((A.len 1 : ℂ) - A.len 3)) = 0 := by
    linear_combination -this
  have h' := (mul_eq_zero.1 h).resolve_left A.dir_ne_zero
  have hr := congrArg Complex.re h'
  have hi := congrArg Complex.im h'
  simp at hr hi
  exact ⟨by linarith, by linarith⟩

/-! ## The map onto the rectangle -/

def MM : ℝ := A.len 0 / (2 * A.len 1)

lemma MM_pos : 0 < A.MM := div_pos (A.len_pos 0) (mul_pos two_pos (A.len_pos 1))

def TT (z : ℂ) : ℂ := (FS A.pt4 z - A.gam (A.a 0)) / (A.dir * A.len 1) - A.MM

lemma len_one_ne : (A.len 1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (A.len_pos 1).ne'

lemma len_zero_eq : (A.len 0 : ℂ) = 2 * A.MM * A.len 1 := by
  have h := A.len_one_ne
  rw [MM]
  push_cast
  field_simp

lemma TT_ex {θ : ℝ} {w : ℂ} (h : A.gam θ = A.gam (A.a 0) + A.dir * w) :
    A.TT (ex θ) = w / A.len 1 - A.MM := by
  have h' : FS A.pt4 (ex θ) = A.gam (A.a 0) + A.dir * w := h
  rw [TT, h', add_sub_cancel_left, mul_div_mul_left _ _ A.dir_ne_zero]

/-- The distance along the arc `k`, in units of the height. -/
def uu (k : Fin 4) (θ : ℝ) : ℝ := (A.hh k θ).re / A.len 1

lemma TT_arc0 {θ : ℝ} (hθ : θ ∈ Icc (A.a 0) (A.a 1)) :
    A.TT (ex θ) = ((A.uu 0 θ - A.MM : ℝ) : ℂ) := by
  have h := A.gam_eq 0 (θ := θ) hθ
  have e : A.b (0 : Fin 4).castSucc = A.a 0 := rfl
  rw [e] at h
  rw [A.TT_ex (w := ((A.hh 0 θ).re : ℂ)) (by simpa using h), uu]
  push_cast
  ring

lemma TT_arc1 {θ : ℝ} (hθ : θ ∈ Icc (A.a 1) (A.a 2)) :
    A.TT (ex θ) = (A.MM : ℂ) + (A.uu 1 θ : ℂ) * I := by
  have h := A.gam_eq 1 (θ := θ) hθ
  have e : A.b (1 : Fin 4).castSucc = A.a 1 := rfl
  rw [e, A.gam_one] at h
  have h1 : (I : ℂ) ^ ((1 : Fin 4) : ℕ) = I := by
    change I ^ 1 = I
    exact pow_one I
  rw [h1] at h
  rw [A.TT_ex (w := (A.len 0 : ℂ) + I * ((A.hh 1 θ).re : ℂ)) (by rw [h]; ring), uu,
    A.len_zero_eq]
  have := A.len_one_ne
  push_cast
  field_simp
  ring

lemma TT_arc2 {θ : ℝ} (hθ : θ ∈ Icc (A.a 2) (A.a 3)) :
    A.TT (ex θ) = ((A.MM - A.uu 2 θ : ℝ) : ℂ) + I := by
  have h := A.gam_eq 2 (θ := θ) hθ
  have e : A.b (2 : Fin 4).castSucc = A.a 2 := rfl
  rw [e, A.gam_two] at h
  have h1 : (I : ℂ) ^ ((2 : Fin 4) : ℕ) = -1 := by
    change I ^ 2 = -1
    exact I_sq
  rw [h1] at h
  rw [A.TT_ex (w := (A.len 0 : ℂ) + I * A.len 1 - ((A.hh 2 θ).re : ℂ)) (by rw [h]; ring), uu,
    A.len_zero_eq]
  have := A.len_one_ne
  push_cast
  field_simp
  ring

lemma TT_arc3 {θ : ℝ} (hθ : θ ∈ Icc (A.a 3) (A.a 0 + 2 * Real.pi)) :
    A.TT (ex θ) = -(A.MM : ℂ) + ((1 - A.uu 3 θ : ℝ) : ℂ) * I := by
  have h := A.gam_eq 3 (θ := θ) hθ
  have e : A.b (3 : Fin 4).castSucc = A.a 3 := rfl
  rw [e, A.gam_three, A.len_two_three.1] at h
  have h1 : (I : ℂ) ^ ((3 : Fin 4) : ℕ) = -I := by
    change I ^ 3 = -I
    rw [pow_succ, I_sq]; ring
  rw [h1] at h
  rw [A.TT_ex (w := I * A.len 1 - I * ((A.hh 3 θ).re : ℂ)) (by rw [h]; ring), uu]
  have := A.len_one_ne
  push_cast
  field_simp
  ring

lemma uu_bounds0 {θ : ℝ} (hθ : θ ∈ Icc (A.a 0) (A.a 1)) : A.uu 0 θ ∈ Icc 0 (2 * A.MM) := by
  have h := A.hh_mem 0 (θ := θ) hθ
  have hl := A.len_pos 1
  refine ⟨div_nonneg h.1 hl.le, ?_⟩
  rw [uu, MM, show 2 * (A.len 0 / (2 * A.len 1)) = A.len 0 / A.len 1 by field_simp]
  exact div_le_div_of_nonneg_right h.2 hl.le

lemma uu_bounds1 {θ : ℝ} (hθ : θ ∈ Icc (A.a 1) (A.a 2)) : A.uu 1 θ ∈ Icc (0 : ℝ) 1 := by
  have h := A.hh_mem 1 (θ := θ) hθ
  have hl := A.len_pos 1
  exact ⟨div_nonneg h.1 hl.le, (div_le_one hl).2 h.2⟩

lemma uu_bounds2 {θ : ℝ} (hθ : θ ∈ Icc (A.a 2) (A.a 3)) : A.uu 2 θ ∈ Icc 0 (2 * A.MM) := by
  have h := A.hh_mem 2 (θ := θ) hθ
  have hl := A.len_pos 1
  refine ⟨div_nonneg h.1 hl.le, ?_⟩
  rw [uu, MM, show 2 * (A.len 0 / (2 * A.len 1)) = A.len 0 / A.len 1 by field_simp,
    ← A.len_two_three.1]
  exact div_le_div_of_nonneg_right h.2 hl.le

lemma uu_bounds3 {θ : ℝ} (hθ : θ ∈ Icc (A.a 3) (A.a 0 + 2 * Real.pi)) :
    A.uu 3 θ ∈ Icc (0 : ℝ) 1 := by
  have h := A.hh_mem 3 (θ := θ) hθ
  have hl := A.len_pos 1
  refine ⟨div_nonneg h.1 hl.le, (div_le_one hl).2 ?_⟩
  rw [← A.len_two_three.2]
  exact h.2

/-- Every point of the circle has an angle in one of the four half open arcs. -/
lemma exists_arc {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ k : Fin 4, ∃ θ ∈ Ico (A.b k.castSucc) (A.b k.succ), ex θ = z := by
  have hper : Function.Periodic ex (2 * Real.pi) := ex_add_two_pi
  set θ := toIcoMod Real.two_pi_pos (A.a 0) z.arg with hθ
  have hθm := toIcoMod_mem_Ico Real.two_pi_pos (A.a 0) z.arg
  rw [← hθ] at hθm
  have hex : ex θ = z := by
    have h1 : ex θ = ex z.arg := by
      rw [hθ, ← self_sub_toIcoDiv_zsmul]
      exact hper.sub_zsmul_eq _
    have h2 := norm_mul_exp_arg_mul_I z
    rw [hz] at h2
    rw [h1]
    simpa [ex] using h2
  by_cases c1 : θ < A.a 1
  · exact ⟨0, θ, ⟨hθm.1, c1⟩, hex⟩
  by_cases c2 : θ < A.a 2
  · exact ⟨1, θ, ⟨not_lt.1 c1, c2⟩, hex⟩
  by_cases c3 : θ < A.a 3
  · exact ⟨2, θ, ⟨not_lt.1 c2, c3⟩, hex⟩
  exact ⟨3, θ, ⟨not_lt.1 c3, hθm.2⟩, hex⟩

/-- The place of a boundary point on the boundary of the rectangle. -/
lemma arc_cases (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Ico (A.b k.castSucc) (A.b k.succ)) :
    (k = 0 → (A.TT (ex θ)).im = 0 ∧ (A.TT (ex θ)).re = A.uu 0 θ - A.MM ∧
      -A.MM ≤ (A.TT (ex θ)).re ∧ (A.TT (ex θ)).re < A.MM) ∧
    (k = 1 → (A.TT (ex θ)).re = A.MM ∧ (A.TT (ex θ)).im = A.uu 1 θ ∧
      0 ≤ (A.TT (ex θ)).im ∧ (A.TT (ex θ)).im < 1) ∧
    (k = 2 → (A.TT (ex θ)).im = 1 ∧ (A.TT (ex θ)).re = A.MM - A.uu 2 θ ∧
      -A.MM < (A.TT (ex θ)).re ∧ (A.TT (ex θ)).re ≤ A.MM) ∧
    (k = 3 → (A.TT (ex θ)).re = -A.MM ∧ (A.TT (ex θ)).im = 1 - A.uu 3 θ ∧
      0 < (A.TT (ex θ)).im ∧ (A.TT (ex θ)).im ≤ 1) := by
  have hl := A.len_pos 1
  have h2M : 2 * A.MM = A.len 0 / A.len 1 := by rw [MM]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · have hc : θ ∈ Icc (A.a 0) (A.a 1) := Ico_subset_Icc_self hθ
    have h1 := (A.uu_bounds0 hc).1
    have h2 : A.uu 0 θ < 2 * A.MM := by
      rw [h2M]; exact div_lt_div_of_pos_right (A.hh_lt 0 hθ) hl
    have e := A.TT_arc0 hc
    have er : (A.TT (ex θ)).re = A.uu 0 θ - A.MM := by rw [e, ofReal_re]
    refine ⟨by rw [e, ofReal_im], er, ?_, ?_⟩ <;> rw [er] <;> linarith
  · have hc : θ ∈ Icc (A.a 1) (A.a 2) := Ico_subset_Icc_self hθ
    have h1 := (A.uu_bounds1 hc).1
    have h2 : A.uu 1 θ < 1 := (div_lt_one hl).2 (A.hh_lt 1 hθ)
    have e := A.TT_arc1 hc
    have ei : (A.TT (ex θ)).im = A.uu 1 θ := by rw [e]; simp
    refine ⟨by rw [e]; simp, ei, ?_, ?_⟩ <;> rw [ei] <;> assumption
  · have hc : θ ∈ Icc (A.a 2) (A.a 3) := Ico_subset_Icc_self hθ
    have h1 := (A.uu_bounds2 hc).1
    have h2 : A.uu 2 θ < 2 * A.MM := by
      rw [h2M, ← A.len_two_three.1]; exact div_lt_div_of_pos_right (A.hh_lt 2 hθ) hl
    have e := A.TT_arc2 hc
    have er : (A.TT (ex θ)).re = A.MM - A.uu 2 θ := by rw [e]; simp
    refine ⟨by rw [e]; simp, er, ?_, ?_⟩ <;> rw [er] <;> linarith
  · have hc : θ ∈ Icc (A.a 3) (A.a 0 + 2 * Real.pi) := Ico_subset_Icc_self hθ
    have h1 := (A.uu_bounds3 hc).1
    have h2 : A.uu 3 θ < 1 := by
      refine (div_lt_one hl).2 ?_
      rw [← A.len_two_three.2]; exact A.hh_lt 3 hθ
    have e := A.TT_arc3 hc
    have ei : (A.TT (ex θ)).im = 1 - A.uu 3 θ := by rw [e]; simp
    refine ⟨by rw [e]; simp, ei, ?_, ?_⟩ <;> rw [ei] <;> linarith

lemma TT_boundary {z : ℂ} (hz : ‖z‖ = 1) :
    A.TT z ∈ closedRect A.MM ∧ A.TT z ∉ openRect A.MM := by
  obtain ⟨k, θ, hθ, rfl⟩ := A.exists_arc hz
  have h := A.arc_cases k hθ
  have hM := A.MM_pos
  simp only [closedRect, openRect, mem_setOf_eq, mem_Icc, mem_Ioo, abs_le, abs_lt]
  fin_cases k
  · obtain ⟨h1, -, h3, h4⟩ := h.1 rfl
    refine ⟨⟨⟨h3, h4.le⟩, by rw [h1]; exact ⟨le_refl _, zero_le_one⟩⟩, fun c => ?_⟩
    linarith [c.2.1]
  · obtain ⟨h1, -, h3, h4⟩ := h.2.1 rfl
    refine ⟨⟨by rw [h1]; constructor <;> linarith, h3, h4.le⟩, fun c => ?_⟩
    linarith [c.1.2]
  · obtain ⟨h1, -, h3, h4⟩ := h.2.2.1 rfl
    refine ⟨⟨⟨h3.le, h4⟩, by rw [h1]; exact ⟨zero_le_one, le_refl _⟩⟩, fun c => ?_⟩
    linarith [c.2.2]
  · obtain ⟨h1, -, h3, h4⟩ := h.2.2.2 rfl
    refine ⟨⟨by rw [h1]; constructor <;> linarith, h3.le, h4⟩, fun c => ?_⟩
    linarith [c.1.1]

lemma injOn_TT_sphere {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : A.TT z = A.TT w) : z = w := by
  obtain ⟨k, θ, hθ, rfl⟩ := A.exists_arc hz
  obtain ⟨k', θ', hθ', rfl⟩ := A.exists_arc hw
  have c := A.arc_cases k hθ
  have c' := A.arc_cases k' hθ'
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have hl := A.len_pos 1
  have hM := A.MM_pos
  have key : ∀ j : Fin 4, θ ∈ Ico (A.b j.castSucc) (A.b j.succ) →
      θ' ∈ Ico (A.b j.castSucc) (A.b j.succ) → A.uu j θ = A.uu j θ' → ex θ = ex θ' := by
    intro j h1 h2 he
    have : (A.hh j θ).re = (A.hh j θ').re := (div_left_inj' hl.ne').1 he
    rw [(A.strictMonoOn_hh j).injOn (Ico_subset_Icc_self h1) (Ico_subset_Icc_self h2) this]
  fin_cases k <;> fin_cases k'
  · obtain ⟨-, e, -, -⟩ := c.1 rfl
    obtain ⟨-, e', -, -⟩ := c'.1 rfl
    exact key 0 hθ hθ' (by linarith)
  · obtain ⟨p1, -, p3, p4⟩ := c.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.1 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.2.1 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.2.2 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.2.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.1 rfl
    exfalso; linarith
  · obtain ⟨-, e, -, -⟩ := c.2.1 rfl
    obtain ⟨-, e', -, -⟩ := c'.2.1 rfl
    exact key 1 hθ hθ' (by linarith)
  · obtain ⟨p1, -, p3, p4⟩ := c.2.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.2.1 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.2.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.2.2 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.2.2.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.1 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.2.2.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.1 rfl
    exfalso; linarith
  · obtain ⟨-, e, -, -⟩ := c.2.2.1 rfl
    obtain ⟨-, e', -, -⟩ := c'.2.2.1 rfl
    exact key 2 hθ hθ' (by linarith)
  · obtain ⟨p1, -, p3, p4⟩ := c.2.2.1 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.2.2 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.2.2.2 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.1 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.2.2.2 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.1 rfl
    exfalso; linarith
  · obtain ⟨p1, -, p3, p4⟩ := c.2.2.2 rfl
    obtain ⟨q1, -, q3, q4⟩ := c'.2.2.1 rfl
    exfalso; linarith
  · obtain ⟨-, e, -, -⟩ := c.2.2.2 rfl
    obtain ⟨-, e', -, -⟩ := c'.2.2.2 rfl
    exact key 3 hθ hθ' (by linarith)

lemma continuousOn_TT : ContinuousOn A.TT (closedBall 0 1) :=
  (((continuousOn_FS A.norm_pt4 A.injective_pt4).sub continuousOn_const).div_const _).sub
    continuousOn_const

lemma ball_sub_dom : ball (0 : ℂ) 1 ⊆ dom A.pt4 := fun z hz => by
  have h : ‖z‖ < 1 := by simpa using hz
  refine mem_dom_of_norm_le A.norm_pt4 h.le fun j e => ?_
  rw [e, A.norm_pt4] at h
  exact lt_irrefl _ h

lemma hasStrictDerivAt_TT {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasStrictDerivAt A.TT (gS A.pt4 z / (A.dir * A.len 1)) z := by
  have hd : ∀ w ∈ dom A.pt4, HasDerivAt A.TT (gS A.pt4 w / (A.dir * A.len 1)) w := fun w hw =>
    (((hasDerivAt_FS A.pt4 hw).sub_const _).div_const _).sub_const _
  have hF : DifferentiableOn ℂ A.TT (dom A.pt4) := fun w hw =>
    (hd w hw).differentiableAt.differentiableWithinAt
  have han := hF.analyticAt ((isOpen_dom A.pt4).mem_nhds (A.ball_sub_dom hz))
  have hs := han.hasStrictDerivAt
  rw [(hd z (A.ball_sub_dom hz)).deriv] at hs
  exact hs

lemma deriv_TT_ne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : gS A.pt4 z / (A.dir * A.len 1) ≠ 0 :=
  div_ne_zero (gS_ne_zero _ (A.ball_sub_dom hz)) (mul_ne_zero A.dir_ne_zero A.len_one_ne)

lemma map_nhds_TT {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : map A.TT (𝓝 z) = 𝓝 (A.TT z) :=
  (A.hasStrictDerivAt_TT hz).map_nhds_eq (A.deriv_TT_ne hz)

lemma no_max {c : ℂ} (hc : ‖c‖ = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (h : ∀ w ∈ ball (0 : ℂ) 1, (c * A.TT w).re ≤ (c * A.TT z).re) : False := by
  have h1 : A.TT '' ball 0 1 ∈ 𝓝 (A.TT z) := by
    rw [← A.map_nhds_TT hz]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  have h2 : Tendsto (fun e : ℝ => A.TT z + (e : ℂ) * conj c) (𝓝[>] 0) (𝓝 (A.TT z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun e : ℝ => A.TT z + (e : ℂ) * conj c := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨e, ⟨w, hw, he⟩, he0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  have hc1 : c * conj c = 1 := by rw [mul_conj, normSq_eq_norm_sq, hc]; simp
  have h3 := h w hw
  rw [he, mul_add, mul_left_comm, hc1, mul_one, add_re, ofReal_re] at h3
  have : (0 : ℝ) < e := he0
  linarith

lemma support {c : ℂ} (hc : ‖c‖ = 1) {r : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → (c * A.TT z).re ≤ r) :
    (∀ z ∈ closedBall (0 : ℂ) 1, (c * A.TT z).re ≤ r) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (c * A.TT z).re < r := by
  have hcont : ContinuousOn (fun z => (c * A.TT z).re) (closedBall 0 1) :=
    continuous_re.comp_continuousOn (continuousOn_const.mul A.continuousOn_TT)
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, (c * A.TT z).re ≤ r := by
    obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hcont
    have hmn : ‖m‖ = 1 := by
      refine le_antisymm (by simpa using hm) (not_lt.1 fun hlt => ?_)
      exact A.no_max hc (z := m) (by simpa using hlt)
        fun w hw => hmax (ball_subset_closedBall hw)
    exact fun z hz => le_trans (hmax hz) (h m hmn)
  refine ⟨h1, fun z hz => lt_of_le_of_ne (h1 z (ball_subset_closedBall hz)) fun e => ?_⟩
  exact A.no_max hc hz fun w hw => e ▸ h1 w (ball_subset_closedBall hw)

lemma TT_maps : MapsTo A.TT (closedBall 0 1) (closedRect A.MM) ∧
    MapsTo A.TT (ball 0 1) (openRect A.MM) := by
  have hb : ∀ z : ℂ, ‖z‖ = 1 → |(A.TT z).re| ≤ A.MM ∧ (A.TT z).im ∈ Icc (0 : ℝ) 1 :=
    fun z hz => (A.TT_boundary hz).1
  have s1 := A.support (c := 1) (by simp) (r := A.MM)
    fun z hz => by simpa using (abs_le.1 (hb z hz).1).2
  have s2 := A.support (c := -1) (by simp) (r := A.MM) fun z hz => by
    have := (abs_le.1 (hb z hz).1).1
    simp; linarith
  have s3 := A.support (c := -I) (by simp) (r := 1)
    fun z hz => by simpa using (hb z hz).2.2
  have s4 := A.support (c := I) (by simp) (r := 0)
    fun z hz => by simpa using (hb z hz).2.1
  constructor
  · intro z hz
    have a := s1.1 z hz; have b := s2.1 z hz; have c := s3.1 z hz; have d := s4.1 z hz
    simp at a b c d
    exact ⟨abs_le.2 ⟨by linarith, a⟩, d, c⟩
  · intro z hz
    have a := s1.2 z hz; have b := s2.2 z hz; have c := s3.2 z hz; have d := s4.2 z hz
    simp at a b c d
    exact ⟨abs_lt.2 ⟨by linarith, a⟩, d, c⟩

lemma convex_openRect (M : ℝ) : Convex ℝ (openRect M) := by
  have : openRect M = (reLm ⁻¹' Ioo (-M) M) ∩ (imLm ⁻¹' Ioo 0 1) := by
    ext z; simp [openRect, abs_lt]
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)

lemma isOpen_openRect (M : ℝ) : IsOpen (openRect M) :=
  (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
    (isOpen_Ioo.preimage continuous_im)

lemma half_mem_openRect {M : ℝ} (hM : 0 < M) : I / 2 ∈ openRect M := by
  refine ⟨by simpa using hM, ?_, ?_⟩ <;> simp <;> norm_num

/-- The interior is mapped one to one onto the open rectangle. -/
lemma bij_ball : InjOn A.TT (ball 0 1) ∧ openRect A.MM ⊆ A.TT '' ball 0 1 := by
  haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set f : closedBall (0 : ℂ) 1 → ℂ := fun x => A.TT x.1 with hf
  have hfc : Continuous f := A.continuousOn_TT.restrict
  have hpre : ∀ x : closedBall (0 : ℂ) 1, f x ∈ openRect A.MM ↔ x.1 ∈ ball (0 : ℂ) 1 := by
    intro x
    refine ⟨fun h => ?_, fun h => A.TT_maps.2 h⟩
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    rcases lt_or_eq_of_le hx with h' | h'
    · simpa using h'
    · exact absurd h (A.TT_boundary h').2
  have hloc : IsLocalHomeomorphOn f (f ⁻¹' openRect A.MM) := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro x hx
    have hx' : x.1 ∈ ball (0 : ℂ) 1 := (hpre x).1 hx
    set e := ((A.hasStrictDerivAt_TT hx').hasStrictFDerivAt_equiv
      (A.deriv_TT_ne hx')).toOpenPartialHomeomorph A.TT with he
    have hsrc : x.1 ∈ e.source :=
      ((A.hasStrictDerivAt_TT hx').hasStrictFDerivAt_equiv
        (A.deriv_TT_ne hx')).mem_toOpenPartialHomeomorph_source
    have hcoe : (e : ℂ → ℂ) = A.TT := rfl
    set U : Set (closedBall (0 : ℂ) 1) := Subtype.val ⁻¹' (e.source ∩ ball 0 1) with hU
    have hUo : IsOpen U := (e.open_source.inter isOpen_ball).preimage continuous_subtype_val
    refine ⟨U, hUo.mem_nhds ⟨hsrc, hx'⟩, ?_⟩
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hfc.comp continuous_subtype_val) ?_ ?_
    · intro a b hab
      refine Subtype.ext (Subtype.ext (e.injOn a.2.1 b.2.1 ?_))
      rw [hcoe]; exact hab
    · intro W hW
      have hW' : IsOpen (Subtype.val '' W) := hUo.isOpenMap_subtype_val W hW
      obtain ⟨G, hG, hGW⟩ := isOpen_induced_iff.1 hW'
      have hsub : ∀ y ∈ Subtype.val '' W, y.1 ∈ ball (0 : ℂ) 1 := by
        rintro _ ⟨a, -, rfl⟩
        exact a.2.2
      have himg : U.domRestrict f '' W = A.TT '' (G ∩ ball 0 1) := by
        ext y
        constructor
        · rintro ⟨a, ha, rfl⟩
          have hm : a.1 ∈ Subtype.val '' W := ⟨a, ha, rfl⟩
          have hmG : a.1 ∈ Subtype.val ⁻¹' G := by rw [hGW]; exact hm
          exact ⟨a.1.1, ⟨hmG, hsub _ hm⟩, rfl⟩
        · rintro ⟨z, ⟨hzG, hzb⟩, rfl⟩
          have hm : (⟨z, ball_subset_closedBall hzb⟩ : closedBall (0 : ℂ) 1) ∈ Subtype.val '' W := by
            rw [← hGW]; exact hzG
          obtain ⟨a, ha, hae⟩ := hm
          exact ⟨a, ha, show A.TT a.1.1 = A.TT z by rw [hae]⟩
      rw [himg, isOpen_iff_mem_nhds]
      rintro _ ⟨z, hz, rfl⟩
      rw [← A.map_nhds_TT hz.2]
      exact image_mem_map ((hG.inter isOpen_ball).mem_nhds hz)
  have cov := (IsCoveringMapOn.of_isLocalHomeomorphOn hfc hloc).isCoveringMap_restrictPreimage
  set p := (openRect A.MM).restrictPreimage f with hp
  have hne : (openRect A.MM).Nonempty := ⟨_, half_mem_openRect A.MM_pos⟩
  haveI : ContractibleSpace (openRect A.MM) := (convex_openRect _).contractibleSpace hne
  haveI : LocallyPathConnectedSpace (openRect A.MM) :=
    (isOpen_openRect _).locallyPathConnectedSpace
  have h0 : (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1) ∈ f ⁻¹' openRect A.MM :=
    (hpre _).2 (mem_ball_self one_pos)
  set e0 : f ⁻¹' openRect A.MM := ⟨_, h0⟩ with he0
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id (openRect A.MM)) (p e0) e0 rfl
  have hpF : ∀ w, p (F w) = w := fun w => congrFun hF w
  haveI : PreconnectedSpace (f ⁻¹' openRect A.MM) := by
    refine ⟨?_⟩
    have hind : Topology.IsInducing fun y : f ⁻¹' openRect A.MM => y.1.1 :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    rw [← hind.isPreconnected_image]
    have : (fun y : f ⁻¹' openRect A.MM => y.1.1) '' univ = ball (0 : ℂ) 1 := by
      ext z
      constructor
      · rintro ⟨y, -, rfl⟩
        exact (hpre _).1 y.2
      · intro hz
        exact ⟨⟨⟨z, ball_subset_closedBall hz⟩, (hpre _).2 hz⟩, mem_univ _, rfl⟩
    rw [this]
    exact (convex_ball _ _).isPreconnected
  have hFp : ∀ y, F (p y) = y := by
    set S := {y | F (p y) = y} with hS
    have hcl : IsClosed S := isClosed_eq (F.continuous.comp cov.continuous) continuous_id
    have hop : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨φ, hφ, hφp⟩ := cov.isLocalHomeomorph y
      have hopen : IsOpen (φ.source ∩ (fun y => F (p y)) ⁻¹' φ.source) :=
        φ.open_source.inter (φ.open_source.preimage (F.continuous.comp cov.continuous))
      have hy' : F (p y) = y := hy
      refine mem_of_superset (hopen.mem_nhds ⟨hφ, by rw [mem_preimage, hy']; exact hφ⟩) ?_
      intro z hz
      refine φ.injOn hz.2 hz.1 ?_
      rw [← hφp]
      exact hpF (p z)
    have : S = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨e0, hF0⟩
    exact fun y => show y ∈ S from this ▸ mem_univ y
  constructor
  · intro a ha b hb hab
    set a' : f ⁻¹' openRect A.MM :=
      ⟨⟨a, ball_subset_closedBall ha⟩, (hpre _).2 ha⟩
    set b' : f ⁻¹' openRect A.MM :=
      ⟨⟨b, ball_subset_closedBall hb⟩, (hpre _).2 hb⟩
    have h : p a' = p b' := Subtype.ext hab
    have := congrArg F h
    rw [hFp, hFp] at this
    exact congrArg (fun y : f ⁻¹' openRect A.MM => y.1.1) this
  · intro w hw
    refine ⟨(F ⟨w, hw⟩).1.1, (hpre _).1 (F ⟨w, hw⟩).2, ?_⟩
    exact congrArg Subtype.val (hpF ⟨w, hw⟩)

lemma injOn_TT : InjOn A.TT (closedBall 0 1) := by
  intro z hz w hw h
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  rcases lt_or_eq_of_le hz' with a | a <;> rcases lt_or_eq_of_le hw' with b | b
  · exact A.bij_ball.1 (by simpa using a) (by simpa using b) h
  · exact absurd (h ▸ A.TT_maps.2 (by simpa using a)) (A.TT_boundary b).2
  · exact absurd (h.symm ▸ A.TT_maps.2 (by simpa using b)) (A.TT_boundary a).2
  · exact A.injOn_TT_sphere a b h

lemma surj_TT : closedRect A.MM ⊆ A.TT '' closedBall 0 1 := by
  intro w hw
  have hcl : IsClosed (A.TT '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn A.continuousOn_TT).isClosed
  have hM := A.MM_pos
  have ht : Tendsto (fun t : ℝ => ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * (I / 2)) (𝓝[>] 0) (𝓝 w) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * (I / 2) := by fun_prop
    simpa using this.tendsto 0
  refine hcl.mem_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  refine image_mono ball_subset_closedBall (A.bij_ball.2 ?_)
  obtain ⟨h1, h2, h3⟩ := hw
  have h1' := abs_le.1 h1
  have hre : (((1 - t : ℝ) : ℂ) * w + (t : ℂ) * (I / 2)).re = (1 - t) * w.re := by simp
  have him : (((1 - t : ℝ) : ℂ) * w + (t : ℂ) * (I / 2)).im = (1 - t) * w.im + t / 2 := by
    simp; ring
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hre, abs_mul, abs_of_pos ht1]
    calc (1 - t) * |w.re| ≤ (1 - t) * A.MM := mul_le_mul_of_nonneg_left h1 ht1.le
      _ < A.MM := by nlinarith [ht.1]
  · rw [him]
    have := mul_nonneg ht1.le h2
    linarith [ht.1]
  · rw [him]
    have := mul_le_of_le_one_right ht1.le h3
    linarith [ht.1]

/-- The inverse of the map onto the rectangle. -/
lemma exists_inverse : ∃ S : ℂ → ℂ, ContinuousOn S (closedRect A.MM) ∧
    (∀ w ∈ closedRect A.MM, S w ∈ closedBall (0 : ℂ) 1 ∧ A.TT (S w) = w) ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, S (A.TT z) = z := by
  haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let T : closedBall (0 : ℂ) 1 → closedRect A.MM := fun x => ⟨A.TT x.1, A.TT_maps.1 x.2⟩
  have hT : Function.Bijective T := by
    refine ⟨fun a b h => Subtype.ext (A.injOn_TT a.2 b.2 (congrArg Subtype.val h)), fun w => ?_⟩
    obtain ⟨z, hz, h⟩ := A.surj_TT w.2
    exact ⟨⟨z, hz⟩, Subtype.ext h⟩
  have hTc : Continuous T := A.continuousOn_TT.restrict.subtype_mk _
  let E := Equiv.ofBijective T hT
  let h : closedBall (0 : ℂ) 1 ≃ₜ closedRect A.MM :=
    Continuous.homeoOfEquivCompactToT2 (f := E) hTc
  classical
  refine ⟨fun w => if hw : w ∈ closedRect A.MM then (h.symm ⟨w, hw⟩).1 else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (closedRect A.MM).domRestrict
        (fun w => if hw : w ∈ closedRect A.MM then (h.symm ⟨w, hw⟩).1 else 0)
        = fun w => (h.symm w).1 := by
      funext w
      exact dif_pos w.2
    rw [this]
    exact continuous_subtype_val.comp h.symm.continuous
  · intro w hw
    simp only [dif_pos hw]
    exact ⟨(h.symm ⟨w, hw⟩).2, congrArg Subtype.val (h.apply_symm_apply ⟨w, hw⟩)⟩
  · intro z hz
    have hm := A.TT_maps.1 hz
    simp only [dif_pos hm]
    have : h ⟨z, hz⟩ = ⟨A.TT z, hm⟩ := rfl
    rw [← this, h.symm_apply_apply]

end Angles

/-! ## The half plane seen from the disk -/

/-- The Cayley map of the disk onto the upper half plane. -/
def cay (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

def cc (z : ℂ) : Sph := if z = 1 then pole else pt (cay z)

lemma cc_of_ne {z : ℂ} (h : z ≠ 1) : cc z = pt (cay z) := if_neg h

lemma continuous_cc : Continuous cc := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : z = 1
  · subst h
    rw [continuousAt_iff_punctured_nhds]
    have h1 : cc 1 = pole := if_pos rfl
    rw [h1]
    have h2 : Tendsto cay (𝓝[≠] 1) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h3 : Tendsto (fun z : ℂ => ‖I * (1 + z)‖) (𝓝[≠] 1) (𝓝 2) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have : Continuous fun z : ℂ => ‖I * (1 + z)‖ := by fun_prop
        have := this.tendsto 1
        norm_num at this ⊢
        exact this
      have h4 : Tendsto (fun z : ℂ => ‖1 - z‖) (𝓝[≠] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
        · have : Continuous fun z : ℂ => ‖1 - z‖ := by fun_prop
          simpa using this.tendsto 1
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
      have := h3.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp h4)
      refine this.congr fun z => ?_
      simp [cay, norm_div, div_eq_mul_inv]
    have h5 : Tendsto (fun z : ℂ => pt (cay z)) (𝓝[≠] 1) (𝓝 pole) := by
      have h6 : Tendsto (fun w : ℂ => pt w) (cocompact ℂ) (𝓝 pole) := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      exact h6.comp h2
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (cc_of_ne hz).symm
  · have h1 : (fun w => pt (cay w)) =ᶠ[𝓝 z] cc := by
      filter_upwards [isOpen_ne.mem_nhds h] with w hw
      exact (cc_of_ne hw).symm
    refine ContinuousAt.congr ?_ h1
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (Ne.symm h))

lemma cay_inj {z w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1) (h : cay z = cay w) : z = w := by
  unfold cay at h
  rw [div_eq_div_iff (sub_ne_zero.2 (Ne.symm hz)) (sub_ne_zero.2 (Ne.symm hw))] at h
  have h2 : (2 * I) * (z - w) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))

lemma injective_cc : Function.Injective cc := by
  intro z w h
  by_cases hz : z = 1 <;> by_cases hw : w = 1
  · rw [hz, hw]
  · rw [cc_of_ne hw, cc, if_pos hz] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)
  · rw [cc_of_ne hz, cc, if_pos hw] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rw [cc_of_ne hz, cc_of_ne hw] at h
    exact cay_inj hz hw (OnePoint.coe_injective h)

lemma cay_im_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (cay z).im := by
  have h1 : z ≠ 1 := fun h => by rw [h, norm_one] at hz; exact lt_irrefl _ hz
  have hd : 0 < normSq (1 - z) := normSq_pos.2 (sub_ne_zero.2 (Ne.symm h1))
  have hn : normSq z < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have : (cay z).im = (1 - normSq z) / normSq (1 - z) := by
    rw [cay, div_im, ← sub_div]
    congr 1
    simp [normSq_apply]
    ring
  rw [this]
  exact div_pos (by linarith) hd

lemma cc_image_ball : cc '' ball 0 1 = half := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < 1 := by simpa using hz
    have h1 : z ≠ 1 := fun h => by rw [h, norm_one] at hz'; exact lt_irrefl _ hz'
    rw [cc_of_ne h1]
    exact ⟨cay z, cay_im_pos hz', rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : 0 < w.im := hw
    have hwI : w + I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    set z := (w - I) / (w + I) with hz
    have hlt : ‖z‖ < 1 := by
      rw [hz, norm_div, div_lt_one (norm_pos_iff.2 hwI)]
      have h : ‖w - I‖ ^ 2 < ‖w + I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
        simp
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
    have h1 : z ≠ 1 := fun h => by rw [h, norm_one] at hlt; exact lt_irrefl _ hlt
    refine ⟨z, by simpa using hlt, ?_⟩
    rw [cc_of_ne h1]
    congr 1
    have e1 : 1 - z = 2 * I / (w + I) := by rw [hz]; field_simp; ring
    have e2 : 1 + z = 2 * w / (w + I) := by rw [hz]; field_simp; ring
    rw [cay, e1, e2]
    have := I_ne_zero
    field_simp

lemma closure_half : closure half = cc '' closedBall 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rw [← cc_image_ball]
    exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image continuous_cc).isClosed
  · rw [← cc_image_ball, ← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image continuous_cc

/-- The angle of the real point `x`. -/
def ang (x : ℝ) : ℝ := Real.pi + 2 * Real.arctan x

lemma ang_mem (x : ℝ) : ang x ∈ Ioo 0 (2 * Real.pi) := by
  have h1 := Real.neg_pi_div_two_lt_arctan x
  have h2 := Real.arctan_lt_pi_div_two x
  unfold ang
  constructor <;> linarith

lemma strictMono_ang : StrictMono ang := fun x y h => by
  unfold ang
  linarith [Real.arctan_strictMono h]

lemma continuous_ang : Continuous ang := by
  unfold ang
  exact continuous_const.add (continuous_const.mul Real.continuous_arctan)

lemma ang_tan {θ : ℝ} (h : θ ∈ Ioo 0 (2 * Real.pi)) : ang (Real.tan ((θ - Real.pi) / 2)) = θ := by
  rw [ang, Real.arctan_tan (by linarith [h.1]) (by linarith [h.2])]
  ring

lemma ex_ang (x : ℝ) : ex (ang x) = ((x : ℂ) - I) / ((x : ℂ) + I) := by
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : ex (Real.arctan x) = (1 + (x : ℂ) * I) / (Real.sqrt (1 + x ^ 2) : ℂ) := by
    unfold ex
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    push_cast
    ring
  have h2 : ex (ang x) = -(ex (Real.arctan x) * ex (Real.arctan x)) := by
    have hpi : ex Real.pi = -1 := by unfold ex; exact exp_pi_mul_I
    rw [ang, two_mul, ex_add, ex_add, hpi]
    ring
  have hs2 : (Real.sqrt (1 + x ^ 2) : ℂ) * (Real.sqrt (1 + x ^ 2) : ℂ) = 1 + (x : ℂ) ^ 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  have hxI : (x : ℂ) + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have hxI' : (x : ℂ) - I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have hfac : 1 + (x : ℂ) ^ 2 = ((x : ℂ) + I) * ((x : ℂ) - I) := by
    linear_combination I_sq
  have hsq : (1 + (x : ℂ) * I) * (1 + (x : ℂ) * I) = -(((x : ℂ) - I) * ((x : ℂ) - I)) := by
    linear_combination ((x : ℂ) ^ 2 + 1) * I_sq
  rw [h2, h1, div_mul_div_comm, hs2, hsq, hfac, neg_div, neg_neg,
    mul_div_mul_right _ _ hxI']

lemma ex_ang_ne (x : ℝ) : ex (ang x) ≠ 1 := by
  have hxI : (x : ℂ) + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  rw [ex_ang, Ne, div_eq_one_iff_eq hxI]
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

lemma cc_ex_ang (x : ℝ) : cc (ex (ang x)) = realPt x := by
  rw [cc_of_ne (ex_ang_ne x), realPt]
  congr 1
  have hxI : (x : ℂ) + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have e1 : 1 - ex (ang x) = 2 * I / ((x : ℂ) + I) := by rw [ex_ang]; field_simp; ring
  have e2 : 1 + ex (ang x) = 2 * x / ((x : ℂ) + I) := by rw [ex_ang]; field_simp; ring
  rw [cay, e1, e2]
  have := I_ne_zero
  field_simp

lemma ang_image (x y : ℝ) (h : x ≤ y) : ang '' Icc x y = Icc (ang x) (ang y) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc h continuous_ang.continuousOn)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨strictMono_ang.monotone hu.1, strictMono_ang.monotone hu.2⟩

/-! ## The two bounds -/

lemma sq_lintegral_le {φ : ℝ → ℝ≥0∞} {s : Set ℝ} (hφ : AEMeasurable φ (volume.restrict s)) :
    (∫⁻ x in s, φ x) ^ 2 ≤ volume s * ∫⁻ x in s, φ x ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) Real.HolderConjugate.two_two hφ
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  have h2 : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ 2 = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h3 : ∀ y : ℝ≥0∞, y ^ (2 : ℝ) = y ^ 2 := fun y => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [h3] at h
  have := pow_le_pow_left' h 2
  rwa [mul_pow, h2, h2, mul_comm (∫⁻ x in s, φ x ^ 2)] at this

/-- Rengel: the width of a conformal rectangle is at least the square of the distance between its
two short sides divided by the area. -/
lemma rengel {P : ℂ → ℂ} {M l : ℝ} (hM : 0 < M) (hl : 0 ≤ l)
    (hd : DifferentiableOn ℂ P (openRect M)) (hc : ContinuousOn P (closedRect M))
    (hinj : InjOn P (openRect M))
    (hfar : ∀ y ∈ Ioo (0 : ℝ) 1, l ≤ dist (P ((-M : ℝ) + y * I)) (P ((M : ℝ) + y * I))) :
    ENNReal.ofReal (l ^ 2) ≤ ENNReal.ofReal (2 * M) * volume (P '' openRect M) := by
  have hO := Angles.isOpen_openRect M
  have hdc : ContinuousOn (deriv P) (openRect M) := (hd.deriv hO).continuousOn
  set φ : ℂ → ℝ≥0∞ := fun z => ‖deriv P z‖ₑ with hφ
  have hmem : ∀ x y : ℝ, x ∈ Ioo (-M) M → y ∈ Ioo (0 : ℝ) 1 → (x : ℂ) + y * I ∈ openRect M := by
    intro x y hx hy
    refine ⟨?_, ?_⟩
    · simpa [abs_lt] using hx
    · simpa using hy
  have hmemc : ∀ x y : ℝ, x ∈ Icc (-M) M → y ∈ Ioo (0 : ℝ) 1 → (x : ℂ) + y * I ∈ closedRect M := by
    intro x y hx hy
    refine ⟨?_, ?_⟩
    · simpa [abs_le] using hx
    · simpa using Ioo_subset_Icc_self hy
  have hline : ∀ y ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal l ≤ ∫⁻ x in Ioo (-M) M, φ (x + y * I) := by
    intro y hy
    have hs : ∀ s ∈ Ioo 0 M, ‖P ((s : ℝ) + y * I) - P ((-s : ℝ) + y * I)‖ₑ
        ≤ ∫⁻ x in Ioo (-M) M, φ (x + y * I) := by
      intro s hs
      have hsub : uIcc (-s) s ⊆ Ioo (-M) M := by
        rw [uIcc_of_le (by linarith [hs.1])]
        exact fun x hx => ⟨by linarith [hx.1, hs.2], by linarith [hx.2, hs.2]⟩
      have hder : ∀ x ∈ uIcc (-s) s, HasDerivAt (fun x : ℝ => P (x + y * I))
          (deriv P (x + y * I)) x := by
        intro x hx
        have h1 : HasDerivAt P (deriv P (x + y * I)) ((x : ℂ) + y * I) :=
          (hd.differentiableAt (hO.mem_nhds (hmem x y (hsub hx) hy))).hasDerivAt
        have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) + y * I) 1 x := by
          simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)
        have := h1.comp x h2
        simpa [Function.comp_def] using this
      have hcont : ContinuousOn (fun x : ℝ => deriv P (x + y * I)) (uIcc (-s) s) :=
        hdc.comp (by fun_prop) fun x hx => hmem x y (hsub hx) hy
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable,
        intervalIntegral.integral_of_le (by linarith [hs.1])]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_set ?_)
      intro x hx
      exact hsub (by rw [uIcc_of_le (by linarith [hs.1])]; exact Ioc_subset_Icc_self hx)
    have hlim : Tendsto (fun s : ℝ => ‖P ((s : ℝ) + y * I) - P ((-s : ℝ) + y * I)‖ₑ) (𝓝[<] M)
        (𝓝 ‖P ((M : ℝ) + y * I) - P ((-M : ℝ) + y * I)‖ₑ) := by
      have hcl : ContinuousOn (fun s : ℝ => P ((s : ℝ) + y * I) - P ((-s : ℝ) + y * I))
          (Icc 0 M) := by
        refine (hc.comp (by fun_prop) fun s hs => hmemc s y ⟨by linarith [hs.1], hs.2⟩ hy).sub
          (hc.comp (by fun_prop) fun s hs => hmemc (-s) y ⟨by linarith [hs.2], by linarith [hs.1]⟩ hy)
      have h1 := hcl M (right_mem_Icc.2 hM.le)
      have h2 : Tendsto (fun s : ℝ => P ((s : ℝ) + y * I) - P ((-s : ℝ) + y * I)) (𝓝[<] M)
          (𝓝 (P ((M : ℝ) + y * I) - P ((-M : ℝ) + y * I))) := by
        refine h1.mono_left (nhdsWithin_le_iff.2 ?_)
        exact mem_of_superset (Ioo_mem_nhdsLT hM) Ioo_subset_Icc_self
      exact h2.enorm
    have h3 := le_of_tendsto hlim (show ∀ᶠ s in 𝓝[<] M, _ by
      filter_upwards [Ioo_mem_nhdsLT hM] with t ht using hs t ht)
    refine le_trans ?_ h3
    rw [← ofReal_norm_eq_enorm, ← dist_eq_norm, dist_comm]
    exact ENNReal.ofReal_le_ofReal (hfar y hy)
  have hmeas : Measurable φ := (measurable_deriv P).enorm
  have hsq : ∀ y ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (l ^ 2)
      ≤ ENNReal.ofReal (2 * M) * ∫⁻ x in Ioo (-M) M, φ (x + y * I) ^ 2 := by
    intro y hy
    have h1 := pow_le_pow_left' (hline y hy) 2
    rw [ENNReal.ofReal_pow hl]
    refine h1.trans ((sq_lintegral_le ?_).trans_eq ?_)
    · exact (hmeas.comp (by fun_prop)).aemeasurable
    · rw [Real.volume_Ioo]
      congr 2
      ring
  have hint : ENNReal.ofReal (l ^ 2)
      ≤ ENNReal.ofReal (2 * M) * ∫⁻ z in openRect M, φ z ^ 2 := by
    have h1 : ENNReal.ofReal (l ^ 2) ≤ ∫⁻ y in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * M) * ∫⁻ x in Ioo (-M) M, φ (x + y * I) ^ 2 := by
      have h2 := setLIntegral_mono' (μ := volume) measurableSet_Ioo hsq
      simpa [Real.volume_Ioo] using h2
    refine h1.trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hpre : measurableEquivRealProd.symm ⁻¹' openRect M = Ioo (-M) M ×ˢ Ioo (0 : ℝ) 1 := by
      ext q
      simp [openRect, measurableEquivRealProd_symm_apply, abs_lt]
    rw [← hmp.setLIntegral_comp_preimage_emb measurableEquivRealProd.symm.measurableEmbedding,
      hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
    · refine lintegral_congr fun y => lintegral_congr fun x => ?_
      have : measurableEquivRealProd.symm (x, y) = (x : ℂ) + y * I := by
        rw [measurableEquivRealProd_symm_apply]
        exact mk_eq_add_mul_I _ _
      rw [this]
    · exact ((hmeas.pow_const 2).comp measurableEquivRealProd.symm.measurable).aemeasurable
  refine hint.trans_eq ?_
  congr 1
  have harea := lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) (s := openRect M)
    (f := P) (f' := fun z => (fderiv ℂ P z).restrictScalars ℝ) hO.measurableSet
    (fun z hz => ((hd.differentiableAt (hO.mem_nhds hz)).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) hinj
  rw [← harea]
  refine setLIntegral_congr_fun hO.measurableSet fun z _ => ?_
  have hdet : ((fderiv ℂ P z).restrictScalars ℝ).det = ‖deriv P z‖ ^ 2 := by
    change LinearMap.det ((fderiv ℂ P z : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring,
      normSq_eq_norm_sq]
    rfl
  change ‖deriv P z‖ₑ ^ 2 = ENNReal.ofReal |((fderiv ℂ P z).restrictScalars ℝ).det|
  rw [hdet, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm_eq_enorm]

/-- Schwarz: the derivative at the centre of a conformal strip is at least `π / 2` times the distance
to the boundary. -/
lemma schwarz {P : ℂ → ℂ} {M : ℝ} {D : Set ℂ} (hM : 0 < M) (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    (hd : DifferentiableOn ℂ P (openRect M)) (hinj : InjOn P (openRect M))
    (himg : P '' openRect M = D) :
    Real.pi / 2 * infDist (P (I / 2)) Dᶜ ≤ ‖deriv P (I / 2)‖ := by
  have hO := Angles.isOpen_openRect M
  have h0 : I / 2 ∈ openRect M := Angles.half_mem_openRect hM
  set Q : ℂ → ℂ := Function.invFunOn P (openRect M) with hQ
  have hQP : ∀ z ∈ openRect M, Q (P z) = z := fun z hz =>
    hinj.leftInvOn_invFunOn hz
  have hQm : ∀ w ∈ D, Q w ∈ openRect M ∧ P (Q w) = w := by
    intro w hw
    rw [← himg] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have hne : ∀ z ∈ openRect M, deriv P z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hO hd hinj hz
  have hQd : ∀ z ∈ openRect M, HasDerivAt Q (deriv P z)⁻¹ (P z) := by
    intro z hz
    have hs : HasStrictDerivAt P (deriv P z) z := (hd.analyticAt (hO.mem_nhds hz)).hasStrictDerivAt
    refine (hs.to_local_left_inverse (g := Q) (hne z hz) ?_).hasDerivAt
    filter_upwards [hO.mem_nhds hz] with w hw using hQP w hw
  set w0 := P (I / 2) with hw0
  have hw0D : w0 ∈ D := himg ▸ mem_image_of_mem P h0
  set r := infDist w0 Dᶜ with hr
  have hr0 : 0 < r := by
    refine (hD.isClosed_compl.notMem_iff_infDist_pos hDc).1 ?_
    simpa using hw0D
  have hball : ball w0 r ⊆ D := by
    have := ball_infDist_subset_compl (x := w0) (s := Dᶜ)
    rwa [compl_compl] at this
  set e : ℂ → ℂ := fun z => Complex.exp ((Real.pi : ℂ) * (z - I / 2)) with he
  set τ : ℂ → ℂ := fun z => (e z - 1) / (e z + 1) with hτ
  have hre : ∀ z ∈ openRect M, 0 < (e z).re := by
    intro z hz
    have him : ((Real.pi : ℂ) * (z - I / 2)).im = Real.pi * (z.im - 1 / 2) := by
      simp [mul_im]
    simp only [he, exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    rw [him]
    have hπ := Real.pi_pos
    constructor
    · nlinarith [hz.2.1]
    · nlinarith [hz.2.2]
  have hne1 : ∀ z ∈ openRect M, e z + 1 ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp at this
    linarith [hre z hz]
  have hτ1 : ∀ z ∈ openRect M, ‖τ z‖ < 1 := by
    intro z hz
    have h := hre z hz
    rw [hτ]
    dsimp only
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne1 z hz))]
    have h2 : ‖e z - 1‖ ^ 2 < ‖e z + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      simp
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  have he0 : e (I / 2) = 1 := by simp [he]
  have hτ0 : τ (I / 2) = 0 := by simp [hτ, he0]
  have hτd : ∀ z ∈ openRect M, DifferentiableAt ℂ τ z := by
    intro z hz
    have h1 : DifferentiableAt ℂ e z := by rw [he]; fun_prop
    exact (h1.sub_const 1).div (h1.add_const 1) (hne1 z hz)
  have hτ' : HasDerivAt τ ((Real.pi : ℂ) / 2) (I / 2) := by
    have h1 : HasDerivAt e (Real.pi : ℂ) (I / 2) := by
      have h2 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * (z - I / 2)) (Real.pi : ℂ) (I / 2) := by
        simpa using ((hasDerivAt_id (I / 2)).sub_const (I / 2)).const_mul (Real.pi : ℂ)
      have h3 := h2.cexp
      simp only [sub_self, mul_zero, Complex.exp_zero, one_mul] at h3
      exact h3
    have := (h1.sub_const 1).div (h1.add_const 1) (hne1 _ h0)
    refine this.congr_deriv ?_
    rw [he0]
    ring
  set u : ℂ → ℂ := fun v => w0 + (r : ℂ) * v with hu
  have huD : ∀ v ∈ ball (0 : ℂ) 1, u v ∈ D := by
    intro v hv
    refine hball ?_
    have hv' : ‖v‖ < 1 := by simpa using hv
    rw [mem_ball, dist_eq_norm, hu]
    dsimp only
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_lt_of_lt_one_right hr0 hv'
  have hud : ∀ v, HasDerivAt u (r : ℂ) v := fun v => by
    simpa [hu] using ((hasDerivAt_id v).const_mul (r : ℂ)).const_add w0
  set h : ℂ → ℂ := fun v => τ (Q (u v)) with hh
  have hu0 : u 0 = w0 := by simp [hu]
  have hQ0 : Q w0 = I / 2 := hQP _ h0
  have hh0 : h 0 = 0 := by simp [hh, hu0, hQ0, hτ0]
  have hhd : DifferentiableOn ℂ h (ball 0 1) := by
    intro v hv
    refine DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨hz, hPz⟩ := hQm _ (huD v hv)
    have h1 : DifferentiableAt ℂ Q (u v) := by
      have := (hQd _ hz).differentiableAt
      rwa [hPz] at this
    exact (hτd _ hz).comp v (h1.comp v (hud v).differentiableAt)
  have hmaps : MapsTo h (ball 0 1) (closedBall (h 0) 1) := by
    intro v hv
    rw [hh0, mem_closedBall_zero_iff]
    exact (hτ1 _ (hQm _ (huD v hv)).1).le
  have hbound := Complex.norm_deriv_le_div_of_mapsTo_ball hhd hmaps one_pos
  have hder : HasDerivAt h ((Real.pi : ℂ) / 2 * ((deriv P (I / 2))⁻¹ * r)) 0 := by
    have h1 : HasDerivAt Q (deriv P (I / 2))⁻¹ (u 0) := by rw [hu0]; exact hQd _ h0
    have h2 := h1.comp 0 (hud 0)
    have h3 : HasDerivAt τ ((Real.pi : ℂ) / 2) ((Q ∘ u) 0) := by
      rw [Function.comp_apply, hu0, hQ0]; exact hτ'
    exact h3.comp 0 h2
  rw [hder.deriv, norm_mul, norm_mul, norm_inv, norm_div, norm_real, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hr0.le, RCLike.norm_ofNat,
    div_one] at hbound
  have hn : 0 < ‖deriv P (I / 2)‖ := norm_pos_iff.2 (hne _ h0)
  have h5 := mul_le_mul_of_nonneg_left hbound hn.le
  rw [mul_one] at h5
  refine le_trans (le_of_eq ?_) h5
  field_simp

/-! ## The chart -/

theorem exists_rectChart {f : SphereMap} {D : Set ℂ} (hf : Extended f half (pt '' D))
    (hinj : InjOn f (closure half)) {R l : ℝ} (hD : D ⊆ closedBall 0 R)
    {x0 x1 x2 x3 : ℝ} (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (hl : 0 < l)
    (hfar : ∀ u ∈ Icc x1 x2, ∀ v ∈ Iic x0 ∪ Ici x3, l ≤ dist (edge f u) (edge f v)) :
    ∃ (M : ℝ) (P : ℂ → ℂ), l ^ 2 / (Real.pi * R ^ 2) ≤ 2 * M ∧
      DifferentiableOn ℂ P (openRect M) ∧ ContinuousOn P (closedRect M) ∧
      InjOn P (closedRect M) ∧ P '' openRect M = D ∧
      P '' {z | z.im = 0 ∧ |z.re| ≤ M} = edge f '' Icc x0 x1 ∧
      P '' {z | z.im = 1 ∧ |z.re| ≤ M} = edge f '' Icc x2 x3 ∧
      Real.pi / 2 * infDist (P (I / 2)) Dᶜ ≤ ‖deriv P (I / 2)‖ := by
  obtain ⟨⟨⟨-, hreg, hbij, -, hholo⟩, hcont⟩, -⟩ := And.intro hf (trivial : True)
  let A : Angles :=
    { a := ![ang x0, ang x1, ang x2, ang x3]
      h01 := strictMono_ang h01
      h12 := strictMono_ang h12
      h23 := strictMono_ang h23
      h30 := by
        show ang x3 < ang x0 + 2 * Real.pi
        linarith [(ang_mem x3).2, (ang_mem x0).1] }
  have a0 : A.a 0 = ang x0 := rfl
  have a1 : A.a 1 = ang x1 := rfl
  have a2 : A.a 2 = ang x2 := rfl
  have a3 : A.a 3 = ang x3 := rfl
  have hM := A.MM_pos
  obtain ⟨S, hSc, hS, hST⟩ := A.exists_inverse
  have hopen_closed : openRect A.MM ⊆ closedRect A.MM := fun z hz =>
    ⟨hz.1.le, Ioo_subset_Icc_self hz.2⟩
  -- the chart on the closed disk
  have hK : IsClosed (pt '' closedBall (0 : ℂ) R) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hmapsf : MapsTo f (closure half) (pt '' closedBall (0 : ℂ) R) := by
    have h1 := MapsTo.closure_of_continuousOn hbij.mapsTo hcont
    exact fun x hx => closure_minimal (image_mono hD) hK (h1 hx)
  have hcc : MapsTo cc (closedBall 0 1) (closure half) := by
    rw [closure_half]; exact mapsTo_image _ _
  set g : ℂ → ℂ := fun z => value (f (cc z)) with hg
  have hgf : ∀ z ∈ closedBall (0 : ℂ) 1, f (cc z) = pt (g z) := by
    intro z hz
    obtain ⟨w, -, hw⟩ := hmapsf (hcc hz)
    have : g z = w := by simp only [hg]; rw [← hw]; rfl
    rw [this, hw]
  have hgc : ContinuousOn g (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z => f (cc z)) (closedBall 0 1) z :=
      (hcont.comp continuous_cc.continuousOn hcc) z hz
    have h2 : ContinuousAt value (f (cc z)) := by
      rw [hgf z hz]
      refine OnePoint.continuousAt_coe.2 ?_
      exact continuousAt_id
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => f (cc z)) h2 h1
  have hginj : InjOn g (closedBall 0 1) := by
    intro z hz w hw h
    refine injective_cc (hinj (hcc hz) (hcc hw) ?_)
    rw [hgf z hz, hgf w hw, h]
  set P : ℂ → ℂ := fun w => g (S w) with hP
  have hPc : ContinuousOn P (closedRect A.MM) := hgc.comp hSc fun w hw => (hS w hw).1
  have hPinj : InjOn P (closedRect A.MM) := by
    intro v hv w hw h
    have := hginj (hS v hv).1 (hS w hw).1 h
    rw [← (hS v hv).2, ← (hS w hw).2, this]
  have hSopen : ∀ w ∈ openRect A.MM, S w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    obtain ⟨h1, h2⟩ := hS w (hopen_closed hw)
    have h3 : ‖S w‖ ≤ 1 := by simpa using h1
    rcases lt_or_eq_of_le h3 with h | h
    · simpa using h
    · exact absurd (h2.symm ▸ hw) (A.TT_boundary h).2
  have hSd : ∀ w ∈ openRect A.MM, DifferentiableAt ℂ S w := by
    intro w hw
    have hO := Angles.isOpen_openRect A.MM
    have hb := hSopen w hw
    have hat : ContinuousAt S w :=
      hSc.continuousAt (mem_of_superset (hO.mem_nhds hw) hopen_closed)
    have h1 : HasDerivAt A.TT (gS A.pt4 (S w) / (A.dir * A.len 1)) (S w) :=
      (A.hasStrictDerivAt_TT hb).hasDerivAt
    refine (h1.of_local_left_inverse hat (A.deriv_TT_ne hb) ?_).differentiableAt
    filter_upwards [hO.mem_nhds hw] with y hy using (hS y (hopen_closed hy)).2
  have hb1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 1 := by
    intro z hz h
    rw [h] at hz
    simp at hz
  have hmemhalf : ∀ z ∈ ball (0 : ℂ) 1, pt (cay z) ∈ half := by
    intro z hz
    rw [← cc_of_ne (hb1 z hz), ← cc_image_ball]
    exact mem_image_of_mem _ hz
  have hgd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ g z := by
    intro z hz
    have h1 : f (pt (cay z)) ≠ pole := by
      rw [← cc_of_ne (hb1 z hz), hgf z (ball_subset_closedBall hz)]
      exact OnePoint.coe_ne_infty _
    have h2 := hholo _ (hmemhalf z hz) h1
    have h3 : DifferentiableAt ℂ cay z := by
      unfold cay
      exact DifferentiableAt.div (by fun_prop) (by fun_prop)
        (sub_ne_zero.2 (Ne.symm (hb1 z hz)))
    refine (h2.comp z h3).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    simp only [hg, cc_of_ne (hb1 y hy)]
    rfl
  have hPd : DifferentiableOn ℂ P (openRect A.MM) := fun w hw =>
    ((hgd _ (hSopen w hw)).comp w (hSd w hw)).differentiableWithinAt
  have hPimg : P '' openRect A.MM = D := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      have hb := hSopen w hw
      have h1 : f (cc (S w)) ∈ pt '' D := by
        rw [cc_of_ne (hb1 _ hb)]
        exact hbij.mapsTo (hmemhalf _ hb)
      rw [hgf _ (ball_subset_closedBall hb)] at h1
      obtain ⟨y, hy, he⟩ := h1
      rw [hP]
      show g (S w) ∈ D
      rw [← OnePoint.coe_injective he]
      exact hy
    · intro y hy
      obtain ⟨x, hx, hfx⟩ := hbij.surjOn (mem_image_of_mem pt hy)
      rw [← cc_image_ball] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hz' := ball_subset_closedBall hz
      refine ⟨A.TT z, A.TT_maps.2 hz, ?_⟩
      rw [hP]
      dsimp only
      rw [hST z hz']
      rw [hgf z hz'] at hfx
      exact OnePoint.coe_injective hfx
  -- the sides
  have hgang : ∀ u : ℝ, g (ex (ang u)) = edge f u := fun u => by
    simp only [hg, cc_ex_ang, edge]
  have hexball : ∀ θ : ℝ, ex θ ∈ closedBall (0 : ℂ) 1 := fun θ => by simp [norm_ex]
  have hside : ∀ (s : Set ℝ) (E : Set ℂ), A.TT '' (ex '' s) = E → P '' E = g '' (ex '' s) := by
    intro s E hE
    rw [← hE, image_image]
    refine image_congr fun z hz => ?_
    obtain ⟨θ, -, rfl⟩ := hz
    rw [hP]
    dsimp only
    rw [hST _ (hexball θ)]
  have hsidex : ∀ u v : ℝ, u ≤ v → g '' (ex '' Icc (ang u) (ang v)) = edge f '' Icc u v := by
    intro u v huv
    rw [← ang_image u v huv, image_image, image_image]
    exact image_congr fun x _ => hgang x
  have hbottom : A.TT '' (ex '' Icc (ang x0) (ang x1)) = {z | z.im = 0 ∧ |z.re| ≤ A.MM} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      have hc : θ ∈ Icc (A.a 0) (A.a 1) := hθ
      have h := A.uu_bounds0 hc
      rw [mem_setOf_eq, A.TT_arc0 hc, ofReal_im, ofReal_re]
      exact ⟨rfl, abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    · rintro z ⟨hzi, hzr⟩
      have h1 := abs_le.1 hzr
      have hlo : (A.TT (ex (A.a 0))).re = -A.MM := by
        rw [A.TT_arc0 (left_mem_Icc.2 A.h01.le), ofReal_re]
        have : A.uu 0 (A.a 0) = 0 := by
          have := A.hh_left 0
          have e : A.b (0 : Fin 4).castSucc = A.a 0 := rfl
          rw [e] at this
          rw [Angles.uu, this, zero_div]
        rw [this, zero_sub]
      have hhi : (A.TT (ex (A.a 1))).re = A.MM := by
        rw [A.TT_arc0 (right_mem_Icc.2 A.h01.le), ofReal_re]
        have : A.uu 0 (A.a 1) = 2 * A.MM := by
          have e : A.b (0 : Fin 4).succ = A.a 1 := rfl
          have : (A.hh 0 (A.a 1)).re = A.len 0 := by rw [Angles.len, e]
          rw [Angles.uu, this, Angles.MM]
          field_simp
        rw [this]; ring
      have hco : ContinuousOn (fun θ => (A.TT (ex θ)).re) (Icc (A.a 0) (A.a 1)) :=
        continuous_re.comp_continuousOn
          (A.continuousOn_TT.comp continuous_ex.continuousOn fun θ _ => hexball θ)
      obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc A.h01.le hco
        (show z.re ∈ Icc _ _ by rw [hlo, hhi]; exact h1)
      refine ⟨ex θ, mem_image_of_mem _ hθ, Complex.ext he ?_⟩
      rw [A.TT_arc0 hθ, ofReal_im, hzi]
  have htop : A.TT '' (ex '' Icc (ang x2) (ang x3)) = {z | z.im = 1 ∧ |z.re| ≤ A.MM} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      have hc : θ ∈ Icc (A.a 2) (A.a 3) := hθ
      have h := A.uu_bounds2 hc
      rw [mem_setOf_eq, A.TT_arc2 hc]
      simp only [add_im, ofReal_im, I_im, zero_add, add_re, ofReal_re, I_re, add_zero, true_and]
      exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
    · rintro z ⟨hzi, hzr⟩
      have h1 := abs_le.1 hzr
      have hlo : (A.TT (ex (A.a 2))).re = A.MM := by
        rw [A.TT_arc2 (left_mem_Icc.2 A.h23.le)]
        have : A.uu 2 (A.a 2) = 0 := by
          have := A.hh_left 2
          have e : A.b (2 : Fin 4).castSucc = A.a 2 := rfl
          rw [e] at this
          rw [Angles.uu, this, zero_div]
        simp [this]
      have hhi : (A.TT (ex (A.a 3))).re = -A.MM := by
        rw [A.TT_arc2 (right_mem_Icc.2 A.h23.le)]
        have : A.uu 2 (A.a 3) = 2 * A.MM := by
          have e : A.b (2 : Fin 4).succ = A.a 3 := rfl
          have : (A.hh 2 (A.a 3)).re = A.len 2 := by rw [Angles.len, e]
          rw [Angles.uu, this, A.len_two_three.1, Angles.MM]
          field_simp
        simp [this]; ring
      have hco : ContinuousOn (fun θ => (A.TT (ex θ)).re) (Icc (A.a 2) (A.a 3)) :=
        continuous_re.comp_continuousOn
          (A.continuousOn_TT.comp continuous_ex.continuousOn fun θ _ => hexball θ)
      obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc' A.h23.le hco
        (show z.re ∈ Icc _ _ by rw [hlo, hhi]; exact h1)
      refine ⟨ex θ, mem_image_of_mem _ hθ, Complex.ext he ?_⟩
      rw [A.TT_arc2 hθ, hzi]
      simp
  -- the two short sides are far apart
  have hfarθ : ∀ u ∈ Icc x1 x2, ∀ θ ∈ Icc (ang x3) (ang x0 + 2 * Real.pi),
      l ≤ dist (edge f u) (g (ex θ)) := by
    intro u hu
    have hcl : IsClosed {θ : ℝ | l ≤ dist (edge f u) (g (ex θ))} :=
      isClosed_le continuous_const (continuous_const.dist
        (hgc.comp_continuous continuous_ex hexball))
    have h3 := (ang_mem x3).2
    have h0 := (ang_mem x0).1
    have hlow : ∀ θ ∈ Ico (ang x3) (2 * Real.pi), l ≤ dist (edge f u) (g (ex θ)) := by
      intro θ hθ
      have hm : θ ∈ Ioo 0 (2 * Real.pi) := ⟨lt_of_lt_of_le (ang_mem x3).1 hθ.1, hθ.2⟩
      have ht := ang_tan hm
      have hv : x3 ≤ Real.tan ((θ - Real.pi) / 2) := strictMono_ang.le_iff_le.1 (by
        rw [ht]; exact hθ.1)
      rw [← ht, hgang]
      exact hfar u hu _ (Or.inr hv)
    intro θ hθ
    rcases lt_trichotomy θ (2 * Real.pi) with c | c | c
    · exact hlow θ ⟨hθ.1, c⟩
    · have h1 : closure (Ico (ang x3) (2 * Real.pi))
          ⊆ {θ : ℝ | l ≤ dist (edge f u) (g (ex θ))} := closure_minimal hlow hcl
      rw [closure_Ico h3.ne] at h1
      exact h1 ⟨hθ.1, c.le⟩
    · have hm : θ - 2 * Real.pi ∈ Ioo 0 (2 * Real.pi) :=
        ⟨by linarith, by linarith [hθ.2, (ang_mem x0).2]⟩
      have ht := ang_tan hm
      have hv : Real.tan ((θ - 2 * Real.pi - Real.pi) / 2) ≤ x0 := strictMono_ang.le_iff_le.1 (by
        rw [ht]; linarith [hθ.2])
      have he : ex θ = ex (θ - 2 * Real.pi) := by
        conv_lhs => rw [show θ = (θ - 2 * Real.pi) + 2 * Real.pi by ring]
        rw [ex_add_two_pi]
      rw [he, ← ht, hgang]
      exact hfar u hu _ (Or.inl hv)
  have hRengel : ∀ y ∈ Ioo (0 : ℝ) 1,
      l ≤ dist (P ((-A.MM : ℝ) + y * I)) (P ((A.MM : ℝ) + y * I)) := by
    intro y hy
    have hr : A.TT (ex (A.a 1)) = (A.MM : ℂ) ∧ A.TT (ex (A.a 2)) = (A.MM : ℂ) + I := by
      constructor
      · rw [A.TT_arc1 (left_mem_Icc.2 A.h12.le)]
        have : A.uu 1 (A.a 1) = 0 := by
          have := A.hh_left 1
          have e : A.b (1 : Fin 4).castSucc = A.a 1 := rfl
          rw [e] at this
          rw [Angles.uu, this, zero_div]
        simp [this]
      · rw [A.TT_arc1 (right_mem_Icc.2 A.h12.le)]
        have : A.uu 1 (A.a 2) = 1 := by
          have e : A.b (1 : Fin 4).succ = A.a 2 := rfl
          have : (A.hh 1 (A.a 2)).re = A.len 1 := by rw [Angles.len, e]
          rw [Angles.uu, this, div_self (A.len_pos 1).ne']
        simp [this]
    have hl3 : A.TT (ex (A.a 3)) = -(A.MM : ℂ) + I ∧
        A.TT (ex (A.a 0 + 2 * Real.pi)) = -(A.MM : ℂ) := by
      constructor
      · rw [A.TT_arc3 (left_mem_Icc.2 A.h30.le)]
        have : A.uu 3 (A.a 3) = 0 := by
          have := A.hh_left 3
          have e : A.b (3 : Fin 4).castSucc = A.a 3 := rfl
          rw [e] at this
          rw [Angles.uu, this, zero_div]
        simp [this]
      · rw [A.TT_arc3 (right_mem_Icc.2 A.h30.le)]
        have : A.uu 3 (A.a 0 + 2 * Real.pi) = 1 := by
          have e : A.b (3 : Fin 4).succ = A.a 0 + 2 * Real.pi := rfl
          have : (A.hh 3 (A.a 0 + 2 * Real.pi)).re = A.len 3 := by rw [Angles.len, e]
          rw [Angles.uu, this, A.len_two_three.2, div_self (A.len_pos 1).ne']
        simp [this]
    have hcoI : ∀ s : Set ℝ, ContinuousOn (fun θ => (A.TT (ex θ)).im) s := fun s =>
      continuous_im.comp_continuousOn
        (A.continuousOn_TT.comp continuous_ex.continuousOn fun θ _ => hexball θ)
    obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc A.h12.le (hcoI _)
      (show y ∈ Icc _ _ by rw [hr.1, hr.2]; simpa using Ioo_subset_Icc_self hy)
    obtain ⟨θ', hθ', he'⟩ := intermediate_value_Icc' A.h30.le (hcoI _)
      (show y ∈ Icc _ _ by rw [hl3.1, hl3.2]; simpa using Ioo_subset_Icc_self hy)
    have hR : A.TT (ex θ) = (A.MM : ℂ) + y * I := by
      have h1 : (A.TT (ex θ)).re = A.MM := by rw [A.TT_arc1 hθ]; simp
      exact Complex.ext (by rw [h1]; simp) (by rw [show (A.TT (ex θ)).im = y from he]; simp)
    have hL : A.TT (ex θ') = ((-A.MM : ℝ) : ℂ) + y * I := by
      have h1 : (A.TT (ex θ')).re = -A.MM := by rw [A.TT_arc3 hθ']; simp
      exact Complex.ext (by rw [h1]; simp) (by rw [show (A.TT (ex θ')).im = y from he']; simp)
    have hPR : P ((A.MM : ℝ) + y * I) = g (ex θ) := by
      rw [hP]; dsimp only; rw [← hR, hST _ (hexball θ)]
    have hPL : P ((-A.MM : ℝ) + y * I) = g (ex θ') := by
      rw [hP]; dsimp only; rw [← hL, hST _ (hexball θ')]
    have hθx : θ ∈ ang '' Icc x1 x2 := by rw [ang_image _ _ h12.le]; exact hθ
    obtain ⟨u, hu, rfl⟩ := hθx
    rw [hPR, hPL, hgang, dist_comm]
    exact hfarθ u hu θ' hθ'
  -- the two bounds
  have hPinjo : InjOn P (openRect A.MM) := hPinj.mono hopen_closed
  have harea : l ^ 2 ≤ 2 * A.MM * (Real.pi * R ^ 2) := by
    have h1 := rengel hM hl.le hPd hPc hPinjo hRengel
    rw [hPimg] at h1
    have hR : 0 ≤ R := by
      have hmem : P (I / 2) ∈ D := hPimg ▸ mem_image_of_mem P (Angles.half_mem_openRect hM)
      exact le_trans (norm_nonneg _) (by simpa using hD hmem)
    have h2 : volume D ≤ ENNReal.ofReal (Real.pi * R ^ 2) := by
      refine (measure_mono hD).trans_eq ?_
      rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have h3 := h1.trans (mul_le_mul' le_rfl h2)
    rw [← ENNReal.ofReal_mul (by positivity)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have hDopen : IsOpen D := by
    have : D = pt ⁻¹' (pt '' D) := (preimage_image_eq _ OnePoint.coe_injective).symm
    rw [this]
    exact hreg.1.preimage OnePoint.continuous_coe
  have hDc : Dᶜ.Nonempty := by
    refine ⟨((|R| + 1 : ℝ) : ℂ), fun h => ?_⟩
    have := hD h
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith [le_abs_self R]
  refine ⟨A.MM, P, ?_, hPd, hPc, hPinj, hPimg, ?_, ?_,
    schwarz hM hDopen hDc hPd hPinjo hPimg⟩
  · rcases eq_or_lt_of_le (show 0 ≤ Real.pi * R ^ 2 by positivity) with h | h
    · rw [← h, div_zero]; positivity
    · rwa [div_le_iff₀ h]
  · rw [hside _ _ hbottom, hsidex _ _ h01.le]
  · rw [hside _ _ htop, hsidex _ _ h23.le]

end IGBlueprint.Lib.N11_4RectChart

#print axioms IGBlueprint.Lib.N11_4RectChart.exists_rectChart
