import IGBlueprint.Lib.N14_1FinTrcFwdGat

/-!
# The forward comparison: the derivative at the centre of the gate

`Th a` is the gate in the half plane whose cut is `[-1, 1]`: the rectangle `|re| < 4 a`, `0 < im < 1` goes onto a half annulus in
Joukowski coordinates, and `re` increases towards the cut. `centre`: the lower bound of the derivative at its centre.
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

/-- The coordinates `w` of the gate. -/
def Wh (a : ℝ) (z : ℂ) : ℂ := -Complex.exp (π * (4 * a - z))

/-- The gate at the cut `[-1, 1]`. -/
def Th (a : ℝ) (z : ℂ) : ℂ := J (Wh a z)

theorem Wh_norm (a : ℝ) (z : ℂ) : ‖Wh a z‖ = Real.exp (π * (4 * a - z.re)) := by
  unfold Wh
  rw [norm_neg, Complex.norm_exp]
  congr 1
  rw [Complex.re_ofReal_mul]; simp

theorem Wh_im (a : ℝ) (z : ℂ) : (Wh a z).im = Real.exp (π * (4 * a - z.re)) * Real.sin (π * z.im) := by
  unfold Wh
  rw [Complex.neg_im, Complex.exp_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp

theorem Wh_mem {a : ℝ} {z : ℂ} (h1 : z.re ≤ 4 * a) (h2 : z.im ∈ Icc 0 1) : Wh a z ∈ Ex := by
  refine ⟨?_, ?_⟩
  · rw [Wh_norm]; exact Real.one_le_exp (mul_nonneg Real.pi_pos.le (by linarith))
  · rw [Wh_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h2.1)
      (by nlinarith [Real.pi_pos, h2.2]))

theorem Wh_ne (a : ℝ) (z : ℂ) : Wh a z ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)

theorem J_norm {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖J w‖ ≤ ‖w‖ := by
  unfold J
  rw [norm_div, Complex.norm_two]
  have h1 := norm_add_le w w⁻¹
  have h2 : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  linarith

theorem J_deriv {w : ℂ} (hw : w ≠ 0) : HasDerivAt J ((1 - (w ^ 2)⁻¹) / 2) w := by
  exact (((hasDerivAt_id w).add (hasDerivAt_inv hw)).div_const 2).congr_deriv (by ring)

theorem Wh_deriv (a : ℝ) (z : ℂ) : HasDerivAt (Wh a) (-π * Wh a z) z := by
  have h1 : HasDerivAt (fun z : ℂ => (π : ℂ) * (4 * a - z)) (π * (0 - 1)) z :=
    ((hasDerivAt_const z (4 * (a : ℂ))).sub (hasDerivAt_id z)).const_mul _
  exact h1.cexp.neg.congr_deriv (by unfold Wh; ring)

theorem Th_deriv (a : ℝ) (z : ℂ) : HasDerivAt (Th a) (-π * (Wh a z - (Wh a z)⁻¹) / 2) z := by
  have h0 := Wh_ne a z
  refine ((J_deriv h0).comp z (Wh_deriv a z)).congr_deriv ?_
  field_simp

/-- **A steep point near one of the rails.** The sign `σ` says on which side the function is `0`. -/
theorem hot (hΦ : Sem Φ) (hu : Tfn u E) {B τ η σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ) (hB : ∀ z, ‖fderiv ℝ u z‖ ≤ B)
    (hB0 : 0 < B) (hη : 0 < η) (hη1 : η < 1) (hηE : η * (E / (τ / 2)) ≤ 1 / 16)
    (h0 : ∀ x ∈ Ioo 1 (Real.exp τ), ext u (Φ (realPt (σ * x))) = 0)
    (h1 : ∀ x ∈ Ioo 1 (Real.exp τ), ext u (Φ (realPt (-(σ * x)))) = 1) :
    ∃ z : ℂ, Real.sinh (τ / 2) * Real.sin η ≤ z.im ∧ ‖z‖ ≤ Real.exp τ ∧ 1 / (2 * π * B * Real.exp τ) ≤ ‖deriv (localCoord Φ) z‖ ∧
      localCoord Φ z ∈ tsupport u := by
  have hπ := Real.pi_pos
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨a, b, hab, hba, hr⟩ : ∃ a b : ℝ, a < b ∧ b - a = τ / 2 ∧ ∀ t ∈ Ioo a b, σ * t ∈ Ioo (τ / 2) τ := by
    rcases hσ with rfl | rfl
    · exact ⟨τ / 2, τ, by linarith, by ring, fun t ht => by simpa using ht⟩
    · exact ⟨-τ, -(τ / 2), by linarith, by ring, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  set W : ℂ → ℂ := fun s => σ * Complex.exp (σ * s) with hW
  have Wn : ∀ s, ‖W s‖ = Real.exp (σ * s.re) := fun s => by
    simp only [hW]; rw [norm_mul, hσa, one_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  have Wi : ∀ s, (W s).im = Real.exp (σ * s.re) * Real.sin s.im := fun s => by
    simp only [hW]
    rw [Complex.im_ofReal_mul, Complex.exp_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rcases hσ with rfl | rfl <;> simp
  have W0 : ∀ s, W s ≠ 0 := fun s => mul_ne_zero (by rw [← norm_pos_iff, hσa]; exact one_pos) (Complex.exp_ne_zero _)
  have Wx : ∀ s : ℂ, s.re ∈ Ioo a b → s.im ∈ Icc 0 π → W s ∈ Ex := fun s h2 h3 => by
    refine ⟨by rw [Wn]; exact Real.one_le_exp (by linarith [(hr _ h2).1]), ?_⟩
    rw [Wi]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h3.1 h3.2)
  have Wd : ∀ s, HasDerivAt W (σ * W s) s := fun s => by
    have h2 : HasDerivAt (fun s : ℂ => (σ : ℂ) * s) (σ * 1) s := (hasDerivAt_id s).const_mul _
    exact ((h2.cexp).const_mul (σ : ℂ)).congr_deriv (by simp only [hW]; ring)
  have Wp : ∀ s ∈ bx a b, 0 < (J (W s)).im := fun s hs => by
    refine (J_pos (Wx s hs.1 (Ioo_subset_Icc_self hs.2))).2 ⟨?_, ?_⟩
    · rw [Wn]; exact Real.one_lt_exp_iff.2 (by linarith [(hr _ hs.1).1])
    · rw [Wi]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hs.2.1 hs.2.2)
  have Jd : ∀ s, HasDerivAt (fun s => J (W s)) (σ * (W s - (W s)⁻¹) / 2) s := fun s => by
    refine ((J_deriv (W0 s)).comp s (Wd s)).congr_deriv ?_
    have := W0 s
    field_simp
  have hG : DifferentiableOn ℂ (fun s => localCoord Φ (J (W s))) (bx a b) :=
    hΦ.diff.comp (fun s _ => (Jd s).differentiableAt.differentiableWithinAt) Wp
  have hi : InjOn (fun s => localCoord Φ (J (W s))) (bx a b) := fun s hs s' hs' e => by
    have h2 := J_inj (Wx s hs.1 (Ioo_subset_Icc_self hs.2)) (Wx s' hs'.1 (Ioo_subset_Icc_self hs'.2)) (injL hΦ (Wp s hs) (Wp s' hs') e)
    have h3 := mul_left_cancel₀ (show (σ : ℂ) ≠ 0 by rw [← norm_pos_iff, hσa]; exact one_pos) h2
    have e1 := congrArg Complex.log h3
    have im1 : ∀ s : ℂ, s.im ∈ Ioo 0 π → -π < ((σ : ℂ) * s).im ∧ ((σ : ℂ) * s).im ≤ π := fun s hs => by
      rw [Complex.im_ofReal_mul]
      rcases hσ with rfl | rfl
      · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [Complex.log_exp (im1 s hs.2).1 (im1 s hs.2).2, Complex.log_exp (im1 s' hs'.2).1 (im1 s' hs'.2).2] at e1
    exact mul_left_cancel₀ (show (σ : ℂ) ≠ 0 by rw [← norm_pos_iff, hσa]; exact one_pos) e1
  -- the ends of a line
  have hcont : ∀ t ∈ Ioo a b, ContinuousOn (fun y : ℝ => ext u (Φ (pt (J (W ⟨t, y⟩))))) (Icc 0 π) := fun t ht => by
    have h2 : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
    have h3 : Continuous fun y : ℝ => J (W ⟨t, y⟩) :=
      (continuous_iff_continuousAt.2 fun s => (Jd s).continuousAt).comp h2
    exact hu.cont.comp_continuousOn (hΦ.cont.comp (OnePoint.continuous_coe.comp h3).continuousOn fun y hy =>
      closed_pt (J_up (Wx ⟨t, y⟩ ht hy)))
  have hin : ∀ t ∈ Ioo a b, ∀ y ∈ Ioo 0 π, ext u (Φ (pt (J (W ⟨t, y⟩)))) = u (localCoord Φ (J (W ⟨t, y⟩))) :=
    fun t ht y hy => ext_eq hΦ (Wp ⟨t, y⟩ ⟨ht, hy⟩)
  have hend : ∀ t ∈ Ioo a b, ∃ x ∈ Ioo 1 (Real.exp τ), J (W ⟨t, 0⟩) = ((σ * x : ℝ) : ℂ) ∧ J (W ⟨t, π⟩) = ((-(σ * x) : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨r1, r2⟩ := hr t ht
    refine ⟨Real.cosh (σ * t), ⟨Real.one_lt_cosh.2 (by linarith), ?_⟩, ?_, ?_⟩
    · rw [Real.cosh_eq]
      have h2 : Real.exp (-(σ * t)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      have h3 : Real.exp (σ * t) < Real.exp τ := Real.exp_lt_exp.2 r2
      have h4 : 1 < Real.exp τ := Real.one_lt_exp_iff.2 hτ
      linarith
    · have e1 : W ⟨t, 0⟩ = ((σ * Real.exp (σ * t) : ℝ) : ℂ) := by
        have : (⟨t, 0⟩ : ℂ) = (t : ℂ) := rfl
        simp only [hW, this]; push_cast; rfl
      rw [e1]; unfold J
      rw [Real.cosh_eq, Real.exp_neg]
      rcases hσ with rfl | rfl <;> push_cast <;> ring
    · have e1 : W ⟨t, π⟩ = ((-(σ * Real.exp (σ * t)) : ℝ) : ℂ) := by
        have h2 : (⟨t, π⟩ : ℂ) = (t : ℂ) + π * Complex.I := by apply Complex.ext <;> simp
        have h3 : Complex.exp (σ * ((t : ℂ) + π * Complex.I)) = -Complex.exp (σ * t) := by
          rw [mul_add, Complex.exp_add]
          rcases hσ with rfl | rfl
          · simp
          · push_cast
            rw [show (-1 : ℂ) * (π * Complex.I) = -(π * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
        simp only [hW, h2, h3]; push_cast; ring
      rw [e1]; unfold J
      rw [Real.cosh_eq, Real.exp_neg]
      rcases hσ with rfl | rfl <;> push_cast <;> ring
  have l0 : ∀ t ∈ Ioo a b, Tendsto (fun y : ℝ => u (localCoord Φ (J (W ⟨t, y⟩)))) (𝓝[>] 0) (𝓝 0) := fun t ht => by
    obtain ⟨x, hx, e1, -⟩ := hend t ht
    have h2 : Tendsto (fun y : ℝ => ext u (Φ (pt (J (W ⟨t, y⟩))))) (𝓝[Icc 0 π] 0) (𝓝 (ext u (Φ (pt (J (W ⟨t, 0⟩)))))) :=
      hcont t ht 0 ⟨le_rfl, hπ.le⟩
    rw [e1, show pt ((σ * x : ℝ) : ℂ) = realPt (σ * x) from rfl, h0 x hx] at h2
    refine (h2.mono_left (nhdsWithin_le_of_mem ?_)).congr' ?_
    · exact mem_of_superset (Ioo_mem_nhdsGT hπ) Ioo_subset_Icc_self
    · filter_upwards [Ioo_mem_nhdsGT hπ] with y hy using hin t ht y hy
  have l1 : ∀ t ∈ Ioo a b, Tendsto (fun y : ℝ => u (localCoord Φ (J (W ⟨t, y⟩)))) (𝓝[<] π) (𝓝 1) := fun t ht => by
    obtain ⟨x, hx, -, e1⟩ := hend t ht
    have h2 : Tendsto (fun y : ℝ => ext u (Φ (pt (J (W ⟨t, y⟩))))) (𝓝[Icc 0 π] π) (𝓝 (ext u (Φ (pt (J (W ⟨t, π⟩)))))) :=
      hcont t ht π ⟨hπ.le, le_rfl⟩
    rw [e1, show pt ((-(σ * x) : ℝ) : ℂ) = realPt (-(σ * x)) from rfl, h1 x hx] at h2
    refine (h2.mono_left (nhdsWithin_le_of_mem ?_)).congr' ?_
    · exact mem_of_superset (Ioo_mem_nhdsLT hπ) Ioo_subset_Icc_self
    · filter_upwards [Ioo_mem_nhdsLT hπ] with y hy using hin t ht y hy
  obtain ⟨t, ht, y, hy, d1, d2⟩ := steep hG hi hu.smooth hu.supp hu.cost hab hB hB0 hη hη1 (by rwa [hba]) l0 l1
  have hy' : y ∈ Ioo 0 π := ⟨hη.trans hy.1, by linarith [hy.2]⟩
  obtain ⟨r1, r2⟩ := hr t ht
  have hs : (⟨t, y⟩ : ℂ) ∈ bx a b := ⟨ht, hy'⟩
  have hn : ‖W ⟨t, y⟩‖ = Real.exp (σ * t) := Wn _
  have hn1 : 1 ≤ ‖W ⟨t, y⟩‖ := (Wx _ ht (Ioo_subset_Icc_self hy')).1
  have hn2 : ‖W ⟨t, y⟩‖ ≤ Real.exp τ := by rw [hn]; exact Real.exp_le_exp.2 r2.le
  refine ⟨J (W ⟨t, y⟩), ?_, (J_norm hn1).trans hn2, ?_, d2⟩
  · have e1 : (J (W ⟨t, y⟩)).im = Real.sinh (σ * t) * Real.sin y := by
      rw [J_im, hn, Wi, Real.sinh_eq, Real.exp_neg]
      have := (Real.exp_pos (σ * t)).ne'
      field_simp
    rw [e1]
    have s1 : Real.sinh (τ / 2) ≤ Real.sinh (σ * t) := Real.sinh_le_sinh.2 r1.le
    have s2 : 0 ≤ Real.sinh (τ / 2) := Real.sinh_nonneg_iff.2 (by linarith)
    have s3 : Real.sin η ≤ Real.sin y := by
      rcases le_total y (π / 2) with h2 | h2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 hy.1.le
      · rw [← Real.sin_pi_sub y]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hy.2])
    exact mul_le_mul s1 s3 (Real.sin_nonneg_of_nonneg_of_le_pi hη.le (by linarith [Real.pi_gt_three])) (s2.trans s1)
  · have h2 := ((hΦ.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (Wp _ hs))).hasDerivAt.comp (⟨t, y⟩ : ℂ) (Jd _)).deriv
    have h3 : ‖(σ : ℂ) * (W ⟨t, y⟩ - (W ⟨t, y⟩)⁻¹) / 2‖ ≤ Real.exp τ := by
      rw [norm_div, norm_mul, hσa, one_mul, Complex.norm_two]
      have h4 := norm_sub_le (W ⟨t, y⟩) (W ⟨t, y⟩)⁻¹
      have h5 : ‖(W ⟨t, y⟩)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn1
      linarith
    rw [show (fun s => localCoord Φ (J (W s))) = localCoord Φ ∘ fun s => J (W s) from rfl, h2, norm_mul] at d1
    have h6 := d1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    have hE := Real.exp_pos τ
    rw [div_le_iff₀ (by positivity)] at h6 ⊢
    linarith

/-- The centre of a rectangle. -/
def mid : ℂ := Complex.I / 2

theorem Wh_mid (a : ℝ) : Wh a mid = Real.exp (4 * π * a) * Complex.I := by
  unfold Wh mid
  have : (π : ℂ) * (4 * a - Complex.I / 2) = ((4 * π * a : ℝ) : ℂ) + -(π / 2 * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, Complex.ofReal_exp]
  ring

/-- **The derivative at the centre of the gate** is not small, uniformly in the chart. -/
theorem centre {E B ρ τ a : ℝ} (hE : 0 ≤ E) (hB0 : 0 < B) (hρ : 0 ≤ ρ) (hτ : 0 < τ) (ha : 0 < a) : ∃ c : ℝ, 0 < c ∧
    ∀ (Φ : SphereMap) (u : ℂ → ℝ) (σ : ℝ), Sem Φ → Tfn u E → (∀ z, ‖fderiv ℝ u z‖ ≤ B) → (∀ z ∈ tsupport u, ‖z‖ ≤ ρ) →
      (σ = 1 ∨ σ = -1) → (∀ x ∈ Ioo 1 (Real.exp τ), ext u (Φ (realPt (σ * x))) = 0) →
      (∀ x ∈ Ioo 1 (Real.exp τ), ext u (Φ (realPt (-(σ * x)))) = 1) →
      c ≤ ‖deriv (localCoord Φ ∘ Th a) mid‖ / ‖(localCoord Φ ∘ Th a) mid‖ := by
  have hπ := Real.pi_pos
  obtain ⟨η, h1, h2, h3⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η * (E / (τ / 2)) ≤ 1 / 16 := by
    set Q := E / (τ / 2)
    have hQ : 0 ≤ Q := by positivity
    refine ⟨1 / (16 * (Q + 1)), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set T := 4 * π * a with hT
  have hT0 : 0 < T := by positivity
  set m := min (Real.sinh (τ / 2) * Real.sin η) (Real.sinh T) with hm
  have hm0 : 0 < m := lt_min (mul_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_gt_three])))
    (Real.sinh_pos_iff.2 hT0)
  set K := max (Real.exp τ) (Real.exp T) with hK
  have hK0 : 0 < K := lt_max_of_lt_left (Real.exp_pos _)
  obtain ⟨C, hC, hch⟩ := chain m K hm0
  set s := 1 / (2 * π * B * Real.exp τ) with hs
  have hs0 : 0 < s := by positivity
  refine ⟨s / C / (ρ + 2 * K * C * (s / C)), by positivity, fun Φ u σ hΦ hu hB hsup hσ i0 i1 => ?_⟩
  obtain ⟨z₀, a1, a2, a3, a4⟩ := hot hΦ hu hσ hτ hB hB0 h1 h2 h3 i0 i1
  set c := Th a mid with hc
  have hw : ‖Wh a mid‖ = Real.exp T := by rw [Wh_norm]; congr 1; simp [mid]; ring
  have hwi : (Wh a mid).im = Real.exp T := by
    rw [Wh_mid, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hw1 : 1 ≤ ‖Wh a mid‖ := by rw [hw]; exact Real.one_le_exp hT0.le
  have c1 : c.im = Real.sinh T := by
    rw [hc]; unfold Th
    rw [J_im, hw, hwi, Real.sinh_eq, Real.exp_neg]
    have := (Real.exp_pos T).ne'
    field_simp
  have c2 : ‖c‖ ≤ K := ((J_norm hw1).trans hw.le).trans (le_max_right _ _)
  have cH : 0 < c.im := by rw [c1]; exact Real.sinh_pos_iff.2 hT0
  have b1 : ∀ z : ℂ, m ≤ z.im → ‖z‖ ≤ K → ‖deriv (localCoord Φ) z‖ ≤ C * ‖deriv (localCoord Φ) c‖ := fun z h5 h6 =>
    hch _ hΦ.diff (injL hΦ) z c h5 (by rw [c1]; exact min_le_right _ _) h6 c2
  have z1 : m ≤ z₀.im := (min_le_left _ _).trans a1
  have z2 : ‖z₀‖ ≤ K := a2.trans (le_max_left _ _)
  set X := ‖deriv (localCoord Φ) c‖ with hX
  have x1 : s / C ≤ X := by
    rw [div_le_iff₀ hC]; have := b1 z₀ z1 z2; linarith
  have x0 : 0 < s / C := by positivity
  -- the value at the centre
  have v1 : ‖localCoord Φ c - localCoord Φ z₀‖ ≤ C * X * ‖c - z₀‖ := by
    have hcv : Convex ℝ ({z : ℂ | m ≤ z.im} ∩ closedBall 0 K) := by
      refine Convex.inter ?_ (convex_closedBall _ _)
      exact convex_halfSpace_im_ge m
    refine hcv.norm_image_sub_le_of_norm_deriv_le (f := localCoord Φ) (fun z hz =>
      hΦ.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hm0.trans_le hz.1))) (fun z hz => b1 z hz.1 (by simpa using hz.2))
      ⟨z1, by simpa using z2⟩ ⟨by show m ≤ c.im; rw [c1]; exact min_le_right _ _, by simpa using c2⟩
  have v2 : ‖localCoord Φ c‖ ≤ ρ + 2 * K * C * X := by
    have h5 := norm_sub_norm_le (localCoord Φ c) (localCoord Φ z₀)
    have h6 := hsup _ a4
    have h7 : ‖c - z₀‖ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith)
    have h8 : C * X * ‖c - z₀‖ ≤ C * X * (2 * K) := mul_le_mul_of_nonneg_left h7 (mul_nonneg hC.le (norm_nonneg _))
    linarith
  have v0 : 0 < ‖localCoord Φ c‖ := by
    rw [norm_pos_iff]; intro h5
    have h6 : 0 < (localCoord Φ c).im := hΦ.mapsH cH
    rw [h5] at h6; simp at h6
  have e1 : ‖deriv (localCoord Φ ∘ Th a) mid‖ = X * ‖-π * (Wh a mid - (Wh a mid)⁻¹) / 2‖ := by
    rw [((hΦ.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds cH)).hasDerivAt.comp mid (Th_deriv a mid)).deriv, norm_mul]
  have e2 : 1 ≤ ‖-(π : ℂ) * (Wh a mid - (Wh a mid)⁻¹) / 2‖ := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_two]
    have h5 : (Wh a mid - (Wh a mid)⁻¹).im = Real.exp T + Real.exp (-T) := by
      rw [Complex.sub_im, Complex.inv_im, Complex.normSq_eq_norm_sq, hw, hwi, Real.exp_neg]
      have := (Real.exp_pos T).ne'
      field_simp; ring
    have h6 := (le_abs_self _).trans (Complex.abs_im_le_norm (Wh a mid - (Wh a mid)⁻¹))
    rw [h5] at h6
    have h7 : 1 ≤ Real.exp T := Real.one_le_exp hT0.le
    have h8 := Real.exp_pos (-T)
    nlinarith [Real.pi_gt_three]
  have e3 : X ≤ ‖deriv (localCoord Φ ∘ Th a) mid‖ := by rw [e1]; exact le_mul_of_one_le_right (norm_nonneg _) e2
  show _ ≤ _ / ‖localCoord Φ c‖
  rw [div_le_div_iff₀ (by positivity) v0]
  have h9 : s / C * ‖localCoord Φ c‖ ≤ X * (ρ + 2 * K * C * (s / C)) := by
    have h10 : s / C * ‖localCoord Φ c‖ ≤ s / C * (ρ + 2 * K * C * X) := mul_le_mul_of_nonneg_left v2 x0.le
    have h11 : s / C * ρ ≤ X * ρ := mul_le_mul_of_nonneg_right x1 hρ
    linarith
  exact h9.trans (mul_le_mul_of_nonneg_right e3 (by positivity))

end IGBlueprint.Lib.N14_1FinTrcFwd
