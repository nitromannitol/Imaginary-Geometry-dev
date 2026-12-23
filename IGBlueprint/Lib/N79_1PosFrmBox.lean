import IGBlueprint.Lib.N79_2Cover
import QuantumZipper.Proofs.GFF.K3.Conformal

/-!
# `RemainderStep` of 79.1: the plane estimate at an edge

`compact_edge`: a compact part of the annulus keeps a distance from the edges in the coordinate of the strip.
`box_bound`: a function which is 0 somewhere on every horizontal line has a small integral over a box, by its energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint.Lib.N79_2 (Cover strip isOpen_strip)

variable {s : ℝ} {E σ : ℂ → ℂ}

theorem open_image (hE : Cover s E σ) {V : Set ℂ} (hV : IsOpen V) (hVs : V ⊆ strip s) : IsOpen (E '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, hr, hsub, hi⟩ := hE.exists_ball (hVs hw)
  have ho : IsOpen (ball w r ∩ V) := isOpen_ball.inter hV
  have h1 := QuantumZipper.CA.isOpen_image_of_injOn' ho (hE.diff.mono (inter_subset_left.trans hsub)) (hi.mono inter_subset_left)
  exact mem_of_superset (h1.mem_nhds (mem_image_of_mem E ⟨mem_ball_self hr, hw⟩)) (image_mono inter_subset_right)

theorem re_eq (hE : Cover s E σ) {w w' : ℂ} (hw : w ∈ strip s) (hw' : w' ∈ strip s) (h : E w = E w') : w'.re = w.re := by
  obtain ⟨j, hj⟩ := hE.inj w hw w' hw' h
  rw [hj, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem compact_edge (hE : Cover s E σ) {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ E '' strip s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ strip s, E w ∈ K → ε < w.re ∧ w.re < s - ε := by
  set V : ℕ → Set ℂ := fun n => {w | 1 / ((n : ℝ) + 1) < w.re ∧ w.re < s - 1 / ((n : ℝ) + 1)} with hV
  have hp : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hVo : ∀ n, IsOpen (V n) := fun n =>
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hVs : ∀ n, V n ⊆ strip s := fun n w hw => ⟨(hp n).trans hw.1, by linarith [hw.2, hp n]⟩
  have hmono : Monotone V := fun n k h w hw => by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (n : ℝ) ≤ k := by exact_mod_cast h
      linarith
    exact ⟨h1.trans_lt hw.1, by linarith [hw.2]⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => E '' V n) (fun n => open_image hE (hVo n) (hVs n)) (fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hKs hz
    have h1 : 0 < w.re := hw.1
    have h2 : 0 < s - w.re := by have : w.re < s := hw.2; linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h1 h2)
    exact mem_iUnion.2 ⟨n, w, ⟨hn.trans_le (min_le_left _ _), by linarith [hn.trans_le (min_le_right w.re (s - w.re))]⟩, rfl⟩)
    (Monotone.directed_le fun n k h => image_mono (hmono h))
  refine ⟨_, hp n, fun w hw hwK => ?_⟩
  obtain ⟨v, hv, e⟩ := hn hwK
  rw [re_eq hE (hVs n hv) hw e]
  exact hv

/-- The point `x + i y`. -/
def at_ (x y : ℝ) : ℂ := x + y * Complex.I

@[simp] theorem at_re (x y : ℝ) : (at_ x y).re = x := by simp [at_]
@[simp] theorem at_im (x y : ℝ) : (at_ x y).im = y := by simp [at_]

theorem line_bound {g : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D) (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g D) {a b y : ℝ}
    (hs : ∀ t ∈ uIcc a b, at_ t y ∈ D) (h0 : g (at_ a y) = 0) {T : Set ℝ} (hT : uIcc a b ⊆ T) :
    ‖g (at_ b y)‖ₑ ≤ ∫⁻ t in T, ‖fderiv ℝ g (at_ t y)‖ₑ := by
  have hc : Continuous fun t : ℝ => at_ t y := by unfold at_; fun_prop
  have hder : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => g (at_ t y)) (fderiv ℝ g (at_ t y) 1) t := fun t ht => by
    have h1 : HasFDerivAt g (fderiv ℝ g (at_ t y)) (at_ t y) :=
      ((hg.contDiffAt (hD.mem_nhds (hs t ht))).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => at_ t y) 1 t := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const _
    exact h1.comp_hasDerivAt t h2
  have hcd : ContinuousOn (fun t : ℝ => fderiv ℝ g (at_ t y) 1) (uIcc a b) :=
    ((hg.continuousOn_fderiv_of_isOpen hD (by simp)).comp hc.continuousOn hs).clm_apply continuousOn_const
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcd.intervalIntegrable
  rw [h0, sub_zero] at h1
  rw [← h1]
  rw [Real.enorm_eq_ofReal_abs, intervalIntegral.abs_integral_eq_abs_integral_uIoc, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono_set (uIoc_subset_uIcc.trans hT)).trans (lintegral_mono fun t => ?_)
  have h2 := (fderiv ℝ g (at_ t y)).le_opNorm (1 : ℂ)
  rw [norm_one, mul_one] at h2
  exact enorm_le_iff_norm_le.2 h2

theorem fub {F : ℂ → ℝ≥0∞} {X J : Set ℝ} (hF : AEMeasurable F (volume.restrict (X ×ℂ J))) :
    ∫⁻ w in X ×ℂ J, F w = ∫⁻ y in J, ∫⁻ x in X, F (at_ x y) := by
  have hm := Complex.volume_preserving_equiv_real_prod.symm
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have h1 : Complex.measurableEquivRealProd.symm ⁻¹' (X ×ℂ J) = X ×ˢ J := by
    ext p; simp [Complex.mem_reProdIm, Complex.measurableEquivRealProd]
  have h2 := hm.setLIntegral_comp_preimage_emb he F (X ×ℂ J)
  have hr := hm.restrict_preimage_emb he (X ×ℂ J)
  rw [h1] at h2 hr
  rw [← h2, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have e : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = at_ p.1 p.2 := fun p => by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hr
  have h3 := lintegral_prod_symm _ (hF.comp_quasiMeasurePreserving hr.quasiMeasurePreserving)
  simp only [Function.comp_apply, e] at h3 ⊢
  exact h3

theorem vol_box (X J : Set ℝ) : volume (X ×ℂ J) = volume X * volume J := by
  rw [← Measure.prod_prod, ← Measure.volume_eq_prod]
  have h1 : X ×ℂ J = Complex.measurableEquivRealProd ⁻¹' (X ×ˢ J) := by
    ext p; simp [Complex.mem_reProdIm, Complex.measurableEquivRealProd]
  rw [h1]
  exact Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv _

theorem sq_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℝ≥0∞} (hG : AEMeasurable G μ) :
    (∫⁻ w, G w ∂μ) ^ 2 ≤ μ univ * ∫⁻ w, G w ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (f := fun _ => 1) (g := G) aemeasurable_const hG
  simp only [Pi.mul_apply, one_mul, lintegral_const, ENNReal.rpow_two, one_pow] at h
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- **Box estimate.** -/
theorem box_bound {g : ℂ → ℝ} {X T J : Set ℝ} (hTo : IsOpen T) (hJ : IsOpen J) (hXT : X ⊆ T) (hX : MeasurableSet X)
    (hXf : volume X ≠ ⊤) (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (T ×ℂ J))
    (h : ∀ y ∈ J, ∀ x ∈ X, ∃ x', g (at_ x' y) = 0 ∧ uIcc x' x ⊆ T) :
    (∫⁻ w in X ×ℂ J, ‖g w‖ₑ) ^ 2 ≤ volume X ^ 2 * (volume T * volume J) * ∫⁻ w in T ×ℂ J, ‖fderiv ℝ g w‖ₑ ^ 2 := by
  have hD : IsOpen (T ×ℂ J) := hTo.reProdIm hJ
  have hXJ : X ×ℂ J ⊆ T ×ℂ J := fun w hw => ⟨hXT hw.1, hw.2⟩
  have m1 : AEMeasurable (fun w => ‖g w‖ₑ) (volume.restrict (X ×ℂ J)) :=
    ((hg.continuousOn.aestronglyMeasurable hD.measurableSet).enorm).mono_measure (Measure.restrict_mono_set _ hXJ)
  have m2 : AEMeasurable (fun w => ‖fderiv ℝ g w‖ₑ) (volume.restrict (T ×ℂ J)) :=
    ((hg.continuousOn_fderiv_of_isOpen hD (by simp)).aestronglyMeasurable hD.measurableSet).enorm
  have h1 : ∫⁻ w in X ×ℂ J, ‖g w‖ₑ ≤ volume X * ∫⁻ w in T ×ℂ J, ‖fderiv ℝ g w‖ₑ := by
    rw [fub m1, fub m2, ← lintegral_const_mul' _ _ hXf]
    refine setLIntegral_mono' hJ.measurableSet fun y hy => ?_
    rw [mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' hX fun x hx => ?_
    obtain ⟨x', h0, h2⟩ := h y hy x hx
    exact line_bound hD hg (fun t ht => ⟨by rw [mem_preimage, at_re]; exact h2 ht, by rw [mem_preimage, at_im]; exact hy⟩) h0 h2
  have h2 := sq_int m2
  rw [Measure.restrict_apply_univ, vol_box] at h2
  calc _ ≤ (volume X * ∫⁻ w in T ×ℂ J, ‖fderiv ℝ g w‖ₑ) ^ 2 := pow_le_pow_left' h1 2
    _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr

end IGBlueprint.Lib.N79_1Pos.Frm
