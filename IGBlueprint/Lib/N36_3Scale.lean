import IGBlueprint.Lib.N36_3Dilate
import IGBlueprint.Lib.N36_3Agree
import IGBlueprint.Lib.N27_3_MeanBoundary

/-! Dilating the bare field by two halves the probe: the radial branch of `u` in the
dilated field is the radial branch of `u / 2` in the field. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N36_3
open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma725RefFull InteractingSLE.Sec7.Dilation

/-- The test function `r² φ(r ·)`. -/
def pushD {r : ℝ} (hr : 0 < r) : HTest → HTest := Chart.pushTest (Chart.isConformal_dilation hr)

theorem pushD_apply {r : ℝ} (hr : 0 < r) (φ : HTest) (z : ℂ) :
    pushD hr φ z = r ^ 2 * φ (r * z) := by
  have hc := Chart.isConformal_dilation hr
  have h : ((Chart.dilation r).1 : ℂ → ℂ) = fun w => (r : ℂ) * w := by
    funext w; rfl
  by_cases hz : 0 < z.im
  · have hz' : z ∈ (Chart.dilation r).dom := by
      change z ∈ ((Chart.dilation r).dom : Set ℂ)
      rw [hc.coe_dom]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      refine ⟨(r : ℂ) * z, Chart.dilation_mem_H hr hz, ?_⟩
      change ((r : ℂ) * z) / (r : ℂ) = z
      rw [mul_comm, mul_div_cancel_right₀ z hr0]
    rw [pushD, Chart.pushTest_apply_of_mem hc φ hz', h, deriv_const_mul_id]
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  · have h1 : (pushD hr φ : ℂ → ℝ) z = 0 := (pushD hr φ).zero_on_compl hz
    have h2 : φ (r * z) = 0 := by
      refine φ.zero_on_compl fun h3 => hz ?_
      change 0 < ((r : ℂ) * z).im at h3
      rw [Complex.im_ofReal_mul] at h3
      exact pos_of_mul_pos_right h3 hr.le
    rw [h1, h2, mul_zero]

/-- Pulling the dilated field back through `f` is pulling the field back through `f / 2`. -/
theorem pullAdd_dilate (V : Window) (f : ℂ → ℂ) (g : ℂ → ℝ) (h : HField) :
    pullAdd V f g (dilField (two_pos : (0 : ℝ) < 2) h) = pullAdd V (fun z => f z / 2) g h := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hnorm : ∀ z, ‖deriv (fun w => f w / 2) z‖ ^ 2 = ‖deriv f z‖ ^ 2 / 4 := fun z => by
    rw [deriv_div_const, norm_div, Complex.norm_ofNat]; ring
  have hiff : ∀ k : Fld V, PullAdd f g (dilField h2 h) k ↔ PullAdd (fun z => f z / 2) g h k := by
    intro k
    constructor
    · intro hk φ
      obtain ⟨ψ, hs, he, hv⟩ := hk φ
      refine ⟨pushD h2 ψ, ?_, fun z hz => ?_, ?_⟩
      · intro w hw
        have hsub : tsupport (pushD h2 ψ) ⊆ (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero) ⁻¹' tsupport ψ := by
          refine closure_minimal (fun x hx => ?_)
            ((isClosed_tsupport _).preimage (Homeomorph.continuous _))
          refine subset_tsupport _ fun h0 => hx ?_
          have h3 : ψ (((2 : ℝ) : ℂ) * x) = 0 := by rw [ofReal_ofNat]; exact h0
          rw [pushD_apply, h3, mul_zero]
        obtain ⟨x, hx, hxw⟩ := hs (hsub hw)
        refine ⟨x, hx, ?_⟩
        change f x = 2 * w at hxw
        change f x / 2 = w
        rw [hxw]; ring
      · rw [pushD_apply, hnorm, ofReal_ofNat, show (2 : ℂ) * (f z / 2) = f z by ring,
          ← he z hz]
        ring
      · rw [hv]; rfl
    · intro hk φ
      obtain ⟨ψ, hs, he, hv⟩ := hk φ
      have hinv : pushD h2 (pushD h12 ψ) = ψ := by
        ext z
        rw [pushD_apply, pushD_apply, show ((1 / 2 : ℝ) : ℂ) * (((2 : ℝ) : ℂ) * z) = z by
          push_cast; ring]
        ring
      refine ⟨pushD h12 ψ, ?_, fun z hz => ?_, ?_⟩
      · intro w hw
        have hsub : tsupport (pushD h12 ψ) ⊆
            (Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (inv_ne_zero two_ne_zero)) ⁻¹' tsupport ψ := by
          refine closure_minimal (fun x hx => ?_)
            ((isClosed_tsupport _).preimage (Homeomorph.continuous _))
          refine subset_tsupport _ fun h0 => hx ?_
          have h3 : ψ (((1 / 2 : ℝ) : ℂ) * x) = 0 := by
            rw [show ((1 / 2 : ℝ) : ℂ) = 2⁻¹ by push_cast; ring]; exact h0
          rw [pushD_apply, h3, mul_zero]
        obtain ⟨x, hx, hxw⟩ := hs (hsub hw)
        refine ⟨x, hx, ?_⟩
        change f x / 2 = 2⁻¹ * w at hxw
        linear_combination 2 * hxw
      · rw [pushD_apply, show ((1 / 2 : ℝ) : ℂ) * f z = f z / 2 by push_cast; ring,
          ← he z hz, hnorm]
        ring
      · rw [hv]
        change h ψ + _ = h (pushD h2 (pushD h12 ψ)) + _
        rw [hinv]
  unfold pullAdd
  exact congrArg _ (funext fun k => propext (hiff k))

theorem localCoord_diskToHalf_half (u z : ℂ) :
    localCoord (diskToHalf (u / 2)) z = localCoord (diskToHalf u) z / 2 := by
  have h : ∀ v : ℂ, localCoord (diskToHalf v) z =
      if z = 1 then 0 else (v - z * star v) / (1 - z) := fun v => by
    change value (if z = 1 then pole else pt ((v - z * star v) / (1 - z))) = _
    split_ifs <;> rfl
  rw [h, h]
  split_ifs
  · rw [zero_div]
  · have hs : star (u / 2) = star u / 2 := by
      rw [star_div₀]; norm_num
    rw [hs]; ring

theorem circular_bare_half (K : ℝ) (u : ℂ) :
    Word.bare.circular K (u / 2) = Word.bare.circular K u := by
  have h : (u / 2 - ((0 : ℝ) : ℂ)).arg = (u - ((0 : ℝ) : ℂ)).arg := by
    rw [ofReal_zero, sub_zero, sub_zero,
      show u / 2 = ((1 / 2 : ℝ) : ℂ) * u by push_cast; ring]
    exact Complex.arg_real_mul u (by norm_num)
  simp only [Word.circular, Word.bare, h, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_cons, List.map_nil]

/-- The radial branch of `u` in the dilated field is that of `u / 2`. -/
theorem radialTarget_dilate (K : ℝ) {u : ℂ} (hu : u ∈ QuantumZipper.H) (h : HField) :
    radialTarget K .bare u (dilField (two_pos : (0 : ℝ) < 2) h) =
      radialTarget K .bare (u / 2) h := by
  have hu2 : u / 2 ∈ QuantumZipper.H := by
    change 0 < (u / 2).im
    rw [Complex.div_ofNat_im]
    exact div_pos hu two_pos
  have hmean : Word.bare.mean K (u / 2) = Word.bare.mean K u := by
    have harg : (u / 2 - ((0 : ℝ) : ℂ)).arg = (u - ((0 : ℝ) : ℂ)).arg := by
      rw [ofReal_zero, sub_zero, sub_zero,
        show u / 2 = ((1 / 2 : ℝ) : ℂ) * u by push_cast; ring]
      exact Complex.arg_real_mul u (by norm_num)
    rw [IGBlueprint.Lib.N27_3.bare_mean_formula K hu2, IGBlueprint.Lib.N27_3.bare_mean_formula K hu]
    simp only [harg]
  have hcoord : localCoord (diskToHalf (u / 2)) = fun z => localCoord (diskToHalf u) z / 2 :=
    funext fun z => localCoord_diskToHalf_half u z
  have hfield : diskTargetField K u (dilField (two_pos : (0 : ℝ) < 2) h) =
      diskTargetField K (u / 2) h := by
    unfold diskTargetField coordField
    rw [pullAdd_dilate, hcoord]
  unfold radialTarget
  rw [hfield, show Word.bare.diskConstant K (u / 2) = Word.bare.diskConstant K u by
    unfold Word.diskConstant
    rw [circular_bare_half, hmean], circular_bare_half]

/-- The dilation of the sphere. -/
def scaleTwo : Sph → Sph := atInfinity fun z => 2 * z

theorem diskToHalf_eq_scaleTwo (u : ℂ) (x : Sph) :
    diskToHalf u x = scaleTwo (diskToHalf (u / 2) x) := by
  have hs : star (u / 2) = star u / 2 := by rw [star_div₀]; norm_num
  induction x using OnePoint.rec with
  | infty =>
    change pt (star u) = pt (2 * star (u / 2))
    rw [hs]; congr 1; ring
  | coe z =>
    change (if z = 1 then pole else pt ((u - z * star u) / (1 - z))) =
      scaleTwo (if z = 1 then pole else pt ((u / 2 - z * star (u / 2)) / (1 - z)))
    split_ifs
    · rfl
    · change _ = pt (2 * ((u / 2 - z * star (u / 2)) / (1 - z)))
      rw [hs]; congr 1; ring

/-- The branch of `u` in the dilated field is the dilated branch of `u / 2`. -/
theorem pos_dilate (K : ℝ) {u : ℂ} (hu : u ∈ QuantumZipper.H) (h : HField) (s : ℝ≥0) :
    pos K .bare (dilField (two_pos : (0 : ℝ) < 2) h) u s = scaleTwo (pos K .bare h (u / 2) s) := by
  unfold pos
  rw [radialTarget_dilate K hu]
  exact diskToHalf_eq_scaleTwo u _

end IGBlueprint.Lib.N36_3
