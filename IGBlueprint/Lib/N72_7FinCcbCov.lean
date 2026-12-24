import IGBlueprint.Lib.N72_7FinCwaRng
import IGBlueprint.Lib.N23_1FrontierInjective

/-!
# Node 72.7, `CcpBank`: the lifted map near the last mark

`inner_unique`: a point of the closed half-plane with the image of an inner point is this point. `line_unique`, `line_mono`: two boundary points with images off the older path. `arc_below`:
the arc below the last mark goes to real points between `0` and the image `c` of the last mark, off the older path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good)
open IGBlueprint.Lib.N49_3Fin (Flow)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {W : Angle} {v : ℝ≥0}

/-- The boundary goes to the complement of the domain. -/
theorem bdry (hA : AllGen W) (v : ℝ≥0) (ξ : ℝ) : radialInv W v (cis ξ) ∉ radialDomain W v := fun h => by
  have h1 : cis ξ ∈ circle := by rw [circle, mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I ξ
  have h2 := N23_1.radialInv_circle_mem_frontier hA.cont (hA.gen0 v) h1
  rw [(RadGen.isOpen_radialDomain (RadSew.contW hA.cont v)).frontier_eq] at h2
  exact h2.2 h

/-- **An inner point is alone.** -/
theorem inner_unique (hA : AllGen W) {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 ≤ z'.im) (e : radialCoverInv W v z = radialCoverInv W v z') : z' = z := by
  obtain ⟨-, -, -, -, hi, hex, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  rcases hz'.lt_or_eq with h | h
  · exact (hi hz h e).symm
  exfalso
  have e1 : z' = ((z'.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
  have h1 := hex z hz.le
  rw [e, hex z' hz', e1, ← N23_1Fin.cis_eq_exp] at h1
  refine bdry hA v z'.re ?_
  rw [h1]
  refine (hA.gen0 v).2.2.1.mapsTo ?_
  rw [D, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  linarith

/-- A boundary point with a real image off the older path is the end of a line of the flow. -/
theorem line_of (hA : AllGen W) {ξ b : ℝ} (hξ : ξ ∈ Ioo (W v) (W v + 2 * π)) (hno : ∀ u ≤ v, radialTip W u ≠ cis b) (e : radialCoverInv W v ξ = b) :
    b ∈ Ioo (W 0) (W 0 + 2 * π) ∧ ∃ θ : ℝ → ℝ, θ 0 = b ∧ θ v = ξ ∧ Flow (fun x => W x.toNNReal) θ v := by
  obtain ⟨θ, t1, t2, t3, t4⟩ := N72_3Fin.Roo.acc_flow hA hno e
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hθc : ContinuousOn θ (Icc 0 (v : ℝ)) := fun x hx => (t3 x hx).continuousWithinAt
  obtain ⟨k, hk⟩ := N72_3Fin.Roo.sheet (g := fun x => θ x - W x.toNNReal) (hθc.sub hWc.continuousOn) t4
  have hpi := Real.pi_pos
  have k0 : k = 0 := by
    have a1 := hk v ⟨v.coe_nonneg, le_rfl⟩
    rw [Real.toNNReal_coe, t2] at a1
    have b1 : (k : ℝ) < 1 := by by_contra! hc; nlinarith [a1.1, hξ.2]
    have b2 : (-1 : ℝ) < k := by by_contra! hc; nlinarith [a1.2, hξ.1]
    have b1' : k < 1 := by exact_mod_cast b1
    have b2' : -1 < k := by exact_mod_cast b2
    omega
  subst k0
  have h0 := hk 0 ⟨le_rfl, v.coe_nonneg⟩
  rw [Real.toNNReal_zero, t1] at h0
  norm_num at h0
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, θ, t1, t2, N49_3Fin.flow_of_deriv v.coe_nonneg hWc.continuousOn t3 fun x hx => by have := hk x hx; simpa using this⟩

theorem line_mono (hA : AllGen W) {ξ ξ' b b' : ℝ} (hξ : ξ ∈ Ioo (W v) (W v + 2 * π)) (hξ' : ξ' ∈ Ioo (W v) (W v + 2 * π)) (hno : ∀ u ≤ v, radialTip W u ≠ cis b)
    (hno' : ∀ u ≤ v, radialTip W u ≠ cis b') (e : radialCoverInv W v ξ = b) (e' : radialCoverInv W v ξ' = b') (h : ξ < ξ') : b < b' := by
  obtain ⟨-, θ, t1, t2, t3⟩ := line_of hA hξ hno e
  obtain ⟨-, θ', s1, s2, s3⟩ := line_of hA hξ' hno' e'
  have := N58_1Fin.start_lt v.coe_nonneg t3 s3 (by rw [t2, s2]; exact h)
  rwa [t1, s1] at this

theorem line_unique (hA : AllGen W) {ξ ξ' b : ℝ} (hξ : ξ ∈ Ioo (W v) (W v + 2 * π)) (hξ' : ξ' ∈ Ioo (W v) (W v + 2 * π)) (hno : ∀ u ≤ v, radialTip W u ≠ cis b)
    (e : radialCoverInv W v ξ = b) (e' : radialCoverInv W v ξ' = b) : ξ' = ξ := by
  rcases lt_trichotomy ξ ξ' with h | h | h
  · exact absurd (line_mono hA hξ hξ' hno hno e e' h) (lt_irrefl _)
  · exact h.symm
  · exact absurd (line_mono hA hξ' hξ hno hno e' e h) (lt_irrefl _)

/-- **A real point with the image of a boundary point off the path is this point.** -/
theorem real_unique (hA : AllGen W) {ξ b : ℝ} (hξ : ξ ∈ Ioo (W v) (W v + 2 * π)) (hno : ∀ u ≤ v, radialTip W u ≠ cis b)
    (e : radialCoverInv W v ξ = b) {ξ' : ℝ} (e' : radialCoverInv W v ξ' = b) : ξ' = ξ := by
  have h2 := Real.two_pi_pos
  obtain ⟨-, -, -, -, -, -, hper⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  obtain ⟨k, hk0, -⟩ := existsUnique_add_zsmul_mem_Ico h2 ξ' (W v)
  have hk : ξ' + 2 * π * k ∈ Ico (W v) (W v + 2 * π) := by
    have h3 : k • (2 * π) = 2 * π * k := by rw [zsmul_eq_mul]; ring
    rw [← h3]; exact hk0
  have e2 : radialCoverInv W v ((ξ' + 2 * π * k : ℝ) : ℂ) = ((b + 2 * π * k : ℝ) : ℂ) := by
    push_cast; rw [hper _ k, e']
  have hc : cis (b + 2 * π * k) = cis b := by
    rw [N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp]; push_cast
    rw [mul_add, Complex.exp_add, show Complex.I * (2 * π * (k : ℂ)) = k * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hlt : W v < ξ' + 2 * π * k := hk.1.lt_of_ne fun h => hno v le_rfl (by
    rw [← hc, N23_1Fin.cis_eq_exp, ← e2, ← h]; exact (N23_1.radialCoverTip_exp hA.cont (hA.gen0 v)).symm)
  obtain ⟨b1, -⟩ := line_of hA hξ hno e
  obtain ⟨b2, -⟩ := line_of hA (v := v) ⟨hlt, hk.2⟩ (by rw [hc]; exact hno) e2
  have k0 : k = 0 := by
    have c1 : (k : ℝ) < 1 := by by_contra! hc; nlinarith [b1.1, b2.2]
    have c2 : (-1 : ℝ) < k := by by_contra! hc; nlinarith [b1.2, b2.1]
    have c1' : k < 1 := by exact_mod_cast c1
    have c2' : -1 < k := by exact_mod_cast c2
    omega
  subst k0
  refine line_unique hA hξ ?_ hno e e'
  simpa using (⟨hlt, hk.2⟩ : _ ∈ Ioo _ _)

variable {p : ConeProfile} {r : Radial}

/-- **The arc below the last mark.** -/
theorem arc_below (h : Good p r) (hu : r.untouched (markedWord p) v) {c : ℝ} (hy : r.V (lst p) v ≤ r.W v + 2 * π) (e : radialCoverInv r.W v (r.V (lst p) v) = c)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (r.V 0 v) (r.V (lst p) v)) :
    ξ ∈ Ioo (r.W v) (r.W v + 2 * π) ∧ ∃ b ∈ Ioo 0 c, radialCoverInv r.W v ξ = ((b : ℝ) : ℂ) ∧ ∀ u ≤ v, radialTip r.W u ≠ cis b := by
  have hA := h.sound.gen
  have hM := good_marks h
  have hin : ∀ {ξ : ℝ}, ξ ∈ Ioo (r.V 0 v) (r.V (lst p) v) → ξ ∈ Ioo (r.W v) (r.W v + 2 * π) := fun {ξ} hξ =>
    ⟨(hM.low v).trans_lt hξ.1, hξ.2.trans_le hy⟩
  have key : ∀ ξ ∈ Ioo (r.V 0 v) (r.V (lst p) v), ∃ b ∈ Ioo 0 (2 * π), radialCoverInv r.W v ξ = ((b : ℝ) : ℂ) ∧ ∀ u ≤ v, radialTip r.W u ≠ cis b := fun ξ hξ => by
    obtain ⟨b, hb, e1⟩ := arc_range h hu hξ
    refine ⟨b, hb, e1, fun u hu' e2 => (hu.2.2.2 ξ hξ).1.2 ⟨u, ⟨zero_le, hu'⟩, ?_⟩⟩
    show radialTip r.W u = radialInv r.W v (cis ξ)
    rw [e2, N23_1Fin.cis_eq_exp, ← e1]; exact N64_1Fin.exp_inv hA v ξ
  obtain ⟨b, hb, e1, hno⟩ := key ξ hξ
  refine ⟨hin hξ, b, ⟨hb.1, ?_⟩, e1, hno⟩
  obtain ⟨ξ₂, h1, h2⟩ := exists_between hξ.2
  obtain ⟨b₂, -, e2, hno2⟩ := key ξ₂ ⟨hξ.1.trans h1, h2⟩
  refine (line_mono hA (hin hξ) (hin ⟨hξ.1.trans h1, h2⟩) hno hno2 e1 e2 h1).trans_le ?_
  have hc : Continuous fun ξ : ℝ => (radialCoverInv r.W v ξ).re := Complex.continuous_re.comp
    ((radialCoverInv_spec hA.cont (hA.gen0 v)).1.comp_continuous Complex.continuous_ofReal fun y => by simp)
  have h3 : Tendsto (fun ξ : ℝ => (radialCoverInv r.W v ξ).re) (𝓝[<] (r.V (lst p) v)) (𝓝 c) := by
    have := (hc.tendsto (r.V (lst p) v)).mono_left (nhdsWithin_le_nhds (s := Iio (r.V (lst p) v)))
    rwa [e, Complex.ofReal_re] at this
  refine ge_of_tendsto h3 ?_
  filter_upwards [Ioo_mem_nhdsLT h2] with ζ hζ
  have hζ' : ζ ∈ Ioo (r.V 0 v) (r.V (lst p) v) := ⟨hξ.1.trans (h1.trans hζ.1), hζ.2⟩
  obtain ⟨b₃, -, e3, hno3⟩ := key ζ hζ'
  rw [e3, Complex.ofReal_re]
  exact (line_mono hA (hin ⟨hξ.1.trans h1, h2⟩) (hin hζ') hno2 hno3 e2 e3 hζ.1).le

end IGBlueprint.Lib.N72_7Fin.Ccb
