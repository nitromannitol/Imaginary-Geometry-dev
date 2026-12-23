import IGBlueprint.Lib.N64_7FinOne

/-!
# Node 64.7: the end of the path before a time (deterministic)

`Bx a δ`: a box about the real point `a` in the logarithmic coordinate. `near_end`: shortly before a time `σ` the rest of the path up to `σ` lies in a
small box about the driver. `far_dom`: a point with no lift in the box is not separated. `enclose`: a point which is separated lies in an open set `Q`
inside the box, and the boundary of `Q` consists of points of the lifted path and of real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_small deck_eq_of_cover_exp_eq)
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW)

/-- The box about the real point `a`. -/
def Bx (a δ : ℝ) : Set ℂ := {z | z.im ≤ δ ∧ |z.re - a| ≤ δ}

theorem bx_closed (a δ : ℝ) : IsClosed (Bx a δ) :=
  (isClosed_le Complex.continuous_im continuous_const).inter
    (isClosed_le ((Complex.continuous_re.sub continuous_const).abs) continuous_const)

theorem bx_near {a δ : ℝ} {z : ℂ} (h : ‖z - a‖ ≤ δ) : z ∈ Bx a δ := by
  have h1 := Complex.abs_im_le_norm (z - a)
  have h2 := Complex.abs_re_le_norm (z - a)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  exact ⟨(le_abs_self _).trans (h1.trans h), h2.trans h⟩

/-- Shortly before `σ` the rest of the path up to `σ` is in a small box. -/
theorem near_end {W : Angle} (hA : AllGen W) (σ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 σ, t ≤ σ → ∀ u ≤ σ - t, radialCoverTip (shiftW W t) u ∈ Bx (W t) δ := by
  set κ := min (δ / 61) (1 / 80) with hκd
  have hκ : 0 < κ := by positivity
  have h1 : κ ≤ δ / 61 := min_le_left _ _
  have h2 : κ ≤ 1 / 80 := min_le_right _ _
  obtain ⟨η, hη, h3⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := σ)) (κ / 2) (by positivity)
  have h4 : 0 < min η (κ ^ 2) := by positivity
  filter_upwards [Metric.ball_mem_nhds σ h4] with t ht htσ u hu
  have h5 : (σ : ℝ) - t < min η (κ ^ 2) := by
    have := mem_ball.1 ht
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 htσ))] at this
    exact this
  have h6 : (t : ℝ) + u ≤ σ := by
    have := add_le_add_right hu t
    rw [add_tsub_cancel_of_le htσ] at this
    exact_mod_cast this
  have h7 : ∀ v : ℝ≥0, v ≤ u → |W (t + v) - W σ| < κ / 2 := fun v hv => by
    have h8 : dist (t + v) σ < η := by
      have hv' : (v : ℝ) ≤ u := NNReal.coe_le_coe.2 hv
      rw [NNReal.dist_eq, abs_sub_comm, NNReal.coe_add, abs_of_nonneg (by linarith)]
      linarith [v.2, min_le_left η (κ ^ 2)]
    exact h3 h8
  have h9 := radialCoverTip_small (continuous_shiftW hA.cont t) (hA.gen t u) hκ h2 (by linarith [min_le_right η (κ ^ 2), t.2]) fun v hv => by
    have a1 := abs_lt.1 (h7 v hv)
    have a2 := abs_lt.1 (h7 0 bot_le)
    show |W (t + v) - W (t + 0)| ≤ κ
    exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  have e : shiftW W t 0 = W t := by show W (t + 0) = _; rw [add_zero]
  rw [e] at h9
  exact bx_near (h9.trans (by linarith))

variable {r : Radial} {a δ : ℝ} {T : ℝ≥0}

theorem norm_expI (z : ℂ) : ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]; simp

theorem exp_norm_lt {z : ℂ} (hz : 0 < z.im) : ‖Complex.exp (Complex.I * z)‖ < 1 := by
  rw [norm_expI]; exact Real.exp_lt_one_iff.2 (by linarith)

/-- **A point with no lift in the box is not separated.** -/
theorem far_dom (hw : Whole r) (hA : AllGen r.W) (hb : ∀ u ≤ T, radialCoverTip r.W u ∈ Bx a δ) {z : ℂ} (hz : 0 < z.im)
    (hf : ∀ k : ℤ, z + 2 * π * k ∉ Bx a δ) : Complex.exp (Complex.I * z) ∈ r.dom T := by
  rw [N64_8Fin.dom_comp hw]
  set p := Complex.exp (Complex.I * z) with hpd
  have hp : ‖p‖ < 1 := exp_norm_lt hz
  have hseg : segment ℝ 0 p ⊆ D \ r.trace T := by
    rintro _ ⟨α, c, hα, hc, hs, rfl⟩
    rw [smul_zero, zero_add]
    rcases hc.eq_or_lt with rfl | hc0
    · rw [zero_smul]; exact hw.zero_mem T
    have hc1 : c ≤ 1 := by linarith
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hc]
      nlinarith [norm_nonneg p]
    rintro ⟨u, hu, e⟩
    have e1 : Complex.exp (Complex.I * radialCoverTip r.W u) = Complex.exp (Complex.I * (z + Complex.I * ((-Real.log c : ℝ) : ℂ))) := by
      rw [radialCoverTip_exp hA.cont (hA.gen0 u), mul_add, Complex.exp_add, ← mul_assoc, Complex.I_mul_I, Complex.ofReal_neg, neg_mul_neg,
        one_mul, ← Complex.ofReal_exp, Real.exp_log hc0, ← hpd, mul_comm, ← Complex.real_smul]
      exact e
    obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e1
    have h1 := hb u hu.2
    rw [hn] at h1
    refine hf n ⟨?_, ?_⟩
    · have h2 := h1.1
      have h3 := Real.log_nonpos hc hc1
      simp only [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im] at h2 ⊢
      linarith
    · have h2 := h1.2
      simp only [Complex.add_re, Complex.mul_re, Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im] at h2 ⊢
      convert h2 using 2; ring
  exact (convex_segment (0 : ℂ) p).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ 0 p) hseg (right_mem_segment ℝ 0 p)

/-- Two translates of the box do not meet. -/
theorem bx_deck (hδ : δ < 1) {x y : ℂ} (hx : x ∈ Bx a δ) (hy : y ∈ Bx a δ) {n : ℤ} (h : x = y + 2 * π * n) : x = y := by
  have h1 := abs_le.1 hx.2
  have h2 := abs_le.1 hy.2
  have h3 : x.re = y.re + 2 * π * n := by
    rw [h]; simp
  have hp := Real.pi_gt_three
  have h4 : n = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h5 | h5
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
      nlinarith [h1.1, h2.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h5
      nlinarith [h1.2, h2.1]
  rw [h, h4]; simp

/-- **A separated point is enclosed inside the box.** -/
theorem enclose (hw : Whole r) (hA : AllGen r.W) (hδ : δ < 1) (hb : ∀ u ≤ T, radialCoverTip r.W u ∈ Bx a δ) {p : ℂ} (hp : p ∈ D)
    (hd : p ∉ r.dom T) (ht : p ∉ r.trace T) : ∃ Q : Set ℂ, ∃ z₀ ∈ Q, Complex.exp (Complex.I * z₀) = p ∧ IsOpen Q ∧ Q ⊆ H ∧ Q ⊆ Bx a δ ∧
      ∀ x ∈ closure Q, x ∈ Q ∨ (∃ u ≤ T, x = radialCoverTip r.W u) ∨ x.im = 0 := by
  have hp0 : p ≠ 0 := fun h => hd (by rw [h]; exact N64_8Fin.zero_dom hw T)
  have hE : Continuous fun z : ℂ => Complex.exp (Complex.I * z) := by fun_prop
  set z₁ : ℂ := -Complex.I * Complex.log p with hz₁
  have e1 : Complex.exp (Complex.I * z₁) = p := by
    rw [hz₁, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hp0]
  have hi : 0 < z₁.im := by
    have h1 := norm_expI z₁
    rw [e1] at h1
    have h2 := mem_ball_zero_iff.1 hp
    rw [h1, Real.exp_lt_one_iff] at h2; linarith
  have h3 : ∃ k : ℤ, z₁ + 2 * π * k ∈ Bx a δ := by
    by_contra hn; push Not at hn
    exact hd (e1 ▸ far_dom hw hA hb hi hn)
  obtain ⟨k, hk⟩ := h3
  set z₀ := z₁ + 2 * π * k with hz₀
  have e0 : Complex.exp (Complex.I * z₀) = p := by
    rw [← e1, hz₀, mul_add, Complex.exp_add, show Complex.I * (2 * π * k) = k * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  have hi0 : 0 < z₀.im := by rw [hz₀]; simpa using hi
  set O : Set ℂ := H ∩ (fun z : ℂ => Complex.exp (Complex.I * z)) ⁻¹' (r.trace T)ᶜ with hO
  have hOo : IsOpen O := N49_1Fin.Cu.isOpen_H.inter ((N64_8Fin.trace_closed hw T).isClosed.isOpen_compl.preimage hE)
  have hzO : z₀ ∈ O := ⟨hi0, by show Complex.exp (Complex.I * z₀) ∉ _; rw [e0]; exact ht⟩
  set Q := connectedComponentIn O z₀ with hQ
  have hQO : Q ⊆ O := connectedComponentIn_subset _ _
  have hQc : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hz : z₀ ∈ Q := mem_connectedComponentIn hzO
  have hoff : ∀ z ∈ Q, Complex.exp (Complex.I * z) ∉ r.dom T := fun z hzQ hzd => by
    have h4 : (fun z : ℂ => Complex.exp (Complex.I * z)) '' Q ⊆ D \ r.trace T := by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨mem_ball_zero_iff.2 (exp_norm_lt (hQO hy).1), (hQO hy).2⟩
    rw [N64_8Fin.dom_comp hw] at hzd
    refine hd ?_
    rw [N64_8Fin.dom_comp hw, connectedComponentIn_eq hzd]
    exact (hQc.image _ hE.continuousOn).subset_connectedComponentIn ⟨z, hzQ, rfl⟩ h4 ⟨z₀, hz, e0⟩
  have hbox : ∀ z ∈ Q, ∃ n : ℤ, z + 2 * π * n ∈ Bx a δ := fun z hzQ => by
    by_contra hn; push Not at hn
    exact hoff z hzQ (far_dom hw hA hb (hQO hzQ).1 hn)
  have hp3 := Real.pi_gt_three
  have hI : (Complex.re '' Q).OrdConnected := (hQc.image _ Complex.continuous_re.continuousOn).ordConnected
  have hne : ∀ z ∈ Q, z.re ≠ a + 1 ∧ z.re ≠ a - 1 := fun z hzQ => by
    obtain ⟨n, hn⟩ := hbox z hzQ
    have h5 := abs_le.1 hn.2
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_im] at h5
    ring_nf at h5
    have hn1 : ∀ m : ℤ, m < 0 → (m : ℝ) ≤ -1 := fun m hm => by exact_mod_cast Int.le_sub_one_of_lt hm
    have hn2 : ∀ m : ℤ, 0 < m → (1 : ℝ) ≤ m := fun m hm => by exact_mod_cast hm
    constructor <;> intro h6 <;> rw [h6] at h5 <;> rcases lt_trichotomy n 0 with h | h | h
    · nlinarith [hn1 n h, h5.1]
    · rw [h] at h5; norm_num at h5; linarith [h5.2]
    · nlinarith [hn2 n h, h5.2]
    · nlinarith [hn1 n h, h5.1]
    · rw [h] at h5; norm_num at h5; linarith [h5.1]
    · nlinarith [hn2 n h, h5.2]
  have hre : ∀ z ∈ Q, |z.re - a| < 1 := fun z hzQ => by
    have h6 := abs_le.1 hk.2
    refine abs_lt.2 ⟨?_, ?_⟩
    · by_contra hn
      obtain ⟨y, hy, e⟩ := hI.out ⟨z, hzQ, rfl⟩ ⟨z₀, hz, rfl⟩ (show a - 1 ∈ Icc z.re z₀.re from ⟨by linarith, by linarith [h6.1]⟩)
      exact (hne y hy).2 e
    · by_contra hn
      obtain ⟨y, hy, e⟩ := hI.out ⟨z₀, hz, rfl⟩ ⟨z, hzQ, rfl⟩ (show a + 1 ∈ Icc z₀.re z.re from ⟨by linarith [h6.2], by linarith⟩)
      exact (hne y hy).1 e
  have hQB : Q ⊆ Bx a δ := fun z hzQ => by
    obtain ⟨n, hn⟩ := hbox z hzQ
    have h5 := abs_le.1 hn.2
    have h7 := abs_lt.1 (hre z hzQ)
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_im] at h5
    ring_nf at h5
    have h8 : n = 0 := by
      by_contra h9
      rcases lt_or_gt_of_ne h9 with h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [h5.1]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith [h5.2]
    rw [h8] at hn; simpa using hn
  have hQo : IsOpen Q := hOo.connectedComponentIn
  refine ⟨Q, z₀, hz, e0, hQo, fun z h => (hQO h).1, hQB, fun x hx => ?_⟩
  by_cases hxQ : x ∈ Q
  · exact Or.inl hxQ
  refine Or.inr ?_
  have hx0 : 0 ≤ x.im := by
    have h1 : closure Q ⊆ {z | 0 ≤ z.im} := closure_minimal (fun z h => le_of_lt (show 0 < z.im from (hQO h).1)) (isClosed_le continuous_const Complex.continuous_im)
    exact h1 hx
  rcases hx0.eq_or_lt with h | h
  · exact Or.inr h.symm
  refine Or.inl ?_
  have hxT : Complex.exp (Complex.I * x) ∈ r.trace T := by
    by_contra hn
    have hxO : x ∈ O := ⟨h, hn⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ hOo.connectedComponentIn (mem_connectedComponentIn hxO)
    refine hxQ ?_
    rw [hQ, connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
    exact mem_connectedComponentIn hxO
  obtain ⟨u, hu, e⟩ := hxT
  have e2 : Complex.exp (Complex.I * x) = Complex.exp (Complex.I * radialCoverTip r.W u) := by
    rw [radialCoverTip_exp hA.cont (hA.gen0 u)]; exact e.symm
  obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e2
  exact ⟨u, hu.2, bx_deck hδ (closure_minimal hQB (bx_closed a δ) hx) (hb u hu.2) hn⟩

end IGBlueprint.Lib.N64_7Fin
