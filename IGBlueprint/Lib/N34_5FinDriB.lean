import IGBlueprint.Lib.N34_5FinDriA
import IGBlueprint.Lib.N34_5FinTip

/-!
# Node 34.5, `DriveStep`: a transition map which omits points near `W` only is close to the identity off `W`

`arc_join`: two points of the unit disk on a small circle around `W` are joined on this circle inside the unit disk.
`Tr.proper`: the modulus of a transition map tends to one at the circle, off the omitted points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := by
  unfold cis; exact Complex.exp_ofReal_mul_I_re x

theorem cis_arg_one {z : ℂ} (hz : ‖z‖ = 1) : cis (Complex.arg z) = z := by
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at this
  exact this

theorem norm_arc {W : ℂ} (hW : ‖W‖ = 1) (t α : ℝ) : ‖W * (1 - t * cis α)‖ ^ 2 = 1 - 2 * t * Real.cos α + t ^ 2 := by
  rw [norm_mul, hW, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (cis α), norm_cis]
  simp only [one_mul, map_mul, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.conj_re, cis_re]
  ring

theorem arc_join {W y₁ y₂ : ℂ} {t : ℝ} (hW : ‖W‖ = 1) (ht : 0 < t) (h₁ : y₁ ∈ D) (h₂ : y₂ ∈ D) (e₁ : ‖y₁ - W‖ = t)
    (e₂ : ‖y₂ - W‖ = t) : ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ y₁ ∈ K ∧ y₂ ∈ K ∧ ∀ y ∈ K, y ∈ D ∧ ‖y - W‖ = t := by
  have hW0 : W ≠ 0 := fun h => by rw [h, norm_zero] at hW; exact zero_ne_one hW
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have key : ∀ y : ℂ, y ∈ D → ‖y - W‖ = t → ∃ α ∈ Icc (-(π / 2)) (π / 2), t / 2 < Real.cos α ∧ y = W * (1 - t * cis α) := by
    intro y hy he
    have h1 : ‖(W - y) / (t * W)‖ = 1 := by
      rw [norm_div, norm_mul, hW, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_sub_rev, he, div_self ht.ne']
    refine ⟨Complex.arg ((W - y) / (t * W)), ?_, ?_⟩
    · have h2 : y = W * (1 - t * cis (Complex.arg ((W - y) / (t * W)))) := by
        rw [cis_arg_one h1]; field_simp; ring
      have h3 := norm_arc hW t (Complex.arg ((W - y) / (t * W)))
      rw [← h2] at h3
      have h4 : ‖y‖ ^ 2 < 1 := by have := mem_D.1 hy; nlinarith [norm_nonneg y]
      have h5 : 0 < Real.cos (Complex.arg ((W - y) / (t * W))) := by nlinarith
      refine abs_le.1 ?_
      by_contra h6
      push Not at h6
      have h7 := Real.cos_nonpos_of_pi_div_two_le_of_le h6.le
        (by linarith [Complex.abs_arg_le_pi ((W - y) / (t * W)), Real.pi_pos])
      rw [Real.cos_abs] at h7
      linarith
    · have h2 : y = W * (1 - t * cis (Complex.arg ((W - y) / (t * W)))) := by
        rw [cis_arg_one h1]; field_simp; ring
      have h3 := norm_arc hW t (Complex.arg ((W - y) / (t * W)))
      rw [← h2] at h3
      have h4 : ‖y‖ ^ 2 < 1 := by have := mem_D.1 hy; nlinarith [norm_nonneg y]
      exact ⟨by nlinarith, h2⟩
  obtain ⟨α₁, i₁, c₁, rfl⟩ := key y₁ h₁ e₁
  obtain ⟨α₂, i₂, c₂, rfl⟩ := key y₂ h₂ e₂
  have hc : Continuous fun α : ℝ => W * (1 - t * cis α) := by unfold cis; fun_prop
  refine ⟨(fun α : ℝ => W * (1 - t * cis α)) '' uIcc α₁ α₂, isCompact_uIcc.image hc, isPreconnected_uIcc.image _ hc.continuousOn,
    ⟨α₁, left_mem_uIcc, rfl⟩, ⟨α₂, right_mem_uIcc, rfl⟩, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  have h1 : t / 2 < Real.cos α := by
    have := strictConcaveOn_cos_Icc.concaveOn.min_le_of_mem_segment i₁ i₂ (by rwa [segment_eq_uIcc])
    exact (lt_min c₁ c₂).trans_le this
  constructor
  · have h3 := norm_arc hW t α
    rw [mem_D]
    by_contra h4
    push Not at h4
    show False
    have h4 : (1 : ℝ) ≤ ‖W * (1 - t * cis α)‖ := h4
    nlinarith
  · show ‖W * (1 - t * cis α) - W‖ = t
    rw [show W * (1 - t * cis α) - W = -(W * (t * cis α)) by ring, norm_neg, norm_mul, norm_mul, hW, norm_cis, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    ring

variable {φ : ℂ → ℂ} {h ε : ℝ} {W : ℂ}

/-- The inverse of a transition map. -/
def Tr.hom (T : Tr φ h) : OpenPartialHomeomorph ℂ ℂ := QuantumZipper.CA.univalentOPH isOpen_D T.diff T.inj

theorem Tr.back (T : Tr φ h) {K : Set ℂ} (hK : K ⊆ φ '' D) : ∃ K' ⊆ D, φ '' K' = K ∧ (IsCompact K → IsCompact K') ∧
    (IsPreconnected K → IsPreconnected K') ∧ ∀ z ∈ D, φ z ∈ K → z ∈ K' := by
  have h1 : T.hom.target = φ '' D := rfl
  have h2 : ∀ z ∈ D, T.hom.symm (φ z) = z := fun z hz => T.hom.left_inv (x := z) hz
  have h3 : ContinuousOn T.hom.symm K := T.hom.continuousOn_symm.mono hK
  refine ⟨T.hom.symm '' K, ?_, ?_, fun h => h.image_of_continuousOn h3, fun h => h.image _ h3, fun z hz hzK => ⟨_, hzK, h2 z hz⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hK hy
    rwa [h2 z hz]
  · ext y
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hK hy'
      rwa [h2 z hz]
    · intro hy
      obtain ⟨z, hz, rfl⟩ := hK hy
      exact ⟨z, ⟨_, hy, h2 z hz⟩, rfl⟩

theorem compact_radius {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ D) : ∃ r < 1, 0 < r ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun z hz => hz.elim⟩
  · obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have h1 := mem_D.1 (hD hz)
    exact ⟨(1 + ‖z‖) / 2, by linarith, by linarith [norm_nonneg z], fun z' hz' => by
      have h2 : ‖z'‖ ≤ ‖z‖ := hm hz'
      linarith⟩

/-- The modulus of a transition map tends to one at the circle, off the omitted points. -/
theorem Tr.proper (T : Tr φ h) {δ : ℝ} (hO : ∀ y ∈ D, y ∉ φ '' D → ‖y - W‖ < δ) {e : ℝ} (he : 0 < e) :
    ∃ r < 1, 0 < r ∧ ∀ z ∈ D, δ ≤ ‖φ z - W‖ → r < ‖z‖ → 1 - e < ‖φ z‖ := by
  let Y : Set ℂ := closedBall 0 (1 - e) ∩ {y | δ ≤ ‖y - W‖}
  have hY : IsCompact Y := (isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hs : Y ⊆ φ '' D := by
    rintro y ⟨h1, h2⟩
    by_contra h3
    exact absurd (hO y (mem_D.2 (by have := mem_closedBall_zero_iff.1 h1; linarith)) h3) (not_lt.2 h2)
  obtain ⟨K, hK, -, hc, -, hb⟩ := T.back hs
  obtain ⟨r, hr, hr0, hm⟩ := compact_radius (hc hY) hK
  refine ⟨r, hr, hr0, fun z hz h1 h2 => ?_⟩
  by_contra h3
  exact absurd (hm z (hb z hz ⟨mem_closedBall_zero_iff.2 (not_lt.1 h3), h1⟩)) (not_le.2 h2)

/-- Two points with values on a small circle around `W` are close to each other. -/
theorem Tr.close (T : Tr φ h) (hh : 0 ≤ h) {ρ κ t : ℝ} (hD : ∀ (f : ℂ → ℂ) (G : ℂ → Sph) (E : Set ℂ) (p : ℂ),
      DifferentiableOn ℂ f D → InjOn f D → f 0 = 0 → ‖deriv f 0‖ ≤ 1 → 1 ≤ ‖p‖ → ContinuousOn G (closure D) →
      (∀ z ∈ D, G z = pt (f z)) → E ⊆ closure D → IsPreconnected E → (∀ z ∈ E, ∃ y, G z = pt y ∧ ‖y - p‖ < ρ) →
        ∀ z ∈ E, ∀ z' ∈ E, ‖z - z'‖ ≤ κ) (hκ : 0 ≤ κ) (hW : ‖W‖ = 1) (ht : 0 < t) (htρ : t < ρ)
    (hO : ∀ y ∈ D, ‖y - W‖ = t → y ∈ φ '' D) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (e : ‖φ z - W‖ = t) (e' : ‖φ z' - W‖ = t) :
    ‖z - z'‖ ≤ κ := by
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := arc_join hW ht (T.maps hz) (T.maps hz') e e'
  obtain ⟨K', k1, k2, k3, k4, k5⟩ := T.back fun y hy => hO y (h5 y hy).1 (h5 y hy).2
  obtain ⟨r, r1, r0, r2⟩ := compact_radius (k3 h1) k1
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have hs : ∀ x : ℂ, ‖x‖ ≤ 1 → (r : ℂ) * x ∈ D := fun x hx => by
    rw [mem_D, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
    nlinarith [norm_nonneg x]
  have hcl : ∀ x ∈ closure D, ‖x‖ ≤ 1 := fun x hx => mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hx)
  have hmap : MapsTo (fun x : ℂ => (r : ℂ) * x) (closure D) D := fun x hx => hs x (hcl x hx)
  have hlin : Differentiable ℂ fun x : ℂ => (r : ℂ) * x := by fun_prop
  have hdr : DifferentiableOn ℂ (fun x => φ (r * x)) D :=
    T.diff.comp hlin.differentiableOn (hmap.mono_left subset_closure)
  have hder : HasDerivAt (fun x => φ (r * x)) (Real.exp (-h) * r) 0 := by
    have q1 : HasDerivAt φ (Real.exp (-h) : ℂ) ((r : ℂ) * 0) := by
      rw [mul_zero, ← T.der]
      exact (T.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have q2 : HasDerivAt (fun x : ℂ => (r : ℂ) * x) r 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    exact q1.comp 0 q2
  have hE : ∀ x ∈ K', (r : ℂ)⁻¹ * x ∈ (fun x => (r : ℂ)⁻¹ * x) '' K' := fun x hx => mem_image_of_mem _ hx
  have h6 := hD (fun x => φ (r * x)) (fun x => pt (φ (r * x))) ((fun x => (r : ℂ)⁻¹ * x) '' K') W hdr
    (fun a ha b hb hab => mul_left_cancel₀ hrC (T.inj (hmap (subset_closure ha)) (hmap (subset_closure hb)) hab))
    (by simp only [mul_zero, T.zero]) (by
      rw [hder.deriv, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg r0.le]
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hh)
      nlinarith [Real.exp_pos (-h)]) hW.ge
    (OnePoint.continuous_coe.comp_continuousOn (T.diff.continuousOn.comp hlin.continuous.continuousOn hmap)) (fun _ _ => rfl) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0, mul_one]
      exact r2 x hx) ((k4 h2).image _ (by fun_prop)) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨φ x, by rw [mul_inv_cancel_left₀ hrC], ?_⟩
      rw [(h5 _ (k2 ▸ mem_image_of_mem φ hx)).2]
      exact htρ) _ (hE z (k5 z hz h3)) _ (hE z' (k5 z' hz' h4))
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0] at h6
  nlinarith

end IGBlueprint.Lib.N34_5Fin
