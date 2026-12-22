import IGBlueprint.Geometry
import IGBlueprint.Lib.N4_5

/-!
# Node 25.6: no half-plane chart onto the complement of an interior compact set

Let `K` be a nonempty compact subset of `H`. The component of `half \ K` with a finite real
point `x` in its closure surrounds `K`. It is not simply connected, hence it is not the
bijective conformal image of `half` (`no_chart`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint

theorem comp_absorbs {X : Type} [TopologicalSpace X] {S A T : Set X} (hA : IsComp S A)
    (hT : IsPreconnected T) (hTS : T ⊆ S) (hne : (A ∩ T).Nonempty) : T ⊆ A := by
  obtain ⟨z, -, rfl⟩ := hA
  obtain ⟨y, hyA, hyT⟩ := hne
  rw [connectedComponentIn_eq hyA]
  exact hT.subset_connectedComponentIn hyT hTS

theorem comp_subset {X : Type} [TopologicalSpace X] {S A : Set X} (hA : IsComp S A) : A ⊆ S := by
  obtain ⟨z, -, rfl⟩ := hA
  exact connectedComponentIn_subset _ _

/-- The image of `H` under an injective holomorphic function is open and simply connected. -/
theorem image_simple {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) :
    IsOpen (f '' H) ∧ IsSimplyConnected (f '' H) := by
  have hO : IsOpen H := QuantumZipper.isOpen_H
  have hc : Convex ℝ H := convex_halfSpace_im_gt 0
  have hne : H.Nonempty := ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  have hI2 : (2 * Complex.I) ∈ H := show (0 : ℝ) < (2 * Complex.I).im by simp
  have hI : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
  have hopen : ∀ s ⊆ H, IsOpen s → IsOpen (f '' s) := by
    rcases (hd.analyticOnNhd hO).is_constant_or_isOpen hc.isPreconnected with ⟨w, hw⟩ | h
    · exfalso
      have := hi hI hI2 ((hw _ hI).trans (hw _ hI2).symm)
      have := congrArg Complex.im this
      norm_num at this
    · exact h
  refine ⟨hopen H Subset.rfl hO, ?_⟩
  let g : H → ℂ := H.domRestrict f
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap hd.continuousOn.domRestrict
      (injOn_iff_injective.1 hi) fun s hs => ?_
    have : g '' s = f '' (Subtype.val '' s) := by
      rw [image_image]; rfl
    rw [this]
    exact hopen _ (by rintro _ ⟨y, -, rfl⟩; exact y.2) (hO.isOpenMap_subtype_val s hs)
  have hs : SimplyConnectedSpace H := by
    have : ContractibleSpace H := hc.contractibleSpace hne
    infer_instance
  have hr : range g = f '' H := by
    ext y; constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  have e : H ≃ₜ f '' H := (hg.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)
  exact ContinuousMap.HomotopyEquiv.simplyConnectedSpace e.symm.toHomotopyEquiv

/-- A simply connected open set does not contain a circle around a point it misses. -/
theorem circle_not_subset {A : Set ℂ} (hO : IsOpen A) (hs : IsSimplyConnected A) {p c : ℂ} {R : ℝ}
    (hp : p ∉ A) (hR : p ∈ ball c R) (hc : sphere c R ⊆ A) : False := by
  obtain ⟨l, hl, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hO
    (g := fun w => w - p) (by fun_prop) (by
      rintro ⟨w, hw, h⟩
      exact hp (sub_eq_zero.1 h ▸ hw))
  have h0 : 0 < R := by
    rw [mem_ball] at hR; exact dist_nonneg.trans_lt hR
  have hder : ∀ w ∈ A, HasDerivAt l (w - p)⁻¹ w := by
    intro w hw
    have h1 : HasDerivAt (fun v => Complex.exp v + p) (Complex.exp (l w)) (l w) :=
      (Complex.hasDerivAt_exp (l w)).add_const p
    have h2 := h1.of_local_left_inverse (hl.continuousAt (hO.mem_nhds hw)) (Complex.exp_ne_zero _)
      (by
        filter_upwards [hO.mem_nhds hw] with v hv
        have := he hv
        simp only [Function.comp_apply] at this
        rw [this]; ring)
    have h3 := he hw
    simp only [Function.comp_apply] at h3
    rwa [h3] at h2
  have h1 := circleIntegral.integral_sub_inv_of_mem_ball hR
  rw [circleIntegral.integral_eq_zero_of_hasDerivWithinAt h0.le
    fun z hz => (hder z (hc hz)).hasDerivWithinAt] at h1
  exact Complex.two_pi_I_ne_zero h1.symm

/-- A circle in `H` around a given compact subset, reaching below height `ε`. -/
theorem exists_circle {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hKe : ∀ w ∈ K, ε ≤ w.im) : ∃ c : ℂ, ∃ R : ℝ, K ⊆ ball c R ∧ closedBall c R ⊆ H ∧
      ∃ w ∈ sphere c R, w.im < ε := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  let M : ℝ := (B ^ 2 + 1) / ε + ε
  have hM : ε < M := by
    have : 0 < (B ^ 2 + 1) / ε := by positivity
    simp only [M]; linarith
  have hMe : (M - ε) * ε = B ^ 2 + 1 := by
    simp only [M]; field_simp; ring
  have hR : 0 < M - ε / 2 := by linarith
  refine ⟨M * Complex.I, M - ε / 2, fun w hw => ?_, fun w hw => ?_, ⟨(ε / 2 : ℝ) * Complex.I, ?_, ?_⟩⟩
  · have h1 := hB w hw
    have h2 := hKe w hw
    rw [mem_ball, Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hR.le, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    have h3 : w.re * w.re + w.im * w.im ≤ B ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have h4 : M * ε ≤ M * w.im := mul_le_mul_of_nonneg_left h2 (hε.trans hM).le
    nlinarith
  · rw [mem_closedBall, Complex.dist_eq] at hw
    have h1 := (Complex.abs_im_le_norm (w - M * Complex.I)).trans hw
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at h1
    rw [abs_le] at h1
    show 0 < w.im
    linarith [h1.1]
  · rw [mem_sphere, Complex.dist_eq, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  · simp; linarith

/-- **No chart.** The component of `half \ K` reaching a finite real point is not the image of
`half` under a uniformization. -/
theorem no_chart {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) (hne : K.Nonempty) {F : SphereMap}
    {A : Region} {x : ℝ} (hA : IsComp (half \ pt '' K) A) (hF : Extended F half A)
    (hx : F pole = realPt x) : False := by
  have hAs := comp_subset hA
  obtain ⟨⟨-, hreg, hbij, -, hdiff⟩, hcont⟩ := hF
  -- the coordinate map
  have hval : ∀ z ∈ H, F (pt z) = pt (localCoord F z) := by
    intro z hz
    obtain ⟨w, -, hw⟩ := (hAs (hbij.mapsTo ⟨z, hz, rfl⟩)).1
    show F (pt z) = pt (value (F (pt z)))
    rw [← hw]; rfl
  have hd : DifferentiableOn ℂ (localCoord F) H := fun z hz =>
    (hdiff z ⟨z, hz, rfl⟩ (by rw [hval z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hi : InjOn (localCoord F) H := by
    intro a ha b hb hab
    have : F (pt a) = F (pt b) := by rw [hval a ha, hval b hb, hab]
    exact OnePoint.coe_injective (hbij.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ this)
  have himg : ∀ w : ℂ, pt w ∈ A ↔ w ∈ localCoord F '' H := by
    intro w; constructor
    · intro h
      obtain ⟨_, ⟨z, hz, rfl⟩, h1⟩ := hbij.surjOn h
      rw [hval z hz] at h1
      exact ⟨z, hz, OnePoint.coe_injective h1⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← hval z hz]; exact hbij.mapsTo ⟨z, hz, rfl⟩
  obtain ⟨hopen, hsimple⟩ := image_simple hd hi
  -- a collar below `K`
  obtain ⟨ε, hε, hKe⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ K, ε ≤ w.im := by
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
    exact ⟨w.im, hKH hw, fun v hv => hmin hv⟩
  let S : Set ℂ := {w | 0 < w.im} ∩ {w | w.im < ε}
  have hSc : IsPreconnected S :=
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt ε)).isPreconnected
  have hSs : pt '' S ⊆ half \ pt '' K := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨w, hw.1, rfl⟩, ?_⟩
    rintro ⟨v, hv, hvw⟩
    have : v = w := OnePoint.coe_injective hvw
    exact absurd (hKe v hv) (not_le.2 (this ▸ hw.2))
  have hxA : realPt x ∈ closure A := by
    rw [← hx, ← hbij.image_eq]
    exact hcont.image_closure ⟨pole, N4_5.pole_mem_closure_half, rfl⟩
  have hmeet : (A ∩ pt '' S).Nonempty := by
    have hU : IsOpen (pt '' {w : ℂ | w.im < ε}) := OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨y, ⟨w, hw, rfl⟩, hyA⟩ := mem_closure_iff.1 hxA _ hU ⟨x, by simpa using hε, rfl⟩
    obtain ⟨v, hv, hvw⟩ := (hAs hyA).1
    have hvw' : v = w := OnePoint.coe_injective hvw
    exact ⟨pt w, hyA, w, ⟨hvw' ▸ hv, hw⟩, rfl⟩
  have hSA := comp_absorbs hA (hSc.image _ OnePoint.continuous_coe.continuousOn) hSs hmeet
  -- a circle around `K`
  obtain ⟨c, R, hKb, hBH, w, hw, hwe⟩ := exists_circle hK hε hKe
  obtain ⟨p, hp⟩ := hne
  have hCs : pt '' sphere c R ⊆ half \ pt '' K := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨v, hBH (sphere_subset_closedBall hv), rfl⟩, ?_⟩
    rintro ⟨u, hu, huv⟩
    have : u = v := OnePoint.coe_injective huv
    have h1 := hKb hu
    rw [mem_ball, this, mem_sphere.1 hv] at h1
    exact lt_irrefl _ h1
  have hCc : IsPreconnected (sphere c R) := isPreconnected_sphere (by
    rw [Complex.rank_real_complex]; exact_mod_cast one_lt_two) c R
  have hCA := comp_absorbs hA (hCc.image _ OnePoint.continuous_coe.continuousOn) hCs
    ⟨pt w, hSA ⟨w, ⟨hBH (sphere_subset_closedBall hw), hwe⟩, rfl⟩, w, hw, rfl⟩
  refine circle_not_subset hopen hsimple (p := p) ?_ (hKb hp) fun v hv =>
    (himg v).1 (hCA ⟨v, hv, rfl⟩)
  intro h
  exact (hAs ((himg p).2 h)).2 ⟨p, hp, rfl⟩

end IGBlueprint.Lib.N25_6Fin
