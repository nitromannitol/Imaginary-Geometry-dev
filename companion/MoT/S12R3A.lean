import MoT.S12R1
import MoT.S12R2B
import MoT.Anc12Def

/-! # 12-R3, first part (deterministic): sets covered by countably many arcs with summable shadows

* `Cov S`: `S` is covered by countably many arcs as in 12-R1.
* `cov_image`: the image of the chord of 12-R2 under a conformal map of the half-plane is covered.
* `volume_zero`, `locRem`: a closed set in the closed half-plane whose part in the open half-plane is
  covered has area zero and is locally removable (Baire). -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology QuantumZipper
open MoT.S12R1 (base cen seg IsShadowChart IsShadowArc)

namespace MoT.S12R3

/-- `S` is covered by countably many arcs with summable shadows. -/
def Cov (S : Set ℂ) : Prop :=
  ∃ 𝒜 : Set (Set ℂ), 𝒜.Countable ∧ (∀ A ∈ 𝒜, IsShadowArc A) ∧ S ⊆ ⋃₀ 𝒜

theorem Cov.mono {S T : Set ℂ} (h : S ⊆ T) (hT : Cov T) : Cov S := by
  obtain ⟨𝒜, h1, h2, h3⟩ := hT
  exact ⟨𝒜, h1, h2, h.trans h3⟩

theorem Cov.iUnion {ι : Type*} [Countable ι] {S : ι → Set ℂ} (h : ∀ i, Cov (S i)) : Cov (⋃ i, S i) := by
  choose 𝒜 h1 h2 h3 using h
  refine ⟨⋃ i, 𝒜 i, countable_iUnion h1, fun A hA => ?_, iUnion_subset fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    exact h2 i A hi
  · exact (h3 i).trans (sUnion_subset_sUnion (subset_iUnion 𝒜 i))

/-- The segments of the levels from `1` on lie in the box over `[a, b]`. -/
theorem seg_subset {a b : ℝ} (hab : a < b) {n j : ℕ} (hn : 1 ≤ n) (hj : j < 2 ^ n) :
    seg a b n j ⊆ Icc a b ×ℂ Ioc 0 (3 * (b - a)) := by
  have hc : Convex ℝ (Icc a b ×ℂ Ioc 0 (3 * (b - a))) := by
    intro x hx y hy s t hs ht hst
    rw [Complex.mem_reProdIm] at hx hy ⊢
    have h1 := convex_Icc a b hx.1 hy.1 hs ht hst
    have h2 := convex_Ioc 0 (3 * (b - a)) hx.2 hy.2 hs ht hst
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨h1, h2⟩
  have key : ∀ m i : ℕ, i < 2 ^ m → cen a b m i ∈ Icc a b ×ℂ Ioc 0 (3 * (b - a)) := by
    intro m i hi
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have hi' : (i : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hi
    have hd : 0 < b - a := sub_pos.2 hab
    have hl : 0 < (b - a) / 2 ^ m := div_pos hd h2
    have hle : (b - a) / 2 ^ m ≤ b - a := div_le_self hd.le h1
    have hm : (2 : ℝ) ^ m * ((b - a) / 2 ^ m) = b - a := by field_simp
    have hre : (cen a b m i).re = a + (i + 1 / 2) * ((b - a) / 2 ^ m) := by
      rw [cen, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have him : (cen a b m i).im = (b - a) / 2 ^ m := by
      rw [cen, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rw [Complex.mem_reProdIm, hre, him]
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    refine ⟨⟨le_add_of_nonneg_right (by positivity), ?_⟩, hl, by linarith⟩
    have : ((i : ℝ) + 1 / 2) * ((b - a) / 2 ^ m) ≤ 2 ^ m * ((b - a) / 2 ^ m) :=
      mul_le_mul_of_nonneg_right (by linarith) hl.le
    linarith
  refine hc.segment_subset (key n j hj) (key (n - 1) (j / 2) ?_)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at hj
  simpa using Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hj)

/-- **A conformal image of a small arc is an arc with summable shadows.** -/
theorem arc_image {f F : ℂ → ℂ} {a b : ℝ} {N : Set ℂ} (hF : IsShadowChart a b N F)
    (hbox : Icc a b ×ℂ Ioc 0 (3 * (b - a)) ⊆ N) (hf : DifferentiableOn ℂ f H) (hi : InjOn f H)
    {p : ℂ} {r : ℝ} (hr : Metric.closedBall p r ⊆ H)
    (hsub : F '' (N ∩ {z | 0 < z.im} ∪ base a b) ⊆ Metric.closedBall p r) :
    IsShadowArc (f '' (F '' base a b)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    (((hf.analyticOnNhd isOpen_H).deriv.continuousOn).mono hr)
  have hlip : ∀ x ∈ Metric.closedBall p r, ∀ y ∈ Metric.closedBall p r,
      dist (f x) (f y) ≤ max M 0 * dist x y := fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall p r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hf.differentiableAt (isOpen_H.mem_nhds (hr hz)))
      (fun z hz => (hM z hz).trans (le_max_left _ _)) hy hx
  have hmN : MapsTo F (N ∩ {z | 0 < z.im}) (Metric.closedBall p r) := fun z hz => hsub ⟨z, Or.inl hz, rfl⟩
  have hmb : MapsTo F (N ∩ {z | 0 < z.im} ∪ base a b) (Metric.closedBall p r) := fun z hz => hsub ⟨z, hz, rfl⟩
  have himg : f '' (F '' base a b) = (f ∘ F) '' base a b := (image_comp f F _).symm
  refine ⟨a, b, N, f ∘ F, ⟨hF.lt, hF.isOpen, hF.base_subset, ?_, ?_, ?_, ?_, ?_⟩, himg⟩
  · exact (hf.continuousOn.mono hr).comp hF.cont hmb
  · exact (hf.mono hr).comp hF.holo hmN
  · exact (hi.mono hr).comp hF.inj hmN
  · rintro z hz ⟨x, hx, hxz⟩
    refine hF.mapsTo hz ⟨x, hx, ?_⟩
    exact hi (hr (hmb (Or.inr hx))) (hr (hmN hz)) hxz
  · obtain ⟨C, δ, hδ, hC⟩ := hF.decay
    refine ⟨max M 0 ^ 2 * C, δ, hδ, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with n h1 hn
    calc ∑ j ∈ Finset.range (2 ^ n), Metric.diam ((f ∘ F) '' seg a b n j) ^ 2
        ≤ ∑ j ∈ Finset.range (2 ^ n), max M 0 ^ 2 * Metric.diam (F '' seg a b n j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hs : seg a b n j ⊆ N ∩ {z | 0 < z.im} := fun z hz => by
            have h3 := seg_subset hF.lt hn (Finset.mem_range.1 hj) hz
            exact ⟨hbox h3, (Complex.mem_reProdIm.1 h3).2.1⟩
          have hb : Bornology.IsBounded (F '' seg a b n j) :=
            Metric.isBounded_closedBall.subset (image_subset_iff.2 fun z hz => hmN (hs hz))
          rw [← mul_pow]
          refine pow_le_pow_left₀ Metric.diam_nonneg (Metric.diam_le_of_forall_dist_le
            (mul_nonneg (le_max_right _ _) Metric.diam_nonneg) ?_) 2
          rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
          exact (hlip _ (hmN (hs hz)) _ (hmN (hs hw))).trans (mul_le_mul_of_nonneg_left
            (Metric.dist_le_diam_of_mem hb ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩) (le_max_right _ _))
      _ = max M 0 ^ 2 * ∑ j ∈ Finset.range (2 ^ n), Metric.diam (F '' seg a b n j) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ max M 0 ^ 2 * (C * (2 : ℝ) ^ (-(δ * n))) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = max M 0 ^ 2 * C * (2 : ℝ) ^ (-(δ * n)) := (mul_assoc _ _ _).symm

/-- **The conformal image of a chord with slit maps is covered.** -/
theorem cov_image {η : ℝ → ℂ} (hη : IsSimpleChord η) (hS : ∀ T : ℚ, 0 < T → ∃ F, S12R2.Slit η T F)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) : Cov (f '' (η '' Ioi 0)) := by
  obtain ⟨a, b, F, hP, hsmall⟩ := S12R2.exists_family hη hS
  set J : Set ℕ := {n | ∃ (p : ℂ) (r : ℝ), Metric.closedBall p r ⊆ H ∧
    F n '' (S12R2.nbhd (a n) (b n) ∩ {z | 0 < z.im} ∪ base (a n) (b n)) ⊆ Metric.closedBall p r}
  refine ⟨(fun n => f '' (F n '' base (a n) (b n))) '' J, (to_countable J).image _, ?_, ?_⟩
  · rintro _ ⟨n, ⟨p, r, h1, h2⟩, rfl⟩
    exact arc_image (hP n).chart (hP n).box hf hi h1 h2
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htH : η t ∈ H := hη.2.2.2.1 t ht
    obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_H.mem_nhds htH)
    have h0 : η t ∉ ({0} : Set ℂ) := fun h => by
      rw [mem_singleton_iff.1 h] at htH
      exact lt_irrefl (0 : ℝ) htH
    obtain ⟨n, ⟨x, hx, hxt⟩, h2⟩ := hsmall (η t) ⟨⟨t, Ioi_subset_Ici_self ht, rfl⟩, h0⟩ _
      (Metric.closedBall_mem_nhds (η t) hr0)
    exact ⟨_, ⟨n, ⟨η t, r, hr, h2⟩, rfl⟩, F n x, ⟨x, ⟨x, Ioo_subset_Icc_self hx, rfl⟩, rfl⟩, by rw [hxt]⟩

/-- A covered set has area zero. -/
theorem Cov.null {S : Set ℂ} (h : Cov S) : volume S = 0 := by
  obtain ⟨𝒜, h1, h2, h3⟩ := h
  exact measure_mono_null h3 ((measure_sUnion_null_iff h1).2 fun A hA => S12R1.volume_eq_zero (h2 A hA))

/-- **The Baire step.** A closed set of area zero, covered in the open set `Ω`, is locally removable there. -/
theorem locRem {Ω c : Set ℂ} (hc : IsClosed c) (h0 : volume c = 0) (h : Cov (c ∩ Ω)) : Anc.LocRem Ω c := by
  intro U hU ho S hS hd hi
  suffices hD : DifferentiableOn ℂ S U from ⟨hD, S12R1.injOn_of_null hc h0 ho hD hi⟩
  obtain ⟨𝒜, h1, h2, h3⟩ := h
  -- the points around which `S` is holomorphic
  set G : Set ℂ := {z | AnalyticAt ℂ S z} with hG
  have hGo : IsOpen G := isOpen_analyticAt ℂ S
  have hoff : U \ c ⊆ G := fun z hz => hd.analyticAt ((ho.sdiff hc).mem_nhds hz)
  suffices hB : U \ G = ∅ from fun z hz => by
    have : z ∈ G := by
      by_contra hn
      exact (hB ▸ (⟨hz, hn⟩ : z ∈ U \ G) : z ∈ (∅ : Set ℂ))
    exact (show AnalyticAt ℂ S z from this).differentiableAt.differentiableWithinAt
  by_contra hne
  set B : Set ℂ := U \ G with hBdef
  have hBn : Nonempty B := (nonempty_iff_ne_empty.2 hne).to_subtype
  have hBl : IsLocallyClosed B := ho.isLocallyClosed.inter hGo.isClosed_compl.isLocallyClosed
  have : LocallyCompactSpace B := hBl.locallyCompactSpace
  have hcount : Countable 𝒜 := h1.to_subtype
  have hcov : (⋃ A : 𝒜, ((↑) : B → ℂ) ⁻¹' (A : Set ℂ)) = univ := by
    refine eq_univ_of_forall fun z => ?_
    have hzc : (z : ℂ) ∈ c := by
      by_contra hn
      exact z.2.2 (hoff ⟨z.2.1, hn⟩)
    obtain ⟨A, hA, hz⟩ := h3 ⟨hzc, hU z.2.1⟩
    exact mem_iUnion.2 ⟨⟨A, hA⟩, hz⟩
  obtain ⟨⟨A, hA⟩, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun A : 𝒜 => (h2 A A.2).isCompact.isClosed.preimage continuous_subtype_val) hcov
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 (isOpen_interior (s := ((↑) : B → ℂ) ⁻¹' A))
  have hxV : (x : ℂ) ∈ V := by
    have : x ∈ ((↑) : B → ℂ) ⁻¹' V := by rw [hV]; exact hx
    exact this
  have hVB : ∀ z ∈ V ∩ B, z ∈ A := fun z hz => by
    have h4 : (⟨z, hz.2⟩ : B) ∈ ((↑) : B → ℂ) ⁻¹' V := hz.1
    rw [hV] at h4
    have h6 : (⟨z, hz.2⟩ : B) ∈ ((↑) : B → ℂ) ⁻¹' A := interior_subset h4
    exact h6
  have hAc : IsClosed A := (h2 A hA).isCompact.isClosed
  have hW : IsOpen (V ∩ U) := hVo.inter ho
  have hdA : DifferentiableOn ℂ S ((V ∩ U) \ A) := fun z hz => by
    have : z ∈ G := by
      by_contra hn
      exact hz.2 (hVB z (show z ∈ V ∩ (U \ G) from ⟨hz.1.1, hz.1.2, hn⟩))
    exact (show AnalyticAt ℂ S z from this).differentiableAt.differentiableWithinAt
  have hiA : InjOn S ((V ∩ U) \ A) := S12R1.injOn_of_null hc h0 (hW.sdiff hAc) hdA
    (hi.mono (show ((V ∩ U) \ A) \ c ⊆ U \ c from fun z hz => ⟨hz.1.1.2, hz.2⟩))
  have h5 := (S12R1.removable (h2 A hA) hW (hS.mono inter_subset_right) hdA hiA).1
  exact x.2.2 (h5.analyticAt (hW.mem_nhds (show (x : ℂ) ∈ V ∩ U from ⟨hxV, x.2.1⟩)))

end MoT.S12R3
