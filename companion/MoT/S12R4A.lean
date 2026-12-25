import MoT.Anc12Def
import MoT.S12R1
import MoT.S12R4Def

/-!
# 12-R4, part A (deterministic): covered sets

* `Covered.image`: the word is invariant under conformal maps;
* `Covered.null`, `Covered.locRem`: a closed set which is covered in `Ω` is locally removable there (the category argument of the text).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

namespace MoT.S12R4

theorem Covered.mono {S S' : Set ℂ} (h : Covered S) (hS : S' ⊆ S) : Covered S' := by
  obtain ⟨I, h1, h2, h3⟩ := h
  exact ⟨I, h1, h2, fun p hp => h3 p (hS hp)⟩

theorem Covered.iUnion {ι : Type*} [Countable ι] {S : ι → Set ℂ} (h : ∀ i, Covered (S i)) : Covered (⋃ i, S i) := by
  choose I h1 h2 h3 using h
  refine ⟨⋃ i, I i, countable_iUnion h1, fun i hi => ?_, fun p hp V hV => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hi
    exact h2 j i hj
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨i, hi, h4⟩ := h3 j p hj V hV
    exact ⟨i, mem_iUnion.2 ⟨j, hi⟩, h4⟩

theorem Covered.empty : Covered ∅ := ⟨∅, countable_empty, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

/-- The segments of deep levels lie in the neighbourhood of the chart. -/
theorem seg_eventually {a b : ℝ} {N : Set ℂ} (hab : a < b) (hN : IsOpen N) (hb : S12R1.base a b ⊆ N) :
    ∀ᶠ n : ℕ in atTop, ∀ j < 2 ^ n, S12R1.seg a b n j ⊆ N ∩ {z | 0 < z.im} := by
  have hK : IsCompact (S12R1.base a b) := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨ε, hε, hεN⟩ := hK.exists_thickening_subset_open hN hb
  have hl : Tendsto (fun n : ℕ => (b - a) / 2 ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (b - a)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [one_div, inv_pow]; rfl
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))
  -- each centre point of a deep level is near the interval
  have hc : ∀ n, n₀ ≤ n → ∀ j < 2 ^ n, S12R1.cen a b n j ∈
      (Icc a b ×ℂ Ioo 0 (ε / 4) : Set ℂ) := by
    intro n hn j hj
    have h1 : 0 < (b - a) / 2 ^ n := div_pos (sub_pos.2 hab) (by positivity)
    have h2 : ((j : ℝ) + 1) * ((b - a) / 2 ^ n) ≤ b - a := by
      have h3 : (j : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hj
      calc ((j : ℝ) + 1) * ((b - a) / 2 ^ n) ≤ 2 ^ n * ((b - a) / 2 ^ n) := by gcongr
        _ = b - a := by field_simp
    have h4 : 0 ≤ (j : ℝ) * ((b - a) / 2 ^ n) := by positivity
    rw [S12R1.cen, Complex.mem_reProdIm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by linarith, ?_⟩
    linarith [hn₀ n hn]
  have hconv : Convex ℝ (Icc a b ×ℂ Ioo 0 (ε / 4) : Set ℂ) :=
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)
  refine eventually_atTop.2 ⟨n₀ + 1, fun n hn j hj => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j / 2 < 2 ^ m := by rw [pow_succ] at hj; omega
  refine (hconv.segment_subset (hc _ (by omega) j hj) (hc m (by omega) _ hj')).trans fun z hz => ?_
  rw [Complex.mem_reProdIm] at hz
  refine ⟨hεN (Metric.mem_thickening_iff.2 ⟨(z.re : ℂ), ⟨z.re, hz.1, rfl⟩, ?_⟩), hz.2.1⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Complex.sub_re, Complex.ofReal_re, sub_self, abs_zero, Complex.sub_im, Complex.ofReal_im, sub_zero, zero_add]
  rw [abs_of_pos hz.2.1]
  linarith [hz.2.2]

/-- **One chart moved by a conformal map** which is Lipschitz on the bounded image of the chart. -/
theorem good_comp {i : Cht} (hi : i.Good) {G : ℂ → ℂ} {O : Set ℂ} (hd : DifferentiableOn ℂ G O) (hinj : InjOn G O)
    (hO : i.image ⊆ O) (hb : Bornology.IsBounded i.image) {K : ℝ≥0} (hK : LipschitzOnWith K G i.image) :
    Cht.Good (i.1, i.2.1, i.2.2.1, G ∘ i.2.2.2) := by
  obtain ⟨a, b, N, F⟩ := i
  simp only [Cht.Good, Cht.image] at *
  have m1 : MapsTo F (N ∩ {z | 0 < z.im}) O := fun z hz => hO ⟨z, Or.inl hz, rfl⟩
  have m2 : MapsTo F (S12R1.base a b) O := fun z hz => hO ⟨z, Or.inr hz, rfl⟩
  refine ⟨hi.lt, hi.isOpen, hi.base_subset, ?_, hd.comp hi.holo m1, hinj.comp hi.inj m1, ?_, ?_⟩
  · exact hd.continuousOn.comp hi.cont fun z hz => hO ⟨z, hz, rfl⟩
  · rintro z hz ⟨w, hw, hwz⟩
    exact hi.mapsTo hz ⟨w, hw, hinj (m2 hw) (m1 hz) hwz⟩
  · obtain ⟨C, δ, hδ, h⟩ := hi.decay
    refine ⟨K ^ 2 * C, δ, hδ, ?_⟩
    filter_upwards [h, seg_eventually hi.lt hi.isOpen hi.base_subset] with n h1 h2
    calc ∑ j ∈ Finset.range (2 ^ n), Metric.diam ((G ∘ F) '' S12R1.seg a b n j) ^ 2
        ≤ ∑ j ∈ Finset.range (2 ^ n), K ^ 2 * Metric.diam (F '' S12R1.seg a b n j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h3 : F '' S12R1.seg a b n j ⊆ F '' (N ∩ {z | 0 < z.im} ∪ S12R1.base a b) :=
            image_mono ((h2 j (Finset.mem_range.1 hj)).trans subset_union_left)
          rw [← mul_pow, image_comp]
          refine pow_le_pow_left₀ Metric.diam_nonneg ?_ 2
          refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          exact (hK.dist_le_mul x (h3 hx) y (h3 hy)).trans
            (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem (hb.subset h3) hx hy) K.2)
      _ = K ^ 2 * ∑ j ∈ Finset.range (2 ^ n), Metric.diam (F '' S12R1.seg a b n j) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ K ^ 2 * (C * (2 : ℝ) ^ (-(δ * n))) := by gcongr
      _ = _ := by ring

/-- **Covered sets move by conformal maps.** -/
theorem Covered.image {S O : Set ℂ} (h : Covered S) (hO : IsOpen O) (hS : S ⊆ O) {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G O)
    (hinj : InjOn G O) : Covered (G '' S) := by
  obtain ⟨I, h1, h2, h3⟩ := h
  refine ⟨(fun i : Cht => ((i.1, i.2.1, i.2.2.1, G ∘ i.2.2.2) : Cht)) '' I ∩ {j | j.Good}, (h1.image _).mono inter_subset_left,
    fun i hi => hi.2, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ V hV
  have hOp : O ∈ 𝓝 p := hO.mem_nhds (hS hp)
  have hc : ContDiffAt ℝ 1 G p := ((hd.contDiffOn hO).contDiffAt hOp).restrict_scalars ℝ
  obtain ⟨K, t, ht, hK⟩ := hc.exists_lipschitzOnWith
  have hV' : G ⁻¹' V ∈ 𝓝 p := (hd.continuousOn.continuousAt hOp).preimage_mem_nhds hV
  obtain ⟨i, hi, hpi, hiV⟩ := h3 p hp _ (inter_mem (inter_mem ht hOp) (inter_mem (Metric.ball_mem_nhds p one_pos) hV'))
  refine ⟨_, ⟨⟨i, hi, rfl⟩, good_comp (h2 i hi) hd hinj (fun z hz => (hiV hz).1.2)
    (Metric.isBounded_ball.subset fun z hz => (hiV hz).2.1) (hK.mono fun z hz => (hiV hz).1.1)⟩, ?_, ?_⟩
  · obtain ⟨x, hx, hxp⟩ := hpi
    exact ⟨x, hx, congrArg G hxp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hiV ⟨x, hx, rfl⟩).2.2

theorem Cht.Good.isShadowArc {i : Cht} (h : i.Good) : S12R1.IsShadowArc i.arc := ⟨_, _, _, _, h, rfl⟩

/-- A covered set has area zero. -/
theorem Covered.null {S : Set ℂ} (h : Covered S) : volume S = 0 := by
  obtain ⟨I, h1, h2, h3⟩ := h
  refine measure_mono_null (t := ⋃ i ∈ I, i.arc) (fun p hp => ?_)
    ((measure_biUnion_null_iff h1).2 fun i hi => S12R1.volume_eq_zero (h2 i hi).isShadowArc)
  obtain ⟨i, hi, hpi, -⟩ := h3 p hp univ univ_mem
  exact mem_iUnion₂.2 ⟨i, hi, hpi⟩

/-- **The category argument** (end of the proof of 12.1). A closed set of area zero whose part in `Ω` is covered is locally removable
in `Ω`. -/
theorem Covered.locRem {c Ω : Set ℂ} (hc : IsClosed c) (h0 : volume c = 0) (h : Covered (c ∩ Ω)) : Anc.LocRem Ω c := by
  obtain ⟨I, h1, h2, h3⟩ := h
  intro U hU ho S hS hd hi
  suffices h4 : DifferentiableOn ℂ S U from ⟨h4, S12R1.injOn_of_null hc h0 ho h4 hi⟩
  set G : Set ℂ := {z | ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ S w} with hG
  have hGo : IsOpen G := isOpen_setOfPred_eventually_nhds
  set B : Set ℂ := U ∩ Gᶜ with hB
  by_contra hbad
  have hne : B.Nonempty := by
    by_contra h4
    refine hbad fun z hz => ?_
    have h5 : z ∈ G := by
      by_contra h6
      exact h4 ⟨z, hz, h6⟩
    exact (show ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ S w from h5).self_of_nhds.differentiableWithinAt
  have hBc : B ⊆ c := by
    rintro z ⟨hz, hzG⟩
    by_contra h4
    have h5 : IsOpen (U \ c) := ho.sdiff hc
    refine hzG ?_
    filter_upwards [h5.mem_nhds ⟨hz, h4⟩] with w hw
    exact (hd w hw).differentiableAt (h5.mem_nhds hw)
  have hloc : IsLocallyClosed B := ho.isLocallyClosed.inter hGo.isClosed_compl.isLocallyClosed
  have : LocallyCompactSpace B := hloc.locallyCompactSpace
  have : Nonempty B := hne.to_subtype
  have : Countable I := h1.to_subtype
  obtain ⟨⟨i, hiI⟩, hint⟩ := nonempty_interior_of_iUnion_of_closed (X := B) (f := fun i : I => Subtype.val ⁻¹' i.1.arc)
    (fun i => (S12R1.IsShadowArc.isCompact (h2 i.1 i.2).isShadowArc).isClosed.preimage continuous_subtype_val) (by
      refine eq_univ_of_forall fun p => ?_
      obtain ⟨i, hi, hpi, -⟩ := h3 p.1 ⟨hBc p.2, hU p.2.1⟩ univ univ_mem
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hpi⟩)
  obtain ⟨b, hb⟩ := hint
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (isOpen_interior (s := (Subtype.val ⁻¹' i.arc : Set B)))
  have hbV : b.1 ∈ V := by rw [← hVe] at hb; exact hb
  have hVA : ∀ z ∈ B, z ∈ V → z ∈ i.arc := fun z hz hzV => by
    have h4 : (⟨z, hz⟩ : B) ∈ Subtype.val ⁻¹' V := hzV
    rw [hVe] at h4
    exact (interior_subset h4 : (⟨z, hz⟩ : B) ∈ (Subtype.val ⁻¹' i.arc : Set B))
  have hA := (h2 i hiI).isShadowArc
  have hAcl : IsClosed i.arc := (S12R1.IsShadowArc.isCompact hA).isClosed
  have hW : IsOpen (V ∩ U) := hV.inter ho
  have hd' : DifferentiableOn ℂ S ((V ∩ U) \ i.arc) := fun z hz => by
    have h5 : z ∈ G := by
      by_contra h6
      exact hz.2 (hVA z ⟨hz.1.2, h6⟩ hz.1.1)
    exact (show ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ S w from h5).self_of_nhds.differentiableWithinAt
  have hi' : InjOn S ((V ∩ U) \ i.arc) :=
    S12R1.injOn_of_null hc h0 (hW.sdiff hAcl) hd' (hi.mono (fun z hz => ⟨hz.1.1.2, hz.2⟩ : ((V ∩ U) \ i.arc) \ c ⊆ U \ c))
  have h6 := (S12R1.removable hA hW (hS.mono inter_subset_right) hd' hi').1
  refine b.2.2 ?_
  filter_upwards [hW.mem_nhds ⟨hbV, b.2.1⟩] with w hw
  exact (h6 w hw).differentiableAt (hW.mem_nhds hw)

/-- The form which is used for the whole plane without the mark. -/
theorem Covered.conclusion {c : Set ℂ} (hc : IsClosed c) (h : Covered (c \ {0})) :
    volume c = 0 ∧ Anc.LocRem {0}ᶜ c := by
  have h0 : volume c = 0 := measure_mono_null (fun z hz => by
    by_cases h1 : z = 0
    · exact Or.inr h1
    · exact Or.inl ⟨hz, h1⟩) (measure_union_null h.null (by simp : volume ({0} : Set ℂ) = 0))
  exact ⟨h0, Covered.locRem hc h0 h⟩

end MoT.S12R4
