import IGBlueprint.Lib.N25_6WindowReadMeas
import MoT.S31TC

/-!
# 31.Top: the components of the complement of a locally connected compactum shrink

Text: `paper/parts/43-sweep.tex`, lines 300-309 ("the diameters of distinct disconnected disks tend to zero").

`K` is a compact locally connected subset of the sphere `Sph`. Connectedness of `K` is not needed.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Topology IGBlueprint

namespace MoT.S31T

/-- **31.Top.** For a compact locally connected set `K` in the sphere and `δ > 0`, only finitely many components of the
complement of `K` have spherical diameter larger than `δ`. -/
theorem finite_large_comps {K : Set Sph} (hK : IsCompact K) [LocallyConnectedSpace K] {δ : ℝ} (hδ : 0 < δ) :
    {U | IsComp Kᶜ U ∧ δ < sDiam U}.Finite := by
  let _ : MetricSpace Sph := Lib.CurveBorel.sphMetric
  refine (finite_comps_image hK (f := Lib.CurveBorel.vec) Lib.CurveBorel.vec_continuous
    (δ := δ / 2) (half_pos hδ)).subset ?_
  rintro U ⟨hU, hd⟩
  refine ⟨hU, ?_⟩
  by_contra! h
  refine absurd hd (not_lt.2 (Real.sSup_le ?_ hδ.le))
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h1 := h x hx y hy
  rw [dist_eq_norm, Lib.CurveBorel.norm_vec_sub] at h1
  have h2 := Lib.CurveBorel.sdist_le_pi_mul x y
  nlinarith [Real.pi_le_four, Lib.CurveBorel.sarg_nonneg x y]

/-- The same read in the plane, when `∞ ∈ K`: only finitely many components have a point in the disk of radius `R` and
another point at distance more than `ε` from it. -/
theorem finite_large_comps_plane {K : Set Sph} (hK : IsCompact K) [LocallyConnectedSpace K] (hp : pole ∈ K) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    {A : Set ℂ | IsComp (pt ⁻¹' Kᶜ) A ∧ ∃ x ∈ A, ‖x‖ ≤ R ∧ ∃ y ∈ A, ε < dist x y}.Finite := by
  have hB : pt '' (pt ⁻¹' Kᶜ) = Kᶜ := Lib.SphereTopology.image_preimage_pt fun h => h hp
  have hR0 : 0 ≤ |R| := abs_nonneg R
  let δ : ℝ := ε / ((1 + |R|) * (1 + |R| + ε))
  have hδ : 0 < δ := by positivity
  refine Set.Finite.of_injOn (f := image pt) ?_ isOpenEmbedding_pt.injective.image_injective.injOn
    (finite_comps_image hK (f := Lib.CurveBorel.vec) Lib.CurveBorel.vec_continuous hδ)
  rintro _ ⟨⟨z, hz, rfl⟩, x, hx, hxR, y, hy, hxy⟩
  refine ⟨⟨pt z, hz, by rw [image_comp hz, hB]⟩, pt x, mem_image_of_mem _ hx, pt y, mem_image_of_mem _ hy, ?_⟩
  rw [dist_eq_norm, Lib.CurveBorel.norm_vec_sub]
  have he : Lib.CurveBorel.sarg (pt x) (pt y) = ‖x - y‖ / (√(1 + ‖x‖ ^ 2) * √(1 + ‖y‖ ^ 2)) := rfl
  have hs : ∀ w : ℂ, √(1 + ‖w‖ ^ 2) ≤ 1 + ‖w‖ := fun w =>
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg w]⟩
  have hd : ε < ‖x - y‖ := by rwa [← dist_eq_norm]
  have hx1 : √(1 + ‖x‖ ^ 2) ≤ 1 + |R| := (hs x).trans (by linarith [le_abs_self R])
  have hy1 : √(1 + ‖y‖ ^ 2) ≤ 1 + |R| + ‖x - y‖ := (hs y).trans (by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith [le_abs_self R])
  have h1 : δ ≤ ‖x - y‖ / ((1 + |R|) * (1 + |R| + ‖x - y‖)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (1 + |R|) * (1 + |R|) * (‖x - y‖ - ε) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : ‖x - y‖ / ((1 + |R|) * (1 + |R| + ‖x - y‖)) ≤ Lib.CurveBorel.sarg (pt x) (pt y) := by
    rw [he]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (mul_le_mul hx1 hy1 (by positivity) (by positivity))
  linarith

/-- The form of 31.B3: `f` is a continuous map of a compact locally connected space (a compact interval) into the sphere,
and the components are those of the open half-plane without the range of `f` (so `K = f(X) ∪ ℝ ∪ {∞}`). -/
theorem finite_large_comps_half {X : Type} [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X] {f : X → Sph}
    (hf : Continuous f) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    {A : Set ℂ | IsComp (H \ pt ⁻¹' range f) A ∧ ∃ x ∈ A, ‖x‖ ≤ R ∧ ∃ y ∈ A, ε < dist x y}.Finite := by
  have := InteractingSLE.locallyConnectedSpace_onePoint_real
  let r : OnePoint ℝ → Sph := OnePoint.map ((↑) : ℝ → ℂ)
  have hr : Continuous r := OnePoint.continuous_map Complex.continuous_ofReal
    (by simpa only [Filter.coclosedCompact_eq_cocompact] using
      Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact)
  have := locallyConnectedSpace_sum (X := OnePoint ℝ) (Y := X)
  have hc : Continuous (Sum.elim r f) := hr.sumElim hf
  have := locallyConnectedSpace_range_sph hc
  have hK : range (Sum.elim r f) = range r ∪ range f := Sum.elim_range r f
  refine (finite_large_comps_plane (isCompact_range hc) ⟨Sum.inl OnePoint.infty, rfl⟩ R hε).subset ?_
  rintro _ ⟨⟨z, hz, rfl⟩, h⟩
  refine ⟨?_, h⟩
  have hsub : H \ pt ⁻¹' range f ⊆ pt ⁻¹' (range (Sum.elim r f))ᶜ := by
    rintro w ⟨hw, hwf⟩ hwK
    rw [hK] at hwK
    rcases hwK with ⟨t, ht⟩ | h
    · induction t using OnePoint.rec with
      | infty => exact OnePoint.infty_ne_coe w ht
      | coe t =>
        have h1 : (t : ℂ) = w := isOpenEmbedding_pt.injective ht
        have h2 : 0 < w.im := hw
        rw [← h1, Complex.ofReal_im] at h2
        exact lt_irrefl _ h2
    · exact hwf h
  refine ⟨z, hsub hz, Subset.antisymm (connectedComponentIn_mono z hsub) ?_⟩
  have hzC := mem_connectedComponentIn (hsub hz)
  have hC := connectedComponentIn_subset (pt ⁻¹' (range (Sum.elim r f))ᶜ) z
  have hH : connectedComponentIn (pt ⁻¹' (range (Sum.elim r f))ᶜ) z ⊆ {w | 0 < w.im} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := {w | w.im < 0})
      (isOpen_lt continuous_const Complex.continuous_im) (isOpen_lt Complex.continuous_im continuous_const)
      (Set.disjoint_left.2 fun w (h1 : 0 < w.im) (h2 : w.im < 0) => lt_asymm h1 h2) (fun w hw => ?_) ⟨z, hzC, hz.1⟩
    rcases lt_trichotomy w.im 0 with h | h | h
    · exact Or.inr h
    · refine absurd ⟨Sum.inl (w.re : OnePoint ℝ), ?_⟩ (hC hw)
      exact congrArg pt (Complex.ext rfl h.symm)
    · exact Or.inl h
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC fun w hw =>
    ⟨hH hw, fun h => hC hw (hK ▸ Or.inr h)⟩

/-- The same for a path on a compact interval, for example `η[0,T]`. -/
theorem finite_large_comps_path {a b : ℝ} (hab : a ≤ b) {η : ℝ → Sph} (h : ContinuousOn η (Icc a b)) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    {A : Set ℂ | IsComp (H \ pt ⁻¹' (η '' Icc a b)) A ∧ ∃ x ∈ A, ‖x‖ ≤ R ∧ ∃ y ∈ A, ε < dist x y}.Finite := by
  have : LocallyConnectedSpace (Icc a b) := (isQuotientMap_projIcc (h := hab)).isCoinducing.locallyConnectedSpace
  have h1 := finite_large_comps_half (continuousOn_iff_continuous_domRestrict.1 h) R hε
  rwa [range_domRestrict] at h1

end MoT.S31T
