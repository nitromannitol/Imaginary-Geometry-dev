import InteractingSLE.Spec.Sec5.Aux61CptMirror
import InteractingSLE.Spec.Sec5.Aux61CptSeed
import InteractingSLE.Spec.Supplement.BHMeanReal
import InteractingSLE.Spec.Supplement.SB2FinCompP38
import InteractingSLE.Spec.Sec7.Aux2728Pocket
import InteractingSLE.WangWu.ReverseContactBdryChart
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane

/-!
# A hull read in a chart of a component (deterministic part)

`F` maps the half-plane onto a component `D` of `ℍ ∖ Λ`. A curve of the plane has trace `E` and hull `K` at
time `s`; the part of the curve in `closure D` is `F` of a chordal curve with trace `E'` and hull `K'` at
time `T`. Then `F(ℍ ∖ K')` is a component of `ℍ ∖ (K ∪ Λ)`, and the comparison map
`S = f_s ∘ F ∘ f_T'⁻¹` has vanishing imaginary part at every real point to the right of the left image of `0`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd)

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE HalfPlaneSep

/-- A connected set off `E` that meets the unbounded domain of `E` lies in it. -/
theorem subset_unbounded_of_meets {E C : Set ℂ} (hE : IsClosed E) (hC : IsPreconnected C) (hCE : C ⊆ H \ E)
    {q : ℂ} (hq : q ∈ C) (hqE : q ∈ H \ fillH E) : C ⊆ H \ fillH E :=
  (hC.subset_connectedComponentIn hq hCE).trans (connectedComponentIn_subset_H_diff_fillH hE hqE)

/-- A chordal curve seen in a chart `F` of a component `F(ℍ)` of `ℍ ∖ Λ`: `W, s, E` are the driver, the time and the trace
of the ambient curve, and `V, T, E'` those of the curve in the chart. -/
structure Scene (W : ℝ → ℝ) (s : ℝ) (E : Set ℂ) (V : ℝ → ℝ) (T : ℝ) (E' Λ : Set ℂ) (F A : ℂ → ℂ) : Prop where
  hW : Continuous W
  hW0 : W 0 = 0
  hs : 0 ≤ s
  hE : IsCompact E
  hK : fwdHull W s = fillH E
  hV : Continuous V
  hV0 : V 0 = 0
  hT : 0 ≤ T
  hE' : IsCompact E'
  hE'b : E' ⊆ Hbar
  hK' : fwdHull V T = fillH E'
  h0 : (0 : ℂ) ∈ E'
  hFd : DifferentiableOn ℂ F H
  hFc : ContinuousOn F Hbar
  hFi : InjOn F Hbar
  comp : ∃ z₀ ∈ H \ Λ, F '' H = connectedComponentIn (H \ Λ) z₀
  base : ∀ x : ℝ, 0 < x → (F x).im = 0 ∧ 0 < (F x).re
  bdry : ∀ x : ℝ, x ≠ 0 → F x ∈ Λ ∪ {z : ℂ | z.im = 0}
  log : IsDerivLog F A H
  arg : ∀ x : ℝ, 0 < x → Tendsto (fun z => (A z).im) (𝓝[H] (x : ℂ)) (𝓝 0)
  EE : F '' E' ⊆ E ∪ {z : ℂ | z.im = 0}
  EE' : E ∩ F '' H ⊆ F '' E'
  out : ∃ q ∈ H \ fwdHull V T, F q ∈ H \ fwdHull W s
  alive : ∀ (x : ℝ) (v : ℝ → ℂ), QuantumZipper.IsForwardSol W (x : ℂ) s v → (x : ℂ) ∉ E
  tip : 0 < T → F '' E' ⊆ E ∧ ∃ l : Filter ℂ, l.NeBot ∧ (∀ᶠ q in l, q ∈ H \ fwdHull V T) ∧
    Tendsto (fwdMap V T) l (𝓝 0) ∧ Tendsto (fun q => fwdMap W s (F q)) l (𝓝 0)

namespace Scene

variable {W V : ℝ → ℝ} {s T : ℝ} {E E' Λ : Set ℂ} {F A : ℂ → ℂ} (S : Scene W s E V T E' Λ F A)
include S

theorem mapsTo : MapsTo F H (H \ Λ) := fun z hz => by
  obtain ⟨z₀, -, he⟩ := S.comp
  have : F z ∈ F '' H := mem_image_of_mem F hz
  rw [he] at this
  exact connectedComponentIn_subset _ _ this

theorem injH : InjOn F H := S.hFi.mono fun z (hz : 0 < z.im) => (le_of_lt hz : 0 ≤ z.im)

theorem inter_E' {q : ℂ} (hq : q ∈ H \ fwdHull V T) : q ∉ E' := by
  rw [S.hK'] at hq
  exact (H_diff_fillH_subset_H_diff S.hE'.isClosed hq).2

theorem image_subset : F '' (H \ fwdHull V T) ⊆ H \ (fwdHull W s ∪ Λ) := by
  have h1 : F '' (H \ fwdHull V T) ⊆ H \ E := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(S.mapsTo hq.1).1, fun hE => ?_⟩
    obtain ⟨q', hq', he⟩ := S.EE' ⟨hE, mem_image_of_mem F hq.1⟩
    have := S.hFi (S.hE'b hq') (le_of_lt (show (0 : ℝ) < q.im from hq.1)) he
    rw [this] at hq'
    exact S.inter_E' hq hq'
  have hpre : IsPreconnected (F '' (H \ fwdHull V T)) := by
    refine IsPreconnected.image ?_ F (S.hFd.continuousOn.mono sdiff_subset)
    rw [S.hK']
    exact isPreconnected_H_diff_fillH S.hE'.isClosed S.hE'.isBounded
  obtain ⟨q, hq, hqK⟩ := S.out
  have h2 : F '' (H \ fwdHull V T) ⊆ H \ fwdHull W s := by
    rw [S.hK] at hqK ⊢
    exact subset_unbounded_of_meets S.hE.isClosed hpre h1 (mem_image_of_mem F hq) hqK
  rintro z hz
  refine ⟨(h2 hz).1, fun h => h.elim (h2 hz).2 fun hL => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hz
  exact (S.mapsTo hq.1).2 hL

/-- The holomorphic inverse of the chart. -/
theorem exists_inverse : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (F '' H) ∧ (∀ z ∈ H, G (F z) = z) := by
  have hi := S.injH
  refine ⟨(QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H S.hFd hi).symm, ?_, fun z hz => ?_⟩
  · exact QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H S.hFd hi
  · exact QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H S.hFd hi hz

/-- **The chart image of the unbounded domain is a component of the complement of the union.** -/
theorem image_eq_component : ∃ z₀ ∈ H \ (fwdHull W s ∪ Λ),
    F '' (H \ fwdHull V T) = connectedComponentIn (H \ (fwdHull W s ∪ Λ)) z₀ := by
  obtain ⟨q, hq, hqK⟩ := S.out
  have hqm : F q ∈ F '' (H \ fwdHull V T) := mem_image_of_mem F hq
  have hpre : IsPreconnected (F '' (H \ fwdHull V T)) := by
    refine IsPreconnected.image ?_ F (S.hFd.continuousOn.mono sdiff_subset)
    rw [S.hK']
    exact isPreconnected_H_diff_fillH S.hE'.isClosed S.hE'.isBounded
  refine ⟨F q, S.image_subset hqm, Subset.antisymm (hpre.subset_connectedComponentIn hqm S.image_subset) ?_⟩
  set C := connectedComponentIn (H \ (fwdHull W s ∪ Λ)) (F q) with hC
  have hCs : C ⊆ H \ (fwdHull W s ∪ Λ) := connectedComponentIn_subset _ _
  have hqC : F q ∈ C := mem_connectedComponentIn (S.image_subset hqm)
  have hCD : C ⊆ F '' H := by
    obtain ⟨z₀, hz₀, he⟩ := S.comp
    have hqD : F q ∈ connectedComponentIn (H \ Λ) z₀ := by rw [← he]; exact mem_image_of_mem F hq.1
    rw [he, connectedComponentIn_eq hqD]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hqC
      (hCs.trans (sdiff_subset_sdiff_right subset_union_right))
  obtain ⟨G, hGd, hG⟩ := S.exists_inverse
  have hGC : IsPreconnected (G '' C) :=
    isPreconnected_connectedComponentIn.image G (hGd.continuousOn.mono hCD)
  have hsub : G '' C ⊆ H \ E' := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hCD hw
    rw [hG z hz]
    refine ⟨hz, fun hzE => ?_⟩
    rcases S.EE (mem_image_of_mem F hzE) with h | h
    · refine (hCs hw).2 (Or.inl ?_)
      rw [S.hK]
      by_contra hn
      exact (H_diff_fillH_subset_H_diff S.hE.isClosed ⟨(hCs hw).1, hn⟩).2 h
    · exact absurd h (ne_of_gt (hCs hw).1)
  have hfin : G '' C ⊆ H \ fwdHull V T := by
    rw [S.hK'] at hq ⊢
    refine subset_unbounded_of_meets S.hE'.isClosed hGC hsub (mem_image_of_mem G hqC) ?_
    rw [hG q hq.1]; exact hq
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hCD hw
  have := hfin (mem_image_of_mem G hw)
  rw [hG z hz] at this
  exact mem_image_of_mem F this

/-! ### Boundary behaviour of the chart -/

/-- Landing points of the inverse map of the hull in the chart: on the trace, or at a surviving real point. -/
theorem cluster {ξ : ℝ} {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[H] (ξ : ℂ)) :
    ∃ q ∈ Hbar, Tendsto (fwdMapInv V T) 𝒰 (𝓝 q) ∧ (q ∈ E' ∨ ∃ x : ℝ, q = x ∧ x ≠ 0 ∧
      ∃ v, QuantumZipper.IsForwardSol V (x : ℂ) T v ∧ v T = ξ) := by
  have hH : ∀ᶠ y in (𝒰 : Filter ℂ), y ∈ H := h𝒰 self_mem_nhdsWithin
  have hlim : Tendsto (fun y : ℂ => y) 𝒰 (𝓝 (ξ : ℂ)) := h𝒰.trans nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := exists_norm_fwdMapInv_sub_le S.hV S.hV0 S.hT
  have hbd : ∀ᶠ y in (𝒰 : Filter ℂ), fwdMapInv V T y ∈ closedBall (ξ : ℂ) (C + 1) ∩ Hbar := by
    filter_upwards [hH, hlim (ball_mem_nhds _ one_pos)] with y hy hyb
    refine ⟨?_, le_of_lt (show (0 : ℝ) < _ from (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.hV S.hV0 S.hT hy).1)⟩
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hC y hy
    have h2 : ‖y - ξ‖ < 1 := by rw [← dist_eq_norm]; exact hyb
    calc ‖fwdMapInv V T y - ξ‖ = ‖(fwdMapInv V T y - y) + (y - ξ)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hcpt : IsCompact (closedBall (ξ : ℂ) (C + 1) ∩ Hbar) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨q, hq, hqlim⟩ := hcpt.ultrafilter_le_nhds (𝒰.map (fwdMapInv V T)) (le_principal_iff.2 hbd)
  have hqlim' : Tendsto (fwdMapInv V T) 𝒰 (𝓝 q) := hqlim
  refine ⟨q, hq.2, hqlim', ?_⟩
  by_cases hqE : q ∈ E'
  · exact Or.inl hqE
  right
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 S.hE'.isClosed.isOpen_compl q hqE
  have hsub : H ∩ ball q r ⊆ H \ fwdHull V T := by
    obtain ⟨y, hy, hyb⟩ := (hH.and (hqlim' (ball_mem_nhds q hr))).exists
    rw [S.hK']
    have hyK := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.hV S.hV0 S.hT hy
    rw [S.hK'] at hyK
    exact subset_unbounded_of_meets S.hE'.isClosed
      ((convex_halfSpace_im_gt (r := 0)).inter (convex_ball _ _)).isPreconnected
      (fun z hz => ⟨hz.1, hrE hz.2⟩) ⟨hyK.1, hyb⟩ hyK
  rcases (show (0 : ℝ) ≤ q.im from hq.2).lt_or_eq with hpos | h0
  · exfalso
    have hqK : q ∈ H \ fwdHull V T := hsub ⟨hpos, mem_ball_self hr⟩
    have hc : ContinuousAt (fwdMap V T) q := ((QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hV S.hT).continuousOn
      ).continuousAt ((QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.hV S.hT).mem_nhds hqK)
    have h1 : Tendsto (fun y => fwdMap V T (fwdMapInv V T y)) 𝒰 (𝓝 (fwdMap V T q)) := hc.tendsto.comp hqlim'
    have h2 := tendsto_nhds_unique (h1.congr' (hH.mono fun y hy =>
      QuantumZipper.RS.fwdMap_fwdMapInv S.hV S.hV0 S.hT hy)) hlim
    have h3 : fwdMap V T q ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap S.hV S.hT hqK
    rw [h2] at h3
    exact absurd (show (0 : ℝ) < (ξ : ℂ).im from h3) (by simp)
  · have hqr : q = (q.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
    have hq0 : q.re ≠ 0 := fun h => hqE (by rw [hqr, h]; exact_mod_cast S.h0)
    have hqcl : ((q.re : ℝ) : ℂ) ∉ closure (fwdHull V T) := by
      rw [← hqr]
      intro hcl
      obtain ⟨z, hz, hzb⟩ := Metric.mem_closure_iff.1 hcl r hr
      exact (hsub ⟨hz.1, by rwa [mem_ball']⟩).2 hz
    obtain ⟨v, hv⟩ := Aux10.exists_isForwardSol_of_notMem_closure S.hV S.hV0 S.hT hq0 hqcl
    refine ⟨q.re, hqr, hq0, v, hv, ?_⟩
    have h1 : Tendsto (fwdMapInv V T) 𝒰 (𝓝[H] ((q.re : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨by rw [← hqr]; exact hqlim', hH.mono fun y hy =>
        (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.hV S.hV0 S.hT hy).1⟩
    have h2 := (tendsto_fwdMap_of_isForwardSol S.hV S.hT hv).comp h1
    exact tendsto_nhds_unique (h2.congr' (hH.mono fun y hy =>
      QuantumZipper.RS.fwdMap_fwdMapInv S.hV S.hV0 S.hT hy)) hlim

end Scene

end IGBlueprint.Lib.ExtYu
