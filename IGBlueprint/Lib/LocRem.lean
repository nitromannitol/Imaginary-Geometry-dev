import IGBlueprint.Lib.SeamRemovable
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Locally removable sets

`LocRem E`: a continuous injective function on an open set which is holomorphic near every point
off `E` is holomorphic on the whole set. The property passes to subsets, to countable unions of
closed sets (Baire) and to images under conformal maps, and holds for sets covered, away from one
point, by countably many compact sets with charts of finite shadow sums.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace IGBlueprint

open QuantumZipper QuantumZipper.JS

/-- A continuous injective function on an open set which is holomorphic near every point of the
set off `E` is holomorphic on the set. -/
def LocRem (E : Set ℂ) : Prop :=
  ∀ (O : Set ℂ) (f : ℂ → ℂ), IsOpen O → ContinuousOn f O → InjOn f O →
    (∀ z ∈ O, z ∉ E → AnalyticAt ℂ f z) → DifferentiableOn ℂ f O

namespace LocRem

lemma mono {E E' : Set ℂ} (h : LocRem E') (hsub : E ⊆ E') : LocRem E :=
  fun O f hO hc hi ha => h O f hO hc hi fun z hz hzE => ha z hz fun hz' => hzE (hsub hz')

/-- A point is removable. -/
lemma singleton (a : ℂ) : LocRem {a} := by
  intro O f hO hc _ ha z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hza : z = a
  · subst hza
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (hc.continuousAt (hO.mem_nhds hz))).differentiableAt
    have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ O ∧ w ≠ z :=
      (eventually_nhdsWithin_of_eventually_nhds (hO.mem_nhds hz)).and self_mem_nhdsWithin
    exact h1.mono fun w hw => (ha w hw.1 hw.2).differentiableAt
  · exact (ha z hz hza).differentiableAt

/-- A countable union of closed removable sets is removable. -/
lemma iUnion {K : ℕ → Set ℂ} (hK : ∀ n, IsClosed (K n)) (h : ∀ n, LocRem (K n)) :
    LocRem (⋃ n, K n) := by
  intro O f hO hc hi ha
  set B : Set ℂ := O ∩ {z | AnalyticAt ℂ f z}ᶜ with hB
  have hBe : B = ∅ := by
    by_contra hne
    have hBlc : IsLocallyClosed B :=
      ⟨O, _, hO, (isOpen_analyticAt ℂ f).isClosed_compl, rfl⟩
    have : LocallyCompactSpace B := hBlc.locallyCompactSpace
    have : Nonempty B := (nonempty_iff_ne_empty.2 hne).to_subtype
    have hcl : ∀ n, IsClosed (((↑) : B → ℂ) ⁻¹' K n) := fun n =>
      (hK n).preimage continuous_subtype_val
    have hcov : (⋃ n, ((↑) : B → ℂ) ⁻¹' K n) = univ := by
      refine eq_univ_of_forall fun z => ?_
      have : (z : ℂ) ∈ ⋃ n, K n := by
        by_contra hz
        exact z.2.2 (ha _ z.2.1 hz)
      obtain ⟨n, hn⟩ := mem_iUnion.1 this
      exact mem_iUnion.2 ⟨n, hn⟩
    obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
    obtain ⟨V, hVsub, hV, hzV⟩ := mem_interior.1 hz
    obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV
    have hzW : (z : ℂ) ∈ W := by rw [← hWV] at hzV; exact hzV
    have hd : DifferentiableOn ℂ f (O ∩ W) := by
      refine h n (O ∩ W) f (hO.inter hW) (hc.mono inter_subset_left)
        (hi.mono inter_subset_left) fun w hw hwK => ?_
      by_contra hwa
      have hwB : w ∈ B := ⟨hw.1, hwa⟩
      have : (⟨w, hwB⟩ : B) ∈ V := by rw [← hWV]; exact hw.2
      exact hwK (hVsub this)
    exact z.2.2 (hd.analyticAt ((hO.inter hW).mem_nhds ⟨z.2.1, hzW⟩))
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_contra hcon
  have : z ∈ B := ⟨hz, fun hA => hcon hA.differentiableAt⟩
  rw [hBe] at this
  exact this

/-- Removability passes through a conformal map. -/
lemma image {E V : Set ℂ} (h : LocRem E) (hV : IsOpen V) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ V) (hinj : InjOn φ V) : LocRem (φ '' (E ∩ V)) := by
  intro O f hO hc hi ha z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hzV : z ∈ φ '' V
  swap
  · exact (ha z hz fun hz' => hzV (image_mono inter_subset_right hz')).differentiableAt
  obtain ⟨v, hv, rfl⟩ := hzV
  set W : Set ℂ := V ∩ φ ⁻¹' O with hWdef
  have hW : IsOpen W := hφ.continuousOn.isOpen_inter_preimage hV hO
  have hmaps : MapsTo φ W O := fun w hw => hw.2
  have hg : DifferentiableOn ℂ (f ∘ φ) W := by
    refine h W (f ∘ φ) hW (hc.comp (hφ.continuousOn.mono inter_subset_left) hmaps)
      (hi.comp (hinj.mono inter_subset_left) hmaps) fun w hw hwE => ?_
    have hφw : φ w ∉ φ '' (E ∩ V) := by
      rintro ⟨e, he, hew⟩
      exact hwE (hinj he.2 hw.1 hew ▸ he.1)
    exact (ha _ hw.2 hφw).comp (hφ.analyticAt (hV.mem_nhds hw.1))
  have hne : deriv φ v ≠ 0 := CA.deriv_ne_zero_of_injOn hV hφ hinj hv
  have hF := (hφ.analyticAt (hV.mem_nhds hv)).hasStrictDerivAt.hasStrictFDerivAt_equiv hne
  set ψ := hF.localInverse φ _ v with hψ
  have hψv : ψ (φ v) = v := hF.localInverse_apply_image
  have hψd : DifferentiableAt ℂ ψ (φ v) := hF.to_localInverse.hasFDerivAt.differentiableAt
  have hgv : DifferentiableAt ℂ (f ∘ φ) (ψ (φ v)) := by
    rw [hψv]
    exact hg.differentiableAt (hW.mem_nhds ⟨hv, hz⟩)
  refine (hgv.comp (φ v) hψd).congr_of_eventuallyEq ?_
  filter_upwards [hF.eventually_right_inverse] with y hy
  simp only [Function.comp_apply]
  rw [hψ, hy]

/-- A compact set covered by finitely many charts with finite shadow sums is removable. -/
lemma of_charts {K : Set ℂ} (hK : IsCompact K) {ι : Type*} [Fintype ι] {R : ℝ}
    {F : ι → ℂ → ℂ} (hF : ∀ i, IsChart K R (F i)) (hSH : ∀ i, shadowSum R (F i) < ⊤)
    (hcov : K ⊆ ⋃ i, F i '' ((↑) '' Set.Icc (-R) R)) : LocRem K :=
  fun _ _ hO hc hi ha => differentiableOn_of_shadow hK hF hSH hcov hO hc hi
    fun z hz => (ha z hz.1 hz.2).differentiableAt.differentiableWithinAt

/-- A set which is covered, away from one point, by countably many compact sets with charts of
finite shadow sums is removable. -/
lemma of_countable_charts {E : Set ℂ} (a : ℂ) {K : ℕ → Set ℂ}
    (hK : ∀ n, IsCompact (K n) ∧ ∃ (N : ℕ) (R : ℝ) (F : Fin N → ℂ → ℂ),
      (∀ i, IsChart (K n) R (F i)) ∧ (∀ i, shadowSum R (F i) < ⊤) ∧
      K n ⊆ ⋃ i, F i '' (((↑) : ℝ → ℂ) '' Set.Icc (-R) R))
    (hE : E \ {a} ⊆ ⋃ n, K n) : LocRem E := by
  let K' : ℕ → Set ℂ := fun n => Nat.casesOn n {a} K
  have hcl : ∀ n, IsClosed (K' n)
    | 0 => isClosed_singleton
    | n + 1 => (hK n).1.isClosed
  have h : ∀ n, LocRem (K' n)
    | 0 => singleton a
    | n + 1 => by
      obtain ⟨hKc, N, R, F, hF, hSH, hcov⟩ := hK n
      exact of_charts hKc hF hSH hcov
  refine (iUnion hcl h).mono fun z hz => ?_
  by_cases hza : z = a
  · exact mem_iUnion.2 ⟨0, hza⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hE ⟨hz, hza⟩)
    exact mem_iUnion.2 ⟨n + 1, hn⟩

end LocRem

end IGBlueprint
