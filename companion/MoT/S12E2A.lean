import IGBlueprint.Lib.N53_1FinETop
import IGBlueprint.Lib.N14_2Slit
import MoT.S12E1B

/-!
# 12-E2, part A: a map pasted from closed pieces is continuous if the pieces and their images shrink

`paste_cont`: the criterion (text §12.2, "The maps paste continuously also through accumulations of distinct components").
`pieces_small`: for every `ε > 0` only finitely many components of a configuration have diameter above `ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc

namespace MoT.S12E2

theorem cont_biUnion {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] {Φ : X → Y} {A : Set X} {C : ι → Set X}
    (hA : IsClosed A) (hC : ∀ i, IsClosed (C i)) (cA : ContinuousOn Φ A) (cC : ∀ i, ContinuousOn Φ (C i))
    {F : Set ι} (hF : F.Finite) : ContinuousOn Φ (A ∪ ⋃ i ∈ F, C i) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using cA
  | @insert a S _ hS ih =>
    rw [biUnion_insert, union_left_comm]
    exact (cC a).union_of_isClosed ih (hC a) (hA.union (hS.isClosed_biUnion fun i _ => hC i))

/-- **Pasting.** `Φ` is continuous on the closed set `A` and on the closed sets `C i`, each of which meets `A`; only finitely
many `C i` have diameter above `ε`, and the same for their images. Then `Φ` is continuous on the union. -/
theorem paste_cont {X Y ι : Type} [MetricSpace X] [MetricSpace Y] {Φ : X → Y} {A : Set X} {C : ι → Set X}
    (hA : IsClosed A) (hC : ∀ i, IsClosed (C i)) (cA : ContinuousOn Φ A) (cC : ∀ i, ContinuousOn Φ (C i))
    (meet : ∀ i, (C i ∩ A).Nonempty)
    (h1 : ∀ ε > 0, {i | ¬ ∀ u ∈ C i, ∀ v ∈ C i, dist u v ≤ ε}.Finite)
    (h2 : ∀ ε > 0, {i | ¬ ∀ u ∈ C i, ∀ v ∈ C i, dist (Φ u) (Φ v) ≤ ε}.Finite) :
    ContinuousOn Φ (A ∪ ⋃ i, C i) := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hzA : z ∈ A
  · obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (cA z hzA) (ε / 2) (half_pos hε)
    obtain ⟨F, hF, hFn⟩ : ∃ F : Set ι, F.Finite ∧ ∀ i ∉ F, (∀ u ∈ C i, ∀ v ∈ C i, dist u v ≤ δ / 2) ∧
        ∀ u ∈ C i, ∀ v ∈ C i, dist (Φ u) (Φ v) ≤ ε / 2 :=
      ⟨_, (h1 (δ / 2) (half_pos hδ)).union (h2 (ε / 2) (half_pos hε)), fun i hi =>
        ⟨not_not.1 fun h => hi (Or.inl h), not_not.1 fun h => hi (Or.inr h)⟩⟩
    obtain ⟨η, hη, he⟩ := Metric.continuousWithinAt_iff.1 (cont_biUnion hA hC cA cC hF z (Or.inl hzA)) ε hε
    refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun u hu hd' => ?_⟩
    by_cases hT : u ∈ A ∪ ⋃ i ∈ F, C i
    · exact he hT (hd'.trans_le (min_le_left _ _))
    · rcases hu with hu | hu
      · exact absurd (Or.inl hu) hT
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      have hn := hFn i fun h => hT (Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩))
      obtain ⟨w, hw, hwA⟩ := meet i
      have e1 := hn.1 w hw u hi
      have e2 := hn.2 u hi w hw
      have e3 := hd'.trans_le (min_le_right _ _)
      have e4 := hd hwA (show dist w z < δ by linarith [dist_triangle w u z])
      linarith [dist_triangle (Φ u) (Φ w) (Φ z)]
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hA.isOpen_compl z hzA
    have hF := h1 (r / 2) (half_pos hr)
    have near : ∀ u ∈ A ∪ ⋃ i, C i, dist u z < r / 2 →
        u ∈ A ∪ ⋃ i ∈ {i | ¬ ∀ u ∈ C i, ∀ v ∈ C i, dist u v ≤ r / 2}, C i := by
      rintro u (hu | hu) hd
      · exact Or.inl hu
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        refine Or.inr (mem_iUnion₂.2 ⟨i, fun h => ?_, hi⟩)
        obtain ⟨w, hw, hwA⟩ := meet i
        exact hb (show dist w z < r by linarith [dist_triangle w u z, h w hw u hi]) hwA
    obtain ⟨η, hη, he⟩ := Metric.continuousWithinAt_iff.1
      (cont_biUnion hA hC cA cC hF z (near z hz (by rw [dist_self]; exact half_pos hr))) ε hε
    exact ⟨min η (r / 2), lt_min hη (half_pos hr), fun u hu hd =>
      he (near u hu (hd.trans_le (min_le_right _ _))) (hd.trans_le (min_le_left _ _))⟩

/-- A map is continuous on the image of a compact set if its composition with the (continuous) parametrization is. -/
theorem cont_image {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {K : Set X} (hK : IsCompact K) {F : X → Y} (hF : ContinuousOn F K) {g : Y → Z} (hg : ContinuousOn (g ∘ F) K) :
    ContinuousOn g (F '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨F '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn (hF.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h, w, hw, rfl⟩
    exact ⟨⟨w, e ▸ ⟨h, hw⟩, rfl⟩, w, hw, rfl⟩
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    exact ⟨((e ▸ hw : w ∈ (g ∘ F) ⁻¹' t ∩ K)).1, h⟩

theorem closure_dist {X : Type} [PseudoMetricSpace X] {U : Set X} {ε : ℝ} (h : ∀ u ∈ U, ∀ v ∈ U, dist u v ≤ ε) :
    ∀ u ∈ closure U, ∀ v ∈ closure U, dist u v ≤ ε := by
  have h1 : U ×ˢ U ⊆ {p : X × X | dist p.1 p.2 ≤ ε} := fun p hp => h p.1 hp.1 p.2 hp.2
  have h2 := closure_minimal h1 (isClosed_le continuous_dist continuous_const)
  rw [closure_prod_eq] at h2
  exact fun u hu v hv => h2 (mk_mem_prod hu hv)

/-! ## Charts on the closed half-plane -/

theorem chart_closure {F : SphereMap} {U : Region} {a b : Sph} (h : ChordChart F U a b) :
    F '' closure half = closure U := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact S12E1.closure_chart h hz
  · have hK : IsCompact (F '' closure half) := isClosed_closure.isCompact.image_of_continuousOn h.1.2
    refine closure_minimal ?_ hK.isClosed
    rw [← h.1.1.2.2.1.image_eq]; exact image_mono subset_closure

attribute [local instance] Lib.CurveBorel.sphMetric
attribute [local irreducible] sdist

theorem dist_closure {U : Region} {ε : ℝ} (h : sDiam U ≤ ε) : ∀ u ∈ closure U, ∀ v ∈ closure U, dist u v ≤ ε := by
  have hb : BddAbove {d | ∃ x ∈ U, ∃ y ∈ U, d = sdist x y} := by
    refine ⟨Real.pi, ?_⟩
    rintro _ ⟨a, -, b, -, rfl⟩; exact Lib.CurveBorel.sdist_le_pi a b
  refine closure_dist fun u hu v hv => ?_
  have h1 : sdist u v ≤ sDiam U := le_csSup hb ⟨u, hu, v, hv, rfl⟩
  exact (Lib.CurveBorel.dist_le_sdist u v).trans (h1.trans h)

/-- **Only finitely many components are large.** -/
theorem pieces_small {γ : ℝ} {R : Measure ℂ → HField} {x : Weld} (hx : Weldable γ R x) {ι : Type} {P : ι → Piece}
    (hP : ∀ i, ∃ s, S12E1.PieceOf x s (P i)) (hi : Function.Injective fun i => (P i).U) {ε : ℝ} (hε : 0 < ε) :
    {i | ¬ ∀ u ∈ closure (P i).U, ∀ v ∈ closure (P i).U, dist u v ≤ ε}.Finite := by
  have h1 := (S12G.small_side (S12E1.good hx) .left hε).union (S12G.small_side (S12E1.good hx) .right hε)
  refine Set.Finite.of_finite_image (f := fun i => (P i).U) ((h1.image (pt '' ·)).subset ?_) hi.injOn
  rintro _ ⟨i, hn, rfl⟩
  obtain ⟨s, hs⟩ := hP i
  obtain ⟨q, hq, hqs, hU, -⟩ := S12E1.piece_pocket hx hs
  have hd : ε < sDiam (pt '' points q.dom) := by
    by_contra hc
    refine hn (dist_closure ?_)
    rw [← hU]; exact not_lt.1 hc
  refine ⟨points q.dom, ?_, hU⟩
  cases s
  · exact Or.inl ⟨⟨q, hq, hqs, rfl⟩, hd⟩
  · exact Or.inr ⟨⟨q, hq, hqs, rfl⟩, hd⟩

end MoT.S12E2
