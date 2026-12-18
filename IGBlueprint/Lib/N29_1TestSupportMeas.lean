import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace

namespace IGBlueprint.Lib.N29_1
open IGBlueprint LQGMetric

/-- Compact support transport is an observable condition. A compact source
image lies in an injective conformal image exactly when it lies in the image
of some compact member of the fixed target exhaustion. -/
theorem measurableSet_image_subset_chartImage {Ω : Type} [MeasurableSpace Ω]
    {K : Set ℂ} (hK : IsCompact K) {V : Window} {f g : Ω → ℂ → ℂ}
    (hfc : ∀ ω, ContinuousOn (f ω) K) (hfm : ∀ z ∈ K, Measurable fun ω => f ω z)
    (hgd : ∀ ω, DifferentiableOn ℂ (g ω) (points V))
    (hgi : ∀ ω, InjOn (g ω) (points V)) (hgm : ∀ z ∈ points V, Measurable fun ω => g ω z) :
    MeasurableSet {ω | f ω '' K ⊆ g ω '' points V} := by
  by_cases hn : K.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.1 hn]
  letI : Nonempty K := hn.to_subtype
  obtain ⟨d,hd⟩ := exists_dense_seq K
  let E := fun n (ω : Ω) => ∀ j : ℕ, f ω (d j) ∈ g ω '' (exhaustK V n : Set ℂ)
  have hE (n : ℕ) : MeasurableSet {ω | E n ω} := by
    have he : {ω | E n ω} = ⋂ j : ℕ, {ω | f ω (d j) ∈ g ω '' (exhaustK V n : Set ℂ)} := by
      ext ω; simp [E]
    rw [he]
    refine MeasurableSet.iInter fun j => ?_
    let G := fun ω z => g ω z - f ω (d j)
    have hc : ∀ ω, ContinuousOn (G ω) (points V) := fun ω => (hgd ω).continuousOn.sub continuousOn_const
    have hm : ∀ z ∈ points V, Measurable fun ω => G ω z := fun z hz => (hgm z hz).sub (hfm (d j) (d j).2)
    have h := N29_2.measurableSet_mem_chartImage_inter_closed hc hm
      (exhaustK V n).isCompact.isClosed (0 : ℂ)
    have hEq : {ω | 0 ∈ G ω '' (points V ∩ (exhaustK V n : Set ℂ))} =
        {ω | f ω (d j) ∈ g ω '' (exhaustK V n : Set ℂ)} := by
      ext ω
      constructor
      · rintro ⟨z,hz,heq⟩
        exact ⟨z,hz.2,sub_eq_zero.1 heq⟩
      · rintro ⟨z,hz,heq⟩
        exact ⟨z,⟨exhaustK_subset V n hz,hz⟩,sub_eq_zero.2 heq⟩
    rwa [hEq] at h
  have hcover : {ω | f ω '' K ⊆ g ω '' points V} = ⋃ n : ℕ, {ω | E n ω} := by
    ext ω
    constructor
    · intro h
      let i := Function.invFunOn (g ω) (points V)
      have hleft : ∀ z ∈ points V, i (g ω z) = z := fun _ hz => (hgi ω).leftInvOn_invFunOn hz
      have hic : ContinuousOn i (g ω '' points V) :=
        (SmallGammaGeodesics.CC.differentiableOn_leftInv V.isOpen (hgd ω) (hgi ω) hleft).continuousOn
      have hK' : IsCompact (i '' (f ω '' K)) :=
        (hK.image_of_continuousOn (hfc ω)).image_of_continuousOn (hic.mono h)
      have hKV : i '' (f ω '' K) ⊆ points V := by
        rintro _ ⟨z,hz,rfl⟩
        exact Function.invFunOn_mem (h hz)
      obtain ⟨n,hn⟩ := exists_exhaustK_superset V hK' hKV
      refine mem_iUnion.2 ⟨n,fun j => ?_⟩
      have hj := mem_image_of_mem (f ω) (d j).2
      exact ⟨i (f ω (d j)),hn ⟨f ω (d j),hj,rfl⟩,Function.invFunOn_eq (h hj)⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.1 h
      have hclosed := ((exhaustK V n).isCompact.image_of_continuousOn
        ((hgd ω).continuousOn.mono (exhaustK_subset V n))).isClosed
      have hclosure : closure (range fun j => f ω (d j)) ⊆ g ω '' (exhaustK V n : Set ℂ) :=
        closure_minimal (by rintro _ ⟨j,rfl⟩; exact hn j) hclosed
      rintro _ ⟨z,hz,rfl⟩
      have hc := (continuousOn_iff_continuous_restrict.1 (hfc ω)).continuousAt (x := (⟨z,hz⟩ : K))
      have hh := mem_closure_image hc (hd ⟨z,hz⟩)
      rw [← range_comp] at hh
      exact image_mono (exhaustK_subset V n) (hclosure hh)
  rw [hcover]
  exact MeasurableSet.iUnion hE

end IGBlueprint.Lib.N29_1
