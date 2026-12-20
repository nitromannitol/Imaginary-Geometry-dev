import IGBlueprint.Lib.N62_4CommonCoordinate
import IGBlueprint.Lib.N62_4GraphCarrier

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N62_4

/-- With both samples fixed, one common parametrization can be chosen on
any positive support event where the matching launches are valid and their
local fields agree. The Borel graph test then gives actual segment equality. -/
theorem common_launch_agreement {X ι : Type} [MeasurableSpace X] {γ : Measure X}
    {N : ι → Nest} {V : ι → Set (Word × X)} {k : ℝ}
    {G : ∀ i, Word × Fld (N i).middle.inside → Curve}
    {S : ∀ i, X × Curve → Curve} {E : ∀ i, X × HField → Fld (N i).middle.inside}
    {w₁ w₂ : Word} {c₁ c₂ : Curve} {h₁ h₂ : HField}
    (hW : openingWord w₁=openingWord w₂)
    (hA : ∀ᵐ x ∂γ,∀ i,(w₁,x)∈V i → G i (openingWord w₁,E i (x,h₁))=S i (x,c₁))
    (hB : ∀ᵐ x ∂γ,∀ i,(w₂,x)∈V i → G i (openingWord w₂,E i (x,h₂))=S i (x,c₂))
    (i : ι) {K : Set X} (hK : MeasurableSet K) (hK0 : γ K≠0)
    {T₁ T₂ : X → X} (hm₁ : Measurable T₁) (hm₂ : Measurable T₂)
    (hAC₁ : (γ.restrict K).map T₁ ≪ γ) (hAC₂ : (γ.restrict K).map T₂ ≪ γ)
    (L₁ L₂ : X → Launch)
    (hV₁ : ∀ x∈K,(w₁,T₁ x)∈V i) (hV₂ : ∀ x∈K,(w₂,T₂ x)∈V i)
    (hread₁ : ∀ x∈K,S i (T₁ x,c₁)=(L₁ x).segment (N i) c₁ ∧
      E i (T₁ x,h₁)=(L₁ x).localField (N i) k h₁)
    (hread₂ : ∀ x∈K,S i (T₂ x,c₂)=(L₂ x).segment (N i) c₂ ∧
      E i (T₂ x,h₂)=(L₂ x).localField (N i) k h₂)
    (hfield : ∀ x∈K,(L₁ x).localField (N i) k h₁=(L₂ x).localField (N i) k h₂) :
    ∃ x∈K,(L₁ x).segment (N i) c₁=(L₂ x).segment (N i) c₂ := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := exists_common_coordinate hK hK0 hm₁ hm₂ hAC₁ hAC₂ hA hB
  have h₁' := hx₁ i (hV₁ x hx)
  have h₂' := hx₂ i (hV₂ x hx)
  rw [(hread₁ x hx).1,(hread₁ x hx).2] at h₁'
  rw [(hread₂ x hx).1,(hread₂ x hx).2] at h₂'
  rw [hW,hfield x hx] at h₁'
  exact ⟨x,hx,h₁'.symm.trans h₂'⟩

end IGBlueprint.Lib.N62_4
