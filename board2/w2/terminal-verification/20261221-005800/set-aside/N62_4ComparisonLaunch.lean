import IGBlueprint.Lib.N62_4ComparisonCarrier
import IGBlueprint.Lib.N62_4RoomPair
import IGBlueprint.Lib.N62_4StoppedClosed
import IGBlueprint.Lib.N62_4SectorTransition

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (Hbar)

/-- Pointwise physical transition on a closed buffered launch cap
identifies the original reference coordinates there. It also places
both launch embeddings in their compact comparison carriers. -/
theorem comparison_launch_reads {F G Z₁ Z₂ : SphereMap} {r : ℝ}
    {N : Nest} {A B : Launch} {δ : ℝ} {T R : ℂ→ℂ}
    (hA : MapsTo A.embed (closure (onSphere N.outer.inside)) (closure half))
    (hB : MapsTo B.embed (closure (onSphere N.outer.inside)) (closure half))
    (hRead : ∀ z∈exterior δ∩Hbar,pt (R z)∈pt '' closure (halfDisk r) ∧
      F (pt (R z))=pt z ∧ G (pt (R z))=pt (T z) ∧
      InverseOn F (pt '' closure (halfDisk r)) (pt z)=pt (R z) ∧
      InverseOn G (pt '' closure (halfDisk r)) (pt (T z))=pt (R z))
    (hPhys : ∀ z∈closure (onSphere N.outer.inside),
      ∃ p∈exterior δ∩Hbar,Z₁ (A.embed z)=pt p ∧ Z₂ (B.embed z)=pt (T p)) :
    let K := closure half∩Z₁⁻¹' (F '' (pt '' closure (halfDisk r)))
    let L := closure half∩Z₂⁻¹' (G '' (pt '' closure (halfDisk r)))
    MapsTo A.embed (closure (onSphere N.outer.inside)) K ∧
      MapsTo B.embed (closure (onSphere N.outer.inside)) L ∧
      EqOn ((InverseOn F (pt '' closure (halfDisk r)) ∘ Z₁) ∘ A.embed)
        ((InverseOn G (pt '' closure (halfDisk r)) ∘ Z₂) ∘ B.embed)
        (closure (onSphere N.outer.inside)) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,he,he'⟩ := hPhys z hz
    obtain ⟨hR,hFp,hGp,hInvF,hInvG⟩ := hRead p hp
    exact ⟨hA hz,⟨pt (R p),hR,hFp.trans he.symm⟩⟩
  · intro z hz
    obtain ⟨p,hp,he,he'⟩ := hPhys z hz
    obtain ⟨hR,hFp,hGp,hInvF,hInvG⟩ := hRead p hp
    exact ⟨hB hz,⟨pt (R p),hR,hGp.trans he'.symm⟩⟩
  · intro z hz
    obtain ⟨p,hp,he,he'⟩ := hPhys z hz
    obtain ⟨hR,hFp,hGp,hInvF,hInvG⟩ := hRead p hp
    change InverseOn F (pt '' closure (halfDisk r)) (Z₁ (A.embed z))=
      InverseOn G (pt '' closure (halfDisk r)) (Z₂ (B.embed z))
    rw [he,he',hInvF,hInvG]

end IGBlueprint.Lib.N62_4
