import IGBlueprint.Lib.N28_2DenseSublist
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The physical seeds in a record-dependent open chart can be
enumerated measurably while retaining their original labels.
The transported list is dense in every chart fiber. -/
theorem chart_dense_labels {X : Type*} [MeasurableSpace X]
    {U D : Window} {z : ℕ→ℂ} (hz : denseList U z)
    (V : X→Window) (F : X→ℂ→ℂ)
    (hVU : ∀ x,V x≤U) (hV : ∀ x,(points (V x)).Nonempty)
    (hm : ∀ i,MeasurableSet {x | z i∈points (V x)})
    (hF : ∀ x,ContinuousOn (F x) (points (V x)))
    (hFD : ∀ x,F x '' points (V x)=points D) :
    ∃ i : X→ℕ→ℕ,(∀ n,Measurable fun x=>i x n) ∧
      ∀ x,denseList D (fun n=>F x (z (i x n))) := by
  classical
  have hex (x : X) : ∃ n,z n∈points (V x) := by
    obtain ⟨w,hw⟩ := hV x
    obtain ⟨_,hmem,⟨n,rfl⟩⟩ := mem_closure_iff.1 (hz.2 (hVU x hw))
      (points (V x)) (V x).isOpen hw
    exact ⟨n,hmem⟩
  let j (x : X) := Nat.find (hex x)
  have hj : Measurable j := measurable_find hex hm
  let i (x : X) (n : ℕ) := if z n∈points (V x) then n else j x
  have hi (x : X) (n : ℕ) : z (i x n)∈points (V x) := by
    dsimp [i]
    split
    · assumption
    · exact Nat.find_spec (hex x)
  refine ⟨i,fun n=>Measurable.piecewise (hm n) measurable_const hj,?_⟩
  intro x
  constructor
  · rintro _ ⟨n,rfl⟩
    exact hFD x ▸ mem_image_of_mem _ (hi x n)
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := (hFD x).symm ▸ hw
    apply mem_closure_iff.2
    intro A hA hvA
    have hne : (F x) ⁻¹' A ∩ points (V x)∈𝓝 v := by
      have hFv := (hF x v hv).continuousAt ((V x).isOpen.mem_nhds hv)
      exact inter_mem (hFv (hA.mem_nhds hvA)) ((V x).isOpen.mem_nhds hv)
    obtain ⟨w,hw,⟨a,rfl⟩⟩ := mem_closure_iff_nhds.1 (hz.2 (hVU x hv)) _ hne
    have hea : i x a=a := if_pos hw.2
    exact ⟨F x (z a),hw.1,⟨a,by rw [hea]⟩⟩

end IGBlueprint.Lib.N28_2
