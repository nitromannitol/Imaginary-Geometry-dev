import IGBlueprint.Capacity
import Mathlib.Data.Nat.Find

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Countable first-index selection is Borel, so a bank test can
choose its helper labels from the marked record itself. -/
theorem measurable_first_index {X : Type*} [MeasurableSpace X] (p : X→ℕ→Prop)
    (hp : ∀ i,MeasurableSet {x | p x i}) :
    ∃ f : X→ℕ,Measurable f ∧ ∀ x,(∃ i,p x i) → p x (f x) := by
  classical
  let f (x : X) := if h : ∃ i,p x i then Nat.find h else 0
  have hEx : MeasurableSet {x : X | ∃ i,p x i} := MeasurableSet.iUnion hp
  have hSing (n : ℕ) : MeasurableSet (f ⁻¹' {n}) := by
    have hM : MeasurableSet {x : X | p x n ∧ ∀ k<n,¬p x k} :=
      (hp n).inter (MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _ : k<n=>(hp k).compl)
    have he : f ⁻¹' {n}={x : X | p x n ∧ ∀ k<n,¬p x k} ∪
        ({x : X | ∃ i,p x i}ᶜ ∩ {x : X | 0=n}) := by
      ext x
      by_cases hx : ∃ i,p x i
      · simp [f,hx,Nat.find_eq_iff]
      · have hh : ¬p x n := fun h=>hx ⟨n,h⟩
        simp [f,hx,hh]
    rw [he]
    exact hM.union (hEx.compl.inter (if h : 0=n then by simpa [h] using MeasurableSet.univ else by simpa [h] using MeasurableSet.empty))
  have hf : Measurable f := by
    intro A hA
    rw [show f ⁻¹' A=⋃ n : ℕ,⋃ _ : n∈A,f ⁻¹' {n} by ext x; simp]
    exact MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>hSing n
  exact ⟨f,hf,fun x hx=>by simpa only [f,dif_pos hx] using Nat.find_spec hx⟩

/-- Choose seeds in disjoint open approaching windows, retaining their
original prescribed global labels. Disjoint annular windows force
actual physical distinctness even if the dense list has repetitions. -/
theorem measurable_bank_seeds {X : Type*} [MeasurableSpace X]
    {U : Window} {z : ℕ→ℂ} (hz : denseList U z) (A : X→ℕ→Set ℂ)
    (hMeas : ∀ n i,MeasurableSet {x | z i∈A x n})
    (E : Set X) (hOpen : ∀ x∈E,∀ n,IsOpen (A x n) ∧ (A x n).Nonempty ∧ A x n⊆points U)
    (hDis : ∀ x∈E,Pairwise (fun i j=>Disjoint (A x i) (A x j))) :
    ∃ i : X→ℕ→ℕ,Measurable i ∧ ∀ x∈E,(∀ n,z (i x n)∈A x n) ∧ Function.Injective (z ∘ i x) := by
  choose f hf hchoose using fun n : ℕ=>measurable_first_index (fun x i=>z i∈A x n) (hMeas n)
  let i := fun x n=>f n x
  refine ⟨i,measurable_pi_iff.2 hf,?_⟩
  intro x hx
  have hhit (n : ℕ) : ∃ j,z j∈A x n := by
    obtain ⟨hAo,⟨w,hw⟩,hSub⟩ := hOpen x hx n
    obtain ⟨_,ha,⟨j,rfl⟩⟩ := mem_closure_iff.1 (hz.2 (hSub hw)) (A x n) hAo hw
    exact ⟨j,ha⟩
  have hmem (n : ℕ) : z (i x n)∈A x n := hchoose n x (hhit n)
  refine ⟨hmem,?_⟩
  intro n m he
  by_contra hne
  exact disjoint_left.1 (hDis x hx hne) (hmem n) (he.symm ▸ hmem m)

end IGBlueprint.Lib.N28_2
