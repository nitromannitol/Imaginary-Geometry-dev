import IGBlueprint.Lib.N4_1AmbientProtectedJump
import IGBlueprint.Lib.N4_1AmbientRestartLimit

/-! Sum the shared-jump limits and the omitted remote-jump limits with
the actual retained-label injection. No individual argument limit
at a colliding retained mark is required. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Classical
namespace IGBlueprint.Lib.N4_1

theorem ambient_bank_limit {ι κ A : Type*} [Fintype ι] [Fintype κ] {L : Filter A}
    (e : κ ↪ ι) (b : ι → ℝ) {F : ι → A → ℝ} {G : κ → A → ℝ}
    (hshared : ∀ j, Tendsto (fun t => F (e j) t-G j t) L (𝓝 0))
    (hremote : ∀ i, i∉range e → Tendsto (F i) L (𝓝 0)) :
    Tendsto (fun t => (∑ i,b i*F i t)-(∑ j,b (e j)*G j t)) L (𝓝 0) := by
  let R := Finset.univ.map e
  let C := (Finset.univ : Finset ι) \ R
  have hC (i : ι) (hi : i∈C) : i∉range e := by
    rintro ⟨j,rfl⟩
    exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_map.2 ⟨j,Finset.mem_univ _,rfl⟩)
  have h₁ : Tendsto (fun t => ∑ j,b (e j)*(F (e j) t-G j t)) L (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun j _ => (hshared j).const_mul (b (e j)))
    simpa only [mul_zero,Finset.sum_const_zero] using h
  have h₂ : Tendsto (fun t => ∑ i∈C,b i*F i t) L (𝓝 0) := by
    have h := tendsto_finsetSum C (fun i hi => (hremote i (hC i hi)).const_mul (b i))
    simpa only [mul_zero,Finset.sum_const_zero] using h
  have h := h₁.add h₂
  rw [add_zero] at h
  refine h.congr fun t => ?_
  have he : (∑ i∈R,b i*F i t) = ∑ j,b (e j)*F (e j) t := Finset.sum_map _ _ _
  have hsplit : (∑ i∈C,b i*F i t)+(∑ i∈R,b i*F i t)=∑ i,b i*F i t :=
    Finset.sum_sdiff (Finset.subset_univ R)
  simp only [Function.comp_apply,mul_sub,Finset.sum_sub_distrib]
  rw [←he,←hsplit]
  ring

end IGBlueprint.Lib.N4_1
