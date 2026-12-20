import IGBlueprint.Lib.N4_1NoiseLaw

/-! The actual countable ambient Green law on an arbitrary countable family
of tests, including the coordinates of the observation distribution. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Complex
namespace IGBlueprint.Lib.N4_1

private theorem finite_reindex {ι E : Type*} [AddCommMonoid E]
    (e : ι → ℕ) (he : Function.Injective e) (J : Finset ι) (f : ℕ → E)
    (hzero : ∀ n ∉ J.image e, f n = 0) :
    ∑ n ∈ Finset.range (J.sup e + 1), f n = ∑ j ∈ J, f (e j) := by
  classical
  have hsub : J.image e ⊆ Finset.range (J.sup e + 1) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hj))
  rw [← Finset.sum_subset hsub (fun n _ hn => hzero n hn),Finset.sum_image he.injOn]

/-- Realize all finite linear combinations of any countable family of
ambient Green tests. The law includes degeneracies of the Green form. -/
theorem exists_ambient_coordinate_noise {ι : Type*} [Countable ι] [Nonempty ι]
    {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (φ : ι → HTest) :
    ∃ μ : Measure (ι → ℝ), IsProbabilityMeasure μ ∧
      ∀ (J : Finset ι) (u : ι → ℝ),
        (∫ x, cexp (I * ((∑ j ∈ J, u j * x j : ℝ) : ℂ)) ∂μ) =
          charGaussian 0 (greenCov D (∑ j ∈ J, u j • φ j : HTest) (∑ j ∈ J, u j • φ j : HTest)) := by
  classical
  obtain ⟨e,he⟩ := exists_injective_nat ι
  let d := Function.invFun e
  have hd : ∀ j, d (e j) = j := Function.leftInverse_invFun he
  obtain ⟨ν,hν,hchar⟩ := exists_ambient_noise hD hDH (φ ∘ d)
  letI := hν
  let f (x : ℕ → ℝ) (j : ι) := x (e j)
  have hf : Measurable f := measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  refine ⟨ν.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_⟩
  intro J u
  let a (n : ℕ) := if n ∈ J.image e then u (d n) else 0
  have ha (j : ι) (hj : j ∈ J) : a (e j) = u j := by
    change (if e j ∈ J.image e then u (d (e j)) else 0) = u j
    rw [if_pos (Finset.mem_image_of_mem e hj),hd]
  have htest : ∑ n ∈ Finset.range (J.sup e+1), a n • (φ ∘ d) n = ∑ j ∈ J, u j • φ j := by
    rw [finite_reindex e he J (fun n => a n • (φ ∘ d) n) (fun n hn => by
      change (if n ∈ J.image e then u (d n) else 0) • (φ ∘ d) n = 0
      rw [if_neg hn,zero_smul])]
    exact Finset.sum_congr rfl fun j hj => by simp [ha j hj,hd]
  have hread (x : ℕ → ℝ) : ∑ n ∈ Finset.range (J.sup e+1), a n * x n = ∑ j ∈ J, u j * f x j := by
    rw [finite_reindex e he J (fun n => a n * x n) (fun n hn => by
      change (if n ∈ J.image e then u (d n) else 0) * x n = 0
      rw [if_neg hn,zero_mul])]
    exact Finset.sum_congr rfl fun j hj => by rw [ha j hj]
  rw [integral_map hf.aemeasurable ((by fun_prop : Measurable (fun x : ι → ℝ =>
    cexp (I * ((∑ j ∈ J, u j * x j : ℝ) : ℂ)))).aestronglyMeasurable)]
  simp_rw [← hread]
  rw [hchar a (J.sup e),htest]

end IGBlueprint.Lib.N4_1
