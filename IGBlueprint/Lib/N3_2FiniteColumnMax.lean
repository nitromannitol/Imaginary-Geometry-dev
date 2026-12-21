import InteractingSLE.Spec.ZhanGT4.A1PatchStair
import IGBlueprint.Lib.N3_2FiniteTargetRectField

set_option autoImplicit false
noncomputable section
open Set Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4

/-- The maximal protected stop of a finite family of columns at a
common frozen height has the actual original density stopped at
that maximum. The native column concatenation telescopes because
all heights agree. -/
theorem finite_column_max_martingale {Ω ι : Type} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {S : ι→Ω→ℝ≥0} {N : Ω→ℝ→ℝ}
    (hS : ∀ i,IsStoppingTime 𝓕 fun ω=>(S i ω:WithTop ℝ≥0))
    (hN : ∀ ω s,0<N ω s) (hN0 : ∀ ω,N ω 0=1)
    (hM : ∀ i,Martingale (fun t ω=>N ω (min t (S i ω))) 𝓕 P)
    (hC : ∀ i ω t,ContinuousWithinAt (fun s : ℝ≥0=>N ω (min s (S i ω))) (Ici t) t)
    {c C : ℝ} (hc : 0<c)
    (hB : ∀ i (t : ℝ≥0) ω,c≤N ω (min t (S i ω)) ∧ N ω (min t (S i ω))≤C) :
    let R ω := Finset.univ.sup' Finset.univ_nonempty (fun i=>S i ω)
    Martingale (fun t ω=>N ω (min t (R ω))) 𝓕 P ∧
      ∀ ω t,c≤N ω (min t (R ω)) ∧ N ω (min t (R ω))≤C := by
  classical
  intro R
  let N' (ω : Ω) (s t : ℝ) := N ω s
  let i₀ := Classical.choice (inferInstance : Nonempty ι)
  have hR (ω : Ω) : ∃ i,R ω=S i ω := by
    obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i=>S i ω)
    exact ⟨i,he⟩
  have hRi (ω : Ω) (i : ι) : S i ω≤R ω := Finset.le_sup' _ (Finset.mem_univ i)
  have hMax (ω : Ω) : maxIn (stairCols (fun i=>(S i ω:ℝ)))=(R ω:ℝ) := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.1 hx with he|hx
      · rw [he];exact (R ω).coe_nonneg
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hx
        exact NNReal.coe_le_coe.2 (hRi ω i)
    · obtain ⟨i,he⟩ := hR ω
      rw [he]
      exact le_maxIn (mem_stairCols i)
  have hY (i : ι) : frzHeightProc N' S (fun _=>0) 0 i = fun t ω=>N ω (min t (S i ω)) := by
    funext t ω
    simp [frzHeightProc,N']
  obtain ⟨hm,-⟩ := martingale_colProd hS (fun _=>le_rfl) i₀
    (N:=N') (fun ω s _=>hN ω s) 0 (fun i=>by rw [hY];exact hM i)
    (fun i ω t=>by rw [hY];exact hC i ω t) hc (fun i t ω=>by rw [hY];exact hB i t ω)
  have hEq : colProd N' S (fun _=>0) 0 = fun t ω=>N ω (min t (R ω)) := by
    funext t ω
    rw [show colProd N' S (fun _=>0) 0 t ω=
      patch (fun i=>(S i ω:ℝ)) (fun _=>0) (N' ω) t 0 from
      (patch_eq_prod (fun i=>(S i ω).coe_nonneg) (fun _=>le_rfl)
        (fun s _ _ _ _=>hN ω s) t.coe_nonneg le_rfl).symm]
    by_cases ht : t≤R ω
    · obtain ⟨i,he⟩ := hR ω
      have hti : (t:ℝ)≤S i ω := by rw [←he];exact NNReal.coe_le_coe.2 ht
      rw [patch_eq_of_inStair (fun i=>(S i ω).coe_nonneg) (fun _=>hN0 ω)
        t.coe_nonneg hti le_rfl (hN ω t),min_eq_left (NNReal.coe_le_coe.2 ht)]
      rfl
    · have ht' : (R ω:ℝ)≤t := NNReal.coe_le_coe.2 (le_of_not_ge ht)
      have hpatch : patch (fun i=>(S i ω:ℝ)) (fun _=>0) (N' ω) t 0=
          patch (fun i=>(S i ω:ℝ)) (fun _=>0) (N' ω) (R ω) 0 := by
        unfold patch
        rw [patchLog_of_maxIn_le (fun i=>(S i ω).coe_nonneg) _
          ((hMax ω).le.trans ht'),hMax]
      rw [hpatch,min_eq_right ht']
      obtain ⟨i,hei⟩ := hR ω
      exact patch_eq_of_inStair (fun i=>(S i ω).coe_nonneg) (fun _=>hN0 ω)
        (R ω).coe_nonneg (NNReal.coe_le_coe.2 hei.le) le_rfl (hN ω (R ω))
  rw [hEq] at hm
  refine ⟨hm,fun ω t=>?_⟩
  obtain ⟨i,he⟩ := hR ω
  rw [he]
  exact hB i t ω

end IGBlueprint.Lib.N3_2
