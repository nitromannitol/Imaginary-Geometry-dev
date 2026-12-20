import IGBlueprint.Lib.N21_3JointCenterModes

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

/-- A further initial record localization preserves both physical mode
data and the true cross compensators. -/
theorem restrict_joint_modes {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {T : ℝ≥0} {S E : Set (PlanePair p)} (hES : E⊆S) (hE : MeasurableSet[recFilt J p.ρ 0] E)
    {L : ℝ → PlanePair p → ℝ} {Y : Fin 2 → ℝ → PlanePair p → ℝ} {C K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) (fun t x i=>S.indicator (Y i (min (t:ℝ) T)) x)
      (fun i t=>S.indicator (Y i (min (t:ℝ) T))) (fun _ _ _=>0)
      (fun i j u=>S.indicator (fun x=>(Icc 0 (T:ℝ)).indicator (pairDens C x.1 i j) u)) K)
    (hCross : ∀ i : Fin 2,Martingale (fun (t : ℝ≥0) x=>S.indicator (Y i (min (t:ℝ) T)) x*
      S.indicator (fun y=>L (min (t:ℝ) T) y-L 0 y) x-
      ∫ u in (0:ℝ)..t,S.indicator (fun y=>(Icc 0 (T:ℝ)).indicator
        (centerCrossDens (![Real.cos,Real.sin] i) C y.1) u) x) (recFiltNN J p.ρ) J) :
    ItoData J (recFiltNN J p.ρ) (fun t x i=>E.indicator (Y i (min (t:ℝ) T)) x)
      (fun i t=>E.indicator (Y i (min (t:ℝ) T))) (fun _ _ _=>0)
      (fun i j u=>E.indicator (fun x=>(Icc 0 (T:ℝ)).indicator (pairDens C x.1 i j) u)) K ∧
    ∀ i : Fin 2,Martingale (fun (t : ℝ≥0) x=>E.indicator (Y i (min (t:ℝ) T)) x*
      E.indicator (fun y=>L (min (t:ℝ) T) y-L 0 y) x-
      ∫ u in (0:ℝ)..t,E.indicator (fun y=>(Icc 0 (T:ℝ)).indicator
        (centerCrossDens (![Real.cos,Real.sin] i) C y.1) u) x) (recFiltNN J p.ρ) J := by
  haveI := hJ.1
  refine ⟨?_,?_⟩
  · have h' := mode_ItoData_indicator (S:=E) hData hE
    have he : (fun (i : Fin 2) (t : ℝ≥0)=>E.indicator (S.indicator (Y i (min (t:ℝ) T)))) =
        (fun (i : Fin 2) (t : ℝ≥0)=>E.indicator (Y i (min (t:ℝ) T))) := by funext i t;exact indicator_indicator_of_subset hES _
    change ItoData J _ (Mv (fun i t=>E.indicator (S.indicator (Y i (min (t:ℝ) T))))) (fun i t=>E.indicator (S.indicator (Y i (min (t:ℝ) T)))) _ _ _ at h'
    rw [he] at h'
    have ha : (fun (i j : Fin 2) (u : ℝ)=>E.indicator (S.indicator (fun x : PlanePair p=>(Icc 0 (T:ℝ)).indicator (pairDens C x.1 i j) u))) =
        (fun (i j : Fin 2) (u : ℝ)=>E.indicator (fun x : PlanePair p=>(Icc 0 (T:ℝ)).indicator (pairDens C x.1 i j) u)) := by
      funext i j u
      exact indicator_indicator_of_subset hES _
    change ItoData J _ _ _ _ (fun i j u=>E.indicator (S.indicator (fun x : PlanePair p=>(Icc 0 (T:ℝ)).indicator (pairDens C x.1 i j) u))) _ at h'
    rw [ha] at h'
    exact h'
  · intro i
    have h' := martingale_indicator_of_zero (hCross i) hE
    convert h' using 1
    funext t x
    by_cases hx:x∈E
    · simp [hx,hES hx]
    · simp [hx]

end IGBlueprint.Lib.N21_3
