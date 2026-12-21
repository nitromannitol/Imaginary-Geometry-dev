import IGBlueprint.Lib.N3_2ActualColumnIto
import InteractingSLE.Spec.Sec4.RepulsionNoncollision

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4

/-- The original left finite-target marginal reflected at its
starting source is the original right finite-target word, with the
same lifetime and negated filtered Brownian motion. -/
theorem reflect_finite_target_marginal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {k ρ p : ℝ}
    {W B : ℝ≥0→Ω→ℝ} {VL : Fin 2→ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    (h : A1Marg.IsRegMarginal k ![0,-p] (Fin.elim0 : Fin 0→ℝ)
      ![ρ,k-6-ρ] Fin.elim0 P 𝓕 W VL Fin.elim0 B ζ) :
    A1Marg.IsRegMarginal k (Fin.elim0 : Fin 0→ℝ) ![0,p] Fin.elim0 ![ρ,k-6-ρ]
      P 𝓕 (-W) Fin.elim0 (fun i=> -VL i) (-B) ζ := by
  have hword : (-(![0,-p] : Fin 2→ℝ))=(![0,p] : Fin 2→ℝ) := by
    funext i
    fin_cases i <;> simp
  have hword0 : -(Fin.elim0 : Fin 0→ℝ)=Fin.elim0 := Subsingleton.elim _ _
  have hVR0 : (fun i : Fin 0=> -(Fin.elim0 : Fin 0→ℝ≥0→Ω→ℝ) i)=Fin.elim0 :=
    Subsingleton.elim _ _
  refine ⟨?_,?_,h.progW.neg,fun i=>i.elim0,fun i=>(h.progVL i).neg⟩
  · simpa [hword,hword0,hVR0] using h.evol.reflect
  · intro ω
    have hh := (h.path ω).reflect
    have he : (fun i : Fin 0=> -(fun t=> (Fin.elim0 : Fin 0→ℝ≥0→Ω→ℝ) i t ω))=Fin.elim0 :=
      Subsingleton.elim _ _
    simpa [hword,hword0,he] using hh

end IGBlueprint.Lib.N3_2
