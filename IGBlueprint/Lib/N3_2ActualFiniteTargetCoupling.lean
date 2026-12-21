import IGBlueprint.Lib.N3_2FiniteTargetRectField
import IGBlueprint.Lib.N3_2ConditionalColumnBound
import InteractingSLE.Spec.ZhanGT4.A1CommonCof
import InteractingSLE.Spec.ZhanGT4.A1LawAssembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4
open A1Common A1EightSeed A1Marg A1Patch A1Law

/-- The actual finite-target two-coordinate density gives a single
coupling satisfying (1.7) on every member of the native cofinal
countable protected enclosure family. Both fixed marginals are the
original actual finite-target words. -/
theorem exists_finite_target_cofinal_coupling {X Y : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    {P₁ : Measure X} {P₂ : Measure Y} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {𝓕₁ : Filtration ℝ≥0 mX} {𝓕₂ : Filtration ℝ≥0 mY}
    [𝓕₁.IsRightContinuous] [𝓕₂.IsRightContinuous]
    {k ρ p : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p)
    {W₁ : ℝ≥0→X→ℝ} {VR₁ : Fin 2→ℝ≥0→X→ℝ} {B₁ : ℝ≥0→X→ℝ} {ζ₁ : X→ℝ≥0∞}
    {W₂ : ℝ≥0→Y→ℝ} {VL₂ : Fin 2→ℝ≥0→Y→ℝ} {B₂ : ℝ≥0→Y→ℝ} {ζ₂ : Y→ℝ≥0∞}
    (h₁ : IsRegMarginal k (Fin.elim0 : Fin 0→ℝ) ![0,p] Fin.elim0 ![ρ,k-6-ρ] P₁ 𝓕₁ W₁ Fin.elim0 VR₁ B₁ ζ₁)
    (h₂ : IsRegMarginal k ![0,-p] (Fin.elim0 : Fin 0→ℝ) ![ρ,k-6-ρ] Fin.elim0 P₂ 𝓕₂ W₂ VL₂ Fin.elim0 B₂ ζ₂)
    (hg₁ : ∀ x,GoodFiniteTargetRight (W₁ · x) Fin.elim0 (fun i t=>VR₁ i t x) (B₁ · x) (ζ₁ x))
    (hg₂ : ∀ y,GoodFiniteTargetLeft (W₂ · y) (fun i t=>VL₂ i t y) Fin.elim0 (B₂ · y) (ζ₂ y))
    (hBc₁ : ∀ x,Continuous (B₁ · x)) (hBc₂ : ∀ y,Continuous (B₂ · y)) :
    let pm : Fin 0→ℝ := Fin.elim0
    let S m x := lifeExit (W₁ · x) (ζ₁ x) (cofH₁ p pm m) (goodSeq p pm m).cap
    let T m y := lifeExit (fun t=>W₂ t y+p) (ζ₂ y) (cofH₂ p pm m) (goodSeq p pm m).cap
    let N := finiteTargetDensity k ρ p W₁ VR₁ W₂ VL₂
    ∃ (hs : ∀ m,IsStoppingTime 𝓕₁ fun x=>(S m x:WithTop ℝ≥0))
      (ht : ∀ m,IsStoppingTime 𝓕₂ fun y=>(T m y:WithTop ℝ≥0)) (μ : Measure (X×Y)),
      IsProbabilityMeasure μ ∧ μ.map Prod.fst=P₁ ∧ μ.map Prod.snd=P₂ ∧
        (∀ m,IsRectField P₁ P₂ 𝓕₁ 𝓕₂ (S m) (T m) N) ∧ IsFieldMeas N S T ∧
        ∀ m,RectDens (hs m).measurableSpace (ht m).measurableSpace P₁ P₂ μ
          (fun ω=>ENNReal.ofReal (N ω (S m ω.1) (T m ω.2))) := by
  intro pm S T N
  have hne : (goodIdx p pm).Nonempty := goodIdx_nonempty hp (fun i=>i.elim0) (fun i=>i.elim0)
  have hF := isEnclFamily_cof hne
  have hWA : AdaptedBefore 𝓕₂ ζ₂ (fun t y=>W₂ t y+p) := by
    intro t A hA
    have he : {y | (t:ℝ≥0∞)<ζ₂ y ∧ W₂ t y+p∈A}=
        {y | (t:ℝ≥0∞)<ζ₂ y ∧ W₂ t y∈(fun z : ℝ=>z+p) ⁻¹' A} := rfl
    rw [he]
    exact h₂.evol.2.1 t _ (hA.preimage (measurable_id.add_const p))
  have hs (m : ℕ) : IsStoppingTime 𝓕₁ fun x=>(S m x:WithTop ℝ≥0) :=
    isStoppingTime_lifeExit (fun x=>(h₁.path x).isForcePath.continuousOn_w)
      h₁.evol.2.1 (hF.pp m).hull₁.isOpen _
  have ht (m : ℕ) : IsStoppingTime 𝓕₂ fun y=>(T m y:WithTop ℝ≥0) :=
    isStoppingTime_lifeExit (fun y=>((h₂.path y).isForcePath.continuousOn_w).add continuousOn_const)
      hWA (hF.pp m).hull₂.isOpen _
  have hRect (m : ℕ) := finite_target_rectField hk hk4 hρ hp h₁ h₂ hg₁ hg₂ hBc₁ hBc₂ hF
    (fun _ _=>rfl) (fun _ _=>rfl) hs ht m
  have hMeas := finite_target_field_measurable hk hk4 hρ hp h₁ h₂ hg₁ hg₂ hBc₁ hBc₂ hF
    (fun _ _=>rfl) (fun _ _=>rfl) hs ht
  let Law (μ : Measure (X×Y)) := ∀ m,RectDens (hRect m).stop₁.measurableSpace (hRect m).stop₂.measurableSpace
    P₁ P₂ μ (fun ω=>ENNReal.ofReal (N ω (S m ω.1) (T m ω.2)))
  have hInput : FieldPatchSigmaInput P₁ P₂ Law := by
    refine ⟨𝓕₁,𝓕₂,S,T,N,hRect,?_,?_,?_,hMeas,fun μ _ _ _ hdens=>hdens⟩
    · intro ω s t
      exact canonicalPrefixDensity_pos _ _ _ _ _ _ _ _ _ _ _
    · intro ω t
      exact (canonicalPrefixDensity_axes _ _ _ _ _ _ _ _ _).1 t
    · intro ω s
      exact (canonicalPrefixDensity_axes _ _ _ _ _ _ _ _ _).2 s
  obtain ⟨μ,hμ,hμ₁,hμ₂,hLaw⟩ := exists_coupling_of_patchInput (patchInput_of_fieldPatchSigmaInput hInput)
  exact ⟨hs,ht,μ,hμ,hμ₁,hμ₂,hRect,hMeas,hLaw⟩

end IGBlueprint.Lib.N3_2
