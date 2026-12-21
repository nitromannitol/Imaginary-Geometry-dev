import IGBlueprint.Lib.N3_2FiniteTargetExit
import InteractingSLE.Spec.ZhanGT4.A1CommonPatch

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4.A1Marg

/-- Every sample of a good finite-target left marginal has strict
positive-time separation and its actual simple interior trace. -/
def GoodFiniteTargetLeft (w : ℝ≥0→ℝ) (vL : Fin 2→ℝ≥0→ℝ)
    (_vR : Fin 0→ℝ≥0→ℝ) (_b : ℝ≥0→ℝ) (ζ : ℝ≥0∞) : Prop :=
  0<ζ ∧ (∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)<ζ→∀ i,vL i t<w t) ∧
    ∃ η : ℝ≥0→ℂ,(∀ s : ℝ≥0,(s:ℝ≥0∞)<ζ→IsGeneratingTrace w s η) ∧
      InjOn η {t | (t:ℝ≥0∞)<ζ} ∧ ∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)<ζ→η t∈H

def GoodFiniteTargetRight (w : ℝ≥0→ℝ) (_vL : Fin 0→ℝ≥0→ℝ)
    (vR : Fin 2→ℝ≥0→ℝ) (_b : ℝ≥0→ℝ) (ζ : ℝ≥0∞) : Prop :=
  0<ζ ∧ (∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)<ζ→∀ i,w t<vR i t) ∧
    ∃ η : ℝ≥0→ℂ,(∀ s : ℝ≥0,(s:ℝ≥0∞)<ζ→IsGeneratingTrace w s η) ∧
      InjOn η {t | (t:ℝ≥0∞)<ζ} ∧ ∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)<ζ→η t∈H

/-- The true finite-target left word on a standard Borel space, with
a usual augmented filtration and an every-sample good path version. -/
theorem exists_good_finite_target_left {k ρ p : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p) :
    ∃ (X : Type) (mX : MeasurableSpace X) (_ : StandardBorelSpace X) (P : Measure X)
      (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 mX) (W : ℝ≥0→X→ℝ)
      (VL : Fin 2→ℝ≥0→X→ℝ) (VR : Fin 0→ℝ≥0→X→ℝ) (B : ℝ≥0→X→ℝ) (ζ : X→ℝ≥0∞),
      IsRegMarginal k ![0,-p] (Fin.elim0 : Fin 0→ℝ) ![ρ,k-6-ρ] Fin.elim0 P 𝓕 W VL VR B ζ ∧
      (∀ x,Continuous (B · x)) ∧
      ∀ x,GoodFiniteTargetLeft (W · x) (fun i t=>VL i t x) (fun i t=>VR i t x) (B · x) (ζ x) := by
  have hord : IsOrderedForceWord (![0,-p] : Fin 2→ℝ) (Fin.elim0 : Fin 0→ℝ) := by
    refine ⟨?_,?_,fun i=>i.elim0,fun i=>i.elim0⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hp.le]
    · intro i
      fin_cases i <;> simp [hp.le]
  obtain ⟨X,mX,hX,P,hP,𝓕,W,VL,VR,B,ζ,hE⟩ :=
    exists_isRegMarginal hk (![ρ,k-6-ρ] : Fin 2→ℝ) Fin.elim0 hord
  letI := hX
  letI := hP
  have hgood : ∀ᵐ x ∂P,GoodFiniteTargetLeft (W · x) (fun i t=>VL i t x)
      (fun i t=>VR i t x) (B · x) (ζ x) :=
    finite_target_left_trace hk hk4 hρ (neg_lt_zero.mpr hp) hE.evol
  obtain ⟨G,W',VL',VR',B',ζ',-, -, hE',hBc,hGood,-⟩ := hE.exists_patch GoodFiniteTargetLeft hgood
  exact ⟨X,mX,hX,P,hP,usualAugmentation 𝓕 P,W',VL',VR',B',ζ',hE',hBc,hGood⟩

/-- The true finite-target right word, with every-sample simple
trace and strictly separated force coordinates on its lifetime. -/
theorem exists_good_finite_target_right {k ρ p : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p) :
    ∃ (X : Type) (mX : MeasurableSpace X) (_ : StandardBorelSpace X) (P : Measure X)
      (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 mX) (W : ℝ≥0→X→ℝ)
      (VL : Fin 0→ℝ≥0→X→ℝ) (VR : Fin 2→ℝ≥0→X→ℝ) (B : ℝ≥0→X→ℝ) (ζ : X→ℝ≥0∞),
      IsRegMarginal k (Fin.elim0 : Fin 0→ℝ) ![0,p] Fin.elim0 ![ρ,k-6-ρ] P 𝓕 W VL VR B ζ ∧
      (∀ x,Continuous (B · x)) ∧
      ∀ x,GoodFiniteTargetRight (W · x) (fun i t=>VL i t x) (fun i t=>VR i t x) (B · x) (ζ x) := by
  have hord : IsOrderedForceWord (Fin.elim0 : Fin 0→ℝ) (![0,p] : Fin 2→ℝ) := by
    refine ⟨fun i=>i.elim0,fun i=>i.elim0,?_,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hp.le]
    · intro i
      fin_cases i <;> simp [hp.le]
  obtain ⟨X,mX,hX,P,hP,𝓕,W,VL,VR,B,ζ,hE⟩ :=
    exists_isRegMarginal hk Fin.elim0 (![ρ,k-6-ρ] : Fin 2→ℝ) hord
  letI := hX
  letI := hP
  have hgood : ∀ᵐ x ∂P,GoodFiniteTargetRight (W · x) (fun i t=>VL i t x)
      (fun i t=>VR i t x) (B · x) (ζ x) :=
    finite_target_right_trace hk hk4 hρ hp hE.evol
  obtain ⟨G,W',VL',VR',B',ζ',-, -, hE',hBc,hGood,-⟩ := hE.exists_patch GoodFiniteTargetRight hgood
  exact ⟨X,mX,hX,P,hP,usualAugmentation 𝓕 P,W',VL',VR',B',ζ',hE',hBc,hGood⟩

end IGBlueprint.Lib.N3_2
