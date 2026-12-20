import IGBlueprint.Lib.N21_1DiskJointGreen
import IGBlueprint.Lib.N21_1PairMarkovGiven

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.RMk (Rec hullFilt le_hullFilt)

/-- Completion of an observation inside the ambient measurable space
is invariant under equality almost everywhere of the observation. -/
theorem disk_readSigma_congr {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {U V : Ω → H} (h : U=ᵐ[P] V) : readSigma P U=readSigma P V := by
  have hle {X Y : Ω → H} (he : X=ᵐ[P] Y) : readSigma P X ≤ readSigma P Y := by
    apply MeasurableSpace.generateFrom_le
    rintro S ⟨hS,A,hA,hSA⟩
    obtain ⟨T,hT,rfl⟩ := hA
    exact MeasurableSpace.measurableSet_generateFrom ⟨hS,Y ⁻¹' T,⟨T,hT,rfl⟩,by
      filter_upwards [hSA,he] with ω hw hew
      simpa [hew] using hw⟩
  exact le_antisymm (hle h) (hle h.symm)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b C : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The per-stop joint field relation applies to every completed
record stop in the frozen definition, using the actual live restriction. -/
theorem diskGaussJoint_green_recordStop (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ)
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
    let H := fun p : DiskPair => p.1.record a (τ p.1)
    ∃ M : Radial → DiskField,Measurable M ∧ GreenGiven ν (readSigma ν H) Prod.snd (M ∘ Prod.fst)
      (fun p : DiskPair => p.1.residual (τ p.1)) ∧
      FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
        (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) (M ∘ Prod.fst) := by
  letI : IsProbabilityMeasure P := hs.1
  let σ := hτ.1.mk τ
  have hσ : Measurable σ := hτ.1.measurable_mk
  have hτσ : τ=ᵐ[radial q (b/Real.sqrt q) a] σ := hτ.1.ae_eq_mk
  let G := hullFilt F P
  have hT : IsStoppingTime G (fun ω => (σ (X ω):WithTop ℝ≥0)) :=
    isStoppingTime_radial_record hs.2.1 hs.2.2.2.1 (hLaw.symm ▸ hτ) hσ (hLaw.symm ▸ hτσ)
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B := by
    refine ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,?_,hs.2.2.2.2⟩
    exact fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  have hTG : IsStoppingTime (filt G P) (fun ω => (σ (X ω):WithTop ℝ≥0)) :=
    fun t => Ito.le_usualAugmentation G P t _ (hT t)
  obtain ⟨M,hM,hGreen,hMart⟩ := diskGaussJoint_green_at (C := C) hq ha hsG hLaw hc hBc hσ hTG hJ'm hJ' hG hEval
  let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
  let S : Set DiskPair := {p | (σ p.1:ℝ≥0∞)<p.1.life}
  let S' : Set DiskPair := {p | (τ p.1:ℝ≥0∞)<p.1.life}
  let ν := Q.restrict S
  have hQfst := (diskGaussJoint_coupling a q b C hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) hJ'm hLaw hG).1
  have htQ : ∀ᵐ p ∂Q,τ p.1=σ p.1 := ae_of_ae_map measurable_fst.aemeasurable (hQfst.symm ▸ hτσ)
  have hSS : S=ᵐ[Q] S' := by
    filter_upwards [htQ] with p h
    change ((σ p.1:ℝ≥0∞)<p.1.life)=((τ p.1:ℝ≥0∞)<p.1.life)
    rw [h]
  have hν : Q.restrict S=Q.restrict S' := Measure.restrict_congr_set hSS
  have htν := ae_restrict_of_ae (s := S) htQ
  have hrec : (fun p : DiskPair => p.1.record a (τ p.1))=ᵐ[ν] fun p => p.1.record a (σ p.1) :=
    htν.mono fun p hp => by simp only [hp]
  change ∃ M : Radial → DiskField,Measurable M ∧ GreenGiven (Q.restrict S') _ _ (M ∘ Prod.fst) _ ∧ FieldMartAt (Q.restrict S') _ _ _ _ _ (M ∘ Prod.fst)
  rw [← hν]
  refine ⟨M,hM,?_,?_⟩
  · rw [disk_readSigma_congr hrec]
    refine ⟨hGreen.1,hGreen.2.1,fun φ => (hGreen.2.2 φ).trans ?_⟩
    filter_upwards [htν] with p hp
    rw [hp]
  · refine ⟨fun φ => (hMart.1 φ).congr (fun n => ?_) (EventuallyEq.refl (ae ν) _),fun φ ψ => ?_⟩
    · filter_upwards [htν] with p hp
      unfold predictableSum
      simp only [hp]
    · filter_upwards [htν,hMart.2 φ ψ] with p hp hh
      rw [hp]
      exact hh

end IGBlueprint.Lib.N21_1Pair
