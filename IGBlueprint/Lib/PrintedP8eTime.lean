import IGBlueprint.Lib.PrintedP8eLaw
import IGBlueprint.Lib.PrintedP8eActive
import IGBlueprint.Lib.PrintedP8eOdd
import IGBlueprint.Lib.PrintedP8eBank
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N37_3Opening

/-!
# The stops at fixed times

The laws of a signed coupling, and what is used of the field of the line stopped at a fixed time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N42_1Announced
open IGBlueprint.Lib.N2_2Integrand InteractingSLE QuantumZipper

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k x : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {Y : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {η : Ω → ℝ≥0 → ℂ} {ζ τ : Ω → ℝ≥0∞}

/-- The laws of a signed coupling are the laws of the word. -/
theorem signed_laws (hk : 0 < k) (hw : w.ordered) (hC : SignedCoupling k w P F Y B h)
    (hY : Measurable Y) (hfg : ∀ᵐ ω ∂P, (Y ω).toDrive.frozen w ∧ (Y ω).generated) :
    HasLawOn P (fun ω => (Y ω, h ω)) (coupled k w) ∧ HasLawOn P Y (stageLaw k w) := by
  have hm : Measurable h := hC.2.1.2.1
  refine ⟨⟨(hY.prodMk hm).aemeasurable, ?_⟩, ⟨hY.aemeasurable, ?_⟩⟩
  · have hμ : IsCoupledLaw k w (P.map fun ω => (Y ω, h ω)) :=
      ⟨⟨Ω, mΩ, P⟩, Y, h, ⟨hY, ⟨F, B, hC⟩, hfg⟩, (hY.prodMk hm).aemeasurable, rfl⟩
    exact N2_3.isCoupledLaw_unique hk hw hμ (N37_3.coupled_spec hk hw)
  · have hμ : IsStageLaw k w (P.map Y) :=
      ⟨⟨Ω, mΩ, P⟩, Y, ⟨hY, ⟨F, B, hC.1, hC.2.1.1⟩, hfg⟩, hY.aemeasurable, rfl⟩
    have h1 : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec ⟨_, hμ⟩
    exact N2_3.isStageLaw_unique hk hw hμ h1

/-- **The field of the line stopped at a fixed time**, on the event that the time is reached. -/
theorem time_data [IsProbabilityMeasure P] (hk : 0 < k) (hw : w.ready)
    (hC : SignedCoupling k w P F Y B h) (hY : Measurable Y)
    (hfg : ∀ᵐ ω ∂P, (Y ω).toDrive.frozen w ∧ (Y ω).generated)
    (htr : ∀ᵐ ω ∂P, (Y ω).life = ζ ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → (Y ω).η t = η ω t - x)
    (r : RecordedDrive w Y) (hreg : ∀ᵐ ω ∂P, Reg w (Y ω) ∧ 0 < (Y ω).life)
    (hreg' : ∀ᵐ ω ∂P, Lib.N2_3.Regular w (Y ω) ∧ 0 < (Y ω).life)
    (hτ : ∀ t : ℝ≥0, MeasurableSet[readSigma P (fun ω => fun s : Iic t => η ω s)] {ω | τ ω ≤ t})
    {M : Ω → HField} (hM : Measurable M)
    (hK : ∀ C : Set HField, MeasurableSet C → Known P (lineSigma P η τ ζ) (M ⁻¹' C))
    (hχ : ∀ φ : HTest, P[fun ω => cis (h ω φ) | lineSigma P η τ ζ] =ᵐ[P] fun ω =>
      charGaussian (M ω φ) (greenCov (stoppedDomain (Y ω) (min (τ ω) (Y ω).life)) φ φ))
    (hH : ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (stoppedDomain (Y ω) (min (τ ω) (Y ω).life)))
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ v : ℂ → ℝ, Harmonic (offLine (Y ω) (min (τ ω) (Y ω).life)) v →
      Represents (M ω) (offLine (Y ω) (min (τ ω) (Y ω).life)) v →
      (T : ℝ≥0∞) < min (τ ω) (Y ω).life →
      TimeData k w (Y ω) (min (τ ω) (Y ω).life) v T := by
  have hτT : ∀ t : ℝ≥0, MeasurableSet[readSigma P (fun ω => fun s : Iic t => η ω s)]
      {ω | min (τ ω) (T : ℝ≥0∞) ≤ t} := by
    intro t
    have e : {ω : Ω | min (τ ω) (T : ℝ≥0∞) ≤ t} =
        {ω | τ ω ≤ t} ∪ {_ω : Ω | (T : ℝ≥0∞) ≤ t} := by
      ext ω
      simp only [mem_union, mem_ofPred_eq, min_le_iff]
    rw [e]
    exact (hτ t).union (MeasurableSet.const _)
  obtain ⟨hσ, MT, hMT, hKT, hmT, hχT, hHT, Z, hZ, hZo, hZc, hZa⟩ :=
    stopped_master hk hw hC hY hfg htr r hreg' hτT
  have hact := stage_active hk hw hC hfg _ (isStoppingTime_filt hC r hσ) T
    (fun ω => (min_le_left _ _).trans (min_le_right _ _)) MT hmT
  have hL : readSigma P (stoppedPath η (fun ω => min (min (τ ω) (T : ℝ≥0∞)) (ζ ω))) ≤
      readSigma P (stoppedPath η (fun ω => min (τ ω) (ζ ω))) := by
    let g : (ℝ≥0 → ℂ) × ℝ≥0∞ → (ℝ≥0 → ℂ) × ℝ≥0∞ :=
      fun p => (fun s => p.1 (min s T), min p.2 (T : ℝ≥0∞))
    have hg : Measurable g :=
      Measurable.prodMk (measurable_pi_iff.2 fun s =>
        (measurable_pi_apply (min s T)).comp measurable_fst)
        (measurable_snd.min measurable_const)
    refine Lib.N26_1Fin.readSigma_mono hg (Eventually.of_forall fun ω => ?_)
    refine Prod.ext (funext fun s => ?_) ?_
    · show η ω (min ((min s T : ℝ≥0) : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal =
        η ω (min (s : ℝ≥0∞) (min (min (τ ω) (T : ℝ≥0∞)) (ζ ω))).toNNReal
      rw [ENNReal.coe_min]
      congr 2
      ac_rfl
    · show min (min (τ ω) (ζ ω)) (T : ℝ≥0∞) = min (min (τ ω) (T : ℝ≥0∞)) (ζ ω)
      ac_rfl
  have hodd : ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → ∀ᵐ ω ∂P, ∀ v v₁ : ℂ → ℝ,
      Harmonic (offLine (Y ω) (min (τ ω) (Y ω).life)) v →
      Represents (M ω) (offLine (Y ω) (min (τ ω) (Y ω).life)) v →
      Harmonic (offLine (Y ω) (min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life)) v₁ →
      Represents (MT ω) (offLine (Y ω) (min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life)) v₁ →
      ∀ f : ℂ → ℂ, (∀ z, 0 < z.im →
          f z = fwdMapInv (Y ω).toDrive.realDriver
            (min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life).toNNReal ((q.1 : ℝ) + (q.2 : ℝ) * z)) →
        MapsTo f (halfDisk 1) (offLine (Y ω) (min (τ ω) (Y ω).life)) →
        ∀ u ∈ Ioo (0 : ℝ) 1, oddAcross u ((fun z => v z - v₁ z) ∘ f) := fun q hq =>
    stopped_odd (S := (ℝ≥0 → ℂ) × ℝ≥0∞) (V := stoppedPath η (fun ω => min (τ ω) (ζ ω)))
      (V₁ := stoppedPath η (fun ω => min (min (τ ω) (T : ℝ≥0∞)) (ζ ω))) hC.2.1.2.1 hreg hL
      (σ := fun ω => min (τ ω) (Y ω).life)
      (σ₁ := fun ω => min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life) (T := T)
      (fun ω => (min_le_left _ _).trans (min_le_right _ _))
      (fun ω => min_le_min_right _ (min_le_left _ _))
      (fun ω => min_le_right _ _) (fun ω => min_le_right _ _) hM hMT hK hKT hχ hχT hH hHT
      hZ hZo hZc hZa (q.1 : ℝ) hq
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → ∀ v v₁ : ℂ → ℝ,
      Harmonic (offLine (Y ω) (min (τ ω) (Y ω).life)) v →
      Represents (M ω) (offLine (Y ω) (min (τ ω) (Y ω).life)) v →
      Harmonic (offLine (Y ω) (min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life)) v₁ →
      Represents (MT ω) (offLine (Y ω) (min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life)) v₁ →
      ∀ f : ℂ → ℂ, (∀ z, 0 < z.im →
          f z = fwdMapInv (Y ω).toDrive.realDriver
            (min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life).toNNReal ((q.1 : ℝ) + (q.2 : ℝ) * z)) →
        MapsTo f (halfDisk 1) (offLine (Y ω) (min (τ ω) (Y ω).life)) →
        ∀ u ∈ Ioo (0 : ℝ) 1, oddAcross u ((fun z => v z - v₁ z) ∘ f) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q.2 : ℝ)
    · filter_upwards [hodd q hq] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hq
  filter_upwards [hall, hact, hHT, hreg] with ω h1 h2 h3 h4 v hv hvr hT
  have hTτ : (T : ℝ≥0∞) ≤ τ ω := (hT.trans_le (min_le_left _ _)).le
  have hTl : (T : ℝ≥0∞) < (Y ω).life := hT.trans_le (min_le_right _ _)
  have hσT : min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life = T := by
    rw [min_eq_right hTτ, min_eq_left hTl.le]
  have h5 := stoppedDomain_eq_offLine h4.1.gen
    (σ := min (min (τ ω) (T : ℝ≥0∞)) (Y ω).life) (min_le_right _ _)
  rw [h5] at h3
  obtain ⟨vT, hvT, hvTr⟩ := h3
  refine ⟨MT ω, vT, hσT ▸ hvT, fun φ hφ => hvTr φ (hσT.symm ▸ hφ),
    fun φ hφ => h2 hσT hTl φ hφ, fun q ρ hρ f hf hm u hu => ?_⟩
  refine h1 (q, ρ) hρ v vT hv hvr hvT hvTr f (fun z hz => ?_) hm u hu
  rw [hf z hz, hσT, ENNReal.toNNReal_coe]

end IGBlueprint.PrintedIV.Segment
