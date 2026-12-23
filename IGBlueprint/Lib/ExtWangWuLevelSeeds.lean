import IGBlueprint.Lib.ExtWangWuLevelChamber
import InteractingSLE.WangWu.SeedTailLandingAssembly
import InteractingSLE.Spec.Sec7.Prop74BShift

/-! # Several seed lines of one field

For a two-seed field and three heights in order, versions of the seed lines form a seed three-line
space for the field raised by the middle height (`exists_triple`). The versions are almost surely
the seed lines of the given couplings, so different triples share their curves. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H Hbar chiC fwdHull)
open InteractingSLE InteractingSLE.Sec7 InteractingSLE.WangWu InteractingSLE.WangWu.SeedThree
  InteractingSLE.WangWu.ChamberCond InteractingSLE.WangWu.SeedField InteractingSLE.Sec7.Lemma71I

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Two-seed boundary data at `κ = 4`. -/
def TwoSeed (P : Measure Ω) (h : Ω → HField) (rL rR : ℝ) : Prop :=
  IsGFFWithBoundaryData P h (forceBoundaryData 4 (fun _ : Fin 1 => rL) (fun _ : Fin 1 => rR)
    LP.twoSeedXL LP.twoSeedXR) (forceJumpSet LP.twoSeedXL LP.twoSeedXR)

/-- The seed line of height `u`: some coupling of `h + u` with its driver and lifetime. -/
def SeedOf (P : Measure Ω) (h : Ω → HField) (rL rR u : ℝ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (F : Filtration ℝ≥0 mΩ) (VL VR : Fin 1 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ),
    IsOptionalHullCoupling 4 LP.twoSeedXL LP.twoSeedXR (fun _ => rL - u / wwLambda)
      (fun _ => rR + u / wwLambda) P F W VL VR B ζ (fun ω => Exist.flowField 0 u (h ω))

/-- The seed line as a curve on `[0, ∞)`. -/
def seedCurve (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) : ℂ := seedLine ζ W ω t

theorem exists_seedOf {h : Ω → HField} {rL rR : ℝ} (hh : TwoSeed P h rL rR) (u : ℝ)
    (hL : 0 ≤ rL - u / wwLambda) (hR : 0 ≤ rR + u / wwLambda) :
    ∃ ζ W, SeedOf P h rL rR u ζ W := by
  obtain ⟨F, W, VL, VR, B, ζ, hC⟩ := exists_isOptionalHullCoupling_twoSeed_of_field hL hR
    (isGFFWithBoundaryData_twoSeed_shift hh u)
  exact ⟨ζ, W, F, VL, VR, B, hC⟩

/-- Raising the field first by `v` only re-bases the heights. -/
theorem SeedOf.rebase {h : Ω → HField} {rL rR u : ℝ} {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ}
    (hS : SeedOf P h rL rR u ζ W) (v : ℝ) :
    SeedOf P (fun ω => Exist.flowField 0 v (h ω)) (rL - v / wwLambda) (rR + v / wwLambda) (u - v)
      ζ W := by
  obtain ⟨F, VL, VR, B, hC⟩ := hS
  refine ⟨F, VL, VR, B, ?_⟩
  have e1 : rL - v / wwLambda - (u - v) / wwLambda = rL - u / wwLambda := by ring
  have e2 : rR + v / wwLambda + (u - v) / wwLambda = rR + u / wwLambda := by ring
  have e3 : (fun ω => Exist.flowField 0 (u - v) (Exist.flowField 0 v (h ω))) =
      fun ω => Exist.flowField 0 u (h ω) := funext fun ω => by
    rw [Prop74B.flowField_zero_flowField_zero]
    congr 1; ring
  rw [e1, e2, e3]
  exact hC

/-- **Three ordered seed lines of one field form a seed three-line space** for the field raised by
the middle height, with curves equal to the given seed lines almost surely. -/
theorem exists_triple {h : Ω → HField} {rL rR uα uγ uβ : ℝ} (hh : TwoSeed P h rL rR)
    (h1 : uα < uγ) (h2 : uγ < uβ) (hL : 0 ≤ rL - uβ / wwLambda) (hR : 0 ≤ rR + uα / wwLambda)
    {ζα ζγ ζβ : Ω → ℝ≥0∞} {Wα Wγ Wβ : ℝ≥0 → Ω → ℝ} (hα : SeedOf P h rL rR uα ζα Wα)
    (hγ : SeedOf P h rL rR uγ ζγ Wγ) (hβ : SeedOf P h rL rR uβ ζβ Wβ) :
    ∃ (u₀ : ℂ → ℝ) (β α γ : Ω → ℝ≥0 → ℂ),
      IsSeedThreeSpace (rL - uγ / wwLambda) (rR + uγ / wwLambda) (uα - uγ) (uβ - uγ) P
        (fun ω => Exist.flowField 0 uγ (h ω)) u₀ β α γ ∧
      ∀ᵐ ω ∂P, β ω = seedCurve ζβ Wβ ω ∧ α ω = seedCurve ζα Wα ω ∧ γ ω = seedCurve ζγ Wγ ω := by
  have hl : 0 < wwLambda := wwLambda_pos
  have d1 : uα / wwLambda < uγ / wwLambda := div_lt_div_of_pos_right h1 hl
  have d2 : uγ / wwLambda < uβ / wwLambda := div_lt_div_of_pos_right h2 hl
  -- order and absence of common arcs
  have hord : ∀ᵐ ω ∂P, IsOrderedArcs (seedLine ζα Wα ω) (seedLine ζγ Wγ ω) (seedLine ζβ Wβ ω) := by
    obtain ⟨_, _, _, _, hCα⟩ := hα
    obtain ⟨_, _, _, _, hCγ⟩ := hγ
    obtain ⟨_, _, _, _, hCβ⟩ := hβ
    exact ae_isOrderedArcs_of_prop419 SeedTail.prop419Statement h1 h2 hL hR hCα hCγ hCβ
  have hnc : ∀ᵐ ω ∂P,
      interior {t ∈ Ici (0 : ℝ) | seedLine ζγ Wγ ω t ∈ arcRange (seedLine ζα Wα ω)} = ∅ ∧
        interior {t ∈ Ici (0 : ℝ) | seedLine ζγ Wγ ω t ∈ arcRange (seedLine ζβ Wβ ω)} = ∅ := by
    obtain ⟨_, _, _, _, hCα⟩ := hα
    obtain ⟨_, _, _, _, hCγ⟩ := hγ
    obtain ⟨_, _, _, _, hCβ⟩ := hβ
    exact (lemma421SeedStatement rL rR uα uγ h1.ne (by linarith) hR (by linarith) (by linarith) P h
      _ _ _ _ _ _ _ _ _ _ _ _ hCα hCγ).and
      (lemma421SeedStatement rL rR uβ uγ h2.ne' hL (by linarith) (by linarith) (by linarith) P h
        _ _ _ _ _ _ _ _ _ _ _ _ hCβ hCγ)
  -- the re-based field
  set h' : Ω → HField := fun ω => Exist.flowField 0 uγ (h ω) with hh'
  set r1 : ℝ := rL - uγ / wwLambda with hr1
  set r2 : ℝ := rR + uγ / wwLambda with hr2
  have hhG : TwoSeed P h' r1 r2 := isGFFWithBoundaryData_twoSeed_shift hh uγ
  obtain ⟨Fβ, VLβ, VRβ, Bβ, hCβ⟩ := hβ.rebase uγ
  obtain ⟨Fα, VLα, VRα, Bα, hCα⟩ := hα.rebase uγ
  obtain ⟨Fγ, VLγ, VRγ, Bγ, hCγ⟩ := hγ.rebase uγ
  rw [sub_self] at hCγ
  obtain ⟨u₀, hu₀⟩ := Sec4.exists_isBoundedHarmonicExtension_forceBoundaryData 4
    (fun _ : Fin 1 => r1) (fun _ : Fin 1 => r2) LP.twoSeedXL LP.twoSeedXR
  have eβ : (uβ - uγ) / wwLambda = uβ / wwLambda - uγ / wwLambda := sub_div _ _ _
  have eα : (uα - uγ) / wwLambda = uα / wwLambda - uγ / wwLambda := sub_div _ _ _
  have hLβ : 0 ≤ r1 - (uβ - uγ) / wwLambda := by rw [eβ, hr1]; linarith
  have hRα : 0 ≤ r2 + (uα - uγ) / wwLambda := by rw [eα, hr2]; linarith
  have hLα : 0 ≤ r1 - (uα - uγ) / wwLambda := by rw [eα, hr1]; linarith
  have hRβ : 0 ≤ r2 + (uβ - uγ) / wwLambda := by rw [eβ, hr2]; linarith
  have hLγ : 0 ≤ r1 - 0 / wwLambda := by rw [zero_div, hr1]; linarith
  have hRγ : 0 ≤ r2 + 0 / wwLambda := by rw [zero_div, hr2]; linarith
  have hhm : Measurable h' := hhG.1
  obtain ⟨β, hβ, hβae⟩ := exists_seedVersion hhm hLβ hRβ hCβ hu₀.1
  obtain ⟨α, hα, hαae⟩ := exists_seedVersion hhm hLα hRα hCα hu₀.1
  obtain ⟨γ, hγ, hγae⟩ := exists_seedVersion hhm hLγ hRγ hCγ hu₀.1
  have hcurve : ∀ {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ} {η : ℝ≥0 → ℂ} {ω : Ω},
      realPath η = seedLine ζ W ω → η = seedCurve ζ W ω := fun {ζ W η ω} he => funext fun t => by
    have := congrFun he (t : ℝ)
    rwa [realPath_coe] at this
  refine ⟨u₀, β, α, γ, ⟨by linarith, by linarith, hLβ, hRα, hhG, hu₀, ⟨hhm, ⟨hu₀.1, hu₀.2.1⟩,
    Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hhG hu₀, hβ, hα, hγ, ?_⟩, ?_⟩,
    ?_⟩
  · filter_upwards [hβae, hαae, hγae, hord, hnc] with ω hβω hαω hγω hoω hnω
    obtain ⟨-, hβr, hβs⟩ := hβω
    obtain ⟨-, hαr, hαs⟩ := hαω
    obtain ⟨-, hγr, hγs⟩ := hγω
    refine ⟨fun i t x hx => ?_, hβs, hαs, hγs, ?_, ?_, ?_⟩
    · fin_cases i
      · exact IsSimpleProper.ne_real hβs t hx
      · exact IsSimpleProper.ne_real hαs t hx
      · exact IsSimpleProper.ne_real hγs t hx
    · rw [hαr, hγr, hβr]; exact hoω
    · refine noCommonArc_of_interior_eq_empty ?_
      rw [hγr, hαr]; exact hnω.1
    · refine noCommonArc_of_interior_eq_empty ?_
      rw [hγr, hβr]; exact hnω.2
  · intro c η hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Fβ, Wβ, VLβ, VRβ, Bβ, ζβ, hCβ, hβae.mono fun ω hω => ⟨hω.1, hω.2.1⟩⟩
    · exact ⟨Fα, Wα, VLα, VRα, Bα, ζα, hCα, hαae.mono fun ω hω => ⟨hω.1, hω.2.1⟩⟩
    · exact ⟨Fγ, Wγ, VLγ, VRγ, Bγ, ζγ, hCγ, hγae.mono fun ω hω => ⟨hω.1, hω.2.1⟩⟩
  · filter_upwards [hβae, hαae, hγae] with ω hβω hαω hγω
    exact ⟨hcurve hβω.2.1, hcurve hαω.2.1, hcurve hγω.2.1⟩

end IGBlueprint.Lib.ExtWangWuLevel
