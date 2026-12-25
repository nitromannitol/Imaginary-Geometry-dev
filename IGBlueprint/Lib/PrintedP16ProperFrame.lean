import IGBlueprint.Lib.PrintedP16StatementsProper
import IGBlueprint.Lib.PrintedP16Exhaust
import IGBlueprint.Lib.N22_1FinRsQ

/-!
# Theorem 1.6 in a proper domain: the two changes of frame

A coupling lives in the frame of the seed: the ray starts at `0` and the field is `-h` seen from
`z`. Here the field and its conditional law are read back in the domain `D`, by a translation by
`z` and a change of sign.

* `properFieldLaw_of`: the field read back in `D` is a free field with the boundary data `m`.
* `green_toDomain`: a conditional law of the field of the seed gives one of the field in `D`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.ProperFrame
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- The test `φ` of `D`, read in the window seen from `z`. -/
def seenTest (D : Window) (z : ℂ) (φ : Test D) : Test (around D z) :=
  N28_2Fin.bk (-z) N28_2Fin.maps_around φ

theorem seenTest_apply (D : Window) (z : ℂ) (φ : Test D) (w : ℂ) :
    seenTest D z φ w = φ (w + z) := by
  show φ (w - -z) = φ (w + z)
  rw [sub_neg_eq_add]

theorem backField_apply (D : Window) (z : ℂ) (k : Fld (around D z)) (φ : Test D) :
    backField D z k φ = k (-seenTest D z φ) := by
  have h : moveField D (-z) 0 k φ = k (seenTest D z φ) := back_eq (U := D) (z := z) k φ
  have h2 : k (-seenTest D z φ) = -(k (seenTest D z φ)) := map_neg k _
  rw [h2, ← h]
  rfl

theorem measurable_backField (D : Window) (z : ℂ) : Measurable (backField D z) :=
  (CounterExhaust.measurable_neg_field D).comp (fieldFrom D z).measurable

/-- The covariance of the free field is the same in the two frames. -/
theorem green_image (D : Window) (z : ℂ) (A : Set ℂ) (φ : Test D) :
    greenCov A (⇑(-seenTest D z φ)) (⇑(-seenTest D z φ)) =
      greenCov ((fun w => w + z) '' A) (⇑φ) (⇑φ) := by
  have h := InteractingSLE.WholeField.zeroGFFTestCov_comp_add z ((fun w : ℂ => w + z) '' A)
    (ρ := φ) (σ := φ) φ.continuous φ.continuous
  have hpre : (fun w : ℂ => w + z) ⁻¹' ((fun w : ℂ => w + z) '' A) = A :=
    preimage_image_eq A (add_left_injective z)
  rw [hpre] at h
  have e : (⇑(seenTest D z φ) : ℂ → ℝ) = fun w => φ (w + z) := funext (seenTest_apply D z φ)
  have e1 : (⇑(-seenTest D z φ) : ℂ → ℝ) = -⇑(seenTest D z φ) := rfl
  rw [e1, N21_2Fin.greenCov_neg, e]
  exact h

/-- The two changes of frame, sign and translation, give a free field on `D` with the data `m`. -/
theorem properFieldLaw_of (D : Window) (z : ℂ) (m : ℂ → ℝ) (hD : CounterData D z m)
    (J : Measure (ExitPair (around D z))) (hJ : GFF J Prod.snd (seedMean z m)) :
    ProperFieldLaw D z m J := by
  obtain ⟨hG, hc, hz, hne, hm⟩ := hD
  have hU : properData (around D z) (seedMean z m) :=
    CounterExhaust.properData_seen hG hne hc hm hz
  have hmc : ContinuousOn m (points D) := fun w hw =>
    (hm w hw).1.continuousAt.continuousWithinAt
  have hml : LocallyIntegrableOn (fun w => -m w) (points D) :=
    hmc.neg.locallyIntegrableOn D.isOpen.measurableSet
  have h0 : J.map Prod.snd = gffLaw (around D z) (seedMean z m) := gff_map_eq hU hJ
  have h1 : (gffLaw D (fun w => -m w)).map (moveField (around D z) z 0) =
      gffLaw (around D z) (seedMean z m) := by
    have h := N28_2Fin.moveField_law (z := z) (c := 0) (m := fun w => -m w) hG hmc.neg
    simp only [add_zero] at h
    exact h
  have hmeas : Measurable fun x : ExitPair (around D z) => moveField D (-z) 0 x.2 :=
    (fieldFrom D z).measurable.comp measurable_snd
  have h2 : J.map (fun x : ExitPair (around D z) => moveField D (-z) 0 x.2) =
      gffLaw D (fun w => -m w) := by
    have e : J.map (fun x : ExitPair (around D z) => moveField D (-z) 0 x.2) =
        (J.map Prod.snd).map (fieldFrom D z) := by
      rw [Measure.map_map (fieldFrom D z).measurable measurable_snd]
      rfl
    rw [e, h0, ← h1]
    exact (fieldFrom D z).map_map_symm
  have h3 : GFF J (fun x : ExitPair (around D z) => moveField D (-z) 0 x.2)
      (fun w => -m w) := by
    refine gff_map hml (N25_2.gff_gffLaw hG.2 hml) hJ.1 hmeas ?_
    rw [h2, Measure.map_id]
  show GFF J (fun x : ExitPair (around D z) => -(moveField D (-z) 0 x.2)) m
  exact CounterExhaust.gff_neg h3

/-- The conditional law of the field of the seed, read back in `D`. -/
theorem green_toDomain {H : Type} [MeasurableSpace H] {D : Window} {z : ℂ}
    (J : Measure (ExitPair (around D z))) [IsFiniteMeasure J] (F : ExitPair (around D z) → H)
    (M : ExitPair (around D z) → Fld (around D z)) (A : ExitPair (around D z) → Set ℂ)
    (_hA : ∀ᵐ x ∂J, IsOpen (A x) ∧ A x ⊆ points (around D z))
    (h : GreenGiven J (readSigma J F) Prod.snd M A) :
    GreenGiven J (readSigma J F) (fun x => backField D z x.2) (fun x => backField D z (M x))
      (fun x => (fun w => w + z) '' A x) := by
  obtain ⟨hM, hK, hcond⟩ := h
  refine ⟨(measurable_backField D z).comp_aemeasurable hM,
    fun B hB => hK _ (measurable_backField D z hB), fun φ => ?_⟩
  have e1 : (fun x : ExitPair (around D z) => cis (backField D z x.2 φ)) =
      fun x => cis (x.2 (-seenTest D z φ)) :=
    funext fun x => congrArg cis (backField_apply D z x.2 φ)
  show condExp (readSigma J F) J (fun x : ExitPair (around D z) => cis (backField D z x.2 φ))
    =ᵐ[J] fun x => charGaussian (backField D z (M x) φ)
      (greenCov ((fun w => w + z) '' A x) (⇑φ) (⇑φ))
  rw [e1]
  filter_upwards [hcond (-seenTest D z φ)] with x hx
  rw [backField_apply D z (M x) φ, ← green_image D z (A x) φ]
  exact hx

end IGBlueprint.PrintedIV.ProperFrame
