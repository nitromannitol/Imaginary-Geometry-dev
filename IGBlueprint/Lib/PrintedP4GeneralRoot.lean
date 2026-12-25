import IGBlueprint.Lib.PrintedP4GeneralAcProof
import IGBlueprint.Lib.PrintedP4GeneralMore
import IGBlueprint.Lib.PrintedP4CondWall

/-!
# Theorems 1.7 and 1.8 for data that are piecewise constant only near the start

For flow lines from the boundary in the half-plane, seen up to the exit from a bounded open set on whose
closure the data are piecewise constant: local absolute continuity of the fields, existence and uniqueness of
the line, its consistency in the set, the interaction rule, its invariance under a linear change of time, and
the conditional law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.General.Root

/-- The missing lemma: near the boundary where the data agree, the two fields are mutually absolutely
continuous. -/
theorem local_data_ac (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ)
    (hd : NearData g S u b V) :
    (gffLaw hWin u).map (restrictField (win V hd.open_)) ≪ b.law.map (restrictField (win V hd.open_)) ∧
    b.law.map (restrictField (win V hd.open_)) ≪ (gffLaw hWin u).map (restrictField (win V hd.open_)) :=
  IGBlueprint.PrintedIV.General.local_data_ac g S u b V hd

/-- The line exists and is unique, whatever `b` is used. -/
theorem lineUpTo_exists_unique {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ)
    (hd : NearData g S u b V) (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h g S)
    (hlaw : HasLawOn P h (gffLaw hWin u)) (x θ : ℝ) (hx : (x : ℂ) ∈ V) (hr : (b.word k x θ).ready) :
    (∃ X, LineUpTo k b x θ V hd.open_ P h X) ∧
    ∀ b' : Steps, NearData g S u b' V → ∀ X X', LineUpTo k b x θ V hd.open_ P h X →
      LineUpTo k b' x θ V hd.open_ P h X' → X =ᵐ[P] X' :=
  IGBlueprint.PrintedIV.General.lineUpTo_exists_unique P k hk g S u b V hd h hh hlaw x θ hx hr

/-- Lines seen up to the exit from a smaller and from a larger set are stops of one path. -/
theorem lineUpTo_mono {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b b' : Steps) (V V' : Set ℂ)
    (hd : NearData g S u b V) (hd' : NearData g S u b' V') (hVV : V ⊆ V')
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h g S)
    (hlaw : HasLawOn P h (gffLaw hWin u)) (x θ : ℝ) (hx : (x : ℂ) ∈ V) (hr : (b.word k x θ).ready)
    (X X' : Ω → Curve) (hX : LineUpTo k b x θ V hd.open_ P h X)
    (hX' : LineUpTo k b' x θ V' hd'.open_ P h X') :
    ∀ᵐ ω ∂P, ∃ (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞), X ω = upTo V η ζ ∧ X' ω = upTo V' η ζ :=
  IGBlueprint.PrintedIV.General.lineUpTo_mono P k hk g S u b b' V V' hd hd' hVV h hh hlaw x θ hx hr X X' hX hX'

/-- **Theorem 1.7 for such data**: two lines from the boundary, at contacts in `V`. -/
theorem interaction_general {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ)
    (hd : NearData g S u b V) (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h g S)
    (hlaw : HasLawOn P h (gffLaw hWin u)) (x₁ x₂ θ₁ θ₂ : ℝ) (hx₁ : (x₁ : ℂ) ∈ V) (hx₂ : (x₂ : ℂ) ∈ V)
    (hr₁ : (b.word k x₁ θ₁).ready) (hr₂ : (b.word k x₂ θ₂).ready) (X Y : Ω → Curve)
    (hX : LineUpTo k b x₁ θ₁ V hd.open_ P h X) (hY : LineUpTo k b x₂ θ₂ V hd.open_ P h Y) :
    ∀ᵐ ω ∂P,
      let A := boundaryPassage k θ₁ (X ω)
      let B := boundaryPassage k θ₂ (Y ω)
      (∀ T s t, A.firstAt B T s t → A.pos s ∈ H ∩ V → A.rule B k s t) ∧
      (∀ s t, A.freshAt B s t → A.pos s ∈ H ∩ V → Meets k A B s t) :=
  IGBlueprint.PrintedIV.General.interaction_general P k hk g S u b V hd h hh hlaw x₁ x₂ θ₁ θ₂ hx₁ hx₂ hr₁ hr₂ X Y hX
    hY

/-- **A linear change of time.**  The contacts and the rules for initial parts are those of the whole lines. -/
theorem rules_initialPart (k : ℝ) (a a' b b' : Passage) (c d : ℝ) (ha : InitialPart a a' c)
    (hb : InitialPart b b' d) (harc : ∀ s ∈ a'.I, a'.localArc s) (hbrc : ∀ t ∈ b'.I, b'.localArc t) :
    (∀ T s t, a.firstAt b T s t → a'.firstAt b' (c * T) (c * s) (d * t)) ∧
    (∀ s ∈ a.I, ∀ t ∈ b.I, (a.freshAt b s t ↔ a'.freshAt b' (c * s) (d * t))) ∧
    (∀ s ∈ a.I, ∀ t ∈ b.I, a'.rule b' k (c * s) (d * t) → a.rule b k s t) ∧
    (∀ s ∈ a.I, ∀ t ∈ b.I, Meets k a' b' (c * s) (d * t) → Meets k a b s t) :=
  IGBlueprint.PrintedIV.General.rules_initialPart k a a' b b' c d ha hb harc hbrc

/-- **The law of Theorem 1.8 for such data.**  `R` is what is recorded of the lines stopped in `V` and `K` the
set they cover.  A Gaussian conditional law off `K` for the data `b` gives one for the data `g`, with the mean
corrected. -/
theorem conditional_law_general {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ) (hd : NearData g S u b V)
    (h : Ω → HField) (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw hWin u))
    {Z : Type} [MeasurableSpace Z] (R : Fld (win V hd.open_) → Z) (hR : Measurable R)
    (K : Z → Set ℂ) (hK : ∀ r, IsClosed (K r)) (hKV : ∀ r, K r ⊆ closure V) (M : Z → ℂ → ℝ)
    (κ : Kernel Z HField) [IsMarkovKernel κ]
    (hκ : b.law.map (fun y => (R (restrictField (win V hd.open_) y), y)) =
      (b.law.map (fun y => R (restrictField (win V hd.open_) y))) ⊗ₘ κ)
    (hG : ∀ᵐ r ∂(b.law.map (fun y => R (restrictField (win V hd.open_) y))),
      (∀ z ∈ K r ∩ H, ∃ C ⊆ K r, z ∈ C ∧ IsConnected C ∧ C.Nontrivial) ∧
      LocallyIntegrableOn (M r) (H \ K r) ∧
      (κ r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
        gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (M r)) :
    ∃ (κ' : Kernel Z HField) (w : Z → ℂ → ℝ), IsMarkovKernel κ' ∧
      P.map (fun ω => (R (restrictField (win V hd.open_) (h ω)), h ω)) =
        (P.map (fun ω => R (restrictField (win V hd.open_) (h ω)))) ⊗ₘ κ' ∧
      ∀ᵐ r ∂(P.map (fun ω => R (restrictField (win V hd.open_) (h ω)))),
        IsCorrection g S b (K r) (w r) ∧
        (κ' r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
          gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (fun z => M r z + w r z) :=
  IGBlueprint.PrintedIV.General.conditional_law_general P g S u b V hd h hm hlaw R hR K hK hKV M κ hκ hG

end IGBlueprint.PrintedIV.General.Root

