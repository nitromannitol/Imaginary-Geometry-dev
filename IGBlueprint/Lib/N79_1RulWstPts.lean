import IGBlueprint.Lib.N79_1RulWllTop

/-!
# Step 1b of 79.1: the repaired parts `StopRun` and `PastRun`

`N79_1RulWll.upTo X c` cuts the curve of `X` at the place `c / (1 + c)` of its own clock. This is not the time `c` of the half path. So `StopStep`
speaks also of a piece of the path after the time `c`, on which `Past` says nothing, and it is false.

* `runTo X c`: the path up to the time `c`.
* `StopRun`: `StopStep` with `runTo`.
* `PastRun`: `PastStep` with `runTo` for the new path `X'`, `c'`. The old track `X`, `c` keeps its reading, so `TrackStep` is not changed.
* `agreeStep_of_run`: these two and `TrackStep` give `AgreeStep`, so also `WallStep` and `EnterPinch`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N29_8Fin (hcurve)

attribute [local instance] N22_1Fin.fldStd

/-- The curve of a half path up to the time `c`. -/
def runTo (X : HalfPath) (c : ℝ≥0∞) : Curve :=
  if c = ⊤ then hcurve X else Curve.ofFun fun u => pt (X.η (c.toReal * u).toNNReal)

/-- The first time at which the path is in `F`, and `∞` if it never comes there. -/
def firstAt (F : Set ℂ) (X : HalfPath) : ℝ≥0∞ := sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | X.η t ∈ F})

/-- **The driving values are the tips.** The value `W i` is the driving function of the path at the time `τ i`. (For an injective path a driving
function exists, `n29_3`.) -/
def Tipped {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (W : ℕ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → ∀ d : ℝ≥0 → ℝ, (X ω).driven d → W i ω = d (τ i ω)

/-- **Part 1, repaired: a stopped path is a piece of the graph.** The stop `c` is `0` (no path comes) or the first visit of a fixed closed set, so it
is a function of the own past of the path. -/
def StopRun : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (q : ℝ) (w : Word)
  (f : Ω → HField) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (c : Ω → ℝ≥0∞) (W : ℕ → Ω → ℝ),
  flowing q → w.ready → HasLawOn P f (w.field q) → (∀ ω, (X ω).valid ∧ Function.Injective (X ω).η) → Past P 𝒢 B τ X c q w f W →
    Tipped P B τ X W → (∃ F : Set ℂ, IsClosed F ∧ ∀ᵐ ω ∂P, c ω = 0 ∨ c ω = firstAt F (X ω)) →
    (∀ᵐ ω ∂P, 0 < c ω → ∀ (s : Side) (r : ℝ), 0 ≤ r → realPt (s.sign * r) ∈ (runTo (X ω) (c ω)).trace → -2 < w.cum s r) →
    ∀ᵐ ω ∂P, 0 < c ω → ∃ u ∈ Ioc (0 : ℝ) 1, (c ω = ⊤ → u = 1) ∧ runTo (X ω) (c ω) = (graphPath q w (f ω)).part 0 u

/-- **Part 3, repaired: the conditional law.** -/
def PastRun : Prop := InDisk fun p I second D w f n Q => ∀ (X : Fld I.window → HalfPath) (c : Fld I.window → ℝ≥0∞),
  (∀ h, (X h).valid ∧ Function.Injective (X h).η) → (∀ᵐ h ∂Q, Tracks p I second D n h (X h) (c h)) →
    ∃ (X' : Fld I.window → HalfPath) (c' : Fld I.window → ℝ≥0∞) (𝒢 : ℕ → MeasurableSpace (Fld I.window)) (B : ℕ → Set (Fld I.window))
      (τ : ℕ → Fld I.window → ℝ≥0) (W : ℕ → Fld I.window → ℝ),
      (∀ h, (X' h).valid ∧ Function.Injective (X' h).η) ∧
      (∀ᵐ h ∂Q, (c h = ⊤ ↔ c' h = ⊤) ∧ (c h = 0 ↔ c' h = 0) ∧ runTo (X' h) (c' h) = upTo (X h) (c h)) ∧ Past Q 𝒢 B τ X' c' p.q w f W ∧
        Tipped Q B τ X' W ∧ ∃ F : Set ℂ, IsClosed F ∧ ∀ᵐ h ∂Q, c' h = 0 ∨ c' h = firstAt F (X' h)

/-- **Agreement in each disk, from the repaired parts.** -/
theorem agreeStep_of_run (hS : StopRun) (hT : TrackStep) (hP : PastRun) : AgreeStep := by
  intro p hp hL I hI hs hm second K hK
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin' : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have t1 := push (T := fun A => ∀ᵐ h ∂K A, Lines p I second h) hK.1
    (N8_1Fin.given_ae hK (p := fun z => Lines p I second z.2) (lines_ae hL hI hs second))
  filter_upwards [t1, hT p hp hL I hI hs hm second K hK, hP p hp hL I hI hs hm second K hK] with A a1 a2 a3 D hD a w g1 g2 g3
  have hQ : IsProbabilityMeasure (K A) := by
    have h1 : IsProbabilityMeasure ((K A).map (readDisk p I second D a)) := by
      rw [g3.2]; exact N7_1F.isProb_word p.q w
    exact Measure.isProbabilityMeasure_of_map g3.1
  have hdm : D.marked := (hD.elim (fun h => h.1) fun h => h.1).2.1
  have key : ∀ᵐ h ∂K A, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ (X : HalfPath) (c : ℝ≥0∞), Tracks p I second D n h X c ∧
      (0 < c → ∃ u ∈ Ioc (0 : ℝ) 1, (c = ⊤ → u = 1) ∧ upTo X c = (graphPath p.q w (readDisk p I second D a h)).part 0 u) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1 / ((n : ℝ) + 1) < I.modulus
    · obtain ⟨X, c, h1, h2⟩ := a2 D hD a w g1 g2 g3 n hn
      obtain ⟨X', c', 𝒢, B, τ, W, k1, k2, k3, k5, k4⟩ := a3 D hD a w g1 g2 g3 n hn X c h1 h2
      have safe : ∀ᵐ h ∂K A, 0 < c' h → ∀ (s : Side) (r : ℝ), 0 ≤ r → realPt (s.sign * r) ∈ (runTo (X' h) (c' h)).trace → -2 < w.cum s r := by
        filter_upwards [h2, k2] with h b1 ⟨_, b2, b3⟩ hc s r hr hr'
        rw [b3] at hr'
        exact safe_of_tracks hp hI hD g2 (h1 h).1 b1 (pos_iff_ne_zero.2 fun h0 => hc.ne' (b2.1 h0)) s hr hr'
      filter_upwards [h2, k2, hS (K A) p.q w _ 𝒢 B τ X' c' W hp.1 g2.1 g3 k1 k3 k5 k4 safe] with h b1 ⟨b2, b3, b4⟩ b5 _
      refine ⟨X h, c h, b1, fun hc => ?_⟩
      obtain ⟨u, hu, e1, e2⟩ := b5 (pos_iff_ne_zero.2 fun h0 => hc.ne' (b3.2 h0))
      exact ⟨u, hu, fun h0 => e1 (b2.1 h0), by rw [← b4]; exact e2⟩
    · exact .of_forall fun h h' => absurd h' hn
  filter_upwards [a1, key, chord_facts hp hD g2 g3] with h b1 b2 b3 L hL1 hL2 hL3
  refine ⟨?_, b3.2.1, agree_field hI hdm b3.1 b1.1 b1.2 b2 hL1 hL2 hL3⟩
  have hf : D.first L ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem L {D.enter}
  have hlt : D.first L < 1 := lt_of_le_of_ne hf.2 fun h7 => hL3 (by
    have h8 := (N17_2Step.firstTime_spec hL2).2
    rw [← h8]; show L.run 1 = L.run (D.first L); rw [h7])
  exact N4_5B.simple_part hL1.1 hf.1 hlt le_rfl

/-- **`WallStep` from the repaired parts.** -/
theorem wallStep_of_run (hS : StopRun) (hT : TrackStep) (hP : PastRun) : WallStep := wallStep_of_agree (agreeStep_of_run hS hT hP)

/-- **`EnterPinch` from the repaired parts.** -/
theorem enterPinch_of_run (hS : StopRun) (hT : TrackStep) (hP : PastRun) : EnterPinch := enterPinch_of_agree (agreeStep_of_run hS hT hP)

/-- **`MoveStep` with the repaired parts put in.** -/
theorem moveStep_of_run (hHold : HoldStep) (hS : StopRun) (hT : TrackStep) (hP : PastRun) (hStay : StayStep) (hPass : PassStep) : MoveStep :=
  let h := agreeStep_of_run hS hT hP
  moveStep_of hHold (enterStep_of_agree h) (innerStep_of_agree h) (wallStep_of_agree h) (bankStep_of_agree h) hStay hPass

end IGBlueprint.Lib.N79_1RulWst
