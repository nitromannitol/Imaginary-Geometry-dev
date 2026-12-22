import IGBlueprint.Lib.N27_4_CutRestart
import IGBlueprint.Lib.N27_4_PocketLaw
import IGBlueprint.Lib.N5_3PairedDilation

/-!
# Node 27.4: the rescaled stage after a cut, and null events in the pocket

* `ae_notMem_of_fibers`: an event is null when it is null in almost every fiber of a conditional law.
* `ae_cut_stage`: under the paired law with the force point at distance `ℓ`, the field dilated by `ℓ⁻¹`
  has a stage with the force point at distance one, and its path is the dilated curve.
* `ae_not_of_cut`: the fiber lemma for a fixed cut of the branch in a pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.Sec7.Dilation InteractingSLE.Sec7.Lemma725RefFull

theorem ae_notMem_of_fibers {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P A G K)
    {back : Y → Ω} (hb : Measurable back) (hbG : ∀ ω, back (G ω) = ω) {N : Set Ω}
    (hN : NullMeasurableSet N P) (hfib : ∀ᵐ c ∂P.map A, ∀ᵐ y ∂K c, back y ∉ N) :
    ∀ᵐ ω ∂P, ω ∉ N := by
  let N' := toMeasurable P N
  have hN' : MeasurableSet N' := measurableSet_toMeasurable P N
  have hNN : ∀ᵐ ω ∂P, ω ∈ N' ↔ ω ∈ N := hN.toMeasurable_ae_eq.mono fun ω hω => iff_of_eq hω
  have h1 : ∀ᵐ c ∂P.map A, ∀ᵐ y ∂K c, back y ∈ N' ↔ back y ∈ N :=
    ae_ae_of_given h (Q := fun y => back y ∈ N' ↔ back y ∈ N)
      (hNN.mono fun ω hω => by rw [hbG]; exact hω)
  have h2 : ∀ᵐ ω ∂P, (A ω, G ω) ∈ {z : X × Y | back z.2 ∉ N'} := by
    refine N1_1.ae_of_given h ((hb.comp measurable_snd) hN').compl ?_
    filter_upwards [h1, hfib] with c hc hf
    filter_upwards [hc, hf] with y e1 e2 e3
    exact e2 (e1.1 e3)
  filter_upwards [h2, hNN] with ω e1 e2 e3
  refine e1 ?_
  change back (G ω) ∈ N'
  rw [hbG]
  exact e2.2 e3

/-- The field seen from distance `ℓ`. -/
def cutField (ℓ : ℝ) (h : HField) : HField :=
  if hℓ : 0 < ℓ then dilField (inv_pos.2 hℓ) h else h

/-- The stage of the rescaled field, with the force point at distance one. -/
def cutStageOf (k : ℝ) (s : Side) (b ℓ : ℝ) (h : HField) : Stage :=
  N62_4.uniformStageGraph ((k, Word.one s s.sign b), cutField ℓ h)

theorem measurable_cutField (ℓ : ℝ) : Measurable (cutField ℓ) := by
  by_cases hℓ : 0 < ℓ
  · have h1 : cutField ℓ = dilField (inv_pos.2 hℓ) := funext fun h => dif_pos hℓ
    rw [h1]
    exact measurable_dilField _
  · have h1 : cutField ℓ = id := funext fun h => dif_neg hℓ
    rw [h1]
    exact measurable_id

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem wdil_one (s : Side) (b : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    N61_1.wdil ℓ⁻¹ (Word.one s (s.sign * ℓ) b) = Word.one s s.sign b := by
  have h1 : ℓ⁻¹ * (s.sign * ℓ) = s.sign := by field_simp
  cases s
  · simpa [N61_1.wdil, Word.one, Side.select] using h1
  · simpa [N61_1.wdil, Word.one, Side.select] using h1

theorem paired_dilation_one {k : ℝ} (hk : 0 < k) (s : Side) (b : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (paired k (Word.one s (s.sign * ℓ) b)).map
        (fun x => (x.1.map (dilation ℓ⁻¹), cutField ℓ x.2)) = paired k (Word.one s s.sign b) := by
  have hw : (Word.one s (s.sign * ℓ) b).ordered := by
    rw [word_one_ordered_iff, ← mul_assoc, sign_sq, one_mul]
    exact hℓ.le
  have hf : (fun x : Curve × HField => (x.1.map (dilation ℓ⁻¹), cutField ℓ x.2)) =
      fun x => (x.1.map (dilation ℓ⁻¹), dilField (inv_pos.2 hℓ) x.2) :=
    funext fun x => Prod.ext rfl (dif_pos hℓ)
  rw [hf, ← wdil_one s b hℓ]
  let c : ℝ≥0 := ⟨ℓ ^ 2, sq_nonneg ℓ⟩
  have hc : c ≠ 0 := fun h => (pow_pos hℓ 2).ne' (congrArg NNReal.toReal h)
  have hcl : √(c : ℝ) = ℓ := Real.sqrt_sq hℓ.le
  have h1 := N5_3.paired_dilation hk hw hc
  have key : ∀ (a : ℝ) (ha : 0 < a), a = ℓ →
      (paired k (Word.one s (s.sign * ℓ) b)).map
          (fun x => (x.1.map (dilation a⁻¹), dilField (inv_pos.2 ha) x.2)) =
        paired k (N61_1.wdil a⁻¹ (Word.one s (s.sign * ℓ) b)) →
      (paired k (Word.one s (s.sign * ℓ) b)).map
          (fun x => (x.1.map (dilation ℓ⁻¹), dilField (inv_pos.2 hℓ) x.2)) =
        paired k (N61_1.wdil ℓ⁻¹ (Word.one s (s.sign * ℓ) b)) := by
    intro a ha hal h
    subst hal
    exact h
  exact key _ (by rw [hcl]; exact hℓ) hcl h1

/-- An almost sure property of the coupled law with the force point at distance one holds for the
rescaled experiment, and the stage has the rescaled path. -/
theorem ae_cut_stage {k : ℝ} (hk : 0 < k) (s : Side) (b : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Q : Stage × HField → Prop} (hQ : ∀ᵐ p ∂coupled k (Word.one s s.sign b), Q p) :
    ∀ᵐ z ∂paired k (Word.one s (s.sign * ℓ) b),
      Q (cutStageOf k s b ℓ z.2, cutField ℓ z.2) ∧
        (cutStageOf k s b ℓ z.2).path = z.1.map (dilation ℓ⁻¹) := by
  have hw : (Word.one s s.sign b).ordered := by
    rw [word_one_ordered_iff, sign_sq]
    exact zero_le_one
  have hm : Measurable fun x : Curve × HField => (x.1.map (dilation ℓ⁻¹), cutField ℓ x.2) :=
    (N17_2Chart.continuous_mapCurve
      (N61_1.continuous_dilation (inv_pos.2 hℓ).ne')).measurable.prodMap (measurable_cutField ℓ)
  have hpath : PathOf k (Word.one s s.sign b) (paired k (Word.one s (s.sign * ℓ) b))
      (fun z => cutField ℓ z.2) (fun z => z.1.map (dilation ℓ⁻¹)) :=
    ⟨hm.aemeasurable, paired_dilation_one hk s b hℓ⟩
  obtain ⟨hlaw, hp⟩ := uniformStage_of_pathOf hk hw hpath
  have h1 : ∀ᵐ z ∂paired k (Word.one s (s.sign * ℓ) b),
      Q (cutStageOf k s b ℓ z.2, cutField ℓ z.2) := by
    refine ae_of_ae_map (f := fun z : Curve × HField =>
      (cutStageOf k s b ℓ z.2, cutField ℓ z.2)) (p := Q) hlaw.1 ?_
    have h2 : (paired k (Word.one s (s.sign * ℓ) b)).map (fun z : Curve × HField =>
        (cutStageOf k s b ℓ z.2, cutField ℓ z.2)) = coupled k (Word.one s s.sign b) := hlaw.2
    rw [h2]
    exact hQ
  exact h1.and hp

/-- The stage and the field in the pocket. -/
def pocketPair (k b : ℝ) (s : Side) (p : Pocket) (y : Curve × HField) : Stage × HField :=
  (pocketStage k b s p y.2, p.inPocket k y.2)

/-- The fiber lemma for the branch in a pocket and a fixed cut time. -/
theorem ae_not_of_cut {k b : ℝ} (hk : 0 < k) {s : Side} {p : Pocket} {μ : Measure (Curve × HField)}
    [IsProbabilityMeasure μ]
    (hQ : HasLawOn μ (pocketPair k b s p) (coupled k (Word.one s.opp 0 b))) {r : ℝ≥0} (hr : 0 < r)
    (hlife : ∀ᵐ q ∂coupled k (Word.one s.opp 0 b), (r : ℝ≥0∞) < q.1.life)
    {N : Set (Curve × HField)} (hN : NullMeasurableSet N μ) {Γ : Curve × ℝ → Prop}
    (hbad : ∀ x, Γ x → ∃ Bad : Set (Curve × HField),
      paired k (Word.one s.opp x.2 b) Bad = 0 ∧
        ∀ y ∈ N, cutPast s.opp b r (pocketPair k b s p y) = x →
          cutFuture k r (pocketPair k b s p y) ∈ Bad) :
    ∀ᵐ y ∂μ, y ∈ N → ¬Γ (cutPast s.opp b r (pocketPair k b s p y)) := by
  have h1 := given_cut hk s.opp b hr hlife
  rw [← hQ.2] at h1
  have h2 := (given_map_iff hQ.1 h1.1 h1.2.1).1 h1
  exact ae_not_of_given h2 (g := id) measurable_id Function.injective_id hN hbad

end IGBlueprint.Lib.N27_4
