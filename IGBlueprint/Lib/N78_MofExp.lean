import IGBlueprint.Lib.N78_MofRay
import IGBlueprint.Lib.N78_MofPsi
import IGBlueprint.Lib.N78_MscTop
import IGBlueprint.Lib.N78_Mlp

/-!
# Node 78.1, `OneField`: the experiment as the integrand over the chords

`rays_eval`: the event of the two rays of the experiment in the pockets. `exp_eval`: for almost every pair `expLines` is `Psi` of the two
traversals.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.E3.Msc (sd)

attribute [-instance] curveTopology

/-- Two independent rays, moved by two maps. -/
theorem rays_eval {l₁ l₂ : Lens} (hl₁ : ContinuousOn l₁.chart (closure half)) (hl₂ : ContinuousOn l₂.chart (closure half))
    {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B) {X X' : Curve} {L₁ L₂ : Measure Ray} [IsProbabilityMeasure L₁]
    [IsProbabilityMeasure L₂] {f₁ f₂ g₁ g₂ : Ray → Curve} (m₁ : AEMeasurable f₁ L₁) (m₂ : AEMeasurable f₂ L₂)
    (h₁ : ∀ᵐ γ ∂L₁, (f₁ γ).trace ⊆ closure half ∧ (f₁ γ).map (atInfinity l₁.project) = g₁ γ)
    (h₂ : ∀ᵐ γ ∂L₂, (f₂ γ).trace ⊆ closure half ∧ (f₂ γ).map (atInfinity l₂.project) = g₂ γ) :
    (L₁.prod L₂) {γ | (X, g₁ γ.1, g₂ γ.2, X') ∈ B} = ((L₁.map f₁).prod (L₂.map f₂)) (Evt l₁ l₂ B X X') := by
  have q₁ : ∀ {q : Ray → Prop}, (∀ᵐ γ ∂L₁, q γ) → ∀ᵐ x ∂L₁.prod L₂, q x.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  have q₂ : ∀ {q : Ray → Prop}, (∀ᵐ γ ∂L₂, q γ) → ∀ᵐ x ∂L₁.prod L₂, q x.2 := fun h => Measure.quasiMeasurePreserving_snd.ae h
  set k₁ := m₁.mk f₁ with hk₁
  set k₂ := m₂.mk f₂ with hk₂
  have c₁ : Measurable k₁ := m₁.measurable_mk
  have c₂ : Measurable k₂ := m₂.measurable_mk
  have e₁ : ∀ᵐ γ ∂L₁, f₁ γ = k₁ γ := m₁.ae_eq_mk
  have e₂ : ∀ᵐ γ ∂L₂, f₂ γ = k₂ γ := m₂.ae_eq_mk
  have hK : Measurable (Prod.map k₁ k₂) := c₁.prodMap c₂
  have hP : (L₁.map f₁).prod (L₂.map f₂) = (L₁.prod L₂).map (Prod.map k₁ k₂) := by
    rw [Measure.map_congr e₁, Measure.map_congr e₂]
    exact Measure.map_prod_map _ _ c₁ c₂
  have hC := (N17_2Chart.isClosed_traceIn (isClosed_closure (s := half))).measurableSet
  have t₁ : ∀ᵐ y ∂(L₁.prod L₂).map (Prod.map k₁ k₂), y.1.trace ⊆ closure half := by
    refine (ae_map_iff hK.aemeasurable (measurable_fst hC)).2 (q₁ (q := fun γ => (k₁ γ).trace ⊆ closure half) ?_)
    filter_upwards [h₁, e₁] with γ a b using b ▸ a.1
  have t₂ : ∀ᵐ y ∂(L₁.prod L₂).map (Prod.map k₁ k₂), y.2.trace ⊆ closure half := by
    refine (ae_map_iff hK.aemeasurable (measurable_snd hC)).2 (q₂ (q := fun γ => (k₂ γ).trace ⊆ closure half) ?_)
    filter_upwards [h₂, e₂] with γ a b using b ▸ a.1
  have hE : NullMeasurableSet (Evt l₁ l₂ B X X') ((L₁.prod L₂).map (Prod.map k₁ k₂)) := by
    have b1 := aem_map (c := Prod.fst) hl₁ measurable_fst.aemeasurable t₁
    have b2 := aem_map (c := Prod.snd) hl₂ measurable_snd.aemeasurable t₂
    exact ((aemeasurable_const (b := X)).prodMk (b1.prodMk (b2.prodMk (aemeasurable_const (b := X'))))).nullMeasurable hB
  rw [hP, Measure.map_apply₀ hK.aemeasurable hE]
  refine measure_congr ?_
  filter_upwards [q₁ h₁, q₂ h₂, q₁ e₁, q₂ e₂] with γ a₁ a₂ b₁ b₂
  refine propext ?_
  show (X, g₁ γ.1, g₂ γ.2, X') ∈ B ↔ (X, (k₁ γ.1).map (atInfinity l₁.project), (k₂ γ.2).map (atInfinity l₂.project), X') ∈ B
  rw [← a₁.2, ← a₂.2, b₁, b₂]

/-- What is used of one traversal. -/
def Trv (p : PairParameters) (j near : Bool) (X : Curve) : Prop :=
  N5_3Fin.Good X ∧ (p.q * lam p.q ≤ gapOf p (flag j near) → Disjoint X.realTrace (sd near).ray)

theorem ae_trv {p : PairParameters} (hp : p.good) (j near : Bool) : ∀ᵐ X ∂chordal p.q (movingWord p j), Trv p j near X := by
  by_cases h : p.q * lam p.q ≤ gapOf p (flag j near)
  · filter_upwards [ae_chord hp j, ae_miss hp j near h] with X h1 h2 using ⟨h1, fun _ => h2⟩
  · filter_upwards [ae_chord hp j] with X h1 using ⟨h1, fun h' => absurd h' h⟩

/-- The clauses of `SideChartStep` for one side of one pair. -/
def Sde (near : Bool) (s : ℂ) (a b : Passage) : Prop :=
  let Ls := sidePair a b near
  let X := (gapLens a s).traversal b.packedLine
  let z := gapSeed a s
  ((∃ l, sideLensProp Ls.1 Ls.2 s l) ↔ Cnd near X z) ∧
    ((∃ l, sideLensProp Ls.1 Ls.2 s l) →
      sideSeed Ls.1 Ls.2 s = pocketSeed X z ∧ (pocketOf X z).side = (if near then Side.right else Side.left) ∧
      ∀ u ∈ closure H, (sideLens Ls.1 Ls.2 s).project u = (gapLens a s).project (localCoord (pocketOf X z).chart u))

/-- **The experiment for one pair.** -/
theorem exp_eval {p : PairParameters} (hp : p.good) {j n : Bool} {sm sh : ℂ} {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B)
    {x : DirectedPair} (h₁ : Sde n sm (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))))
    (h₂ : Sde (!n) sh (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))))
    (hl₁ : ContinuousOn (gapLens (heldLift (pr x j)) sm).chart (closure half)) (hl₂ : ContinuousOn (gapLens (heldLift (pr x j)) sh).chart (closure half))
    (t₁ : Trv p j n (lensPair j sm sh x).1) (t₂ : Trv p j (!n) (lensPair j sm sh x).2) :
    expLines p j n sm sh B x = Psi p.q (movingWord p j) 0 (turn p j (flag j (!n))) (gapSeed (heldLift (pr x j)) sm) (gapSeed (heldLift (pr x j)) sh) n
      (gapLens (heldLift (pr x j)) sm) (gapLens (heldLift (pr x j)) sh) B (lensPair j sm sh x) := by
  unfold expLines Psi
  dsimp only
  set a := heldLift (pr x j) with ha
  set b := relativeLift a (pr x (!j)) with hb
  have ex : lensPair j sm sh x = ((gapLens a sm).traversal b.packedLine, (gapLens a sh).traversal b.packedLine) := rfl
  rw [ex] at t₁ t₂ ⊢
  obtain ⟨i₁, r₁⟩ := h₁
  obtain ⟨i₂, r₂⟩ := h₂
  by_cases hC : (∃ l, sideLensProp (sidePair a b n).1 (sidePair a b n).2 sm l) ∧ (∃ l, sideLensProp (sidePair a b (!n)).1 (sidePair a b (!n)).2 sh l)
  · rw [ite_eq_left hC, ite_eq_left ⟨i₁.1 hC.1, i₂.1 hC.2⟩]
    obtain ⟨u₁, s₁, m₁⟩ := r₁ hC.1
    obtain ⟨u₂, s₂, m₂⟩ := r₂ hC.2
    obtain ⟨a1, a2, a3, a4⟩ := side_ray hp (j := j) (near := n) (c := !j) (θ := 0) (by rw [add_zero]) t₁.1 t₁.2 (i₁.1 hC.1).1 s₁ m₁
    obtain ⟨b1, b2, b3, b4⟩ := side_ray hp (j := j) (near := !n) (c := j) (θ := turn p j (flag j (!n))) (by unfold turn; ring) t₂.1 t₂.2 (i₂.1 hC.2).1 s₂ m₂
    rw [u₁, u₂, ← a3, ← b3]
    exact rays_eval hl₁ hl₂ hB a2 b2 a4 b4
  · rw [ite_eq_right hC, ite_eq_right fun h => hC ⟨i₁.2 h.1, i₂.2 h.2⟩]

end IGBlueprint.Lib.N78_Mof
