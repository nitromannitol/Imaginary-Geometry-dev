import IGBlueprint.Lib.N78_MsmMea
import IGBlueprint.Lib.N78_MofExp
import IGBlueprint.Lib.N78_MofInt

/-!
# Node 78.1, `success_merged`: the ray of the pocket and the field

`pocket_law`: the law of `pocketRay` is the law of the ray of the side of the experiment. `land_eval`: the event of the two rays, with the landing of the first, as an
event of the first ray and of the second curve. `pair_le`: under a law of two fields for which the first ray and the second line are independent, this event is part of the
event that the seed line has merged.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mof
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N64_3Fin (Good ae_good)

attribute [-instance] curveTopology
attribute [local irreducible] seedCurve graphPath Ray.limitPath Curve.through

/-- The point over `z` has height one. -/
theorem seed_one {X : Curve} {z : ℂ} (h : ∃ 𝔭, pocketAt X z 𝔭) : (pocketSeed X z).im = 1 := by
  have h1 : pocketAt X z (pocketOf X z) := Classical.epsilon_spec h
  obtain ⟨h2, u, hu, h3, h4⟩ := h1
  obtain ⟨-, h5, h6⟩ := N78_Mpk.at_spec h
  have hU := h2.2.2.2.2.1.1.1.1
  have hf := h2.2.2.2.2.1.1.1.2
  have e : ∀ v ∈ H, (pocketOf X z).chart (pt v) = pt (localCoord (pocketOf X z).chart v) := fun v hv => by
    have h7 : (pocketOf X z).chart (pt v) ∈ onSphere (pocketOf X z).dom := hU.2.2.1.mapsTo ⟨v, hv, rfl⟩
    obtain ⟨x, -, hx⟩ := h7
    show _ = pt (value ((pocketOf X z).chart (pt v)))
    rw [← hx]; rfl
  have h8 : pt u = pt (pocketSeed X z) := hU.2.2.1.injOn ⟨u, hu, rfl⟩ ⟨_, h5, rfl⟩ (by rw [e u hu, e _ h5, h4, h6])
  rw [← OnePoint.coe_injective h8, h3]

/-- **The law of the ray of the pocket.** -/
theorem pocket_law {p : PairParameters} (hp : p.good) {j n : Bool} {X : Curve} {z : ℂ} (hc : (pocketOf X z).ofChord X)
    (hu : pocketSeed X z ∈ H) (hs : (pocketOf X z).side = if n then Side.right else Side.left) :
    (pst hc (movingWord p j) p.q).law.map (halfRay p.q 0 (pst hc (movingWord p j) p.q) (pocketSeed X z)) =
      sideRayLaw p (flag j n) (!j) (pocketSeed X z) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hb := pst_valid hc (movingWord p j) p.q
  have hv := N43_2Fin.version (θ := 0) hk hb hu
  have hl := N78_Mpk.half_law hv
  have hm := pocketMeanStep p hp j n X (pocketOf X z) hc hs
  unfold sideRayLaw
  rw [N43_3Fin.maximal_congr (m' := fun v => (pst hc (movingWord p j) p.q).mean (v + pocketSeed X z) + 0 * (Seed.flow p.q 0 0).σ) fun v hv => ?_]
  · rw [← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1]
    rfl
  · show _ = _
    rw [← N78_Mpk.pocketMean_eq hc, hm _ (N25_1Fin.mem_around.1 hv), zero_mul, add_zero]
    rfl

/-- The event of the first ray and of the second curve. -/
def Lde (u : ℂ) (pos : Bool) (f : Ray → Curve) (l₁ l₂ : Lens) (B : Set (Curve × Curve × Curve × Curve)) (X X' : Curve) : Set (Ray × Curve) :=
  {y | LandsGapZero u pos y.1 ∧ (f y.1, y.2) ∈ Evt l₁ l₂ B X X'}

/-- The event is null measurable, and has the mass of the experiment. -/
theorem land_eval {l₁ l₂ : Lens} (hl₁ : ContinuousOn l₁.chart (closure half)) (hl₂ : ContinuousOn l₂.chart (closure half))
    {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B) {X X' : Curve} {L₁ L₂ : Measure Ray} [IsProbabilityMeasure L₁]
    [IsProbabilityMeasure L₂] {f₁ f₂ g₁ g₂ : Ray → Curve} (m₁ : AEMeasurable f₁ L₁) (m₂ : AEMeasurable f₂ L₂)
    (h₁ : ∀ᵐ γ ∂L₁, (f₁ γ).trace ⊆ closure half ∧ (f₁ γ).map (atInfinity l₁.project) = g₁ γ)
    (h₂ : ∀ᵐ γ ∂L₂, (f₂ γ).trace ⊆ closure half ∧ (f₂ γ).map (atInfinity l₂.project) = g₂ γ) {u : ℂ} {pos : Bool}
    (hu : NullMeasurableSet {γ | LandsGapZero u pos γ} L₁) :
    NullMeasurableSet (Lde u pos f₁ l₁ l₂ B X X') (L₁.prod (L₂.map f₂)) ∧
    (L₁.prod L₂) {γ | LandsGapZero u pos γ.1 ∧ (X, g₁ γ.1, g₂ γ.2, X') ∈ B} = (L₁.prod (L₂.map f₂)) (Lde u pos f₁ l₁ l₂ B X X') := by
  have q₁ : ∀ {q : Ray → Prop}, (∀ᵐ γ ∂L₁, q γ) → ∀ᵐ x ∂L₁.prod L₂, q x.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  have q₂ : ∀ {q : Ray → Prop}, (∀ᵐ γ ∂L₂, q γ) → ∀ᵐ x ∂L₁.prod L₂, q x.2 := fun h => Measure.quasiMeasurePreserving_snd.ae h
  set k₂ := m₂.mk f₂ with hk₂
  have c₂ : Measurable k₂ := m₂.measurable_mk
  have e₂ : ∀ᵐ γ ∂L₂, f₂ γ = k₂ γ := m₂.ae_eq_mk
  have hK : Measurable (Prod.map (id : Ray → Ray) k₂) := measurable_id.prodMap c₂
  have : IsProbabilityMeasure (L₂.map k₂) := (Measure.isProbabilityMeasure_map_iff c₂.aemeasurable).2 inferInstance
  have hP : L₁.prod (L₂.map f₂) = (L₁.prod L₂).map (Prod.map id k₂) := by
    rw [Measure.map_congr e₂]
    conv_lhs => rw [← Measure.map_id (μ := L₁)]
    exact Measure.map_prod_map _ _ measurable_id c₂
  have hC := (N17_2Chart.isClosed_traceIn (isClosed_closure (s := half))).measurableSet
  have hE : NullMeasurableSet (Lde u pos f₁ l₁ l₂ B X X') (L₁.prod (L₂.map f₂)) := by
    rw [Measure.map_congr e₂]
    have t₂ : ∀ᵐ y ∂L₂.map k₂, y.trace ⊆ closure half := by
      refine (ae_map_iff c₂.aemeasurable hC).2 ?_
      filter_upwards [h₂, e₂] with γ a b using b ▸ a.1
    have b1 := aem_map (μ := L₁.prod (L₂.map k₂)) (c := fun y => f₁ y.1) hl₁ (m₁.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      (Measure.quasiMeasurePreserving_fst.ae (h₁.mono fun γ h => h.1))
    have b2 := aem_map (μ := L₁.prod (L₂.map k₂)) (c := Prod.snd) hl₂ measurable_snd.aemeasurable (Measure.quasiMeasurePreserving_snd.ae t₂)
    exact (hu.preimage Measure.quasiMeasurePreserving_fst).inter
      (((aemeasurable_const (b := X)).prodMk (b1.prodMk (b2.prodMk (aemeasurable_const (b := X'))))).nullMeasurable hB)
  refine ⟨hE, ?_⟩
  rw [hP] at hE ⊢
  rw [Measure.map_apply₀ hK.aemeasurable hE]
  refine measure_congr ?_
  filter_upwards [q₁ h₁, q₂ h₂, q₂ e₂] with γ a₁ a₂ b₂
  refine propext (and_congr_right fun _ => ?_)
  show (X, g₁ γ.1, g₂ γ.2, X') ∈ B ↔ (X, (f₁ γ.1).map (atInfinity l₁.project), (k₂ γ.2).map (atInfinity l₂.project), X') ∈ B
  rw [← a₁.2, ← a₂.2, b₂]

/-- The event of the merged fields. -/
def Mrg2 (k : ℝ) (w : Word) (θ₂ : ℝ) (z₁ z₂ : ℂ) (n : Bool) (l₁ l₂ : Lens) (B : Set (Curve × Curve × Curve × Curve)) : Set (HField × HField) :=
  {h | Merged (graphPath k w h.1) (seedCurve k w z₁ 0 h.1)} ∩ Fld2 k w 0 θ₂ z₁ z₂ n l₁ l₂ B

/-- **The landings with gap zero are among the merged fields.** -/
theorem pair_le {k θ₂ : ℝ} {w : Word} {z₁ z₂ : ℂ} {n : Bool} {l₁ l₂ : Lens} {B : Set (Curve × Curve × Curve × Curve)}
    {M : Measure (HField × HField)} {c c' : Curve} {u : ℂ} {pos : Bool} {f : Ray → Curve} {Q : Measure (Ray × Curve)}
    (g1 : ∀ᵐ h ∂M, graphPath k w h.1 = c) (g2 : ∀ᵐ h ∂M, graphPath k w h.2 = c') (o1 : onRight c z₁ ↔ n = true) (o2 : onRight c' z₂ ↔ (!n) = true)
    {Z : HField × HField → Ray × Curve} (hZ : Measurable Z) (hQ : M.map Z = Q) (hE : NullMeasurableSet (Lde u pos f l₁ l₂ B c c') Q)
    (hZe : ∀ᵐ h ∂M, f (Z h).1 = stp k w 0 z₁ h.1 ∧ (Z h).2 = stp k w θ₂ z₂ h.2)
    (hm : ∀ᵐ h ∂M, LandsGapZero u pos (Z h).1 → Merged c (seedCurve k w z₁ 0 h.1)) :
    Q (Lde u pos f l₁ l₂ B c c') ≤ M (Mrg2 k w θ₂ z₁ z₂ n l₁ l₂ B) := by
  rw [← hQ] at hE ⊢
  rw [Measure.map_apply₀ hZ.aemeasurable hE]
  refine measure_mono_ae ?_
  filter_upwards [g1, g2, hZe, hm] with h a1 a2 a3 a4 hh
  obtain ⟨b1, b2⟩ := hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Merged (graphPath k w h.1) _
    rw [a1]; exact a4 b1
  · rw [a1]; exact o1
  · rw [a2]; exact o2
  · have b3 : (c, (f (Z h).1).map (atInfinity l₁.project), (Z h).2.map (atInfinity l₂.project), c') ∈ B := b2
    rw [a3.1, a3.2] at b3
    rw [a1, a2]
    exact b3

end IGBlueprint.Lib.N78_Msm
