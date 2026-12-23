import IGBlueprint.Lib.N78_MofKer

/-!
# Node 78.1, `OneField`: the integrand over the chords, and the event of the field

`Psi`: the integrand which depends on the two chords. `Fld2`: the event of the two fields. `null_fld`: it is null measurable.
`fibre_eval`: its measure under the law of the fields given the chords is `Psi`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N64_3Fin (Good stem_closed)

attribute [-instance] curveTopology
attribute [local instance] CurveMeas.sph_borel

/-- The point `z` has a pocket, on the side `s`. -/
def Cnd (s : Bool) (X : Curve) (z : ℂ) : Prop := (∃ 𝔭, pocketAt X z 𝔭) ∧ (onRight X z ↔ s = true)

/-- The event of the two curves in the half plane, for given chords. -/
def Evt (l₁ l₂ : Lens) (B : Set (Curve × Curve × Curve × Curve)) (X X' : Curve) : Set (Curve × Curve) :=
  {y | (X, y.1.map (atInfinity l₁.project), y.2.map (atInfinity l₂.project), X') ∈ B}

/-- The integrand over the chords. -/
def Psi (k : ℝ) (w : Word) (θ₁ θ₂ : ℝ) (z₁ z₂ : ℂ) (n : Bool) (l₁ l₂ : Lens) (B : Set (Curve × Curve × Curve × Curve)) (x : Curve × Curve) : ℝ≥0∞ :=
  if Cnd n x.1 z₁ ∧ Cnd (!n) x.2 z₂ then
    ((pocketRayLaw k w θ₁ x.1 z₁).prod (pocketRayLaw k w θ₂ x.2 z₂)) (Evt l₁ l₂ B x.1 x.2) else 0

/-- The stopped seed line. -/
def stp (k : ℝ) (w : Word) (θ : ℝ) (z : ℂ) (h : HField) : Curve := (seedCurve k w z θ h).through (graphPath k w h).trace

/-- The event of the two fields. -/
def Fld2 (k : ℝ) (w : Word) (θ₁ θ₂ : ℝ) (z₁ z₂ : ℂ) (n : Bool) (l₁ l₂ : Lens) (B : Set (Curve × Curve × Curve × Curve)) : Set (HField × HField) :=
  {h | (onRight (graphPath k w h.1) z₁ ↔ n = true) ∧ (onRight (graphPath k w h.2) z₂ ↔ (!n) = true) ∧
    (graphPath k w h.1, (stp k w θ₁ z₁ h.1).map (atInfinity l₁.project), (stp k w θ₂ z₂ h.2).map (atInfinity l₂.project), graphPath k w h.2) ∈ B}

variable {k θ θ₁ θ₂ : ℝ} {w : Word} {z z₁ z₂ : ℂ} {n : Bool} {l l₁ l₂ : Lens} {B : Set (Curve × Curve × Curve × Curve)}

attribute [local irreducible] seedCurve graphPath Ray.limitPath Curve.through

theorem stp_closed (hz : z ∈ H) {h : HField} (hG : Good k θ (N7_1H.stepsOf k w) z h) : (stp k w θ z h).trace ⊆ closure half := by
  have h1 := stem_closed hz hG
  rw [← N78_Mpk.seedCurve_eq hz] at h1
  exact (N4_1.trace_through_subset _ _).trans ((image_mono (Icc_subset_Icc_right (N4_1.firstTime_mem _ _).2)).trans h1)

theorem aem_stp (hk : flowing k) (hG : Measurable (graphPath k w)) (hz : z ∈ H) (hl : ContinuousOn l.chart (closure half)) :
    AEMeasurable (fun h => (stp k w θ z h).map (atInfinity l.project)) (w.field k) := by
  have := N7_1F.isProb_word k w
  obtain ⟨g, m⟩ := N78_Mpk.seed_good hk w hz θ
  have m' : AEMeasurable (fun h => (seedCurve k w z θ h, graphPath k w h)) (w.field k) := m.prodMk hG.aemeasurable
  have h1 : AEMeasurable (fun h => stp k w θ z h) (w.field k) :=
    N78_Mpk.measurable_stopAt.comp_aemeasurable (f := fun h => (seedCurve k w z θ h, graphPath k w h)) m'
  exact aem_map hl h1 (g.mono fun h hh => stp_closed hz hh)

/-- **The event of the fields is null measurable.** -/
theorem null_fld (hk : flowing k) (hG : Measurable (graphPath k w)) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) (hl₁ : ContinuousOn l₁.chart (closure half))
    (hl₂ : ContinuousOn l₂.chart (closure half)) (hB : MeasurableSet B) {μ : Measure (HField × HField)}
    (m1 : μ.map Prod.fst = w.field k) (m2 : μ.map Prod.snd = w.field k) : NullMeasurableSet (Fld2 k w θ₁ θ₂ z₁ z₂ n l₁ l₂ B) μ := by
  have g1 : Measurable fun h : HField × HField => graphPath k w h.1 := hG.comp measurable_fst
  have g2 : Measurable fun h : HField × HField => graphPath k w h.2 := hG.comp measurable_snd
  have s1 : AEMeasurable (fun h : HField × HField => (stp k w θ₁ z₁ h.1).map (atInfinity l₁.project)) μ := by
    have := aem_stp (θ := θ₁) hk hG hz₁ hl₁
    rw [← m1] at this
    exact this.comp_measurable measurable_fst
  have s2 : AEMeasurable (fun h : HField × HField => (stp k w θ₂ z₂ h.2).map (atInfinity l₂.project)) μ := by
    have := aem_stp (θ := θ₂) hk hG hz₂ hl₂
    rw [← m2] at this
    exact this.comp_measurable measurable_snd
  have side : ∀ {z : ℂ}, z ∈ H → ∀ s : Bool, MeasurableSet {X : Curve | onRight X z ↔ s = true} := fun {z} hz s => by
    have h1 := (isOpen_right hz).measurableSet
    cases s
    · convert h1.compl using 1
      ext X; simp
    · convert h1 using 1
      ext X; simp
  exact (g1 (side hz₁ n)).nullMeasurableSet.inter ((g2 (side hz₂ (!n))).nullMeasurableSet.inter
    ((g1.aemeasurable.prodMk (s1.prodMk (s2.prodMk g2.aemeasurable))).nullMeasurable hB))

/-- **The measure of the event given the chords.** -/
theorem fibre_eval (hl₁ : ContinuousOn l₁.chart (closure half)) (hl₂ : ContinuousOn l₂.chart (closure half)) (hB : MeasurableSet B)
    {M : Measure (HField × HField)} [IsProbabilityMeasure M] {c c' : Curve}
    (g1 : ∀ᵐ h ∂M, graphPath k w h.1 = c) (g2 : ∀ᵐ h ∂M, graphPath k w h.2 = c')
    (t : ∀ᵐ h ∂M, (stp k w θ₁ z₁ h.1).trace ⊆ closure half ∧ (stp k w θ₂ z₂ h.2).trace ⊆ closure half)
    (p1 : ∃ 𝔭, pocketAt c z₁ 𝔭) (p2 : ∃ 𝔭, pocketAt c' z₂ 𝔭)
    (hZ : Cnd n c z₁ → Cnd (!n) c' z₂ → ∃ Z : HField × HField → Curve × Curve, Measurable Z ∧
      (∀ᵐ h ∂M, (stp k w θ₁ z₁ h.1, stp k w θ₂ z₂ h.2) = Z h) ∧ M.map Z = (pocketRayLaw k w θ₁ c z₁).prod (pocketRayLaw k w θ₂ c' z₂)) :
    M (Fld2 k w θ₁ θ₂ z₁ z₂ n l₁ l₂ B) = Psi k w θ₁ θ₂ z₁ z₂ n l₁ l₂ B (c, c') := by
  unfold Psi
  by_cases hC : Cnd n c z₁ ∧ Cnd (!n) c' z₂
  · rw [ite_eq_left hC]
    obtain ⟨Z, hZm, hZe, hZl⟩ := hZ hC.1 hC.2
    have hT : MeasurableSet {y : Curve × Curve | y.1.trace ⊆ closure half ∧ y.2.trace ⊆ closure half} := by
      have h1 := (N17_2Chart.isClosed_traceIn (isClosed_closure (s := half))).measurableSet
      exact (measurable_fst h1).inter (measurable_snd h1)
    have hT' : ∀ᵐ y ∂M.map Z, y.1.trace ⊆ closure half ∧ y.2.trace ⊆ closure half := by
      refine (ae_map_iff hZm.aemeasurable hT).2 ?_
      filter_upwards [t, hZe] with h a1 a2
      rw [← a2]; exact a1
    have hE : NullMeasurableSet (Evt l₁ l₂ B c c') (M.map Z) := by
      have b1 := aem_map (c := Prod.fst) hl₁ measurable_fst.aemeasurable (hT'.mono fun y h => h.1)
      have b2 := aem_map (c := Prod.snd) hl₂ measurable_snd.aemeasurable (hT'.mono fun y h => h.2)
      exact ((aemeasurable_const (b := c)).prodMk (b1.prodMk (b2.prodMk (aemeasurable_const (b := c'))))).nullMeasurable hB
    show _ = ((pocketRayLaw k w θ₁ c z₁).prod (pocketRayLaw k w θ₂ c' z₂)) (Evt l₁ l₂ B c c')
    rw [← hZl, Measure.map_apply₀ hZm.aemeasurable hE]
    refine measure_congr ?_
    filter_upwards [g1, g2, hZe] with h a1 a2 a3
    refine propext ?_
    show ((onRight (graphPath k w h.1) z₁ ↔ n = true) ∧ (onRight (graphPath k w h.2) z₂ ↔ (!n) = true) ∧ _ ∈ B) ↔ (c, (Z h).1.map _, (Z h).2.map _, c') ∈ B
    rw [← a3, a1, a2]
    exact ⟨fun h => h.2.2, fun h => ⟨hC.1.2, hC.2.2, h⟩⟩
  · rw [ite_eq_right hC]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [g1, g2] with h a1 a2 hh
    refine hC ⟨⟨p1, ?_⟩, ⟨p2, ?_⟩⟩
    · rw [← a1]; exact hh.1
    · rw [← a2]; exact hh.2.1

end IGBlueprint.Lib.N78_Mof
