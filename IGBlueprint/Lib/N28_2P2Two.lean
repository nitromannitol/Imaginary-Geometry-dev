import IGBlueprint.Lib.N28_2P2World
import IGBlueprint.Lib.N27_4FinTwo

/-!
# Node 28.2, piece P2: the scenes of two lines with their pasts

`contact_past`: the chart at the first contact is read from the retained past, which is independent of the field in
the chart. `exists_pasts`: two lines of one field whose data are constant outside their roots give a scene with its
past, for the left line first and for the right line first.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin
open InteractingSLE InteractingSLE.Restart InteractingSLE.Supp9B

/-- A product law on an event is independence given the event. -/
theorem indep_of_restrict {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {y : Ω → Y} {x : Ω → X} (hy : Measurable y)
    (hx : Measurable x) (h0 : P E ≠ 0) {ν : Measure X} [IsProbabilityMeasure ν]
    (h : (P.restrict E).map (fun ω => (y ω, x ω)) = ((P.restrict E).map y).prod ν) : IndepFun y x (P[|E]) := by
  have hp : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure h0
  have h1 : (P[|E]).map (fun ω => (y ω, x ω)) = ((P[|E]).map y).prod ν := by
    rw [ProbabilityTheory.cond, Measure.map_smul, Measure.map_smul, h, Measure.prod_smul_left]
    all_goals first | exact hy.aemeasurable | exact (hy.prodMk hx).aemeasurable
  refine (indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable).2 ?_
  have hpr : IsProbabilityMeasure ((P[|E]).map y) := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 hp
  have h2 := congrArg Measure.snd h1
  rw [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd (hy.prodMk hx)] at h2
  rw [h1, ← h2]
  rfl

section Contact

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {x₁ x₂ θ₁ θ₂ : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}

/-- **The past at the first contact.** -/
theorem contact_past (hκ : 0 < κ) (hκ4 : κ < 4) (hb : IsPiecewiseConstantBoundaryData b jumps) (hx : x₂ < x₁)
    (hθ : θ₁ < θ₂ + Real.pi) (hl : ∀ y < x₂, b y = -sleLambda κ - θ₂ * QuantumZipper.chiC κ)
    (hr : ∀ y > x₁, b y = sleLambda κ - θ₁ * QuantumZipper.chiC κ) (hh : IsGFFWithBoundaryData P h b jumps)
    (hη₁ : IsFlowLine κ b jumps x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine κ b jumps x₂ θ₂ P h η₂ ζ₂)
    {d : PairData Ω} (hd : d.IsMeasGood) (hζ₁ : d.ζ₁ = ζ₁) (hζ₂ : d.ζ₂ = ζ₂)
    (hae : ∀ᵐ ω ∂P, ω ∈ d.G ∧ (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → d.η₁ ω s = η₁ ω s) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₂ ω → d.η₂ ω t = η₂ ω t) :
    ∃ (R : Type) (_ : MeasurableSpace R) (r : Ω → R), AEMeasurable r P ∧
      (P (meetSet d) ≠ 0 → IndepFun r (hd.chartField κ h) (P[|meetSet d])) ∧
      ∃ F₀ : R → ℂ → ℂ, (∀ p : Curve → ℂ, Measurable p → (∀ c, p c ∈ QuantumZipper.H) →
          Measurable fun q : R × Curve => F₀ q.1 (p q.2)) ∧ (∀ v, ContinuousOn (F₀ v) QuantumZipper.H) ∧
        (∀ᵐ ω ∂P, (d.chart ω).2.1 = F₀ (r ω)) ∧ ∃ b₀ : R → ℂ → ℝ, ∀ ω, backArg d ω = b₀ (r ω) := by
  have hG : ∀ᵐ ω ∂P, ω ∈ d.G := hae.mono fun _ h => h.1
  have hS := hd.isMeasGood_stopData hG
  have hle := retSigma_le (d := d) P
  have hcf := hd.measurable_chartField κ hh.1
  obtain ⟨ν, hν, hi⟩ := contact_indep hκ hκ4 hb hx hθ hl hr hh hη₁ hη₂ hd hζ₁ hζ₂ hae
  refine ⟨Ω, retSigma d P, id, ?_, fun h0 => ?_, fun ω => ((stopData d).chart ω).2.1, fun p hp hpH => ?_, fun ω => ?_,
    hG.mono fun ω h1 => ?_, fun ω => backArg d ω, fun ω => rfl⟩
  · exact @Measurable.aemeasurable Ω Ω mΩ (retSigma d P) id P (measurable_id'' hle)
  · have : IsProbabilityMeasure (P[|meetSet d]) := cond_isProbabilityMeasure h0
    exact @indep_of_restrict Ω HField Ω mΩ _ (retSigma d P) P _ (meetSet d) id _ (measurable_id'' hle) hcf h0 ν hν
      (@hi Ω (retSigma d P) id (@measurable_id Ω (retSigma d P)))
  · exact @meas_chart_pair Ω Curve (retSigma d P) _ (stopData d) hS p hp hpH
  · exact (@PairData.IsMeasGood.isConformal_chart Ω (retSigma d P) (stopData d) hS ω).1.continuousOn
  · show _ = ((stopData d).chart ω).2.1
    rw [chart_stopData_eq hd h1]

end Contact

theorem world_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k m θ xa xb : ℝ} {e : Side} {h : Ω → HField}
    {Γ Δ : Ω → ℝ≥0 → ℂ} {E : Set Ω} {s₀ t₀ : Ω → ℝ≥0}
    (H : ∃ (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (a : Ω → Stage), World k e m P h Γ Δ xb θ E W α s₀ t₀ a ∧
      (∀ᵐ ω ∂P, ω ∈ E → ∃ (ψ : ℂ → ℂ) (φ : ℂ → ℝ) (A B : Curve),
        Raw e (Γ ω) (Δ ω) xa xb ψ φ (s₀ ω) (t₀ ω) A B (Word.one e.opp 0 m) (a ω) ∧
          W ω = ψ ∘ markCoord e A ∧ α ω = fun z => φ (markCoord e A z) + markArg e A z) ∧
      ∃ (Y : Type) (_ : MeasurableSpace Y) (y : Ω → Y) (F : Y → ℂ → ℂ) (β : Y → ℂ → ℝ),
        Past P k θ m e h E W α a y F β) :
    ∃ (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (s₀ t₀ : Ω → ℝ≥0) (a : Ω → Stage),
      World k e m P h Γ Δ xb θ E W α s₀ t₀ a ∧
      (∀ᵐ ω ∂P, ω ∈ E → ∃ (ψ : ℂ → ℂ) (φ : ℂ → ℝ) (A B : Curve),
        Raw e (Γ ω) (Δ ω) xa xb ψ φ (s₀ ω) (t₀ ω) A B (Word.one e.opp 0 m) (a ω) ∧
          W ω = ψ ∘ markCoord e A ∧ α ω = fun z => φ (markCoord e A z) + markArg e A z) ∧
      ∃ (Y : Type) (_ : MeasurableSpace Y) (y : Ω → Y) (F : Y → ℂ → ℂ) (β : Y → ℂ → ℝ),
        Past P k θ m e h E W α a y F β := by
  obtain ⟨W, α, a, H⟩ := H
  exact ⟨E, W, α, s₀, t₀, a, H⟩

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The two scenes with their pasts.** -/
theorem exists_pasts {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x₂ x₁ θ₁ θ₂ : ℝ} (hx : x₂ < x₁)
    (hθ : θ₁ < θ₂) (hl : ∀ y < x₂, b.value y = -lam k - θ₂ * chi k)
    (hr : ∀ y > x₁, b.value y = lam k - θ₁ * chi k) (w₂ : (b.word k x₂ θ₂).legal)
    (w₁ : (b.word k x₁ θ₁).legal) {h : Ω → HField} (hh : IsGFFWithBoundaryData P h b.value b.changes)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞} (hη₁ : IsFlowLine k b.value b.changes x₁ θ₁ P h η₁ ζ₁)
    (hη₂ : IsFlowLine k b.value b.changes x₂ θ₂ P h η₂ ζ₂) :
    (∃ (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (s₀ t₀ : Ω → ℝ≥0) (a : Ω → Stage),
      World k .right ((θ₂ - θ₁) * chi k / lam k - 2) P h η₂ η₁ x₁ θ₁ E W α s₀ t₀ a ∧
      (∀ᵐ ω ∂P, ω ∈ E → ∃ (ψ : ℂ → ℂ) (φ : ℂ → ℝ) (A B : Curve),
        Raw .right (η₂ ω) (η₁ ω) x₂ x₁ ψ φ (s₀ ω) (t₀ ω) A B (Word.one Side.right.opp 0 ((θ₂ - θ₁) * chi k / lam k - 2)) (a ω) ∧
          W ω = ψ ∘ markCoord .right A ∧ α ω = fun z => φ (markCoord .right A z) + markArg .right A z) ∧
      ∃ (Y : Type) (_ : MeasurableSpace Y) (y : Ω → Y) (F : Y → ℂ → ℂ) (β : Y → ℂ → ℝ),
        Past P k θ₁ ((θ₂ - θ₁) * chi k / lam k - 2) .right h E W α a y F β) ∧
    ∃ (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (s₀ t₀ : Ω → ℝ≥0) (a : Ω → Stage),
      World k .left ((θ₂ - θ₁) * chi k / lam k - 2) P h η₁ η₂ x₂ θ₂ E W α s₀ t₀ a ∧
      (∀ᵐ ω ∂P, ω ∈ E → ∃ (ψ : ℂ → ℂ) (φ : ℂ → ℝ) (A B : Curve),
        Raw .left (η₁ ω) (η₂ ω) x₁ x₂ ψ φ (s₀ ω) (t₀ ω) A B (Word.one Side.left.opp 0 ((θ₂ - θ₁) * chi k / lam k - 2)) (a ω) ∧
          W ω = ψ ∘ markCoord .left A ∧ α ω = fun z => φ (markCoord .left A z) + markArg .left A z) ∧
      ∃ (Y : Type) (_ : MeasurableSpace Y) (y : Ω → Y) (F : Y → ℂ → ℂ) (β : Y → ℂ → ℝ),
        Past P k θ₂ ((θ₂ - θ₁) * chi k / lam k - 2) .left h E W α a y F β := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hlam : 0 < lam k := N4_3.lam_pos hk.1
  have hD : 0 < (θ₂ - θ₁) * chi k := mul_pos (sub_pos.2 hθ) hχ
  have hm : -2 < (θ₂ - θ₁) * chi k / lam k - 2 := by linarith [div_pos hD hlam]
  obtain ⟨d, hd, γ₁, γ₂, U₁, U₂, e1, e2, hae, -, -, -, -, c1, c2, mE, hclock, hlaw⟩ :=
    exists_contact_pair hk.1 hk.2 hb hx (by linarith [Real.pi_pos]) hl hr hh hη₁ hη₂
  obtain ⟨R, mR, r, mr, hind, F₀, mF₀, cF₀, eF, b₀, eb⟩ :=
    contact_past hk.1 hk.2 hb hx (by linarith [Real.pi_pos]) hl hr hh hη₁ hη₂ hd e1 e2 hae
  have n₂ := ae_nice hk hb hh (N5_2.ready_of_legal w₂) hη₂
  have n₁ := ae_nice hk hb hh (N5_2.ready_of_legal w₁) hη₁
  have f₂ := ae_full hk hb hh w₂ hη₂
  have f₁ := ae_full hk hb hh w₁ hη₁
  obtain ⟨l2, p2⟩ := common_legal hk hθ.le (le_refl θ₂)
  obtain ⟨l1, p1⟩ := common_legal hk (le_refl θ₁) hθ.le
  have z2 : ∀ r, 0 ≤ r → ((commonSteps k θ₁ θ₂).word k 0 θ₂).cum Side.left r = 0 := fun r hr0 => by
    have := (common_cum hk.1 θ₁ θ₂ θ₂ hr0).1
    rw [sub_self, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hlam.ne'
  have z1 : ∀ r, 0 ≤ r → ((commonSteps k θ₁ θ₂).word k 0 θ₁).cum Side.right r = 0 := fun r hr0 => by
    have := (common_cum hk.1 θ₁ θ₂ θ₁ hr0).2
    rw [sub_self, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hlam.ne'
  have mη₁ : ∀ t, AEMeasurable (fun ω => η₁ ω t) P := fun t =>
    ⟨_, hd.meas₁ t, by filter_upwards [hae, f₁] with ω a b using (a.2.1 t (by rw [b.1]; exact le_top)).symm⟩
  have mη₂ : ∀ t, AEMeasurable (fun ω => η₂ ω t) P := fun t =>
    ⟨_, hd.meas₂ t, by filter_upwards [hae, f₂] with ω a b using (a.2.2 t (by rw [b.1]; exact le_top)).symm⟩
  -- the pathwise facts
  have fact : ∀ᵐ ω ∂P, ((∃ s t, η₁ ω s = η₂ ω t) → ω ∈ meetSet d) ∧ (ω ∈ meetSet d →
      d.K ω = η₁ ω '' Icc 0 (d.s₀ ω) ∪ η₂ ω '' Icc 0 (d.t₀ ω) ∧ d.inv ω 0 = η₁ ω (d.s₀ ω) ∧
      η₁ ω (d.s₀ ω) = η₂ ω (d.t₀ ω) ∧ (∀ s t, η₁ ω s = η₂ ω t → d.s₀ ω ≤ s ∧ d.t₀ ω ≤ t) ∧
      ((∀ z ∈ (completedTrace (γ₁ ω) (U₁ ω)).finiteTrace, ∃ s ≥ d.s₀ ω, d.inv ω z = η₁ ω s) ∧
        ∀ s ≥ d.s₀ ω, ∃ z ∈ (completedTrace (γ₁ ω) (U₁ ω)).finiteTrace, d.inv ω z = η₁ ω s) ∧
      ((∀ z ∈ (completedTrace (γ₂ ω) (U₂ ω)).finiteTrace, ∃ s ≥ d.t₀ ω, d.inv ω z = η₂ ω s) ∧
        ∀ s ≥ d.t₀ ω, ∃ z ∈ (completedTrace (γ₂ ω) (U₂ ω)).finiteTrace, d.inv ω z = η₂ ω s)) := by
    filter_upwards [hae, hclock, f₁, f₂] with ω h1 h2 h3 h4
    have a1 : d.η₁ ω = η₁ ω := funext fun s => h1.2.1 s (by rw [h3.1]; exact le_top)
    have a2 : d.η₂ ω = η₂ ω := funext fun s => h1.2.2 s (by rw [h4.1]; exact le_top)
    have hE : ω ∈ d.E → ω ∈ meetSet d ∧ IsFirstContact (η₁ ω) ⊤ (η₂ ω) ⊤ (d.s₀ ω) (d.t₀ ω) ∧
        IsChartClockData (d.inv ω) (η₁ ω) ⊤ (d.s₀ ω) (η₂ ω) ⊤ (d.t₀ ω) (γ₁ ω) (γ₂ ω) (U₁ ω) (U₂ ω) :=
      fun h5 => by
        have h6 := hd.isFirstContact h5
        rw [a1, a2, e1, e2] at h6
        have h7 := h2 _ _ h6 (by rw [h3.1]; exact ENNReal.coe_lt_top) (by rw [h4.1]; exact ENNReal.coe_lt_top)
        rw [h3.1, h4.1] at h6 h7
        exact ⟨h7.1, h6, h7.2⟩
    refine ⟨fun ⟨s, t, hst⟩ => (hE ⟨h1.1, s, t, ?_⟩).1, fun h5 => ?_⟩
    · rw [e1, e2, h3.1, h4.1, a1, a2]
      exact ⟨le_top, le_top, hst⟩
    have h6 := (mem_meetSet_iff.1 h5).1
    obtain ⟨-, hfc, c, c', g1, g2, g3, g4, g5, g6, g7, g8⟩ := hE h6
    have hO := contact_outer' hd h6
    obtain ⟨-, hC⟩ := hd.isFirstContactChart h6
    refine ⟨?_, ?_, hfc.2.2.1, fun s t hst => hfc.2.2.2 s t le_top le_top hst, ?_, ?_⟩
    · rw [PairData.K_of_mem h6, a1, a2]; rfl
    · rw [← a1]; exact hC.2.2.2.2.2.2.2.2.1
    · exact clock_trace (c1 ω) g1 g2 g5 g7 h3.2.1.2.2.2 hO.near
    · exact clock_trace (c2 ω) g3 g4 g6 g8 h4.2.1.2.2.2 hO.near
  let C₁ : Ω → Curve := fun ω => completedTrace (γ₁ ω) (U₁ ω)
  let C₂ : Ω → Curve := fun ω => completedTrace (γ₂ ω) (U₂ ω)
  have hcond : P (meetSet d) ≠ 0 →
      Conditional (P[|meetSet d]) C₂ (fun ω => (C₁ ω, shift (hd.chartField k h ω) (θ₁ * chi k)))
        (ReadsSecond k .right ((commonSteps k θ₁ θ₂).word k 0 θ₁) ((θ₂ - θ₁) * chi k / lam k - 2)) ∧
      Conditional (P[|meetSet d]) C₁ (fun ω => (C₂ ω, shift (hd.chartField k h ω) (θ₂ * chi k)))
        (ReadsSecond k .left ((commonSteps k θ₁ θ₂).word k 0 θ₂) ((θ₂ - θ₁) * chi k / lam k - 2)) := fun h0 => by
    have : IsProbabilityMeasure (P[|meetSet d]) := cond_isProbabilityMeasure h0
    obtain ⟨q1, q2⟩ := hlaw h0
    have hsh : (fun ω => shift (hd.chartField k h ω) (θ₁ * chi k)) =
        fun ω => shift (shift (hd.chartField k h ω) (θ₂ * chi k)) (-((θ₂ - θ₁) * chi k)) := by
      funext ω
      refine N25_2Pin.fld_ext fun φ => ?_
      simp only [N25_2Pin.shift_apply]
      ring
    have q1' := q1
    rw [hsh] at q1'
    have h5 := N5_3Fin.n5_3 (P[|meetSet d]) inferInstance k _ ⟨hk.1, hk.2.le⟩ hD _ _ l2 l1
      (diffBy_angles hk.1 (common_valid k θ₁ θ₂) 0 θ₂ θ₁) (fun h4 => absurd h4 hk.2.ne)
      (fun ω => shift (hd.chartField k h ω) (θ₂ * chi k)) C₂ C₁ q2 q1'
    refine ⟨?_, h5.2⟩
    have e3 : (fun ω => (C₁ ω, shift (hd.chartField k h ω) (θ₁ * chi k))) = fun ω =>
        (C₁ ω, shift (shift (hd.chartField k h ω) (θ₂ * chi k)) (-((θ₂ - θ₁) * chi k))) :=
      funext fun ω => Prod.ext rfl (congrFun hsh ω)
    rw [e3]
    exact h5.1
  constructor
  · refine world_split (world_past hk hm l2 l1 p2 p1 z1 hd hh.1 (xa := x₂) (by show 0 < 1 * (x₁ - x₂); linarith) (A := C₂) (B := C₁)
      mE mη₂ mη₁ hd.measurable_t₀ hd.measurable_s₀ ?_ ?_ (fun h0 => (hlaw h0).2) (fun h0 => (hlaw h0).1)
      (fun h0 => (hcond h0).1) mr hind mF₀ cF₀ eF eb)
    · filter_upwards [fact] with ω h1 ⟨s, t, hst⟩ using h1.1 ⟨t, s, hst.symm⟩
    · filter_upwards [fact, n₁, n₂, f₁, f₂] with ω h1 h2 h3 h4 h5 h6
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1.2 h6
      exact ⟨h3.zero, h2.zero, h5.2.1, h4.2.1, by rw [g1, union_comm], g2.trans g3, g3.symm,
        fun s t hst => (g4 t s hst.symm).symm, g6, g5⟩
  · refine world_split (world_past hk hm l1 l2 p1 p2 z2 hd hh.1 (xa := x₁) (by show 0 < -1 * (x₂ - x₁); linarith) (A := C₁) (B := C₂)
      mE mη₁ mη₂ hd.measurable_s₀ hd.measurable_t₀ ?_ ?_ (fun h0 => (hlaw h0).1) (fun h0 => (hlaw h0).2)
      (fun h0 => (hcond h0).2) mr hind mF₀ cF₀ eF eb)
    · filter_upwards [fact] with ω h1 using h1.1
    · filter_upwards [fact, n₁, n₂, f₁, f₂] with ω h1 h2 h3 h4 h5 h6
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1.2 h6
      exact ⟨h2.zero, h3.zero, h4.2.1, h5.2.1, g1, g2, g3, g4, g5, g6⟩

end IGBlueprint.Lib.N28_2P2
