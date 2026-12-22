import IGBlueprint.Lib.N27_4FinWorld
import IGBlueprint.Lib.N27_4FinFacts

/-!
# Node 27.4: the scene for both sides

`exists_worlds`: two lines of one field whose data are constant outside their roots give a `World`
with the left line first and a `World` with the right line first.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin InteractingSLE InteractingSLE.Restart
open InteractingSLE.Supp9B
open QuantumZipper (Hbar)

theorem common_legal {k : ℝ} (hk : flowing k) {θ₁ θ₂ θ : ℝ} (h1 : θ₁ ≤ θ) (h2 : θ ≤ θ₂) :
    ((commonSteps k θ₁ θ₂).word k 0 θ).legal ∧
      ∀ s r, 0 ≤ r → 0 ≤ ((commonSteps k θ₁ θ₂).word k 0 θ).cum s r := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have key : ∀ s r, 0 ≤ r → 0 ≤ ((commonSteps k θ₁ θ₂).word k 0 θ).cum s r := fun s r hr => by
    obtain ⟨a, b⟩ := common_cum hk.1 θ₁ θ₂ θ hr
    refine nonneg_of_mul_nonneg_right (a := lam k) ?_ hl
    cases s
    · rw [a]; exact mul_nonneg (sub_nonneg.2 h2) hχ.le
    · rw [b]; exact mul_nonneg (sub_nonneg.2 h1) hχ.le
  exact ⟨⟨word_ordered _ _ _ _, fun s r hr => by linarith [key s r hr]⟩, key⟩

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem exists_worlds {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x₂ x₁ θ₁ θ₂ : ℝ} (hx : x₂ < x₁)
    (hθ : θ₁ < θ₂) (hl : ∀ y < x₂, b.value y = -lam k - θ₂ * chi k)
    (hr : ∀ y > x₁, b.value y = lam k - θ₁ * chi k) (w₂ : (b.word k x₂ θ₂).legal)
    (w₁ : (b.word k x₁ θ₁).legal) {h : Ω → HField} (hh : IsGFFWithBoundaryData P h b.value b.changes)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞} (hη₁ : IsFlowLine k b.value b.changes x₁ θ₁ P h η₁ ζ₁)
    (hη₂ : IsFlowLine k b.value b.changes x₂ θ₂ P h η₂ ζ₂) :
    (∃ (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (s₀ t₀ : Ω → ℝ≥0) (a : Ω → Stage),
      World k .right ((θ₂ - θ₁) * chi k / lam k - 2) P h η₂ η₁ x₁ θ₁ E W α s₀ t₀ a) ∧
    ∃ (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (s₀ t₀ : Ω → ℝ≥0) (a : Ω → Stage),
      World k .left ((θ₂ - θ₁) * chi k / lam k - 2) P h η₁ η₂ x₂ θ₂ E W α s₀ t₀ a := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hlam : 0 < lam k := N4_3.lam_pos hk.1
  have hD : 0 < (θ₂ - θ₁) * chi k := mul_pos (sub_pos.2 hθ) hχ
  have hm : -2 < (θ₂ - θ₁) * chi k / lam k - 2 := by linarith [div_pos hD hlam]
  obtain ⟨d, hd, γ₁, γ₂, U₁, U₂, e1, e2, hae, -, -, -, -, c1, c2, mE, hclock, hlaw⟩ :=
    exists_contact_pair hk.1 hk.2 hb hx (by linarith [Real.pi_pos]) hl hr hh hη₁ hη₂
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
  · refine world_of hk hm l2 l1 p2 p1 z1 hd (xa := x₂) (by show 0 < 1 * (x₁ - x₂); linarith) (A := C₂) (B := C₁)
      mE mη₂ mη₁ hd.measurable_t₀ hd.measurable_s₀ ?_ ?_ (fun h0 => (hlaw h0).2) (fun h0 => (hlaw h0).1)
      fun h0 => (hcond h0).1
    · filter_upwards [fact] with ω h1 ⟨s, t, hst⟩ using h1.1 ⟨t, s, hst.symm⟩
    · filter_upwards [fact, n₁, n₂, f₁, f₂] with ω h1 h2 h3 h4 h5 h6
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1.2 h6
      exact ⟨h3.zero, h2.zero, h5.2.1, h4.2.1, by rw [g1, union_comm], g2.trans g3, g3.symm,
        fun s t hst => (g4 t s hst.symm).symm, g6, g5⟩
  · refine world_of hk hm l1 l2 p1 p2 z2 hd (xa := x₁) (by show 0 < -1 * (x₂ - x₁); linarith) (A := C₁) (B := C₂)
      mE mη₁ mη₂ hd.measurable_s₀ hd.measurable_t₀ ?_ ?_ (fun h0 => (hlaw h0).1) (fun h0 => (hlaw h0).2)
      fun h0 => (hcond h0).2
    · filter_upwards [fact] with ω h1 using h1.1
    · filter_upwards [fact, n₁, n₂, f₁, f₂] with ω h1 h2 h3 h4 h5 h6
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1.2 h6
      exact ⟨h2.zero, h3.zero, h4.2.1, h5.2.1, g1, g2, g3, g4, g5, g6⟩

end IGBlueprint.Lib.N27_4Fin
