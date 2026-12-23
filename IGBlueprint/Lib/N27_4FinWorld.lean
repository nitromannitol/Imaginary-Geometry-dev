import IGBlueprint.Lib.N27_4FinChart

/-!
# Node 27.4: the scene behind the first contact

`World`: for a field with the reference data, the first line, the second line, the event of the
contact, the coordinate of the pocket and the strand in it, whose law with the field of the pocket is
the local coupling. `world_of` builds it from the chart at the first contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 InteractingSLE InteractingSLE.Restart InteractingSLE.Supp9B
open QuantumZipper (Hbar)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The scenes of almost every sample, with their law. -/
structure World (k : ℝ) (e : Side) (m : ℝ) (P : Measure Ω) (h : Ω → HField) (Γ Δ : Ω → ℝ≥0 → ℂ)
    (xb θ : ℝ) (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (s₀ t₀ : Ω → ℝ≥0) (a : Ω → Stage) : Prop where
  mE : MeasurableSet E
  mΓ : ∀ t, AEMeasurable (fun ω => Γ ω t) P
  mΔ : ∀ t, AEMeasurable (fun ω => Δ ω t) P
  ms : Measurable s₀
  mt : Measurable t₀
  coord : ∀ z ∈ QuantumZipper.H, AEMeasurable (fun ω => W ω z) (P.restrict E)
  hit : ∀ᵐ ω ∂P, (∃ s t, Γ ω s = Δ ω t) → ω ∈ E
  law : P E ≠ 0 → HasLawOn (P[|E])
    (fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k))))
    (coupled k (Word.one e.opp 0 m))
  first : ∀ᵐ ω ∂P, ω ∈ E → ∀ s t, Γ ω s = Δ ω t → s₀ ω ≤ s ∧ t₀ ω ≤ t
  plate : ∀ᵐ ω ∂P, ω ∈ E → Plate (W ω) (α ω)
  scene : ∀ᵐ ω ∂P, ω ∈ E → (∀ s ∈ Ioc 0 (s₀ ω), 0 < (Γ ω s).im) → (∀ t ∈ Ioc 0 (t₀ ω), 0 < (Δ ω t).im) →
    ∃ ρ, Scene e (Γ ω) (Δ ω) xb (W ω) (α ω) (s₀ ω) (t₀ ω) (Word.one e.opp 0 m) (a ω) ρ
  futures : ∀ᵐ ω ∂P, ω ∈ E → ∀ t, (a ω).landingEnd (Word.one e.opp 0 m) e.opp m t → ∃ b, Later (a ω) t b

theorem ray_ne {e : Side} {x : ℝ} (hx : x ∈ e.ray) : x ≠ 0 := by
  rintro rfl
  cases e <;> simp [Side.ray] at hx

theorem ae_of_cond {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {p : Ω → Prop}
    (h : P E ≠ 0 → ∀ᵐ ω ∂P[|E], p ω) : ∀ᵐ ω ∂P, ω ∈ E → p ω := by
  by_cases h0 : P E = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω h1 h2
    exact absurd h2 h1
  · have h1 : P.restrict E ≪ P[|E] := Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top P E))
    exact (ae_restrict_iff' hE).1 (h1.ae_le (h h0))

/-- What the chart at the first contact says about one sample. -/
structure Front (e : Side) (Γ Δ : ℝ≥0 → ℂ) (xa xb : ℝ) (ψ : ℂ → ℂ) (s₀ t₀ : ℝ≥0) (K : Set ℂ)
    (A B : Curve) : Prop where
  Γ0 : Γ 0 = xa
  Δ0 : Δ 0 = xb
  Γp : IsProperCurve Γ
  Δp : IsProperCurve Δ
  pre : K = Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀
  zero : ψ 0 = Γ s₀
  meet : Γ s₀ = Δ t₀
  first : ∀ s t, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t
  A : (∀ z ∈ A.finiteTrace, ∃ s ≥ s₀, ψ z = Γ s) ∧ ∀ s ≥ s₀, ∃ z ∈ A.finiteTrace, ψ z = Γ s
  B : (∀ z ∈ B.finiteTrace, ∃ t ≥ t₀, ψ z = Δ t) ∧ ∀ t ≥ t₀, ∃ z ∈ B.finiteTrace, ψ z = Δ t

theorem chart_field {d : PairData Ω} (hd : d.IsMeasGood) (k θ : ℝ) (h : Ω → HField) {e : Side} {c : Curve}
    (hc : c ∈ Clear e) {ω : Ω} (hω : ω ∈ d.E) :
    markField k e (c, shift (hd.chartField k h ω) (θ * chi k)) =
      coordField hWin (d.inv ω ∘ markCoord e c) (fun z => backArg d ω (markCoord e c z) + markArg e c z)
        (chi k) (shift (h ω) (θ * chi k)) := by
  obtain ⟨m1, m2, m3, m4⟩ := mark_facts hc
  have hP := contact_plate hd hω
  have hb : ContinuousOn (backArg d ω) (points hWin) := hP.lift.1
  have hf := hd.isConformal_chart ω
  have hl : ContinuousOn (fun w => (d.chart ω).2.2 ((d.chart ω).2.1 w)) QuantumZipper.H :=
    hf.continuousOn_lift_inv (hd.continuousOn_lift_chart ω)
  have e1 : hd.chartField k h ω = pullAdd hWin (d.inv ω) (fun z => -chi k * backArg d ω z) (h ω) := by
    show Chart.chartTransport _ 1 0 (chi k) (h ω) = _
    rw [← pull_chart hf hl]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z _ => ?_) fun z _ => ?_
    · rw [PairData.chart_of_mem hω]
    · rw [PairData.chart_of_mem hω]
      show _ = -chi k * -_
      rw [neg_mul_neg]
  have hσ : ContinuousOn (fun z => -chi k * backArg d ω z) (points hWin) := continuousOn_const.mul hb
  have hσ' : ContinuousOn (fun z => -chi k * markArg e c z) (points hWin) := continuousOn_const.mul m4
  have e2 : shift (hd.chartField k h ω) (θ * chi k) =
      pullAdd hWin (d.inv ω) (fun z => -chi k * backArg d ω z) (shift (h ω) (θ * chi k)) := by
    rw [e1, N21_2Fin.pullAdd_shift hP.hol hP.inj hP.up hσ (θ * chi k) 0 (fun z _ => (sub_zero _).symm), sub_zero]
  unfold markField coordField
  rw [e2, N4_6FieldCompose.pullAdd_comp hP.hol hP.inj hP.up hσ m1 m2 m3 hσ']
  congr 1
  funext z
  simp only
  ring

variable [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem world_of {k m θ : ℝ} (hk : flowing k) (hm : -2 < m) {e : Side} {wa wb : Word}
    (hla : wa.legal) (hlb : wb.legal) (hca : ∀ s r, 0 ≤ r → 0 ≤ wa.cum s r)
    (hcb : ∀ s r, 0 ≤ r → 0 ≤ wb.cum s r) (hb0 : ∀ r, 0 ≤ r → wb.cum e r = 0)
    {d : PairData Ω} (hd : d.IsMeasGood) {h : Ω → HField} {Γ Δ : Ω → ℝ≥0 → ℂ} {xa xb : ℝ}
    (hx : 0 < e.sign * (xb - xa)) {s₀ t₀ : Ω → ℝ≥0} {A B : Ω → Curve} {Fa : Ω → HField}
    (mE : MeasurableSet (meetSet d))
    (mΓ : ∀ t, AEMeasurable (fun ω => Γ ω t) P) (mΔ : ∀ t, AEMeasurable (fun ω => Δ ω t) P)
    (ms : Measurable s₀) (mt : Measurable t₀)
    (hit : ∀ᵐ ω ∂P, (∃ s t, Γ ω s = Δ ω t) → ω ∈ meetSet d)
    (hF : ∀ᵐ ω ∂P, ω ∈ meetSet d → Front e (Γ ω) (Δ ω) xa xb (d.inv ω) (s₀ ω) (t₀ ω) (d.K ω) (A ω) (B ω))
    (hA : P (meetSet d) ≠ 0 → PathOf k wa (P[|meetSet d]) Fa A)
    (hB : P (meetSet d) ≠ 0 → PathOf k wb (P[|meetSet d]) (fun ω => shift (hd.chartField k h ω) (θ * chi k)) B)
    (hC : P (meetSet d) ≠ 0 → Conditional (P[|meetSet d]) A
      (fun ω => (B ω, shift (hd.chartField k h ω) (θ * chi k))) (ReadsSecond k e wb m)) :
    ∃ (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (s₀ t₀ : Ω → ℝ≥0) (a : Ω → Stage),
      World k e m P h Γ Δ xb θ E W α s₀ t₀ a := by
  let W : Ω → ℂ → ℂ := fun ω z => (d.chart ω).2.1 (fullCoord e (A ω) z)
  let α : Ω → ℂ → ℝ := fun ω z => backArg d ω (markCoord e (A ω) z) + markArg e (A ω) z
  have hac : P[|meetSet d] ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have hE : ∀ ω ∈ meetSet d, ω ∈ d.E := fun ω hω => (mem_meetSet_iff.1 hω).1
  have hpair : ∃ a : Ω → Stage, P (meetSet d) ≠ 0 →
      HasLawOn (P[|meetSet d]) (fun ω => (a ω, markField k e (A ω, shift (hd.chartField k h ω) (θ * chi k))))
        (coupled k (Word.one e.opp 0 m)) ∧
      ∀ᵐ ω ∂(P[|meetSet d]), A ω ∈ Clear e ∧ (∀ x : ℝ, x ≠ 0 → realPt x ∉ (A ω).trace) ∧
        (∀ x : ℝ, x ≠ 0 → realPt x ∉ (B ω).trace) ∧ Pasted (A ω) (B ω) e ∧
        (a ω).path = markPath e (A ω, B ω) ∧ (a ω).life = ⊤ ∧
        N42_1Fin.StrandOK k (Word.one e.opp 0 m) (a ω) ∧
        (∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, (a ω).η t ≠ ((x : ℝ) : ℂ)) ∧
        ∀ t, ∀ x ∈ e.ray, (a ω).η t ≠ (x : ℂ) := by
    by_cases h0 : P (meetSet d) = 0
    · exact ⟨fun _ => default, fun h => absurd h0 h⟩
    · have : IsProbabilityMeasure (P[|meetSet d]) := cond_isProbabilityMeasure h0
      obtain ⟨a, ha⟩ := pocket_strand hk hm hla hlb hca hcb hb0 (hA h0) (hB h0) (hC h0)
      exact ⟨a, fun _ => ha⟩
  obtain ⟨a, ha⟩ := hpair
  have hr1 := N5_2.ready_of_legal (one_legal (s := e.opp) hm)
  have key := ae_of_cond mE fun h0 => (ha h0).2
  refine ⟨meetSet d, W, α, s₀, t₀, a, mE, mΓ, mΔ, ms, mt, fun z hz => ?_, hit, fun h0 => ?_,
    hF.mono fun ω h1 h2 => (h1 h2).first, ?_, ?_, ?_⟩
  · by_cases h0 : P (meetSet d) = 0
    · rw [Measure.restrict_eq_zero.2 h0]
      exact aemeasurable_zero_measure
    · have h1 : AEMeasurable A (P.restrict (meetSet d)) := by
        have h2 : AEMeasurable A (P[|meetSet d]) := measurable_fst.comp_aemeasurable (hA h0).1
        exact h2.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top P _)))
      exact meas_chart_at hd ((meas_fullCoord e z).comp_aemeasurable h1) fun ω => (full_facts k e (A ω)).2.2.1 hz
  · obtain ⟨h1, h2⟩ := ha h0
    have h3 : (fun ω => (a ω, markField k e (A ω, shift (hd.chartField k h ω) (θ * chi k)))) =ᵐ[P[|meetSet d]]
        fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k))) := by
      filter_upwards [h2, ae_cond_mem mE] with ω h3 h4
      have h5 : W ω = d.inv ω ∘ markCoord e (A ω) := by
        funext z
        show (d.chart ω).2.1 (fullCoord e (A ω) z) = _
        rw [PairData.chart_of_mem (hE ω h4), fullCoord_eq h3.1]
        rfl
      rw [chart_field hd k θ h h3.1 (hE ω h4), h5]
    exact ⟨h1.1.congr h3, by rw [← Measure.map_congr h3]; exact h1.2⟩
  · filter_upwards [key] with ω h1 h3
    obtain ⟨c1, c2, -⟩ := h1 h3
    have hω := hE ω h3
    have h5 : W ω = d.inv ω ∘ markCoord e (A ω) := by
      funext z
      show (d.chart ω).2.1 (fullCoord e (A ω) z) = _
      rw [PairData.chart_of_mem hω, fullCoord_eq c1]
      rfl
    rw [h5]
    exact (contact_plate hd hω).comp (pocket_map c1 fun x hx => c2 x (ray_ne hx)).plate
  · filter_upwards [key, hF] with ω h1 h2 h3 hs ht
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h1 h3
    have hf := h2 h3
    have hω := hE ω h3
    have h5 : W ω = d.inv ω ∘ markCoord e (A ω) := by
      funext z
      show (d.chart ω).2.1 (fullCoord e (A ω) z) = _
      rw [PairData.chart_of_mem hω, fullCoord_eq c1]
      rfl
    have hO := contact_outer' hd hω
    rw [hf.pre] at hO
    have hR : Raw e (Γ ω) (Δ ω) xa xb (d.inv ω) (backArg d ω) (s₀ ω) (t₀ ω) (A ω) (B ω)
        (Word.one e.opp 0 m) (a ω) :=
      { side := hx, Γ0 := hf.Γ0, Δ0 := hf.Δ0, Γc := hf.Γp.1, Δc := hf.Δp.1, Γi := hf.Γp.2.1, Δi := hf.Δp.2.1
        Γf := hf.Γp.2.2.2, Δf := hf.Δp.2.2.2, outer := hO, plate := contact_plate hd hω
        small := fun δ hδ => contact_small hd hω hδ
        zero := hf.zero, meet := hf.meet, first := hf.first, A1 := hf.A.1, A2 := hf.A.2, B1 := hf.B.1
        B2 := hf.B.2, clear := c1, missA := c2, missB := c3, paste := c4, reg := c7.reg, life := c6
        path := c5, missa := c9, thin := c8 }
    obtain ⟨ρ, hρ⟩ := hR.scene hs ht
    exact ⟨ρ, by rw [h5]; exact hρ⟩
  · refine ae_of_cond mE fun h0 => ?_
    have h1 := landing_futures hk.1 hm e.opp
    rw [← (ha h0).1.2] at h1
    exact ae_of_ae_map (ha h0).1.1 h1

end IGBlueprint.Lib.N27_4Fin
