import MoT.S04B3AA

/-!
# 4.B3a, part B: restart at a zero, scaling, the next zero as a stopping time

`Bes 𝓕 a B X P`: `B` is a good Brownian motion for `𝓕` and `X` the adapted Bessel path from zero driven by it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Bessel QuantumZipper QuantumZipper.RS QuantumZipper.StrongMarkov
open scoped NNReal ENNReal

namespace MoT.S04B3A

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The situation of the piece, with a good version of the Brownian motion. -/
structure Bes (𝓕 : Filtration ℝ≥0 mΩ) (a : ℝ) (B X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  pos : a ∈ Ioo 0 (1 / 2)
  bm : IsFilteredBrownianReal 𝓕 B P
  cont : ∀ ω, Continuous (B · ω)
  zero : ∀ ω, B 0 ω = 0
  adapted : ∀ t, Measurable[𝓕 t] (X t)
  path : ∀ᵐ ω ∂P, IsBesselPath a 0 (B · ω) (X · ω)
  null : ∀ A, MeasurableSet A → P A = 0 → MeasurableSet[𝓕 0] A

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {a : ℝ} {B X : ℝ≥0 → Ω → ℝ}

namespace Bes

omit [IsProbabilityMeasure P] in
theorem measB (h : Bes 𝓕 a B X P) (t : ℝ≥0) : Measurable (B t) := (h.bm.2.1 t).mono (𝓕.le t) le_rfl

omit [IsProbabilityMeasure P] in
theorem measX (h : Bes 𝓕 a B X P) (t : ℝ≥0) : Measurable (X t) := (h.adapted t).mono (𝓕.le t) le_rfl

omit [IsProbabilityMeasure P] in
theorem pre (h : Bes 𝓕 a B X P) : IsPreBrownianReal B P := h.bm.1.toIsPreBrownianReal

omit [IsProbabilityMeasure P] in
theorem aeC (h : Bes 𝓕 a B X P) : ∀ᵐ ω ∂P, Continuous (X · ω) := h.path.mono fun _ h => h.1

omit [IsProbabilityMeasure P] in
theorem unb (h : Bes 𝓕 a B X P) : ∀ᵐ ω ∂P, ¬ BddAbove {t | X t ω = 0} := unbdd h.pos h.pre h.measB h.cont h.path

omit [IsProbabilityMeasure P] in
theorem start (h : Bes 𝓕 a B X P) : ∀ᵐ ω ∂P, X 0 ω = 0 := by
  filter_upwards [h.path] with ω hω
  have := hω.2.2.2.2 0
  simpa [h.zero ω] using this

/-- **Restart at a stopping time at which `X` vanishes.** -/
theorem restart (h : Bes 𝓕 a B X P) {S : Ω → ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (h0 : ∀ᵐ ω ∂P, X (S ω) ω = 0) :
    IdentDistrib (fun ω => Lev.toC fun t => X (S ω + t) ω) (fun ω => Lev.toC (X · ω)) P P ∧
      ∀ G, MeasurableSet[hS.measurableSpace] G → ∀ A : Set C(ℝ≥0, ℝ), MeasurableSet A →
        P (G ∩ {ω | (Lev.toC fun t => X (S ω + t) ω) ∈ A}) = P G * P {ω | (Lev.toC fun t => X (S ω + t) ω) ∈ A} := by
  have hind := fun t => Sec2.Restart.indep_future h.bm t
  have mS := measurable_of_isStoppingTime hS
  have hW := (isBrownianReal_smShift h.pre h.cont h.measB hind hS).toIsPreBrownianReal
  have cW : ∀ ω, Continuous (smShift B S · ω) := fun ω =>
    ((h.cont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have mW : ∀ t, Measurable (smShift B S t) := measurable_smShift h.cont h.measB mS
  have hY : ∀ᵐ ω ∂P, IsBesselPath a 0 (smShift B S · ω) (fun t => X (S ω + t) ω) := by
    filter_upwards [h.path, h0] with ω h1 h2
    have := IGBlueprint.Lib.BesselRec.IsBesselPath.shift h1 (S ω)
    rwa [h2] at this
  refine ⟨law_eq (Y := fun t ω => X (S ω + t) ω) h.pos.1 hW mW cW hY h.pre h.measB h.cont h.path, fun G hG A hA => ?_⟩
  have e := eq_bes (Y := fun t ω => X (S ω + t) ω) h.pos.1 hW mW cW hY
  obtain ⟨g, hg, hge⟩ := aemeasurable_bes h.pos.1 hW mW cW
  have e2 : ∀ᵐ ω ∂P, (Lev.toC fun t => X (S ω + t) ω) = g (toCPath (smShift B S) cW ω) := by
    filter_upwards [e, ae_of_ae_map (measurable_toCPath mW cW).aemeasurable hge] with ω h1 h2
    exact h1.trans h2
  have c1 : P {ω | (Lev.toC fun t => X (S ω + t) ω) ∈ A} = P {ω | g (toCPath (smShift B S) cW ω) ∈ A} := measure_congr <| by
    filter_upwards [e2] with ω h
    exact propext (by show (Lev.toC fun t => X (S ω + t) ω) ∈ A ↔ _; rw [h])
  have c2 : P (G ∩ {ω | (Lev.toC fun t => X (S ω + t) ω) ∈ A}) = P (G ∩ {ω | g (toCPath (smShift B S) cW ω) ∈ A}) := measure_congr <| by
    filter_upwards [e2] with ω h
    exact propext (by show (ω ∈ G ∧ (Lev.toC fun t => X (S ω + t) ω) ∈ A) ↔ _; rw [h]; rfl)
  rw [c1, c2]
  refine (Indep_iff _ _ P).1 (indep_smPath h.pre h.cont h.measB hind hS) G _ hG ?_
  obtain ⟨T, hT, hTe⟩ := MeasurableSpace.measurableSet_comap.1 (hg hA)
  exact ⟨T, hT, by ext ω; exact Set.ext_iff.1 hTe (toCPath (smShift B S) cW ω)⟩

/-- **Brownian scaling.** -/
theorem scale (h : Bes 𝓕 a B X P) {k : ℝ≥0} (hk : k ≠ 0) :
    IdentDistrib (fun ω => Lev.toC fun t => (√(k : ℝ))⁻¹ * X (k * t) ω) (fun ω => Lev.toC (X · ω)) P P := by
  refine law_eq (B := fun t ω => (√(k : ℝ))⁻¹ * B (k * t) ω) (Y := fun t ω => (√(k : ℝ))⁻¹ * X (k * t) ω) h.pos.1 ?_
    (fun t => (h.measB _).const_mul _) (fun ω => continuous_const.mul ((h.cont ω).comp (continuous_const.mul continuous_id))) ?_
    h.pre h.measB h.cont h.path
  · exact h.pre.smul hk
  · filter_upwards [h.path] with ω h1
    have := h1.dilate hk
    rwa [mul_zero] at this

end Bes

/-! ## Zeros in an interval -/

/-- A dense sequence of `[s,t]`. -/
def dq {s t : ℝ≥0} (h : s ≤ t) (k : ℕ) : ℝ≥0 :=
  haveI : Nonempty (Icc s t) := ⟨⟨s, le_rfl, h⟩⟩
  (TopologicalSpace.denseSeq (Icc s t) k : Icc s t)

theorem dq_mem {s t : ℝ≥0} (h : s ≤ t) (k : ℕ) : dq h k ∈ Icc s t := Subtype.prop _

theorem zero_iff {x : ℝ≥0 → ℝ} (hx : Continuous x) {s t : ℝ≥0} (h : s ≤ t) :
    (∃ u ∈ Icc s t, x u = 0) ↔ ∀ n : ℕ, ∃ k, |x (dq h k)| < 1 / ((n : ℝ) + 1) := by
  have : Nonempty (Icc s t) := ⟨⟨s, le_rfl, h⟩⟩
  constructor
  · rintro ⟨u, hu, h0⟩ n
    have ho : IsOpen {v : Icc s t | |x v| < 1 / ((n : ℝ) + 1)} := isOpen_lt (hx.comp continuous_subtype_val).abs continuous_const
    obtain ⟨_, hv, k, rfl⟩ := (TopologicalSpace.denseRange_denseSeq (Icc s t)).inter_open_nonempty _ ho
      ⟨⟨u, hu⟩, by show |x u| < _; rw [h0, abs_zero]; positivity⟩
    exact ⟨k, hv⟩
  · intro H
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h) hx.abs.continuousOn
    refine ⟨u, hu, ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
    obtain ⟨k, hk⟩ := H n
    exact (hk.trans hn).not_ge (hmin (dq_mem h k))

/-- The event "a zero in `[s,t]`". -/
def Zev (X : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (h : s ≤ t) : Set Ω := {ω | ∀ n : ℕ, ∃ k, |X (dq h k) ω| < 1 / ((n : ℝ) + 1)}

theorem measurableSet_Zev (hX : ∀ t, Measurable[𝓕 t] (X t)) {s t : ℝ≥0} (h : s ≤ t) : MeasurableSet[𝓕 t] (Zev X h) := by
  have : Zev X h = ⋂ n : ℕ, ⋃ k, {ω | |X (dq h k) ω| < 1 / ((n : ℝ) + 1)} := by ext ω; simp [Zev]
  rw [this]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
  exact measurableSet_lt (continuous_abs.measurable.comp ((hX _).mono (𝓕.mono (dq_mem h k).2) le_rfl)) measurable_const

namespace Bes

omit [IsProbabilityMeasure P] in
/-- **The next zero after a fixed time is almost surely a stopping time.** -/
theorem exists_next (h : Bes 𝓕 a B X P) (q : ℝ≥0) : ∃ D : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (D ω : WithTop ℝ≥0)) ∧
    ∀ᵐ ω ∂P, D ω = Lev.next {t | X t ω = 0} q := by
  classical
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 (h.aeC.and h.unb))
  have hN : ∀ ω ∉ N, Continuous (X · ω) ∧ ¬ BddAbove {t | X t ω = 0} := fun ω hω => by_contra fun h' => hω (h1 h')
  have spec : ∀ ω ∉ N, X (Lev.next {t | X t ω = 0} q) ω = 0 ∧ q ≤ Lev.next {t | X t ω = 0} q := fun ω hω =>
    next_mem (isClosed_eq (hN ω hω).1 continuous_const) (hN ω hω).2 q
  refine ⟨fun ω => if ω ∈ N then q else Lev.next {t | X t ω = 0} q, fun t => ?_, ?_⟩
  · simp only [WithTop.coe_le_coe]
    rcases lt_or_ge t q with ht | ht
    · convert MeasurableSet.empty using 1
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      have : (if ω ∈ N then q else Lev.next {t | X t ω = 0} q) ≤ t := hω
      split_ifs at this with hn
      · exact this.not_gt ht
      · exact ((spec ω hn).2.trans this).not_gt ht
    · have hNm : MeasurableSet[𝓕 t] N := 𝓕.mono zero_le _ (h.null N h2 h3)
      convert hNm.union (measurableSet_Zev h.adapted ht) using 1
      ext ω
      by_cases hn : ω ∈ N
      · simp [hn, ht]
      · simp only [mem_ofPred_eq, hn, ite_false, mem_union, false_or]
        rw [show ω ∈ Zev X ht ↔ _ from (zero_iff (hN ω hn).1 ht).symm]
        exact ⟨fun hle => ⟨_, ⟨(spec ω hn).2, hle⟩, (spec ω hn).1⟩, fun ⟨u, hu, h0⟩ => (next_le h0 hu.1).trans hu.2⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω
    simp only [hω, ite_false]

end Bes

end MoT.S04B3A
