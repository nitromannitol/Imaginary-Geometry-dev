import IGBlueprint.Lib.S2_N11_4MiddleTest
import IGBlueprint.Lib.N37_4FinBnkB

/-! # Node 11.4, the measurable choice (1): zeros on a compact set, and the first hit of a closed set which depends on a parameter

A nonnegative function, measurable in the parameter and continuous on a compact space, has a zero for a measurable set of parameters.  So the first
hit of `{p | ∃ k, g a k = p ∧ h a k = 0}`, and the curve cut there, are measurable in the parameter and the curve. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Tch

open MeasureTheory Set Filter Topology
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

variable {α : Type} [MeasurableSpace α]

/-- To have a zero on a compact space is a measurable event. -/
theorem meas_zero {K : Type} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K] {G : α → K → ℝ} (h0 : ∀ a k, 0 ≤ G a k)
    (hm : ∀ k, Measurable fun a => G a k) (hc : ∀ a, Continuous (G a)) : MeasurableSet {a | ∃ k, G a k = 0} := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense K
  have e : {a | ∃ k, G a k = 0} = ⋂ n : ℕ, ⋃ k ∈ S, {a | G a k < 1 / ((n : ℝ) + 1)} := by
    ext a
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | G a k < 1 / ((n : ℝ) + 1)} := isOpen_lt (hc a) continuous_const
      obtain ⟨k', h1, h2⟩ := hd.inter_open_nonempty _ ho ⟨k, by
        show G a k < 1 / ((n : ℝ) + 1)
        rw [hk]; positivity⟩
      exact ⟨k', h2, h1⟩
    · intro h
      obtain ⟨k₀, -, -⟩ := h 0
      obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMinOn ⟨k₀, mem_univ _⟩ (hc a).continuousOn
      refine ⟨k, le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (h0 a k)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨k', -, h1⟩ := h n
      rw [zero_add]
      exact (hk (mem_univ k')).trans_lt (h1.trans hn)
  rw [e]
  exact .iInter fun n => .biUnion hS fun k _ => measurableSet_lt (hm k) measurable_const

/-! ## Curves -/

theorem meas_ofRaw : Measurable Curve.ofRaw := CurveBorel.continuous_ofRaw.measurable

/-- A family of paths, measurable at each time, is a measurable family of curves. -/
theorem meas_ofFun {f : α → ℝ → Sph} (hm : ∀ u : I, Measurable fun a => f a u) (hc : ∀ a, ContinuousOn (f a) unitInterval) :
    Measurable fun a => Curve.ofFun (f a) := by
  set p : α → RawCurve := fun a => ⟨fun u => f a u, (hc a).comp_continuous continuous_subtype_val fun u => u.2⟩ with hp
  have h1 : Measurable p := ContinuousMap.measurable_iff_eval.2 hm
  have e : (fun a => Curve.ofFun (f a)) = fun a => Curve.ofRaw (p a) := funext fun a => (N17_2Chart.ofFun_eq fun u => rfl)
  rw [e]
  exact meas_ofRaw.comp h1

theorem meas_run {c : α → Curve} (hc : Measurable c) (u : I) : Measurable fun a => (c a).run u := by
  have e : (fun a => (c a).run u) = fun a => (c a).rep u := funext fun a => N17_2Chart.run_coe _ u
  rw [e]
  exact (ContinuousMap.measurable_eval u).comp (CurveRepMeasurable.measurable_rep.comp hc)

/-- The image of a measurable curve under a measurable family of continuous maps. -/
theorem meas_map {K : Set Sph} {φ : α → Sph → Sph} (hφ : Measurable fun p : α × Sph => φ p.1 p.2) (hφc : ∀ a, ContinuousOn (φ a) K)
    {c : α → Curve} (hc : Measurable c) (hK : ∀ a, (c a).trace ⊆ K) : Measurable fun a => (c a).map (φ a) :=
  meas_ofFun (f := fun a t => φ a ((c a).run t)) (fun u => hφ.comp (measurable_id.prodMk (meas_run hc u)))
    fun a => (hφc a).comp (N1_2.continuousOn_run _) fun t ht => hK a ⟨t, ht, rfl⟩

/-! ## First hits -/

section Hit

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K] {g : α → K → Sph} {h : α → K → ℝ}

/-- To meet the image of a compact set is a measurable event. -/
theorem meas_meet {L : Type} [TopologicalSpace L] [CompactSpace L] [SecondCountableTopology L] {q : α → L → Sph}
    (hq : ∀ l, Measurable fun a => q a l) (hqc : ∀ a, Continuous (q a))
    (hg : ∀ k, Measurable fun a => g a k) (hgc : ∀ a, Continuous (g a)) (h0 : ∀ a k, 0 ≤ h a k)
    (hh : ∀ k, Measurable fun a => h a k) (hhc : ∀ a, Continuous (h a)) :
    MeasurableSet {a | ∃ l k, g a k = q a l ∧ h a k = 0} := by
  have h1 := meas_zero (K := L × K) (G := fun a p => dist (g a p.2) (q a p.1) + h a p.2) (fun a p => add_nonneg dist_nonneg (h0 a _))
    (fun p => ((hg p.2).dist (hq p.1)).add (hh p.2))
    (fun a => (((hgc a).comp continuous_snd).dist ((hqc a).comp continuous_fst)).add ((hhc a).comp continuous_snd))
  have e : {a | ∃ l k, g a k = q a l ∧ h a k = 0} = {a | ∃ p : L × K, dist (g a p.2) (q a p.1) + h a p.2 = 0} := by
    ext a
    constructor
    · rintro ⟨l, k, h2, h3⟩
      exact ⟨(l, k), by show dist (g a k) (q a l) + h a k = 0; rw [h2, h3, dist_self, add_zero]⟩
    · rintro ⟨⟨l, k⟩, h2⟩
      have h3 := (add_eq_zero_iff_of_nonneg dist_nonneg (h0 a k)).1 h2
      exact ⟨l, k, dist_eq_zero.1 h3.1, h3.2⟩
  rw [e]
  exact h1

omit [MeasurableSpace α] [SecondCountableTopology K] in
theorem closed_hit (hgc : ∀ a, Continuous (g a)) (hhc : ∀ a, Continuous (h a)) (a : α) : IsClosed {p | ∃ k, g a k = p ∧ h a k = 0} := by
  have e : {p | ∃ k, g a k = p ∧ h a k = 0} = g a '' {k | h a k = 0} := by
    ext p
    exact ⟨fun ⟨k, h1, h2⟩ => ⟨k, h2, h1⟩, fun ⟨k, h2, h1⟩ => ⟨k, h1, h2⟩⟩
  rw [e]
  exact ((isClosed_eq (hhc a) continuous_const).isCompact.image (hgc a)).isClosed

/-- The first hit of a closed set which depends measurably on the parameter. -/
theorem meas_firstTime (hg : ∀ k, Measurable fun a => g a k) (hgc : ∀ a, Continuous (g a)) (h0 : ∀ a k, 0 ≤ h a k)
    (hh : ∀ k, Measurable fun a => h a k) (hhc : ∀ a, Continuous (h a)) {c : α → Curve} (hc : Measurable c) :
    Measurable fun a => (c a).firstTime {p | ∃ k, g a k = p ∧ h a k = 0} := by
  refine measurable_of_Iic fun s => ?_
  by_cases h1 : 1 ≤ s
  · have e : (fun a => (c a).firstTime {p | ∃ k, g a k = p ∧ h a k = 0}) ⁻¹' Iic s = univ :=
      eq_univ_of_forall fun a => (N4_1.firstTime_mem _ _).2.trans h1
    rw [e]
    exact .univ
  by_cases h2 : s < 0
  · have e : (fun a => (c a).firstTime {p | ∃ k, g a k = p ∧ h a k = 0}) ⁻¹' Iic s = ∅ :=
      eq_empty_of_forall_notMem fun a ha => absurd ((N4_1.firstTime_mem (c a) _).1.trans ha) (not_le.2 h2)
    rw [e]
    exact .empty
  have hsI : s ∈ I := ⟨not_lt.1 h2, (not_le.1 h1).le⟩
  set b : I := ⟨s, hsI⟩
  have h3 := meas_meet (L := I) (q := fun a u => (c a).rep (b * u)) (fun u =>
      (ContinuousMap.measurable_eval (b * u)).comp (CurveRepMeasurable.measurable_rep.comp hc))
    (fun a => (c a).rep.continuous.comp (continuous_const.mul continuous_id)) hg hgc h0 hh hhc
  convert h3 using 1
  ext a
  constructor
  · intro ha
    have h4 := (N5_4Fin.firstTime_hit (closed_hit hgc hhc a) (c a)).2.resolve_right fun h => h1 (h ▸ ha)
    set τ := (c a).firstTime {p | ∃ k, g a k = p ∧ h a k = 0}
    have hτ : τ ∈ I := N4_1.firstTime_mem _ _
    obtain ⟨k, hk, hk'⟩ := h4
    rcases hsI.1.eq_or_lt with h5 | h5
    · have h6 : τ = 0 := le_antisymm (h5 ▸ ha) hτ.1
      refine ⟨0, k, ?_, hk'⟩
      rw [hk, h6]
      have : b * 0 = 0 := mul_zero _
      rw [this]
      exact N17_2Chart.run_coe (c a) 0
    · have h6 : τ / s ∈ I := ⟨div_nonneg hτ.1 hsI.1, (div_le_one h5).2 ha⟩
      refine ⟨⟨τ / s, h6⟩, k, ?_, hk'⟩
      rw [hk]
      have h7 : b * ⟨τ / s, h6⟩ = ⟨τ, hτ⟩ := Subtype.ext (mul_div_cancel₀ _ h5.ne')
      rw [h7]
      exact N17_2Chart.run_coe (c a) ⟨τ, hτ⟩
  · rintro ⟨u, k, hk, hk'⟩
    have hr : (c a).run (b * u : I) ∈ {p | ∃ k, g a k = p ∧ h a k = 0} := ⟨k, hk.trans (N17_2Chart.run_coe (c a) _).symm, hk'⟩
    refine (N4_1.firstTime_le (b * u).2 hr).trans ?_
    exact mul_le_of_le_one_right hsI.1 u.2.2

/-- The curve, cut at its first hit. -/
theorem meas_through (hg : ∀ k, Measurable fun a => g a k) (hgc : ∀ a, Continuous (g a)) (h0 : ∀ a k, 0 ≤ h a k)
    (hh : ∀ k, Measurable fun a => h a k) (hhc : ∀ a, Continuous (h a)) {c : α → Curve} (hc : Measurable c) {V : α → Set Sph}
    (hV : ∀ a, V a = {p | ∃ k, g a k = p ∧ h a k = 0}) : Measurable fun a => (c a).through (V a) := by
  simp only [hV]
  exact CurveMeas.measurable_part.comp (hc.prodMk (measurable_const.prodMk (meas_firstTime hg hgc h0 hh hhc hc)))

end Hit

end IGBlueprint.Lib.N11_4Tch
