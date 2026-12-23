import IGBlueprint.Lib.N47_2FinLawPrdPin

/-!
# Node 47.2, step `LawStep`: the relation `Pin` is Borel

`meas_in`: a walk stays in the half-plane between two times. `meas_lim`: the secants to the end of a walk. `meas_pin`: the pins.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [MeasurableSpace Ω] {C : Ω → Cod} {W : Ω → Curve} {t t' : Ω → ℝ} {G : Set Ω}

theorem mem_half_iff {p : Sph} : p ∈ half ↔ 0 < Metric.infDist p halfᶜ := by
  have hne : (halfᶜ : Set Sph).Nonempty := ⟨pole, N17_2Comp.pole_not_mem_half⟩
  rw [← N17_2Far.isOpen_half.isClosed_compl.notMem_iff_infDist_pos hne, notMem_compl_iff]

/-- **The walk between the two times.** -/
theorem meas_in (hG : MeasurableSet G) (hW : Measurable W) (ht : Measurable t) (ht' : Measurable t') (h : ∀ ω ∈ G, t ω < t' ω) :
    MeasurableSet {ω | ω ∈ G ∧ ∀ r ∈ Icc (t ω) (t' ω), (W ω).run r ∈ half} := by
  have h1 := meas_open hG (g := fun ω ρ => Metric.infDist ((W ω).run (sc (t ω) (t' ω) ρ)) halfᶜ)
    (fun ρ => (Metric.continuous_infDist_pt _).measurable.comp (meas_rn hW (meas_sc ht ht' ρ)))
    (fun ω _ => ((Metric.continuous_infDist_pt _).comp (run_sc_cont _ _ _)).continuousOn)
  have h2 : MeasurableSet {ω | (W ω).run (t' ω) ∈ half} := (meas_rn hW ht') N17_2Far.isOpen_half.measurableSet
  refine (h1.inter h2).congr ?_
  ext ω
  constructor
  · rintro ⟨⟨hω, a⟩, b⟩
    refine ⟨hω, fun r hr => ?_⟩
    rcases hr.2.lt_or_eq with h3 | h3
    · obtain ⟨ρ, hρ, rfl⟩ := sc_surj (h ω hω) ⟨hr.1, h3⟩
      exact mem_half_iff.2 (a ρ hρ)
    · rw [h3]; exact b
  · rintro ⟨hω, a⟩
    exact ⟨⟨hω, fun ρ hρ => mem_half_iff.1 (a _ (Ico_subset_Icc_self (sc_mem (h ω hω) hρ)))⟩, a _ ⟨(h ω hω).le, le_rfl⟩⟩

/-- **The secants to the end of the walk.** -/
theorem meas_lim (hC : Measurable C) : MeasurableSet {ω | ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), (C ω).th r ∈ Ioo (-ε) (π + ε)} := by
  have e : {ω | ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), (C ω).th r ∈ Ioo (-ε) (π + ε)} = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ p : ℚ,
      {ω | (p : ℝ) ∈ Ioo (tm m) 1 → (C ω).th p ∈ Icc (-(1 / ((n : ℝ) + 1))) (π + 1 / ((n : ℝ) + 1))} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h n
      obtain ⟨a, ha, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (h (1 / ((n : ℝ) + 1)) (by positivity))
      obtain ⟨m, hm⟩ := exists_tm ha
      exact ⟨m, fun p hp => Ioo_subset_Icc_self (h1 ⟨hm.trans hp.1, hp.2⟩)⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      have h0 : max (tm m) 0 < 1 := max_lt (tm_lt m) one_pos
      filter_upwards [Ioo_mem_nhdsLT h0] with r hr
      have hr0 : r ∈ Ico (0 : ℝ) 1 := ⟨((le_max_right _ _).trans_lt hr.1).le, hr.2⟩
      have hr1 : tm m < r := (le_max_left _ _).trans_lt hr.1
      -- the value is a limit of values at rational times
      have h2 : ContinuousWithinAt (C ω).th (Ioo r 1) r := ((C ω).th_cont r hr0).mono fun x hx => ⟨hr0.1.trans hx.1.le, hx.2⟩
      have h3 : (C ω).th r ∈ Icc (-(1 / ((n : ℝ) + 1))) (π + 1 / ((n : ℝ) + 1)) := by
        by_contra h4
        have h5 : ∀ᶠ x in 𝓝[Ioo r 1] r, (C ω).th x ∉ Icc (-(1 / ((n : ℝ) + 1))) (π + 1 / ((n : ℝ) + 1)) :=
          h2.eventually_mem (isClosed_Icc.isOpen_compl.mem_nhds h4)
        rw [nhdsWithin_Ioo_eq_nhdsGT hr.2] at h5
        obtain ⟨b, hb, h6⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h5.and (Ioo_mem_nhdsGT hr.2))
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show r < b from hb)
        obtain ⟨h7, h8⟩ := h6 ⟨hp1, hp2⟩
        exact h7 (hm p ⟨hr1.trans h8.1, h8.2⟩)
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun p => ?_
  by_cases hp : (p : ℝ) ∈ Ioo (tm m) 1
  · simp only [hp, true_imp_iff]; exact (meas_th hC measurable_const) measurableSet_Icc
  · simp only [hp, false_imp_iff]; exact MeasurableSet.univ

/-- **The pins form a Borel set.** -/
theorem meas_pin {L R : Ω → Curve} (hL : Measurable L) (hR : Measurable R) (hC : Measurable C) : MeasurableSet {ω | Pin (L ω) (R ω) (C ω)} := by
  have mt : Measurable fun ω => (C ω).t := hC.snd.snd.snd.snd.fst
  have mt' : Measurable fun ω => (C ω).t' := hC.snd.snd.snd.snd.snd.fst
  have mx : Measurable fun ω => (C ω).x := hC.snd.snd.snd.snd.snd.snd.fst
  have my : Measurable fun ω => (C ω).y := hC.snd.snd.snd.snd.snd.snd.snd
  have mxc : Measurable fun ω => (((C ω).x : ℝ) : ℂ) := Complex.measurable_ofReal.comp mx
  have myc : Measurable fun ω => (((C ω).y : ℝ) : ℂ) := Complex.measurable_ofReal.comp my
  have mp : Measurable pt := OnePoint.continuous_coe.measurable
  have key : ∀ s : Side, MeasurableSet {ω | let W := s.select (L ω) (R ω)
      0 ≤ (C ω).t ∧ (C ω).t < (C ω).t' ∧ (C ω).t' < 1 ∧ (C ω).x ∈ s.ray ∧ (C ω).y ∈ s.ray ∧
      (∀ r ∈ Icc (C ω).t (C ω).t', W.run r ∈ half) ∧ W.run (C ω).t = pt ((C ω).f (C ω).x) ∧ W.run (C ω).t' = pt ((C ω).f (C ω).y) ∧
      (∀ r ∈ Ico (C ω).t' 1, ArgOf ((C ω).th r) (value (W.run r) - value (W.run (C ω).t))) ∧
      (∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), (C ω).th r ∈ Ioo (-ε) (π + ε)) ∧
      (C ω).th (C ω).t' = (C ω).tn (C ω).x (C ω).y + s.select π 0} := fun s => by
    have mW : Measurable fun ω => s.select (L ω) (R ω) := by cases s; exacts [hL, hR]
    have hray : MeasurableSet s.ray := (N14_1.isOpen_ray s).measurableSet
    set G : Set Ω := {ω | 0 ≤ (C ω).t} ∩ {ω | (C ω).t < (C ω).t'} ∩ {ω | (C ω).t' < 1} with hG
    have mG : MeasurableSet G := ((measurableSet_le measurable_const mt).inter (measurableSet_lt mt mt')).inter (measurableSet_lt mt' measurable_const)
    have m1 := meas_in mG mW mt mt' fun ω hω => hω.1.2
    have m2 := meas_secants (G := G ∩ {ω | (s.select (L ω) (R ω)).run (C ω).t ∈ half})
      (mG.inter ((meas_rn mW mt) N17_2Far.isOpen_half.measurableSet)) hC mW mt mt'
      (fun ω hω => ⟨hω.1.1.1.trans hω.1.1.2.le, hω.1.2⟩) fun ω hω => hω.2
    have m3 : MeasurableSet {ω | (s.select (L ω) (R ω)).run (C ω).t = pt ((C ω).f (C ω).x)} :=
      measurableSet_eq_fun (meas_rn mW mt) (mp.comp (meas_f hC mxc))
    have m4 : MeasurableSet {ω | (s.select (L ω) (R ω)).run (C ω).t' = pt ((C ω).f (C ω).y)} :=
      measurableSet_eq_fun (meas_rn mW mt') (mp.comp (meas_f hC myc))
    have m5 : MeasurableSet {ω | (C ω).th (C ω).t' = (C ω).tn (C ω).x (C ω).y + s.select π 0} :=
      measurableSet_eq_fun (meas_th hC mt') ((meas_tn hC mxc myc).add_const _)
    refine ((((((mx hray).inter (my hray)).inter m1).inter m2).inter (m3.inter m4)).inter ((meas_lim hC).inter m5)).congr ?_
    ext ω
    constructor
    · rintro ⟨⟨⟨⟨⟨a4, a5⟩, a1, a6⟩, a2, a9⟩, a7, a8⟩, a10, a11⟩
      exact ⟨a1.1.1, a1.1.2, a1.2, a4, a5, a6, a7, a8, a9, a10, a11⟩
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
      exact ⟨⟨⟨⟨⟨a4, a5⟩, ⟨⟨a1, a2⟩, a3⟩, a6⟩, ⟨⟨⟨a1, a2⟩, a3⟩, a6 _ ⟨le_rfl, a2.le⟩⟩, a9⟩, a7, a8⟩, a10, a11⟩
  refine ((key .left).union (key .right)).congr ?_
  ext ω
  constructor
  · rintro (h | h); exacts [⟨.left, h⟩, ⟨.right, h⟩]
  · rintro ⟨s, h⟩; cases s; exacts [Or.inl h, Or.inr h]

end IGBlueprint.Lib.N47_2FinLaw
