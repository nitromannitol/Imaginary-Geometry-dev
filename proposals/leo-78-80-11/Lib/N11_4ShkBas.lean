import IGBlueprint.Lib.N11_4SchCnd
import IGBlueprint.Lib.N11_4RgdLaw
import IGBlueprint.Lib.N36_3Order
import IGBlueprint.Lib.N8_3Slices

/-! # Node 11.4, `KerStep`: Borel conditions on curves

`meas_prefix`: to be a beginning of a second curve is a Borel condition (the time is the quotient of the lengths). `begin_iff`: a beginning on the wall or on a
second curve after which the curve avoids an open set exists iff the part up to the LAST visit is one; so this is Borel (`meas_begin`), not only analytic.
`meas_openDisj`, `meas_meet`: the inner part of a curve misses a closed part of a second one; two curves meet at the start only. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_3Fin (I0 I1)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

variable {a c d C : Curve} {Z R : Set Sph}

/-! ### Beginnings -/

theorem run_const (h : Lc c = 0) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) : c.run u = c.run v := by
  by_contra hne
  exact (N36_3.Lc_pos_of_nontrivial (c := c) ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hne⟩).ne' h

theorem part_const (h : Lc c = 0) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : c.part s t = c := by
  conv_rhs => rw [← StrongMarkov.part_zero_one' c]
  show Curve.ofFun _ = Curve.ofFun _
  refine N1_2.ofFun_congr fun u hu => run_const h ?_ ?_
  · have : s + (t - s) * u = (1 - u) * s + u * t := by ring
    rw [this]
    exact (convex_Icc (0:ℝ) 1) hs ht (by linarith [hu.2]) hu.1 (by ring)
  · simpa using hu

theorem prefix_iff : d.Prefix C ↔ (0 < Lc C ∧ Lc d / Lc C ∈ I ∧ C.part 0 (Lc d / Lc C) = d) ∨ (Lc C = 0 ∧ d = C) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases (Lc_nonneg C).lt_or_eq with h | h
    · have e : Lc (C.part 0 t) / Lc C = t := by rw [Lc_part C ht, mul_div_cancel_right₀ _ h.ne']
      rw [e]; exact Or.inl ⟨h, ht, rfl⟩
    · exact Or.inr ⟨h.symm, part_const h.symm I0 ht⟩
  · rintro (⟨-, h, e⟩ | ⟨-, rfl⟩)
    · exact ⟨_, h, e⟩
    · exact ⟨1, I1, StrongMarkov.part_zero_one' d⟩

/-- **To be a beginning is a Borel condition on two curves.** -/
theorem meas_prefix : MeasurableSet {x : Curve × Curve | x.1.Prefix x.2} := by
  have m1 : Measurable fun x : Curve × Curve => Lc x.1 / Lc x.2 := (measurable_Lc.comp measurable_fst).div (measurable_Lc.comp measurable_snd)
  have m2 : Measurable fun x : Curve × Curve => x.2.part 0 (Lc x.1 / Lc x.2) := N11_4Sdy.meas_part₀ measurable_snd m1
  have l1 : Measurable fun x : Curve × Curve => Lc x.2 := measurable_Lc.comp measurable_snd
  have s1 : MeasurableSet {x : Curve × Curve | 0 < Lc x.2} := measurableSet_lt measurable_const l1
  have s2 : MeasurableSet {x : Curve × Curve | Lc x.1 / Lc x.2 ∈ I} := m1 measurableSet_Icc
  have s3 : MeasurableSet {x : Curve × Curve | x.2.part 0 (Lc x.1 / Lc x.2) = x.1} := measurableSet_curve_eq m2 measurable_fst
  have s4 : MeasurableSet {x : Curve × Curve | Lc x.2 = 0} := measurableSet_eq_fun l1 measurable_const
  have s5 : MeasurableSet {x : Curve × Curve | x.1 = x.2} := measurableSet_curve_eq measurable_fst measurable_snd
  have e : {x : Curve × Curve | x.1.Prefix x.2} = ({x | 0 < Lc x.2} ∩ ({x | Lc x.1 / Lc x.2 ∈ I} ∩ {x | x.2.part 0 (Lc x.1 / Lc x.2) = x.1})) ∪
      ({x | Lc x.2 = 0} ∩ {x | x.1 = x.2}) := by
    ext x
    rw [mem_ofPred_eq, prefix_iff]
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  exact (s1.inter (s2.inter s3)).union (s4.inter s5)

theorem off_iff : (d.Prefix a ∧ Disjoint (a.after d).trace Z) ↔ ∃ t ∈ I, a.part 0 t = d ∧ ∀ r ∈ Icc t 1, a.run r ∉ Z := by
  have tr : ∀ {t : ℝ}, t ∈ I → ((∀ r ∈ Icc t 1, a.run r ∉ Z) ↔ Disjoint (a.part t 1).trace Z) := fun {t} ht => by
    rw [N15_1.trace_part a ht.1 ht.2 le_rfl]
    constructor
    · intro h; refine disjoint_left.2 ?_; rintro _ ⟨r, hr, rfl⟩ hz; exact h r hr hz
    · intro h r hr hz; exact disjoint_left.1 h ⟨r, hr, rfl⟩ hz
  constructor
  · rintro ⟨⟨t, ht, e⟩, h⟩
    obtain ⟨t', ht', e1, e2⟩ : ∃ t ∈ I, a.part 0 t = d ∧ a.part t 1 = a.after d := Classical.epsilon_spec (p := fun c => ∃ t ∈ I, a.part 0 t = d ∧ a.part t 1 = c) ⟨_, t, ht, e, rfl⟩
    exact ⟨t', ht', e1, (tr ht').2 (e2 ▸ h)⟩
  · rintro ⟨t, ht, e, h⟩
    refine ⟨⟨t, ht, e⟩, ?_⟩
    obtain ⟨t', ht', e1, e2⟩ : ∃ t ∈ I, a.part 0 t = d ∧ a.part t 1 = a.after d := Classical.epsilon_spec (p := fun c => ∃ t ∈ I, a.part 0 t = d ∧ a.part t 1 = c) ⟨_, t, ht, e, rfl⟩
    rw [← e2]
    rcases (Lc_nonneg a).lt_or_eq with h0 | h0
    · have h1 := congrArg Lc (e1.trans e.symm)
      rw [Lc_part a ht', Lc_part a ht] at h1
      rw [mul_right_cancel₀ h0.ne' h1]
      exact (tr ht).1 h
    · refine (tr ht').1 fun r hr => ?_
      rw [run_const h0.symm ⟨ht'.1.trans hr.1, hr.2⟩ I1]
      exact h 1 ⟨ht.2, le_rfl⟩

/-! ### The last visit of an open set -/

/-- The last time at which the curve is in `Z` (0 if there is none). -/
def lst (Z : Set Sph) (a : Curve) : ℝ := sSup (insert 0 {t ∈ I | a.run t ∈ Z})

theorem lst_bdd : BddAbove (insert 0 {t ∈ I | a.run t ∈ Z}) := ⟨1, by rintro t (rfl | h); exacts [zero_le_one, h.1.2]⟩

theorem lst_mem : lst Z a ∈ I := ⟨le_csSup lst_bdd (Or.inl rfl), csSup_le ⟨0, Or.inl rfl⟩ (by rintro t (rfl | h); exacts [zero_le_one, h.1.2])⟩

theorem lst_le {q : ℝ} (hq : 0 ≤ q) : lst Z a ≤ q ↔ ∀ r ∈ I, q < r → a.run r ∉ Z := by
  constructor
  · intro h r hr hqr hz
    exact absurd ((le_csSup lst_bdd (Or.inr ⟨hr, hz⟩)).trans h) (not_le.2 hqr)
  · intro h
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro t (rfl | ht)
    · exact hq
    · by_contra hn; exact h t ht.1 (not_le.1 hn) ht.2

theorem run_rat (hZ : IsOpen Z) {q r : ℝ} (hqr : q < r) (hz : a.run r ∈ Z) : ∃ s : ℚ, q < s ∧ (s:ℝ) < r ∧ a.run s ∈ Z := by
  have h1 : ∀ᶠ s in 𝓝[<] r, a.run s ∈ Z := nhdsWithin_le_nhds ((N17_2Window.continuous_run a).continuousAt.eventually_mem (hZ.mem_nhds hz))
  obtain ⟨l, hl, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hqr).1 (h1.and (Ioo_mem_nhdsLT hqr))
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show l < r from hl)
  exact ⟨s, (hs ⟨hs1, hs2⟩).2.1, hs2, (hs ⟨hs1, hs2⟩).1⟩

theorem meas_lst (hZ : IsOpen Z) : Measurable (lst Z) := by
  refine measurable_of_Iic fun q => ?_
  rcases lt_or_ge q 0 with hq | hq
  · rw [show lst Z ⁻¹' Iic q = ∅ from eq_empty_of_forall_notMem fun a ha => absurd (lst_mem.1.trans ha) (not_le.2 hq)]
    exact MeasurableSet.empty
  · have e : lst Z ⁻¹' Iic q = ⋂ s : ℚ, ⋂ _ : (s:ℝ) ∈ I ∧ q < s, {a : Curve | a.run s ∉ Z} := by
      ext a
      simp only [mem_iInter, mem_preimage, mem_Iic, mem_ofPred_eq, lst_le hq]
      constructor
      · exact fun h s hs => h s hs.1 hs.2
      · intro h r hr hqr hz
        obtain ⟨s, h1, h2, h3⟩ := run_rat hZ hqr hz
        exact h s ⟨⟨hq.trans h1.le, h2.le.trans hr.2⟩, h1⟩ h3
    rw [e]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => (measurable_run _ hZ.measurableSet).compl

/-- **A beginning with a closed property after which the curve avoids an open set**: the shortest one ends with the last visit. -/
theorem begin_iff (hZ : IsOpen Z) (fl tw : Prop) :
    (∃ d, d.Prefix a ∧ Disjoint (a.after d).trace Z ∧ (fl → d.trace ⊆ R) ∧ (tw → d.Prefix C)) ↔
      a.run 1 ∉ Z ∧ (fl → (a.part 0 (lst Z a)).trace ⊆ R) ∧ (tw → (a.part 0 (lst Z a)).Prefix C) := by
  have hl := lst_mem (Z := Z) (a := a)
  constructor
  · rintro ⟨d, h1, h2, h3, h4⟩
    obtain ⟨t, ht, rfl, h⟩ := off_iff.1 ⟨h1, h2⟩
    have hle : lst Z a ≤ t := (lst_le ht.1).2 fun r hr htr => h r ⟨htr.le, hr.2⟩
    have hp := StrongMarkov.prefix_part (c := a) hl ht hle
    refine ⟨h 1 ⟨ht.2, le_rfl⟩, fun hf => ?_, fun hw => StrongMarkov.prefix_trans hp (h4 hw)⟩
    refine subset_trans ?_ (h3 hf)
    rw [N15_1.trace_part a le_rfl hl.1 hl.2, N15_1.trace_part a le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc_right hle)
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ r ∈ Icc (lst Z a) 1, a.run r ∉ Z := by
      intro r hr hz
      have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun e => h1 (e ▸ hz)
      have h5 : ∀ᶠ s in 𝓝[>] r, a.run s ∈ Z := nhdsWithin_le_nhds ((N17_2Window.continuous_run a).continuousAt.eventually_mem (hZ.mem_nhds hz))
      obtain ⟨s, h6, h7⟩ := (h5.and (Ioo_mem_nhdsGT hr1)).exists
      exact (lst_le hl.1).1 le_rfl s ⟨(hl.1.trans hr.1).trans h7.1.le, h7.2.le⟩ (hr.1.trans_lt h7.1) h6
    obtain ⟨h4, h5⟩ := off_iff.2 ⟨_, hl, rfl, key⟩
    exact ⟨_, h4, h5, h2, h3⟩

/-- The pairs `(C, a)` for which `a` has a beginning on `R` and on `C`, after which it avoids `Z`. -/
theorem meas_begin (hZ : IsOpen Z) (hR : IsClosed R) (fl tw : Prop) :
    MeasurableSet {z : Curve × Curve | ∃ d, d.Prefix z.2 ∧ Disjoint (z.2.after d).trace Z ∧ (fl → d.trace ⊆ R) ∧ (tw → d.Prefix z.1)} := by
  have m1 : Measurable fun z : Curve × Curve => z.2.part 0 (lst Z z.2) := N11_4Sdy.meas_part₀ measurable_snd ((meas_lst hZ).comp measurable_snd)
  have h1 : MeasurableSet {z : Curve × Curve | z.2.run 1 ∉ Z} := (((measurable_run 1).comp measurable_snd) hZ.measurableSet).compl
  have h2 : MeasurableSet {z : Curve × Curve | fl → (z.2.part 0 (lst Z z.2)).trace ⊆ R} := (MeasurableSet.const fl).imp (m1 (measurableSet_trace_sub hR))
  have h3 : MeasurableSet {z : Curve × Curve | tw → (z.2.part 0 (lst Z z.2)).Prefix z.1} := (MeasurableSet.const tw).imp ((m1.prodMk measurable_fst) meas_prefix)
  have e : {z : Curve × Curve | ∃ d, d.Prefix z.2 ∧ Disjoint (z.2.after d).trace Z ∧ (fl → d.trace ⊆ R) ∧ (tw → d.Prefix z.1)} =
      {z | z.2.run 1 ∉ Z} ∩ ({z | fl → (z.2.part 0 (lst Z z.2)).trace ⊆ R} ∩ {z | tw → (z.2.part 0 (lst Z z.2)).Prefix z.1}) := by
    ext z
    rw [mem_ofPred_eq, begin_iff hZ fl tw]
    simp only [mem_inter_iff, mem_ofPred_eq]
  rw [e]
  exact h1.inter (h2.inter h3)

/-! ### Two curves -/

theorem meas_disjIn {K : Set Sph} (hK : IsClosed K) : MeasurableSet {x : Curve × Curve | Disjoint x.1.trace (x.2.trace ∩ K)} := by
  have h1 : IsClosed {y : Sph × (Curve × Curve) | y.1 ∈ y.2.1.trace ∧ y.1 ∈ y.2.2.trace ∧ y.1 ∈ K} :=
    (N8_3.isClosed_trace_graph.preimage (f := fun y : Sph × (Curve × Curve) => (y.1, y.2.1)) (by fun_prop)).inter
      ((N8_3.isClosed_trace_graph.preimage (f := fun y : Sph × (Curve × Curve) => (y.1, y.2.2)) (by fun_prop)).inter (hK.preimage continuous_fst))
  have h2 := (isClosedMap_snd_of_compactSpace _ h1).isOpen_compl
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp h2.measurableSet
  constructor
  · intro h
    exact Set.disjoint_left.2 fun p hp hp' => h ⟨(p, x), ⟨hp, hp'⟩, rfl⟩
  · rintro h ⟨⟨p, y⟩, ⟨hp, hp'⟩, rfl⟩
    exact Set.disjoint_left.1 h hp hp'

theorem meas_openDisj {K : Set Sph} (hK : IsClosed K) : MeasurableSet {x : Curve × Curve | Disjoint x.1.openTrace (x.2.trace ∩ K)} := by
  have e : {x : Curve × Curve | Disjoint x.1.openTrace (x.2.trace ∩ K)} =
      ⋂ n : ℕ, {x | Disjoint (x.1.part (1 / ((n:ℝ) + 3)) (1 - 1 / ((n:ℝ) + 3))).trace (x.2.trace ∩ K)} := by
    ext x
    have tr : ∀ n : ℕ, (x.1.part (1 / ((n:ℝ) + 3)) (1 - 1 / ((n:ℝ) + 3))).trace = x.1.run '' N11_4Rgd.tms n := fun n => by
      have h := N11_4Rgd.tms_sub n
      exact N15_1.trace_part x.1 (h ⟨le_rfl, (N11_4Rgd.tms_lt n).le⟩).1.le (N11_4Rgd.tms_lt n).le (h ⟨(N11_4Rgd.tms_lt n).le, le_rfl⟩).2.le
    simp only [mem_iInter, mem_ofPred_eq, tr]
    constructor
    · exact fun h n => h.mono_left (image_mono (N11_4Rgd.tms_sub n))
    · intro h
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ hp
      obtain ⟨n, hn⟩ := N11_4Rgd.tms_ex ht
      exact disjoint_left.1 (h n) ⟨t, hn, rfl⟩ hp
  rw [e]
  exact MeasurableSet.iInter fun n => (((N17_2Step.measurable_part (a := fun _ => 1 / ((n:ℝ) + 3)) (b := fun _ => 1 - 1 / ((n:ℝ) + 3))
    measurable_const measurable_const).comp measurable_fst).prodMk measurable_snd) (meas_disjIn hK)

/-- A simple curve meets a second curve at its start only. -/
theorem meas_meet : MeasurableSet {x : Curve × Curve | x.1.Simple ∧ x.1.trace ∩ x.2.trace ⊆ {x.1.start}} := by
  have pos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) ∧ 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    have : (0:ℝ) ≤ n := n.cast_nonneg
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have e : {x : Curve × Curve | x.1.Simple ∧ x.1.trace ∩ x.2.trace ⊆ {x.1.start}} =
      {x | x.1.Simple} ∩ ⋂ n : ℕ, {x | Disjoint (x.1.part (1 / ((n:ℝ) + 1)) 1).trace (x.2.trace ∩ univ)} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_inter_iff, inter_univ]
    refine and_congr_right fun hs => ?_
    have tr : ∀ n : ℕ, (x.1.part (1 / ((n:ℝ) + 1)) 1).trace = x.1.run '' Icc (1 / ((n:ℝ) + 1)) 1 := fun n =>
      N15_1.trace_part x.1 (pos n).1.le (pos n).2 le_rfl
    simp only [tr]
    constructor
    · intro h n
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ hp
      have h1 : x.1.run t = x.1.run 0 := h ⟨⟨t, ⟨(pos n).1.le.trans ht.1, ht.2⟩, rfl⟩, hp⟩
      have := hs ⟨(pos n).1.le.trans ht.1, ht.2⟩ I0 h1
      linarith [(pos n).1, ht.1]
    · rintro h _ ⟨⟨t, ht, rfl⟩, hp⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]; rfl
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
        exact (disjoint_left.1 (h n) ⟨t, ⟨hn.le, ht.2⟩, rfl⟩ hp).elim
  rw [e]
  exact (measurable_fst N4_5I.measurableSet_simple).inter (MeasurableSet.iInter fun n =>
    (((N17_2Step.measurable_part (a := fun _ => 1 / ((n:ℝ) + 1)) (b := fun _ => 1) measurable_const measurable_const).comp measurable_fst).prodMk measurable_snd)
      (meas_disjIn isClosed_univ))

end IGBlueprint.Lib.N11_4Shk
