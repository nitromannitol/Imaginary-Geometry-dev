import IGBlueprint.Lib.N46_1ArmsUp
import IGBlueprint.Lib.N46_1PairMeas
import IGBlueprint.Lib.N46_1SampleMeas
import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.CurveBorel
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.S19
import IGBlueprint.S27Arrival
import IGBlueprint.S27Common
import IGBlueprint.S29Cones
import IGBlueprint.S43Landing
import IGBlueprint.S43Matching
import IGBlueprint.S44Order
import IGBlueprint.S40Gaps

/-! Node 46.1, `arm_order`: which of two lifted arms ends above the other is a measurable function
of their samples. The samples are increasing pieces of the arm, so they determine the last heights.
The pairs of samples of continuous arms with "not above" are an analytic set, hence null measurable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1
open IGBlueprint IGBlueprint.Lib.N4_3Rep

/-! ### The clock of an arm -/

private theorem size_zero' (a : OffRay) (ha : Continuous a.u) : a.size 0 = 0 := by
  have h := size_scale a ha one_pos (0 : unitInterval)
  rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, clock_zero] at h
  exact h

private theorem size_on' (a : OffRay) (ha : Continuous a.u) {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    a.size t = Curve.clock (armRaw a ha T) (projIcc 0 1 zero_le_one (t / T)) := by
  have h1 : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  rw [← size_scale a ha hT, projIcc_of_mem zero_le_one h1]
  show a.size t = a.size (T * (t / T))
  rw [mul_div_cancel₀ t hT.ne']

private theorem size_mono' (a : OffRay) (ha : Continuous a.u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    a.size s ≤ a.size t := by
  have hT : (0 : ℝ) < t + 1 := by linarith
  rw [size_on' a ha hT ⟨hs, by linarith⟩, size_on' a ha hT ⟨hs.trans hst, by linarith⟩]
  exact clock_mono _ (monotone_projIcc zero_le_one (div_le_div_of_nonneg_right hst hT.le))

private theorem size_hit' (a : OffRay) (ha : Continuous a.u) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : q ≤ a.size r) : ∃ t ∈ Icc 0 r, a.size t = q := by
  rcases hr.lt_or_eq with hr' | hr'
  · have hcont : ContinuousOn a.size (Icc 0 r) := by
      refine ContinuousOn.congr (f := fun t => Curve.clock (armRaw a ha r)
        (projIcc 0 1 zero_le_one (t / r))) ?_ fun t ht => size_on' a ha hr' ht
      exact ((continuous_clock _).comp
        (continuous_projIcc.comp (continuous_id.div_const r))).continuousOn
    exact intermediate_value_Icc hr hcont ⟨by rwa [size_zero' a ha], h⟩
  · refine ⟨0, ⟨le_rfl, hr⟩, le_antisymm (by rwa [size_zero' a ha]) ?_⟩
    rw [size_zero' a ha, ← size_zero' a ha, hr']
    exact h

/-- While the clock stands, the arm stands. -/
private theorem eq_of_size (a : OffRay) (ha : Continuous a.u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : a.size s = a.size t) : a.u s = a.u t := by
  rcases (hs.trans hst).lt_or_eq with ht | ht
  swap
  · rw [show s = t by linarith]
  have h1 : s / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs ht.le, (div_le_one ht).2 hst⟩
  have hc : Curve.clock (armRaw a ha t) (projIcc 0 1 zero_le_one (s / t)) =
      Curve.clock (armRaw a ha t) 1 := by
    rw [← size_on' a ha ht ⟨hs, hst⟩, h, size_eq a ha]
  have h2 := eq_of_clock_eq (armRaw a ha t)
    (show projIcc 0 1 zero_le_one (s / t) ≤ (1 : unitInterval) from
      (projIcc (0 : ℝ) 1 zero_le_one (s / t)).2.2) hc
  rw [projIcc_of_mem zero_le_one h1] at h2
  change pt (a.u (t * (s / t))) = pt (a.u (t * 1)) at h2
  rw [mul_div_cancel₀ s ht.ne', mul_one] at h2
  exact OnePoint.coe_injective h2

private theorem sample_some' (a : OffRay) (ha : Continuous a.u) {q : ℚ} {c : Curve}
    (h : a.sample q = some c) : ∃ t : ℝ, 0 ≤ t ∧ a.size t = q ∧ c = a.liftedPart t := by
  unfold OffRay.sample at h
  split_ifs at h with hex
  set S : Set ℝ := {t | 0 ≤ t ∧ a.size t = q} with hS
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  obtain ⟨t₀, ht₀⟩ : S.Nonempty := hex
  have hT : (0 : ℝ) < t₀ + 1 := by linarith [ht₀.1]
  have hcont : ContinuousOn a.size (Icc 0 (t₀ + 1)) := by
    refine ContinuousOn.congr (f := fun t => Curve.clock (armRaw a ha (t₀ + 1))
      (projIcc 0 1 zero_le_one (t / (t₀ + 1)))) ?_ fun t ht => size_on' a ha hT ht
    exact ((continuous_clock _).comp
      (continuous_projIcc.comp (continuous_id.div_const _))).continuousOn
  have hcl : IsClosed (S ∩ Icc 0 (t₀ + 1)) := by
    have e : S ∩ Icc 0 (t₀ + 1) = Icc 0 (t₀ + 1) ∩ a.size ⁻¹' {(q : ℝ)} := by
      ext t
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.1, h2⟩, h1⟩
    rw [e]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have h3 : t₀ ∈ S ∩ Icc 0 (t₀ + 1) := ⟨ht₀, ht₀.1, by linarith⟩
  have h1 : sInf (S ∩ Icc 0 (t₀ + 1)) ∈ S ∩ Icc 0 (t₀ + 1) :=
    hcl.csInf_mem ⟨t₀, h3⟩ (hbdd.mono inter_subset_left)
  have h2 : sInf S = sInf (S ∩ Icc 0 (t₀ + 1)) := by
    refine le_antisymm (csInf_le_csInf hbdd ⟨_, h1⟩ inter_subset_left)
      (le_csInf ⟨t₀, ht₀⟩ fun t ht => ?_)
    rcases le_or_gt t (t₀ + 1) with htt | htt
    · exact csInf_le (hbdd.mono inter_subset_left) ⟨ht, ht.1, htt⟩
    · exact (csInf_le (hbdd.mono inter_subset_left) h3).trans (by linarith)
  have hmem : sInf S ∈ S := h2 ▸ h1.1
  exact ⟨sInf S, hmem.1, hmem.2, (Option.some.inj h).symm⟩

/-- The arm read by its clock is a function of the samples. -/
private theorem rep_sample (a : OffRay) (ha : Continuous a.u) {q : ℚ} (hq : (0 : ℝ) < q) {c : Curve}
    (hc : a.sample q = some c) {t : ℝ} (ht : 0 ≤ t) (htq : a.size t ≤ q) :
    c.rep (projIcc 0 1 zero_le_one (a.size t / q)) = pt (a.u t) := by
  obtain ⟨T, hT0, hTq, rfl⟩ := sample_some' a ha hc
  have hT : 0 < T := by
    refine hT0.lt_of_ne fun h => ?_
    rw [← h, size_zero' a ha] at hTq
    linarith
  have hL : 0 < Curve.clock (armRaw a ha T) 1 := by rw [← size_eq a ha, hTq]; exact hq
  have he : a.liftedPart T = Curve.ofRaw (armRaw a ha T) :=
    N17_2Chart.ofFun_eq (p := armRaw a ha T) fun _ => rfl
  have low : ∀ s : ℝ, 0 ≤ s → s ≤ T →
      (a.liftedPart T).rep (projIcc 0 1 zero_le_one (a.size s / q)) = pt (a.u s) := by
    intro s hs hsT
    have h1 : s / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs hT.le, (div_le_one hT).2 hsT⟩
    have h := N1_1.rep_ofRaw_Phi hL (projIcc 0 1 zero_le_one (s / T))
    have hP : Phi (armRaw a ha T) (projIcc 0 1 zero_le_one (s / T)) =
        projIcc 0 1 zero_le_one (a.size s / q) := by
      unfold Phi
      rw [← size_on' a ha hT ⟨hs, hsT⟩, ← size_eq a ha, hTq]
    rw [hP, ← he] at h
    rw [h, projIcc_of_mem zero_le_one h1]
    show pt (a.u (T * (s / T))) = pt (a.u s)
    rw [mul_div_cancel₀ s hT.ne']
  rcases le_or_gt t T with h | h
  · exact low t ht h
  · have e : a.size T = a.size t :=
      le_antisymm (size_mono' a ha hT0 h.le) (htq.trans hTq.ge)
    rw [← e, ← eq_of_size a ha hT0 h.le e]
    exact low T hT0 le_rfl

/-! ### Two arms with the same samples -/

private def Unb (a : OffRay) : Prop := ∀ B : ℝ, ∃ s, 0 ≤ s ∧ B < (a.u s).re

private theorem size_grows (a : OffRay) (ha : Continuous a.u) (hU : Unb a) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s, t < s ∧ a.size t < a.size s := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).bddAbove_image
    (Complex.continuous_re.comp ha).continuousOn
  obtain ⟨s, hs, hsB⟩ := hU B
  have hts : t < s := by
    by_contra h
    exact absurd (hB (mem_image_of_mem _ (show s ∈ Icc 0 t from ⟨hs, not_lt.1 h⟩))) (not_le.2 hsB)
  refine ⟨s, hts, (size_mono' a ha ht hts.le).lt_of_ne fun e => ?_⟩
  have h1 := eq_of_size a ha ht hts.le e
  have h2 : (a.u t).re ≤ B := hB (mem_image_of_mem _ (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩))
  rw [h1] at h2
  linarith

private theorem transfer (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (hs : a.sample = b.sample) (hU : Unb a) {t : ℝ} (ht : 0 ≤ t) :
    ∃ t', 0 ≤ t' ∧ b.size t' = a.size t ∧ b.u t' = a.u t := by
  obtain ⟨s, hts, hss⟩ := size_grows a ha hU ht
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hss
  have h0 : 0 ≤ a.size t := (size_zero' a ha).ge.trans (size_mono' a ha le_rfl ht)
  have hq : (0 : ℝ) < q := h0.trans_lt hq1
  obtain ⟨tq, htq, htqs⟩ := size_hit' a ha hq.le (ht.trans hts.le) hq2.le
  obtain ⟨c, hc⟩ : ∃ c, a.sample q = some c := by
    unfold OffRay.sample
    rw [if_pos ⟨tq, htq.1, htqs⟩]
    exact ⟨_, rfl⟩
  have hc' : b.sample q = some c := hs ▸ hc
  obtain ⟨T, hT0, hTq, -⟩ := sample_some' b hb hc'
  obtain ⟨t', ht', hsz⟩ := size_hit' b hb h0 hT0 (hq1.le.trans hTq.ge)
  refine ⟨t', ht'.1, hsz, ?_⟩
  have h1 := rep_sample a ha hq hc ht hq1.le
  have h2 := rep_sample b hb hq hc' ht'.1 (hsz.le.trans hq1.le)
  rw [hsz, h1] at h2
  exact (OnePoint.coe_injective h2).symm

private theorem unb_transfer (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (hs : a.sample = b.sample) (hU : Unb a) : Unb b := fun B => by
  obtain ⟨t, ht, htB⟩ := hU B
  obtain ⟨t', ht', -, he⟩ := transfer a b ha hb hs hU ht
  exact ⟨t', ht', by rwa [he]⟩

private def visits (a : OffRay) (M : ℝ) : Set ℝ := {t | 0 ≤ t ∧ (a.u t).re = M}

private theorem visits_nonempty (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (hs : a.sample = b.sample) (hU : Unb a) {M : ℝ} (h : (visits a M).Nonempty) :
    (visits b M).Nonempty := by
  obtain ⟨t, ht, hM⟩ := h
  obtain ⟨t', ht', -, he⟩ := transfer a b ha hb hs hU ht
  exact ⟨t', ht', by rw [he]; exact hM⟩

private theorem visits_unbounded (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (hs : a.sample = b.sample) (hU : Unb a) {M : ℝ} (h : ¬BddAbove (visits a M)) :
    ¬BddAbove (visits b M) := by
  have hUb := unb_transfer a b ha hb hs hU
  rintro ⟨T', hT'⟩
  have hm : (0 : ℝ) ≤ max T' 0 := le_max_right _ _
  obtain ⟨s', hs', hlt⟩ := size_grows b hb hUb hm
  obtain ⟨t1, ht1, hsz1, -⟩ := transfer b a hb ha hs.symm hUb (hm.trans hs'.le)
  obtain ⟨t, ht, htt⟩ := not_bddAbove_iff.1 h t1
  obtain ⟨t', ht', hsz, he⟩ := transfer a b ha hb hs hU ht.1
  have hmem : t' ∈ visits b M := ⟨ht', by rw [he]; exact ht.2⟩
  have h1 : b.size t' ≤ b.size (max T' 0) :=
    size_mono' b hb ht' ((hT' hmem).trans (le_max_left _ _))
  have h2 : a.size t1 ≤ a.size t := size_mono' a ha ht1 htt.le
  linarith

private theorem isClosed_visits (a : OffRay) (ha : Continuous a.u) (M : ℝ) :
    IsClosed (visits a M) :=
  (isClosed_Ici (a := (0 : ℝ))).inter
    (isClosed_eq (Complex.continuous_re.comp ha) continuous_const)

private theorem sup_size_le (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (hs : a.sample = b.sample) (hU : Unb a) {M : ℝ} (hne : (visits a M).Nonempty)
    (hbd : BddAbove (visits a M)) (hbd' : BddAbove (visits b M)) :
    a.size (sSup (visits a M)) ≤ b.size (sSup (visits b M)) := by
  have hT := (isClosed_visits a ha M).csSup_mem hne hbd
  obtain ⟨t', ht', hsz, he⟩ := transfer a b ha hb hs hU hT.1
  have hmem : t' ∈ visits b M := ⟨ht', by rw [he]; exact hT.2⟩
  rw [← hsz]
  exact size_mono' b hb ht' (le_csSup hbd' hmem)

private theorem height_eq_unb (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (hs : a.sample = b.sample) (hU : Unb a) (h0 : a.u 0 = b.u 0) (M : ℝ) :
    lastHeight a M = lastHeight b M := by
  have hUb := unb_transfer a b ha hb hs hU
  change (a.u (sSup (visits a M))).im = (b.u (sSup (visits b M))).im
  rcases (visits a M).eq_empty_or_nonempty with he | hne
  · have he' : visits b M = ∅ := by
      refine not_nonempty_iff_eq_empty.1 fun h => ?_
      exact (visits_nonempty b a hb ha hs.symm hUb h).ne_empty he
    rw [he, he', Real.sSup_empty, h0]
  have hne' := visits_nonempty a b ha hb hs hU hne
  by_cases hbd : BddAbove (visits a M)
  swap
  · rw [Real.sSup_of_not_bddAbove hbd,
      Real.sSup_of_not_bddAbove (visits_unbounded a b ha hb hs hU hbd), h0]
  have hbd' : BddAbove (visits b M) := by
    by_contra h
    exact visits_unbounded b a hb ha hs.symm hUb h hbd
  have e : a.size (sSup (visits a M)) = b.size (sSup (visits b M)) :=
    le_antisymm (sup_size_le a b ha hb hs hU hne hbd hbd')
      (sup_size_le b a hb ha hs.symm hUb hne' hbd' hbd)
  have hT := (isClosed_visits a ha M).csSup_mem hne hbd
  have hT' := (isClosed_visits b hb M).csSup_mem hne' hbd'
  obtain ⟨s', hs', hsz, hu⟩ := transfer a b ha hb hs hU hT.1
  have e' : b.size s' = b.size (sSup (visits b M)) := hsz.trans e
  have h2 : b.u s' = b.u (sSup (visits b M)) := by
    rcases le_total s' (sSup (visits b M)) with h | h
    · exact eq_of_size b hb hs' h e'
    · exact (eq_of_size b hb hT'.1 h e'.symm).symm
  rw [← hu, h2]

private theorem start_eq (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (hs : a.sample = b.sample) : a.u 0 = b.u 0 := by
  have key : ∀ c : OffRay, Continuous c.u → c.sample 0 = some (c.liftedPart 0) := by
    intro c hc
    have hmem : (0 : ℝ) ∈ {t | 0 ≤ t ∧ c.size t = ((0 : ℚ) : ℝ)} :=
      ⟨le_rfl, by rw [size_zero' c hc, Rat.cast_zero]⟩
    have h0 : sInf {t | 0 ≤ t ∧ c.size t = ((0 : ℚ) : ℝ)} = 0 :=
      le_antisymm (csInf_le ⟨0, fun t ht => ht.1⟩ hmem) (le_csInf ⟨0, hmem⟩ fun t ht => ht.1)
    unfold OffRay.sample
    rw [if_pos ⟨0, hmem⟩, h0]
  have h := key a ha
  rw [hs, key b hb] at h
  have ht := congrArg Curve.trace (Option.some.inj h)
  rw [trace_liftedPart a ha le_rfl, trace_liftedPart b hb le_rfl, Icc_self, image_singleton,
    image_singleton, image_singleton, image_singleton, singleton_eq_singleton_iff] at ht
  exact (OnePoint.coe_injective ht).symm

/-- The samples determine the last heights far out. -/
theorem lastHeight_of_sample (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (hs : a.sample = b.sample) : ∀ᶠ M in atTop, lastHeight a M = lastHeight b M := by
  have h0 := start_eq a b ha hb hs
  by_cases hU : Unb a
  · exact Eventually.of_forall (height_eq_unb a b ha hb hs hU h0)
  have hUb : ¬Unb b := fun h => hU (unb_transfer b a hb ha hs.symm h)
  have key : ∀ c : OffRay, ¬Unb c → ∀ᶠ M in atTop, lastHeight c M = (c.u 0).im := by
    intro c hc
    unfold Unb at hc
    push Not at hc
    obtain ⟨B, hB⟩ := hc
    filter_upwards [eventually_gt_atTop B] with M hM
    have he : {t | 0 ≤ t ∧ (c.u t).re = M} = (∅ : Set ℝ) :=
      eq_empty_of_forall_notMem fun t ht => absurd (hB t ht.1) (not_le.2 (ht.2 ▸ hM))
    unfold lastHeight
    rw [he, Real.sSup_empty]
  filter_upwards [key a hU, key b hUb] with M h1 h2
  rw [h1, h2, h0]

/-! ### Measurability on paths -/

private theorem measurable_height [MeasurableSpace C(ℝ, ℂ)] [BorelSpace C(ℝ, ℂ)] :
    Measurable fun x : C(ℝ, ℂ) × ℝ => lastHeight ⟨x.1⟩ x.2 := by
  set K : ℝ → ℝ → Set (C(ℝ, ℂ) × ℝ) := fun c d => {x | ∃ t ∈ Icc c d, (x.1 t).re = x.2} with hK
  have hKc : ∀ c d, IsClosed (K c d) := by
    intro c d
    have h1 : IsClosed {y : (C(ℝ, ℂ) × ℝ) × Icc c d | (y.1.1 y.2).re = y.1.2} :=
      isClosed_eq (Complex.continuous_re.comp (continuous_eval.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))))
        (continuous_snd.comp continuous_fst)
    have h2 := isClosedMap_fst_of_compactSpace (X := C(ℝ, ℂ) × ℝ) (Y := Icc c d) _ h1
    have e : Prod.fst '' {y : (C(ℝ, ℂ) × ℝ) × Icc c d | (y.1.1 y.2).re = y.1.2} = K c d := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, h, rfl⟩; exact ⟨t, t.2, h⟩
      · rintro ⟨t, ht, h⟩; exact ⟨(x, ⟨t, ht⟩), h, rfl⟩
    rwa [e] at h2
  set T : C(ℝ, ℂ) × ℝ → ℝ := fun x => sSup {t | 0 ≤ t ∧ (x.1 t).re = x.2} with hTd
  have hT : Measurable T := by
    refine measurable_of_Ioi fun r => ?_
    rcases lt_or_ge r 0 with hr | hr
    · have e : T ⁻¹' Ioi r = univ := eq_univ_of_forall fun x =>
        hr.trans_le (Real.sSup_nonneg fun t ht => ht.1)
      rw [e]; exact MeasurableSet.univ
    have e : T ⁻¹' Ioi r = (⋃ N : ℕ, ⋂ m : ℕ, (K (N + 1) m)ᶜ) ∩
        ⋃ (n : ℕ) (m : ℕ), K (r + 1 / (n + 1)) m := by
      ext x
      set S : Set ℝ := {t | 0 ≤ t ∧ (x.1 t).re = x.2} with hS
      have hbdd : BddAbove S ↔ x ∈ ⋃ N : ℕ, ⋂ m : ℕ, (K (N + 1) m)ᶜ := by
        rw [mem_iUnion]
        constructor
        · rintro ⟨B, hB⟩
          obtain ⟨N, hN⟩ := exists_nat_ge B
          refine ⟨N, mem_iInter.2 fun m => ?_⟩
          rintro ⟨t, ht, h⟩
          have h1 : t ≤ B := hB ⟨le_trans (by positivity) ht.1, h⟩
          linarith [ht.1]
        · rintro ⟨N, hN⟩
          refine ⟨N + 1, fun t ht => le_of_not_gt fun h => ?_⟩
          obtain ⟨m, hm⟩ := exists_nat_ge t
          exact mem_iInter.1 hN m ⟨t, ⟨h.le, hm⟩, ht.2⟩
      change r < sSup S ↔ _
      rw [mem_inter_iff, ← hbdd]
      constructor
      · intro h
        have hb : BddAbove S := by
          by_contra hc
          rw [Real.sSup_of_not_bddAbove hc] at h
          linarith
        have hne : S.Nonempty := by
          refine nonempty_iff_ne_empty.2 fun hc => ?_
          rw [hc, Real.sSup_empty] at h
          linarith
        obtain ⟨t, ht, hrt⟩ := exists_lt_of_lt_csSup hne h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hrt)
        obtain ⟨m, hm⟩ := exists_nat_ge t
        exact ⟨hb, mem_iUnion₂.2 ⟨n, m, t, ⟨by linarith, hm⟩, ht.2⟩⟩
      · rintro ⟨hb, h⟩
        obtain ⟨n, m, t, ht, hM⟩ := mem_iUnion₂.1 h
        have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
        have htS : t ∈ S := ⟨by linarith [ht.1], hM⟩
        exact lt_of_lt_of_le (by linarith [ht.1]) (le_csSup hb htS)
    rw [e]
    exact (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m =>
      (hKc _ _).measurableSet.compl).inter
      (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => (hKc _ _).measurableSet)
  exact Complex.measurable_im.comp
    (continuous_eval.measurable.comp (measurable_fst.prodMk hT))

/-- The samples as a point of a standard Borel space. -/
private def enc (s : ℚ → Option Curve) : ℚ → Bool × Curve :=
  fun q => ((s q).isSome, (s q).getD (Curve.const (pt 0)))

private theorem enc_inj {s s' : ℚ → Option Curve} (h : enc s = enc s') : s = s' := by
  funext q
  have h1 := congrArg Prod.fst (congrFun h q)
  have h2 := congrArg Prod.snd (congrFun h q)
  simp only [enc] at h1 h2
  cases hs : s q <;> cases hs' : s' q <;> simp [hs, hs'] at h1 h2 ⊢
  exact h2

private theorem measurable_enc : Measurable enc := by
  refine Measurable.of_eval fun q => ?_
  have hn : MeasurableSet ({none} : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have h1 : Measurable fun o : Option Curve => o.isSome := by
    refine measurable_to_countable' fun b => ?_
    cases b
    · have e : (fun o : Option Curve => o.isSome) ⁻¹' {false} = {none} := by
        ext o; cases o <;> simp
      rw [e]; exact hn
    · have e : (fun o : Option Curve => o.isSome) ⁻¹' {true} = {none}ᶜ := by
        ext o; cases o <;> simp
      rw [e]; exact hn.compl
  have h2 : Measurable fun o : Option Curve => o.getD (Curve.const (pt 0)) := by
    intro A hA
    have hs : MeasurableSet (some '' A : Set (Option Curve)) :=
      MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hA, rfl⟩)
    by_cases h0 : Curve.const (pt 0) ∈ A
    · have e : (fun o : Option Curve => o.getD (Curve.const (pt 0))) ⁻¹' A =
          some '' A ∪ {none} := by
        ext o; cases o <;> simp [h0]
      rw [e]; exact hs.union hn
    · have e : (fun o : Option Curve => o.getD (Curve.const (pt 0))) ⁻¹' A = some '' A := by
        ext o; cases o <;> simp [h0]
      rw [e]; exact hs
  exact (h1.comp (measurable_pi_apply q)).prodMk (h2.comp (measurable_pi_apply q))

/-- The pairs of samples of continuous arms whose second arm does not end above the first form an
analytic set, up to the order of the samples alone. -/
theorem exists_order (μ : Measure ((ℚ → Bool × Curve) × (ℚ → Bool × Curve))) [IsFiniteMeasure μ] :
    ∃ Z : Set ((ℚ → Bool × Curve) × (ℚ → Bool × Curve)), MeasurableSet Z ∧ ∀ᵐ y ∂μ,
      (y ∈ Z ↔ ∃ u v : C(ℝ, ℂ), (enc (OffRay.sample ⟨u⟩), enc (OffRay.sample ⟨v⟩)) = y ∧
        ¬ArmsUp ⟨u⟩ ⟨v⟩) := by
  letI : MeasurableSpace C(ℝ, ℂ) := borel _
  haveI : BorelSpace C(ℝ, ℂ) := ⟨rfl⟩
  -- a real-valued code of the samples keeps the topology of `Curve` out of the argument
  obtain ⟨e, he⟩ := MeasureTheory.exists_measurableEmbedding_real
    ((ℚ → Bool × Curve) × (ℚ → Bool × Curve))
  set F : C(ℝ, ℂ) × C(ℝ, ℂ) → (ℚ → Bool × Curve) × (ℚ → Bool × Curve) :=
    fun w => (enc (OffRay.sample ⟨w.1⟩), enc (OffRay.sample ⟨w.2⟩)) with hFd
  have h1 : Measurable fun u : C(ℝ, ℂ) => enc (OffRay.sample ⟨u⟩) := by
    refine measurable_enc.comp (Measurable.of_eval fun q => ?_)
    obtain ⟨E, L, hE, hL, he⟩ := sample_form (Ω := C(ℝ, ℂ)) (u := fun u => u)
      (fun u => u.continuous) (fun t => (continuous_eval_const t).measurable) q
    have h := measurable_ite_some hE hL
    refine (funext fun u => ?_ : (fun u : C(ℝ, ℂ) => OffRay.sample ⟨u⟩ q) = _) ▸ h
    exact he u
  have hF : Measurable F := (h1.comp measurable_fst).prodMk (h1.comp measurable_snd)
  set N : Set (C(ℝ, ℂ) × C(ℝ, ℂ)) := {w | ¬ArmsUp ⟨w.1⟩ ⟨w.2⟩} with hNd
  have hN : AnalyticSet N := by
    have e : N = ⋂ n : ℕ, Prod.fst '' {x : (C(ℝ, ℂ) × C(ℝ, ℂ)) × ℝ |
        (n : ℝ) ≤ x.2 ∧ lastHeight ⟨x.1.2⟩ x.2 ≤ lastHeight ⟨x.1.1⟩ x.2} := by
      ext w
      rw [mem_iInter]
      constructor
      · intro h n
        have h' : ∃ᶠ M in atTop, lastHeight ⟨w.2⟩ M ≤ lastHeight ⟨w.1⟩ M := by
          have := not_eventually.1 h
          exact this.mono fun M hM => not_lt.1 hM
        obtain ⟨M, hM, hle⟩ := frequently_atTop.1 h' n
        exact ⟨(w, M), ⟨hM, hle⟩, rfl⟩
      · intro h hup
        obtain ⟨A, hA⟩ := eventually_atTop.1 hup
        obtain ⟨n, hn⟩ := exists_nat_ge A
        obtain ⟨⟨w', M⟩, ⟨hM, hle⟩, rfl⟩ := h n
        exact absurd (hA M (hn.trans hM)) (not_lt.2 hle)
    rw [e]
    refine AnalyticSet.iInter fun n => MeasurableSet.analyticSet_image ?_ measurable_fst
    have ha : Measurable fun x : (C(ℝ, ℂ) × C(ℝ, ℂ)) × ℝ => lastHeight ⟨x.1.1⟩ x.2 :=
      measurable_height.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hb : Measurable fun x : (C(ℝ, ℂ) × C(ℝ, ℂ)) × ℝ => lastHeight ⟨x.1.2⟩ x.2 :=
      measurable_height.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le hb ha)
  have hZ : AnalyticSet ((fun w => e (F w)) '' N) := by
    rw [AnalyticSet] at hN
    rcases hN with h | ⟨f, hf, h⟩
    · rw [h, image_empty]; exact analyticSet_empty
    · rw [← h, ← range_comp, ← image_univ]
      exact MeasurableSet.univ.analyticSet_image ((he.measurable.comp hF).comp hf.measurable)
  have hZm := N36_3.nullMeasurableSet_of_analytic (μ.map e) hZ
  refine ⟨e ⁻¹' toMeasurable (μ.map e) ((fun w => e (F w)) '' N),
    he.measurable (measurableSet_toMeasurable _ _), ?_⟩
  filter_upwards [ae_of_ae_map he.measurable.aemeasurable hZm.toMeasurable_ae_eq.mem_iff] with y hy
  rw [mem_preimage, hy]
  constructor
  · rintro ⟨w, hw, h⟩; exact ⟨w.1, w.2, he.injective h, hw⟩
  · rintro ⟨u, v, h, hn⟩; exact ⟨(u, v), hn, congrArg e h⟩

theorem arm_order (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3) (h40 : type_of% @IGBlueprint.n40_4) :
    ∃ O : RegularPair → Bool, Measurable O ∧ ∀ᵐ x ∂wpField p.r,
      O (regularPair p x.rep u) =
        decide (ArmsUp (regularArms p x.rep u).1 (regularArms p x.rep u).2) := by
  have hg : p.good := hp.2.2.1
  have hq : p.q < 4 := by
    rw [hp.2.1]
    unfold dual
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hr := N21_2.seed_r_pos hg
  have hcont : ∀ v : ℝ, ∀ᵐ x ∂wpField p.r, Continuous (regularStart p x.rep u v).u := by
    intro v
    filter_upwards [ae_continuation_start p hg hq u v h29] with x hx
    exact hx.1.1
  set G : RegularPair → (ℚ → Bool × Curve) × (ℚ → Bool × Curve) :=
    fun m => (enc m.1.1, enc m.2.1) with hGd
  have hG : Measurable G := (measurable_enc.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_enc.comp (measurable_fst.comp measurable_snd))
  have hae : AEMeasurable (fun x => G (regularPair p x.rep u)) (wpField p.r) :=
    hG.comp_aemeasurable (pair_meas K p hK hp u h29)
  haveI : IsProbabilityMeasure (wpField p.r) :=
    (Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hg).exists).1
  obtain ⟨Z, hZm, hZ⟩ := exists_order ((wpField p.r).map fun x => G (regularPair p x.rep u))
  refine ⟨fun m => decide (G m ∉ Z), ?_, ?_⟩
  · refine measurable_to_countable' fun b => ?_
    cases b
    · have e : (fun m => decide (G m ∉ Z)) ⁻¹' {false} = G ⁻¹' Z := by
        ext m; simp
      rw [e]; exact hG hZm
    · have e : (fun m => decide (G m ∉ Z)) ⁻¹' {true} = (G ⁻¹' Z)ᶜ := by
        ext m; simp
      rw [e]; exact (hG hZm).compl
  filter_upwards [ae_of_ae_map hae hZ, hcont (period p.q / 4), hcont (3 * period p.q / 4)]
    with x hx h1 h2
  refine decide_eq_decide.2 ?_
  set a := (regularArms p x.rep u).1 with had
  set b := (regularArms p x.rep u).2 with hbd
  have ha : Continuous a.u := h1
  have hb : Continuous b.u := h2
  have hGx : G (regularPair p x.rep u) = (enc a.sample, enc b.sample) := rfl
  rw [hx, hGx]
  constructor
  · intro h
    by_contra hn
    exact h ⟨⟨a.u, ha⟩, ⟨b.u, hb⟩, rfl, hn⟩
  · rintro h ⟨v, w, he, hn⟩
    refine hn ?_
    have e1 := enc_inj (congrArg Prod.fst he)
    have e2 := enc_inj (congrArg Prod.snd he)
    have f1 := lastHeight_of_sample ⟨v⟩ a v.continuous ha e1
    have f2 := lastHeight_of_sample ⟨w⟩ b w.continuous hb e2
    unfold ArmsUp at h ⊢
    filter_upwards [h, f1, f2] with M hM g1 g2
    rwa [g1, g2]

end IGBlueprint.Lib.N46_1
