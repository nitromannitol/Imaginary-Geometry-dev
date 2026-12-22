import IGBlueprint.Lib.N8_3LaterSample
import IGBlueprint.Lib.N8_3LaterCouple
import IGBlueprint.Lib.N8_3LaterTail
import IGBlueprint.Lib.N8_3BrownMod
import IGBlueprint.Lib.N2_6Core

/-!
# Node 8.3, piece D: the later live cut

For the word with a far left mark, a walk which reaches radius `√(L n)` has, up to an event of
small probability, a rational time at which the slice `testSet` holds.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar
  InteractingSLE.MartChar.RealFlow
  IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N8_2Up

/-- A measurable form of `reachSet`. -/
def reachM (D : ℝ) : Set Stage :=
  ⋃ r : ℚ, {a | (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life} ∩
    ⋂ m : ℕ, ⋃ q : ℚ, ⋃ _ : (q : ℝ).toNNReal ≤ (r : ℝ).toNNReal,
      {a | D - 1 / (m + 1 : ℝ) < ‖a.η (q : ℝ).toNNReal‖}

theorem measurableSet_reachM (D : ℝ) : MeasurableSet (reachM D) :=
  MeasurableSet.iUnion fun _ => (measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (PathMeasurable.measurable_eta_at _).norm)

theorem first_hit {a : Stage} (hη : Continuous a.η) (hη0 : a.η 0 = 0) {D : ℝ} (hD : 0 < D)
    {t : ℝ≥0} (h : D ≤ ‖a.η t‖) :
    ∃ s ≤ t, ‖a.η s‖ = D ∧ ∀ u < s, ‖a.η u‖ < D := by
  have hc : Continuous fun s => ‖a.η s‖ := hη.norm
  set S : Set ℝ≥0 := Icc 0 t ∩ {s | ‖a.η s‖ = D} with hS
  have hivt : ∀ x : ℝ≥0, D ≤ ‖a.η x‖ → ∃ s ∈ Icc 0 x, ‖a.η s‖ = D := fun x hx => by
    have := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ x) hc.continuousOn
      (show D ∈ Icc ‖a.η 0‖ ‖a.η x‖ by rw [hη0, norm_zero]; exact ⟨hD.le, hx⟩)
    exact this
  have hne : S.Nonempty := by
    obtain ⟨s, hs, he⟩ := hivt t h
    exact ⟨s, hs, he⟩
  have hcl : IsClosed S := isClosed_Icc.inter (isClosed_eq hc continuous_const)
  have hmem : sInf S ∈ S := hcl.csInf_mem hne (OrderBot.bddBelow _)
  refine ⟨sInf S, hmem.1.2, hmem.2, fun u hu => ?_⟩
  by_contra hcon
  obtain ⟨s, hs, he⟩ := hivt u (not_lt.1 hcon)
  have : sInf S ≤ s := csInf_le (OrderBot.bddBelow _)
    ⟨⟨zero_le, hs.2.trans (hu.le.trans hmem.1.2)⟩, he⟩
  exact absurd (this.trans hs.2) (not_le.2 hu)

/-- A bound at the rational times extends to all times up to `q`. -/
theorem le_of_rat {a : Stage} (hη : Continuous a.η) (hη0 : a.η 0 = 0) {R : ℝ} (hR : 0 ≤ R)
    {q : ℝ≥0} (h : ∀ r : ℚ, (r : ℝ).toNNReal ≤ q → ‖a.η (r : ℝ).toNNReal‖ ≤ R) :
    ∀ u ≤ q, ‖a.η u‖ ≤ R := by
  intro u hu
  rcases (zero_le : (0 : ℝ≥0) ≤ u).eq_or_lt with h0 | h0
  · rw [← h0, hη0, norm_zero]; exact hR
  by_contra hcon
  have ho : IsOpen {s : ℝ≥0 | R < ‖a.η s‖} := isOpen_lt continuous_const hη.norm
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (ho.mem_nhds (not_le.1 hcon)) ⟨0, h0⟩
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hl)
  have hr0 : (0 : ℝ) ≤ r := l.2.trans hr1.le
  have e : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0
  have h1 : (r : ℝ).toNNReal ∈ Ioc l u := by
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, e]; exact hr1
    · rw [← NNReal.coe_le_coe, e]; exact hr2.le
  exact absurd (h r (h1.2.trans hu)) (not_le.2 (hsub h1))

theorem mem_reachM_iff {a : Stage} (hη : Continuous a.η) (hη0 : a.η 0 = 0) {D : ℝ} (hD : 0 < D) :
    a ∈ reachSet D ↔ a ∈ reachM D := by
  have hc : Continuous fun s => ‖a.η s‖ := hη.norm
  constructor
  · rintro ⟨t, ht, he, -⟩
    obtain ⟨r', htr', hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    rw [ENNReal.coe_lt_coe] at htr'
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 htr')
    have hr0 : (0 : ℝ) ≤ r := t.2.trans hr1.le
    have er : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0
    have htr : t < (r : ℝ).toNNReal := by rw [← NNReal.coe_lt_coe, er]; exact hr1
    refine mem_iUnion.2 ⟨r, ?_, mem_iInter.2 fun m => ?_⟩
    · refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hr'
      rw [← NNReal.coe_le_coe, er]; exact hr2.le
    have hm : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have ho : IsOpen {s : ℝ≥0 | D - 1 / (m + 1 : ℝ) < ‖a.η s‖} := isOpen_lt continuous_const hc
    have htm : t ∈ {s : ℝ≥0 | D - 1 / (m + 1 : ℝ) < ‖a.η s‖} := by
      show D - 1 / (m + 1 : ℝ) < ‖a.η t‖
      rw [he]; linarith
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (ho.mem_nhds htm) ⟨_, htr⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (lt_min hu htr))
    have hq0 : (0 : ℝ) ≤ q := t.2.trans hq1.le
    have eq : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
    have hq3 : (q : ℝ).toNNReal < min u (r : ℝ).toNNReal := by
      rw [← NNReal.coe_lt_coe, eq]; exact hq2
    have hq4 : t ≤ (q : ℝ).toNNReal := by rw [← NNReal.coe_le_coe, eq]; exact hq1.le
    exact mem_iUnion₂.2 ⟨q, (hq3.trans_le (min_le_right _ _)).le,
      hsub ⟨hq4, hq3.trans_le (min_le_left _ _)⟩⟩
  · intro h
    obtain ⟨r, hr, h⟩ := mem_iUnion.1 h
    obtain ⟨s0, hs0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (r : ℝ).toNNReal)).exists_isMaxOn
      (nonempty_Icc.2 zero_le) hc.continuousOn
    have hD0 : D ≤ ‖a.η s0‖ := by
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      obtain ⟨q, hq, hlt⟩ := mem_iUnion₂.1 (mem_iInter.1 h m)
      have h1 : ‖a.η (q : ℝ).toNNReal‖ ≤ ‖a.η s0‖ := hmax ⟨zero_le, hq⟩
      have h2 : D - 1 / (m + 1 : ℝ) < ‖a.η (q : ℝ).toNNReal‖ := hlt
      linarith
    obtain ⟨s, hs, he, hfirst⟩ := first_hit hη hη0 hD hD0
    exact ⟨s, lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hs.trans hs0.2)) hr, he, hfirst⟩

theorem abs_sum_eq (l : List (ℝ × ℝ)) :
    ∑ i : Fin l.length, |(l.get i).2| = ((l.map Prod.snd).map fun x => |x|).sum := by
  simp only [List.get_eq_getElem, List.map_map]
  exact Fin.sum_univ_fun_getElem l ((fun x => |x|) ∘ Prod.snd)

theorem laterCut (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hm : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : Beyond w B) (A : ℝ) (hA0 : 0 < A) (hA : ∀ n, Beyond (v n) A) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ b lam : ℝ, 0 < b ∧ b < 1 / 60 ∧ 0 < lam ∧ lam < 1 / 8 ∧ ∀ᶠ n in atTop,
      stageLaw k ((v n).lastLeft (L n)) (reachSet (Real.sqrt (L n)) \
        ⋃ q : ℚ, testSet B b lam A (L n) (q : ℝ).toNNReal) ≤ ε := by
  have hk0 : 0 < k := hk.1
  have hordv : ∀ n, (v n).ordered := fun n => (hm.2.1 n).1
  have hordl : ∀ n, ((v n).lastLeft (L n)).ordered := fun n => (farWord_ready w v L hm hb n).1
  have htot : ∀ n s, (v n).total s = w.total s := fun n s => by
    have h : ∀ u : Word, u.total s = ((u.atSide s).map Prod.snd).sum := fun u => by
      unfold Word.total
      simp only [List.get_eq_getElem]
      rw [Fin.sum_univ_fun_getElem]
    rw [h, h, hm.2.2.1 n s]
  set S0 : ℝ := (∑ j, |w.ρR j|) + ∑ i, |w.ρL i| with hS0
  have hS00 : 0 ≤ S0 := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have habsR : ∀ n, ∑ j, |(v n).ρR j| = ∑ j, |w.ρR j| := fun n => by
    have e := hm.2.2.1 n .right
    have e' : (v n).right.map Prod.snd = w.right.map Prod.snd := e
    have h1 := abs_sum_eq (v n).right
    have h2 := abs_sum_eq w.right
    rw [e'] at h1
    exact h1.trans h2.symm
  have habsL : ∀ n, ∑ i, |(v n).ρL i| = ∑ i, |w.ρL i| := fun n => by
    have e := hm.2.2.1 n .left
    have e' : (v n).left.map Prod.snd = w.left.map Prod.snd := e
    have h1 := abs_sum_eq (v n).left
    have h2 := abs_sum_eq w.left
    rw [e'] at h1
    exact h1.trans h2.symm
  set m : ℝ := min (1 + w.total .right / 2) (1 + w.total .left / 2) with hmdef
  have hm0 : 0 < m := lt_min (by linarith [ht .right]) (by linarith [ht .left])
  have hmR : ∀ n, m ≤ 1 + (∑ j, (v n).ρR j) / 2 := fun n => by
    have : ∑ j, (v n).ρR j = w.total .right := htot n .right
    rw [this]; exact min_le_left _ _
  have hmL : ∀ n, m ≤ 1 + (∑ i, (v n).ρL i) / 2 := fun n => by
    have : ∑ i, (v n).ρL i = w.total .left := htot n .left
    rw [this]; exact min_le_right _ _
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  obtain ⟨lam0, hlam0, hbrown⟩ := brownMod (m / (16 * Real.sqrt k)) (by positivity) (ε / 3) hε3
  set lam : ℝ := min (lam0 / 2) (min (1 / 32) (m / (16 * (2 + 4 * S0)))) with hlamdef
  have hlam : 0 < lam := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hlam32 : lam ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hlamS : (2 + 4 * S0) * lam ≤ m / 16 := by
    have h : lam ≤ m / (16 * (2 + 4 * S0)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hl2 : ∀ n, (2 + 4 * (|∑ j, (v n).ρR j| + |∑ i, (v n).ρL i|)) * lam ≤ m / 16 := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hlam.le) hlamS
    have h1 : |∑ j, (v n).ρR j| ≤ ∑ j, |w.ρR j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (habsR n).le
    have h2 : |∑ i, (v n).ρL i| ≤ ∑ i, |w.ρL i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (habsL n).le
    rw [hS0]; linarith
  obtain ⟨b, hb00, hb01, hcoupl⟩ := laterCouple k hk w v L hm hL hb (ε / 3) hε3
  refine ⟨b, lam, hb00, lt_trans hb01 (by norm_num), hlam, lt_of_le_of_lt hlam32 (by norm_num), ?_⟩
  filter_upwards [hcoupl b hb00 le_rfl, laterTail k hk w v L hm hd hL B hB1 (ε / 3) hε3,
    hL.eventually_ge_atTop ((A + 1) ^ 2), hL.eventually_ge_atTop ((40 / b) ^ 2),
    hL.eventually_ge_atTop (8 * A * S0 / (m * b))] with n hJn htail hL1 hL2 hL3
  obtain ⟨J, hJ, hJb⟩ := hJn
  have hLpos : 0 < L n := lt_of_lt_of_le (by positivity) hL1
  set D := Real.sqrt (L n) with hDdef
  have hD0 : 0 < D := Real.sqrt_pos.2 hLpos
  have hDD : D ^ 2 = L n := Real.sq_sqrt hLpos.le
  have hAD : A + 1 ≤ D := Real.le_sqrt_of_sq_le hL1
  have hbD : 40 ≤ b * D := by
    have h : 40 / b ≤ D := Real.le_sqrt_of_sq_le hL2
    rw [div_le_iff₀ hb00] at h
    linarith
  have hbig : A * ((∑ j, |(v n).ρR j|) + ∑ i, |(v n).ρL i|) / 2 ≤ m * (b * L n) / 16 := by
    rw [habsR n, habsL n, ← hS0]
    rw [div_le_iff₀ (by positivity)] at hL3
    nlinarith
  set R : ℝ := 3 * b * L n with hRdef
  have hDR : D < R := by
    have h1 := mul_le_mul_of_nonneg_right hbD hD0.le
    have h2 : b * D * D = b * L n := by rw [← hDD]; ring
    rw [hRdef]; nlinarith
  have hR0 : 0 ≤ R := (hD0.trans hDR).le
  set μ := stageLaw k (v n) with hμ
  set ν := stageLaw k ((v n).lastLeft (L n)) with hν
  set TD : Set Stage := ⋃ q : ℚ, testD (q : ℝ).toNNReal B b lam A (L n) with hTD
  have hTDm : MeasurableSet TD := MeasurableSet.iUnion fun q =>
    N6_3.past_le (v n) _ _ (pastMeasurable_testD (v n) _ B b lam A (L n))
  set T : Set Stage := N4_6Gen.Gen ∩ reachM D ∩ TDᶜ with hTdef
  have hTm : MeasurableSet T :=
    (N4_6Gen.measurableSet_gen.inter (measurableSet_reachM D)).inter hTDm.compl
  set G : Set Stage := ⋃ q : ℚ, ⋃ q' : ℚ, ⋃ _ : (q : ℝ).toNNReal < (q' : ℝ).toNNReal,
    testD (q : ℝ).toNNReal B b lam A (L n) ∩
      (⋂ r : ℚ, ⋂ _ : (r : ℝ).toNNReal ≤ (q' : ℝ).toNNReal,
        {a : Stage | ‖a.η (r : ℝ).toNNReal‖ ≤ R}) ∩
      {a : Stage | (((q' : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life} with hG
  have hGm : MeasurableSet G := MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun q' =>
    MeasurableSet.iUnion fun _ =>
      ((N6_3.past_le (v n) _ _ (pastMeasurable_testD (v n) _ B b lam A (L n))).inter
        (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
          measurableSet_le (PathMeasurable.measurable_eta_at _).norm measurable_const)).inter
        (measurableSet_le measurable_const PathMeasurable.measurable_life)
  set E : Set Stage := reachSet D \ G with hEdef
  have hgenμ : ∀ᵐ a ∂μ, a ∈ N4_6Gen.Gen := N8_2Arc.ae_gen_stageLaw hk0 (hordv n)
  have hμgen : μ N4_6Gen.Genᶜ = 0 := hgenμ
  -- the event on the far word
  have hstep : ν (reachSet D \ ⋃ q : ℚ, testSet B b lam A (L n) (q : ℝ).toNNReal) ≤ ν T := by
    refine measure_mono_ae ?_
    filter_upwards [N8_2Arc.ae_gen_stageLaw hk0 (hordl n)] with a ha
    intro h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨-, -, hη, hη0⟩ := gen_data ha
    refine ⟨⟨ha, (mem_reachM_iff hη hη0 hD0).1 h1⟩, fun hc => h2 ?_⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨q, (mem_testD ha hLpos).1.2 hq⟩
  have hνT : ν T = J (Prod.snd ⁻¹' T) := by
    rw [← hJ.2, Measure.map_apply measurable_snd hTm]
  have hincl : Prod.snd ⁻¹' T ⊆ {p : Stage × Stage | ¬ AgreeWithin (v n) R p.1 p.2} ∪
      (Prod.fst ⁻¹' E ∪ Prod.fst ⁻¹' N4_6Gen.Genᶜ) := by
    intro p hp
    by_cases hag : AgreeWithin (v n) R p.1 p.2
    swap
    · exact Or.inl hag
    refine Or.inr ?_
    by_cases ha : p.1 ∈ N4_6Gen.Gen
    swap
    · exact Or.inr ha
    refine Or.inl ?_
    obtain ⟨⟨hb2, hreach2⟩, hno⟩ := hp
    set a := p.1 with hadef
    set c := p.2 with hcdef
    obtain ⟨hW, hW0, hη, hη0⟩ := gen_data ha
    obtain ⟨-, -, hηc, hηc0⟩ := gen_data hb2
    have hg : a.generated := N4_6Gen.generated_of_mem ha
    have hreachc := (mem_reachM_iff hηc hηc0 hD0).2 hreach2
    refine ⟨?_, ?_⟩
    · by_contra hna
      have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ‖a.η t‖ < (D + R) / 2 := fun t htl => by
        have h : ‖a.η t‖ ≤ D := by
          by_contra hcon
          obtain ⟨s, hs, he, hfirst⟩ := first_hit hη hη0 hD0 (not_le.1 hcon).le
          have hst : s < t := by
            refine lt_of_le_of_ne hs fun h => ?_
            rw [h] at he
            exact hcon he.le
          exact hna ⟨s, lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hst) htl, he, hfirst⟩
        linarith
      have hD' : (D + R) / 2 < R := by linarith
      obtain ⟨t, htc, he, hfirst⟩ := hreachc
      have htl : (t : ℝ≥0∞) ≤ a.life := by
        by_contra hcon
        have hfin : a.life ≠ ⊤ := fun h => hcon (h ▸ le_top)
        have e : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
        have h := (agree_of_not_reach hag hg hD' hle e.le).2.2 e
        rw [h] at htc
        exact hcon htc.le
      have heq : ∀ u ≤ t, c.η u = a.η u := fun u hu =>
        (agree_of_not_reach hag hg hD' hle ((ENNReal.coe_le_coe.2 hu).trans htl)).2.1
      have htl' : (t : ℝ≥0∞) < a.life := by
        refine lt_of_le_of_ne htl fun h => ?_
        have h' := (agree_of_not_reach hag hg hD' hle htl).2.2 h
        rw [h', ← h] at htc
        exact lt_irrefl _ htc
      refine hna ⟨t, htl', ?_, fun u hu => ?_⟩
      · rw [← heq t le_rfl]; exact he
      · rw [← heq u hu.le]; exact hfirst u hu
    · intro haG
      obtain ⟨q, haG⟩ := mem_iUnion.1 haG
      obtain ⟨q', haG⟩ := mem_iUnion.1 haG
      obtain ⟨hqq, ⟨h1, h2⟩, h3⟩ := mem_iUnion.1 haG
      set s := (q : ℝ).toNNReal with hsdef
      set s' := (q' : ℝ).toNNReal with hs'def
      have hrad : ∀ u ≤ s', ‖a.η u‖ ≤ R :=
        le_of_rat hη hη0 hR0 fun r hr => mem_iInter₂.1 h2 r hr
      have hag' : ∀ t ≤ s', (t : ℝ≥0∞) ≤ c.life ∧ c.η t = a.η t ∧ c.W t = a.W t := fun t htq => by
        have h := hag t ((ENNReal.coe_le_coe.2 htq).trans h3) fun u hu => hrad u (hu.trans htq)
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      have hsa := (mem_testD ha hLpos).1.2 h1
      obtain ⟨-, ⟨τ, hτs, hτD, hτb, hτt⟩, hw1, hw2, hw3, hw4⟩ := hsa
      have hsc : (s : ℝ≥0∞) < c.life :=
        lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hqq) (hag' s' le_rfl).1
      have hη' : ∀ u ≤ s, c.η u = a.η u := fun u hu => (hag' u (hu.trans hqq.le)).2.1
      have hdr : ∀ r ∈ Icc (0 : ℝ) s, c.toDrive.realDriver r = a.toDrive.realDriver r :=
        fun r hr => (hag' r.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hqq.le)).2.2
      have hgc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
      have eR : passR A c s = passR A a s :=
        InteractingSLE.Supp8.GB6.rightImg_congr hgc s.2 hdr
      have eL : passL A c s = passL A a s := limg_congr hgc s.2 hdr _
      have eW : c.W s = a.W s := (hag' s hqq.le).2.2
      have hsc' : c ∈ testSet B b lam A (L n) s := by
        refine ⟨hsc, ⟨τ, hτs, ?_, fun u hu => ?_, fun u hu1 hu2 => ?_⟩, ?_⟩
        · rw [hη' τ hτs]; exact hτD
        · rw [hη' u (hu.le.trans hτs)]; exact hτb u hu
        · rw [hη' u hu2]; exact hτt u hu1 hu2
        · rw [eR, eL, eW]; exact ⟨hw1, hw2, hw3, hw4⟩
      exact hno (mem_iUnion.2 ⟨q, (mem_testD hb2 hLpos).1.1 hsc'⟩)
  -- the event on the word `v n`
  have hE : μ E ≤ ε / 3 + ε / 3 := by
    set S : Set Stage := {c | ∃ s : ℝ≥0, (s : ℝ≥0∞) < c.life ∧ ‖c.η s‖ = D ∧
      (∀ u < s, ‖c.η u‖ < D) ∧ ¬ (c.life = ⊤ ∧ ∀ u : ℝ≥0, s ≤ u → 4 * B < ‖c.η u‖)} with hSdef
    set M : Set Stage := N4_6Gen.Gen ∩ reachM D ∩ Gᶜ ∩ {a | a.life = ⊤} with hMdef
    have hMm : MeasurableSet M :=
      ((N4_6Gen.measurableSet_gen.inter (measurableSet_reachM D)).inter hGm.compl).inter
        (PathMeasurable.measurable_life (measurableSet_singleton ⊤))
    set N : Set Stage := M \ toMeasurable μ S with hNdef
    have hNm : MeasurableSet N := hMm.diff (measurableSet_toMeasurable _ _)
    have hsub : E ⊆ N4_6Gen.Genᶜ ∪ (toMeasurable μ S ∪ N) := by
      intro a ⟨hr, hnG⟩
      by_cases ha : a ∈ N4_6Gen.Gen
      swap
      · exact Or.inl ha
      refine Or.inr ?_
      by_cases haS : a ∈ toMeasurable μ S
      · exact Or.inl haS
      refine Or.inr ⟨?_, haS⟩
      obtain ⟨-, -, hη, hη0⟩ := gen_data ha
      refine ⟨⟨⟨ha, (mem_reachM_iff hη hη0 hD0).1 hr⟩, hnG⟩, ?_⟩
      obtain ⟨s, hs, he, hfirst⟩ := hr
      by_contra htop
      exact haS (subset_toMeasurable _ _ ⟨s, hs, he, hfirst, fun h => htop h.1⟩)
    have hN : μ N ≤ ε / 3 := by
      obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, -⟩, hXa, hlaw⟩ :
          IsStageLaw k (v n) μ := N2_6.isStageLaw_stageLaw hk0 (hordv n)
      haveI : IsProbabilityMeasure e.law := hEv.1
      have hμN : μ N = e.law (X ⁻¹' N) := by rw [← hlaw, Measure.map_apply hXm hNm]
      have hgenX : ∀ᵐ ω ∂e.law, X ω ∈ N4_6Gen.Gen :=
        ae_of_ae_map hXa (hlaw.symm ▸ hgenμ)
      have hbm := hbrown (2 * lam) (by
          have : lam ≤ lam0 / 2 := min_le_left _ _
          linarith) e.law Bm hEv.2.1.1 (b * L n) (mul_pos hb00 hLpos)
      rw [hμN]
      refine le_trans (measure_mono_ae ?_) hbm
      filter_upwards [hgenX, N6_1.ae_seedR hk0 (hordv n) hEv.2,
        N6_1.ae_seedL hk0 (hordv n) hEv.2, hEv.2.2.2.2.2] with ω ha hsR hsL hpath
      intro hω
      obtain ⟨⟨⟨⟨-, hreach⟩, hnG⟩, htop⟩, hnS⟩ := hω
      set a := X ω with hadef
      obtain ⟨hW, hW0, hη, hη0⟩ := gen_data ha
      have hgc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
      by_contra hbad
      have hβ : ∀ s t : ℝ≥0, (s : ℝ) ≤ (b * L n) ^ 2 / 8 → (t : ℝ) ≤ (b * L n) ^ 2 / 8 →
          |(s : ℝ) - t| < 2 * lam * (b * L n) ^ 2 →
          |Bm s ω - Bm t ω| ≤ m / (16 * Real.sqrt k) * (b * L n) := fun s t hs hts hst =>
        not_lt.1 fun h => hbad ⟨s, t, hs, hts, hst, h⟩
      have htl : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → ‖a.η s‖ = D → (∀ u < s, ‖a.η u‖ < D) →
          ∀ u : ℝ≥0, s ≤ u → 4 * B < ‖a.η u‖ := fun s hs he hfirst u hu => by
        by_contra hcon
        exact hnS (subset_toMeasurable _ _ ⟨s, hs, he, hfirst, fun h => hcon (h.2 u hu)⟩)
      obtain ⟨q, q', hqq, hq, hrad⟩ := later_sample hk0 (v n) a ha htop (fun t => Bm t ω) hpath
        (hsR _ hgc fun t _ => N6_1.realDriver_coe _ t)
        (hsL _ hgc fun t _ => N6_1.realDriver_coe _ t)
        A B b lam m (L n) hA0 (hA n) hLpos hb00 hAD hbD hlam hlam32 (hl2 n) hm0 (hmR n) (hmL n)
        hbig ((mem_reachM_iff hη hη0 hD0).2 hreach) htl hβ
      refine hnG (mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨q', mem_iUnion.2 ⟨hqq, ⟨?_, ?_⟩, ?_⟩⟩⟩)
      · exact (mem_testD ha hLpos).1.1 hq
      · exact mem_iInter₂.2 fun r hr => hrad _ hr
      · show (((q' : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life
        rw [show a.life = ⊤ from htop]; exact le_top
    have hSμ : μ (toMeasurable μ S) ≤ ε / 3 := by
      rw [measure_toMeasurable]; exact htail
    calc μ E ≤ μ (N4_6Gen.Genᶜ ∪ (toMeasurable μ S ∪ N)) := measure_mono hsub
      _ ≤ μ N4_6Gen.Genᶜ + (μ (toMeasurable μ S) + μ N) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ 0 + (ε / 3 + ε / 3) := add_le_add hμgen.le (add_le_add hSμ hN)
      _ = ε / 3 + ε / 3 := zero_add _
  have hfst : ∀ Z : Set Stage, J (Prod.fst ⁻¹' Z) ≤ μ Z := fun Z => by
    rw [← hJ.1]
    exact Measure.le_map_apply measurable_fst.aemeasurable Z
  calc ν (reachSet D \ ⋃ q : ℚ, testSet B b lam A (L n) (q : ℝ).toNNReal)
      ≤ J (Prod.snd ⁻¹' T) := hstep.trans hνT.le
    _ ≤ J {p : Stage × Stage | ¬ AgreeWithin (v n) R p.1 p.2} +
          (J (Prod.fst ⁻¹' E) + J (Prod.fst ⁻¹' N4_6Gen.Genᶜ)) :=
        (measure_mono hincl).trans
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ ε / 3 + ((ε / 3 + ε / 3) + 0) :=
        add_le_add hJb (add_le_add ((hfst E).trans hE) ((hfst _).trans hμgen.le))
    _ = ε := by rw [add_zero, ← add_assoc, ENNReal.add_thirds]

end IGBlueprint.Lib.N8_3
