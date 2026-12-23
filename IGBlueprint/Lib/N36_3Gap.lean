import IGBlueprint.Lib.N36_3Defs
import IGBlueprint.Lib.N35_2ActualReturns
import IGBlueprint.Lib.N20_2Force
import IGBlueprint.Lib.N35_3DiskPush
import IGBlueprint.Lib.N21_1PairRestartGlue
import IGBlueprint.Lib.SemimartExit

/-!
Recurrence of the gap of a radial branch with one force point. If only one mark of the circle word
carries a weight, its gap solves the one-force-point equation. It returns to the midpoint at
arbitrarily late times, and after a restart there it reaches `0` when the weight is below the
avoiding threshold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open InteractingSLE InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Restart QuantumZipper.StrongMarkov
open IGBlueprint.Lib IGBlueprint.Lib.LbHit IGBlueprint.Lib.N35_2 IGBlueprint.Lib.N21_1Pair

/-- Interior times and integrability of the inverse gaps survive a shift of the clock. -/
theorem noCollisionTime_shift {X : Angle} {s t : ℝ≥0} (h : noCollisionTime X (s + t)) :
    noCollisionTime (fun u => X (s + u)) t := by
  have htn : ∀ u : ℝ, 0 ≤ u → ((s : ℝ) + u).toNNReal = s + u.toNNReal := fun u hu => by
    rw [Real.toNNReal_add s.coe_nonneg hu, Real.toNNReal_coe]
  have hshift : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 (s + t : ℝ≥0) →
      IntervalIntegrable (fun u => f (s + u)) volume 0 t := fun f hf => by
    have h1 : IntervalIntegrable f volume s (s + t : ℝ≥0) := by
      refine hf.mono_set ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.2 le_self_add), uIcc_of_le (NNReal.coe_nonneg _)]
      exact Icc_subset_Icc s.coe_nonneg le_rfl
    have h2 := h1.comp_add_left (s : ℝ)
    simpa using h2
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ᵐ u ∂volume, u ∈ Icc (0 : ℝ) (s + t : ℝ≥0) → X u.toNNReal ∈ Ioo 0 (2 * π) :=
      (ae_restrict_iff' measurableSet_Icc).1 h.1
    have h2 := (measurePreserving_add_left volume (s : ℝ)).quasiMeasurePreserving.ae h1
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h2] with u hu huI
    have h3 := hu ⟨add_nonneg s.coe_nonneg huI.1, by push_cast; exact add_le_add le_rfl huI.2⟩
    rwa [htn u huI.1] at h3
  · refine (hshift _ h.2.1).congr fun u hu => ?_
    rw [uIoc_of_le t.coe_nonneg] at hu
    simp only [htn u hu.1.le]
  · refine (hshift _ h.2.2).congr fun u hu => ?_
    rw [uIoc_of_le t.coe_nonneg] at hu
    simp only [htn u hu.1.le]

set_option maxHeartbeats 1600000 in
-- one long restart argument; the filtration and integral rewrites are slow to elaborate
theorem ae_gap_zero_late {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) (j : a.Idx)
    (hw : ∀ i, i ≠ j → a.ρ i = 0) (hρ : -2 < a.ρ j) (hav : 2 * a.ρ j + 4 < q) :
    ∀ᵐ r ∂radial q μ a, Continuous (r.gap a j) ∧
      ∀ N : ℕ, ∃ t : ℝ≥0, (N : ℝ≥0) ≤ t ∧ r.gap a j t = 0 := by
  obtain ⟨P, hP, F, X, hX, hXc, hLaw⟩ :=
    exists_radialCode_experiment (μ := μ) hq ha.1 (legal_not_killed ha)
  letI : IsProbabilityMeasure P := hP
  have htot : a.total = a.ρ j :=
    Finset.sum_eq_single j (fun i _ hi => hw i hi) (fun h => absurd (Finset.mem_univ j) h)
  set S : ℝ≥0 → PCode → ℝ := fun t c => (X c).gap a j t with hS
  have hSc : ∀ c, Continuous (fun t => S t c) := fun c =>
    (((hXc c).2 _).add continuous_const).sub (hXc c).1
  set good : PCode → Prop := fun c =>
    (∀ t, S t c ∈ Icc 0 (2 * π)) ∧ (∀ t, noCollisionTime (fun s => S s c) t) ∧
    (∀ t, S t c = S 0 c - Real.sqrt q * codeNoise t c - q * μ * t +
      (1 + a.ρ j / 2) * cotInt (fun s => S s c) t) ∧
    ∀ N : ℕ, ∃ t : ℝ≥0, (N : ℝ≥0) ≤ t ∧ S t c = π with hgood
  have hae : ∀ᵐ c ∂P, good c := by
    set A := (2 * π + |q * μ| + 0 + 1) / Real.sqrt q with hA
    have hpos : 0 < gaussianReal 0 1 (Ioi A) := by
      by_contra h
      have he := gaussianReal_absolutelyContinuous' 0 one_ne_zero (le_zero_iff.1 (le_of_not_gt h))
      rw [Real.volume_Ioi] at he
      exact ENNReal.top_ne_zero he
    have hneg : 0 < gaussianReal 0 1 (Iio (-A)) := by
      by_contra h
      have he := gaussianReal_absolutelyContinuous' 0 one_ne_zero (le_zero_iff.1 (le_of_not_gt h))
      rw [Real.volume_Iio] at he
      exact ENNReal.top_ne_zero he
    have hp := ae_unit_increment_frequent hX.2.2.1 measurableSet_Ioi hpos
    have hm := ae_unit_increment_frequent hX.2.2.1 measurableSet_Iio hneg
    filter_upwards [hp, hm, hX.2.2.2.2] with c hplus hminus hx
    have hlife := life_top_of_legal ha hx
    have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X c).life := fun t => by simp [hlife]
    have hI : ∀ t, S t c ∈ Icc 0 (2 * π) := fun t =>
      ((ordered_cut_iff a (X c) t).1 (hx.2 t (hle t)).1).2 j
    have hn : ∀ t, noCollisionTime (fun s => S s c) t := fun t => ((hx.2 t (hle t)).2.2.1 j).1
    have hE : ∀ t, (∑ i, a.ρ i * ((X c).gap a j t - (X c).gap a i t)) = 0 := fun t => by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = j
      · subst hi; simp
      · simp [hw i hi]
    have heq : ∀ t, S t c = S 0 c - Real.sqrt q * codeNoise t c - q * μ * t +
        (1 + a.ρ j / 2) * cotInt (fun s => S s c) t := fun t => by
      have h := last_gap_equation hx (codeNoise_zero c) hlife j t
      simp only [hE, mul_zero, add_zero, sub_zero, htot] at h
      exact h
    refine ⟨hI, hn, heq, ?_⟩
    exact midpoint_returns (m := q * μ) (L := 0) (c := a.ρ j) (E := fun _ => 0) hq hρ le_rfl
      (hSc c) hI hn (fun _ _ => by simp) (fun t => by simpa using heq t) hplus hminus
  -- restart at a hitting time of the midpoint
  set F' := usualAugmentation F P with hF'
  have hB : IsFilteredBrownianReal F' codeNoise P :=
    Ito.isFilteredBrownianReal_usualAugmentation hX.2.2.1
  set bad := toMeasurable P {c | ¬good c} with hbad
  have hbad0 : P bad = 0 := by rw [hbad, measure_toMeasurable]; exact ae_iff.1 hae
  set Gd := badᶜ with hGd
  have hGd0 : MeasurableSet[F' 0] Gd :=
    (Ito.measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable _ _) hbad0 0).compl
  have hGg : ∀ c ∈ Gd, good c := fun c hc => by
    by_contra h
    exact hc (subset_toMeasurable P _ h)
  set S' : ℝ≥0 → PCode → ℝ := fun t c => if c ∈ Gd then S t c else π with hS'
  have hSm : ∀ t, Measurable[F' t] (S' t) := by
    intro t
    have hpast := hX.2.2.2.1 t
    have h1 : Measurable[F t] (S t) := by
      have hW : Measurable[F t] (fun c => (X c).W t) := by
        have := (measurable_pi_apply t).comp (measurable_fst.comp hpast)
        simpa only [Function.comp_def, Radial.past, min_self] using this
      have hV : Measurable[F t] (fun c => (X c).V j.val t) := by
        have := (measurable_pi_apply t).comp
          ((measurable_pi_apply j.val).comp (measurable_fst.comp (measurable_snd.comp hpast)))
        simpa only [Function.comp_def, Radial.past, min_self] using this
      exact (hV.add_const _).sub hW
    exact Measurable.ite (F'.mono zero_le _ hGd0)
      (h1.mono (Ito.le_usualAugmentation F P t) le_rfl) measurable_const
  have hS'c : ∀ c, Continuous (fun t => S' t c) := fun c => by
    by_cases hc : c ∈ Gd
    · simpa [hS', hc] using hSc c
    · simpa [hS', hc] using continuous_const
  have hS'I : ∀ c t, S' t c ∈ Icc 0 (2 * π) := fun c t => by
    by_cases hc : c ∈ Gd
    · simpa [hS', hc] using (hGg c hc).1 t
    · simp only [hS', if_neg hc]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  set Y : ℕ → ℝ≥0 → PCode → ℝ := fun N t c =>
    max 0 (1 - |S' t c - π|) * max 0 (min 1 ((t : ℝ) - N + 1)) with hY
  have hYm : ∀ N t, Measurable[F' t] (Y N t) := fun N t => by
    have hg : Measurable (fun x : ℝ => max 0 (1 - |x - π|) * max 0 (min 1 ((t : ℝ) - N + 1))) :=
      ((continuous_const.max (continuous_const.sub
        (continuous_id.sub continuous_const).abs)).mul continuous_const).measurable
    exact Measurable.comp (g := fun x : ℝ => max 0 (1 - |x - π|) *
      max 0 (min 1 ((t : ℝ) - N + 1))) hg (hSm t)
  have hYc : ∀ N c, Continuous (fun t => Y N t c) := fun N c =>
    (continuous_const.max (continuous_const.sub ((hS'c c).sub continuous_const).abs)).mul
      (continuous_const.max (continuous_const.min
        ((NNReal.continuous_coe.sub continuous_const).add continuous_const)))
  have hY1 : ∀ (N : ℕ) t c, 1 ≤ |Y N t c| ↔ S' t c = π ∧ (N : ℝ≥0) ≤ t := by
    intro N t c
    have h1 : max 0 (1 - |S' t c - π|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (S' t c - π)])
    have h2 : max 0 (min 1 ((t : ℝ) - N + 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h10 : 0 ≤ max 0 (1 - |S' t c - π|) := le_max_left _ _
    have h20 : 0 ≤ max 0 (min 1 ((t : ℝ) - N + 1)) := le_max_left _ _
    have hcast : (N : ℝ≥0) ≤ t ↔ (N : ℝ) ≤ t := by rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    simp only [hY]
    rw [abs_of_nonneg (mul_nonneg h10 h20)]
    constructor
    · intro h
      have ha1 : 1 ≤ max 0 (1 - |S' t c - π|) := h.trans (mul_le_of_le_one_right h10 h2)
      have ha2 : 1 ≤ max 0 (min 1 ((t : ℝ) - N + 1)) := h.trans (mul_le_of_le_one_left h20 h1)
      rw [le_max_iff] at ha1 ha2
      have hb1 := ha1.resolve_left (by norm_num)
      have hb2 := (le_min_iff.1 (ha2.resolve_left (by norm_num))).2
      refine ⟨?_, hcast.2 (by linarith)⟩
      have : |S' t c - π| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    · rintro ⟨h, ht⟩
      have ht' := hcast.1 ht
      rw [h, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one,
        min_eq_left (by linarith : (1 : ℝ) ≤ (t : ℝ) - N + 1), max_eq_right zero_le_one, one_mul]
  have hrestart : ∀ N T : ℕ, ∀ᵐ c ∂P, c ∈ Gd → S' (Semimart.hitTime (Y N) T c) c = π →
      ∃ t, S' (Semimart.hitTime (Y N) T c + t) c = 0 := by
    intro N T
    set τ : PCode → ℝ≥0 := Semimart.hitTime (Y N) T with hτdef
    have hτ : IsStoppingTime F' (fun c => (τ c : WithTop ℝ≥0)) :=
      Semimart.isStoppingTime_hitTime (hYm N) (hYc N) T
    have hstop : ∀ t, Measurable[restartFiltration F' τ hτ t] (fun c => S' (τ c + t) c) := by
      intro t
      have hprog : ProgMeasurable F' S' :=
        StronglyAdapted.progMeasurable_of_continuous (fun s => (hSm s).stronglyMeasurable) hS'c
      exact measurable_stoppedValue hprog (isStoppingTime_add_const hτ t)
    have hτGd : MeasurableSet[restartFiltration F' τ hτ 0] Gd := by
      rw [restartFiltration_apply]
      exact (isStoppingTime_add_const hτ 0).le_measurableSpace_of_const_le
        (fun _ => bot_le) _ hGd0
    set G := Gd ∩ {c | S' (τ c) c = π} with hG
    have hGm : MeasurableSet[restartFiltration F' τ hτ 0] G := by
      refine hτGd.inter ?_
      have h0 := hstop 0
      simp only [add_zero] at h0
      exact h0 (measurableSet_singleton π)
    have hGval : ∀ c ∈ G, ∀ s, S' s c = S s c := fun c hc s => if_pos hc.1
    have hH : LbHyp (restartFiltration F' τ hτ) P ((a.ρ j + 2) / 2) (q * μ) (-Real.sqrt q) π
        (fun t c => S' (τ c + t) c) (smShift codeNoise τ) G := by
      have hB' := filteredBrownian_restart hB (fun c => continuous_codeNoise c) hτ
      refine ⟨hB', fun c => ?_, fun c => ?_, hGm, hstop, fun c => ?_, fun c t => hS'I c _,
        fun c hc t => ?_, fun c hc t => ?_, by linarith, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩⟩
      · exact ((continuous_codeNoise c).comp (continuous_const.add continuous_id)).sub
          continuous_const
      · simp [smShift]
      · exact (hS'c c).comp (continuous_const.add continuous_id)
      all_goals
        have hg := hGg c hc.1
        have hval : (fun s => S' s c) = fun s => S s c := funext (hGval c hc)
        have hcot : ∀ T : ℝ≥0, IntervalIntegrable
            (fun u : ℝ => Real.cot (S u.toNNReal c / 2)) volume 0 T := fun T =>
          GapContraction.intervalIntegrable_cot (X := fun s => S s c) (t := T) (hSc c) (hg.2.1 T)
        have hncS : noCollisionTime (fun s => S (τ c + s) c) t :=
          noCollisionTime_shift (X := fun s => S s c) (hg.2.1 (τ c + t))
      · have hx : (fun s => S' (τ c + s) c) = fun s => S (τ c + s) c :=
          funext fun s => hGval c hc _
        rw [hx]; exact hncS
      · have h1 := hg.2.2.1 (τ c + t)
        have h2 := hg.2.2.1 (τ c)
        have h3 : S (τ c) c = π := (hGval c hc _).symm.trans hc.2
        have htn : ∀ u : ℝ, 0 ≤ u → ((τ c : ℝ) + u).toNNReal = τ c + u.toNNReal := fun u hu => by
          rw [Real.toNNReal_add (τ c).coe_nonneg hu, Real.toNNReal_coe]
        have hint : (∫ u in (0 : ℝ)..t,
              ((a.ρ j + 2) / 2 * Real.cot (S' (τ c + u.toNNReal) c / 2) - q * μ)) =
            (a.ρ j + 2) / 2 * (cotInt (fun s => S s c) (τ c + t) -
              cotInt (fun s => S s c) (τ c)) - q * μ * t := by
          have hsub : cotInt (fun s => S s c) (τ c + t) - cotInt (fun s => S s c) (τ c) =
              ∫ u in (0 : ℝ)..t, Real.cot (S (τ c + u.toNNReal) c / 2) := by
            unfold cotInt
            rw [intervalIntegral.integral_interval_sub_left (hcot _) (hcot _)]
            have h := intervalIntegral.integral_comp_add_left
              (a := (0 : ℝ)) (b := t) (fun u : ℝ => Real.cot (S u.toNNReal c / 2)) (τ c : ℝ)
            rw [add_zero, ← NNReal.coe_add] at h
            rw [← h]
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [uIcc_of_le t.coe_nonneg] at hu
            simp only [htn u hu.1]
          have hi : IntervalIntegrable
              (fun u : ℝ => Real.cot (S (τ c + u.toNNReal) c / 2)) volume 0 t :=
            GapContraction.intervalIntegrable_cot (X := fun s => S (τ c + s) c) (t := t)
              ((hSc c).comp (continuous_const.add continuous_id)) hncS
          rw [hsub, intervalIntegral.integral_congr (g := fun u =>
              (a.ρ j + 2) / 2 * Real.cot (S (τ c + u.toNNReal) c / 2) - q * μ)
              (fun u _ => by simp only [hGval c hc]),
            intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
          simp [mul_comm]
        change S' (τ c + t) c = π + -Real.sqrt q * smShift codeNoise τ t c + _
        rw [hint, hGval c hc]
        simp only [smShift]
        push_cast at h1 ⊢
        linear_combination h1 - h2 + h3
    have h := hH.ae_hit (μ := μ) hq rfl (by rw [neg_sq, Real.sq_sqrt hq.le])
      (by linarith) Real.pi_pos
    filter_upwards [h] with c hc hcG hπ
    exact hc ⟨hcG, hπ⟩
  have hfin : ∀ᵐ c ∂P, Continuous ((X c).gap a j) ∧
      ∀ N : ℕ, ∃ t : ℝ≥0, (N : ℝ≥0) ≤ t ∧ (X c).gap a j t = 0 := by
    have hG : ∀ᵐ c ∂P, c ∈ Gd := by
      rw [ae_iff]; simpa [hGd] using hbad0
    filter_upwards [hG, ae_all_iff.2 (fun N => ae_all_iff.2 (hrestart N))] with c hc hr
    refine ⟨hSc c, fun N => ?_⟩
    obtain ⟨t0, ht0, hπ⟩ := (hGg c hc).2.2.2 N
    obtain ⟨T, hT⟩ := exists_nat_gt t0
    have hS'S : ∀ s, S' s c = S s c := fun s => if_pos hc
    have hex : MathFin.exitTime (Y N) 1 c ≤ (t0 : WithTop ℝ≥0) :=
      (MathFin.exitTime_le_iff (hYc N) 1 t0 c).2
        ⟨t0, ⟨bot_le, le_rfl⟩,
          by exact_mod_cast (hY1 N t0 c).2 ⟨(hS'S _).trans hπ, ht0⟩⟩
    set τ := Semimart.hitTime (Y N) T c with hτ
    have hcoe : (τ : WithTop ℝ≥0) = MathFin.exitTime (Y N) 1 c := by
      rw [hτ, Semimart.coe_hitTime]
      exact min_eq_left (hex.trans (WithTop.coe_le_coe.2 hT.le))
    have hτY : S' τ c = π ∧ (N : ℝ≥0) ≤ τ := by
      obtain ⟨s, hs, h1⟩ := (MathFin.exitTime_le_iff (hYc N) 1 τ c).1 hcoe.ge
      have h2 : MathFin.exitTime (Y N) 1 c ≤ (s : WithTop ℝ≥0) :=
        (MathFin.exitTime_le_iff (hYc N) 1 s c).2
          ⟨s, ⟨bot_le, le_rfl⟩, h1⟩
      rw [← hcoe, WithTop.coe_le_coe] at h2
      have hsτ : s = τ := le_antisymm hs.2 h2
      exact hsτ ▸ (hY1 N s c).1 (by exact_mod_cast h1)
    obtain ⟨t, ht⟩ := hr N T hc hτY.1
    exact ⟨τ + t, hτY.2.trans le_self_add, (hS'S _).symm.trans ht⟩
  rw [← hLaw]
  exact ae_radial_of_experiment hX.2.1 hXc hfin

end IGBlueprint.Lib.N36_3
