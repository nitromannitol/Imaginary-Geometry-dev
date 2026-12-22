import IGBlueprint.Lib.N8_4Defs
import IGBlueprint.Lib.N8_2FarSetup
import IGBlueprint.Lib.N8_2Mirror
import IGBlueprint.Lib.N8_2AgreeMeas
import IGBlueprint.Lib.N8_1_Dilation
import IGBlueprint.Lib.N37_3Opening

/-!
# Node 8.4: the first stage is small

Rescaled by `1 / a n`, the word is the fixed three-mark word `baseWord` with marks running to
`-∞` appended. The fixed word has finite life (2.6, mirrored). Each remote mark is removed with the
far-mark Girsanov setup of 8.2, which keeps the whole stage within any fixed radius.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib
open TopologicalSpace (denseSeq denseRange_denseSeq)

/-- Continuous paths, finite life, trace within `R` (read on a dense sequence of times). -/
def inside (R : ℝ) : Set Stage :=
  {a | N8_2AgreeMeas.Cont a ∧ a.life < ⊤ ∧ ‖a.η 0‖ ≤ R ∧
    ∀ n, (denseSeq ℝ≥0 n : ℝ≥0∞) < a.life → ‖a.η (denseSeq ℝ≥0 n)‖ ≤ R}

theorem measurableSet_inside (R : ℝ) : MeasurableSet (inside R) := by
  have hn : ∀ t : ℝ≥0, MeasurableSet {a : Stage | ‖a.η t‖ ≤ R} := fun t =>
    measurableSet_le (N8_2AgreeMeas.measurable_eta_at t).norm measurable_const
  have e : inside R = {a | N8_2AgreeMeas.Cont a} ∩ {a | a.life < ⊤} ∩ {a | ‖a.η 0‖ ≤ R} ∩
      ⋂ n, ({a : Stage | (denseSeq ℝ≥0 n : ℝ≥0∞) < a.life}ᶜ ∪
        {a | ‖a.η (denseSeq ℝ≥0 n)‖ ≤ R}) := by
    ext a
    simp only [inside, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
      and_assoc, imp_iff_not_or]
  rw [e]
  refine ((N8_2AgreeMeas.measurableSet_cont.inter
    (measurableSet_lt N8_2AgreeMeas.measurable_life measurable_const)).inter (hn 0)).inter
    (MeasurableSet.iInter fun n => ?_)
  exact (measurableSet_lt measurable_const N8_2AgreeMeas.measurable_life).compl.union (hn _)

theorem norm_le_of_inside {R : ℝ} {a : Stage} (h : a ∈ inside R) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ a.life) : ‖a.η t‖ ≤ R := by
  obtain ⟨hc, _, h0, hd⟩ := h
  rcases eq_or_ne t 0 with rfl | ht0
  · exact h0
  have hsub : Iio t ⊆ closure (Iio t ∩ range (denseSeq ℝ≥0)) :=
    (denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Iio
  have htc : t ∈ closure (Iio t ∩ range (denseSeq ℝ≥0)) := by
    refine closure_minimal hsub isClosed_closure ?_
    rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 ht0⟩]
    exact self_mem_Iic
  refine closure_minimal (t := {s | ‖a.η s‖ ≤ R}) ?_
    (isClosed_le hc.1.norm continuous_const) htc
  rintro s ⟨hs, n, rfl⟩
  exact hd n (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) ht)

/-- Agreement within `R` carries `inside R` across. -/
theorem inside_of_agree {w : Word} {R : ℝ} {a b : Stage} (ha : a ∈ inside R)
    (hab : N8_2Up.AgreeWithin w R a b) (hb : N8_2AgreeMeas.Cont b) : b ∈ inside R := by
  have hL : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal ha.2.1.ne
  have hag : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ a.life → b.η s = a.η s ∧
      ((s : ℝ≥0∞) = a.life → b.life = a.life) := fun s hs => by
    have h := hab s hs fun u hu => norm_le_of_inside ha (le_trans (ENNReal.coe_le_coe.2 hu) hs)
    exact ⟨h.2.1, h.2.2.2.2⟩
  have hlife : b.life = a.life := (hag _ hL.le).2 hL
  refine ⟨hb, hlife ▸ ha.2.1, ?_, fun n hn => ?_⟩
  · have h := (hag 0 (by simp)).1
    rw [h]
    exact ha.2.2.1
  · rw [hlife] at hn
    rw [(hag _ hn.le).1]
    exact norm_le_of_inside ha hn.le

theorem continuous_eta_of_generated {a : Stage} (h : a.generated) : Continuous a.η := by
  have hc := h.1.2.1
  by_cases hl : a.life = ⊤
  · have e : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} = univ := by
      ext t
      simp [hl]
    rw [e] at hc
    exact continuousOn_univ.1 hc
  have hL : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
  have e : a.η = fun t => a.η (min t a.life.toNNReal) := by
    funext t
    rcases le_total t a.life.toNNReal with ht | ht
    · rw [min_eq_left ht]
    · rw [min_eq_right ht]
      exact h.2.2.1 t (hL ▸ ENNReal.coe_le_coe.2 ht)
  rw [e]
  refine hc.comp_continuous (continuous_id.min continuous_const) fun t => ?_
  exact le_trans (ENNReal.coe_le_coe.2 (min_le_right _ _)) hL.le

theorem ae_cont_stageLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, N8_2AgreeMeas.Cont a := by
  obtain ⟨e, X, hR, hL⟩ := N2_6.isStageLaw_stageLaw hk hw
  rw [← hL.2]
  refine (ae_map_iff hR.1.aemeasurable N8_2AgreeMeas.measurableSet_cont).2 ?_
  filter_upwards [hR.2.2] with ω hω
  exact ⟨continuous_eta_of_generated hω.2, hω.1.1, hω.1.2.1⟩

/-- The cost of removing one remote mark of weight `c` at distance `d` within radius `R`. -/
def farCost (k R d c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (√(Real.exp ((R ^ 2 / 2 + 2) * (c / d) ^ 2 / k) - 1))

/-- Remove the remote marks one at a time, from the farthest. -/
theorem chain {k : ℝ} (hk : 0 < k) {V : Word} (hV : V.ready) {R d : ℝ} (hR : 0 < R)
    (hd : 1 ≤ d) (L : List (ℝ × ℝ)) (hfar : ∀ p ∈ L, p.1 + d + 1 ≤ -(7 * R))
    (hL : L.Pairwise fun p q => q.1 ≤ p.1) (hVL : ∀ p ∈ L, ∀ q ∈ V.left, p.1 ≤ q.1) :
    (⟨V.left ++ L, V.right⟩ : Word).ready ∧
      stageLaw k ⟨V.left ++ L, V.right⟩ (inside R)ᶜ ≤
        stageLaw k V (inside R)ᶜ + (L.map fun p => farCost k R d p.2).sum := by
  induction L using List.reverseRecOn with
  | nil =>
    have e : (⟨V.left ++ [], V.right⟩ : Word) = V := by simp
    rw [e]
    exact ⟨hV, by simp⟩
  | append_singleton L p ih =>
    have hp : p ∈ L ++ [p] := List.mem_append_right _ (List.mem_singleton_self p)
    obtain ⟨hw, hle⟩ := ih (fun q hq => hfar q (List.mem_append_left _ hq))
      (hL.sublist (List.sublist_append_left _ _))
      (fun q hq => hVL q (List.mem_append_left _ hq))
    set B : Word := ⟨V.left ++ L, V.right⟩ with hB
    have he : (⟨V.left ++ (L ++ [p]), V.right⟩ : Word) = N8_2Up.farLeft B p.1 p.2 := by
      simp [N8_2Up.farLeft, hB, List.append_assoc]
    have hp0 : p.1 < 0 := by
      have := hfar p hp
      linarith
    have hmin : ∀ q ∈ B.left, p.1 ≤ q.1 := by
      intro q hq
      rcases List.mem_append.1 hq with h | h
      · exact hVL p hp q h
      · exact (List.pairwise_append.1 hL).2.2 q h p (List.mem_singleton_self p)
    have hv : (N8_2Up.farLeft B p.1 p.2).ready := N8_2Up.ready_farLeft hw hmin hp0
    refine ⟨he ▸ hv, ?_⟩
    obtain ⟨J, hJ, hbad⟩ := N8_2AgreeMeas.exists_coupling_of_tiltData
      (N8_2FarTilt.tiltData_of_setup
        (N8_2FarSetup.farSetup hk hw hv hp0.le hd hR (hfar p hp)))
    have hm := (measurableSet_inside R).compl
    have h2 : stageLaw k (N8_2Up.farLeft B p.1 p.2) (inside R)ᶜ =
        J (Prod.snd ⁻¹' (inside R)ᶜ) := by
      rw [← hJ.2, Measure.map_apply measurable_snd hm]
    have h1 : J (Prod.fst ⁻¹' (inside R)ᶜ) = stageLaw k B (inside R)ᶜ := by
      rw [← hJ.1, Measure.map_apply measurable_fst hm]
    have hc : J (Prod.snd ⁻¹' {b | N8_2AgreeMeas.Cont b}ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd N8_2AgreeMeas.measurableSet_cont.compl, hJ.2]
      exact ae_iff.1 (ae_cont_stageLaw hk hv.1)
    have hsub : Prod.snd ⁻¹' (inside R)ᶜ ⊆ Prod.fst ⁻¹' (inside R)ᶜ ∪
        {z | ¬ N8_2Up.AgreeWithin B R z.1 z.2} ∪
        Prod.snd ⁻¹' {b | N8_2AgreeMeas.Cont b}ᶜ := by
      intro z hz
      by_contra h
      simp only [mem_union, mem_preimage, mem_compl_iff, mem_setOf_eq, not_or, not_not] at h
      exact hz (inside_of_agree h.1.1 h.1.2 h.2)
    rw [he, h2]
    calc J (Prod.snd ⁻¹' (inside R)ᶜ)
        ≤ J (Prod.fst ⁻¹' (inside R)ᶜ) + J {z | ¬ N8_2Up.AgreeWithin B R z.1 z.2} +
            J (Prod.snd ⁻¹' {b | N8_2AgreeMeas.Cont b}ᶜ) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ (stageLaw k V (inside R)ᶜ + (L.map fun p => farCost k R d p.2).sum) +
            farCost k R d p.2 + 0 := add_le_add (add_le_add (h1 ▸ hle) hbad) hc.le
      _ = _ := by simp [List.sum_append, add_assoc]

/-- The fixed word left after rescaling: heights `-2 - b` at `0`, jump `2 b` at `-1`. -/
def baseWord (k b : ℝ) : Word := ⟨[(0, -2 - b), (-1, 2 * b)], [(0, avoid k)]⟩

theorem baseWord_ready {k b : ℝ} (hk : 0 < k) (hb : b < 0) : (baseWord k b).ready := by
  have hA : (Word.adjacent (-2 - b) (avoid k)).ready :=
    N37_3.adjacent_ready (by linarith) (by unfold avoid; linarith)
  have h := N8_2Up.ready_farLeft (x := -1) (c := 2 * b) hA
    (by
      intro q hq
      simp only [Word.adjacent, List.mem_singleton] at hq
      rw [hq]
      norm_num) (by norm_num)
  exact h

theorem ae_life_baseWord {k b : ℝ} (hk : 0 < k) (hb : b < 0) :
    ∀ᵐ a ∂stageLaw k (baseWord k b), a.life < ⊤ := by
  have hl : (baseWord k b).total .left = -2 + b := by
    show (∑ i : Fin 2, ((baseWord k b).left.get i).2) = -2 + b
    rw [Fin.sum_univ_two]
    show (-2 - b) + 2 * b = -2 + b
    ring
  have hr : (baseWord k b).total .right = avoid k := by
    show (∑ i : Fin 1, ((baseWord k b).right.get i).2) = avoid k
    rw [Fin.sum_univ_one]
    rfl
  refine N8_2Mirror.leftFiniteLife hk (baseWord k b) (baseWord_ready hk hb)
    (⟨1, by simp [baseWord]⟩ : Fin (baseWord k b).left.length) ?_ (fun j => ?_) ?_ ?_
  · show (-1 : ℝ) < 0
    norm_num
  · exact Fin.le_def.2 (Nat.le_of_lt_succ j.2)
  · rw [hl]
    linarith
  · rw [hr]
    unfold avoid
    linarith

/-- The upward word of the wall with a small bottom interval. -/
theorem passWord_changeBottom (k : ℝ) {w : Wall} (hw : w.valid) {a : ℝ}
    (ha : ∀ i, a < w.pos i) :
    passWord k .left (w.changeBottom a) =
      ⟨(0, -2 + -w.bottom) :: (-a, 2 * w.bottom) :: w.steps.map (fun x => (-x.1, x.2)),
        [(0, avoid k)]⟩ := by
  set u := w.changeBottom a with hu
  have hval : ∀ r, u.val r = -w.bottom + ((if a ≤ r then 2 * w.bottom else 0) +
      ∑ i : Fin w.steps.length, if w.pos i ≤ r then w.diff i else 0) := fun r =>
    congrArg (fun z => -w.bottom + z)
      (Fin.sum_univ_succ (n := w.steps.length) fun i => if u.pos i ≤ r then u.diff i else 0)
  have hpr : ∀ r, u.prior r = -w.bottom + ((if a < r then 2 * w.bottom else 0) +
      ∑ i : Fin w.steps.length, if w.pos i < r then w.diff i else 0) := fun r =>
    congrArg (fun z => -w.bottom + z)
      (Fin.sum_univ_succ (n := w.steps.length) fun i => if u.pos i < r then u.diff i else 0)
  have h0 : u.val a - u.prior a = 2 * w.bottom := by
    have e1 : (∑ i : Fin w.steps.length, if w.pos i ≤ a then w.diff i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => absurd h (not_le.2 (ha i))
    have e2 : (∑ i : Fin w.steps.length, if w.pos i < a then w.diff i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => absurd h (not_lt.2 (ha i).le)
    rw [hval, hpr, e1, e2, if_pos le_rfl, if_neg (lt_irrefl a)]
    ring
  have hj : ∀ j : Fin w.steps.length, u.val (w.pos j) - u.prior (w.pos j) = w.diff j := by
    intro j
    have e : (∑ i : Fin w.steps.length, if w.pos i ≤ w.pos j then w.diff i else 0) -
        (∑ i : Fin w.steps.length, if w.pos i < w.pos j then w.diff i else 0) = w.diff j := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · rw [if_pos le_rfl, if_neg (lt_irrefl _), sub_zero]
      · intro i _ hij
        rcases lt_or_gt_of_ne hij with h | h
        · rw [if_pos (hw.1 h).le, if_pos (hw.1 h), sub_self]
        · rw [if_neg (not_le.2 (hw.1 h)), if_neg (not_lt.2 (hw.1 h).le), sub_self]
      · exact fun h => absurd (Finset.mem_univ j) h
    rw [hval, hpr, if_pos (ha j).le, if_pos (ha j), ← e]
    ring
  have hmap : w.steps.map (fun x => (x.1, (-2 + u.val x.1) - (-2 + u.prior x.1))) = w.steps := by
    conv_rhs => rw [← List.map_id w.steps]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
    refine Prod.ext rfl ?_
    show (-2 + u.val (w.pos j)) - (-2 + u.prior (w.pos j)) = w.diff j
    rw [add_sub_add_left_eq_sub]
    exact hj j
  have hsteps : u.steps.map (fun x => (x.1, (-2 + u.val x.1) - (-2 + u.prior x.1))) =
      (a, 2 * w.bottom) :: w.steps := by
    show (a, (-2 + u.val a) - (-2 + u.prior a)) ::
      w.steps.map (fun x => (x.1, (-2 + u.val x.1) - (-2 + u.prior x.1))) = _
    rw [hmap, add_sub_add_left_eq_sub, h0]
  show (⟨(0, -2 + -w.bottom) ::
    (u.steps.map (fun x => (x.1, (-2 + u.val x.1) - (-2 + u.prior x.1)))).map
      (fun x => (Side.left.sign * x.1, x.2)), [(0, avoid k)]⟩ : Word) = _
  rw [hsteps]
  simp [Side.sign]

theorem smallFirst {k : ℝ} (hk : ordinary k) : SmallFirst k := by
  intro w a hw hb ha hlim ε hε
  have hk0 : 0 < k := hk.1
  set V : Word := baseWord k w.bottom with hVdef
  have hV : V.ready := baseWord_ready hk0 hb
  haveI := StageLaw.isProbabilityMeasure_stageLaw hk0 hV.1
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  -- a radius for the fixed word
  obtain ⟨N, hN⟩ : ∃ N : ℕ, stageLaw k V (inside (N + 1))ᶜ < δ / 2 := by
    have h0 : stageLaw k V (⋂ N : ℕ, (inside (N + 1))ᶜ) = 0 := by
      have hae : ∀ᵐ x ∂stageLaw k V, ∃ N : ℕ, x ∈ inside (N + 1) := by
        filter_upwards [ae_cont_stageLaw hk0 hV.1, ae_life_baseWord hk0 hb] with x hc hl
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := x.life.toNNReal)).exists_bound_of_continuousOn
          hc.1.continuousOn
        obtain ⟨N, hN⟩ := exists_nat_ge C
        have hL : ((x.life.toNNReal : ℝ≥0) : ℝ≥0∞) = x.life := ENNReal.coe_toNNReal hl.ne
        refine ⟨N, hc, hl, ?_, fun n hn => ?_⟩
        · exact (hC 0 ⟨le_rfl, zero_le⟩).trans (hN.trans (by linarith))
        · refine (hC _ ⟨zero_le, ?_⟩).trans (hN.trans (by linarith))
          exact ENNReal.coe_le_coe.1 (hn.le.trans_eq hL.symm)
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
      exact fun ⟨N, hN⟩ => (mem_iInter.1 hx N) hN
    have ht : Tendsto (fun N : ℕ => stageLaw k V (inside (N + 1))ᶜ) atTop (𝓝 0) := by
      rw [← h0]
      refine tendsto_measure_iInter_atTop
        (fun N => (measurableSet_inside _).compl.nullMeasurableSet)
        (fun m n hmn => compl_subset_compl.2 fun x hx => ?_) ⟨0, measure_ne_top _ _⟩
      have hle : (m : ℝ) + 1 ≤ n + 1 := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      exact ⟨hx.1, hx.2.1, hx.2.2.1.trans hle, fun i hi => (hx.2.2.2 i hi).trans hle⟩
    exact (ht.eventually (gt_mem_nhds hδ2)).exists
  set R : ℝ := N + 1 with hRdef
  have hR : 0 < R := by positivity
  -- the remote marks
  have hs : Tendsto (fun n => √(a n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hlim
    rwa [Real.sqrt_zero] at h
  set L : ℕ → List (ℝ × ℝ) := fun n => w.steps.map (fun x => (-x.1 / a n, x.2)) with hLdef
  have hcost : Tendsto (fun n => ((L n).map fun p => farCost k R (√(a n))⁻¹ p.2).sum)
      atTop (𝓝 0) := by
    have h1 : ∀ x ∈ w.steps,
        Tendsto (fun n => farCost k R (√(a n))⁻¹ x.2) atTop (𝓝 0) := by
      intro x _
      have hg : Continuous fun s : ℝ =>
          √(Real.exp ((R ^ 2 / 2 + 2) * (x.2 * s) ^ 2 / k) - 1) := by fun_prop
      have h := ENNReal.tendsto_ofReal ((hg.tendsto 0).comp hs)
      simpa [farCost, Function.comp_def, div_inv_eq_mul] using h
    have h := tendsto_list_sum w.steps h1
    simpa [hLdef, List.map_map, Function.comp_def] using h
  have hfar : ∀ᶠ n in atTop, ∀ x ∈ w.steps, -x.1 / a n + (√(a n))⁻¹ + 1 ≤ -(7 * R) := by
    refine (w.steps.finite_toSet.eventually_all).2 fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
    have h := hs.add (hlim.mul_const (1 + 7 * R))
    rw [zero_mul, add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (hw.2 j))] with n hn
    have han := (ha n).1
    have h2 : (√(a n))⁻¹ + 1 + 7 * R ≤ (w.steps.get j).1 / a n := by
      rw [le_div_iff₀ han, add_mul, add_mul, inv_mul_eq_div, Real.div_sqrt]
      change √(a n) + a n * (1 + 7 * R) < (w.steps.get j).1 at hn
      nlinarith
    rw [neg_div]
    linarith
  have hd1 : ∀ᶠ n in atTop, 1 ≤ (√(a n))⁻¹ := by
    filter_upwards [hs.eventually (gt_mem_nhds one_pos)] with n hn
    exact (one_le_inv₀ (Real.sqrt_pos.2 (ha n).1)).2 hn.le
  have haR : ∀ᶠ n in atTop, a n * R < ε := by
    have h := hlim.mul_const R
    rw [zero_mul] at h
    exact h.eventually (gt_mem_nhds hε)
  filter_upwards [hfar, hd1, haR, hcost.eventually (gt_mem_nhds hδ2)] with n hf hd haRn hc
  have han := (ha n).1
  have hmem : ∀ p ∈ L n, p.1 + (√(a n))⁻¹ + 1 ≤ -(7 * R) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact hf x hx
  have hpw : (L n).Pairwise fun p q => q.1 ≤ p.1 := by
    refine List.pairwise_map.2 (List.pairwise_iff_get.2 fun i j hij => ?_)
    have h : (w.steps.get i).1 ≤ (w.steps.get j).1 := (hw.1 hij).le
    exact div_le_div_of_nonneg_right (neg_le_neg h) han.le
  have hVL : ∀ p ∈ L n, ∀ q ∈ V.left, p.1 ≤ q.1 := by
    intro p hp q hq
    have h1 : p.1 ≤ -1 := by
      have := hmem p hp
      linarith
    have h2 : q = (0, -2 - w.bottom) ∨ q = (-1, 2 * w.bottom) := by
      simpa [hVdef, baseWord] using hq
    rcases h2 with rfl | rfl
    · exact h1.trans (by norm_num)
    · exact h1
  obtain ⟨hrdy, hle⟩ := chain hk0 hV hR hd (L n) hmem hpw hVL
  set W : Word := passWord k .left (w.changeBottom (a n)) with hWdef
  have hdil : N61_1.wdil (a n)⁻¹ W = ⟨V.left ++ L n, V.right⟩ := by
    rw [hWdef, passWord_changeBottom k hw (ha n).2]
    have e1 : (a n)⁻¹ * -a n = -1 := by rw [mul_neg, inv_mul_cancel₀ han.ne']
    have e2 : ∀ y : ℝ, (a n)⁻¹ * -y = -y / a n := fun y => by ring
    simp [N61_1.wdil, hVdef, baseWord, hLdef, Function.comp_def, e1, e2,
      show -2 + -w.bottom = -2 - w.bottom by ring]
  have hWo : W.ordered := by
    have h := N61_1.ordered_wdil han hrdy.1
    rw [← hdil] at h
    have e : N61_1.wdil (a n) (N61_1.wdil (a n)⁻¹ W) = W := by
      simp [N61_1.wdil, Function.comp_def, mul_inv_cancel_left₀ han.ne']
    rwa [e] at h
  set c : ℝ≥0 := (a n).toNNReal ^ 2 with hcdef
  have hc0 : c ≠ 0 := pow_ne_zero 2 (Real.toNNReal_pos.2 han).ne'
  have hsc : √(c : ℝ) = a n := by
    rw [hcdef, NNReal.coe_pow, Real.coe_toNNReal _ han.le, Real.sqrt_sq han.le]
  have hbad : {x : Stage | ¬ (x.life < ⊤ ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ x.life → ‖x.η t‖ < ε)} ⊆
      N61_1.sdil c ⁻¹' (inside R)ᶜ := by
    intro x hx hin
    refine hx ?_
    set y := N61_1.sdil c x with hy
    have hcc : (c : ℝ≥0∞) ≠ 0 := by simpa using hc0
    have hyl : y.life = x.life / c := rfl
    have hxl : x.life < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hin.2.1.ne ?_
      rw [hyl, h, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]
    refine ⟨hxl, fun t ht => ?_⟩
    have hs' : ((t / c : ℝ≥0) : ℝ≥0∞) ≤ y.life := by
      rw [hyl, ENNReal.coe_div hc0]
      exact ENNReal.div_le_div_right ht _
    have h := norm_le_of_inside hin hs'
    have hyη : y.η (t / c) = (((a n)⁻¹ : ℝ) : ℂ) * x.η t := by
      show (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * x.η (c * (t / c)) = _
      rw [hsc, mul_div_cancel₀ t hc0]
    rw [hyη, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 han.le),
      inv_mul_le_iff₀ han] at h
    exact h.trans_lt haRn
  have hmap := N8_1StageAlign.map_sdil_stageLaw hk0 hWo hc0
  rw [hsc, hdil] at hmap
  calc stageLaw k W {x : Stage | ¬ (x.life < ⊤ ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ x.life → ‖x.η t‖ < ε)}
      ≤ stageLaw k W (N61_1.sdil c ⁻¹' (inside R)ᶜ) := measure_mono hbad
    _ = stageLaw k ⟨V.left ++ L n, V.right⟩ (inside R)ᶜ := by
        rw [← hmap, Measure.map_apply (N61_1.measurable_sdil hc0) (measurableSet_inside R).compl]
    _ ≤ stageLaw k V (inside R)ᶜ + ((L n).map fun p => farCost k R (√(a n))⁻¹ p.2).sum := hle
    _ ≤ δ / 2 + δ / 2 := add_le_add hN.le hc.le
    _ = δ := ENNReal.add_halves δ

end IGBlueprint.Lib.N8_4
