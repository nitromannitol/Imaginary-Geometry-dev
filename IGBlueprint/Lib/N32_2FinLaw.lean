import IGBlueprint.Lib.N32_2FinClock

/-!
# Node 32.2, step 9: the set of the second clause is measurable

A contour is observed through its values at fixed times and through the event that it is continuous. For a continuous curve all
conditions of `atArea` and `centered` are read from rational times:
* `Hit c a b z`: the point `z` is in the image of `[a, b]`, that is, near values at rational times of `[a, b]`;
* the curve leaves every disc (`far_iff`), and then it is onto when it visits a dense sequence of points (`onto_iff`);
* the area of a rational time interval is a measurable function, and rational time intervals suffice (`area_iff`);
* the first visit to the origin is at the time `0` when `η 0 = 0` and no rational time interval left of `0` hits the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint

/-! ### Measurable observations -/

open scoped Classical in
theorem meas_cont : MeasurableSet {c : Contour | Continuous c.η} := by
  have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  have h1 := h.snd (measurableSet_singleton true)
  have e : {c : Contour | Continuous c.η} = (fun c : Contour => decide (Continuous c.η)) ⁻¹' {true} := by
    ext c; simp
  rw [e]; exact h1

open scoped Classical in
theorem meas_eval (t : ℝ) : Measurable fun c : Contour => c.η t := by
  have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  exact (measurable_pi_apply t).comp h.fst

/-- The point `z` is a limit of values at rational times of `[a, b]`. -/
def Hit (η : ℝ → ℂ) (a b : ℝ) (z : ℂ) : Prop := ∀ n : ℕ, ∃ s : ℚ, (a ≤ s ∧ (s : ℝ) ≤ b) ∧ dist z (η s) < 1 / (n + 1)

theorem hit_iff {η : ℝ → ℂ} (hη : Continuous η) {a b : ℝ} (hab : a < b) (z : ℂ) : Hit η a b z ↔ z ∈ η '' Icc a b := by
  constructor
  · intro h
    rw [← (isCompact_Icc.image hη).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s, hs, hd⟩ := h n
    exact ⟨η s, ⟨s, hs, rfl⟩, hd.trans hn⟩
  · rintro ⟨t, ht, rfl⟩ n
    have hU : IsOpen (η ⁻¹' Metric.ball (η t) (1 / (n + 1))) := Metric.isOpen_ball.preimage hη
    rw [← closure_Ioo hab.ne] at ht
    obtain ⟨s, hs⟩ := mem_closure_iff.1 ht _ hU (Metric.mem_ball_self Nat.one_div_pos_of_nat)
    obtain ⟨_, hr, r, rfl⟩ := Rat.isDenseEmbedding_coe_real.dense.inter_open_nonempty _ (hU.inter isOpen_Ioo) ⟨s, hs⟩
    exact ⟨r, ⟨hr.2.1.le, hr.2.2.le⟩, by rw [dist_comm]; exact hr.1⟩

theorem meas_hit (a b : ℝ) : Measurable fun x : Contour × ℂ => Hit x.1.η a b x.2 := by
  refine Measurable.forall fun n => Measurable.exists fun s => measurable_const.and ?_
  exact measurableSet_setOfPred.1
    (measurableSet_lt (measurable_snd.dist ((meas_eval s).comp measurable_fst)) measurable_const)

theorem meas_hit_at (a b : ℝ) (z : ℂ) : Measurable fun c : Contour => Hit c.η a b z :=
  (meas_hit a b).comp (measurable_id.prodMk measurable_const)

theorem meas_area (a b : ℝ) : Measurable fun c : Contour => volume {z | Hit c.η a b z} :=
  measurable_measure_prodMk_left (ν := volume) (measurableSet_setOfPred.2 (meas_hit a b))

/-! ### The conditions for a continuous curve -/

/-- The curve leaves every disc in the future, read at rational times. -/
def Far (η : ℝ → ℂ) : Prop := ∀ N : ℕ, ∃ m : ℕ, ∀ s : ℚ, (m : ℝ) ≤ s → (N : ℝ) ≤ ‖η s‖

theorem pole_iff {η : ℝ → ℂ} {l : Filter ℝ} : Tendsto (pt ∘ η) l (𝓝 pole) ↔ Tendsto η l (cocompact ℂ) := by
  have e : cocompact ℂ = comap pt (𝓝 pole) := by
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.comap_coe_nhds_infty.symm
  rw [e, tendsto_comap_iff]

theorem far_iff {η : ℝ → ℂ} (hη : Continuous η) : Far η ↔ Tendsto (pt ∘ η) atTop (𝓝 pole) := by
  rw [pole_iff, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  constructor
  · intro h
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge M
    obtain ⟨m, hm⟩ := h N
    have hcl : IsClosed {t | (N : ℝ) ≤ ‖η t‖} := isClosed_le continuous_const hη.norm
    have hsub : Ioi (m : ℝ) ⊆ {t | (N : ℝ) ≤ ‖η t‖} := by
      refine (Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter isOpen_Ioi).trans (closure_minimal ?_ hcl)
      rintro _ ⟨ht, s, rfl⟩
      exact hm s (le_of_lt ht)
    filter_upwards [Ioi_mem_atTop (m : ℝ)] with t ht
    exact hN.trans (hsub ht)
  · intro h N
    obtain ⟨a, ha⟩ := (tendsto_atTop.1 h N).exists_forall_of_atTop
    obtain ⟨m, hm⟩ := exists_nat_ge a
    exact ⟨m, fun s hs => ha s (hm.trans hs)⟩

theorem far_neg_iff {η : ℝ → ℂ} (hη : Continuous η) : Far (fun t => η (-t)) ↔ Tendsto (pt ∘ η) atBot (𝓝 pole) := by
  rw [far_iff (η := fun t => η (-t)) (hη.comp continuous_neg)]
  constructor
  · intro h
    exact (h.comp tendsto_neg_atBot_atTop).congr fun t => by simp only [Function.comp_apply, neg_neg]
  · exact fun h => h.comp tendsto_neg_atTop_atBot

theorem onto_iff {η : ℝ → ℂ} (hη : Continuous η) (h1 : Tendsto (pt ∘ η) atBot (𝓝 pole)) (h2 : Tendsto (pt ∘ η) atTop (𝓝 pole)) :
    (∀ k : ℕ, ∃ m : ℕ, Hit η (-(m + 1)) (m + 1) (TopologicalSpace.denseSeq ℂ k)) ↔ Function.Surjective η := by
  have hlt : ∀ m : ℕ, (-(m + 1) : ℝ) < m + 1 := fun m => by have := m.cast_nonneg (α := ℝ); linarith
  constructor
  · intro h
    have hp : IsProperMap η := isProperMap_iff_tendsto_cocompact.2 ⟨hη, by
      rw [cocompact_eq_atBot_atTop (α := ℝ)]; exact (pole_iff.1 h1).sup (pole_iff.1 h2)⟩
    have hd : DenseRange η := (TopologicalSpace.denseRange_denseSeq ℂ).mono (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := h k
      exact image_subset_range _ _ ((hit_iff hη (hlt m) _).1 hm))
    exact range_eq_univ.1 (hp.isClosed_range.closure_eq.symm.trans hd.closure_eq)
  · intro h k
    obtain ⟨t, ht⟩ := h (TopologicalSpace.denseSeq ℂ k)
    obtain ⟨m, hm⟩ := exists_nat_ge |t|
    have := abs_le.1 hm
    exact ⟨m, (hit_iff hη (hlt m) _).2 ⟨t, ⟨by linarith, by linarith⟩, ht⟩⟩

theorem area_iff {η : ℝ → ℂ} (hη : Continuous η) :
    (∀ s t : ℚ, s < t → volume {z | Hit η s t z} = ENNReal.ofReal (t - s)) ↔
      ∀ s t : ℝ, s ≤ t → volume (η '' Icc s t) = ENNReal.ofReal (t - s) := by
  have hs : ∀ s t : ℚ, s < t → {z | Hit η s t z} = η '' Icc (s : ℝ) t := fun s t hst => by
    ext z; exact hit_iff hη (by exact_mod_cast hst) z
  constructor
  · intro h
    have hr : ∀ s t : ℚ, s < t → ivl η s t = t - s := fun s t hst => by
      have h1 : (s : ℝ) < t := by exact_mod_cast hst
      rw [ivl, ← hs s t hst, h s t hst, ENNReal.toReal_ofReal (by linarith)]
    have hm : ∀ a b a' b' : ℝ, a' ≤ a → b ≤ b' → ivl η a b ≤ ivl η a' b' := fun a b a' b' h1 h2 =>
      ENNReal.toReal_mono (ivl_top hη _ _) (measure_mono (image_mono (Icc_subset_Icc h1 h2)))
    intro s t hst
    have key : ivl η s t = t - s := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
      · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show s - ε / 2 < s by linarith)
        obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show t < t + ε / 2 by linarith)
        have h1 := hr a b (by exact_mod_cast (ha'.trans_le hst).trans hb)
        have h2 := hm s t a b ha'.le hb.le
        linarith
      · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show s < s + ε / 2 by linarith)
        obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show t - ε / 2 < t by linarith)
        rcases lt_or_ge a b with hab | hab
        · have h1 := hr a b hab
          have h2 := hm a b s t ha.le hb'.le
          linarith
        · have h1 : (b : ℝ) ≤ a := by exact_mod_cast hab
          have h2 := ivl_nonneg (η := η) s t
          linarith
    rw [← key, ivl, ENNReal.ofReal_toReal (ivl_top hη _ _)]
  · intro h s t hst
    rw [hs s t hst]; exact h s t (by exact_mod_cast hst.le)

theorem center_iff {η : ℝ → ℂ} (hη : Continuous η) (h1 : Tendsto (pt ∘ η) atBot (𝓝 pole)) (h2 : Function.Surjective η) :
    (η 0 = 0 ∧ ∀ a b : ℚ, a < b → b < 0 → ¬ Hit η a b 0) ↔ sInf (η ⁻¹' {0}) = 0 := by
  constructor
  · rintro ⟨h0, h⟩
    refine IsLeast.csInf_eq ⟨h0, fun t ht => ?_⟩
    by_contra hlt
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (not_le.1 hlt)
    obtain ⟨a, ha⟩ := exists_rat_lt t
    have hab : (a : ℝ) < b := ha.trans hb
    exact h a b (by exact_mod_cast hab) (by exact_mod_cast hb') ((hit_iff hη hab 0).2 ⟨t, ⟨ha.le, hb.le⟩, ht⟩)
  · intro h
    have hcl : IsClosed (η ⁻¹' {0}) := isClosed_singleton.preimage hη
    have hbd : BddBelow (η ⁻¹' {0}) := by
      have hev : ∀ᶠ t in atBot, η t ∈ ({0} : Set ℂ)ᶜ := (pole_iff.1 h1) isCompact_singleton.compl_mem_cocompact
      obtain ⟨a, ha⟩ := hev.exists_forall_of_atBot
      exact ⟨a, fun t ht => le_of_not_ge fun hta => ha t hta ht⟩
    refine ⟨?_, fun a b hab hb hit => ?_⟩
    · have := hcl.csInf_mem (h2 0) hbd
      rwa [h] at this
    · obtain ⟨t, ht, h0⟩ := (hit_iff hη (by exact_mod_cast hab) 0).1 hit
      have h3 := csInf_le hbd h0
      rw [h] at h3
      have h4 : (b : ℝ) < 0 := by exact_mod_cast hb
      linarith [ht.2]

/-! ### The step -/

/-- The conditions of the second clause, read at rational times. -/
def Read (η : ℝ → ℂ) : Prop :=
  (Far (fun t => η (-t)) ∧ Far η) ∧ (∀ k : ℕ, ∃ m : ℕ, Hit η (-(m + 1)) (m + 1) (TopologicalSpace.denseSeq ℂ k)) ∧
    (∀ s t : ℚ, s < t → volume {z | Hit η s t z} = ENNReal.ofReal (t - s)) ∧
    (η 0 = 0 ∧ ∀ a b : ℚ, a < b → b < 0 → ¬ Hit η a b 0)

theorem read_iff (c : Contour) : (c.atArea ∧ c.centered) ↔ Continuous c.η ∧ Read c.η := by
  constructor
  · rintro ⟨⟨⟨hη, h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨hη, ⟨(far_neg_iff hη).2 h1, (far_iff hη).2 h2⟩, (onto_iff hη h1 h2).2 h3, (area_iff hη).2 h4,
      (center_iff hη h1 h3).2 h5⟩
  · rintro ⟨hη, ⟨h1, h2⟩, h3, h4, h5⟩
    have h1' := (far_neg_iff hη).1 h1
    have h2' := (far_iff hη).1 h2
    have h3' := (onto_iff hη h1' h2').1 h3
    exact ⟨⟨⟨hη, h1', h2'⟩, h3', (area_iff hη).1 h4⟩, (center_iff hη h1' h3').1 h5⟩

theorem meas_read : Measurable fun c : Contour => Read c.η := by
  have hn : ∀ (t N : ℝ), Measurable fun c : Contour => N ≤ ‖c.η t‖ := fun t N =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const (meas_eval t).norm)
  refine Measurable.and (Measurable.and ?_ ?_) (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_)))
  · exact Measurable.forall fun N => Measurable.exists fun m => Measurable.forall fun s => measurable_const.imp (hn _ _)
  · exact Measurable.forall fun N => Measurable.exists fun m => Measurable.forall fun s => measurable_const.imp (hn _ _)
  · exact Measurable.forall fun k => Measurable.exists fun m => meas_hit_at _ _ _
  · exact Measurable.forall fun s => Measurable.forall fun t => measurable_const.imp ((meas_area _ _).eq_const _)
  · exact (meas_eval 0).eq_const 0
  · exact Measurable.forall fun a => Measurable.forall fun b =>
      measurable_const.imp (measurable_const.imp (meas_hit_at _ _ _).not)

/-- **Step 9: the set of the second clause is measurable.** -/
theorem lawStep : LawStep := by
  have e : {c : Contour | c.atArea ∧ c.centered} = {c | Continuous c.η} ∩ {c | Read c.η} := by
    ext c; exact read_iff c
  unfold LawStep
  rw [e]; exact meas_cont.inter (measurableSet_setOfPred.2 meas_read)

end IGBlueprint.Lib.N32_2Fin
