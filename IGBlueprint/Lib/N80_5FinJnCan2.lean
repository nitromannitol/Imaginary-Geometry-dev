import IGBlueprint.Lib.N80_5FinJnCan1

/-! # Node 80.5: `CanonicalReading`: the initial path is read canonically (2 of 3)

Taken over from the other group, `80.5/CanonicalReading.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

noncomputable section PartsAll

set_option autoImplicit false

section PartSep

set_option autoImplicit false

open Set Filter Topology MeasureTheory

open scoped NNReal Real

namespace IGBlueprint.Piece.Sep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.N21_3 IGBlueprint.Lib.RMk

variable {U : ℝ → ℝ}

/-- the images of the surviving points accumulate at the image of `c` -/
theorem closure_images (hU : Continuous U) {s t c : ℝ} (hst : s ≤ t) (hc : c ∈ Icc 0 (2 * π))
    (hne : {x | ∃ z, Sol U s t x z}.Nonempty) :
    F U s t c ∈ closure (F U s t '' {x | ∃ z, Sol U s t x z}) := by
  have hπ := Real.pi_pos
  set dom := {x | ∃ z, Sol U s t x z} with hdom
  by_cases hcd : c ∈ closure dom
  · exact image_closure_subset_closure_image (F_cont hU hst) ⟨c, hcd, rfl⟩
  have hopen : IsOpen dom := by
    refine Metric.isOpen_iff.2 fun x ⟨z, hz⟩ => ?_
    obtain ⟨δ, hδ, hm⟩ := hz.margin hst
    refine ⟨δ / 2, by positivity, fun m hm' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hm'
    obtain ⟨y, hy, -⟩ := hz.near hU hδ hm hst hm'.le
    exact ⟨y, hy⟩
  have hcn : c ∉ dom := fun h => hcd (subset_closure h)
  obtain ⟨x0, z0, hz0⟩ := hne
  obtain ⟨δ0, hδ0, hm0⟩ := hz0.margin hst
  set η := min δ0 1 with hη
  have hη0 : 0 < η := lt_min hδ0 one_pos
  have hηπ : η < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hm0' : ∀ r ∈ Icc s t, z0 r ∈ Icc η (2 * π - η) := fun r hr =>
    ⟨(min_le_left _ _).trans (hm0 r hr).1, (hm0 r hr).2.trans (by
      have := min_le_left δ0 1; linarith)⟩
  -- it suffices to find a boundary point `b` of `dom` which `c` merges with
  have fin : ∀ b : ℝ, b ∈ closure dom →
      (∀ δ > 0, ∃ r ∈ Icc s t, |F U s r c - F U s r b| ≤ δ) → F U s t c ∈ closure (F U s t '' dom) := by
    intro b hb h
    have he : F U s t c = F U s t b := by
      refine eq_of_forall_dist_le fun δ hδ => ?_
      obtain ⟨r, hr, h1⟩ := h δ hδ
      rw [Real.dist_eq, F_flow hU hr.1 hr.2 c, F_flow hU hr.1 hr.2 b]
      exact (F_lip hU hr.2 _ _).trans h1
    rw [he]
    exact image_closure_subset_closure_image (F_cont hU hst) ⟨b, hb, rfl⟩
  rcases lt_trichotomy c x0 with hlt | rfl | hgt
  swap; · exact absurd ⟨z0, hz0⟩ hcn
  · have hK : IsCompact (Icc c x0 ∩ domᶜ) := isCompact_Icc.inter_right hopen.isClosed_compl
    obtain ⟨b, hb⟩ := hK.exists_isGreatest ⟨c, ⟨le_rfl, hlt.le⟩, hcn⟩
    have hbx : b < x0 := lt_of_le_of_ne hb.1.1.2 fun h => hb.1.2 (h ▸ ⟨z0, hz0⟩)
    have hin : ∀ x, b < x → x ≤ x0 → x ∈ dom := fun x h1 h2 => by
      by_contra h
      exact absurd (hb.2 ⟨⟨hb.1.1.1.trans h1.le, h2⟩, h⟩) (not_le.2 h1)
    set a : ℕ → ℝ := fun k => b + (x0 - b) / (k + 1) with ha
    have haI : ∀ k, b < a k ∧ a k ≤ x0 := by
      intro k
      have h1 : 0 < (x0 - b) / (k + 1) := div_pos (sub_pos.2 hbx) (by positivity)
      have h2 : (x0 - b) / (k + 1) ≤ x0 - b :=
        div_le_self (sub_pos.2 hbx).le (by simp)
      simp only [ha]
      exact ⟨by linarith, by linarith⟩
    have halim : Tendsto a atTop (𝓝 b) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x0 - b)
      simp only [mul_one_div, mul_zero] at this
      simpa [ha] using this.const_add b
    have hbcl : b ∈ closure dom :=
      mem_closure_of_tendsto halim (Eventually.of_forall fun k => hin _ (haI k).1 (haI k).2)
    refine fin b hbcl fun δ hδ => ?_
    have hdie : ∃ r ∈ Icc s t, F U s r b < δ := by
      by_contra hcon
      push Not at hcon
      set η' := min η δ with hη'
      have hη'0 : 0 < η' := lt_min hη0 hδ
      choose y hy using fun k => hin _ (haI k).1 (haI k).2
      have hym : ∀ k, ∀ r ∈ Icc s t, y k r ∈ Icc η' (2 * π - η') := by
        intro k r hr
        rw [← F_solr hU (hy k) hr]
        constructor
        · exact (min_le_right _ _).trans ((hcon r hr).trans (F_mono hU hr.1 (haI k).1.le))
        · refine (F_mono hU hr.1 (haI k).2).trans ?_
          rw [F_solr hU hz0 hr]
          exact (hm0' r hr).2.trans (by have := min_le_left η δ; linarith)
      have hsol : Sol U s t b (fun r => F U s r b) := by
        refine sol_limit hU hst hη'0 ((min_le_left _ _).trans_lt hηπ) hy hym (fun r hr => ?_) halim
        exact (((F_cont hU hr.1).tendsto b).comp halim).congr fun k => F_solr hU (hy k) hr
      exact hb.1.2 ⟨_, hsol⟩
    obtain ⟨r, hr, h1⟩ := hdie
    refine ⟨r, hr, ?_⟩
    have h2 := F_mono hU hr.1 hb.1.1.1
    have h3 := (F_range hU hr.1 hc).1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hK : IsCompact (Icc x0 c ∩ domᶜ) := isCompact_Icc.inter_right hopen.isClosed_compl
    obtain ⟨b, hb⟩ := hK.exists_isLeast ⟨c, ⟨hgt.le, le_rfl⟩, hcn⟩
    have hbx : x0 < b := lt_of_le_of_ne hb.1.1.1 fun h => hb.1.2 (h ▸ ⟨z0, hz0⟩)
    have hin : ∀ x, x0 ≤ x → x < b → x ∈ dom := fun x h1 h2 => by
      by_contra h
      exact absurd (hb.2 ⟨⟨h1, h2.le.trans hb.1.1.2⟩, h⟩) (not_le.2 h2)
    set a : ℕ → ℝ := fun k => b - (b - x0) / (k + 1) with ha
    have haI : ∀ k, x0 ≤ a k ∧ a k < b := by
      intro k
      have h1 : 0 < (b - x0) / (k + 1) := div_pos (sub_pos.2 hbx) (by positivity)
      have h2 : (b - x0) / (k + 1) ≤ b - x0 :=
        div_le_self (sub_pos.2 hbx).le (by simp)
      simp only [ha]
      exact ⟨by linarith, by linarith⟩
    have halim : Tendsto a atTop (𝓝 b) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - x0)
      simp only [mul_one_div, mul_zero] at this
      simpa [ha] using this.const_sub b
    have hbcl : b ∈ closure dom :=
      mem_closure_of_tendsto halim (Eventually.of_forall fun k => hin _ (haI k).1 (haI k).2)
    refine fin b hbcl fun δ hδ => ?_
    have hdie : ∃ r ∈ Icc s t, 2 * π - δ < F U s r b := by
      by_contra hcon
      push Not at hcon
      set η' := min η δ with hη'
      have hη'0 : 0 < η' := lt_min hη0 hδ
      choose y hy using fun k => hin _ (haI k).1 (haI k).2
      have hym : ∀ k, ∀ r ∈ Icc s t, y k r ∈ Icc η' (2 * π - η') := by
        intro k r hr
        rw [← F_solr hU (hy k) hr]
        constructor
        · refine le_trans ?_ (F_mono hU hr.1 (haI k).1)
          rw [F_solr hU hz0 hr]
          exact (min_le_left _ _).trans (hm0' r hr).1
        · refine (F_mono hU hr.1 (haI k).2.le).trans ((hcon r hr).trans ?_)
          have := min_le_right η δ; linarith
      have hsol : Sol U s t b (fun r => F U s r b) := by
        refine sol_limit hU hst hη'0 ((min_le_left _ _).trans_lt hηπ) hy hym (fun r hr => ?_) halim
        exact (((F_cont hU hr.1).tendsto b).comp halim).congr fun k => F_solr hU (hy k) hr
      exact hb.1.2 ⟨_, hsol⟩
    obtain ⟨r, hr, h1⟩ := hdie
    refine ⟨r, hr, ?_⟩
    have h2 := F_mono hU hr.1 hb.1.1.2
    have h3 := (F_range hU hr.1 hc).2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

theorem passive (hU : Continuous U) (e : PlaneRay) (he : e.U = U)
    (hX : e.X = fun s => fullTurn - cutv U s) (T : ℝ) : e.passiveTo T := by
  have hπ := Real.pi_pos
  have hcut : ∀ s, e.cut s = cutv U s := fun s => by
    unfold PlaneRay.cut; rw [hX]; ring
  have himg : ∀ {s t x y : ℝ}, s ≤ t → e.oldPoint s t x y →
      y = F U s t x ∧ ∃ z, Sol U s t x z := by
    intro s t x y hst h
    obtain ⟨z, hz, hzt⟩ := sol_of_oldPoint hU he h hst
    exact ⟨by rw [F_sol hU hz hst, hzt], z, hz⟩
  refine ⟨fun s t hst _ x y h => ?_, fun s t hst _ hne => ?_⟩
  · have hst' := hst.le
    obtain ⟨hy, z, hz⟩ := himg hst' h
    obtain ⟨δ0, hδ0, hm0⟩ := hz.margin hst'
    set δ := min δ0 1 with hδ
    have hδ' : 0 < δ := lt_min hδ0 one_pos
    have hδπ : δ < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
    have hm : ∀ r ∈ Icc s t, z r ∈ Icc δ (2 * π - δ) := fun r hr =>
      ⟨(min_le_left _ _).trans (hm0 r hr).1, (hm0 r hr).2.trans (by
        have := min_le_left δ0 1; linarith)⟩
    have hm2 : ∀ r ∈ Icc s t, z r ∈ Icc (δ / 2) (2 * π - δ / 2) := fun r hr =>
      ⟨by linarith [(hm r hr).1], by linarith [(hm r hr).2]⟩
    have hyz : y = z t := by rw [hy, F_sol hU hz hst']
    rw [hcut, hcut, cutv_flow hU hst']
    constructor
    · intro hx
      set m := min ((x + cutv U s) / 2) (x + δ / 2) with hm'
      have h1 : x < m := lt_min (by linarith) (by linarith)
      have h2 : m ≤ cutv U s := (min_le_left _ _).trans (by linarith)
      have h3 : |m - x| ≤ δ / 2 := by
        rw [abs_of_pos (sub_pos.2 h1)]
        linarith [min_le_right ((x + cutv U s) / 2) (x + δ / 2)]
      obtain ⟨w, hw, hwm, hge, -⟩ := hz.near hU hδ' hm hst' h3
      have h4 := hz.strict hw hst' (by positivity) (by linarith) hm2 hwm (hge h1.le) h1
      rw [hyz]
      refine h4.trans_le ?_
      rw [← F_sol hU hw hst']
      exact F_mono hU hst' h2
    · intro hx
      set m := max ((x + cutv U s) / 2) (x - δ / 2) with hm'
      have h1 : m < x := max_lt (by linarith) (by linarith)
      have h2 : cutv U s ≤ m := le_trans (by linarith) (le_max_left _ _)
      have h3 : |m - x| ≤ δ / 2 := by
        rw [abs_of_neg (sub_neg.2 h1)]
        linarith [le_max_right ((x + cutv U s) / 2) (x - δ / 2)]
      obtain ⟨w, hw, hwm, -, hle⟩ := hz.near hU hδ' hm hst' h3
      have h4 := hw.strict hz hst' (by positivity) (by linarith) hwm hm2 (hle h1.le) h1
      rw [hyz]
      refine lt_of_le_of_lt ?_ h4
      rw [← F_sol hU hw hst']
      exact F_mono hU hst' h2
  · have hst' := hst.le
    have hS : {y | ∃ x, e.oldPoint s t x y} = F U s t '' {x | ∃ z, Sol U s t x z} := by
      ext y
      constructor
      · rintro ⟨x, h⟩
        obtain ⟨hy, hz⟩ := himg hst' h
        exact ⟨x, hz, hy.symm⟩
      · rintro ⟨x, ⟨z, hz⟩, rfl⟩
        rw [F_sol hU hz hst']
        exact ⟨x, oldPoint_of_sol hU he hz hst'⟩
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hS, hcut, cutv_flow hU hst']
      refine closure_images hU hst' (cutv_mem hU s) ?_
      rw [hS] at hne
      exact hne.of_image
    · rw [hcut] at hy ⊢
      rw [cutv_flow hU hst']
      exact (himg hst' hy).1.symm

/-! ## Measurability -/

theorem measurable_P {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ → ℝ) (hc : ∀ ω, Continuous (W ω))
    (hm : ∀ t, Measurable fun ω => W ω t) (n m : ℕ) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    Measurable fun ω => P (W ω) n m s t x := by
  set B : ℝ≥0 → Ω → ℝ := fun r ω => incr (W ω) s r with hB
  have hBm : ∀ r, Measurable (B r) := fun r => (hm _).sub (hm _)
  have hBc : ∀ ω, Continuous (B · ω) := fun ω =>
    (continuous_incr (hc ω) s).comp NNReal.continuous_coe
  have hadm := admissible_drf n m
  obtain ⟨K, hK⟩ := hadm.1
  obtain ⟨M, hM⟩ := hadm.2
  set Up : ℝ≥0 → Ω → ℝ := fun r ω => pathSol (drf n m) x (incr (W ω) s) r with hUp
  have hU : ∀ ω (r : ℝ≥0), Up r ω = x + (∫ v in (0 : ℝ)..r, drf n m (Up v.toNNReal ω)) +
      B r ω • (1 : ℝ) := by
    intro ω r
    simp only [hUp, hB, smul_eq_mul, mul_one]
    rw [pathSol_eq hadm (continuous_incr (hc ω) s) r.coe_nonneg]
    have : ∫ v in (0 : ℝ)..r, drf n m (pathSol (drf n m) x (incr (W ω) s) v) =
        ∫ v in (0 : ℝ)..r, drf n m (pathSol (drf n m) x (incr (W ω) s) (v.toNNReal : ℝ)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le r.coe_nonneg] at hv
      simp only [Real.coe_toNNReal _ hv.1]
    rw [this]; ring
  have hUc : ∀ ω, Continuous (Up · ω) := fun ω =>
    (continuousOn_pathSol_Ici hadm (continuous_incr (hc ω) s)).comp_continuous
      NNReal.continuous_coe fun r => r.coe_nonneg
  have hmeas := QuantumZipper.Dynkin.measurable_of_integralEq
    (InteractingSLE.Bessel.natFilt hBm) (InteractingSLE.Bessel.natFilt_adapted hBm) hBc
    (b := drf n m) hK (fun y => by rw [Real.norm_eq_abs]; exact hM y) hU hUc (t - s).toNNReal
  have h := hmeas.mono ((InteractingSLE.Bessel.natFilt hBm).le _) le_rfl
  have e : (fun ω => P (W ω) n m s t x) = Up (t - s).toNNReal := by
    funext ω
    simp only [hUp, P, Real.coe_toNNReal _ (sub_nonneg.2 hst)]
  rw [e]; exact h

theorem measurable_cutv {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ → ℝ)
    (hc : ∀ ω, Continuous (W ω)) (hm : ∀ t, Measurable fun ω => W ω t) (t : ℝ) :
    Measurable fun ω => cutv (W ω) t := by
  refine Measurable.iSup fun k => ?_
  have hk : t - k ≤ t := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine Measurable.iInf fun m => Measurable.iSup fun n => ?_
  exact measurable_P W hc hm n m hk 0

/-- **A passive separator exists for every continuous driver, measurably in the driver.** -/
theorem separator_exists :
    ∃ S : (ℝ → ℝ) → ℝ → ℝ,
      (∀ (Ω : Type) [MeasurableSpace Ω] (W : Ω → ℝ → ℝ), (∀ ω, Continuous (W ω)) →
        (∀ t, Measurable fun ω => W ω t) → ∀ t, Measurable fun ω => S (W ω) t) ∧
      ∀ U : ℝ → ℝ, Continuous U → Continuous (S U) ∧ (∀ s, S U s ∈ Icc 0 fullTurn) ∧
        ∀ e : PlaneRay, e.U = U → e.X = S U → ∀ T, e.passiveTo T := by
  refine ⟨fun U s => fullTurn - cutv U s, fun Ω _ W hc hm t => ?_, fun U hU => ⟨?_, fun s => ?_,
    fun e he hX T => passive hU e he hX T⟩⟩
  · exact (measurable_cutv W hc hm t).const_sub _
  · exact continuous_const.sub (continuous_cutv hU)
  · have h := cutv_mem hU s
    unfold fullTurn
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

end IGBlueprint.Piece.Sep

end PartSep

section PartRay

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric

open TopologicalSpace (NonemptyCompacts)

open scoped NNReal Real

namespace IGBlueprint.Piece.Ray

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric
  CurveBorel.sph_secondCountable

attribute [-instance] IGBlueprint.curveTopology

/-- The initial piece of a path, with the starting point. -/
def initial (η : ℝ → ℂ) (q : ℝ) : Set ℂ := insert 0 (η '' Iic q)

/-- The paths which start at `0`. -/
def Starts : Set C(ℝ, ℂ) := {η | Tendsto η atBot (𝓝 0)}

theorem measurableSet_starts : MeasurableSet Starts := by
  have h1 : Starts =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, ⋂ _ : t ≤ -(N : ℝ), {η : C(ℝ, ℂ) | ‖η t‖ ≤ 1 / ((m : ℝ) + 1)} := by
    ext η
    simp only [Starts, mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h m
      have h0 := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_le_const
        (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
      obtain ⟨a, ha⟩ := eventually_atBot.1 h0
      obtain ⟨N, hN⟩ := exists_nat_ge (-a)
      exact ⟨N, fun t ht => ha t (by linarith)⟩
    · intro h
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      filter_upwards [eventually_le_atBot (-(N : ℝ))] with t ht
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hN t ht) hm
  have hc (t : ℝ) : Continuous (fun η : C(ℝ, ℂ) => ‖η t‖) := (continuous_eval_const t).norm
  rw [h1]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    (isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (hc t) continuous_const).measurableSet

/-! ## The initial pieces as compact sets -/

def run (η : ℝ → ℂ) (q : ℝ) (u : unitInterval) : ℂ :=
  if (u : ℝ) = 0 then 0 else η (q + Real.log u)

theorem continuous_run {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    Continuous (run η q) := by
  have h : Continuous fun x : ℝ => if x ≤ 0 then (0 : ℂ) else η (q + Real.log x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [if_pos (le_of_lt hy)]
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr (fun y hy => ?_) (by simp)
        rw [if_pos (mem_Iic.1 hy)]
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have hl : Tendsto (fun y : ℝ => q + Real.log y) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ q Real.tendsto_log_nhdsGT_zero
        show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (if (0 : ℝ) ≤ 0 then (0 : ℂ) else η (q + Real.log 0)))
        rw [if_pos le_rfl]
        refine (h0.comp hl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [if_neg (not_le.2 hy)]
        rfl
    · have : ContinuousAt (fun y => η (q + Real.log y)) x :=
        hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hx.ne'))
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [if_neg (not_le.2 hy)]
  refine (h.comp continuous_subtype_val).congr fun u => ?_
  unfold run
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · have : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
    simp [hu, this]

theorem range_run (η : ℝ → ℂ) (q : ℝ) : range (run η q) = initial η q := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    unfold run
    split_ifs with hu
    · exact mem_insert _ _
    · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      have := Real.log_nonpos hpos.le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, by simp [run]⟩
    · have hle : Real.exp (t - q) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mem_Iic.1 ht
        linarith
      refine ⟨⟨Real.exp (t - q), (Real.exp_pos _).le, hle⟩, ?_⟩
      unfold run
      rw [if_neg (Real.exp_pos _).ne', Real.log_exp]
      congr 1
      ring

theorem isCompact_initial {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    IsCompact (initial η q) := by
  rw [← range_run]
  exact isCompact_range (continuous_run hη h0 q)

def piece (q : ℝ) (η : Starts) : NonemptyCompacts ℂ :=
  ⟨⟨initial η.1 q, isCompact_initial η.1.continuous η.2 q⟩, ⟨0, mem_insert _ _⟩⟩

def stretch (q : ℝ) (n : ℕ) (η : C(ℝ, ℂ)) : NonemptyCompacts ℂ :=
  ⟨⟨insert 0 (η '' Icc (q - n) q), (isCompact_Icc.image η.continuous).insert 0⟩,
    ⟨0, mem_insert _ _⟩⟩

theorem continuous_stretch (q : ℝ) (n : ℕ) : Continuous (stretch q n) := by
  refine continuous_iff_continuousAt.2 fun η => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id : Tendsto id (𝓝 η) (𝓝 η))) (Icc (q - n) q) isCompact_Icc
  have h := (Metric.tendstoUniformlyOn_iff.1 hu) (ε / 2) (by positivity)
  filter_upwards [h] with ζ hζ
  have hd : dist (stretch q n ζ) (stretch q n η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · refine ⟨η t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, ?_⟩
        rw [dist_comm]
        exact (hζ t ht).le
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · exact ⟨ζ t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, (hζ t ht).le⟩
  exact lt_of_le_of_lt hd (by linarith)

theorem tendsto_stretch (q : ℝ) (η : Starts) :
    Tendsto (fun n => stretch q n η.1) atTop (𝓝 (piece q η)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h0 := Metric.tendsto_nhds.1 η.2 (ε / 2) (by positivity)
  obtain ⟨a, ha⟩ := eventually_atBot.1 h0
  obtain ⟨N, hN⟩ := exists_nat_ge (q - a)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hd : dist (stretch q n η.1) (piece q η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      refine ⟨x, ?_, by rw [dist_self]; positivity⟩
      exact insert_subset_insert (image_mono (fun t ht => mem_Iic.2 ht.2)) hx
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · by_cases hq : q - n ≤ t
        · exact ⟨η.1 t, mem_insert_of_mem _ ⟨t, ⟨hq, ht⟩, rfl⟩, by rw [dist_self]; positivity⟩
        · refine ⟨0, mem_insert _ _, (ha t ?_).le⟩
          linarith [not_le.1 hq]
  exact lt_of_le_of_lt hd (by linarith)

theorem measurable_piece0 (q : ℝ) : Measurable (piece q) := by
  refine measurable_of_tendsto_metrizable (f := fun n (η : Starts) => stretch q n η.1)
    (fun n => ((continuous_stretch q n).comp continuous_subtype_val).measurable) ?_
  exact tendsto_pi_nhds.2 fun η => tendsto_stretch q η

/-- the path run from time `q` -/
def shift (q : ℝ) (η : Starts) : Starts :=
  ⟨η.1.comp ⟨fun x => x + q, by fun_prop⟩, η.2.comp (tendsto_atBot_add_const_right _ q tendsto_id)⟩

theorem piece_eq_shift (q : ℝ) (η : Starts) : piece q η = piece 0 (shift q η) := by
  refine NonemptyCompacts.ext ?_
  show initial η.1 q = initial (shift q η).1 0
  unfold initial
  congr 1
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - q, mem_Iic.2 (by linarith [mem_Iic.1 ht]), ?_⟩
    show η.1 (t - q + q) = η.1 t
    rw [sub_add_cancel]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + q, mem_Iic.2 (by linarith [mem_Iic.1 ht]), rfl⟩

theorem continuous_shift : Continuous fun p : ℝ × Starts => shift p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun x : (ℝ × Starts) × ℝ => x.1.2.1 (x.2 + x.1.1)
  exact ContinuousEval.continuous_eval.comp
    (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.add (continuous_fst.comp continuous_fst)))

theorem measurable_piece {α : Type*} [MeasurableSpace α] {q : α → ℝ} {η : α → Starts}
    (hq : Measurable q) (hη : Measurable η) : Measurable fun a => piece (q a) (η a) := by
  have h : (fun a => piece (q a) (η a)) = fun a => piece 0 (shift (q a) (η a)) :=
    funext fun a => piece_eq_shift _ _
  rw [h]
  exact (measurable_piece0 0).comp (continuous_shift.measurable.comp (hq.prodMk hη))

theorem measurable_eval {α : Type*} [MeasurableSpace α] {q : α → ℝ} {η : α → Starts}
    (hq : Measurable q) (hη : Measurable η) : Measurable fun a => (η a).1 (q a) := by
  have h : Continuous fun p : ℝ × Starts => p.2.1 p.1 :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  exact h.measurable.comp (hq.prodMk hη)

/-! ## The stub as a raw curve -/

/-- Curves at matching cost zero have the same initial images. -/
theorem initial_images {f g : RawCurve} (h : matchCost f g = 0) (s : unitInterval) :
    ∃ σ : unitInterval, f '' Iic s = g '' Iic σ := by
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval,
      ∀ u, sdist (f u) (g (e u)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : matchCost f g < 1 / ((n : ℝ) + 1) := by rw [h]; positivity
    unfold matchCost at hlt
    obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
      (show {r | ∃ e : unitInterval ≃o unitInterval,
        r = sSup (range fun u => sdist (f u) (g (e u)))}.Nonempty from
        ⟨_, OrderIso.refl _, rfl⟩) hlt
    refine ⟨e, fun u => lt_of_le_of_lt (le_csSup ?_ (mem_range_self u)) hr⟩
    exact ⟨Real.pi, by rintro _ ⟨v, rfl⟩; exact CurveBorel.sdist_le_pi _ _⟩
  choose e he using hex
  obtain ⟨σ, -, φ, hφ, hσ⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n s)
    fun _ => mem_univ _
  have hlim : ∀ (u : ℕ → unitInterval) (a b : unitInterval) (ψ : ℕ → ℕ), StrictMono ψ →
      Tendsto u atTop (𝓝 a) → Tendsto (fun n => e (ψ n) (u n)) atTop (𝓝 b) → f a = g b := by
    intro u a b ψ hψ hu hv
    have h1 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop
        (𝓝 (dist (f a) (g b))) :=
      ((f.continuous.tendsto a).comp hu).dist ((g.continuous.tendsto b).comp hv)
    have h2 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_trans (CurveBorel.dist_le_sdist _ _) (le_trans (he (ψ n) (u n)).le ?_)
      have : (n : ℝ) ≤ ψ n := by exact_mod_cast hψ.id_le n
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)
  refine ⟨σ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨b, -, ψ, hψ, hb⟩ := isCompact_univ.tendsto_subseq (x := fun n => e (φ n) u)
      fun _ => mem_univ _
    have hbσ : b ≤ σ := le_of_tendsto_of_tendsto' hb (hσ.comp hψ.tendsto_atTop)
      fun n => (e (φ (ψ n))).monotone hu
    refine ⟨b, hbσ, ?_⟩
    exact (hlim (fun _ => u) u b (φ ∘ ψ) (hφ.comp hψ) tendsto_const_nhds hb).symm
  · rintro _ ⟨v, hv, rfl⟩
    rcases lt_or_eq_of_le (mem_Iic.1 hv) with hlt | heq
    · have hev : ∀ᶠ n in atTop, v ≤ e (φ n) s :=
        (hσ.eventually (Ioi_mem_nhds hlt)).mono fun _ hn => le_of_lt hn
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      set u : ℕ → unitInterval := fun n => (e (φ (n + N))).symm v with hu
      have hus : ∀ n, u n ≤ s := by
        intro n
        have := (e (φ (n + N))).symm.monotone (hN (n + N) (by omega))
        simpa [hu] using this
      obtain ⟨a, -, ψ, hψ, ha⟩ := isCompact_univ.tendsto_subseq (x := u) fun _ => mem_univ _
      have has : a ≤ s := le_of_tendsto' ha fun n => hus _
      refine ⟨a, has, ?_⟩
      refine hlim (u ∘ ψ) a v (fun n => φ (ψ n + N)) (fun i j hij => hφ ?_) ha ?_
      · have := hψ hij; omega
      · refine tendsto_const_nhds.congr fun n => ?_
        simp [hu]
    · subst heq
      exact ⟨s, mem_Iic.2 le_rfl, hlim (fun _ => s) s v φ hφ tendsto_const_nhds hσ⟩

/-- A Borel version of the capacity. -/
def cap : NonemptyCompacts ℂ → ℝ := Classical.choose N24_3.exists_measurable_hullCapacity

theorem measurable_cap : Measurable cap :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).1

theorem cap_eq {K : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull) :
    cap K = N23_1.hullCapacity K :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).2 hK

theorem piece_mem {η : Starts} {q : ℝ} (hn : ∃ t : ℝ, t ≤ q ∧ η.1 t ≠ 0) :
    piece q η ∈ N23_1.ExteriorHull := by
  have hc := continuous_run η.1.continuous η.2 q
  have hcp : Continuous fun u => (pt (run η.1 q u) : Sph) := OnePoint.continuous_coe.comp hc
  have himg : pt '' (piece q η : Set ℂ) = range fun u => pt (run η.1 q u) := by
    change pt '' initial η.1 q = _
    rw [← range_run, ← range_comp]
    rfl
  refine N23_1.mem_exteriorHull_of_continuum (mem_insert _ _) ?_ ?_ ?_
  · rw [himg]
    exact isConnected_range hcp
  · obtain ⟨t, ht, h0⟩ := hn
    refine ⟨pt 0, ⟨0, mem_insert _ _, rfl⟩, pt (η.1 t), ⟨_, mem_insert_of_mem _ ⟨t, ht, rfl⟩, rfl⟩,
      fun h => h0 (OnePoint.coe_injective h).symm⟩
  · rw [himg]
    have hq : IsQuotientMap (rangeFactorization fun u => pt (run η.1 q u)) :=
      IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
        (hcp.subtype_mk _)
    haveI : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact hq.locallyConnectedSpace

theorem capacity_mono {K L : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull)
    (hL : L ∈ N23_1.ExteriorHull) (h : (K : Set ℂ) ⊆ L) :
    N23_1.hullCapacity K ≤ N23_1.hullCapacity L := by
  have hsub : unboundedComp (L : Set ℂ) ⊆ unboundedComp (K : Set ℂ) :=
    connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono h))
  rcases hsub.eq_or_ssubset with he | hs
  · have h1 := N23_1.reciprocal_hullChart hK
    have h2 := N23_1.reciprocal_hullChart hL
    have h1' : reciprocalDisk (L : Set ℂ) (N23_1.hullCapacity K) (N23_1.hullChart K) := by
      unfold reciprocalDisk at h1 ⊢
      rwa [he]
    exact (N26_1.reciprocalDisk_time_unique hL.1 h1' h2).le
  · exact (N24_3.hullCapacity_lt hK hL hs).le

/-- the stub coded by the time `p.1` and the path `p.2` -/
def raw (p : ℝ × Starts) : RawCurve :=
  ⟨fun u => pt (run p.2.1 p.1 u),
    OnePoint.continuous_coe.comp (continuous_run p.2.1.continuous p.2.2 p.1)⟩

theorem measurable_raw : Measurable raw := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  change Measurable fun p : ℝ × Starts => (pt (run p.2.1 p.1 u) : Sph)
  refine OnePoint.continuous_coe.measurable.comp ?_
  unfold run
  split_ifs
  · exact measurable_const
  · exact measurable_eval (measurable_fst.add_const _) measurable_snd

theorem raw_image (p : ℝ × Starts) (q : ℝ) (v : unitInterval) (hv : (v : ℝ) = Real.exp q)
    (hq : q ≤ 0) : raw p '' Iic v = pt '' initial p.2.1 (p.1 + q) := by
  have hv0 : 0 < (v : ℝ) := hv ▸ Real.exp_pos q
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨run p.2.1 p.1 u, ?_, rfl⟩
    unfold run
    split_ifs with h0
    · exact mem_insert _ _
    · have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm h0)
      refine mem_insert_of_mem _ ⟨_, mem_Iic.2 ?_, rfl⟩
      have huv : (u : ℝ) ≤ v := hu
      have := Real.log_le_log hu0 huv
      rw [hv, Real.log_exp] at this
      linarith
  · rintro _ ⟨z, (rfl | ⟨t, ht, rfl⟩), rfl⟩
    · refine ⟨0, v.2.1, ?_⟩
      show pt (run p.2.1 p.1 0) = pt 0
      simp [run]
    · have htq : t - p.1 ≤ q := by linarith [mem_Iic.1 ht]
      have h1 : Real.exp (t - p.1) ≤ 1 := Real.exp_le_one_iff.2 (htq.trans hq)
      refine ⟨⟨Real.exp (t - p.1), (Real.exp_pos _).le, h1⟩, ?_, ?_⟩
      · show Real.exp (t - p.1) ≤ (v : ℝ)
        rw [hv]
        exact Real.exp_le_exp.2 htq
      · show pt (run p.2.1 p.1 _) = pt (p.2.1 t)
        unfold run
        rw [if_neg (Real.exp_pos _).ne', Real.log_exp]
        congr 2
        ring

/-- The codes: the path stops at the time `p.1`, and its initial pieces have the right capacity. -/
def Codes : Set (ℝ × Starts) :=
  {p | (∀ s : ℝ, p.2.1 (max s p.1) = p.2.1 p.1) ∧ ∀ q : ℚ, q ≤ 0 →
    (∃ t : ℚ, t ≤ q ∧ p.2.1 (p.1 + t) ≠ 0) ∧ cap (piece (p.1 + q) p.2) = p.1 + q}

theorem measurableSet_codes : MeasurableSet Codes := by
  have h : Codes = {p : ℝ × Starts | ∀ s : ℝ, p.2.1 (max s p.1) = p.2.1 p.1} ∩
      ⋂ q : ℚ, ⋂ _ : q ≤ 0, (⋃ t : ℚ, ⋃ _ : t ≤ q, {p : ℝ × Starts | p.2.1 (p.1 + t) ≠ 0}) ∩
        {p : ℝ × Starts | cap (piece (p.1 + q) p.2) = p.1 + q} := by
    ext p
    simp [Codes]
  have hev : ∀ f : ℝ × Starts → ℝ, Continuous f → Continuous fun p : ℝ × Starts => p.2.1 (f p) :=
    fun f hf => ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk hf)
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · rw [setOf_forall]
    refine (isClosed_iInter fun s => ?_).measurableSet
    exact isClosed_eq (hev _ (continuous_const.max continuous_fst)) (hev _ continuous_fst)
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_
    exact (isOpen_ne_fun (hev _ (continuous_fst.add continuous_const))
      continuous_const).measurableSet
  · exact measurableSet_eq_fun (measurable_cap.comp
      (measurable_piece (measurable_fst.add_const _) measurable_snd))
      (measurable_fst.add_const _)

theorem eq_of_raw {p p' : ℝ × Starts} (hp : p ∈ Codes) (hp' : p' ∈ Codes)
    (h : Curve.ofRaw (raw p) = Curve.ofRaw (raw p')) : p = p' := by
  have hmc := matchCost_eq_zero_of_ofRaw_eq h
  have hmc' := matchCost_eq_zero_of_ofRaw_eq h.symm
  have hm : ∀ p : ℝ × Starts, p ∈ Codes → ∀ q : ℚ, q ≤ 0 →
      piece (p.1 + q) p.2 ∈ N23_1.ExteriorHull ∧
        N23_1.hullCapacity (piece (p.1 + q) p.2) = p.1 + q := by
    intro p hp q hq
    obtain ⟨⟨t, ht, h0⟩, hc⟩ := hp.2 q hq
    have ht' : (t : ℝ) ≤ q := by exact_mod_cast ht
    have hmem := piece_mem (η := p.2) (q := p.1 + q) ⟨p.1 + t, by linarith, h0⟩
    exact ⟨hmem, (cap_eq hmem).symm.trans hc⟩
  -- an initial piece of one is an initial piece of the other
  have hpiece : ∀ p p' : ℝ × Starts, p ∈ Codes → matchCost (raw p) (raw p') = 0 →
      ∀ q : ℚ, q ≤ 0 → ∃ σ : ℝ, σ ≤ 0 ∧ initial p.2.1 (p.1 + q) = initial p'.2.1 (p'.1 + σ) := by
    intro p p' hp hmc q hq
    have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    set u : unitInterval := ⟨Real.exp q, (Real.exp_pos _).le, Real.exp_le_one_iff.2 hq'⟩ with hu
    obtain ⟨v, hv⟩ := initial_images hmc u
    rw [raw_image p q u rfl hq'] at hv
    have hv0 : 0 < (v : ℝ) := by
      refine lt_of_le_of_ne v.2.1 fun h0 => ?_
      obtain ⟨⟨t, ht, hne⟩, -⟩ := hp.2 q hq
      have ht' : (t : ℝ) ≤ q := by exact_mod_cast ht
      have : pt (p.2.1 (p.1 + t)) ∈ raw p' '' Iic v := by
        rw [← hv]
        exact ⟨_, mem_insert_of_mem _ ⟨p.1 + t, mem_Iic.2 (by linarith), rfl⟩, rfl⟩
      obtain ⟨w, hw, hwz⟩ := this
      have hw0 : (w : ℝ) = 0 := by
        have h1 : (w : ℝ) ≤ v := hw
        exact le_antisymm (h1.trans h0.symm.le) w.2.1
      change pt (run p'.2.1 p'.1 w) = _ at hwz
      unfold run at hwz
      rw [if_pos hw0] at hwz
      exact hne (OnePoint.coe_injective hwz).symm
    have hσ : Real.log v ≤ 0 := Real.log_nonpos v.2.1 v.2.2
    rw [raw_image p' (Real.log v) v (Real.exp_log hv0).symm hσ] at hv
    exact ⟨Real.log v, hσ, OnePoint.coe_injective.image_injective hv⟩
  have h0 : (0 : ℚ) ≤ 0 := le_rfl
  have hT : p.1 = p'.1 ∧ initial p.2.1 p.1 = initial p'.2.1 p'.1 := by
    obtain ⟨σ, hσ, e1⟩ := hpiece p p' hp hmc 0 h0
    obtain ⟨σ', hσ', e2⟩ := hpiece p' p hp' hmc' 0 h0
    simp only [Rat.cast_zero, add_zero] at e1 e2
    have mono : ∀ (ξ : Starts) (a b : ℝ), a ≤ b → initial ξ.1 a ⊆ initial ξ.1 b := fun ξ a b hab =>
      insert_subset_insert (image_mono (Iic_subset_Iic.2 hab))
    have heq : initial p.2.1 p.1 = initial p'.2.1 p'.1 := by
      refine Subset.antisymm ?_ ?_
      · rw [e1]; exact mono _ _ _ (by linarith)
      · rw [e2]; exact mono _ _ _ (by linarith)
    refine ⟨?_, heq⟩
    have c1 := (hm p hp 0 h0).2
    have c2 := (hm p' hp' 0 h0).2
    simp only [Rat.cast_zero, add_zero] at c1 c2
    have : piece p.1 p.2 = piece p'.1 p'.2 := NonemptyCompacts.ext heq
    rw [this, c2] at c1
    exact c1.symm
  obtain ⟨hT, -⟩ := hT
  have hsame : ∀ q : ℚ, q ≤ 0 → initial p.2.1 (p.1 + q) = initial p'.2.1 (p.1 + q) := by
    intro q hq
    have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    obtain ⟨σ, hσ, e1⟩ := hpiece p p' hp hmc q hq
    have hσq : σ = q := by
      obtain ⟨hmem, hc⟩ := hm p hp q hq
      refine le_antisymm ?_ ?_
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        have hr0 : r ≤ 0 := by
          have : (r : ℝ) ≤ 0 := hr2.le.trans hσ
          exact_mod_cast this
        obtain ⟨hmr, hcr⟩ := hm p' hp' r hr0
        have hsub : (piece (p'.1 + r) p'.2 : Set ℂ) ⊆ piece (p.1 + q) p.2 := by
          change initial p'.2.1 (p'.1 + r) ⊆ initial p.2.1 (p.1 + q)
          rw [e1]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))
        have := capacity_mono hmr hmem hsub
        rw [hc, hcr] at this
        linarith
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        have hr0 : r ≤ 0 := by
          have : (r : ℝ) ≤ 0 := hr2.le.trans hq'
          exact_mod_cast this
        obtain ⟨hmr, hcr⟩ := hm p' hp' r hr0
        have hsub : (piece (p.1 + q) p.2 : Set ℂ) ⊆ piece (p'.1 + r) p'.2 := by
          change initial p.2.1 (p.1 + q) ⊆ initial p'.2.1 (p'.1 + r)
          rw [e1]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))
        have := capacity_mono hmem hmr hsub
        rw [hc, hcr] at this
        linarith
    rw [e1, hσq, hT]
  have hlt : ∀ s : ℝ, s < p.1 → p.2.1 s = p'.2.1 s := by
    intro s hs
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨d1, hd1, h1⟩ := Metric.continuousAt_iff.1 (p.2.1.continuous.continuousAt (x := s))
      (ε / 2) (by positivity)
    obtain ⟨d2, hd2, h2⟩ := Metric.continuousAt_iff.1 (p'.2.1.continuous.continuousAt (x := s))
      (ε / 2) (by positivity)
    set d := min (min d1 d2) (p.1 - s) with hd
    have hd0 : 0 < d := lt_min (lt_min hd1 hd2) (sub_pos.2 hs)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - p.1 - d < s - p.1 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s - p.1 < s - p.1 + d by linarith)
    have hdle : d ≤ p.1 - s := min_le_right _ _
    have hb0 : b ≤ 0 := by
      have : (b : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have ha0 : a ≤ 0 := by
      have : (a : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have hne : ¬ initial p.2.1 (p.1 + b) ⊆ initial p.2.1 (p.1 + a) := by
      intro hsub
      have h3 := capacity_mono (hm p hp b hb0).1 (hm p hp a ha0).1 hsub
      rw [(hm p hp b hb0).2, (hm p hp a ha0).2] at h3
      linarith
    obtain ⟨z, hzb, hza⟩ := not_subset.1 hne
    have hfind : ∀ ξ : Starts, z ∈ initial ξ.1 (p.1 + b) → z ∉ initial ξ.1 (p.1 + a) →
        ∃ t : ℝ, p.1 + a < t ∧ t ≤ p.1 + b ∧ ξ.1 t = z := by
      intro ξ hb ha
      rcases hb with rfl | ⟨t, ht, rfl⟩
      · exact absurd (mem_insert _ _) ha
      · exact ⟨t, not_le.1 fun hle => ha (mem_insert_of_mem _ ⟨t, hle, rfl⟩), ht, rfl⟩
    obtain ⟨t, hta, htb, htz⟩ := hfind p.2 hzb hza
    obtain ⟨t', hta', htb', htz'⟩ := hfind p'.2 (hsame b hb0 ▸ hzb) (hsame a ha0 ▸ hza)
    have hclose : ∀ r : ℝ, p.1 + a < r → r ≤ p.1 + b → dist r s < min d1 d2 := by
      intro r hr1 hr2
      have : d ≤ min d1 d2 := min_le_left _ _
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have e1 := h1 (lt_of_lt_of_le (hclose t hta htb) (min_le_left _ _))
    have e2 := h2 (lt_of_lt_of_le (hclose t' hta' htb') (min_le_right _ _))
    rw [htz, dist_comm] at e1
    rw [htz'] at e2
    calc dist (p.2.1 s) (p'.2.1 s) ≤ dist (p.2.1 s) z + dist z (p'.2.1 s) := dist_triangle _ _ _
      _ ≤ ε := by linarith
  have hle : ∀ s : ℝ, s ≤ p.1 → p.2.1 s = p'.2.1 s := by
    have hcl : IsClosed {s : ℝ | p.2.1 s = p'.2.1 s} :=
      isClosed_eq p.2.1.continuous p'.2.1.continuous
    intro s hs
    have := hcl.closure_subset_iff.2 (fun x hx => hlt x hx : Iio p.1 ⊆ _)
    rw [closure_Iio] at this
    exact this hs
  refine Prod.ext hT (Subtype.ext (ContinuousMap.ext fun s => ?_))
  rcases le_total s p.1 with hs | hs
  · exact hle s hs
  · have h1 := hp.1 s
    have h2 := hp'.1 s
    rw [max_eq_left hs] at h1
    rw [← hT, max_eq_left hs] at h2
    rw [h1, h2]
    exact hle _ le_rfl

/-! ## Generated rays -/

theorem continuous_of_generated {e : PlaneRay} (he : e.generated) : Continuous e.η :=
  continuous_iff_continuousAt.2 fun s =>
    ((he (s + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem continuousU_of_generated {e : PlaneRay} (he : e.generated) : Continuous e.U :=
  continuous_iff_continuousAt.2 fun s =>
    ((he (s + 1)).2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem reciprocal_of_generated {e : PlaneRay} (he : e.generated) (s : ℝ) :
    reciprocalDisk (initial e.η s) s (exteriorInverse (initial e.η s) s) :=
  ((he s).2.2.2 s le_rfl).2.1.1

theorem reciprocal_of_geometric {e : PlaneRay} {T : ℝ} (he : e.geometricTo T) {s : ℝ}
    (hs : s ≤ T) : reciprocalDisk (initial e.η s) s (exteriorInverse (initial e.η s) s) :=
  (he.2.2.2 s hs).2.1.1

/-- the path of a ray, stopped at `T` -/
def stopped (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) : Starts :=
  ⟨⟨fun s => e.η (min s T), he.2.2.1.comp_continuous (continuous_id.min continuous_const)
      fun s => min_le_right s T⟩,
    he.1.congr' (by
      filter_upwards [eventually_le_atBot T] with s hs
      show e.η s = e.η (min s T)
      rw [min_eq_left hs])⟩

theorem initial_stopped (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) (q : ℝ) (hq : q ≤ T) :
    initial (stopped e T he).1 q = initial e.η q := by
  unfold initial
  congr 1
  refine image_congr fun s hs => ?_
  show e.η (min s T) = e.η s
  rw [min_eq_left ((mem_Iic.1 hs).trans hq)]

theorem codes_stopped (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) :
    (T, stopped e T he) ∈ Codes := by
  refine ⟨fun s => ?_, fun q hq => ?_⟩
  · show e.η (min (max s T) T) = e.η (min T T)
    rw [min_eq_right (le_max_right _ _), min_self]
  have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
  have hrec : ∀ s : ℝ, s ≤ T → reciprocalDisk (piece s (stopped e T he) : Set ℂ) s
      (exteriorInverse (piece s (stopped e T he) : Set ℂ) s) := by
    intro s hs
    change reciprocalDisk (initial (stopped e T he).1 s) s
      (exteriorInverse (initial (stopped e T he).1 s) s)
    rw [initial_stopped e T he s hs]
    exact reciprocal_of_geometric he hs
  have hTq : T + q ≤ T := by linarith
  have hnt : ∃ t : ℚ, t ≤ q ∧ (stopped e T he).1 (T + t) ≠ 0 := by
    by_contra hno
    push Not at hno
    set c : C(ℝ, ℂ) := (stopped e T he).1 with hc
    have hzero : ∀ s : ℝ, s ≤ T + q → initial c s = {0} := by
      intro s hs
      have hz : ∀ t : ℝ, t ≤ T + q → c t = 0 := by
        have hcl : IsClosed {t : ℝ | c (T + t) = 0} :=
          isClosed_eq (c.continuous.comp (continuous_const.add continuous_id)) continuous_const
        have hsub : Iio (q : ℝ) ⊆ closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) :=
          Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
        have h2 : closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) ⊆ {t : ℝ | c (T + t) = 0} := by
          refine hcl.closure_subset_iff.2 ?_
          rintro _ ⟨hx, r, rfl⟩
          have : (r : ℝ) < q := hx
          exact hno r (le_of_lt (by exact_mod_cast this))
        have h3 := closure_mono (hsub.trans h2)
        rw [closure_Iio, hcl.closure_eq] at h3
        intro t ht
        have := h3 (show t - T ∈ Iic (q : ℝ) from mem_Iic.2 (by linarith))
        simpa using this
      apply Subset.antisymm
      · rintro z (rfl | ⟨t, ht, rfl⟩)
        · rfl
        · exact hz t (le_trans ht hs)
      · rintro z rfl
        exact mem_insert _ _
    have h1 : reciprocalDisk ({0} : Set ℂ) (T + q)
        (exteriorInverse (piece (T + q) (stopped e T he) : Set ℂ) (T + q)) := by
      have := hrec _ hTq
      change reciprocalDisk (initial c (T + q)) _ _ at this
      rwa [hzero _ le_rfl] at this
    have h2 : reciprocalDisk ({0} : Set ℂ) (T + q - 1)
        (exteriorInverse (piece (T + q - 1) (stopped e T he) : Set ℂ) (T + q - 1)) := by
      have := hrec (T + q - 1) (by linarith)
      change reciprocalDisk (initial c (T + q - 1)) _ _ at this
      rwa [hzero _ (by linarith)] at this
    have := N26_1.reciprocalDisk_time_unique (mem_singleton 0) h1 h2
    linarith
  refine ⟨hnt, ?_⟩
  have hmem : piece (T + q) (stopped e T he) ∈ N23_1.ExteriorHull :=
    ⟨mem_insert _ _, T + q, hrec _ hTq⟩
  exact (cap_eq hmem).trans (N27_1.hullCapacity_eq (hrec _ hTq) (mem_insert _ _))

theorem prefix_eq (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) :
    e.prefixTo T = Curve.ofRaw (raw (T, stopped e T he)) := by
  unfold PlaneRay.prefixTo Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, raw (T, stopped e T he) u =
      (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) u := by
    intro u
    show pt (run (stopped e T he).1 T u) = if (u : ℝ) ≤ 0 then pt 0 else pt (e.η (T + Real.log u))
    unfold run
    by_cases h : (u : ℝ) = 0
    · rw [if_pos h, if_pos h.le]
    · have h0 : ¬ (u : ℝ) ≤ 0 := fun hle => h (le_antisymm hle u.2.1)
      rw [if_neg h, if_neg h0]
      show pt (e.η (min (T + Real.log u) T)) = _
      rw [min_eq_left (by have := Real.log_nonpos u.2.1 u.2.2; linarith)]
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) u) ⟨_, hraw⟩
  exact ContinuousMap.ext fun u => (hs u).trans (hraw u).symm

/-- **The time and the path are Borel functions of the stub.** -/
theorem exists_code :
    ∃ ψ : Curve → ℝ × C(ℝ, ℂ), Measurable ψ ∧ ∀ (e : PlaneRay) (T : ℝ), e.geometricTo T →
      (ψ (e.prefixTo T)).1 = T ∧ ∀ s, (ψ (e.prefixTo T)).2 s = e.η (min s T) := by
  haveI : StandardBorelSpace Starts := measurableSet_starts.standardBorel
  haveI : StandardBorelSpace Codes := measurableSet_codes.standardBorel
  have hf : Measurable fun c : Codes => Curve.ofRaw (raw c.1) :=
    CurveBorel.continuous_ofRaw.measurable.comp (measurable_raw.comp measurable_subtype_coe)
  have hinj : Function.Injective fun c : Codes => Curve.ofRaw (raw c.1) := fun c c' h =>
    Subtype.ext (eq_of_raw c.2 c'.2 h)
  have hemb := hf.measurableEmbedding hinj
  obtain ⟨ψ, hψ, hcomp⟩ := hemb.exists_measurable_extend
    (g := fun c : Codes => (c.1.1, (c.1.2.1 : C(ℝ, ℂ))))
    ((measurable_fst.comp measurable_subtype_coe).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_subtype_coe)))
    (fun _ => ⟨(0, 0)⟩)
  refine ⟨ψ, hψ, fun e T he => ?_⟩
  have h := congrFun hcomp ⟨(T, stopped e T he), codes_stopped e T he⟩
  have h' : ψ (e.prefixTo T) = (T, (stopped e T he).1) := by
    rw [prefix_eq e T he]; exact h
  rw [h']
  exact ⟨rfl, fun s => rfl⟩

/-! ## The circle driver -/

/-- a measurable choice of the zero of `f a` on the closed half disk -/
def half : Set ℂ := closedBall 0 (1 / 2)

instance : Nonempty half := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩

def dseq (k : ℕ) : ℂ := (TopologicalSpace.denseSeq half k).1

end IGBlueprint.Piece.Ray

end PartRay

end PartsAll
