import IGBlueprint.Lib.N8_2FinNid

/-!
# Node 8.2: a stage restarted at a time before its end

`Pre a`: the stage is generated, its trace is injective before the lifetime, its driver is continuous,
starts at `0` and is constant after the lifetime. The path determines such a stage (`Pre.same`).
`exists_cuts`: such a stage is cut at `t < life` into its segment and a stage of the same kind.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts map_facts longer)
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open InteractingSLE (IsGeneratingTrace)
open InteractingSLE.Sec7 (shiftNN)
open QuantumZipper (fwdMapInv)

local notation "I" => unitInterval

/-- The driver and the trace of a regular stage. -/
structure Pre (a : Stage) : Prop where
  gen : a.generated
  inj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}
  cont : Continuous a.W
  zero : a.W 0 = 0
  stop : ∀ t : ℝ≥0, a.life ≤ t → a.W t = a.W a.life.toNNReal

theorem Pre.of_facts {w : Word} {a : Stage} (h : Facts w a) : Pre a :=
  ⟨h.gen, h.simple.1, h.frozen.1, h.zero, fun t ht => (h.frozen.2.2.2 t ht).1⟩

/-- **The path determines the stage.** -/
theorem Pre.same {a b : Stage} (ha : Pre a) (hb : Pre b) (h : a.path = b.path) : N8_3Fin.Same a b := by
  obtain ⟨hl, he⟩ := N4_5CapacityRead.life_eta_eq_of_path_eq ha.gen hb.gen ha.inj hb.inj ha.cont
    hb.cont ha.zero hb.zero h
  have hWe := N4_5CapacityRead.driver_eq_before_end ha.gen hb.gen ha.cont hb.cont ha.zero hb.zero hl he
  exact ⟨hl, funext (eq_all (N2_5.continuous_eta_of_generated ha.gen)
    (N2_5.continuous_eta_of_generated hb.gen) (ha.gen.1.1.trans hb.gen.1.1.symm) (fun t ht => he ht)
    ha.gen.2.2.1 (by rw [hl]; exact hb.gen.2.2.1)),
    funext (eq_all ha.cont hb.cont (ha.zero.trans hb.zero.symm) (fun t ht => hWe ht) ha.stop
      (by rw [hl]; exact hb.stop))⟩

theorem zip_W {a b : Stage} (h : a.W = b.W) (t : ℝ≥0) : a.zipChart t = b.zipChart t := by
  unfold Stage.zipChart Stage.unzip Drive.realDriver
  rw [h]

/-- The stage continued forever. -/
theorem Pre.exists_full {a : Stage} (ha : Pre a) : ∃ c ∈ GoodSt, c.W = a.W ∧
    ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life → c.η u = a.η u := by
  by_cases hl : a.life = ⊤
  · refine ⟨⟨⟨a.W, fun _ _ _ => 0, ⊤⟩, a.η⟩, ⟨⟨?_, ?_, ?_, ?_⟩, rfl, ⟨ha.cont, fun _ _ => continuous_const⟩,
      ha.zero⟩, rfl, fun _ _ => rfl⟩
    · have := ha.gen.1
      rwa [hl] at this
    · exact fun t _ => ha.gen.2.1 t (by rw [hl]; exact le_top)
    · exact fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top)
    · exact fun _ => ha.gen.2.2.2 hl
  · have hT : a.life = (a.life.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hl).symm
    obtain ⟨η, h1, h2⟩ := N7_3Fin.exists_ext Word.bare ha.cont ha.zero ha.gen hT
      fun t ht => ha.stop t (by rw [hT]; exact ENNReal.coe_le_coe.2 ht)
    exact ⟨longer _ a η, h2.good, rfl, fun u hu => h1 u (by rw [hT] at hu; exact ENNReal.coe_le_coe.1 hu)⟩

/-- The stage `a` cut at the time `t`, continued by `d`. -/
structure Cuts (a : Stage) (t : ℝ≥0) (d : Stage) : Prop where
  pre : Pre d
  life : d.life = a.life - t
  drv : d.W = shiftNN a.W t
  cont : ContinuousOn (a.zipChart t) (closure half)
  maps : MapsTo (a.zipChart t) (closure half) (closure half)
  seg : N8_2Fin.Cont (a.segment t)
  tip : (a.segment t).finish = a.zipChart t (pt 0)
  tail : N8_2Fin.Cont d.path
  path : a.path = (a.segment t).join (d.path.map (a.zipChart t))
  zip : a.life ≠ ⊤ → EqOn (a.zipChart a.life.toNNReal) (a.zipChart t ∘ d.zipChart d.life.toNNReal)
    (closure half)

theorem cont_path {a : Stage} (h : a.generated) : N8_2Fin.Cont a.path :=
  ⟨N4_1.trace_path_subset h, (N4_3Start.path_start h).trans N7_3Fin.realPt_zero⟩

/-- The full restarted stage. -/
theorem exists_rest {c : Stage} (hc : c ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) : ∃ e ∈ GoodSt,
    e.W = shiftNN c.W t ∧ ∀ v : ℝ≥0, pt (c.η (t + v)) = c.zipChart t (pt (e.η v)) := by
  obtain ⟨hg, hl, ⟨hW, -⟩, h0⟩ := id hc
  have hg1 : IsGeneratingTrace c.W ⊤ c.η := hl ▸ hg.1
  obtain ⟨η₂, h1, h2, h3, h4⟩ := InteractingSLE.Supp8.GB8.exists_restart_trace hW h0 hg1
    (StrongMarkov.norm_tendsto_of_pole (hg.2.2.2 hl)) t
  have hs : Continuous (shiftNN c.W t) := by unfold shiftNN; fun_prop
  have hs0 : shiftNN c.W t 0 = 0 := InteractingSLE.Sec7.shiftNN_zero _ _
  let b : Drive := ⟨shiftNN c.W t, fun _ _ _ => 0, ⊤⟩
  have h5 := StrongMarkov.generated_mkStage (b := b) hs hs0 h1 h2 rfl rfl
  have h6 : (N61_1.mkStage b).η = η₂ := StrongMarkov.ctrace_eq hs hs0 h1 rfl rfl
  refine ⟨N61_1.mkStage b, ⟨h5, rfl, ⟨hs, fun _ _ => continuous_const⟩, hs0⟩, rfl, fun v => ?_⟩
  have him : 0 ≤ (η₂ v).im := h6 ▸ h5.2.1 v le_top
  rw [h6, LiftedFuture.zipChart_eq_uz hc ht (StrongMarkov.pt_mem_closure_half' him)]
  show pt _ = pt (extendFrom H (fwdMapInv c.toDrive.realDriver t) (N6_3Inv.foldI (η₂ v)))
  rw [show N6_3Inv.foldI (η₂ v) = η₂ v from Complex.ext rfl (abs_of_nonneg him)]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [add_zero, h1.1]
    exact congrArg pt h4.symm
  · exact congrArg pt (h3 v (pos_iff_ne_zero.2 hv))

/-! ### The time change of the cut path -/

/-- The clock of the join, seen on the clock of the path. -/
def phiC (t u : ℝ) : ℝ := if u ≤ 1 / 2 then 2 * t * max u 0 / (1 + 2 * t * max u 0) else
  (t + min (2 * u - 1) 1 * (1 - t)) / (1 + t - t * min (2 * u - 1) 1)

theorem phiC_low {t u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    phiC t u = 2 * t * u / (1 + 2 * t * u) := by
  unfold phiC
  rw [ite_eq_left hu', max_eq_left hu]

theorem phiC_high {t u : ℝ} (ht : 0 < t) (hu : 1 / 2 ≤ u) (hu' : u ≤ 1) :
    phiC t u = (t + (2 * u - 1) * (1 - t)) / (1 + t - t * (2 * u - 1)) := by
  unfold phiC
  split_ifs with h
  · have : u = 1 / 2 := le_antisymm h hu
    subst this
    norm_num
    field_simp
  · rw [min_eq_left (by linarith)]

theorem phiC_den {t s : ℝ} (ht : 0 < t) (hs : s ≤ 1) : 0 < 1 + t - t * s := by nlinarith

theorem continuous_phiC {t : ℝ} (ht : 0 < t) : Continuous (phiC t) := by
  unfold phiC
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun u hu => ?_
  · refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
    have := le_max_right u 0
    positivity
  · refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
    exact (phiC_den ht (min_le_right _ _)).ne'
  · subst hu
    norm_num
    field_simp

theorem phiC_mono {t : ℝ} (ht : 0 < t) : MonotoneOn (phiC t) I := by
  have low : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 / 2 → phiC t u ≤ phiC t v := fun {u v} hu huv hv => by
    rw [phiC_low hu (huv.trans hv), phiC_low (hu.trans huv) hv]
    have h1 : 0 ≤ t * u := mul_nonneg ht.le hu
    have h2 : 0 ≤ t * v := mul_nonneg ht.le (hu.trans huv)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left huv ht.le]
  have high : ∀ {u v : ℝ}, 1 / 2 ≤ u → u ≤ v → v ≤ 1 → phiC t u ≤ phiC t v := fun {u v} hu huv hv => by
    rw [phiC_high ht hu (huv.trans hv), phiC_high ht (hu.trans huv) hv,
      div_le_div_iff₀ (phiC_den ht (by linarith)) (phiC_den ht (by linarith))]
    nlinarith
  intro u hu v hv huv
  rcases le_total v (1 / 2) with h | h
  · exact low hu.1 huv h
  rcases le_total u (1 / 2) with h' | h'
  · exact (low hu.1 h' le_rfl).trans (high le_rfl h hv.2)
  · exact high h' huv hv.2

theorem phiC_mem {t : ℝ} (ht : 0 < t) {u : ℝ} (hu : u ∈ I) : phiC t u ∈ I := by
  have h0 : phiC t 0 = 0 := by rw [phiC_low le_rfl (by norm_num)]; simp
  have h1 : phiC t 1 = 1 := by rw [phiC_high ht (by norm_num) le_rfl]; norm_num
  exact ⟨h0 ▸ phiC_mono ht ⟨le_rfl, zero_le_one⟩ hu hu.1, h1 ▸ phiC_mono ht hu ⟨zero_le_one, le_rfl⟩ hu.2⟩

/-- Reading the path on the clock of the join. -/
theorem fromTime_low {a : Stage} {t : ℝ≥0} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    a.fromTime (phiC t u) = pt (a.η ((t : ℝ) * (2 * u)).toNNReal) := by
  have h1 : 0 ≤ (t : ℝ) * u := mul_nonneg t.2 hu
  have h2 : phiC t u = 2 * t * u / (1 + 2 * t * u) := phiC_low hu hu'
  have h3 : (0 : ℝ) < 1 + 2 * t * u := by nlinarith
  have h4 : phiC t u < 1 := by rw [h2, div_lt_one h3]; linarith
  unfold Stage.fromTime
  rw [ite_eq_left h4]
  congr 3
  rw [h2]
  field_simp
  ring

theorem fromTime_high {a : Stage} {t : ℝ≥0} (ht : 0 < t) {u : ℝ} (hu : 1 / 2 ≤ u) (hu' : u < 1) :
    a.fromTime (phiC t u) = pt (a.η (t + ((2 * u - 1) / (1 - (2 * u - 1))).toNNReal)) := by
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have h2 := phiC_high ht' hu hu'.le
  have h3 := phiC_den ht' (s := 2 * u - 1) (by linarith)
  have h4 : phiC t u < 1 := by rw [h2, div_lt_one h3]; nlinarith
  have h5 : 0 < 1 - (2 * u - 1) := by linarith
  have h6 : 0 ≤ (2 * u - 1) / (1 - (2 * u - 1)) := div_nonneg (by linarith) h5.le
  unfold Stage.fromTime
  rw [ite_eq_left h4]
  congr 2
  rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ h6, Real.coe_toNNReal _
    (div_nonneg (phiC_mem ht' ⟨by linarith, hu'.le⟩).1 (by linarith)), h2]
  have h7 : 1 - (t + (2 * u - 1) * (1 - t)) / (1 + t - t * (2 * u - 1)) =
      (1 - (2 * u - 1)) / (1 + t - t * (2 * u - 1)) := by
    rw [eq_div_iff h3.ne', sub_mul, div_mul_cancel₀ _ h3.ne']
    ring
  rw [h7, div_div_div_cancel_right₀ h3.ne', eq_comm, ← sub_eq_zero]
  field_simp
  ring

theorem zip_facts {c : Stage} (hc : c ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (c.zipChart t) (closure half) ∧ MapsTo (c.zipChart t) (closure half) (closure half) ∧
      c.zipChart t pole = pole := by
  obtain ⟨h1, h2⟩ := LiftedFuture.zipChart_spec hc ht
  have h3 : MapsTo (c.zipChart t) half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h2 z hz]
    exact ⟨_, (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (hc.2.2.1.1.comp continuous_real_toNNReal)
      (LiftedFuture.realDriver_zero' hc.2.2.2) t.coe_nonneg hz).1, rfl⟩
  refine ⟨h1, fun p hp => closure_mono h3.image_subset (h1.image_closure ⟨p, hp, rfl⟩), ?_⟩
  rw [LiftedFuture.zipChart_eq_uz hc ht N1_1.pole_mem_closure_half]
  rfl

theorem Pre.zips {a : Stage} (ha : Pre a) {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (a.zipChart t) (closure half) ∧ MapsTo (a.zipChart t) (closure half) (closure half) ∧
      a.zipChart t pole = pole := by
  obtain ⟨c, hc, hcW, -⟩ := ha.exists_full
  rw [zip_W hcW.symm t]
  exact N8_2Fin.zip_facts hc ht

theorem segment_raw {a : Stage} (hη : Continuous a.η) (t : ℝ≥0) : a.segment t =
    Curve.ofRaw ⟨fun u : I => pt (a.η ((t : ℝ) * u).toNNReal), OnePoint.continuous_coe.comp
      (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩ :=
  N1_2.ofFun_eq_ofRaw fun _ => rfl

/-- **A regular stage is cut at every time before its end.** -/
theorem Pre.exists_cuts {a : Stage} (ha : Pre a) {t : ℝ≥0} (ht : 0 < t) (htl : (t : ℝ≥0∞) < a.life) :
    ∃ d, Cuts a t d := by
  obtain ⟨c, hc, hcW, hcη⟩ := ha.exists_full
  obtain ⟨e, he, heW, heη⟩ := exists_rest hc ht
  rw [hcW] at heW
  have hZ : c.zipChart t = a.zipChart t := zip_W hcW t
  rw [hZ] at heη
  obtain ⟨hZc, hZm, hZi⟩ := zip_facts hc ht
  rw [hZ] at hZc hZm hZi
  set L : ℝ≥0∞ := a.life - t with hL
  have hadd : ∀ v : ℝ≥0, (v : ℝ≥0∞) ≤ L → ((t + v : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun v hv => by
    rw [ENNReal.coe_add]
    exact (add_le_add le_rfl hv).trans (add_tsub_cancel_of_le htl.le).le
  have hadd' : ∀ v : ℝ≥0, (v : ℝ≥0∞) < L → ((t + v : ℝ≥0) : ℝ≥0∞) < a.life := fun v hv => by
    rw [ENNReal.coe_add]
    exact lt_tsub_iff_left.1 hv
  let m : ℝ≥0 → ℝ≥0 := fun v => (min (v : ℝ≥0∞) L).toNNReal
  have hm : ∀ v : ℝ≥0, (v : ℝ≥0∞) ≤ L → m v = v := fun v hv => by
    show (min (v : ℝ≥0∞) L).toNNReal = v
    rw [min_eq_left hv, ENNReal.toNNReal_coe]
  have hm' : ∀ v : ℝ≥0, L ≤ (v : ℝ≥0∞) → m v = L.toNNReal := fun v hv => by
    show (min (v : ℝ≥0∞) L).toNNReal = _
    rw [min_eq_right hv]
  have hmL : ∀ v : ℝ≥0, (m v : ℝ≥0∞) ≤ L := fun v => by
    show ((min (v : ℝ≥0∞) L).toNNReal : ℝ≥0∞) ≤ L
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
    exact min_le_right _ _
  let d : Stage := ⟨⟨shiftNN a.W t, fun _ _ _ => 0, L⟩, fun v => e.η (m v)⟩
  have hfin : ∀ v : ℝ≥0, L ≤ (v : ℝ≥0∞) → a.life ≠ ⊤ := fun v hv h => by
    rw [hL, h, ENNReal.top_sub_coe] at hv
    exact absurd hv (not_le.2 ENNReal.coe_lt_top)
  -- the driver after the end
  have hlate : ∀ v : ℝ≥0, L ≤ (v : ℝ≥0∞) → a.life ≤ ((t + v : ℝ≥0) : ℝ≥0∞) := fun v hv => by
    rw [ENNReal.coe_add, add_comm]
    exact tsub_le_iff_right.1 hv
  have hsum : a.life ≠ ⊤ → t + L.toNNReal = a.life.toNNReal := fun h => by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal h, ENNReal.coe_toNNReal
      (ENNReal.sub_ne_top h), add_tsub_cancel_of_le htl.le]
  have hgen : d.generated := by
    refine ⟨⟨?_, ?_, fun v hv => ?_⟩, fun v _ => ?_, fun v hv => ?_, fun hl => ?_⟩
    · show e.η (m 0) = 0
      rw [hm 0 (by simp)]
      exact he.1.1.1
    · have h1 := N2_5.continuous_eta_of_generated he.1
      exact h1.continuousOn.congr fun v hv => by show e.η (m v) = _; rw [hm v hv]
    · have h1 := he.1.1.2.2 v (by rw [he.2.1]; exact ENNReal.coe_lt_top)
      have h2 : d.η '' Icc 0 v = e.η '' Icc 0 v := image_congr fun r hr => by
        show e.η (m r) = _
        rw [hm r ((ENNReal.coe_le_coe.2 hr.2).trans (le_of_lt hv))]
      rw [h2]
      rwa [heW] at h1
    · exact he.1.2.1 _ (by rw [he.2.1]; exact le_top)
    · show e.η (m v) = e.η (m L.toNNReal)
      rw [hm' v hv, hm' _ (ENNReal.coe_toNNReal (ENNReal.sub_ne_top (hfin v hv))).ge]
    · have hl' : L = ⊤ := hl
      refine (he.1.2.2.2 he.2.1).congr fun v => ?_
      show pt _ = pt (e.η (m v))
      rw [hm v (by rw [hl']; exact le_top)]
  -- the trace in the chart at `t`
  have key : ∀ v : ℝ≥0, pt (a.η (t + v)) = a.zipChart t (pt (d.η v)) := fun v => by
    rcases le_total (v : ℝ≥0∞) L with hv | hv
    · show _ = a.zipChart t (pt (e.η (m v)))
      rw [hm v hv, ← heη v, hcη _ (hadd v hv)]
    · have h1 := hfin v hv
      show _ = a.zipChart t (pt (e.η (m v)))
      rw [hm' v hv, ← heη, hsum h1, ha.gen.2.2.1 _ (hlate v hv), hcη _ (ENNReal.coe_toNNReal h1).le]
  have hpre : Pre d := by
    refine ⟨hgen, fun v hv v' hv' h => ?_, ?_, InteractingSLE.Sec7.shiftNN_zero _ _, fun v hv => ?_⟩
    · have h1 := key v
      rw [show d.η v = d.η v' from h, ← key v'] at h1
      exact add_left_cancel (ha.inj (hadd' v hv) (hadd' v' hv') (LiftedFuture.pt_injective h1))
    · show Continuous (shiftNN a.W t)
      have := ha.cont
      unfold shiftNN
      fun_prop
    · show a.W (t + v) - a.W t = a.W (t + L.toNNReal) - a.W t
      rw [ha.stop _ (hlate v hv), hsum (hfin v hv)]
  have hηc := N2_5.continuous_eta_of_generated ha.gen
  have hd0 : d.η 0 = 0 := hgen.1.1
  have hZ0 : a.zipChart t (pt 0) = pt (a.η t) := by
    rw [← hd0, ← key 0, add_zero]
  have hseg : N8_2Fin.Cont (a.segment t) := by
    rw [segment_raw hηc]
    refine ⟨?_, ?_⟩
    · rw [N19_2.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      refine StrongMarkov.pt_mem_closure_half' (ha.gen.2.1 _ (le_trans ?_ htl.le))
      refine ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 ?_)
      exact mul_le_of_le_one_right t.2 u.2.2
    · rw [N4_3Rep.start_ofRaw]
      show pt (a.η ((t : ℝ) * ((0 : I) : ℝ)).toNNReal) = pt 0
      rw [Icc.coe_zero, mul_zero, Real.toNNReal_zero, ha.gen.1.1]
  have hfins : (a.segment t).finish = a.zipChart t (pt 0) := by
    rw [segment_raw hηc, N4_3Rep.finish_ofRaw, hZ0]
    show pt (a.η ((t : ℝ) * ((1 : I) : ℝ)).toNNReal) = _
    rw [Icc.coe_one, mul_one, Real.toNNReal_coe]
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  refine ⟨d, hpre, rfl, rfl, hZc, hZm, hseg, hfins, cont_path hgen, ?_, fun hl => ?_⟩
  · -- the path
    have hF := N4_3Start.fromTime_continuousOn ha.gen
    have hG := N4_3Start.fromTime_continuousOn hgen
    have hdr : d.path = Curve.ofRaw (N1_1.rawOf hG) := N1_1.ofFun_eq_rawOf hG
    have hin : ∀ u, N1_1.rawOf hG u ∈ closure half := fun u => (cont_path hgen).1 (by
      rw [hdr, N19_2.trace_ofRaw]
      exact ⟨u, rfl⟩)
    have hφ : ContinuousOn (a.fromTime ∘ phiC t) I :=
      hF.comp (continuous_phiC ht').continuousOn fun u hu => phiC_mem ht' hu
    have h0 : phiC t 0 = 0 := by rw [phiC_low le_rfl (by norm_num)]; simp
    have h1 : phiC t 1 = 1 := by rw [phiC_high ht' (by norm_num) le_rfl]; norm_num
    have e1 : a.path = Curve.ofRaw (N1_1.rawOf hφ) := by
      rw [← N1_1.ofFun_eq_rawOf hφ]
      exact (StrongMarkov.ofFun_comp' hF (fun u hu => phiC_mem ht' hu) (continuous_phiC ht').continuousOn
        (phiC_mono ht') h0 h1).symm
    rw [e1, hdr, N17_2Chart.map_ofRaw isClosed_closure.isCompact hin hZc, segment_raw hηc]
    refine (join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_).symm
    · show pt (a.η ((t : ℝ) * ((1 : I) : ℝ)).toNNReal) = a.zipChart t (d.fromTime ((0 : I) : ℝ))
      rw [Icc.coe_one, mul_one, Real.toNNReal_coe, Icc.coe_zero]
      unfold Stage.fromTime
      rw [ite_eq_left (by norm_num), show ((0 : ℝ) / (1 - 0)).toNNReal = 0 by simp, hd0, hZ0]
    · have hm2 : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
      rw [projIcc_of_mem _ hm2]
      exact fromTime_low u.2.1 hu
    · have hm2 : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
      rw [projIcc_of_mem _ hm2]
      show a.fromTime (phiC t u) = a.zipChart t (d.fromTime (2 * (u : ℝ) - 1))
      rcases u.2.2.eq_or_lt with h | h
      · rw [h, h1, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
        unfold Stage.fromTime
        rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
        unfold Stage.endPoint
        by_cases hl : a.life = ⊤
        · have hdl : d.life = ⊤ := by show a.life - t = ⊤; rw [hl]; exact ENNReal.top_sub_coe
          rw [ite_eq_left hl, ite_eq_left hdl, hZi]
        · have hdl : d.life ≠ ⊤ := ENNReal.sub_ne_top hl
          rw [ite_eq_right hl, ite_eq_right hdl, ← key]
          show _ = pt (a.η (t + L.toNNReal))
          rw [hsum hl]
      · rw [fromTime_high ht hu h, key]
        unfold Stage.fromTime
        rw [ite_eq_left (by linarith)]
  · -- the charts
    have hLn : d.life ≠ ⊤ := ENNReal.sub_ne_top hl
    have hL0 : 0 < d.life.toNNReal := by
      refine ENNReal.toNNReal_pos (ne_of_gt ?_) hLn
      exact tsub_pos_of_lt htl
    have hT0 : 0 < a.life.toNNReal := ENNReal.toNNReal_pos (ne_of_gt (lt_of_le_of_lt zero_le htl)) hl
    intro p hp
    have e1 : a.zipChart a.life.toNNReal = c.zipChart a.life.toNNReal := zip_W hcW.symm _
    have e2 : d.zipChart d.life.toNNReal = e.zipChart d.life.toNNReal := zip_W heW.symm _
    show _ = a.zipChart t (d.zipChart d.life.toNNReal p)
    rw [e2, e1, ← hZ, LiftedFuture.zipChart_eq_uz hc hT0 hp, LiftedFuture.zipChart_eq_uz he hL0 hp,
      LiftedFuture.zipChart_eq_uz hc ht (by
        rw [← LiftedFuture.zipChart_eq_uz he hL0 hp]
        exact (zip_facts he hL0).2.1 hp)]
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz : 0 ≤ z.im := N1_1.mem_closure_half hp
      have hf : ∀ {z : ℂ}, 0 ≤ z.im → N6_3Inv.foldI z = z := fun h => Complex.ext rfl (abs_of_nonneg h)
      have h1 : 0 ≤ (extendFrom H (fwdMapInv e.toDrive.realDriver d.life.toNNReal) z).im := by
        have h2 := (zip_facts he hL0).2.1 hp
        rw [LiftedFuture.zipChart_eq_uz he hL0 hp] at h2
        have h3 := N1_1.mem_closure_half h2
        change 0 ≤ (extendFrom H (fwdMapInv e.toDrive.realDriver d.life.toNNReal) (N6_3Inv.foldI z)).im at h3
        rwa [hf hz] at h3
      show pt (extendFrom H (fwdMapInv c.toDrive.realDriver a.life.toNNReal) (N6_3Inv.foldI z)) =
        pt (extendFrom H (fwdMapInv c.toDrive.realDriver t)
          (N6_3Inv.foldI (extendFrom H (fwdMapInv e.toDrive.realDriver d.life.toNNReal) (N6_3Inv.foldI z))))
      rw [hf hz, hf h1, ← hsum hl, NNReal.coe_add]
      have hlt := InteractingSLE.isLoewnerTrace_of_isGeneratingTrace (w := c.W) (η := c.η)
        (hc.2.1 ▸ hc.1.1)
      have h4 := InteractingSLE.WangWu.extendFrom_fwdMapInv_add_shift hlt (hc.2.2.1.1.comp continuous_real_toNNReal)
        (LiftedFuture.realDriver_zero' hc.2.2.2) t.coe_nonneg L.toNNReal.coe_nonneg hz
      refine congrArg pt (h4.trans ?_)
      have hcW' : Continuous c.toDrive.realDriver := hc.2.2.1.1.comp continuous_real_toNNReal
      have h5 := InteractingSLE.Sec7.extendFrom_fwdMapInv_congr
        (QuantumZipper.RS.continuous_shiftDrive hcW' t) (QuantumZipper.RS.shiftDrive_zero _ _)
        (he.2.2.1.1.comp continuous_real_toNNReal) (LiftedFuture.realDriver_zero' he.2.2.2)
        L.toNNReal.coe_nonneg fun r hr => show c.W ((t : ℝ) + r).toNNReal - c.W (t : ℝ).toNNReal =
          e.W r.toNNReal by
            rw [heW, ← hcW, Real.toNNReal_add t.coe_nonneg hr.1, Real.toNNReal_coe]
            rfl
      exact congrArg _ (congrFun h5 z)

end IGBlueprint.Lib.N8_2Fin
