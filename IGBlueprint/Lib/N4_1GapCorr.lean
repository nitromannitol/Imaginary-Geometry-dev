import IGBlueprint.Lib.N4_1GapForce

/-! # Node 4.1, fact 6 (e): the marks in the seen interval correspond, the others stay away

* `Pair.right_mark`, `Pair.left_mark`: the chart carries the image of a mark in `(l, r)` to the
  image of its partner, and both are in the seen interval.
* `far_right`, `far_left`: the image of a mark beyond an unswallowed point stays at a positive
  distance of the image of this point, uniformly in time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal
open QuantumZipper (fwdMap fwdHull IsForwardSol)
open InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Image

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

section
variable (P : Pair N A B l r K a b S s f)
include P

theorem Pair.slope {t : ℝ≥0} (ht : t ≤ S) {x y : ℝ} (hx : x ∈ seen A l r a t)
    (hy : y ∈ seen A l r a t) (hxy : x ≤ y) :
    K⁻¹ * (y - x) ≤ (f t y).re - (f t x).re ∧ (f t y).re - (f t x).re ≤ K * (y - x) := by
  have h := P.setup.slope (t := t) ⟨t.coe_nonneg, ht⟩ (x := x) (y := y)
    (by rwa [Real.toNNReal_coe]) (by rwa [Real.toNNReal_coe]) hxy
  simpa only [gR, Real.toNNReal_coe] using h

theorem Pair.val_real {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ seen A l r a t) :
    f t x = ((f t x).re : ℂ) := by
  have h := ((slice_facts P.chart P.K_pos P.ta.frozen.1 (t := t) ⟨t.coe_nonneg, ht⟩).2 x
    (by rwa [Real.toNNReal_coe])).1
  simpa only [gR, Real.toNNReal_coe] using h

theorem Pair.mono {t : ℝ≥0} (ht : t ≤ S) :
    StrictMonoOn (fun x : ℝ => (f t x).re) (seen A l r a t) := by
  intro x hx y hy hxy
  have h := (P.slope ht hx hy hxy.le).1
  have := mul_pos (inv_pos.2 P.K_pos) (sub_pos.2 hxy)
  show (f t x).re < (f t y).re
  linarith

theorem Pair.contOn {t : ℝ≥0} (ht : t ≤ S) :
    ContinuousOn (fun x : ℝ => (f t x).re) (seen A l r a t) := by
  intro x hx
  have h := ((slice_facts P.chart P.K_pos P.ta.frozen.1 (t := t) ⟨t.coe_nonneg, ht⟩).2 x
    (by rwa [Real.toNNReal_coe])).2.1
  have e : gR f t = fun x : ℝ => (f t x).re := by
    funext x
    simp [gR]
  rw [e] at h
  exact h.continuousAt.continuousWithinAt

theorem Pair.driver_mem {t : ℝ≥0} (ht : t ≤ S) : a.W t ∈ seen A l r a t :=
  driver_seen P.chart P.K_pos ht

omit P in
theorem wall_contOn {A : Launch} (hN : N.valid) (hA : A.valid N)
    (hsub : Icc l r ⊆ Ioo N.outer.l N.outer.r) : ContinuousOn A.wall (Icc l r) :=
  fun _ hx => (wall_continuous hN hA (hsub hx)).continuousWithinAt

theorem Pair.wall_pos {x : ℝ} (hx : x ∈ Icc l r) (h : 0 < x) : 0 < A.wall x ∧ 0 < B.wall x := by
  have h0 := P.mem_outer (Ioo_subset_Icc_self P.zero_mem)
  have h1 := wall_lt P.hA h0 (P.mem_outer hx) h
  have h2 := wall_lt P.hB h0 (P.mem_outer hx) h
  rw [wall_origin P.hA] at h1
  rw [wall_origin P.hB] at h2
  exact ⟨h1, h2⟩

theorem Pair.wall_neg {x : ℝ} (hx : x ∈ Icc l r) (h : x < 0) : A.wall x < 0 ∧ B.wall x < 0 := by
  have h0 := P.mem_outer (Ioo_subset_Icc_self P.zero_mem)
  have h1 := wall_lt P.hA (P.mem_outer hx) h0 h
  have h2 := wall_lt P.hB (P.mem_outer hx) h0 h
  rw [wall_origin P.hA] at h1
  rw [wall_origin P.hB] at h2
  exact ⟨h1, h2⟩

/-- The image of a right mark in `[0, r)`. -/
theorem Pair.right_corr {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Ico 0 r) :
    rightImg a.toDrive.realDriver (A.wall x) t ∈ seen A l r a t ∧
    (f t (rightImg a.toDrive.realDriver (A.wall x) t : ℝ)).re =
      rightImg b.toDrive.realDriver (B.wall x) (s t) := by
  have hxl : l < x := P.zero_mem.1.trans_le hx.1
  have hsub : Icc x r ⊆ Icc l r := Icc_subset_Icc_left hxl.le
  have hsubO : Icc x r ⊆ Ioo N.outer.l N.outer.r := fun y hy => P.mem_outer (hsub hy)
  have hrm : r ∈ Icc x r := ⟨hx.2.le, le_rfl⟩
  have hpos : ∀ y ∈ Ioc x r, y ∈ Icc l r ∧ 0 < y := fun y hy =>
    ⟨hsub ⟨hy.1.le, hy.2⟩, hx.1.trans_lt hy.1⟩
  have hr := P.ends_exposed ht
  have hrp := hpos r ⟨hx.2, le_rfl⟩
  obtain ⟨har, hgr⟩ := right_flow P.wa P.wa0 t.coe_nonneg (P.wall_pos hrp.1 hrp.2).1 hr.2
  have hgr' : gImg a.toDrive.realDriver (A.wall r) t = (flow a t (A.wall r)).re := by
    rw [hgr, flow_re, realDriver_coe]
  have hIsub : Icc (a.toDrive.realDriver t) (gImg a.toDrive.realDriver (A.wall r) t) ⊆
      seen A l r a t := by
    rw [hgr', realDriver_coe]
    exact Icc_subset_Icc_left (P.driver_mem ht).1
  refine ⟨hIsub ⟨le_rightImg P.wa _ t.coe_nonneg, rightImg_le_gImg P.wa t.coe_nonneg
    (wall_lt P.hA (hsubO ⟨le_rfl, hx.2.le⟩) (hsubO hrm) hx.2) har⟩, ?_⟩
  refine img_transfer (F := fun y => (f t y).re) P.wa P.wb t.coe_nonneg (s t).coe_nonneg hx.2
    (fun y hy z hz h => wall_lt P.hA (hsubO hy) (hsubO hz) h) (wall_contOn P.hN P.hA hsubO)
    (fun y hy z hz h => wall_lt P.hB (hsubO hy) (hsubO hz) h) (wall_contOn P.hN P.hB hsubO)
    har (fun y hy => ?_) (fun y hy ha => ?_) ((P.mono ht).monotoneOn.mono hIsub)
    ((P.contOn ht).mono hIsub)
  · obtain ⟨h1, h2⟩ := hpos y hy
    rw [alive_right_iff P.wa P.wa0 (P.wall_pos h1 h2).1,
      alive_right_iff P.wb P.wb0 (P.wall_pos h1 h2).2]
    exact P.exposed_iff ht h1 h2.ne'
  · obtain ⟨h1, h2⟩ := hpos y hy
    have ha' := (alive_right_iff P.wa P.wa0 (P.wall_pos h1 h2).1).1 ha
    have hb' := (P.exposed_iff ht h1 h2.ne').1 ha'
    have e1 := (right_flow P.wa P.wa0 t.coe_nonneg (P.wall_pos h1 h2).1 ha').2
    have e2 := (right_flow P.wb P.wb0 (s t).coe_nonneg (P.wall_pos h1 h2).2 hb').2
    show (f t (gImg _ _ _ : ℝ)).re = _
    rw [e1, e2, realDriver_coe, realDriver_coe, ← flow_re, ← flow_re, ← P.flow_real ha',
      P.chart_real ht h1 h2.ne' ha']

/-- The image of a left mark in `(l, 0]`. -/
theorem Pair.left_corr {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Ioc l 0) :
    -rightImg (fun u => -a.toDrive.realDriver u) (-A.wall x) t ∈ seen A l r a t ∧
    (f t (-rightImg (fun u => -a.toDrive.realDriver u) (-A.wall x) t : ℝ)).re =
      -rightImg (fun u => -b.toDrive.realDriver u) (-B.wall x) (s t) := by
  have hWa : Continuous fun u => -a.toDrive.realDriver u := P.wa.neg
  have hWb : Continuous fun u => -b.toDrive.realDriver u := P.wb.neg
  have hxr : x < r := hx.2.trans_lt P.zero_mem.2
  have hneg : ∀ y ∈ Icc (-x) (-l), -y ∈ Icc l r := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hO : ∀ y ∈ Icc (-x) (-l), -y ∈ Ioo N.outer.l N.outer.r := fun y hy =>
    P.mem_outer (hneg y hy)
  have hxl : -x < -l := neg_lt_neg hx.1
  have hpos : ∀ y ∈ Ioc (-x) (-l), -y ∈ Icc l r ∧ -y < 0 := fun y hy =>
    ⟨hneg y ⟨hy.1.le, hy.2⟩, by linarith [hy.1, hx.2]⟩
  have hl := P.ends_exposed ht
  have hl0 : l < 0 := P.zero_mem.1
  have hlm : l ∈ Icc l r := ⟨le_rfl, (hx.1.trans hxr).le⟩
  obtain ⟨hal, hgl⟩ := left_flow P.wa P.wa0 t.coe_nonneg (P.wall_neg hlm hl0).1 hl.1
  have hgl' : gImg (fun u => -a.toDrive.realDriver u) (-A.wall l) t =
      -(flow a t (A.wall l)).re := by
    rw [hgl, flow_re, realDriver_coe]
  have hI : ∀ y ∈ Icc (-a.toDrive.realDriver t)
      (gImg (fun u => -a.toDrive.realDriver u) (-A.wall l) t), -y ∈ seen A l r a t := by
    intro y hy
    rw [hgl', realDriver_coe] at hy
    exact ⟨by linarith [hy.2], by linarith [hy.1, (P.driver_mem ht).2]⟩
  refine ⟨hI _ ⟨le_rightImg hWa _ t.coe_nonneg, rightImg_le_gImg hWa t.coe_nonneg
    (neg_lt_neg (wall_lt P.hA (P.mem_outer hlm) (P.mem_outer ⟨hx.1.le, hxr.le⟩) hx.1)) hal⟩, ?_⟩
  have hcont : ∀ {D : Launch}, D.valid N →
      ContinuousOn (fun y => -D.wall (-y)) (Icc (-x) (-l)) := fun hD =>
    ((wall_contOn P.hN hD fun y hy => P.mem_outer hy).comp continuous_neg.continuousOn hneg).neg
  have key := img_transfer (F := fun y => -(f t (-y : ℝ)).re) (g := fun y => -A.wall (-y))
    (h := fun y => -B.wall (-y)) (x := -x) (r := -l) hWa hWb t.coe_nonneg (s t).coe_nonneg hxl
    (fun y hy z hz h => neg_lt_neg (wall_lt P.hA (hO z hz) (hO y hy) (neg_lt_neg h)))
    (hcont P.hA)
    (fun y hy z hz h => neg_lt_neg (wall_lt P.hB (hO z hz) (hO y hy) (neg_lt_neg h)))
    (hcont P.hB) (by simpa only [neg_neg] using hal) (fun y hy => ?_) (fun y hy ha => ?_)
    (fun y hy z hz h => ?_) ?_
  · simp only [neg_neg] at key
    linarith
  · obtain ⟨h1, h2⟩ := hpos y hy
    rw [alive_left_iff P.wa P.wa0 (P.wall_neg h1 h2).1,
      alive_left_iff P.wb P.wb0 (P.wall_neg h1 h2).2]
    exact P.exposed_iff ht h1 h2.ne
  · obtain ⟨h1, h2⟩ := hpos y hy
    have ha' := (alive_left_iff P.wa P.wa0 (P.wall_neg h1 h2).1).1 ha
    have hb' := (P.exposed_iff ht h1 h2.ne).1 ha'
    have e1 := (left_flow P.wa P.wa0 t.coe_nonneg (P.wall_neg h1 h2).1 ha').2
    have e2 := (left_flow P.wb P.wb0 (s t).coe_nonneg (P.wall_neg h1 h2).2 hb').2
    show -(f t (-(gImg _ _ _) : ℝ)).re = _
    rw [e1, e2, neg_neg, realDriver_coe, realDriver_coe, ← flow_re, ← flow_re,
      ← P.flow_real ha', P.chart_real ht h1 h2.ne ha']
  · simp only [neg_neg] at hy hz
    exact neg_le_neg ((P.mono ht).monotoneOn (hI z hz) (hI y hy) (neg_le_neg h))
  · simp only [neg_neg]
    exact ((P.contOn ht).comp continuous_neg.continuousOn hI).neg

theorem Pair.life_le {t : ℝ≥0} (ht : t ≤ S) :
    (t : ℝ≥0∞) ≤ a.life ∧ (s t : ℝ≥0∞) ≤ b.life :=
  ⟨(ENNReal.coe_le_coe.2 ht).trans P.chart.life, (ENNReal.coe_le_coe.2
    (P.chart.mono.monotoneOn ht (mem_Iic.2 le_rfl) ht)).trans P.chart.life'⟩

theorem Pair.right_mark {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Ico 0 r)
    {i : Fin A.word.right.length} (hi : A.word.xR i = A.wall x) :
    a.toDrive.right A.word i t ∈ seen A l r a t ∧
    ∀ j, B.word.xR j = B.wall x →
      (f t (a.toDrive.right A.word i t)).re = b.toDrive.right B.word j (s t) := by
  obtain ⟨h1, h2⟩ := P.right_corr ht hx
  rw [right_img P.ta P.hA.1.1 (P.life_le ht).1, hi]
  refine ⟨h1, fun j hj => ?_⟩
  rw [right_img P.tb P.hB.1.1 (P.life_le ht).2, hj]
  exact h2

theorem Pair.left_mark {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Ioc l 0)
    {i : Fin A.word.left.length} (hi : A.word.xL i = A.wall x) :
    a.toDrive.left A.word i t ∈ seen A l r a t ∧
    ∀ j, B.word.xL j = B.wall x →
      (f t (a.toDrive.left A.word i t)).re = b.toDrive.left B.word j (s t) := by
  obtain ⟨h1, h2⟩ := P.left_corr ht hx
  rw [left_img P.ta P.hA.1.1 (P.life_le ht).1, hi]
  refine ⟨h1, fun j hj => ?_⟩
  rw [left_img P.tb P.hB.1.1 (P.life_le ht).2, hj]
  exact h2

end

/-! ### Marks beyond an unswallowed point -/

theorem exists_common_pos {ι : Type} [Finite ι] {p : ι → ℝ → Prop} (hp : ∀ i, ∃ m > 0, p i m)
    (hm : ∀ i m m', 0 < m' → m' ≤ m → p i m → p i m') : ∃ m > 0, ∀ i, p i m := by
  choose m h0 h using hp
  have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, x ≤ m i :=
    eventually_all.2 fun i => mem_of_superset (Ioc_mem_nhdsGT (h0 i)) fun x hx => hx.2
  obtain ⟨x, hx, hx0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨x, hx0, fun i => hm i _ _ hx0 (hx i) (h i)⟩

theorem flow_time_cont {w : Word} {a : Stage} (h : Traced w a) {c : ℝ} (hc : c ≠ 0) {S : ℝ≥0}
    (he : a.toDrive.exposed c S) : ContinuousOn (fun t => (flow a t c).re) (Iic S) := by
  have h1 := (end_facts h.frozen.1 h.zero hc he).2.2.1
  have h2 := h1.comp NNReal.continuous_coe.continuousOn
    (fun t (ht : t ∈ Iic S) => ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩)
  simpa only [Function.comp_def, Real.toNNReal_coe] using h2

theorem min_pos {S : ℝ≥0} {F : ℝ≥0 → ℝ} (hF : ContinuousOn F (Iic S)) (hp : ∀ t ≤ S, 0 < F t) :
    ∃ m > 0, ∀ t ≤ S, m ≤ F t := by
  have hc : IsCompact (Iic S) := by
    have : Iic S = Icc 0 S := by ext; simp
    rw [this]
    exact isCompact_Icc
  obtain ⟨t₀, h0, hmin⟩ := hc.exists_isMinOn ⟨S, mem_Iic.2 le_rfl⟩ hF
  exact ⟨F t₀, hp t₀ h0, fun t ht => hmin ht⟩

theorem far_right {w : Word} {a : Stage} (h : Traced w a) (hw : w.ordered) {c : ℝ} (hc : 0 < c)
    {S : ℝ≥0} (hS : (S : ℝ≥0∞) ≤ a.life) (he : a.toDrive.exposed c S) :
    ∃ m > 0, ∀ i, c < w.xR i → ∀ t ≤ S, (flow a t c).re + m ≤ a.toDrive.right w i t := by
  refine exists_common_pos (fun i => ?_) fun i m m' _ hm h hi t ht => by linarith [h hi t ht]
  by_cases hi : c < w.xR i
  swap
  · exact ⟨1, one_pos, fun h => absurd h hi⟩
  have hp : ∀ t ≤ S, 0 < a.toDrive.right w i t - (flow a t c).re := by
    intro t ht
    have hW := realDriver_continuous h.frozen.1
    have he' : a.toDrive.exposed c t := he.imp fun u hu =>
      QuantumZipper.isForwardSol_restrict hu t.coe_nonneg (NNReal.coe_le_coe.2 ht)
    obtain ⟨ha, hg⟩ := right_flow hW (realDriver_zero h.zero) t.coe_nonneg hc he'
    rw [right_img h hw ((ENNReal.coe_le_coe.2 ht).trans hS),
      rightImg_eq_gImg hW t.coe_nonneg (ha.of_le hW hi.le t.coe_nonneg), flow_re,
      ← realDriver_coe a.toDrive t, ← hg]
    have := (cflow_lt_and_sub_le hW ha hi t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).1
    simp only [gImg]
    linarith
  obtain ⟨m, hm, hmin⟩ := min_pos (S := S)
    ((h.frozen.2.1 .right i).continuousOn.sub (flow_time_cont h hc.ne' he)) hp
  refine ⟨m, hm, fun _ t ht => ?_⟩
  have : m ≤ a.toDrive.right w i t - (flow a t c).re := hmin t ht
  linarith

theorem far_left {w : Word} {a : Stage} (h : Traced w a) (hw : w.ordered) {c : ℝ} (hc : c < 0)
    {S : ℝ≥0} (hS : (S : ℝ≥0∞) ≤ a.life) (he : a.toDrive.exposed c S) :
    ∃ m > 0, ∀ i, w.xL i < c → ∀ t ≤ S, a.toDrive.left w i t + m ≤ (flow a t c).re := by
  refine exists_common_pos (fun i => ?_) fun i m m' _ hm h hi t ht => by linarith [h hi t ht]
  by_cases hi : w.xL i < c
  swap
  · exact ⟨1, one_pos, fun h => absurd h hi⟩
  have hp : ∀ t ≤ S, 0 < (flow a t c).re - a.toDrive.left w i t := by
    intro t ht
    have hW := realDriver_continuous h.frozen.1
    have hWn : Continuous fun u => -a.toDrive.realDriver u := hW.neg
    have he' : a.toDrive.exposed c t := he.imp fun u hu =>
      QuantumZipper.isForwardSol_restrict hu t.coe_nonneg (NNReal.coe_le_coe.2 ht)
    obtain ⟨ha, hg⟩ := left_flow hW (realDriver_zero h.zero) t.coe_nonneg hc he'
    have hg' : (flow a t c).re = -gImg (fun u => -a.toDrive.realDriver u) (-c) t := by
      rw [hg, flow_re, realDriver_coe, neg_neg]
    rw [left_img h hw ((ENNReal.coe_le_coe.2 ht).trans hS),
      rightImg_eq_gImg hWn t.coe_nonneg (ha.of_le hWn (neg_le_neg hi.le) t.coe_nonneg), hg']
    have := (cflow_lt_and_sub_le hWn ha (neg_lt_neg hi) t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).1
    simp only [gImg]
    linarith
  obtain ⟨m, hm, hmin⟩ := min_pos (S := S)
    ((flow_time_cont h hc.ne he).sub (h.frozen.2.1 .left i).continuousOn) hp
  refine ⟨m, hm, fun _ t ht => ?_⟩
  have : m ≤ (flow a t c).re - a.toDrive.left w i t := hmin t ht
  linarith

end IGBlueprint.Lib.N4_1Gap
