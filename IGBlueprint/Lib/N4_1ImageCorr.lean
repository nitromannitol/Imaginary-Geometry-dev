import IGBlueprint.Lib.N4_1GapCorr
import IGBlueprint.Lib.N4_1ImageForce

/-!
# Node 4.1, the law of the image: the images of the marks correspond

The statements of `N4_1GapForce`, `N4_1GapCorr` (fact 6) for two stages of which only the
continuous drivers are used: the chart carries the geometric image of `A.wall x` to the geometric
image of `B.wall x` (`Two.right_corr`, `Two.left_corr`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Gap
open InteractingSLE.MartChar.RealFlow

/-- Two stages with one history and valid launches. -/
structure Two (N : Nest) (A B : Launch) (l r K : ℝ) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0)
    (f : ℝ≥0 → ℂ → ℂ) : Prop where
  hN : N.valid
  hA : A.valid N
  hB : B.valid N
  out : Outside N l r
  setup : Setup N A B l r K a b S s f

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

variable (P : Two N A B l r K a b S s f)
include P

theorem Two.chart : ImageChart N A B l r K a b S s f := P.setup.chart

theorem Two.wa : Continuous a.toDrive.realDriver := realDriver_continuous P.setup.cw
theorem Two.wb : Continuous b.toDrive.realDriver := realDriver_continuous P.setup.cW
theorem Two.wa0 : a.toDrive.realDriver 0 = 0 := realDriver_zero P.setup.w0
theorem Two.wb0 : b.toDrive.realDriver 0 = 0 := realDriver_zero P.setup.W0

theorem Two.zero_mem : (0 : ℝ) ∈ Ioo l r :=
  ⟨P.out.1.2.trans P.hN.2.1.1, P.hN.2.1.2.1.trans P.out.2.1⟩

theorem Two.mem_outer {x : ℝ} (hx : x ∈ Icc l r) : x ∈ Ioo N.outer.l N.outer.r :=
  ⟨P.out.1.1.trans_le hx.1, hx.2.trans_lt P.out.2.2⟩

theorem Two.K_pos : 0 < K := by linarith [P.setup.one]

/-- The same flat points are swallowed. -/
theorem Two.exposed_iff {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Icc l r) (h0 : x ≠ 0) :
    a.toDrive.exposed (A.wall x) t ↔ b.toDrive.exposed (B.wall x) (s t) := by
  have hz := P.mem_outer (Ioo_subset_Icc_self P.zero_mem)
  have hx' := P.mem_outer hx
  have hull := P.chart.hull t ht
  unfold Drive.exposed
  rw [alive_iff P.wa P.wa0 t.coe_nonneg (wall_ne P.hA hx' hz h0),
    alive_iff P.wb P.wb0 (s t).coe_nonneg (wall_ne P.hB hx' hz h0)]
  exact ⟨off_closure_transfer P.hN P.hA P.hB (fun z hz => hz.1) hull hx',
    off_closure_transfer P.hN P.hB P.hA (fun z hz => hz.1) (fun z hz => (hull z hz).symm) hx'⟩

theorem Two.flow_real {t : ℝ≥0} {x : ℝ} (h : a.toDrive.exposed x t) :
    flow a t x = ((flow a t x).re : ℂ) := by
  have := (real_flow P.wa P.wa0 h ⟨t.coe_nonneg, le_rfl⟩).1
  refine Complex.ext rfl ?_
  simpa [flow, Drive.centered] using this

theorem Two.ends_exposed {t : ℝ≥0} (ht : t ≤ S) :
    a.toDrive.exposed (A.wall l) t ∧ a.toDrive.exposed (A.wall r) t := by
  have h : ∀ {x : ℝ}, a.toDrive.exposed x S → a.toDrive.exposed x t := fun ⟨u, hu⟩ =>
    ⟨u, QuantumZipper.isForwardSol_restrict hu t.coe_nonneg (NNReal.coe_le_coe.2 ht)⟩
  exact ⟨h (P.chart.ends l (Or.inl rfl)).1, h (P.chart.ends r (Or.inr rfl)).1⟩

theorem Two.flow_seen {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Icc l r)
    (h : a.toDrive.exposed (A.wall x) t) : (flow a t (A.wall x)).re ∈ seen A l r a t := by
  obtain ⟨h1, h2⟩ := P.ends_exposed ht
  have hl : l ∈ Icc l r := ⟨le_rfl, hx.1.trans hx.2⟩
  have hr : r ∈ Icc l r := ⟨hx.1.trans hx.2, le_rfl⟩
  simp only [seen, flow_re]
  constructor
  · rcases hx.1.eq_or_lt with rfl | hlt
    · exact le_rfl
    · linarith [flow_mono P.wa P.wa0 t.coe_nonneg (wall_lt P.hA (P.mem_outer hl) (P.mem_outer hx) hlt) h1 h]
  · rcases hx.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · linarith [flow_mono P.wa P.wa0 t.coe_nonneg (wall_lt P.hA (P.mem_outer hx) (P.mem_outer hr) hlt) h h2]

/-- **The chart carries the real flow of `a` to the real flow of `b`.** -/
theorem Two.chart_real {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Icc l r) (h0 : x ≠ 0)
    (h : a.toDrive.exposed (A.wall x) t) :
    f t (flow a t (A.wall x)) = flow b (s t) (B.wall x) := by
  have hx' := P.mem_outer hx
  have hb := (P.exposed_iff ht hx h0).1 h
  obtain ⟨O, δ, hO, -, hδ, h1, -⟩ := P.chart.near t ht
  obtain ⟨hseen, hd, -⟩ := h1 t ht (by simpa using hδ)
  have hmem : flow a t (A.wall x) ∈ O := by
    rw [P.flow_real h]
    exact hseen _ (P.flow_seen ht hx h)
  have ea := eventually_off P.wa P.hN P.hA hx' h
  have eb := eventually_off P.wb P.hN P.hB hx' hb
  have l1 := ((hd.differentiableAt (hO.mem_nhds hmem)).continuousAt.tendsto).comp
    (tendsto_flow P.hN P.hA hx' h ea)
  have l2 := tendsto_flow P.hN P.hB hx' hb eb
  refine tendsto_nhds_unique (l1.congr' ?_) l2
  have hin : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), z ∈ points N.outer.inside := by
    rw [← nhdsWithin_outer P.hN P.hA hx']
    exact self_mem_nhdsWithin
  filter_upwards [ea, hin] with z h2 h3
  exact P.chart.chart t ht z h3 h2

theorem Two.slope {t : ℝ≥0} (ht : t ≤ S) {x y : ℝ} (hx : x ∈ seen A l r a t)
    (hy : y ∈ seen A l r a t) (hxy : x ≤ y) :
    K⁻¹ * (y - x) ≤ (f t y).re - (f t x).re ∧ (f t y).re - (f t x).re ≤ K * (y - x) := by
  have h := P.setup.slope (t := t) ⟨t.coe_nonneg, ht⟩ (x := x) (y := y)
    (by rwa [Real.toNNReal_coe]) (by rwa [Real.toNNReal_coe]) hxy
  simpa only [gR, Real.toNNReal_coe] using h

theorem Two.val_real {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ seen A l r a t) :
    f t x = ((f t x).re : ℂ) := by
  have h := ((slice_facts P.chart P.K_pos P.setup.cw (t := t) ⟨t.coe_nonneg, ht⟩).2 x
    (by rwa [Real.toNNReal_coe])).1
  simpa only [gR, Real.toNNReal_coe] using h

theorem Two.mono {t : ℝ≥0} (ht : t ≤ S) :
    StrictMonoOn (fun x : ℝ => (f t x).re) (seen A l r a t) := by
  intro x hx y hy hxy
  have h := (P.slope ht hx hy hxy.le).1
  have := mul_pos (inv_pos.2 P.K_pos) (sub_pos.2 hxy)
  show (f t x).re < (f t y).re
  linarith

theorem Two.contOn {t : ℝ≥0} (ht : t ≤ S) :
    ContinuousOn (fun x : ℝ => (f t x).re) (seen A l r a t) := by
  intro x hx
  have h := ((slice_facts P.chart P.K_pos P.setup.cw (t := t) ⟨t.coe_nonneg, ht⟩).2 x
    (by rwa [Real.toNNReal_coe])).2.1
  have e : gR f t = fun x : ℝ => (f t x).re := by
    funext x
    simp [gR]
  rw [e] at h
  exact h.continuousAt.continuousWithinAt

theorem Two.driver_mem {t : ℝ≥0} (ht : t ≤ S) : a.W t ∈ seen A l r a t :=
  driver_seen P.chart P.K_pos ht

theorem Two.wall_pos {x : ℝ} (hx : x ∈ Icc l r) (h : 0 < x) : 0 < A.wall x ∧ 0 < B.wall x := by
  have h0 := P.mem_outer (Ioo_subset_Icc_self P.zero_mem)
  have h1 := wall_lt P.hA h0 (P.mem_outer hx) h
  have h2 := wall_lt P.hB h0 (P.mem_outer hx) h
  rw [wall_origin P.hA] at h1
  rw [wall_origin P.hB] at h2
  exact ⟨h1, h2⟩

theorem Two.wall_neg {x : ℝ} (hx : x ∈ Icc l r) (h : x < 0) : A.wall x < 0 ∧ B.wall x < 0 := by
  have h0 := P.mem_outer (Ioo_subset_Icc_self P.zero_mem)
  have h1 := wall_lt P.hA (P.mem_outer hx) h0 h
  have h2 := wall_lt P.hB (P.mem_outer hx) h0 h
  rw [wall_origin P.hA] at h1
  rw [wall_origin P.hB] at h2
  exact ⟨h1, h2⟩

/-- The image of a right mark in `[0, r)`. -/
theorem Two.right_corr {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Ico 0 r) :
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
theorem Two.left_corr {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Ioc l 0) :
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

end IGBlueprint.Lib.N4_1Image
