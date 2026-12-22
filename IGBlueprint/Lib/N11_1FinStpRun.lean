import IGBlueprint.Lib.N11_1FinStpImg
import IGBlueprint.Lib.N11_1FinStpBase
import IGBlueprint.Lib.N4_1ChainStage
import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N4_6TipClass

/-! # Node 11.1, `Step`: a stage at a time before its lifetime

The heights of the restarted word at the images of the free points, and between the edges of the hull. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE hiding isMapOut_mapOut
open QuantumZipper (H Hbar fwdHull fwdMap IsForwardSol)
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpHull

open IGBlueprint.Lib.N11_1FinStpDefs

theorem driver_T (a : Stage) (T : ℝ≥0) : a.toDrive.realDriver T = a.W T := by
  show a.W (T : ℝ).toNNReal = a.W T
  rw [Real.toNNReal_coe]

theorem track_eq (a : Stage) (t : ℝ≥0) : (fun s : ℝ => a.η s.toNNReal) '' Icc 0 (t : ℝ) = a.track t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hu.2⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, ⟨u.2, by exact_mod_cast hu.2⟩, by simp⟩

/-- A stage at the time `T`, with the extreme real points `l` and `r` of its trace. -/
structure Run (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0) (l r : ℝ) : Prop where
  nice : Nice k w a
  pos : 0 < T
  lt : (T : ℝ≥0∞) < a.life
  blob : Blob (a.track T) l r

namespace Run

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0} {l r : ℝ} (h : Run k w a T l r)
include h

theorem contD : Continuous a.toDrive.realDriver := h.nice.contW.comp continuous_real_toNNReal

theorem zeroD : a.toDrive.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero]; exact h.nice.gen.1.2.1

theorem hull {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    fwdHull a.toDrive.realDriver t = fillH (a.track t) :=
  trace_hull h.nice.contW h.nice.gen.1.2.1 h.nice.cont h.nice.generated ht le_rfl (Or.inr ht0)

theorem hullT : fwdHull a.toDrive.realDriver T = fillH (a.track T) := h.hull h.pos h.lt.le

theorem edge : Edge (fwdHull a.toDrive.realDriver T) l r := by rw [h.hullT]; exact h.blob.edge

theorem exists_trace : ∃ S : ℝ≥0, T < S ∧ (S : ℝ≥0∞) < a.life ∧
    IsLoewnerTraceLT a.toDrive.realDriver S (fun s => a.η s.toNNReal) := by
  obtain ⟨S, hS, hS'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.lt
  have hTS : T < S := by exact_mod_cast hS
  refine ⟨S, hTS, hS', by simpa using h.nice.zero, (h.nice.cont.comp continuous_real_toNNReal).continuousOn,
    fun t ht htS => ?_⟩
  lift t to ℝ≥0 using ht
  rw [track_eq]
  have htS' : t < S := by exact_mod_cast htS
  exact trace_hull h.nice.contW h.nice.gen.1.2.1 h.nice.cont h.nice.generated hS'.le htS'.le (Or.inl htS')

theorem zero_mem : ((0 : ℝ) : ℂ) ∈ a.track T := ⟨0, ⟨le_rfl, zero_le⟩, by simpa using h.nice.zero⟩

theorem l_nonpos : l ≤ 0 := (h.blob.bd 0 h.zero_mem).1
theorem r_nonneg : 0 ≤ r := (h.blob.bd 0 h.zero_mem).2

/-- A point of the trace is visited once. -/
theorem visit {q : ℝ} (hq : (q : ℂ) ∈ a.track T) (h0 : q ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ u ≤ T ∧ a.η u.toNNReal = q ∧ ∀ v ∈ Ico 0 u, a.η v.toNNReal ≠ q := by
  obtain ⟨u, hu, huq⟩ := hq
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [h.nice.zero] at huq
    exact h0 (by exact_mod_cast huq.symm)
  refine ⟨u, NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu0), by exact_mod_cast hu.2, by simpa using huq, fun v hv e => ?_⟩
  have hlt : ∀ u' ≤ T, (u' : ℝ≥0∞) < a.life := fun u' hu' => (ENNReal.coe_le_coe.2 hu').trans_lt h.lt
  have hvu : v.toNNReal < u := (Real.toNNReal_lt_iff_lt_coe hv.1).2 hv.2
  exact hvu.ne (h.nice.inj (hlt _ (hvu.le.trans hu.2)) (hlt _ hu.2) (e.trans huq.symm))

theorem exists_rmax : ∃ S, Rmax a.toDrive.realDriver (fun s => a.η s.toNNReal) S T r ∧
    Lmin a.toDrive.realDriver (fun s => a.η s.toNNReal) S T l := by
  obtain ⟨S, hS, -, hη⟩ := h.exists_trace
  have hS' : (T : ℝ) < S := by exact_mod_cast hS
  have hT : (0 : ℝ) < T := NNReal.coe_pos.2 h.pos
  exact ⟨S, ⟨h.contD, h.zeroD, hη, hT, hS', h.r_nonneg, fun h0 => h.visit h.blob.memR h0.ne',
    fun q hq => h.edge.free q (Or.inr hq)⟩, ⟨h.contD, h.zeroD, hη, hT, hS', h.l_nonpos,
    fun h0 => h.visit h.blob.memL h0.ne, fun q hq => h.edge.free q (Or.inl hq)⟩⟩

/-- No point strictly between two points of the trace is free. -/
theorem not_free {q : ℝ} (hl : l < q) (hr : q < r) (hq : (q : ℂ) ∉ a.track T) : ¬ IsFree (fillH (a.track T)) q := by
  obtain ⟨S, h1, h2⟩ := h.exists_rmax
  rw [← h.hullT]
  have h0 : q ≠ 0 := fun e => hq (e ▸ h.zero_mem)
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · exact h2.not_free h0 hl.le
  · exact h1.not_free h0 hr.le

theorem le_hi : a.W T ≤ hi (fillH (a.track T)) r := by
  obtain ⟨S, h1, h2⟩ := h.exists_rmax
  rw [← h.hullT, ← driver_T]; exact h1.le_hi

theorem lo_le : lo (fillH (a.track T)) l ≤ a.W T := by
  obtain ⟨S, h1, h2⟩ := h.exists_rmax
  rw [← h.hullT, ← driver_T]; exact h2.lo_le

/-- The tip at a real point is an edge. -/
theorem tip_eq {x : ℝ} (hx : a.η T = x) : 0 < x ∧ x = r ∧ hi (fillH (a.track T)) r = a.W T ∨
    x < 0 ∧ x = l ∧ lo (fillH (a.track T)) l = a.W T := by
  have hinj : ∀ v ∈ Ico (0 : ℝ) T, a.η v.toNNReal ≠ x := fun v hv e => by
    have hvu : v.toNNReal < T := (Real.toNNReal_lt_iff_lt_coe hv.1).2 hv.2
    exact hvu.ne (h.nice.inj ((ENNReal.coe_lt_coe.2 hvu).trans h.lt) h.lt (e.trans hx.symm))
  have hxT : (x : ℂ) ∈ a.track T := ⟨T, ⟨zero_le, le_rfl⟩, hx⟩
  obtain ⟨S, h1, h2⟩ := h.exists_rmax
  obtain ⟨s, hs⟩ := h.nice.simple.2.1 T h.pos h.lt (by rw [hx, ofReal_im])
  obtain ⟨-, hs1, hs2⟩ := hs
  -- the record is extreme
  have hre : (a.η T).re = x := by rw [hx, ofReal_re]
  have key : ∀ q : ℝ, (q : ℂ) ∈ a.track T → s.sign * q ≤ s.sign * x := by
    rintro q ⟨u, hu, huq⟩
    rcases hu.2.lt_or_eq with h3 | rfl
    · have := hs2 u h3 (by rw [huq, ofReal_im])
      rw [huq, hre, ofReal_re] at this
      exact this.le
    · rw [← hre, huq, ofReal_re]
  rw [hre] at hs1
  cases s with
  | right =>
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hs1
    have hxr : x = r := le_antisymm (h.blob.bd x hxT).2 (by simpa [Side.sign] using key r h.blob.memR)
    refine Or.inl ⟨hx0, hxr, ?_⟩
    rw [← h.hullT, ← driver_T]
    subst hxr
    exact h1.hi_eq hx0 (by simpa using hx) hinj
  | left =>
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hs1
    have hxl : x = l := le_antisymm (by simpa [Side.sign] using key l h.blob.memL) (h.blob.bd x hxT).1
    refine Or.inr ⟨hx0, hxl, ?_⟩
    rw [← h.hullT, ← driver_T]
    subst hxl
    exact h2.lo_eq hx0 (by simpa using hx) hinj

/-! ### The restarted word -/

theorem ready : (a.reword w T).ready := by
  obtain ⟨B, hB⟩ := h.nice.path
  exact N15_1M.ready_reword_of_path hB h.lt

theorem right_low {j : Fin w.right.length} (hj : w.xR j ≤ r) : a.toDrive.right w j T = hi (fillH (a.track T)) r := by
  obtain ⟨B, hB⟩ := h.nice.path
  obtain ⟨S, h1, h2⟩ := h.exists_rmax
  rw [(N4_6ForwardMarks.force_images_actual h.nice.contW hB h.lt).1 j, h1.low hj, h.hullT]

theorem right_high {j : Fin w.right.length} (hj : r < w.xR j) :
    a.toDrive.right w j T = bv (fillH (a.track T)) (w.xR j) := by
  obtain ⟨B, hB⟩ := h.nice.path
  obtain ⟨S, h1, h2⟩ := h.exists_rmax
  rw [(N4_6ForwardMarks.force_images_actual h.nice.contW hB h.lt).1 j, h1.high hj, h.hullT]

theorem left_low {j : Fin w.left.length} (hj : l ≤ w.xL j) : a.toDrive.left w j T = lo (fillH (a.track T)) l := by
  obtain ⟨B, hB⟩ := h.nice.path
  obtain ⟨S, h1, h2⟩ := h.exists_rmax
  rw [(N4_6ForwardMarks.force_images_actual h.nice.contW hB h.lt).2 j, h2.low hj, h.hullT]

theorem left_high {j : Fin w.left.length} (hj : w.xL j < l) :
    a.toDrive.left w j T = bv (fillH (a.track T)) (w.xL j) := by
  obtain ⟨B, hB⟩ := h.nice.path
  obtain ⟨S, h1, h2⟩ := h.exists_rmax
  rw [(N4_6ForwardMarks.force_images_actual h.nice.contW hB h.lt).2 j, h2.high hj, h.hullT]

omit h in
theorem heights_reword (a : Stage) (w : Word) (T : ℝ≥0) (k v : ℝ) : (a.reword w T).heights k v =
    if v < 0 then -(Real.pi / Real.sqrt k) * (1 + ∑ i ∈ Finset.univ.filter (fun i => v < a.toDrive.left w i T - a.W T), w.ρL i)
    else (Real.pi / Real.sqrt k) * (1 + ∑ i ∈ Finset.univ.filter (fun i => a.toDrive.right w i T - a.W T ≤ v), w.ρR i) := by
  unfold Word.heights forceBoundaryData
  simp only [Finset.sum_filter, N15_1M.xL_rw, N15_1M.xR_rw, N15_1M.ρL_rw, N15_1M.ρR_rw]
  rw [Fin.sum_congr' (fun i => if v < a.toDrive.left w i T - a.W T then w.ρL i else 0) N15_1M.length_left_rw,
    Fin.sum_congr' (fun i => if a.toDrive.right w i T - a.W T ≤ v then w.ρR i else 0) N15_1M.length_right_rw]

/-- The heights beyond the edges. -/
theorem heights_out {q : ℝ} (hq : q < l ∨ r < q) :
    (a.reword w T).heights k (bv (fillH (a.track T)) q - a.W T) = w.heights k q := by
  have hE := h.blob.edge
  rw [heights_reword]
  unfold Word.heights forceBoundaryData
  rcases hq with hq | hq
  · have h1 := hE.lt_lo hq
    have h2 := h.lo_le
    rw [ite_eq_left (by linarith), ite_eq_left (hq.trans_le h.l_nonpos)]
    congr 3
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_ge (w.xL i) l with h3 | h3
    · rw [h.left_high h3, sub_lt_sub_iff_right, hE.monoL.lt_iff_lt hq h3]
    · rw [h.left_low h3]
      exact ⟨fun _ => hq.trans_le h3, fun _ => by linarith⟩
  · have h1 := hE.hi_lt hq
    have h2 := h.le_hi
    rw [ite_eq_right (by linarith), ite_eq_right (h.r_nonneg.trans hq.le).not_gt]
    congr 3
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_ge r (w.xR i) with h3 | h3
    · rw [h.right_high h3, sub_le_sub_iff_right, hE.monoR.le_iff_le h3 hq]
    · rw [h.right_low h3]
      exact ⟨fun _ => h3.trans hq.le, fun _ => by linarith⟩

/-- The heights between the edges and zero. -/
theorem heights_mid_right {v : ℝ} (h0 : 0 < v) (hv : v < hi (fillH (a.track T)) r - a.W T) :
    (a.reword w T).heights k v = Real.pi / Real.sqrt k := by
  rw [heights_reword, ite_eq_right h0.not_gt, Finset.filter_false_of_mem, Finset.sum_empty, add_zero, mul_one]
  intro i _
  rcases lt_or_ge r (w.xR i) with h3 | h3
  · rw [h.right_high h3]
    have := h.blob.edge.hi_lt h3
    linarith
  · rw [h.right_low h3]; linarith

theorem heights_mid_left {v : ℝ} (h0 : v < 0) (hv : lo (fillH (a.track T)) l - a.W T < v) :
    (a.reword w T).heights k v = -(Real.pi / Real.sqrt k) := by
  rw [heights_reword, ite_eq_left h0, Finset.filter_false_of_mem, Finset.sum_empty, add_zero, mul_one]
  intro i _
  rcases lt_or_ge (w.xL i) l with h3 | h3
  · rw [h.left_high h3]
    have := h.blob.edge.lt_lo h3
    linarith
  · rw [h.left_low h3]; linarith

end Run

end IGBlueprint.Lib.N11_1FinStpHull
