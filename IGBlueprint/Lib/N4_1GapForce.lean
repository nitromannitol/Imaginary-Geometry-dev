import IGBlueprint.Lib.N4_1GapReal
import IGBlueprint.Lib.N4_1ImageRealChart
import IGBlueprint.Lib.N15_1Markov

/-! # Node 4.1, fact 6 (d): the force points of two stages with one history

`right_img`, `left_img`: the marks of a traced stage are the geometric images of the marks of its
word, up to and including the lifetime. So the restarted word is ordered (`reword_ordered`).

`right_corr`, `left_corr`: the chart of an `ImageChart` carries the image of a mark in the seen
interval to the image of its partner. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal
open QuantumZipper (fwdMap fwdHull IsForwardSol)
open InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Image

section Force

variable {w : Word} {a : Stage}

theorem to_life {F G : ℝ → ℝ} (hF : Continuous F) (hG : ContinuousOn G (Ici 0)) {t : ℝ≥0}
    {L : ℝ≥0∞} (ht : (t : ℝ≥0∞) ≤ L) (h0 : F 0 = G 0)
    (h : ∀ u : ℝ≥0, (u : ℝ≥0∞) < L → F u = G u) : F t = G t := by
  rcases eq_or_ne t 0 with rfl | hne
  · simpa using h0
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hne)
  have hE : EqOn F G (Ico (0 : ℝ) t) := fun u hu => by
    have hu' : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hu.1
    have hlt : u.toNNReal < t := by
      rw [← NNReal.coe_lt_coe, hu']
      exact hu.2
    have := h u.toNNReal ((ENNReal.coe_lt_coe.2 hlt).trans_le ht)
    rwa [hu'] at this
  have hsub : Icc (0 : ℝ) t ⊆ closure (Ico (0 : ℝ) t) := by rw [closure_Ico ht0.ne]
  exact hE.of_subset_closure hF.continuousOn (hG.mono fun u hu => hu.1)
    Ico_subset_Icc_self hsub ⟨ht0.le, le_rfl⟩

theorem right_img (h : Traced w a) (hw : w.ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life)
    (i : Fin w.right.length) :
    a.toDrive.right w i t = rightImg a.toDrive.realDriver (w.xR i) t := by
  have hW := realDriver_continuous h.frozen.1
  have key := to_life (F := fun u => a.toDrive.right w i u.toNNReal)
    (G := rightImg a.toDrive.realDriver (w.xR i))
    ((h.frozen.2.1 .right i).comp continuous_real_toNNReal) (continuousOn_rightImg hW _) ht ?_ ?_
  · simpa using key
  · rw [Real.toNNReal_zero, h.right i, rightImg_zero hW (realDriver_zero h.zero) (hw.2.2.2 i)]
  · intro u hu
    obtain ⟨v, hv, he⟩ := (h.transports u hu).2 i
    have h1 := (InteractingSLE.Certify2426.isRightForceImage_iff.1 hv).2.2.2 u
    rw [Real.toNNReal_coe, he ⟨bot_le, le_rfl⟩, h1]
    refine InteractingSLE.Sec7.Lemma71B.rightImg_congr hW u.coe_nonneg (fun r hr => ?_) _
    show a.W (min u r.toNNReal) = a.W r.toNNReal
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]

theorem left_img (h : Traced w a) (hw : w.ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life)
    (i : Fin w.left.length) :
    a.toDrive.left w i t = -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) t := by
  have hW : Continuous fun s => -a.toDrive.realDriver s := (realDriver_continuous h.frozen.1).neg
  have key := to_life (F := fun u => a.toDrive.left w i u.toNNReal)
    (G := fun u => -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) u)
    ((h.frozen.2.1 .left i).comp continuous_real_toNNReal) (continuousOn_rightImg hW _).neg ht ?_ ?_
  · simpa using key
  · rw [Real.toNNReal_zero, h.left i, rightImg_zero hW (by simp [realDriver_zero h.zero])
      (neg_nonneg.2 (hw.2.1 i)), neg_neg]
  · intro u hu
    obtain ⟨v, hv, he⟩ := (h.transports u hu).1 i
    have h1 := (InteractingSLE.Certify2426.isLeftForceImage_iff.1 hv).2.2.2 u
    rw [Real.toNNReal_coe, he ⟨bot_le, le_rfl⟩, h1]
    congr 1
    refine InteractingSLE.Sec7.Lemma71B.rightImg_congr hW u.coe_nonneg (fun r hr => ?_) _
    show -a.W (min u r.toNNReal) = -a.W r.toNNReal
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]

theorem realDriver_coe (a : Drive) (t : ℝ≥0) : a.realDriver t = a.W t := by
  simp [Drive.realDriver]

theorem reword_ordered (h : Traced w a) (hw : w.ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) :
    (a.reword w t).ordered := by
  have hW := realDriver_continuous h.frozen.1
  have hWn : Continuous fun s => -a.toDrive.realDriver s := hW.neg
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [N15_1M.xL_rw, N15_1M.xL_rw, left_img h hw ht, left_img h hw ht]
    have := rightImg_mono_index hWn t.coe_nonneg (neg_le_neg (hw.1
      (show Fin.cast N15_1M.length_left_rw i ≤ Fin.cast N15_1M.length_left_rw j from hij)))
    linarith
  · rw [N15_1M.xL_rw, left_img h hw ht]
    have := le_rightImg hWn (-w.xL (Fin.cast N15_1M.length_left_rw i)) t.coe_nonneg
    simp only [realDriver_coe] at this
    linarith
  · rw [N15_1M.xR_rw, N15_1M.xR_rw, right_img h hw ht, right_img h hw ht]
    have := rightImg_mono_index hW t.coe_nonneg (hw.2.2.1
      (show Fin.cast N15_1M.length_right_rw i ≤ Fin.cast N15_1M.length_right_rw j from hij))
    linarith
  · rw [N15_1M.xR_rw, right_img h hw ht]
    have := le_rightImg hW (w.xR (Fin.cast N15_1M.length_right_rw i)) t.coe_nonneg
    rw [realDriver_coe] at this
    linarith

end Force

/-! ### Two stages -/

/-- The data of fact 6. -/
structure Pair (N : Nest) (A B : Launch) (l r K : ℝ) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0)
    (f : ℝ≥0 → ℂ → ℂ) : Prop where
  hN : N.valid
  hA : A.valid N
  hB : B.valid N
  out : Outside N l r
  ta : Traced A.word a
  tb : Traced B.word b
  chart : ImageChart N A B l r K a b S s f

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

variable (P : Pair N A B l r K a b S s f)
include P

theorem Pair.setup : Setup N A B l r K a b S s f where
  chart := P.chart
  cw := P.ta.frozen.1
  w0 := P.ta.zero
  cW := P.tb.frozen.1
  W0 := P.tb.zero
  Al := (wall_signs P.hN P.hA P.out).1
  Ar := (wall_signs P.hN P.hA P.out).2
  Bl := (wall_signs P.hN P.hB P.out).1
  Br := (wall_signs P.hN P.hB P.out).2

theorem Pair.wa : Continuous a.toDrive.realDriver := realDriver_continuous P.ta.frozen.1
theorem Pair.wb : Continuous b.toDrive.realDriver := realDriver_continuous P.tb.frozen.1
theorem Pair.wa0 : a.toDrive.realDriver 0 = 0 := realDriver_zero P.ta.zero
theorem Pair.wb0 : b.toDrive.realDriver 0 = 0 := realDriver_zero P.tb.zero

theorem Pair.zero_mem : (0 : ℝ) ∈ Ioo l r :=
  ⟨P.out.1.2.trans P.hN.2.1.1, P.hN.2.1.2.1.trans P.out.2.1⟩

theorem Pair.mem_outer {x : ℝ} (hx : x ∈ Icc l r) : x ∈ Ioo N.outer.l N.outer.r :=
  ⟨P.out.1.1.trans_le hx.1, hx.2.trans_lt P.out.2.2⟩

theorem Pair.K_pos : 0 < K := by linarith [P.setup.one]

omit P in
theorem wall_lt {A : Launch} (hA : A.valid N) {x y : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r)
    (hy : y ∈ Ioo N.outer.l N.outer.r) (h : x < y) : A.wall x < A.wall y :=
  hA.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) h

omit P in
theorem wall_ne {A : Launch} (hA : A.valid N) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r)
    (h0 : (0 : ℝ) ∈ Ioo N.outer.l N.outer.r) (h : x ≠ 0) : A.wall x ≠ 0 := by
  rcases h.lt_or_gt with h | h
  · have := wall_lt hA hx h0 h
    rw [wall_origin hA] at this
    exact this.ne
  · have := wall_lt hA h0 hx h
    rw [wall_origin hA] at this
    exact this.ne'

/-- The same flat points are swallowed. -/
theorem Pair.exposed_iff {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Icc l r) (h0 : x ≠ 0) :
    a.toDrive.exposed (A.wall x) t ↔ b.toDrive.exposed (B.wall x) (s t) := by
  have hz := P.mem_outer (Ioo_subset_Icc_self P.zero_mem)
  have hx' := P.mem_outer hx
  have hull := P.chart.hull t ht
  unfold Drive.exposed
  rw [alive_iff P.wa P.wa0 t.coe_nonneg (wall_ne P.hA hx' hz h0),
    alive_iff P.wb P.wb0 (s t).coe_nonneg (wall_ne P.hB hx' hz h0)]
  exact ⟨off_closure_transfer P.hN P.hA P.hB (fun z hz => hz.1) hull hx',
    off_closure_transfer P.hN P.hB P.hA (fun z hz => hz.1) (fun z hz => (hull z hz).symm) hx'⟩

omit P in
theorem flow_re (a : Stage) (t : ℝ≥0) (z : ℂ) :
    (flow a t z).re = (fwdMap a.toDrive.realDriver t z).re + a.W t := by
  simp [flow, Drive.centered]

theorem Pair.flow_real {t : ℝ≥0} {x : ℝ} (h : a.toDrive.exposed x t) :
    flow a t x = ((flow a t x).re : ℂ) := by
  have := (real_flow P.wa P.wa0 h ⟨t.coe_nonneg, le_rfl⟩).1
  refine Complex.ext rfl ?_
  simpa [flow, Drive.centered] using this

theorem Pair.ends_exposed {t : ℝ≥0} (ht : t ≤ S) :
    a.toDrive.exposed (A.wall l) t ∧ a.toDrive.exposed (A.wall r) t := by
  have h : ∀ {x : ℝ}, a.toDrive.exposed x S → a.toDrive.exposed x t := fun ⟨u, hu⟩ =>
    ⟨u, QuantumZipper.isForwardSol_restrict hu t.coe_nonneg (NNReal.coe_le_coe.2 ht)⟩
  exact ⟨h (P.chart.ends l (Or.inl rfl)).1, h (P.chart.ends r (Or.inr rfl)).1⟩

theorem Pair.flow_seen {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Icc l r)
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

omit P in
/-- The flow of the points of the outer cap converges to the real flow at an unswallowed point. -/
theorem tendsto_flow {A : Launch} {a : Stage} (hN : N.valid) (hA : A.valid N) {x : ℝ}
    (hx : x ∈ Ioo N.outer.l N.outer.r) {t : ℝ≥0} (h : a.toDrive.exposed (A.wall x) t)
    (hoff : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), localCoord A.embed z ∉ a.toDrive.hull t) :
    Tendsto (fun z => flow a t (localCoord A.embed z)) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝 (flow a t (A.wall x))) := by
  obtain ⟨u, hu⟩ := h
  have hT := tendsto_local hN hA hx
  refine (N4_5ZH.tendsto_fwdMap t.coe_nonneg hu (hT.mono_right nhdsWithin_le_nhds) ?_).add_const _
  filter_upwards [hoff, hT self_mem_nhdsWithin] with z h1 h2
  exact N4_5ZH.alive_of_not_hull t.coe_nonneg ⟨h2, h1⟩

omit P in
theorem eventually_off {A : Launch} {a : Stage} (hW : Continuous a.toDrive.realDriver)
    (hN : N.valid) (hA : A.valid N) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) {t : ℝ≥0}
    (h : a.toDrive.exposed (A.wall x) t) :
    ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), localCoord A.embed z ∉ a.toDrive.hull t := by
  have h1 := InteractingSLE.RealContact.Term.notMem_closure_fwdHull_of_alive hW t.coe_nonneg h
  exact ((tendsto_local hN hA hx).mono_right nhdsWithin_le_nhds).eventually
    (Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds h1)
      fun z hz h => hz (subset_closure h))

/-- **The chart carries the real flow of `a` to the real flow of `b`.** -/
theorem Pair.chart_real {t : ℝ≥0} (ht : t ≤ S) {x : ℝ} (hx : x ∈ Icc l r) (h0 : x ≠ 0)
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

end IGBlueprint.Lib.N4_1Gap
