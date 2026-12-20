import IGBlueprint.Lib.N4_5ZJ
import IGBlueprint.Lib.N2_5
import InteractingSLE.Spec.Supplement.LPProbReflect
import InteractingSLE.Spec.Supplement.CounterflowSeedGerm
import InteractingSLE.Spec.Supplement.RLCG8DetApproach

/-!
# Node 4.5, the jump limits (d): the same-side force points off the base

* `visit`: a real point of sign `σ` that is no longer alive at time `s` has been visited at or
  beyond it by time `s`.
* **`alive_far`**: a real point beyond the base stays alive before the closing time: the exit is
  a new record (SimpleStage), and a visit beyond the exit would precede it.
* `far_right` / `far_left`: the jumps of such points tend to `⊤` / `⊥`.
* `entry_real`, `bval_cont0`: the entry is real and the chart and the boundary values are
  continuous at `0`.
* **`right_inf_eq` / `left_sup_eq`**: for a force point before the base, the image
  `V − W = inf {Re f_s(y) : y > x alive}` equals `b_s(0)`: every alive `y > x` lies beyond the entry
  (which is visited before `s`), and the base values approach `b_s(0)`.
* `start_right` / `start_left`: the jumps of such points are eventually `0`.
* **`flowData6`**: condition (d) of node 4.5 from the premises of `FrozenValue`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ZK

open IGBlueprint IGBlueprint.Lib.N4_5W IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZH
  IGBlueprint.Lib.N4_5ZI IGBlueprint.Lib.N4_5ZJ
open QuantumZipper (fwdMap fwdHull IsForwardSol)

local notation "QH" => QuantumZipper.H
local notation "QHb" => QuantumZipper.Hbar

variable {a : Stage} {p : Pocket}

/-! ### Visits -/

theorem eta_cont (hgen : a.generated) : Continuous a.η :=
  IGBlueprint.Lib.N4_3Start.eta_continuous hgen

/-- The filter of times before the closing time lies before the lifetime. -/
theorem lc_life (hp : p.ofChord a.path) (hgen : a.generated) :
    ∀ᶠ s : ℝ≥0 in lc a p, (s : ℝ≥0∞) < a.life := by
  have hlt : ∀ᶠ s : ℝ≥0 in lc a p, (s : ℝ≥0∞) < closeTime a p :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  exact hlt.mono fun s hs => lt_life hp hgen hs

/-- **A swallowed point was visited at or beyond it**, for a trace generating up to a horizon
`ζ` and a time before `ζ` (Leo's `exists_visit_of_isSwallowedBy` at a finite horizon). -/
theorem exists_visit_lt {w : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hγ : InteractingSLE.IsGeneratingTrace w ζ γ) (hw : Continuous w) (hw0 : w 0 = 0) {x : ℝ}
    (hx : 0 < x) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < ζ)
    (hs : InteractingSLE.ZhanGT4.IsSwallowedBy (fun s : ℝ => w s.toNNReal) x T) :
    ∃ s : ℝ≥0, s ≤ T ∧ ∃ r : ℝ, x ≤ r ∧ γ s = r := by
  by_contra hno
  push Not at hno
  obtain ⟨b, hTb, hbζ⟩ := exists_between hT
  have hbtop : b ≠ ⊤ := ne_top_of_lt hbζ
  have ht₂ : ENNReal.ofReal b.toReal < ζ := by rw [ENNReal.ofReal_toReal hbtop]; exact hbζ
  have hTt : (T : ℝ) < b.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hbtop).2 hTb
    simpa using this
  have hal := InteractingSLE.Sec7.Lemma76E.alive_of_trace_off hγ hw.continuousOn hw0 ht₂
    (t := T) hTt hx hno
  have hfc := InteractingSLE.continuous_frozenDrive_of_lt hw.continuousOn ht₂
  have hs' : InteractingSLE.ZhanGT4.IsSwallowedBy (InteractingSLE.frozenDrive w b.toReal) x T :=
    InteractingSLE.LP.LP4HB.isSwallowedBy_congr (fun r hr =>
      (InteractingSLE.frozenDrive_eq ⟨hr.1, hr.2.trans hTt.le⟩).symm) hs
  exact hs' ⟨_, InteractingSLE.WangWu.isForwardSol_of_alive hfc hal⟩

/-- **A real point of the trace is no longer alive later**, before the lifetime (Leo's
`not_alive_of_real_visit` at a finite horizon). -/
theorem not_alive_lt (hgen : a.generated) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    (hW0 : a.W 0 = 0) {t T : ℝ≥0} (htT : t < T) (hTl : (T : ℝ≥0∞) < a.life) {y : ℝ}
    (hy : a.η t = y) : ¬ ∃ v, IsForwardSol (fun s : ℝ => a.W s.toNNReal) (y : ℂ) T v := by
  rintro ⟨v, hv⟩
  obtain ⟨δ, hδ, hnot⟩ := InteractingSLE.GB7a.exists_ball_notMem_fwdHull hW T.coe_nonneg hv
  have hev : ∀ᶠ s in 𝓝[>] t, a.η s ∈ ball (y : ℂ) δ :=
    (hy ▸ (eta_cont hgen).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      |>.eventually (ball_mem_nhds _ hδ)
  obtain ⟨b, htb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hmin : ((min b T : ℝ≥0) : ℝ≥0∞) < a.life :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) hTl
  obtain ⟨s, hs, hsH⟩ := InteractingSLE.Supp9D.exists_mem_H_of_isGeneratingTrace hgen.1
    (continuous_drv hW).continuousOn hW0 (lt_min htb htT) hmin
  have hdist : ‖a.η s - y‖ < δ := by
    have hb : a.η s ∈ ball (y : ℂ) δ :=
      hsub (show s ∈ Ioo t b from ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
    simpa only [mem_ball, dist_eq_norm] using hb
  have hsT : s ≤ T := (hs.2.trans_le (min_le_right _ _)).le
  have hsK := IGBlueprint.Lib.N4_5ZD.mem_hull_of_trace hgen
    (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsT) hTl) ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩ hsH
  exact hnot _ hdist (QuantumZipper.fwdHull_mono.1 (show (s : ℝ) ≤ T from hsT) hsK)

/-- **A real point no longer alive has been visited at or beyond it.** -/
theorem visit (hgen : a.generated) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    (hW0 : a.W 0 = 0) (q : Side) {x : ℝ} (hx : 0 < q.sign * x) {s : ℝ≥0}
    (hsl : (s : ℝ≥0∞) < a.life)
    (hn : ¬ ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (x : ℂ) s u) :
    ∃ s' ≤ s, ∃ r : ℝ, q.sign * x ≤ q.sign * r ∧ a.η s' = r := by
  cases q
  · simp only [Side.sign, neg_mul, one_mul, neg_pos, neg_le_neg_iff] at hx ⊢
    have hn' : ¬ ∃ u, IsForwardSol (fun r : ℝ => (-a.W) r.toNNReal) ((-x : ℝ) : ℂ) s u := by
      rintro ⟨u, hu⟩
      apply hn
      refine ⟨fun t => -u t, ?_⟩
      have hu' := QuantumZipper.RS.isForwardSol_neg hu
      simpa [Complex.ofReal_neg] using hu'
    obtain ⟨s', hs', r, hr, hsr⟩ := exists_visit_lt
      (InteractingSLE.LP.isGeneratingTrace_reflect hgen.1) (continuous_drv hW).neg
      (by simp [hW0]) (neg_pos.2 hx) hsl hn'
    refine ⟨s', hs', -r, by linarith, ?_⟩
    have := congrArg InteractingSLE.LP.reflectC hsr
    rw [InteractingSLE.LP.reflectC_reflectC] at this
    rw [this]
    simp [InteractingSLE.LP.reflectC]
  · simp only [Side.sign, one_mul] at hx ⊢
    exact exists_visit_lt hgen.1 (continuous_drv hW) hW0 hx hsl hn

/-! ### Points beyond the base stay alive -/

theorem exit_ne_pole (hp : p.ofChord a.path) {x : ℝ}
    (hfar : ∀ y ∈ p.side.ray, p.side.sign * hR p y < p.side.sign * x) : p.exit ≠ pole := by
  intro he
  have ht := tendsto_exit hp
  rw [he] at ht
  have hO : IsOpen ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) |x|)ᶜ) :=
    OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
  have hev : ∀ᶠ y : ℝ in atTop, p.chart (realPt (p.side.sign * y)) ∈
      ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) |x|)ᶜ) := ht (hO.mem_nhds fun h => by
    obtain ⟨z, -, hz⟩ := h; exact OnePoint.coe_ne_infty z hz)
  obtain ⟨y, hy, hy0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hyr : p.side.sign * y ∈ p.side.ray := by
    show 0 < p.side.sign * (p.side.sign * y)
    rw [← mul_assoc, sign_sq, one_mul]; exact hy0
  obtain ⟨hb, hbr⟩ := base_pt hp hyr
  apply hy
  rw [hb]
  refine ⟨(hR p (p.side.sign * y) : ℂ), ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hfar _ hyr
  have h2 : 0 < p.side.sign * hR p (p.side.sign * y) := hbr
  have e : |hR p (p.side.sign * y)| = p.side.sign * hR p (p.side.sign * y) := by
    rw [← abs_of_pos h2, abs_mul, abs_sign, one_mul]
  rw [e]
  exact h1.le.trans ((le_abs_self _).trans (by rw [abs_mul, abs_sign, one_mul]))

theorem exit_data (hp : p.ofChord a.path) (hgen : a.generated)
    (hne : p.exit ≠ pole) {x : ℝ}
    (hfar : ∀ y ∈ p.side.ray, p.side.sign * hR p y < p.side.sign * x) :
    (a.η (closeTime a p).toNNReal).im = 0 ∧ 0 ≤ p.side.sign * (a.η (closeTime a p).toNNReal).re ∧
      p.side.sign * (a.η (closeTime a p).toNNReal).re ≤ p.side.sign * x := by
  obtain ⟨hT, -⟩ := closeTime_spec hp hgen hne
  set T := (closeTime a p).toNNReal
  have hv : value p.exit = a.η T := by rw [← hT]; rfl
  have ht : Tendsto (fun y : ℝ => value (p.chart (realPt (p.side.sign * y)))) atTop
      (𝓝 (a.η T)) := by
    rw [← hv]
    exact (IGBlueprint.Lib.N4_5.continuousAt_value hne).tendsto.comp (tendsto_exit hp)
  have hray : ∀ y : ℝ, 0 < y → p.side.sign * y ∈ p.side.ray := fun y hy => by
    show 0 < p.side.sign * (p.side.sign * y)
    rw [← mul_assoc, sign_sq, one_mul]; exact hy
  have heq : ∀ᶠ y : ℝ in atTop, value (p.chart (realPt (p.side.sign * y))) =
      ((hR p (p.side.sign * y) : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [(base_pt hp (hray y hy)).1]; rfl
  have ht' := ht.congr' heq
  have him : Tendsto (fun y : ℝ => (((hR p (p.side.sign * y) : ℝ) : ℂ)).im) atTop
      (𝓝 (a.η T).im) := (Complex.continuous_im.tendsto _).comp ht'
  have hre : Tendsto (fun y : ℝ => p.side.sign * hR p (p.side.sign * y)) atTop
      (𝓝 (p.side.sign * (a.η T).re)) := by
    have := (Complex.continuous_re.tendsto _).comp ht'
    exact this.const_mul _
  simp only [Complex.ofReal_im] at him
  refine ⟨(tendsto_nhds_unique tendsto_const_nhds him).symm, ?_, ?_⟩
  · refine ge_of_tendsto hre ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact (base_pt hp (hray y hy)).2.le
  · refine le_of_tendsto hre ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact (hfar _ (hray y hy)).le

/-- **A real point beyond the base stays alive before the closing time.** -/
theorem alive_far (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {x : ℝ}
    (hfar : ∀ y ∈ p.side.ray, p.side.sign * hR p y < p.side.sign * x) :
    ∀ᶠ s : ℝ≥0 in lc a p, ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (x : ℂ) s u := by
  have hne := exit_ne_pole hp hfar
  obtain ⟨hT, -⟩ := closeTime_spec hp hgen hne
  obtain ⟨-, -, hle⟩ := exit_data hp hgen hne hfar
  have hv : value p.exit = a.η (closeTime a p).toNNReal := by rw [← hT]; rfl
  rw [← hv] at hle
  have hlt : ∀ᶠ s : ℝ≥0 in lc a p, (s : ℝ≥0∞) < closeTime a p :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  filter_upwards [hlt] with s hsc
  by_contra hn
  have hx : 0 < p.side.sign * x :=
    lt_trans (base_pt hp (sign_mem_ray p.side)).2 (hfar _ (sign_mem_ray p.side))
  obtain ⟨s', hs', r, hr, hsr⟩ := visit hgen hW hW0 p.side hx (lt_life hp hgen hsc) hn
  have hrec := IGBlueprint.Lib.N4_5ZF.recAt_of_good hp hgen hs hl hne s'
    (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs') hsc) (by rw [hsr]; exact Complex.ofReal_im r)
    (by rw [hsr, Complex.ofReal_re]; linarith)
  rw [hsr, Complex.ofReal_re] at hrec
  linarith

/-! ### The limits beyond the base -/

theorem tendsto_top_pos {ι : Type*} {l : Filter ι} {j : ι → ℝ} {ψ : ι → ℝ → ℝ}
    (hψ : ∀ Y, Tendsto (fun i => ψ i Y) l (𝓝 Y)) (hge : ∀ Y, 0 < Y → ∀ᶠ i in l, ψ i Y ≤ j i) :
    Tendsto (fun i => ((j i : ℝ) : EReal)) l (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro b
  have hY : b < max b 0 + 1 := by linarith [le_max_left b 0]
  filter_upwards [hge (max b 0 + 1) (by positivity), (hψ _).eventually (lt_mem_nhds hY)]
    with i h1 h2
  exact EReal.coe_lt_coe_iff.2 (lt_of_lt_of_le h2 h1)

theorem tendsto_bot_neg {ι : Type*} {l : Filter ι} {j : ι → ℝ} {ψ : ι → ℝ → ℝ}
    (hψ : ∀ Y, Tendsto (fun i => ψ i Y) l (𝓝 Y)) (hle : ∀ Y, Y < 0 → ∀ᶠ i in l, j i ≤ ψ i Y) :
    Tendsto (fun i => ((j i : ℝ) : EReal)) l (𝓝 ⊥) := by
  rw [EReal.tendsto_nhds_bot_iff_real]
  intro b
  have hY : min b 0 - 1 < b := by linarith [min_le_left b 0]
  filter_upwards [hle (min b 0 - 1) (by linarith [min_le_right b 0]),
    (hψ _).eventually (gt_mem_nhds hY)] with i h1 h2
  exact EReal.coe_lt_coe_iff.2 (lt_of_le_of_lt h1 h2)

theorem xR_nonneg {w : Word} (htr : a.toDrive.transports w) (hl : 0 < a.life)
    (i : Fin w.right.length) :
    0 ≤ w.xR i := by
  obtain ⟨v, hv, -⟩ := (htr 0 (by rw [ENNReal.coe_zero]; exact hl)).2 i
  exact hv.2.2.1

theorem xL_nonpos {w : Word} (htr : a.toDrive.transports w) (hl : 0 < a.life)
    (i : Fin w.left.length) :
    w.xL i ≤ 0 := by
  obtain ⟨v, hv, -⟩ := (htr 0 (by rw [ENNReal.coe_zero]; exact hl)).1 i
  exact hv.2.2.1

/-- **A right point beyond the base of a right pocket**: its jump tends to `⊤`. -/
theorem far_right (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {w : Word}
    (htr : a.toDrive.transports w) (hsd : p.side = .right) (i : Fin w.right.length)
    (hfar : ∀ x ∈ p.side.ray, p.side.sign * hR p x < p.side.sign * max 0 (w.xR i)) :
    Tendsto (Jr w a p (Sum.inr (Sum.inr i))) (lc a p) (𝓝 ⊤) := by
  rw [max_eq_right (xR_nonneg htr (IGBlueprint.Lib.N4_5ZF.life_pos hp hgen) i)] at hfar
  have hal := alive_far hp hgen hs hl hW hW0 hfar
  refine tendsto_top_pos (ψ := fun s Y => lamF a p s * bval a p s Y + muF a p s)
    (psi_lim hp hgen hs hl hW hW0) fun Y hY => ?_
  have hYr : Y ∈ p.side.ray := by show 0 < p.side.sign * Y; rw [hsd, Side.sign, one_mul]; exact hY
  have hlt' : hR p Y < w.xR i := by
    have := hfar Y hYr; rw [hsd, Side.sign, one_mul, one_mul] at this; exact this
  filter_upwards [hal, bval_base hp hgen hs hl hW hW0 hYr, lam_pos hp hgen hs hl hW hW0,
    lc_life hp hgen] with s ⟨v, hv⟩ ⟨u, hu, hb⟩ hlam hsl
  have hor := QuantumZipper.F1.isForwardSol_lt_of_lt s.coe_nonneg hlt' hu hv s
    ⟨s.coe_nonneg, le_rfl⟩
  have hV := right_eq a w htr hsl i ⟨v, hv⟩
  rw [QuantumZipper.ASep.fwdMap_eq_any hv ⟨s.coe_nonneg, le_rfl⟩] at hV
  show lamF a p s * bval a p s Y + muF a p s ≤ lamF a p s * max 0 (a.toDrive.right w i s - a.W s)
    + muF a p s
  have : bval a p s Y ≤ max 0 (a.toDrive.right w i s - a.W s) := by
    rw [hb, hV]; exact hor.le.trans (le_max_right _ _)
  have := mul_le_mul_of_nonneg_left this hlam.le
  linarith

/-- **A left point beyond the base of a left pocket**: its jump tends to `⊥`. -/
theorem far_left (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {w : Word}
    (htr : a.toDrive.transports w) (hsd : p.side = .left) (i : Fin w.left.length)
    (hfar : ∀ x ∈ p.side.ray, p.side.sign * hR p x < p.side.sign * min 0 (w.xL i)) :
    Tendsto (Jr w a p (Sum.inr (Sum.inl i))) (lc a p) (𝓝 ⊥) := by
  rw [min_eq_right (xL_nonpos htr (IGBlueprint.Lib.N4_5ZF.life_pos hp hgen) i)] at hfar
  have hal := alive_far hp hgen hs hl hW hW0 hfar
  refine tendsto_bot_neg (ψ := fun s Y => lamF a p s * bval a p s Y + muF a p s)
    (psi_lim hp hgen hs hl hW hW0) fun Y hY => ?_
  have hYr : Y ∈ p.side.ray := by show 0 < p.side.sign * Y; rw [hsd, Side.sign]; linarith
  have hlt' : w.xL i < hR p Y := by
    have := hfar Y hYr; rw [hsd, Side.sign] at this; linarith
  filter_upwards [hal, bval_base hp hgen hs hl hW hW0 hYr, lam_pos hp hgen hs hl hW hW0,
    lc_life hp hgen] with s ⟨v, hv⟩ ⟨u, hu, hb⟩ hlam hsl
  have hor := QuantumZipper.F1.isForwardSol_lt_of_lt s.coe_nonneg hlt' hv hu s
    ⟨s.coe_nonneg, le_rfl⟩
  have hV := left_eq a w htr hsl i ⟨v, hv⟩
  rw [QuantumZipper.ASep.fwdMap_eq_any hv ⟨s.coe_nonneg, le_rfl⟩] at hV
  show lamF a p s * min 0 (a.toDrive.left w i s - a.W s) + muF a p s ≤
    lamF a p s * bval a p s Y + muF a p s
  have : min 0 (a.toDrive.left w i s - a.W s) ≤ bval a p s Y := by
    rw [hb, hV]; exact (min_le_right _ _).trans hor.le
  have := mul_le_mul_of_nonneg_left this hlam.le
  linarith

/-! ### The entry and continuity at `0` -/

theorem ray_neBot (q : Side) : (𝓝[q.ray] (0 : ℝ)).NeBot := by
  cases q
  · have e : Side.left.ray = Iio 0 := by
      ext x; show 0 < Side.left.sign * x ↔ x < 0; rw [Side.sign]
      constructor <;> intro h <;> linarith
    rw [e]; infer_instance
  · have e : Side.right.ray = Ioi 0 := by
      ext x; show 0 < Side.right.sign * x ↔ 0 < x; rw [Side.sign, one_mul]
    rw [e]; infer_instance

/-- **The entry is real**, and the chart is continuous at `0`. -/
theorem entry_real (hp : p.ofChord a.path) (hne : p.chart (realPt 0) ≠ pole) :
    value (p.chart (realPt 0)) = ((hR p 0 : ℝ) : ℂ) ∧ Tendsto (hR p) (𝓝 0) (𝓝 (hR p 0)) := by
  have hcont : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have h1 : ContinuousWithinAt (fun x : ℝ => p.chart (realPt x)) univ 0 :=
    (hcont _ (realPt_mem_cl 0)).comp continuous_realPt.continuousWithinAt
      fun x _ => realPt_mem_cl x
  have hF : ContinuousAt (fun x : ℝ => value (p.chart (realPt x))) 0 :=
    (IGBlueprint.Lib.N4_5.continuousAt_value hne).comp
      (f := fun x : ℝ => p.chart (realPt x)) (continuousWithinAt_univ _ _ |>.1 h1)
  have him : (value (p.chart (realPt 0))).im = 0 := by
    have := ray_neBot p.side
    have ht : Tendsto (fun x : ℝ => (value (p.chart (realPt x))).im) (𝓝[p.side.ray] 0)
        (𝓝 (value (p.chart (realPt 0))).im) :=
      ((Complex.continuous_im.continuousAt.comp hF).tendsto).mono_left nhdsWithin_le_nhds
    have hz : ∀ᶠ x in 𝓝[p.side.ray] (0 : ℝ), (value (p.chart (realPt x))).im = 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [(base_pt hp hx).1]; exact Complex.ofReal_im _
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hz.mono fun x h => h.symm))
  refine ⟨Complex.ext (by simp [hR]) (by simp [him]), ?_⟩
  exact (Complex.continuous_re.continuousAt.comp hF).tendsto

/-- **The boundary values are continuous at `0`.** -/
theorem bval_cont0 (hp : p.ofChord a.path) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    {s : ℝ≥0} {R : ℝ} (hR1 : 1 < R)
    (hout : ∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ))
    (hBL : ∀ x : ℝ, |x| < R → ∃ v : ℝ, Tendsto (fun z =>
      fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
        (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ))) :
    Tendsto (fun x => bval a p s x) (𝓝 0) (𝓝 (bval a p s 0)) := by
  obtain ⟨ψ, hlam, heq, hU⟩ := flow_univ a p hp hW s hR1 hout hBL
  have hR0 : 0 < R := by linarith
  have hc : ContinuousAt (fun x : ℝ => ψ x) 0 := by
    have h1 := hU.2.2.2.1 ((0 : ℝ) : ℂ) ⟨by show 0 ≤ ((0 : ℝ) : ℂ).im; simp, by simpa using hR0⟩
    have h2 := h1.comp Complex.continuous_ofReal.continuousWithinAt
      (s := ball (0 : ℝ) R) fun y hy => ⟨by show 0 ≤ (y : ℂ).im; simp, by
        rw [mem_ball, dist_zero_right, Complex.norm_real]; simpa using hy⟩
    exact h2.continuousAt (ball_mem_nhds 0 hR0)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), bval a p s x = ((ψ x).re - muF a p s) / lamF a p s := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hR0] with x hx
    have hx' : |x| < R := by simpa using hx
    rw [← psi_re hBL heq hU hx']
    field_simp
    ring
  have hc2 : ContinuousAt (fun x : ℝ => ((ψ x).re - muF a p s) / lamF a p s) 0 :=
    ((Complex.continuous_re.continuousAt.comp hc).sub continuousAt_const).div_const _
  have e := hev.self_of_nhds
  rw [e]
  exact hc2.tendsto.congr' (hev.mono fun x h => h.symm)

/-! ### Force points before the base -/

/-- The right force image as an infimum of real forward values. -/
theorem right_sub {w : Word} (htr : a.toDrive.transports w) {s : ℝ≥0}
    (hsl : (s : ℝ≥0∞) < a.life) (i : Fin w.right.length) :
    a.toDrive.right w i s - a.W s = sInf {c : ℝ | ∃ y : ℝ, w.xR i < y ∧
      (∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (y : ℂ) s u) ∧
      c = (fwdMap (fun r : ℝ => a.W r.toNNReal) s y).re} := by
  obtain ⟨v, hv, heq⟩ := (htr s hsl).2 i
  rw [heq ⟨bot_le, le_rfl⟩, hv.2.2.2 s]
  have e1 : a.toDrive.stopW s s = a.W s := by simp [Drive.stopW]
  rw [e1, add_sub_cancel_left]
  congr 1
  ext c
  constructor
  · rintro ⟨y, hy, ⟨u, hu⟩, rfl⟩
    refine ⟨y, hy, ⟨u, QuantumZipper.B5.isForwardSol_of_eqOn hu fun r hr =>
      (stop_agree a s r hr).symm⟩, ?_⟩
    exact congrArg Complex.re
      (InteractingSLE.fwdMap_eq_of_eqOn s.coe_nonneg fun r hr => (stop_agree a s r hr).symm)
  · rintro ⟨y, hy, ⟨u, hu⟩, rfl⟩
    refine ⟨y, hy, ⟨u, QuantumZipper.B5.isForwardSol_of_eqOn hu (stop_agree a s)⟩, ?_⟩
    exact congrArg Complex.re (InteractingSLE.fwdMap_eq_of_eqOn s.coe_nonneg (stop_agree a s))

/-- The left force image as a supremum of real forward values. -/
theorem left_sub {w : Word} (htr : a.toDrive.transports w) {s : ℝ≥0}
    (hsl : (s : ℝ≥0∞) < a.life) (i : Fin w.left.length) :
    a.toDrive.left w i s - a.W s = sSup {c : ℝ | ∃ y : ℝ, y < w.xL i ∧
      (∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (y : ℂ) s u) ∧
      c = (fwdMap (fun r : ℝ => a.W r.toNNReal) s y).re} := by
  obtain ⟨v, hv, heq⟩ := (htr s hsl).1 i
  rw [heq ⟨bot_le, le_rfl⟩, hv.2.2.2 s]
  have e1 : a.toDrive.stopW s s = a.W s := by simp [Drive.stopW]
  rw [e1, add_sub_cancel_left]
  congr 1
  ext c
  constructor
  · rintro ⟨y, hy, ⟨u, hu⟩, rfl⟩
    refine ⟨y, hy, ⟨u, QuantumZipper.B5.isForwardSol_of_eqOn hu fun r hr =>
      (stop_agree a s r hr).symm⟩, ?_⟩
    exact congrArg Complex.re
      (InteractingSLE.fwdMap_eq_of_eqOn s.coe_nonneg fun r hr => (stop_agree a s r hr).symm)
  · rintro ⟨y, hy, ⟨u, hu⟩, rfl⟩
    refine ⟨y, hy, ⟨u, QuantumZipper.B5.isForwardSol_of_eqOn hu (stop_agree a s)⟩, ?_⟩
    exact congrArg Complex.re (InteractingSLE.fwdMap_eq_of_eqOn s.coe_nonneg (stop_agree a s))

theorem base_fwd (hp : p.ofChord a.path) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    (hW0 : a.W 0 = 0) {s : ℝ≥0}
    (hout : ∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ))
    {x : ℝ} (hx : x ∈ p.side.ray) :
    ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (hR p x : ℂ) s u ∧
      bval a p s x = (fwdMap (fun r : ℝ => a.W r.toNNReal) s (hR p x)).re := by
  obtain ⟨u, hu, hb⟩ := bval_base_at hp hW hW0 hout hx
  exact ⟨u, hu, by rw [hb, QuantumZipper.ASep.fwdMap_eq_any hu ⟨s.coe_nonneg, le_rfl⟩]⟩

/-- **The infimum for a right point before the base is `b_s(0)`.** -/
theorem right_inf_eq (hp : p.ofChord a.path) (hgen : a.generated)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (hsd : p.side = .right)
    {s te : ℝ≥0} (hte : te < s) (hsl : (s : ℝ≥0∞) < a.life) (hη : a.η te = ((hR p 0 : ℝ) : ℂ))
    (hcont : Tendsto (hR p) (𝓝 0) (𝓝 (hR p 0)))
    (hbc : Tendsto (fun x => bval a p s x) (𝓝 0) (𝓝 (bval a p s 0)))
    (hout : ∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ))
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hst : ∀ y ∈ p.side.ray, x₀ < hR p y) :
    sInf {c : ℝ | ∃ y : ℝ, x₀ < y ∧
      (∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (y : ℂ) s u) ∧
      c = (fwdMap (fun r : ℝ => a.W r.toNNReal) s y).re} = bval a p s 0 := by
  have hray : ∀ x : ℝ, 0 < x → x ∈ p.side.ray := fun x hx => by
    show 0 < p.side.sign * x; rw [hsd, Side.sign, one_mul]; exact hx
  have hdead : ¬ ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) ((hR p 0 : ℝ) : ℂ) s u :=
    not_alive_lt hgen hW hW0 hte hsl hη
  have hgt : ∀ y : ℝ, x₀ < y → (∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (y : ℂ) s u) →
      hR p 0 < y := by
    intro y hy hal
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · exact hdead (IGBlueprint.Lib.N2_5.exposed_of_lt a.toDrive (continuous_drv hW)
        (by rw [hW0]; linarith) h hal)
    · rw [h] at hal; exact hdead hal
  have hbc' := hbc.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨u, hu, -⟩ := base_fwd hp hW hW0 hout (hray 1 one_pos)
    exact ⟨_, hR p 1, hst 1 (hray 1 one_pos), ⟨u, hu⟩, rfl⟩
  · rintro c ⟨y, hy, hal, rfl⟩
    have hmy := hgt y hy hal
    obtain ⟨v, hv⟩ := hal
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), hR p x < y :=
      (hcont.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hmy)
    refine le_of_tendsto hbc' ?_
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
    obtain ⟨u, hu, hb⟩ := base_fwd hp hW hW0 hout (hray x hx0)
    rw [hb, QuantumZipper.ASep.fwdMap_eq_any hu ⟨s.coe_nonneg, le_rfl⟩,
      QuantumZipper.ASep.fwdMap_eq_any hv ⟨s.coe_nonneg, le_rfl⟩]
    exact (QuantumZipper.F1.isForwardSol_lt_of_lt s.coe_nonneg hx hu hv s
      ⟨s.coe_nonneg, le_rfl⟩).le
  · intro w' hw'
    obtain ⟨x, hx, hx0⟩ := ((hbc'.eventually (gt_mem_nhds hw')).and self_mem_nhdsWithin).exists
    obtain ⟨u, hu, hb⟩ := base_fwd hp hW hW0 hout (hray x hx0)
    exact ⟨_, ⟨hR p x, hst x (hray x hx0), ⟨u, hu⟩, rfl⟩, by rw [← hb]; exact hx⟩

/-- **The supremum for a left point before the base is `b_s(0)`.** -/
theorem left_sup_eq (hp : p.ofChord a.path) (hgen : a.generated)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (hsd : p.side = .left)
    {s te : ℝ≥0} (hte : te < s) (hsl : (s : ℝ≥0∞) < a.life) (hη : a.η te = ((hR p 0 : ℝ) : ℂ))
    (hcont : Tendsto (hR p) (𝓝 0) (𝓝 (hR p 0)))
    (hbc : Tendsto (fun x => bval a p s x) (𝓝 0) (𝓝 (bval a p s 0)))
    (hout : ∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ))
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) (hst : ∀ y ∈ p.side.ray, hR p y < x₀) :
    sSup {c : ℝ | ∃ y : ℝ, y < x₀ ∧
      (∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (y : ℂ) s u) ∧
      c = (fwdMap (fun r : ℝ => a.W r.toNNReal) s y).re} = bval a p s 0 := by
  have hray : ∀ x : ℝ, x < 0 → x ∈ p.side.ray := fun x hx => by
    show 0 < p.side.sign * x; rw [hsd, Side.sign]; linarith
  have hdead : ¬ ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) ((hR p 0 : ℝ) : ℂ) s u :=
    not_alive_lt hgen hW hW0 hte hsl hη
  have hlt : ∀ y : ℝ, y < x₀ → (∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (y : ℂ) s u) →
      y < hR p 0 := by
    intro y hy hal
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · exact hdead (IGBlueprint.Lib.N2_5.exposed_of_lt_left a.toDrive (continuous_drv hW)
        (by rw [hW0]; linarith) h hal)
    · rw [← h] at hal; exact hdead hal
  have hbc' := hbc.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · obtain ⟨u, hu, -⟩ := base_fwd hp hW hW0 hout (hray (-1) (by norm_num))
    exact ⟨_, hR p (-1), hst (-1) (hray (-1) (by norm_num)), ⟨u, hu⟩, rfl⟩
  · rintro c ⟨y, hy, hal, rfl⟩
    have hmy := hlt y hy hal
    obtain ⟨v, hv⟩ := hal
    have h1 : ∀ᶠ x in 𝓝[<] (0 : ℝ), y < hR p x :=
      (hcont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hmy)
    refine ge_of_tendsto hbc' ?_
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
    obtain ⟨u, hu, hb⟩ := base_fwd hp hW hW0 hout (hray x hx0)
    rw [hb, QuantumZipper.ASep.fwdMap_eq_any hu ⟨s.coe_nonneg, le_rfl⟩,
      QuantumZipper.ASep.fwdMap_eq_any hv ⟨s.coe_nonneg, le_rfl⟩]
    exact (QuantumZipper.F1.isForwardSol_lt_of_lt s.coe_nonneg hx hv hu s
      ⟨s.coe_nonneg, le_rfl⟩).le
  · intro w' hw'
    obtain ⟨x, hx, hx0⟩ := ((hbc'.eventually (lt_mem_nhds hw')).and self_mem_nhdsWithin).exists
    obtain ⟨u, hu, hb⟩ := base_fwd hp hW hW0 hout (hray x hx0)
    exact ⟨_, ⟨hR p x, hst x (hray x hx0), ⟨u, hu⟩, rfl⟩, by rw [← hb]; exact hx⟩

/-- The entry data: the entry is a real point `hR p 0` traced at a time before the closing time,
and the chart is continuous at `0`. -/
theorem entry_data (hp : p.ofChord a.path) (hgen : a.generated)
    (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (h0r : (0 : ℝ) ∉ p.side.ray) :
    ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) < closeTime a p ∧ ∃ te ≤ t₀, a.η te = ((hR p 0 : ℝ) : ℂ) ∧
      Tendsto (hR p) (𝓝 0) (𝓝 (hR p 0)) := by
  obtain ⟨t₀, ht₀, h0⟩ := IGBlueprint.Lib.N4_5ZF.opp_time hp hgen hl hs le_rfl
  have h00 := h0 0 (by simp) h0r
  obtain ⟨te, hte, hteq⟩ := h00.2
  obtain ⟨hvr, hcont⟩ := entry_real hp h00.1
  exact ⟨t₀, ht₀, te, hte.2, hteq.trans hvr, hcont⟩

theorem after (t₀ : ℝ≥0) (ht₀ : (t₀ : ℝ≥0∞) < closeTime a p) : ∀ᶠ s : ℝ≥0 in lc a p, t₀ < s := by
  have : Ioi (t₀ : ℝ≥0∞) ∈ 𝓝[<] closeTime a p :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht₀)
  filter_upwards [Filter.preimage_mem_comap this] with s hs'
  exact ENNReal.coe_lt_coe.1 hs'

theorem norm_zero (a : Stage) (p : Pocket) (s : ℝ≥0) :
    lamF a p s * bval a p s 0 + muF a p s = 0 := by
  unfold lamF muF; rw [div_eq_mul_inv]; ring

/-- **A right point before the base of a right pocket**: its jump is eventually `0`. -/
theorem start_right (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {w : Word}
    (htr : a.toDrive.transports w) (hsd : p.side = .right) (i : Fin w.right.length)
    (hst : ∀ x ∈ p.side.ray, p.side.sign * max 0 (w.xR i) < p.side.sign * hR p x) :
    Tendsto (Jr w a p (Sum.inr (Sum.inr i))) (lc a p) (𝓝 ((0 : ℝ) : EReal)) := by
  have hx0 := xR_nonneg htr (IGBlueprint.Lib.N4_5ZF.life_pos hp hgen) i
  have hst' : ∀ y ∈ p.side.ray, w.xR i < hR p y := fun y hy => by
    have := hst y hy; rw [hsd, Side.sign, one_mul, one_mul, max_eq_right hx0] at this; exact this
  obtain ⟨t₀, ht₀, te, hte, hη, hcont⟩ :=
    entry_data hp hgen hl hs fun h => lt_irrefl _ (ray_right hsd h)
  obtain ⟨r, hr, hev⟩ := pre hp hgen hs hl hW hW0
  have hEq : ∀ᶠ s : ℝ≥0 in lc a p, Jr w a p (Sum.inr (Sum.inr i)) s = ((0 : ℝ) : EReal) := by
    filter_upwards [hr.eventually_gt_atTop 1, hev, after t₀ ht₀,
      sign_bval hp hgen hs hl hW hW0 0, lc_life hp hgen] with s h1 hsv hts hb0 hsl
    obtain ⟨hout, hBL⟩ := hsv
    have hinf := right_inf_eq hp hgen hW hW0 hsd (lt_of_le_of_lt hte hts) hsl hη hcont
      (bval_cont0 hp hW h1 hout hBL) hout hx0 hst'
    rw [hsd, Side.sign, one_mul] at hb0
    show ((lamF a p s * max 0 (a.toDrive.right w i s - a.W s) + muF a p s : ℝ) : EReal) = _
    rw [right_sub htr hsl i, hinf, max_eq_right hb0.le, norm_zero]
  exact tendsto_const_nhds.congr' (hEq.mono fun s h => h.symm)

/-- **A left point before the base of a left pocket**: its jump is eventually `0`. -/
theorem start_left (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {w : Word}
    (htr : a.toDrive.transports w) (hsd : p.side = .left) (i : Fin w.left.length)
    (hst : ∀ x ∈ p.side.ray, p.side.sign * min 0 (w.xL i) < p.side.sign * hR p x) :
    Tendsto (Jr w a p (Sum.inr (Sum.inl i))) (lc a p) (𝓝 ((0 : ℝ) : EReal)) := by
  have hx0 := xL_nonpos htr (IGBlueprint.Lib.N4_5ZF.life_pos hp hgen) i
  have hst' : ∀ y ∈ p.side.ray, hR p y < w.xL i := fun y hy => by
    have := hst y hy; rw [hsd, Side.sign, min_eq_right hx0] at this; linarith
  obtain ⟨t₀, ht₀, te, hte, hη, hcont⟩ :=
    entry_data hp hgen hl hs fun h => lt_irrefl _ (ray_left hsd h)
  obtain ⟨r, hr, hev⟩ := pre hp hgen hs hl hW hW0
  have hEq : ∀ᶠ s : ℝ≥0 in lc a p, Jr w a p (Sum.inr (Sum.inl i)) s = ((0 : ℝ) : EReal) := by
    filter_upwards [hr.eventually_gt_atTop 1, hev, after t₀ ht₀,
      sign_bval hp hgen hs hl hW hW0 0, lc_life hp hgen] with s h1 hsv hts hb0 hsl
    obtain ⟨hout, hBL⟩ := hsv
    have hsup := left_sup_eq hp hgen hW hW0 hsd (lt_of_le_of_lt hte hts) hsl hη hcont
      (bval_cont0 hp hW h1 hout hBL) hout hx0 hst'
    rw [hsd, Side.sign] at hb0
    show ((lamF a p s * min 0 (a.toDrive.left w i s - a.W s) + muF a p s : ℝ) : EReal) = _
    rw [left_sub htr hsl i, hsup, min_eq_right (by linarith), norm_zero]
  exact tendsto_const_nhds.congr' (hEq.mono fun s h => h.symm)

/-! ### Condition (d) -/

/-- **Condition (d) of node 4.5** from the premises of `FrozenValue`. -/
theorem flowData6 (k : ℝ) (w : Word) (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0)
    (htr : a.toDrive.transports w) : IGBlueprint.Lib.N4_5ZF.FlowData6 k w a p :=
  flowData6_of_offbase k w hp hgen hs hl hW hW0 htr
    (fun hsd i hst => start_right hp hgen hs hl hW hW0 htr hsd i hst)
    (fun hsd i hfar => far_right hp hgen hs hl hW hW0 htr hsd i hfar)
    (fun hsd i hst => start_left hp hgen hs hl hW hW0 htr hsd i hst)
    (fun hsd i hfar => far_left hp hgen hs hl hW hW0 htr hsd i hfar)

end IGBlueprint.Lib.N4_5ZK
