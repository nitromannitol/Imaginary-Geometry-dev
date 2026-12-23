import IGBlueprint.Lib.N8_2FinMk
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N42_1FinFlowP

/-!
# Node 8.2: cutting an active piece at a fixed time

`cut_law`: the mean of the value after an active piece, on the event that the piece lives longer than
`t`, is the mean over the part up to `t` of the value of the state at `t`, with the same number of pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts pushed Drv)
open IGBlueprint.Lib.StageMarkov (rpath stSh)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N6_3 (rker measurable_rpath)
open InteractingSLE.Sec7 (shiftNN)
open InteractingSLE.Sec5.Prop59NodeTree (rightImg_shiftDrv)

variable {k : ℝ} {s : Side}

/-- The value after a piece, read off the driver. -/
def outP (Φ : Curve → ℝ≥0∞) (V : St → ℝ≥0∞) (x : St) (a : Stage) : ℝ≥0∞ :=
  if a.life = ⊤ then Φ (arcOf x a.path) else
    V (arcOf x a.path, pushed x.2.1 a.toDrive.realDriver a.life.toNNReal,
      bk (fillChart x.2.2 ∘ a.zipChart a.life.toNNReal))

theorem outP_same {Φ : Curve → ℝ≥0∞} {V : St → ℝ≥0∞} {x : St} {a b : Stage} (h : N8_3Fin.Same a b)
    (hp : a.path = b.path) : outP Φ V x a = outP Φ V x b := by
  unfold outP
  have h1 : a.toDrive.realDriver = b.toDrive.realDriver := by unfold Drive.realDriver; rw [h.2.2]
  rw [h.1, hp, h1, zip_congr h]

/-- The value after a piece with the path `c`. -/
def gP (Φ : Curve → ℝ≥0∞) (V : St → ℝ≥0∞) (x : St) (c : Curve) : ℝ≥0∞ :=
  if h : ∃ b, Pre b ∧ b.path = c then outP Φ V x h.choose else 0

theorem gP_eq {Φ : Curve → ℝ≥0∞} {V : St → ℝ≥0∞} {x : St} {b : Stage} (hb : Pre b) :
    gP Φ V x b.path = outP Φ V x b := by
  have h : ∃ b', Pre b' ∧ b'.path = b.path := ⟨b, hb, rfl⟩
  unfold gP
  rw [dite_eq_left h]
  exact outP_same (h.choose_spec.1.same hb h.choose_spec.2) h.choose_spec.2

/-- The marks at the end are the images of the marks at `t`. -/
theorem pushed_pushed {W : ℝ → ℝ} (hW : Continuous W) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {V : ℝ → ℝ}
    (hV : Continuous V) (hWV : ∀ r ∈ Icc (0 : ℝ) u, V r = W (t + r) - W t) (w : Word) :
    pushed (pushed w W t) V u = pushed w W (t + u) := by
  have h1 : ∀ x, N6_4Fin.posR V u (N6_4Fin.posR W t x) = N6_4Fin.posR W (t + u) x := fun x => by
    have h2 : rightImg V (rightImg W x t - W t) u = rightImg W x (t + u) - W t :=
      (InteractingSLE.Supp8.GB6.rightImg_congr ((hW.comp (by fun_prop)).sub continuous_const) hu
        hWV).trans (rightImg_shiftDrv hW ht hu x)
    show rightImg V (rightImg W x t - W t) u - V u = rightImg W x (t + u) - W (t + u)
    rw [h2, hWV u ⟨hu, le_rfl⟩]
    ring
  have h3 : ∀ x, N6_4Fin.posL V u (N6_4Fin.posL W t x) = N6_4Fin.posL W (t + u) x := fun x => by
    have h2 : rightImg (fun s => -V s) (rightImg (fun s => -W s) (-x) t - -W t) u =
        rightImg (fun s => -W s) (-x) (t + u) - -W t :=
      (InteractingSLE.Supp8.GB6.rightImg_congr (w' := fun r => -W (t + r) - -W t)
        ((hW.neg.comp (by fun_prop)).sub continuous_const) hu
        fun r hr => by rw [hWV r hr]; ring).trans
          (rightImg_shiftDrv (w := fun s => -W s) hW.neg ht hu (-x))
    have e : -(-rightImg (fun s => -W s) (-x) t - W t) = rightImg (fun s => -W s) (-x) t - -W t := by ring
    show -rightImg (fun s => -V s) (-(-rightImg (fun s => -W s) (-x) t - W t)) u - V u =
      -rightImg (fun s => -W s) (-x) (t + u) - W (t + u)
    rw [e, h2, hWV u ⟨hu, le_rfl⟩]
    ring
  unfold pushed
  simp only [List.map_map, Function.comp_def, h1, h3]

/-- **The value after a piece, from the state at `t`.** -/
theorem cut_out {Φ : Curve → ℝ≥0∞} {V : St → ℝ≥0∞} {x : St} (hx : Tipped x) {a d : Stage} {t : ℝ≥0}
    (ha : Pre a) (htl : (t : ℝ≥0∞) < a.life) (h : Cuts a t d) :
    outP Φ V x a = outP Φ V (cutS x t a) d := by
  have hp : arcOf x a.path = arcOf (cutS x t a) d.path := by
    rw [h.path]
    exact (arc_arc hx h.seg h.tail h.cont h.maps h.tip _).symm
  unfold outP
  by_cases hl : a.life = ⊤
  · rw [ite_eq_left hl, ite_eq_left (by rw [h.life, hl]; exact ENNReal.top_sub_coe), hp]
  · have hdl : d.life ≠ ⊤ := by rw [h.life]; exact ENNReal.sub_ne_top hl
    rw [ite_eq_right hl, ite_eq_right hdl, hp]
    have hsum : t + d.life.toNNReal = a.life.toNNReal := by
      rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal hl, ENNReal.coe_toNNReal hdl, h.life,
        add_tsub_cancel_of_le htl.le]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show pushed x.2.1 a.toDrive.realDriver _ = pushed (pushed x.2.1 a.toDrive.realDriver t) _ _
      rw [pushed_pushed (W := a.toDrive.realDriver) (V := d.toDrive.realDriver) (ha.cont.comp continuous_real_toNNReal) t.coe_nonneg d.life.toNNReal.coe_nonneg
        (h.pre.cont.comp continuous_real_toNNReal) (fun r hr => ?_), ← hsum, NNReal.coe_add]
      show d.W r.toNNReal = a.W ((t : ℝ) + r).toNNReal - a.W (t : ℝ).toNNReal
      rw [h.drv, Real.toNNReal_add t.coe_nonneg hr.1, Real.toNNReal_coe]
      rfl
    · refine bk_congr fun p hp => ?_
      have h1 := h.zip hl hp
      have hd0 : 0 < d.life.toNNReal := ENNReal.toNNReal_pos (by
        rw [h.life]; exact (tsub_pos_of_lt htl).ne') hdl
      show fillChart x.2.2 (a.zipChart a.life.toNNReal p) =
        fillChart (bk (fillChart x.2.2 ∘ a.zipChart t)) (d.zipChart d.life.toNNReal p)
      rw [h1]
      exact (fill_bk ((ch_cont x).comp h.cont h.maps) ((h.pre.zips hd0).2.1 hp)).symm

/-- The restarted path of a stage is the path of the second part. -/
theorem rpath_cuts {w : Word} {a d : Stage} {t : ℝ≥0} (hF : Facts w a) (h : Cuts a t d) :
    rpath w t a = d.path := by
  have h1 : (d.toDrive.killed w).W = (N2_1.Ψ w (stSh w t a)).W := by
    funext v
    by_cases hv : (v : ℝ≥0∞) < a.life - t
    · rw [N15_1.psiW_lt hF.frozen.1 hF.frozen.2.1 hv]
      show (if (v : ℝ≥0∞) < d.life then d.W v else 0) = _
      rw [ite_eq_left (by rw [h.life]; exact hv), h.drv]
      rfl
    · show (if (v : ℝ≥0∞) < d.life then d.W v else 0) = if (v : ℝ≥0∞) < a.life - t then _ else 0
      rw [ite_eq_right (by rw [h.life]; exact hv), ite_eq_right hv]
  have h2 : (d.toDrive.killed w).life = (N2_1.Ψ w (stSh w t a)).life := h.life
  have hg : N15_1.rStage w t a ∈ PathMeasurable.good :=
    (N8_3Fin.mem_Rd h.pre.gen h.pre.cont h.pre.zero h1 h2).1
  have hη : (N15_1.rStage w t a).η = d.η := by
    rw [← N61_1.ctrace_killed w h.pre.gen h.pre.cont h.pre.zero]
    show StageLaw.ctrace (N2_1.Ψ w (stSh w t a)) = StageLaw.ctrace (d.toDrive.killed w)
    unfold StageLaw.ctrace
    rw [h1, h2]
  have hl : (N15_1.rStage w t a).life = d.life := h2.symm
  rw [N15_1.rpath_eq hg]
  unfold Stage.path Stage.fromTime Stage.endPoint
  rw [hη, hl]

/-! ### The law -/

theorem pushed_opp {w : Word} (hw : w.ordered) (hk : ordinary k) {W : ℝ → ℝ} {t : ℝ} (h : Drv W t)
    {σ : Side} (hc : ∀ r, 0 ≤ r → avoid k ≤ w.cum σ r) {r : ℝ} : avoid k ≤ (pushed w W t).cum σ r := by
  rcases (pushed_cum h hw hw (fun _ _ _ => rfl) σ r).2 with h1 | ⟨p, -, -, h1⟩
  · rw [cum_pushed, show ((w.atSide σ).map fun p => if |N7_3Fin.loc σ W t p.1| ≤ r then p.2 else 0) =
      (w.atSide σ).map fun _ => 0 from List.map_congr_left fun p hp =>
        ite_eq_right (not_le.2 (h1 p hp))]
    simp only [List.map_const', List.sum_replicate, smul_zero]
    unfold avoid
    linarith [hk.2]
  · rw [h1]
    exact hc _ (abs_nonneg _)

theorem reword_lt {w : Word} {a : Stage} (h : Facts w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    a.reword w t = pushed w a.toDrive.realDriver t := by
  have h1 : (List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i)) =
      w.left.map fun p => (N6_4Fin.posL a.toDrive.realDriver t p.1, p.2) := by
    refine List.ext_get (by simp) fun n h2 h3 => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]
    rw [N42_1Fin.left_img h.frozen.1 h.trans ht]
    refine Prod.ext ?_ rfl
    show _ - a.W t = _ - a.W (t : ℝ).toNNReal
    rw [Real.toNNReal_coe]
    rfl
  have h1' : (List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i)) =
      w.right.map fun p => (N6_4Fin.posR a.toDrive.realDriver t p.1, p.2) := by
    refine List.ext_get (by simp) fun n h2 h3 => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]
    rw [N42_1Fin.right_img h.frozen.1 h.zero h.trans ht]
    refine Prod.ext ?_ rfl
    show _ - a.W t = _ - a.W (t : ℝ).toNNReal
    rw [Real.toNNReal_coe]
    rfl
  unfold Stage.reword pushed
  rw [h1, h1']

/-- The value after a piece, for almost every path. -/
theorem ae_outP (hk : ordinary k) {x : St} (hr : x.2.1.ready)
    (hc : ∀ r, 0 ≤ r → avoid k ≤ x.2.1.cum s.opp r) (Φ : Curve → ℝ≥0∞) (V : St → ℝ≥0∞) :
    ∀ᵐ c ∂chordal k x.2.1, (rdr k x.2.1 c).path = c ∧ Facts x.2.1 (rdr k x.2.1 c) ∧
      outS Φ V x (rdr k x.2.1 c) = outP Φ V x (rdr k x.2.1 c) := by
  obtain ⟨h1, h2, h3, -⟩ := rdr_spec hk hr
  have h4 := aeFit hk s x.2.1 hr hc
  rw [← h2] at h4
  filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c h5 h6
  refine ⟨h5.1, h5.2, ?_⟩
  unfold outS outP actS
  by_cases hl : (rdr k x.2.1 c).life = ⊤
  · rw [ite_eq_left hl, ite_eq_left hl]
  · rw [ite_eq_right hl, ite_eq_right hl]
    obtain ⟨-, -, wa, -⟩ := h6.stop_at (lt_top_iff_ne_top.2 hl)
    rw [wa]

end IGBlueprint.Lib.N8_2Fin
