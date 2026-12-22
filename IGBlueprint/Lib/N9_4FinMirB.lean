import IGBlueprint.Lib.N9_4FinMirA
import IGBlueprint.Lib.N8_2FinCong
import IGBlueprint.Lib.N8_1FinSum
import IGBlueprint.Lib.N15_5FinJoin
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N8_1FinFit
import InteractingSLE.Spec.Supplement.CounterflowNoReturnBack

/-!
# Node 9.4: mirrored stages and states

`stage_mir`: the stage of the mirrored word read off the mirrored path is the reflected stage. `mS` is
the mirrored state of a pass. A piece, a connector and the last ray are mirrored with the state
(`act_mir`, `con_mir`, `ray_mir`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N1_1 (cmap iso_mirror reflStage measurable_reflStage path_refl map_eq_cmap)
open IGBlueprint.Lib.N3_2 (BankMap fillChart fill_at fill_cont mapsTo_mirror)
open IGBlueprint.Lib.N7_3Fin (Fit Facts Trav Stop pushed translate_eq)
open IGBlueprint.Lib.N8_4Fin (mir mir_mir mirE mirror_real swap_twice)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Curves -/

theorem mirror_cont : Continuous mirror := iso_mirror.continuous

theorem mir_run (c : Curve) (t : ℝ) : (mir c).run t = mirror (c.run t) := N1_3.run_cmap iso_mirror c t

theorem mir_ofFun {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) :
    mir (Curve.ofFun g) = Curve.ofFun (mirror ∘ g) := (N1_1.ofFun_comp iso_mirror hg).symm

theorem mir_trace (c : Curve) : (mir c).trace = mirror '' c.trace := by
  unfold Curve.trace
  rw [image_image]
  exact image_congr fun t _ => mir_run c t

theorem mir_start (c : Curve) : (mir c).start = mirror c.start := mir_run c 0
theorem mir_finish (c : Curve) : (mir c).finish = mirror c.finish := mir_run c 1

theorem join_cont {a b : Curve} (h : a.finish = b.start) :
    Continuous fun t : ℝ => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1) := by
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht => ?_
  · exact (N17_2Window.continuous_run a).comp (by fun_prop)
  · exact (N17_2Window.continuous_run b).comp (by fun_prop)
  · have ht' : t = 1/2 := ht
    subst ht'
    norm_num
    exact h

theorem mir_join {a b : Curve} (h : a.finish = b.start) : mir (a.join b) = (mir a).join (mir b) := by
  unfold Curve.join
  rw [mir_ofFun (join_cont h).continuousOn]
  congr 1
  funext t
  simp only [Function.comp_apply]
  split_ifs <;> rw [mir_run]

theorem mir_map {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) : (mir c).map (mirror ∘ f ∘ mirror) = mir (c.map f) := by
  unfold Curve.map
  rw [mir_ofFun (hf.comp (N17_2Window.continuous_run c).continuousOn fun t ht => hc ⟨t, ht, rfl⟩)]
  congr 1
  funext t
  simp only [Function.comp_apply]
  rw [mir_run, N1_1.mirror_mirror]

theorem mir_line (x : ℝ) : mir (linePiece 0 x) = linePiece 0 (-x) := by
  unfold linePiece
  rw [mir_ofFun]
  · congr 1
    funext t
    simp only [Function.comp_apply]
    rw [mirror_real]
    congr 1
    ring
  · exact (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn

theorem mir_const (z : Sph) : mir (.const z) = .const (mirror z) := mir_ofFun continuousOn_const

theorem mir_ray (s : Side) : mir (alongRay s) = alongRay s.opp := by
  unfold alongRay
  refine (mir_ofFun (N14_1.continuousOn_rayFun s)).trans ?_
  congr 1
  funext t
  simp only [Function.comp_apply, N14_1.rayFun]
  split_ifs
  · rw [mirror_real, oppsign]
    congr 1
    ring
  · exact N1_1.mirror_pole

/-! ### Stages -/

theorem stageLaw_swap {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    stageLaw k w.swap = (stageLaw k w).map reflStage := by
  have h1 : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  have h2 : IsStageLaw k w.swap (stageLaw k w.swap) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk (N15_3.ordered_swap hw))
  exact N2_3.isStageLaw_unique hk (N15_3.ordered_swap hw) h2 (N15_3.isStageLaw_swap h1)

theorem facts_of {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, Facts w a := by
  filter_upwards [N7_2Fin.ae_facts hk hw] with a h using ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **The stage read off the mirrored path is the reflected stage.** -/
theorem stage_mir {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : w.ready)
    (hc : ∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r) : ∀ᵐ c ∂chordal k w,
      (rdr k w c).path = c ∧ Fit s w (rdr k w c) ∧ (rdr k w.swap (mir c)).path = mir c ∧
      Fit s.opp w.swap (rdr k w.swap (mir c)) ∧
      N8_3Fin.Same (rdr k w.swap (mir c)) (reflStage (rdr k w c)) := by
  have hw' := (ready_swap (w := w)).2 hw
  have hc' : ∀ r, 0 ≤ r → avoid k ≤ w.swap.cum s.opp.opp r := fun r hr => by
    rw [N5_4.cum_swap, opp2]
    exact hc r hr
  obtain ⟨m1, e1, f1, -⟩ := rdr_spec hk hw
  obtain ⟨m2, e2, f2, -⟩ := rdr_spec hk hw'
  have hch : chordal k w.swap = (chordal k w).map mir := N15_3.chordal_swap hk.1 hw.1
  have hmm : Measurable mir := mirE.measurable
  have a1 := aeFit hk s w hw hc
  rw [← e1] at a1
  have a2 := aeFit hk s.opp w.swap hw' hc'
  rw [← e2] at a2
  have a2' := ae_of_ae_map m2.aemeasurable a2
  rw [hch] at a2' f2
  have a3 : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good := N3_2.ae_good
    (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1) : IsStageLaw k w (stageLaw k w))
  have a4 := facts_of hk hw'
  rw [stageLaw_swap hk.1 hw.1] at a4
  have a4' := ae_of_ae_map measurable_reflStage.aemeasurable a4
  rw [← e1] at a3 a4'
  filter_upwards [f1, ae_of_ae_map m1.aemeasurable a1, ae_of_ae_map hmm.aemeasurable f2,
    ae_of_ae_map hmm.aemeasurable a2', ae_of_ae_map m1.aemeasurable a3,
    ae_of_ae_map m1.aemeasurable a4'] with c h1 h2 h3 h4 h5 h6
  refine ⟨h1.1, h2, h3.1, h4, N8_3Fin.same_of_path h3.2 h6 ?_⟩
  rw [h3.1, path_refl h5, h1.1]
  rfl

theorem pushed_swap (w : Word) (W : ℝ → ℝ) (t : ℝ) :
    pushed w.swap (fun r => -W r) t = (pushed w W t).swap := by
  unfold pushed Word.swap
  simp only [List.map_map]
  refine Word.mk.injEq .. ▸ ⟨List.map_congr_left fun p _ => ?_, List.map_congr_left fun p _ => ?_⟩
  · refine Prod.ext ?_ rfl
    show -rightImg (fun r => - -W r) (- -p.1) t - -W t =
      -(rightImg W p.1 t - W t)
    simp only [neg_neg]
    ring
  · refine Prod.ext ?_ rfl
    show rightImg (fun r => -W r) (-p.1) t - -W t =
      -(-rightImg (fun r => -W r) (-p.1) t - W t)
    ring

theorem zip_mir {a b : Stage} {s s' : Side} {t : ℝ≥0} {A A' : Set ℂ} {x x' : ℝ} {c c' : Curve}
    (ha : Stop s a.toDrive.realDriver t A (a.zipChart t) x c)
    (hb : Stop s' b.toDrive.realDriver t A' (b.zipChart t) x' c') (hW : ∀ r, b.W r = -a.W r) :
    EqOn (b.zipChart t) (mirror ∘ a.zipChart t ∘ mirror) (closure half) := by
  have hd : b.toDrive.realDriver = -a.toDrive.realDriver := by
    funext r
    exact hW _
  refine EqOn.of_subset_closure (s := half) ?_ hb.cut.chart
    (mirror_cont.comp_continuousOn (ha.cut.chart.comp mirror_cont.continuousOn mapsTo_mirror))
    subset_closure le_rfl
  rintro _ ⟨z, hz, rfl⟩
  have hz' : (0 : ℝ) < z.im := hz
  have hr : InteractingSLE.LP.reflectC z ∈ IGBlueprint.H := by
    show 0 < (InteractingSLE.LP.reflectC z).im
    simpa [InteractingSLE.LP.reflectC] using hz'
  rw [hb.cut.inv z hz, hd]
  show _ = mirror (a.zipChart t (mirror (pt z)))
  rw [← N1_1.pt_reflectC, ha.cut.inv _ hr, ← N1_1.pt_reflectC]
  congr 1
  rw [← InteractingSLE.CfNoReturn.fwdMapInv_neg ha.cut.cont ha.cut.zero ha.cut.pos.le hr,
    InteractingSLE.LP.reflectC_reflectC]

/-! ### States -/

/-- The mirrored state. -/
def mS (x : St) : St := (mir x.1, x.2.1.swap, bk (mirror ∘ fillChart x.2.2 ∘ mirror))

theorem conj_cont {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    ContinuousOn (mirror ∘ f ∘ mirror) (closure half) :=
  mirror_cont.comp_continuousOn (hf.comp mirror_cont.continuousOn mapsTo_mirror)

theorem ch_mS (x : St) : EqOn (ch (mS x)) (mirror ∘ ch x ∘ mirror) (closure half) :=
  fill_bk (conj_cont (ch_cont x))

theorem mir_sub {c : Curve} (hc : c.trace ⊆ closure half) : (mir c).trace ⊆ closure half := by
  rw [mir_trace]
  exact (mapsTo_mirror.mono_left hc).image_subset

theorem arc_mir {x : St} (hx : x.1.finish = ch x (pt 0)) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) : arcOf (mS x) (mir c) = mir (arcOf x c) := by
  have h1 := N7_3Fin.map_facts hc (ch_cont x)
  have h2 : x.1.finish = (c.map (ch x)).start := by rw [h1.1, h0, hx]
  show (mir x.1).join ((mir c).map (ch (mS x))) = mir (x.1.join (c.map (ch x)))
  rw [mir_join h2, N17_2Chart.map_congr (mir_sub hc) (ch_mS x), mir_map hc (ch_cont x)]

theorem act_mir {x : St} (hx : x.1.finish = ch x (pt 0)) {s : Side} {a b : Stage}
    (ha : Fit s x.2.1 a) (hb : Fit s.opp x.2.1.swap b) (hS : N8_3Fin.Same b (reflStage a))
    (hp : b.path = mir a.path) (hl : a.life ≠ ⊤) : actS (mS x) b = mS (actS x a) := by
  have hlb : b.life = a.life := hS.1
  have hW : ∀ r, b.W r = -a.W r := fun r => congrFun hS.2.2 r
  obtain ⟨xa, Sa, wa, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨xb, Sb, wb, -⟩ := hb.stop_at (lt_top_iff_ne_top.2 (hlb ▸ hl))
  rw [hlb] at Sb wb
  have hz := zip_mir Sa Sb hW
  have hda : b.toDrive.realDriver = fun r => -a.toDrive.realDriver r := funext fun r => hW _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show arcOf (mS x) b.path = mir (arcOf x a.path)
    rw [hp]
    exact arc_mir hx Sa.walk.start Sa.walk.sub
  · show b.reword x.2.1.swap b.life.toNNReal = (a.reword x.2.1 a.life.toNNReal).swap
    rw [hlb, wb, wa, hda, pushed_swap]
  · show bk (ch (mS x) ∘ b.zipChart b.life.toNNReal) =
      bk (mirror ∘ fillChart (bk (ch x ∘ a.zipChart a.life.toNNReal)) ∘ mirror)
    rw [hlb]
    refine bk_congr fun z hz' => ?_
    have h1 : mirror z ∈ closure half := mapsTo_mirror hz'
    show ch (mS x) (b.zipChart _ z) = mirror (fillChart (bk (ch x ∘ a.zipChart _)) (mirror z))
    rw [hz hz', fill_bk (comp_cont (ch_cont x) Sa.emb) h1]
    refine (ch_mS x (mapsTo_mirror (Sa.emb.maps h1))).trans ?_
    show mirror (ch x (mirror (mirror _))) = _
    rw [N1_1.mirror_mirror]
    rfl

theorem con_mir {k : ℝ} {s : Side} {x : St} (hx : x.1.finish = ch x (pt 0)) (ho : x.2.1.ordered) :
    conS k s.opp (mS x) = mS (conS k s x) := by
  set n := nxt s x.2.1 with hn
  have h1 : nxt s.opp (mS x).2.1 = -n := nxt_swap s
  have hT : ∀ z ∈ closure half, translate (n : ℂ) z ∈ closure half := fun z hz => by
    rw [translate_eq]
    exact (N7_3Fin.Emb.aff one_pos n).maps hz
  have hcT : ContinuousOn (ch x ∘ translate (n : ℂ)) (closure half) := by
    rw [translate_eq]
    exact comp_cont (ch_cont x) (N7_3Fin.Emb.aff one_pos n)
  have hl : (linePiece 0 n).start = pt 0 ∧ (linePiece 0 n).trace ⊆ closure half := by
    rw [N7_3Fin.linePiece_eq]
    refine ⟨?_, ?_⟩
    · rw [N4_3Rep.start_ofRaw]
      show realPt (0 * n) = pt 0
      rw [zero_mul, N7_3Fin.realPt_zero]
    · rw [N19_2.trace_ofRaw]
      rintro _ ⟨t, rfl⟩
      exact N7_3Fin.realPt_mem _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show arcOf (mS x) (linePiece 0 (nxt s.opp (mS x).2.1)) = mir (arcOf x (linePiece 0 n))
    rw [h1, ← mir_line]
    exact arc_mir hx hl.1 hl.2
  · show x.2.1.swap.atNewRoot k (nxt s.opp (mS x).2.1) = (x.2.1.atNewRoot k n).swap
    rw [h1]
    exact atNewRoot_swap ho n
  · show bk (ch (mS x) ∘ translate ((nxt s.opp (mS x).2.1 : ℝ) : ℂ)) =
      bk (mirror ∘ fillChart (bk (ch x ∘ translate (n : ℂ))) ∘ mirror)
    rw [h1]
    refine bk_congr fun z hz => ?_
    have h2 : mirror z ∈ closure half := mapsTo_mirror hz
    have h3 : translate ((-n : ℝ) : ℂ) z = mirror (translate (n : ℂ) (mirror z)) := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show pt (z + ((-n : ℝ) : ℂ)) = mirror (pt (-(star z) + (n : ℂ)))
        rw [N1_1.mirror_pt]
        congr 1
        apply Complex.ext
        · simp [add_comm]
        · simp
    show ch (mS x) (translate _ z) = mirror (fillChart (bk (ch x ∘ translate (n : ℂ))) (mirror z))
    rw [fill_bk hcT h2, h3, ch_mS x (mapsTo_mirror (hT _ h2))]
    show mirror (ch x (mirror (mirror _))) = _
    rw [N1_1.mirror_mirror]
    rfl

end IGBlueprint.Lib.N9_4Fin
