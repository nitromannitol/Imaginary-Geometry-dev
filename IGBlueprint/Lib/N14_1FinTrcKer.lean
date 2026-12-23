import IGBlueprint.Lib.N14_1FinTrcKerCht
import IGBlueprint.Lib.N14_1FinTrcDefs
import IGBlueprint.Lib.N14_1FinTstMea
import IGBlueprint.Lib.N10_9MsFinC
import IGBlueprint.Lib.RepJoint

/-!
# Node 14.1: the step `Kern`

`kern`: the two conditional laws `lawR`, `lawL` agree with finite kernels on the left and on the right curves.
In the normalized side chart, which is a Borel function of the curve (`chart_eq`), the marks of the word are Borel
functions of the curve (`wdil_sw`), and the chordal law is a kernel in the word (`RepJoint.probKernelOn_paired`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N14_1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {s : Side} {z : Curve} {Φ : SphereMap} {k : ℝ} {w : Word}

/-- The Borel real inverse of a chart. -/
def rv : BankMap × ℝ → ℝ := N10_9Fin.exists_rv.choose

theorem measurable_rv : Measurable rv := N10_9Fin.exists_rv.choose_spec.1

/-- The marks of the side `s` in the normalized side chart of `z`. -/
def nw (s : Side) (w : Word) (z : Curve) : Word :=
  s.select ⟨w.left.map fun m => (rv (wallChart s z, m.1), m.2), []⟩
    ⟨[], w.right.map fun m => (rv (wallChart s z, m.1), m.2)⟩

theorem measurable_nw (s : Side) (w : Word) : Measurable (nw s w) := by
  have h : ∀ l : Marks, Measurable fun z : Curve => l.map fun m => (rv (wallChart s z, m.1), m.2) := fun l =>
    N7_3Fin.measurable_map (l := fun _ : Curve => l) measurable_const
      (g := fun q => (rv (wallChart s q.1, q.2.1), q.2.2))
      ((measurable_rv.comp (((measurable_wallChart s).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  cases s
  · exact N7_3Fin.measurable_word (h _) measurable_const
  · exact N7_3Fin.measurable_word measurable_const (h _)

/-- One mark: its place in the chart `Φ`, rescaled, is the Borel inverse. -/
theorem mark_eq (h : Cfg s z Φ) {a : ℝ}
    (he : EqOn Φ (fillChart (wallChart s z) ∘ dilation a) (closure half)) (ha : 0 < a) {x : ℝ}
    (hx : 0 ≤ s.sign * x) : a * (if x = 0 then 0 else preMark Φ s (realPt x)) = rv (wallChart s z, x) := by
  set t := if x = 0 then 0 else preMark Φ s (realPt x) with ht
  have h1 : Φ (realPt t) = realPt x := by
    by_cases h0 : x = 0
    · rw [ht, ite_eq_left h0, h0, show realPt 0 = pt 0 by simp [realPt], h.zero]
    · rw [ht, ite_eq_right h0]
      have hs : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
      have hm : realPt x ∈ bank Φ s := by
        rw [h.wall]; exact ⟨x, lt_of_le_of_ne hx (Ne.symm (mul_ne_zero hs h0)), rfl⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hm
      exact (Classical.epsilon_spec (p := fun y => y ∈ s.ray ∧ Φ (realPt y) = realPt x) ⟨y, hy, e⟩).2
  have hinj : Function.Injective (wallChart s z) := by
    intro p q hpq
    have hc := N15_6P.dil_closure (inv_pos.2 ha)
    have hb : ∀ r ∈ closure half, Φ (dilation a⁻¹ r) = fillChart (wallChart s z) r := fun r hr => by
      have h5 := congrFun (N61_1.dil_inv_comp (inv_ne_zero ha.ne')) r
      rw [inv_inv] at h5
      rw [he (hc hr), Function.comp_apply, show dilation a (dilation a⁻¹ r) = r from h5]
    refine Subtype.ext (N61_1.dilation_injective (inv_ne_zero ha.ne') (h.inj (hc p.2) (hc q.2) ?_))
    rw [hb _ p.2, hb _ q.2, fill_at _ p.2, fill_at _ q.2]
    exact hpq
  refine N10_9Fin.exists_rv.choose_spec.2 (wallChart s z, x) (a * t) ⟨hinj, ?_⟩
  show fillChart (wallChart s z) (realPt (a * t)) = realPt x
  rw [← h1, he (N9_8.realPt_mem_closure_half t), Function.comp_apply, N61_1.dilation_realPt]

/-- **The word of the shore law, rescaled, is a Borel function of the curve.** -/
theorem wdil_sw (h : Cfg s z Φ) (hw : w.ordered) {a : ℝ} (ha : 0 < a)
    (he : EqOn Φ (fillChart (wallChart s z) ∘ dilation a) (closure half)) :
    N61_1.wdil a (sw s w Φ) = nw s w z := by
  cases s
  · show (⟨(w.left.map _).map _, _⟩ : Word) = ⟨w.left.map _, []⟩
    rw [List.map_map]
    refine congrArg (Word.mk · []) (List.map_congr_left fun m hm => Prod.ext ?_ rfl)
    have := left_nonpos hw hm
    exact mark_eq h he ha (by simp only [Side.sign]; linarith)
  · show (⟨_, (w.right.map _).map _⟩ : Word) = ⟨[], w.right.map _⟩
    rw [List.map_map]
    refine congrArg (Word.mk [] ·) (List.map_congr_left fun m hm => Prod.ext ?_ rfl)
    have := right_nonneg hw hm
    exact mark_eq h he ha (by simp only [Side.sign]; linarith)

/-- The law of one side in the normalized chart. -/
theorem law_eq (hk : 0 < k) (hw : w.legal) (h : Cfg s z Φ) : (nw s w z).ordered ∧
    inChart Φ (chordal k (sw s w Φ)) = (chordal k (nw s w z)).map fun c => N8_1Fin.imgB (wallChart s z, c) := by
  obtain ⟨a, ha, he⟩ := chart_eq h
  obtain ⟨U, hU⟩ := h.strip
  have ho := (sw_spec hU h.wall hw).1.1
  have e := wdil_sw h hw.1 ha he
  have ho' : (nw s w z).ordered := e ▸ N61_1.ordered_wdil ha ho
  refine ⟨ho', ?_⟩
  rw [inChart_dilated_word hk ho ha (fill_cont _) he, e]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk ho'] with c hc
  exact (ite_eq_left hc).symm

/-- A family of images under one jointly measurable map. -/
theorem measurable_family {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : X → Measure Y} (hμ : Measurable μ) (hp : ∀ x, IsProbabilityMeasure (μ x)) {f : X × Y → Z}
    (hf : Measurable f) : Measurable fun x => (μ x).map fun y => f (x, y) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  let κ : Kernel X Y := ⟨μ, hμ⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  have h : (fun x => ((μ x).map fun y => f (x, y)) E) = fun x => κ x (Prod.mk x ⁻¹' (f ⁻¹' E)) :=
    funext fun x => Measure.map_apply (hf.comp measurable_prodMk_left) hE
  rw [h]
  exact Kernel.measurable_kernel_prodMk_left (hf hE)

/-- **The laws of one side form a finite kernel** on any Borel set of curves with a chart. -/
theorem kern_side (hk : 0 < k) (hw : w.legal) {S : Set Curve} (hS : MeasurableSet S) {Ψ : Curve → SphereMap}
    (h : ∀ z ∈ S, Cfg s z (Ψ z)) : ∃ κ : Kernel Curve Curve, IsFiniteKernel κ ∧
      ∀ z ∈ S, κ z = inChart (Ψ z) (chordal k (sw s w (Ψ z))) := by
  classical
  obtain ⟨⟨L, hL, hLe⟩, hP⟩ := RepJoint.probKernelOn_paired
  have hv : Measurable fun z : Curve => (k, nw s w z) := measurable_const.prodMk (measurable_nw s w)
  set μ : Curve → Measure Curve := S.piecewise (fun z => (L (k, nw s w z)).map Prod.fst)
    (fun _ => Measure.dirac default) with hμd
  have hμ : Measurable μ :=
    Measurable.piecewise hS ((Measure.measurable_map _ measurable_fst).comp (hL.comp hv)) measurable_const
  have hμe : ∀ z ∈ S, μ z = chordal k (nw s w z) := fun z hz => by
    have ho := (law_eq hk hw (h z hz)).1
    rw [hμd, piecewise_eq_of_mem _ _ _ hz, hLe (show (k, nw s w z) ∈ _ from ⟨hk, ho⟩)]
    exact N15_6.paired_fst hk ho
  have hp : ∀ z, IsProbabilityMeasure (μ z) := fun z => by
    by_cases hz : z ∈ S
    · rw [hμe z hz]; exact StageLaw.isProbabilityMeasure_chordal hk (law_eq hk hw (h z hz)).1
    · rw [hμd, piecewise_eq_of_notMem _ _ _ hz]; infer_instance
  have hf : Measurable fun q : Curve × Curve => N8_1Fin.imgB (wallChart s q.1, q.2) :=
    N8_1Fin.measurable_imgB.comp (((measurable_wallChart s).comp measurable_fst).prodMk measurable_snd)
  let κ : Kernel Curve Curve := ⟨_, measurable_family hμ hp hf⟩
  have hκ : IsMarkovKernel κ := ⟨fun z => by
    have := hp z
    exact (Measure.isProbabilityMeasure_map_iff (hf.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩
  refine ⟨κ, inferInstance, fun z hz => ?_⟩
  rw [(law_eq hk hw (h z hz)).2, ← hμe z hz]
  rfl

/-- **Step 1 of the transition**: the two conditional laws are finite kernels on the curves for which they are used. -/
theorem kern (hk : ordinary k) (hw : w.legal) : Kern k w := by
  obtain ⟨κ, h1, h2⟩ := kern_side (s := .right) hk.1 hw measurableSet_lft fun _ h => cfg_right h
  obtain ⟨κ', h1', h2'⟩ := kern_side (s := .left) hk.1 hw measurableSet_rgt fun _ h => cfg_left h
  exact ⟨⟨κ, h1, fun x hx => (h2 x hx).trans (lawR_eq k w x).symm⟩,
    κ', h1', fun y hy => (h2' y hy).trans (lawL_eq k w y).symm⟩

end IGBlueprint.Lib.N14_1FinTrc
