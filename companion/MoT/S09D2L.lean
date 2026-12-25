import MoT.S09C
import MoT.S09D1

/-!
# Piece 9d2: the limit with the unit circle pin (`12-inward.tex` lines 125 to 137)

The coupling is that of 9c, with an independent ray. For almost every sample `ω` of the coupling the
integral over the ray converges: the ray may be read in the scale `e^{D_b}` (its law is the same), where the slit plane with the field `h¹ - b` is the
slit plane of the ray itself with the coupled field, and there `one_sample` applies to almost every ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc Anc6 Anc7 Anc8 Sk09 S08G

variable {γ w : ℝ}

theorem norm_cis (u : ℝ) : ‖cis u‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I u).le

theorem meas_cis (φ : Test hWin) : Measurable fun k : HField => cis (k φ) := S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)

/-- The test of the reading `F`, integrated over the ray. -/
def avg (ν : Measure PlaneRay) (F : PlaneRay × PlaneField → HField) (φ : Test hWin) (h : PlaneField) : ℂ := ∫ a, cis (F (a, h) φ) ∂ν

theorem meas_avg (ν : Measure PlaneRay) [SFinite ν] {F : PlaneRay × PlaneField → HField} (hF : Measurable F) (φ : Test hWin) :
    StronglyMeasurable (avg ν F φ) :=
  StronglyMeasurable.integral_prod_right' (f := fun p : PlaneField × PlaneRay => cis (F (p.2, p.1) φ))
    ((meas_cis φ).comp (hF.comp measurable_swap)).stronglyMeasurable

theorem avg_le (ν : Measure PlaneRay) [IsProbabilityMeasure ν] (F : PlaneRay × PlaneField → HField) (φ : Test hWin) (h : PlaneField) :
    ‖avg ν F φ h‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun a => norm_cis _)).trans ?_
  simp

/-- The integral over field and ray, on the space of the coupling. -/
theorem int_avg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → PlaneField} {μ : Measure PlaneField} [IsProbabilityMeasure μ]
    (hX : HasLawOn P X μ) {ν : Measure PlaneRay} [IsProbabilityMeasure ν] {F : PlaneRay × PlaneField → HField} (hF : Measurable F) (φ : Test hWin)
    {t : ℝ} {g : PlaneField × PlaneRay → HField} (hg : ∀ᵐ p ∂μ.prod ν, g p = F (p.2, shift p.1 t)) :
    ∫ p, cis (g p φ) ∂μ.prod ν = ∫ ω, avg ν F φ (shift (X ω) t) ∂P := by
  have ms : Measurable fun h : PlaneField => shift h t := S04L4.measurable_shift t
  have mg : Measurable fun p : PlaneField × PlaneRay => cis (F (p.2, shift p.1 t) φ) :=
    (meas_cis φ).comp (hF.comp (measurable_snd.prodMk (ms.comp measurable_fst)))
  rw [integral_congr_ae (g := fun p : PlaneField × PlaneRay => cis (F (p.2, shift p.1 t) φ)) (hg.mono fun p hp => by simp only [hp]),
    integral_prod _ (Integrable.of_bound mg.aestronglyMeasurable 1 (ae_of_all _ fun p => norm_cis _)), ← hX.2,
    integral_map hX.1 ?_]
  · rfl
  · exact ((meas_avg ν hF φ).comp_measurable ms).aestronglyMeasurable

/-- The ray in another scale has the same law. -/
theorem view_ae (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {p : PlaneRay → Prop} (h : ∀ᵐ a ∂rayL γ w, p a) (T : ℝ) : ∀ᵐ a ∂rayL γ w, p (a.viewedAt T) := by
  have e := Lib.N73_1Fin.wp_view (μ := 0) (show 0 < γ ^ 2 by have := hγ.1; positivity) (show -2 < w - 2 by linarith) T
  exact ae_of_ae_map (Lib.N24_5.measurable_viewedAt T).aemeasurable (by rw [e]; exact h)

theorem avg_view (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {F : PlaneRay × PlaneField → HField} (hF : Measurable F) (φ : Test hWin) (h : PlaneField) (T : ℝ) :
    avg (rayL γ w) F φ h = ∫ a, cis (F (a.viewedAt T, h) φ) ∂rayL γ w := by
  have e := Lib.N73_1Fin.wp_view (μ := 0) (show 0 < γ ^ 2 by have := hγ.1; positivity) (show -2 < w - 2 by linarith) T
  unfold avg
  conv_lhs => rw [show rayL γ w = (rayL γ w).map fun a => a.viewedAt T from e.symm]
  exact integral_map (Lib.N24_5.measurable_viewedAt T).aemeasurable
    ((meas_cis φ).comp (hF.comp measurable_prodMk_right)).aestronglyMeasurable

/-- **9d2, the limit with the unit circle pin** (`12-inward.tex` lines 125 to 137). -/
theorem circle_limit : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) (φ : Test hWin),
    Tendsto (fun b : ℝ => ∫ p, cis (slitOne γ p.2 (shift p.1 (-b)) φ) ∂circleRay γ w) atTop
      (𝓝 (∫ p, cis (slitOne γ p.2 p.1 φ) ∂coneRay γ w)) := by
  intro γ w hγ hw φ
  have hw0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have := prob_ray hγ hw0
  have := prob_model (Q γ - w / (2 * γ))
  obtain ⟨Ω, _, P, hs, h1, D, C⟩ := S09C.unit_circle_pin hγ hw0
  have := C.prob
  obtain ⟨R1, R0⟩ := MoT.S09D1.slit_reads hγ hw
  have R1 := R1 (inward_circle hγ hw0)
  obtain ⟨F1, mF1, hF1⟩ := R1.read
  obtain ⟨F0, mF0, hF0⟩ := R0.read
  have i1 : ∀ b : ℝ, 0 < b → ∫ p, cis (slitOne γ p.2 (shift p.1 (-b)) φ) ∂circleRay γ w = ∫ ω, avg (rayL γ w) F1 φ (shift (h1 b ω) (-b)) ∂P :=
    fun b hb => int_avg (g := fun p => slitOne γ p.2 (shift p.1 (-b))) (C.circle b hb) mF1 φ (hF1.mono fun p hp => hp (-b))
  have i0 : ∫ p, cis (slitOne γ p.2 p.1 φ) ∂coneRay γ w = ∫ ω, avg (rayL γ w) F0 φ (shift (hs ω) 0) ∂P :=
    int_avg (g := fun p => slitOne γ p.2 p.1) C.cone mF0 φ (hF0.mono fun p hp => by have := hp 0; rwa [shift_zero] at this ⊢)
  rw [i0]
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨κ, hκ, hpos, hsm⟩ := exists_sub C hu
  refine ⟨κ, ?_⟩
  have hv : Tendsto (fun n => u (κ n)) atTop atTop := hu.comp hκ.tendsto_atTop
  simp only [fun n => i1 _ (hpos n), shift_zero]
  have ms : ∀ t : ℝ, Measurable fun h : PlaneField => shift h t := S04L4.measurable_shift
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((meas_avg _ mF1 φ).comp_measurable (ms _)).aestronglyMeasurable.comp_aemeasurable (C.circle _ (hpos n)).1) (integrable_const _)
    (fun n => ae_of_all _ fun ω => avg_le _ _ _ _) ?_
  -- what holds for almost every sample and almost every ray
  have c0 : ∀ᵐ ω ∂P, ∀ᵐ a ∂rayL γ w, planeArea γ (hs ω) (Sk08.inTrace a) = 0 ∧ slitOne γ a (hs ω) = F0 (a, hs ω) := by
    refine ae_of_ae_map C.cone.1 (p := fun h => ∀ᵐ a ∂rayL γ w, planeArea γ h (Sk08.inTrace a) = 0 ∧ slitOne γ a h = F0 (a, h)) ?_
    rw [C.cone.2]
    refine Measure.ae_ae_of_ae_prod (p := fun q : PlaneField × PlaneRay => planeArea γ q.1 (Sk08.inTrace q.2) = 0 ∧ slitOne γ q.2 q.1 = F0 (q.2, q.1)) ?_
    filter_upwards [(S08K.n8k2 hγ hw0).2.2, hF0] with p h2 h3
    have := h3 0
    rw [shift_zero] at this
    exact ⟨h2.1, this⟩
  have c1 : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ a ∂rayL γ w, Thin γ (h1 (u (κ n)) ω) a ∧ ∀ ψ, SlitChart a ψ →
      F1 (a, shift (h1 (u (κ n)) ω) (-u (κ n))) = unitChart γ .area (ofStrip γ (chg γ quantumStrip ψ (shift (h1 (u (κ n)) ω) (-u (κ n))))) := by
    refine ae_all_iff.2 fun n => ?_
    refine ae_of_ae_map (C.circle _ (hpos n)).1 (p := fun h => ∀ᵐ a ∂rayL γ w, Thin γ h a ∧ ∀ ψ, SlitChart a ψ →
      F1 (a, shift h (-u (κ n))) = unitChart γ .area (ofStrip γ (chg γ quantumStrip ψ (shift h (-u (κ n)))))) ?_
    rw [(C.circle _ (hpos n)).2]
    refine Measure.ae_ae_of_ae_prod (p := fun q : PlaneField × PlaneRay => Thin γ q.1 q.2 ∧ ∀ ψ, SlitChart q.2 ψ →
      F1 (q.2, shift q.1 (-u (κ n))) = unitChart γ .area (ofStrip γ (chg γ quantumStrip ψ (shift q.1 (-u (κ n)))))) ?_
    filter_upwards [thin_circle hγ hw, hF1, R1.chart] with p h2 h3 h4
    exact ⟨h2, fun ψ c => (h3 _).symm.trans (h4.2 ψ c _).symm⟩
  have c2 : ∀ᵐ ω ∂P, (∀ r : ℝ, planeArea γ (hs ω) (Metric.ball 0 r) < ⊤) ∧ planeArea γ (hs ω) univ = ⊤ ∧
      ∀ B ⊆ points deletedPlane, IsOpen B → B.Nonempty → 0 < planeArea γ (hs ω) B :=
    ae_of_ae_map C.cone.1 (by rw [C.cone.2]; exact (good_cone hγ hw0).mono fun _ h => h.2)
  filter_upwards [c0, c1, c2, near_ae hγ hw0 C hv hpos hsm] with ω k0 k1 k2 k3
  -- the ray in the scale of the coupling
  simp only [fun n => avg_view hγ hw0 mF1 φ (shift (h1 (u (κ n)) ω) (-u (κ n))) (D (u (κ n)) ω)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((meas_cis φ).comp (mF1.comp ((Lib.N24_5.measurable_viewedAt _).prodMk measurable_const))).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun a => norm_cis _) ?_
  filter_upwards [ray_ae hγ hw, k0, ae_all_iff.2 fun n => view_ae hγ hw0 ((ray_ae hγ hw).and (k1 n)) (D (u (κ n)) ω)] with a a1 a2 a3
  have c : SlitChart a (slitMap a) := Classical.epsilon_spec (exists_chart a1.1)
  have lim := one_sample hγ k3.2 c (a1.2 _ c) k2.1 k2.2.1 a2.1 k2.2.2
    (fun n x => thin_view hγ (k3.1 n) (a3 n).1.1 (a3 n).2.1 c (u (κ n)) x) φ
  have e : ∀ n, F1 (a.viewedAt (D (u (κ n)) ω), shift (h1 (u (κ n)) ω) (-u (κ n))) =
      unitChart γ .area (ofStrip γ (chg γ quantumStrip (slitMap a) (far1 γ h1 D (u (κ n)) ω))) := fun n => by
    rw [(a3 n).2.2 _ (chart_view c _), read_view c]; rfl
  simp only [e, ← a2.2]
  exact (S03F1.continuous_cis.tendsto _).comp lim

end MoT.S09D2
