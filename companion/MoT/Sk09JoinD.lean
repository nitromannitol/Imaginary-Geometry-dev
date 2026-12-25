import MoT.Sk09JoinB
import MoT.Sk09JoinC
import MoT.S09D2L
import MoT.Sk06JoinA
import MoT.Sk09JoinA

/-!
# Section 9, the join, part D: 9d, Theorem 9.1 for `w ≥ k/2`

`n9d` is proved from `n9b2` (observed pin), `S09D2.circle_limit` (unit circle pin), `S09D1.slit_reads` (the readings are Borel), the uniform shift and the gauge of 5.M4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk09

open Anc Anc6 Anc7 Anc8

theorem continuous_cis' : Continuous cis := by unfold cis; fun_prop

theorem norm_cis' (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem norm_mean_cis_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → ℝ) :
    ‖∫ ω, cis (X ω) ∂P‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ω => (norm_cis' _).le)).trans ?_
  simp

/-- One real coordinate of a character, moved into `[0,1]`. -/
theorem lintegral_cis {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    ∫⁻ ω, ENNReal.ofReal ((1 + L (cis (X ω))) / 2) ∂P = ENNReal.ofReal ((1 + L (∫ ω, cis (X ω) ∂P)) / 2) := by
  have hi : Integrable (fun ω => cis (X ω)) P :=
    Integrable.of_bound (continuous_cis'.measurable.comp_aemeasurable hX).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cis' _).le)
  have hb : ∀ ω, 0 ≤ (1 + L (cis (X ω))) / 2 := fun ω => by
    have := (abs_le.1 ((hL (cis (X ω))).trans (norm_cis' _).le)).1
    linarith
  have hi2 : Integrable (fun ω => (1 + L (cis (X ω))) / 2) P := ((integrable_const 1).add (L.integrable_comp hi)).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ hb), integral_div, integral_add (integrable_const 1) (L.integrable_comp hi),
    L.integral_comp_comm hi]
  simp

theorem bead_rescale (γ : ℝ) {s : ℝ} (hs : 0 < s) (h : HField) : Bead.of γ (rescale γ s 0 h) = Bead.of γ h := by
  unfold rescale
  rw [shift_zero]
  refine (Quot.sound ⟨s, hs, ?_⟩).symm
  exact Prod.ext rfl (funext fun i => i.elim0)

theorem scaleOf_pos {A : ℝ → ℝ≥0∞} {m : ℝ≥0∞} (h : ∃! x : ℝ, 0 < x ∧ A x = m) : 0 < scaleOf A ⊤ m := by
  obtain ⟨x, ⟨h0, hx⟩, hu⟩ := h
  have e : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ A a = m} = {x} := by
    ext y
    exact ⟨fun hy => hu y ⟨hy.1, hy.2.2⟩, fun hy => by rw [mem_singleton_iff.1 hy]; exact ⟨h0, ENNReal.ofReal_lt_top, hx⟩⟩
  unfold scaleOf
  rw [e, ite_eq_left (singleton_nonempty x), csInf_singleton]
  exact h0

/-- The wedge and its area-one chart are the same surface. -/
theorem unitWedge_bead {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) :
    (unitWedge γ w .area).map (Bead.of γ) = (thickField γ w).map (Bead.of γ) := by
  obtain ⟨hm, hg⟩ := (MoT.Sk06.gauge hγ).1 w .area hw
  unfold unitWedge
  rw [AEMeasurable.map_map_of_aemeasurable (Bead.measurable_of γ).aemeasurable hm]
  refine Measure.map_congr ?_
  filter_upwards [hg] with h hh
  have h1 := hh.1 1 one_pos
  rw [ENNReal.ofReal_one] at h1
  exact bead_rescale γ (scaleOf_pos h1) h

/-- The two limits have the same characters. -/
theorem characters_eq {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) (φ : Test hWin) :
    ∫ k, cis (k φ) ∂unitWedge γ w .area = ∫ p, cis (slitOne γ p.2 p.1 φ) ∂coneRay γ w := by
  have hw0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have := prob_wpLaw hγ hw0
  have hP : IsProbabilityMeasure (circleRay γ w) := by unfold circleRay; infer_instance
  have hP' : IsProbabilityMeasure (coneRay γ w) := by unfold coneRay; infer_instance
  have hU : IsProbabilityMeasure (unitWedge γ w .area) := by unfold unitWedge; infer_instance
  have E := inwardPair_circleRay hγ hw0
  obtain ⟨c, hc, h1⟩ := n9b2 hγ hw E
  obtain ⟨F, hF, hread⟩ := ((MoT.S09D1.slit_reads hγ hw).1 E).read
  have hsh : Measurable fun q : (PlaneField × PlaneRay) × ℝ => F (q.1.2, shift q.1.1 q.2) :=
    hF.comp ((measurable_snd.comp measurable_fst).prodMk
      (Lib.N25_2.measurable_shiftMap.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hφ : Measurable fun q : (PlaneField × PlaneRay) × ℝ => F (q.1.2, shift q.1.1 q.2) φ := (S03F1.measurable_eval φ).comp hsh
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) →
      L (∫ k, cis (k φ) ∂unitWedge γ w .area) = L (∫ p, cis (slitOne γ p.2 p.1 φ) ∂coneRay γ w) := by
    intro L hL
    have hcont : Continuous fun z : ℂ => ENNReal.ofReal ((1 + L z) / 2) :=
      ENNReal.continuous_ofReal.comp ((continuous_const.add L.continuous).div_const 2)
    have hs := soft (P := circleRay γ w) (g := fun q => ENNReal.ofReal ((1 + L (cis (F (q.1.2, shift q.1.1 q.2) φ))) / 2))
      (hcont.measurable.comp (continuous_cis'.measurable.comp hφ))
      (fun q => by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have := (abs_le.1 ((hL (cis (F (q.1.2, shift q.1.1 q.2) φ))).trans (norm_cis' _).le)).2
        linarith) hc
      (l₁ := ENNReal.ofReal ((1 + L (∫ k, cis (k φ) ∂unitWedge γ w .area)) / 2))
      (l₂ := ENNReal.ofReal ((1 + L (∫ p, cis (slitOne γ p.2 p.1 φ) ∂coneRay γ w)) / 2)) ?_ ?_
    · have b1 := (abs_le.1 ((hL _).trans (norm_mean_cis_le (P := unitWedge γ w .area) fun k : HField => k φ))).1
      have b2 := (abs_le.1 ((hL _).trans (norm_mean_cis_le (P := coneRay γ w) fun p => slitOne γ p.2 p.1 φ))).1
      rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at hs
      linarith
    · refine ((hcont.tendsto _).comp (h1 φ)).congr fun b => ?_
      have hb : AEMeasurable (fun p : PlaneField × PlaneRay => F (p.2, shift p.1 (c p - b)) φ) (circleRay γ w) :=
        hφ.comp_aemeasurable (aemeasurable_id.prodMk (hc.sub_const b))
      refine Eq.trans ?_ (lintegral_cis hb L hL).symm
      refine congrArg (fun z => ENNReal.ofReal ((1 + L z) / 2)) (integral_congr_ae ?_)
      filter_upwards [hread] with p hp
      exact congrArg (fun k : HField => cis (k φ)) (hp (c p - b))
    · refine ((hcont.tendsto _).comp (MoT.S09D2.circle_limit hγ hw φ)).congr fun b => ?_
      have hb : AEMeasurable (fun p : PlaneField × PlaneRay => F (p.2, shift p.1 (-b)) φ) (circleRay γ w) :=
        hφ.comp_aemeasurable (aemeasurable_id.prodMk aemeasurable_const)
      refine Eq.trans ?_ (lintegral_cis hb L hL).symm
      refine congrArg (fun z => ENNReal.ofReal ((1 + L z) / 2)) (integral_congr_ae ?_)
      filter_upwards [hread] with p hp
      exact congrArg (fun k : HField => cis (k φ)) (hp (-b))
  exact Complex.ext (key Complex.reCLM Complex.abs_re_le_norm) (key Complex.imCLM Complex.abs_im_le_norm)

/-- **9d, Theorem 9.1 for `w ≥ k/2`** (`12-inward.tex` lines 125 to 137, 164): the slit plane cut from the cone of weight `w` along the independent
ray, with the ends `0` and `∞`, is as a surface a wedge of weight `w`. -/
theorem n9d {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) :
    HasLawOn (coneRay γ w) (fun p => Bead.of γ (slitField γ p.2 p.1)) ((thickField γ w).map (Bead.of γ)) := by
  have hw0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have := prob_wpLaw hγ hw0
  have hP' : IsProbabilityMeasure (coneRay γ w) := by unfold coneRay; infer_instance
  have hU : IsProbabilityMeasure (unitWedge γ w .area) := by unfold unitWedge; infer_instance
  have R := (MoT.S09D1.slit_reads hγ hw).2
  obtain ⟨F, hF, hread⟩ := R.read
  have hm : AEMeasurable (fun p : PlaneField × PlaneRay => slitOne γ p.2 p.1) (coneRay γ w) := by
    refine (hF.comp (measurable_snd.prodMk measurable_fst)).aemeasurable.congr ?_
    filter_upwards [hread] with p hp
    have := hp 0
    simp only [shift_zero] at this
    exact this.symm
  have hlaw : (coneRay γ w).map (fun p => slitOne γ p.2 p.1) = unitWedge γ w .area := by
    refine S03F1.fld_law_ext fun φ => ?_
    rw [characters_eq hγ hw φ, integral_map (f := fun k : HField => cis (k φ)) hm
      (continuous_cis'.measurable.comp (S03F1.measurable_eval φ)).aestronglyMeasurable]
  have he : (fun p : PlaneField × PlaneRay => Bead.of γ (slitOne γ p.2 p.1)) =ᵐ[coneRay γ w]
      fun p => Bead.of γ (slitField γ p.2 p.1) := R.bead
  refine ⟨((Bead.measurable_of γ).comp_aemeasurable hm).congr he, ?_⟩
  rw [← Measure.map_congr he, ← unitWedge_bead hγ hw, ← hlaw,
    AEMeasurable.map_map_of_aemeasurable (Bead.measurable_of γ).aemeasurable hm]
  rfl

end MoT.Sk09
