import MoT.S03S2AB
import MoT.S03S2AA
import MoT.S03A9A

/-!
# 6.P3, part D: the inverse first moment of the Dirichlet mass of a disk of radius `δ` is `C δ^{-γQ}`

Scaling (3.A4) of the first inverse moment of the central mass (3.A9a).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P3

open Anc S03S2 S03S2A
open Sk03 (simil)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost every field of the class is good. -/
theorem ae_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, Sk03.AreaGood γ h := by
  filter_upwards [S03A2.area_class hγ U μ hμ, S03A2M.class_test.1 U μ hμ] with h h1 h2
  exact ⟨h1.self.lim, h1.self.bands, h2⟩

/-- A zero boundary field of a disk plus a random continuous function lies in the class. -/
theorem dom_sum {c : ℂ} {r : ℝ} [IsProbabilityMeasure P] {Z G : Ω → Fld (ballW c r)} (hZ : LQGMetric.IsZeroBoundaryGFF (ballW c r) Z P)
    (hG : AEMeasurable G P)
    (h : ∀ᵐ ω ∂P, ∃ u : ℂ → ℝ, ContinuousOn u (points (ballW c r)) ∧ G ω = Z ω + regular (ballW c r) u) : DomGFF (ballW c r) (P.map G) := by
  let p : Ω → (ℂ → ℝ) → Prop := fun ω u => ContinuousOn u (points (ballW c r)) ∧ G ω = Z ω + regular (ballW c r) u
  have he : G =ᵐ[P] fun ω => Z ω + regular (ballW c r) (if h : ∃ u, p ω u then h.choose else fun _ => 0) := by
    filter_upwards [h] with ω hω
    have h' : ∃ u, p ω u := hω
    simp only [h', ↓reduceDIte]
    exact h'.choose_spec.2
  refine ⟨Ω, _, P, Z, fun ω => if h : ∃ u, p ω u then h.choose else fun _ => 0, gff_iff_zb.2 ⟨inferInstance, hZ⟩, fun ω => ?_, hG.congr he,
    Measure.absolutelyContinuous_of_eq (Measure.map_congr he)⟩
  by_cases h' : ∃ u, p ω u
  · simp only [h', ↓reduceDIte]; exact h'.choose_spec.1
  · simp only [h', ↓reduceDIte]; exact continuousOn_const

theorem loc_disk_of_dom {c : ℂ} {r : ℝ} {μ : Measure (Fld (ballW c r))} (H : DomGFF (ballW c r) μ) : LocGFF (ballW c r) μ :=
  locGFF_of fun z hz => by
    obtain ⟨s, hs, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((ballW c r).isOpen.mem_nhds hz)
    exact ⟨s, hs, h, dom_ball H (Metric.ball_subset_closedBall.trans h)⟩

theorem reg_zero (U : Window) : regular U (fun _ => 0) = 0 := Lib.N25_2.regular_zero U

theorem zb_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {c : ℂ} {r : ℝ} [IsProbabilityMeasure P] {Z : Ω → Fld (ballW c r)}
    (hZ : LQGMetric.IsZeroBoundaryGFF (ballW c r) Z P) : ∀ᵐ ω ∂P, Sk03.AreaGood γ (Z ω) :=
  ae_of_ae_map hZ.measurable.aemeasurable (ae_good hγ (loc_disk_of_dom (dom_sum hZ hZ.measurable.aemeasurable
    (Eventually.of_forall fun ω => ⟨fun _ => 0, continuousOn_const, by rw [reg_zero, add_zero]⟩))))

/-! ## The similarity `z ↦ ρ z + c` of the unit disk onto `B_ρ(c)` -/

section Simil
variable {c : ℂ} {ρ : ℝ}

theorem simil_img (hρ : 0 < ρ) (r : ℝ) : simil (ρ : ℂ) c '' Metric.ball 0 r = Metric.ball c (ρ * r) := by
  have h0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h1 := simil_ball h0 c c (ρ * r)
  rw [sub_self, zero_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, mul_div_cancel_left₀ _ hρ.ne'] at h1
  rw [← h1, image_preimage_eq_of_subset]
  exact fun w _ => ⟨_, simil_back h0 c w⟩

theorem simil_onto (hρ : 0 < ρ) : simil (ρ : ℂ) c '' points (ballW 0 1) = points (ballW c ρ) := by
  have := simil_img (c := c) hρ 1
  rwa [mul_one] at this

theorem conf_simil (hρ : 0 < ρ) : Conf (simil (ρ : ℂ) c) (ballW 0 1) (ballW c ρ) :=
  simil_conf (Complex.ofReal_ne_zero.2 hρ.ne') c (mapsTo_iff_image_subset.2 (simil_onto hρ).subset)

theorem corr_simil (γ : ℝ) (hρ : 0 < ρ) (z : ℂ) : corr γ (simil (ρ : ℂ) c) z = Q γ * Real.log ρ := by
  unfold corr
  rw [(simil_deriv (ρ : ℂ) c z).deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

end Simil

/-- **The inverse first moment of the Dirichlet mass**: `E μ(B_δ(c))⁻¹ ≤ C (2δ)^{-γQ}` for the zero boundary field of `B_{2δ}(c)`. -/
theorem inv_disk {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : ℂ) (δ : ℝ), 0 < δ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : Ω → Fld (ballW c (2 * δ))),
      LQGMetric.IsZeroBoundaryGFF (ballW c (2 * δ)) Z P →
        ∫⁻ ω, (qArea γ (Z ω) (Metric.ball c δ))⁻¹ ∂P ≤ ENNReal.ofReal (Real.exp (-(γ * (Q γ * Real.log (2 * δ))))) * C := by
  have hG := Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))) (zero_loc (ballW 0 1))
  set μ₀ : Measure (Fld (ballW 0 1)) := gffLaw (ballW 0 1) fun _ => 0
  have h0 := (S03A9A.central_mass hγ one_pos (Fld (ballW 0 1)) _ μ₀).1 0 1 id one_pos hG
  obtain ⟨hP₀, hZ₀⟩ := gff_iff_zb.1 hG
  refine ⟨_, h0.ne, fun c δ hδ Ω _ P _ Z hZ => ?_⟩
  have hρ : 0 < 2 * δ := by linarith
  have hc := conf_simil (c := c) hρ
  have hZ₁ := (gff_iff_zb.1 (comp_zb hc (simil_onto hρ) (gff_iff_zb.2 ⟨inferInstance, hZ⟩))).2
  have hl : P.map (fun ω => S03F1.comp (ballW 0 1) (simil ((2 * δ : ℝ) : ℂ) c) (Z ω)) = μ₀ := by
    have := hZ₁.map_eq hZ₀
    rwa [Measure.map_id] at this
  have mA : Measurable fun h : Fld (ballW 0 1) => (qArea γ h (Metric.ball 0 (1 / 2))) ^ (-1 : ℝ) :=
    ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp ((S03A2M.choice_borel γ).1 _).1).pow_const _
  have e0 : ∫⁻ h, qArea γ (id h) (Metric.ball 0 (1 / 2)) ^ (-1 : ℝ) ∂μ₀ =
      ∫⁻ ω, qArea γ (S03F1.comp (ballW 0 1) (simil ((2 * δ : ℝ) : ℂ) c) (Z ω)) (Metric.ball 0 (1 / 2)) ^ (-1 : ℝ) ∂P := by
    rw [← hl]; exact lintegral_map mA hZ₁.measurable
  rw [e0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [zb_good hγ hZ, zb_good hγ hZ₁] with ω g1 g2
  have hs : Metric.ball (0 : ℂ) (1 / 2) ⊆ points (ballW 0 1) := Metric.ball_subset_ball (by norm_num)
  have a1 := (S03A4.area_chart hγ g1 hc).2 _ hs Metric.isOpen_ball.measurableSet
  rw [simil_img hρ, show 2 * δ * (1 / 2) = δ by ring, chg_eq γ hc] at a1
  have e2 : regular (ballW 0 1) (corr γ (simil ((2 * δ : ℝ) : ℂ) c)) = regular (ballW 0 1) fun _ => Q γ * Real.log (2 * δ) :=
    reg_congr fun z _ => corr_simil γ hρ z
  rw [e2, (S03A2M.area_add hγ g2 (u := fun _ => Q γ * Real.log (2 * δ)) continuousOn_const).2,
    withDensity_apply _ Metric.isOpen_ball.measurableSet, setLIntegral_const] at a1
  rw [← a1, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (Or.inl ENNReal.ofReal_ne_top), ENNReal.rpow_neg_one,
    Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

end MoT.S06P3
