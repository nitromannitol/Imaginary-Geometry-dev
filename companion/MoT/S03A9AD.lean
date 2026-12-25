import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S03A9AC
import MoT.S03A4
import MoT.S03A5
import MoT.S03S2D

/-!
# A9a, part D: the area of the concentric half of a disk

`low_area`: the hypothesis of `neg_of_low` for the area, from the Weyl rule (3.A2) and the rule of charts (3.A4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A9A

open MoT.Anc MoT.Sk03

/-! ## What is used -/

/-- 3.A2a, the event. -/
theorem area_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, AreaGood γ h := by
  filter_upwards [S03A2.area_class hγ U μ hμ, S03A2M.class_test.1 U μ hμ] with h H ht
  exact ⟨H.self.lim, H.self.bands, ht⟩

/-- 3.A2b. -/
theorem edge_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} {μ : Measure (Fld U)} (hJ : FlatEdge U J) (hμ : LocGFFEdge U J μ) :
    ∀ᵐ h ∂μ, EdgeGood γ J h := by
  filter_upwards [S03A2.edge_class hγ U J μ hJ hμ, S03A2M.class_test.2.1 U J μ hJ hμ] with h H ht
  exact ⟨H.self.lim, H.self.bands, ht⟩

/-- 3.A2d. -/
theorem edge_add {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U ∪ onLine J)) :
    edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) :=
  (S03A2.edge_event hJ (γ := γ) (h := h) ⟨H.lim, H.bands⟩).weyl u hu

/-! ## The field of the disk -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem add_zero_reg {U : Window} (T : Fld U) : T + regular U (fun _ => 0) = T := by
  rw [Lib.N25_2.regular_zero, add_zero]

theorem dom_gff {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) : DomGFF (ballW z r) (P.map Z) := by
  have hm := (S03S2.gff_iff_zb.1 hZ).2.measurable
  refine ⟨Ω, _, P, Z, fun _ _ => 0, hZ, fun _ => continuousOn_const, ?_, ?_⟩
  · simp only [add_zero_reg]; exact hm.aemeasurable
  · simp only [add_zero_reg]; exact Measure.AbsolutelyContinuous.rfl

theorem loc_gff {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) : LocGFF (ballW z r) (P.map Z) := by
  refine S03S2.locGFF_of fun w hw => ?_
  obtain ⟨s, hs, hsb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((ballW z r).isOpen.mem_nhds hw)
  have hle : ballW w s ≤ ballW z r := Metric.ball_subset_closedBall.trans hsb
  refine ⟨s, hs, hsb, ?_⟩
  have h1 := S03S2.domGFF_chg 1 (show Bornology.IsBounded (points (ballW z r)) from Metric.isBounded_ball) (S03S2.conf_incl hle) (dom_gff hZ)
  rwa [show chg 1 (ballW w s) id = restrictField (U := ballW z r) (ballW w s) from funext fun k => S03S2.chg_incl 1 hle k] at h1

theorem ae_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) :
    ∀ᵐ ω ∂P, AreaGood γ (Z ω) :=
  ae_of_ae_map (S03S2.gff_iff_zb.1 hZ).2.measurable.aemeasurable (area_good hγ (loc_gff hZ))

theorem area_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {z : ℂ} {r : ℝ} (hr : 0 < r) {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) :
    ∀ᵐ ω ∂P, qArea γ (Z ω) (Metric.ball z (r / 2)) ≠ 0 := by
  have h := ae_of_ae_map (S03S2.gff_iff_zb.1 hZ).2.measurable.aemeasurable ((S03A5.diffuse_support hγ).1 _ _ (loc_gff hZ))
  filter_upwards [h] with ω hω
  exact (hω.2 _ (Metric.ball_subset_ball (by linarith)) Metric.isOpen_ball ⟨z, Metric.mem_ball_self (by linarith)⟩).ne'

/-- A density bounded below. -/
theorem dens_ge {X : Type} [MeasurableSpace X] {ν : Measure X} {A : Set X} (hA : MeasurableSet A) {f : X → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ x ∈ A, a ≤ f x) : a * ν A ≤ ν.withDensity f A := by
  rw [withDensity_apply _ hA, ← setLIntegral_const]
  exact setLIntegral_mono' hA h

theorem corr_sim (γ : ℝ) {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : ℂ) : corr γ (sim z ζ r s) w = Q γ * Real.log (s / r) := by
  unfold corr
  rw [(sim_deriv z ζ r s w).deriv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- `h ∘ ψ` from the coordinate change. -/
theorem comp_eq (γ : ℝ) {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {V U : Window} (hψ : Conf (sim z ζ r s) V U) (h : Fld U) :
    S03F1.comp V (sim z ζ r s) h = chg γ V (sim z ζ r s) h + regular V fun _ => -(Q γ * Real.log (s / r)) := by
  have e : regular V (corr γ (sim z ζ r s)) = regular V fun _ => Q γ * Real.log (s / r) :=
    S03S2.reg_congr fun w _ => corr_sim γ hr hs w
  have h0 : regular V (fun _ : ℂ => Q γ * Real.log (s / r) + -(Q γ * Real.log (s / r))) =
      regular V (fun _ => Q γ * Real.log (s / r)) + regular V fun _ => -(Q γ * Real.log (s / r)) :=
    S03S2.reg_add (S03S2.loc_cont continuousOn_const) (S03S2.loc_cont continuousOn_const)
  rw [S03S2.chg_eq γ hψ, e, add_assoc, ← h0]
  simp only [add_neg_cancel]
  exact (add_zero_reg _).symm

/-- **The mass of the disk against the mass of the copy.** -/
theorem low_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hle : ballW ζ s ≤ ballW z r)
    (hhalf : Metric.ball ζ (s / 2) ⊆ Metric.ball z (r / 2)) {T : Fld (ballW z r)} {T' : Fld (ballW ζ s)} (hT : AreaGood γ T)
    (hT' : AreaGood γ T') {g : ℂ → ℝ} {M : ℝ} (hg : ContinuousOn g (Metric.ball ζ s))
    (he : restrictField (ballW ζ s) T = T' + regular (ballW ζ s) g) (hM : ∀ w ∈ Metric.closedBall ζ (s / 2), |g w| ≤ M) :
    ENNReal.ofReal (Real.exp (γ * (Q γ * Real.log (s / r))) * Real.exp (-γ * M)) *
      qArea γ (S03F1.comp (ballW z r) (sim z ζ r s) T') (Metric.ball z (r / 2)) ≤ qArea γ T (Metric.ball z (r / 2)) := by
  have hψ := sim_conf (z := z) (ζ := ζ) hr hs
  have hz : Metric.ball z (r / 2) ⊆ points (ballW z r) := Metric.ball_subset_ball (by linarith)
  have hζ : Metric.ball ζ (s / 2) ⊆ points (ballW ζ s) := Metric.ball_subset_ball (by linarith)
  obtain ⟨a1, a2⟩ := S03A4.area_chart hγ hT' hψ
  obtain ⟨-, b2⟩ := S03A2M.area_add hγ a1 (u := fun _ => -(Q γ * Real.log (s / r))) continuousOn_const
  obtain ⟨-, c2⟩ := S03A2M.area_add hγ hT' (u := g) hg
  obtain ⟨-, d2⟩ := S03A4.area_chart hγ hT (S03S2.conf_incl hle)
  have hmul : ∀ a : ℝ, 0 ≤ a → Real.exp a * Real.exp (-a) = 1 := fun a _ => by rw [← Real.exp_add]; simp
  have e1 : qArea γ (S03F1.comp (ballW z r) (sim z ζ r s) T') (Metric.ball z (r / 2)) =
      ENNReal.ofReal (Real.exp (-(γ * (Q γ * Real.log (s / r))))) * qArea γ T' (Metric.ball ζ (s / 2)) := by
    rw [comp_eq γ hr hs hψ, b2, withDensity_const, Measure.smul_apply, smul_eq_mul, a2 _ hz Metric.isOpen_ball.measurableSet]
    rw [show r / 2 = r * (1 / 2) by ring, sim_image hr hs, show s * (1 / 2) = s / 2 by ring, mul_neg]
  have e2 : qArea γ T (Metric.ball ζ (s / 2)) = qArea γ (T' + regular (ballW ζ s) g) (Metric.ball ζ (s / 2)) := by
    have := d2 _ hζ Metric.isOpen_ball.measurableSet
    rw [S03S2.chg_incl γ hle, he, image_id] at this
    exact this.symm
  refine le_trans ?_ (measure_mono hhalf)
  rw [e1, e2, c2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine dens_ge Metric.isOpen_ball.measurableSet fun w hw => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := neg_abs_le (g w)
  have h2 := hM w (Metric.ball_subset_closedBall hw)
  nlinarith [hγ.1]

/-- **A9a for the area.** -/
theorem area_neg {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : 0 < p) {z : ℂ} {r : ℝ} (hr : 0 < r) {Z : Ω → Fld (ballW z r)}
    (hZ : GFF P Z fun _ => 0) : ∫⁻ ω, qArea γ (Z ω) (Metric.ball z (r / 2)) ^ (-p) ∂P < ⊤ := by
  have hs : 0 < r / 8 := by positivity
  let ζ : Fin 2 → ℂ := fun i => z + ((r * off i : ℝ) : ℂ)
  obtain ⟨hζ, hd⟩ := geom hr (ζ := ζ) fun _ => rfl
  have hle : ∀ i, ballW (ζ i) (r / 8) ≤ ballW z r := fun i => Metric.ball_subset_ball' (by rw [hζ]; linarith)
  refine neg_of_low (lam := γ) hr hs hle hd (F := fun T => qArea γ T (Metric.ball z (r / 2)))
    ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp ((S03A2M.choice_borel γ).1 _).1) hp (Real.exp_pos (γ * (Q γ * Real.log (r / 8 / r))))
    (fun Ω _ P Z h => area_pos hγ hr h) (fun i Ω _ P Z Z' h h' => ?_) hZ
  filter_upwards [ae_area hγ h, ae_area hγ h'] with ω h1 h2 g M hg he hM
  exact low_area hγ hr hs (hle i) (Metric.ball_subset_ball' (by rw [hζ]; linarith)) h1 h2 hg he hM

end MoT.S03A9A
