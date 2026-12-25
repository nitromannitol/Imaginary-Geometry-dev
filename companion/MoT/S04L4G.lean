import MoT.S04L4E
import MoT.S03F1

/-!
# L4, part G: the last-zero chart is a pinned free field with an insertion
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L4

open Anc S03F1 S03F3

variable {U : Window} {G : ℂ → ℂ → ℝ} {v d : ℝ}

/-- Two-sided Brownian motion plus the lateral field is the pinned free field. -/
theorem pinned_law (hv : Lat U G v) {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}
    (hK : (U = ⊤ ∧ K = kerC ∧ σ = circ) ∨ (U = hWin ∧ K = kerH ∧ σ = semi)) :
    HasLawOn ((radLaw v).prod (gaussField U G)) (fun q => q.2 + radFld U q.1) (gaussField U (pinKer K σ)) := by
  have hne : hWin ≠ ⊤ := fun h => by
    have h0 : (0 : ℂ) ∈ points hWin := by rw [h]; trivial
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h0)
  have key : IsGauss U (pinKer K σ) (gaussField U (pinKer K σ)) id ∧ ∃ R : Fld U → C(ℝ, ℝ), Measurable R ∧
      HasLawOn (gaussField U (pinKer K σ)) (fun h => (R h, h - radFld U (R h))) ((radLaw v).prod (gaussField U G)) := by
    cases hv
    · rcases hK with ⟨h, -⟩ | ⟨-, rfl, rfl⟩
      · exact absurd h hne
      · have h1 := gauss_self ⟨_, isGaussField_pin .half semi_pin.1⟩
        obtain ⟨R, mR, hR⟩ := radial_half
        exact ⟨h1, R, mR, (hR h1).1⟩
    · rcases hK with ⟨-, rfl, rfl⟩ | ⟨h, -⟩
      · have h1 := gauss_self ⟨_, isGaussField_pin .plane circ_pin.1⟩
        obtain ⟨R, mR, hR⟩ := radial_plane
        exact ⟨h1, R, mR, (hR h1).1⟩
      · exact absurd h.symm hne
  obtain ⟨-, R, mR, hR, hRl⟩ := key
  have hprob := (gpath_rad (pos_of_lat hv).le).prob
  obtain ⟨r, mr, hr⟩ := exists_rad (pos_of_lat hv).le U
  have mF : Measurable fun q : C(ℝ, ℝ) × Fld U => q.2 + r q.1 := Lib.N2_3R.measurable_fld_iff.2 fun ψ =>
    ((Lib.N25_2.measurable_eval ψ).comp measurable_snd).add (((Lib.N25_2.measurable_eval ψ).comp mr).comp measurable_fst)
  have hE : (fun q : C(ℝ, ℝ) × Fld U => q.2 + radFld U q.1) =ᵐ[(radLaw v).prod (gaussField U G)] fun q => q.2 + r q.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with q hq
    rw [hq.2.1]
  refine ⟨mF.aemeasurable.congr hE.symm, ?_⟩
  rw [Measure.map_congr hE, ← hRl, AEMeasurable.map_map_of_aemeasurable mF.aemeasurable hR]
  conv_rhs => rw [← Measure.map_id (μ := gaussField U (pinKer K σ))]
  refine Measure.map_congr ?_
  have h2 : ∀ᵐ h ∂gaussField U (pinKer K σ), r (R h) = radFld U (R h) := by
    have h3 : ∀ᵐ q ∂(radLaw v).prod (gaussField U G), r q.1 = radFld U q.1 :=
      Measure.quasiMeasurePreserving_fst.ae (hr.mono fun X hX => hX.2.1)
    rw [← hRl] at h3
    exact ae_of_ae_map hR h3
  filter_upwards [h2] with h hh
  show h - radFld U (R h) + r (R h) = h
  rw [hh, sub_add_cancel]

/-- Two-sided Brownian motion, with `b.1` on the left. -/
def bmL (v : ℝ) (b : TwoSided) : C(ℝ, ℝ) :=
  ⟨fun x => √v * ((b.2.1 0 x.toNNReal - b.2.1 0 0) + (b.1 (-x).toNNReal - b.1 0)), by fun_prop⟩

theorem mp_bmL (v : ℝ) : MeasurePreserving (bmL v) twoSided (radLaw v) := by
  let g : HalfPath × HalfPath → C(ℝ, ℝ) := fun q => ⟨fun x => √v * ((q.1 x.toNNReal - q.1 0) + (q.2 (-x).toNNReal - q.2 0)), by fun_prop⟩
  have hg : Measurable g := by
    refine Continuous.measurable (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    show Continuous fun p : (HalfPath × HalfPath) × ℝ => √v * ((p.1.1 p.2.toNNReal - p.1.1 0) + (p.1.2 (-p.2).toNNReal - p.1.2 0))
    fun_prop
  have h1 : MeasurePreserving (g ∘ fun b : TwoSided => (b.1, b.2.1 0)) twoSided ((wiener.prod wiener).map g) :=
    MeasurePreserving.comp ⟨hg, rfl⟩ twoSided_pair
  have h2 : MeasurePreserving (g ∘ Prod.swap ∘ fun b : TwoSided => (b.1, b.2.1 0)) twoSided ((wiener.prod wiener).map g) :=
    MeasurePreserving.comp ⟨hg, rfl⟩ (Measure.measurePreserving_swap.comp twoSided_pair)
  have h3 : radLaw v = (wiener.prod wiener).map g := h1.map_eq
  rw [h3]; exact h2

/-- The difference of the conditioned motion and the free one: a continuous radial function, zero in the unit disk. -/
def bump (v d : ℝ) (b : TwoSided) (z : ℂ) : ℝ :=
  let k : ℝ≥0 → ℝ := fun t => condPos v d b.2.1 t - d * t - √v * b.2.1 0 t
  k (Real.posLog ‖z‖).toNNReal - k 0

theorem continuous_bump (v d : ℝ) (b : TwoSided) : Continuous (bump v d b) := by
  have h1 : Continuous fun t : ℝ≥0 => condPos v d b.2.1 t - d * t - √v * b.2.1 0 t := by
    have := continuous_condPos v d b.2.1
    fun_prop
  exact (h1.comp (continuous_real_toNNReal.comp (Real.continuous_posLog.comp continuous_norm))).sub continuous_const

/-- **L4 (c).** -/
theorem ambient_aux (γ : ℝ) (hv : Lat U G v) {α : ℝ} : ∀ᵐ p ∂fieldSample U G,
    (p.2 + radFld U (bmL v p.1)) + regular U (fun z => -α * Real.log ‖z‖ + bump v (Q γ - α) p.1 z) =
      radField γ (Anc.lastZero v (Q γ - α) p.1) p.2 := by
  have hB : ∀ᵐ b ∂twoSided, Tme (bmL v b) := by
    obtain ⟨r, -, h⟩ := exists_rad (pos_of_lat hv).le U
    rw [← (mp_bmL v).map_eq] at h
    exact (ae_of_ae_map (mp_bmL v).measurable.aemeasurable h).mono fun b hb => tme_iff.2 hb.1
  filter_upwards [ae_sample (S04B1.ae_zero v (Q γ - α)), ae_sample (ae_tme_hz v (Q γ - α)), ae_sample hB,
    ae_sample (S04B1.measurePreserving_fst₃.quasiMeasurePreserving.ae
      ((measurePreserving_eval (fun _ : Fin 3 => wiener) 0).quasiMeasurePreserving.ae
        S04B1.isPreBrownianReal_coord.eval_zero_ae_eq_zero))] with p h0 h1 h2 h3
  set d := Q γ - α with hd
  rw [lastZero_eq h0]
  refine Lib.N25_2.fld_ext fun φ => ?_
  have hi : LocallyIntegrable fun z : ℂ => -α * Real.log ‖z‖ + bump v d p.1 z :=
    (loc_log.smul (-α)).add (continuous_bump v d p.1).locallyIntegrable
  rw [radField_apply γ h1]
  show p.2 φ + regular U (fun z => bmL v p.1 (Real.log ‖z‖)) φ + regular U _ φ = _
  rw [Lib.N25_2.regular_apply (LocallyIntegrable.locallyIntegrableOn h2 _), Lib.N25_2.regular_apply (hi.locallyIntegrableOn _),
    add_assoc, ← integral_add (int_test h2 φ) (int_test hi φ), ← integral_const_mul,
    ← integral_sub (int_test h1 φ) ((int_test loc_log φ).const_mul _)]
  congr 2
  funext z
  rw [← add_mul, ← mul_assoc, ← sub_mul]
  congr 1
  rw [← lastZero_eq h0]
  show √v * ((p.1.2.1 0 (Real.log ‖z‖).toNNReal - p.1.2.1 0 0) + (p.1.1 (-Real.log ‖z‖).toNNReal - p.1.1 0)) + (-α * Real.log ‖z‖ +
    ((condPos v d p.1.2.1 (Real.posLog ‖z‖).toNNReal - d * ((Real.posLog ‖z‖).toNNReal : ℝ) - √v * p.1.2.1 0 (Real.posLog ‖z‖).toNNReal) -
      (condPos v d p.1.2.1 0 - d * ((0 : ℝ≥0) : ℝ) - √v * p.1.2.1 0 0))) = Anc.lastZero v d p.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖
  rw [h3, h0.1, h0.2, NNReal.coe_zero, Real.coe_toNNReal _ Real.posLog_nonneg]
  unfold Anc.lastZero
  split_ifs with hx
  · rw [show Real.posLog ‖z‖ = Real.log ‖z‖ from max_eq_right hx, Real.toNNReal_of_nonpos (neg_nonpos.2 hx), h0.1, hd]; ring
  · have hx := (not_le.1 hx).le
    rw [show Real.posLog ‖z‖ = 0 from max_eq_left hx, Real.toNNReal_of_nonpos hx, Real.toNNReal_zero, h3, h0.2, hd]; ring

end MoT.S04L4
