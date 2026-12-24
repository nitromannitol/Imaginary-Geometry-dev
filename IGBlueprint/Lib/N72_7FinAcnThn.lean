import IGBlueprint.Lib.N72_7FinAcnNea
import IGBlueprint.Lib.N72_7FinAbfNul
import IGBlueprint.Lib.N72_7FinAbf
import IGBlueprint.Lib.N25_2Pin

/-!
# Node 72.7, `AbsCut`: the boundary value fixes the constant

`Thn`: along one sequence of thin tests the field `rd` has the limit of the boundary value `beta`. It is `Wide` and holds almost surely for each legal word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_7Fin.Abf (exists_test lim_of_bv res_thin bv_mono flat_law ctr thin_cap)

variable {p : ConeProfile} {ρ τ : ℝ} {w : Word}

/-- The test. -/
def tf : PlaneTest := exists_test.choose

theorem tf_spec : tsupport tf ⊆ closedBall ctr (1/32) ∧ 0 < ∫ z : ℂ, tf z := exists_test.choose_spec

/-- The limit along the thin tests. -/
def Lim (b : ℝ) : Set (Fld cap) := {k | Tendsto (fun n => k (asTest cap (thinTest tf n))) atTop (𝓝 (b * ∫ z : ℂ, tf z))}

theorem lim_meas (b : ℝ) : MeasurableSet (Lim b) := measurableSet_tendsto _ fun _ => N25_2.measurable_eval _

theorem mass_thin (n : ℕ) : mass (asTest cap (thinTest tf n)) = ∫ z : ℂ, tf z := by
  have h := N59_2Fin.integral_thin_mul tf n (fun _ => 1)
  simp only [one_mul] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun z => N59_2Fin.asTest_thin (thin_cap tf_spec.1 n) z)

theorem lim_shift {b : ℝ} {k : Fld cap} (h : k ∈ Lim b) (c : ℝ) : shift k c ∈ Lim (b + c) := by
  have h1 : Tendsto (fun n => k (asTest cap (thinTest tf n)) + c * ∫ z : ℂ, tf z) atTop (𝓝 (b * (∫ z : ℂ, tf z) + c * ∫ z : ℂ, tf z)) := h.add_const _
  rw [← add_mul] at h1
  refine h1.congr fun n => ?_
  rw [N25_2Pin.shift_apply, mass_thin]

/-- **Two fields with the same limit which differ by a constant are equal.** -/
theorem lim_unique {b c : ℝ} {k k' : Fld cap} (h : k ∈ Lim b) (h' : k' ∈ Lim b) (e : k' = shift k c) : k' = k := by
  have h1 := lim_shift h c
  rw [← e] at h1
  have h2 := mul_right_cancel₀ tf_spec.2.ne' (tendsto_nhds_unique h' h1)
  have h3 : c = 0 := by linarith
  rw [e, h3, N21_2Fin.shift_zero]

theorem lim_bv {b : ℝ} {T : HField} (h : boundaryValue T (Ioo (-(1/2)) (1/2)) b) : restrictField cap T ∈ Lim b :=
  (lim_of_bv h tf_spec.1).congr fun n => (res_thin tf_spec.1 n T).symm

/-- The set of words and fields. -/
def Thn (p : ConeProfile) (ρ : ℝ) : Set ((Word × ℝ) × HField) := {q | rd (dual p.K) ρ q.1.2 (centeredOut (dual p.K) q.2) ∈ Lim (beta p)}

theorem wide_thn (p : ConeProfile) (h0 : 0 < ρ) (h1 : ρ < 1) : Wide p.K (Thn p ρ) := by
  intro μ _ _
  have a1 : Measurable fun q : (Word × ℝ) × HField => (centeredOut (dual p.K) q.2, q.1.2) := ((N56_9Fin.meas_out (dual p.K)).comp measurable_snd).prodMk measurable_fst.snd
  exact (((rd_meas h0 h1 (dual p.K)).comp a1) (lim_meas _)).nullMeasurableSet

theorem flat_lim (p : ConeProfile) : ∀ᵐ g ∂(flat p).law, restrictField cap g ∈ Lim (beta p) := by
  rw [flat_law]
  filter_upwards [N64_1Fin.bv_const (beta p)] with g hg
  exact lim_bv (bv_mono hg (subset_univ _))

theorem thn_full (hp : Fit p) (hc : crit p.K < p.c) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : Clean p w ρ τ) : ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Thn p ρ := by
  have hK : 4 < p.K := hp.1.1
  have hk := N47_2Fin.dual_flowing hK
  have hb := N47_2Fin.outerSteps_valid p.K w
  have h41 : Local41 (dual p.K) := (IGBlueprint.n4_1 _ hk.1).1
  have hA := LA_valid hp hc
  have hB := LB_valid hp hc h0 h1 hC
  have hE := (h41 _ _ _ N0_valid hA hB (LAB_match hp h0 h1 hC)).1
  have hS : MeasurableSet {q : Curve × Fld cap | q.2 ∈ Lim (beta p + c0 p)} := measurable_snd (lim_meas _)
  have a1 : ∀ᵐ g ∂(w0 p).field (dual p.K), (LA p).localField N0 (dual p.K) g ∈ Lim (beta p + c0 p) := by
    rw [show (w0 p).field (dual p.K) = _ from (tw_law (flat_valid p) hk.1).symm]
    have hm : Measurable fun g : HField => (LA p).localField N0 (dual p.K) g :=
      N27_1Q8.meas_pull (V := cap) (differentiableOn_id) (injOn_id _) (fun z hz => cap_im hz) (continuousOn_const.mul continuousOn_const)
    refine (ae_map_iff (shift_meas _).aemeasurable (hm (lim_meas _))).2 ((flat_lim p).mono fun g hg => ?_)
    have e : (LA p).localField N0 (dual p.K) (shift g (c0 p)) = shift (restrictField cap g) (c0 p) := by
      show coordField cap (fun z => z) (fun _ => 0) (chi (dual p.K)) (shift g (c0 p)) = _
      rw [field_shift id_sym id_lift, ← N27_3Fin.pullAdd_self (fun z hz => cap_im hz)]
      congr 1
      exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) g
    show (LA p).localField N0 (dual p.K) (shift g (c0 p)) ∈ _
    rw [e]
    exact lim_shift hg _
  have a2 : ∀ᵐ x ∂paired (dual p.K) (w0 p), (LA p).localField N0 (dual p.K) x.2 ∈ Lim (beta p + c0 p) := by
    rw [← graph_pair hk.1 (w0_legal hp hc).1]
    have hm : Measurable fun g : HField => (LA p).localField N0 (dual p.K) g :=
      N27_1Q8.meas_pull (V := cap) (differentiableOn_id) (injOn_id _) (fun z hz => cap_im hz) (continuousOn_const.mul continuousOn_const)
    refine (ae_map_iff ?_ (hm.comp measurable_snd (lim_meas _))).2 a1
    exact ((N15_6.fieldGraph_graphPath hk.1 (w0_legal hp hc).1).1.prodMk measurable_id).aemeasurable
  have a3 : ∀ᵐ x ∂paired (dual p.K) (w1 p w), (LB p w ρ τ).localField N0 (dual p.K) x.2 ∈ Lim (beta p + c0 p) := by
    have b1 : ∀ᵐ q ∂(LA p).experiment N0 (dual p.K), q ∈ {q : Curve × Fld cap | q.2 ∈ Lim (beta p + c0 p)} :=
      (ae_map_iff (N4_1.experiment_aemeasurable N0_valid hA hk.1) hS).2 a2
    exact ae_of_ae_map (N4_1.experiment_aemeasurable N0_valid hB hk.1) (hE.2.ae_le b1)
  have hr := w1_ready hp hc h0 h1 hC
  have a4 : ∀ᵐ g ∂(w1 p w).field (dual p.K), (LB p w ρ τ).localField N0 (dual p.K) g ∈ Lim (beta p + c0 p) :=
    ae_graph hk.1 hr.1 (Q := fun x => (LB p w ρ τ).localField N0 (dual p.K) x.2 ∈ Lim (beta p + c0 p)) a3
  rw [show (w1 p w).field (dual p.K) = _ from (tw_law hb hk.1).symm] at a4
  have a5 := ae_of_ae_map (shift_meas _).aemeasurable a4
  rw [← N56_9Fin.out_law] at a5
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable a5] with g hg
  have e : (LB p w ρ τ).localField N0 (dual p.K) (shift (centeredOut (dual p.K) g) (c0 p)) = shift (rd (dual p.K) ρ τ (centeredOut (dual p.K) g)) (c0 p) := by
    show coordField cap (et ρ τ) (ea ρ τ) (chi (dual p.K)) (shift (centeredOut (dual p.K) g) (c0 p)) = _
    rw [field_shift (et_sym h0 h1 hC.1) (ea_lift h0 h1 hC.1)]
    unfold rd; rw [ct_eq hC.1]
  have hg' : shift (rd (dual p.K) ρ τ (centeredOut (dual p.K) g)) (c0 p) ∈ Lim (beta p + c0 p) := e ▸ (hg : _ ∈ Lim (beta p + c0 p))
  have h3 := lim_shift hg' (-c0 p)
  rw [show beta p + c0 p + -c0 p = beta p by ring] at h3
  have h4 : shift (shift (rd (dual p.K) ρ τ (centeredOut (dual p.K) g)) (c0 p)) (-c0 p) = rd (dual p.K) ρ τ (centeredOut (dual p.K) g) :=
    N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring
  rw [h4] at h3
  exact h3

end IGBlueprint.Lib.N72_7Fin.Acn
