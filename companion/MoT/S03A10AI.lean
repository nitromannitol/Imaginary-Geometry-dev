import MoT.S03A10AC
import MoT.S03A10AD
import MoT.S03A10AG
import MoT.S03A10AH

/-!
# A10a, part I: the error `D_ε(w)` at one point

`Fe γ ε h w = γ⁻¹ log μ_h(B_ε(w)) - h_ε(w)`. `Spl.cmp`: splitting along `B_R(w)` changes `Fe` by at most the oscillation of the harmonic part.
`bound`: `Fe - Q log (2ε)` is bounded in `L²`, uniformly in `w ∈ K` and small `ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03A1A MoT.S03S2 MoT.Sk03

def Fe (γ ε : ℝ) {V : Window} (h : Fld V) (w : ℂ) : ℝ := lg γ ε h w - ev V rb ((-Real.log ε, w), h)

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem exp_sl {ε : ℝ} (hε : 0 < ε) : Real.exp (-(-Real.log ε)) = ε := by rw [neg_neg, Real.exp_log hε]

theorem meas_Fe (γ ε : ℝ) {V : Window} (w : ℂ) : Measurable fun h : Fld V => Fe γ ε h w := by
  have h2 : Measurable fun h : Fld V => (((-Real.log ε, w), h) : (ℝ × ℂ) × Fld V) := measurable_const.prodMk measurable_id
  exact (meas_lg γ ε w).sub (Measurable.comp (g := ev V rb) (measurable_ev isMoll_rb V) h2)

/-- The constant of the submean inequality. -/
theorem exists_M : ∃ M : ℝ, 0 < M ∧ ∀ z, |rb z| ≤ M := by
  obtain ⟨M, h0, h⟩ := isMoll_rb.bdd
  exact ⟨M + 1, by linarith, fun z => (h z).trans (by linarith)⟩

variable {z w : ℂ} {r R : ℝ} {Z Y : Ω → Fld (ballW z r)} {Z' : Ω → Fld (ballW w R)} {g : Ω → ℂ → ℝ}

theorem Spl.cmp (hγ : γ ∈ Ioo 0 2) (hZ : GFF P Z fun _ => 0) (H : Spl P Z w R Z' Y g) (hw : ballW w R ≤ ballW z r) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ z, |rb z| ≤ M) {ε B : ℝ} (hε : 0 < ε) (hR : 2 * ε ≤ R)
    (hB : ∀ x ∈ Metric.closedBall w (3 * ε / 2), os z r x w + 3 * (‖x - w‖ / R) ^ 2 ≤ B)
    (h0 : ∀ᵐ ω ∂P, qArea γ (Z ω) (Metric.ball w ε) ≠ 0 ∨ qArea γ (Z' ω) (Metric.ball w ε) ≠ 0) :
    (∀ᵐ ω ∂P, qArea γ (Z ω) (Metric.ball w ε) ≠ 0) ∧
      eLpNorm (fun ω => Fe γ ε (Z ω) w - Fe γ ε (Z' ω) w) 2 P ≤ ENNReal.ofReal (9 * π * M * √B) := by
  have hP := hZ.1
  have hR0 : 0 < R := by linarith
  have hc : Metric.closedBall w ε ⊆ points (ballW w R) := Metric.closedBall_subset_ball (by linarith)
  have hs : Real.exp (-(-Real.log (ε / 4))) = ε / 4 := exp_sl (by positivity)
  have hin : ∀ x ∈ Metric.closedBall w (3 * ε / 2), Metric.closedBall x (Real.exp (-(-Real.log (ε / 4)))) ⊆ Metric.ball w R := fun x hx => by
    rw [hs]; exact Metric.closedBall_subset_ball' (by linarith [Metric.mem_closedBall.1 hx])
  have key : ∀ᵐ ω ∂P, ∀ t, (∀ x ∈ Metric.ball w ε, |g ω x - g ω w| ≤ t) → qArea γ (Z ω) (Metric.ball w ε) ≠ 0 ∧
      |Fe γ ε (Z ω) w - Fe γ ε (Z' ω) w| ≤ t := by
    filter_upwards [H.harm, H.eq, H.ev hw, good_zb hγ hZ, good_zb hγ H.zb, h0] with ω k1 k2 k3 G G' k0 t ht
    have hcu : ContinuousOn (g ω) (points (ballW w R)) := fun x hx => (k1 x hx).1.continuousAt.continuousWithinAt
    obtain ⟨a1, -, a3⟩ := lg_add hγ hw hcu k2 G G' hc k0 ht
    refine ⟨a1, ?_⟩
    have hx : Metric.closedBall w (Real.exp (-(-Real.log ε))) ⊆ Metric.ball w R := by rw [exp_sl hε]; exact hc
    have e1 := (k3 w _ hx).1
    unfold Fe
    rw [ev_eq (hx.trans hw), ev_eq (U := ballW w R) hx, e1]
    refine le_trans (le_of_eq ?_) a3
    congr 1; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [H.harm, key] with ω k1 k
    have hcu : ContinuousOn (fun x => |g ω x - g ω w|) (Metric.closedBall w ε) := fun x hx =>
      (((k1 x (hc hx)).1.continuousAt.sub continuousAt_const).abs).continuousWithinAt
    obtain ⟨t, ht⟩ := (isCompact_closedBall w ε).exists_bound_of_continuousOn hcu
    exact (k t fun x hx => by simpa using ht x (Metric.ball_subset_closedBall hx)).1
  · refine H.osc hw hM hM0 hε hR hs (fun x hx => ?_) (key.mono fun ω k t ht => (k t ht).2)
    have hww : w ∈ Metric.closedBall w (3 * ε / 2) := Metric.mem_closedBall_self (by positivity)
    obtain ⟨m, e⟩ := H.sq hZ hw (hin x hx) (hin w hww)
    refine ⟨m, ?_⟩
    have := os_center (w := w) hR0 (x := x) (by linarith [mem_closedBall_iff_norm.1 hx])
    rw [e]; linarith [hB x hx]

/-- Scaling of the central mass. -/
theorem scale_bound (hγ : γ ∈ Ioo 0 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (w : ℂ) (R : ℝ), 0 < R →
    ∀ Z' : Ω → Fld (ballW w R), GFF P Z' (fun _ => 0) →
      eLpNorm (fun ω => lg γ (R / 2) (Z' ω) w - Q γ * Real.log R) 2 P ≤ ENNReal.ofReal C := by
  have hT : GFF (gffLaw (ballW 0 1) fun _ => 0) id fun _ => 0 :=
    Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) (zero_loc _)
  set P₀ := gffLaw (ballW 0 1) fun _ => 0
  have hfin := unit_mom hγ hT
  refine ⟨(eLpNorm (fun ω => lg γ (1 / 2) (id ω : Fld (ballW 0 1)) 0) 2 P₀).toReal, ENNReal.toReal_nonneg, fun Ω _ P w R hR Z' hZ' => ?_⟩
  rw [ENNReal.ofReal_toReal hfin.ne]
  have hT' := comp_zb_aff w hR hT
  have hlaw := (gff_iff_zb.1 hZ').2.map_eq (gff_iff_zb.1 hT').2
  have hm : Measurable fun h : Fld (ballW w R) => lg γ (R / 2) h w - Q γ * Real.log R := (meas_lg γ (R / 2) w).sub_const _
  have e1 := eLpNorm_map_measure (μ := P) (p := 2) (g := fun h : Fld (ballW w R) => lg γ (R / 2) h w - Q γ * Real.log R)
    hm.aestronglyMeasurable hZ'.2.1.aemeasurable
  have e2 := eLpNorm_map_measure (μ := P₀) (p := 2) (g := fun h : Fld (ballW w R) => lg γ (R / 2) h w - Q γ * Real.log R)
    hm.aestronglyMeasurable hT'.2.1.aemeasurable
  rw [hlaw, e2] at e1
  refine (e1.symm.trans (eLpNorm_congr_ae ?_)).le
  filter_upwards [good_zb hγ hT, pos_zb hγ one_pos hT] with T G h0
  exact lg_scale hγ w hR G h0

/-- The average of the zero boundary field of `B_{2ε}(w)` at the scale `ε`. -/
theorem avg_bound {ε : ℝ} (hε : 0 < ε) {T : Ω → Fld (ballW w (2 * ε))} (hT : GFF P T fun _ => 0) :
    eLpNorm (fun ω => ev (ballW w (2 * ε)) rb ((-Real.log ε, w), T ω)) 2 P ≤ ENNReal.ofReal (√(logEnergy rb + Real.log 2)) := by
  have hc : Metric.closedBall w (Real.exp (-(-Real.log ε))) ⊆ points (ballW w (2 * ε)) := by
    rw [exp_sl hε]; exact Metric.closedBall_subset_ball (by linarith)
  have G := gau_zb hT
  have K := ker_zb w (2 * ε)
  simp_rw [ev_eq hc]
  rw [eLpNorm_eq_sqrt (G.memLp K (φ := mt (ballW w (2 * ε)) rb (-Real.log ε) w) trivial).integrable_sq, G.sq K trivial]
  have H : Split (ballW w (2 * ε)) (zbK w (2 * ε)) (fun z' x => -zbg w (2 * ε) z' x) fun _ => 0 := split_zb w (2 * ε)
  rw [H.pair_mt isMoll_rb isMoll_rb hc hc, dl_self isMoll_rb]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (le_of_eq ?_))
  have h2 : zbg w (2 * ε) w w = -Real.log (2 * ε) := by
    unfold zbg
    rw [sub_self, zero_mul, sub_zero, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.log_pow]
    push_cast; ring
  rw [h2, Real.log_mul two_ne_zero hε.ne']
  simp [al]
  ring

end MoT.S03A10A
