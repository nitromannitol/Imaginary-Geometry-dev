import MoT.S03A1AP
import MoT.S03S2B

/-!
# A10a, part B: a zero boundary field, split along a small disk

`Spl P Z w R Z' Y g`: on `B_R(w)` the field `Z` is an independent sum of the zero boundary field `Z'` of `B_R(w)` and of the harmonic function `g`;
`Y` is the rest, `Y = g` in the disk and `Y = Z` off it. `Spl.sq`: the second moment of `g(x) - g(w)` from the Green functions ("the difference of
the Green kernels (the constant `log(1/(2ε))` cancels)").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03A1A MoT.S03S2

/-- The round average which is used here; at the scale `s` it is `S03A3.mol`. -/
def rb : ℂ → ℝ := LQGMetric.MarkovWeyl2.rbump 1

theorem isMoll_rb : IsMoll rb where
  smooth := LQGMetric.MarkovWeyl2.contDiff_rbump 1
  nonneg := LQGMetric.MarkovWeyl2.rbump_nonneg 1
  mass := LQGMetric.MarkovWeyl2.integral_rbump one_pos
  supp z hz := by
    unfold rb LQGMetric.MarkovWeyl2.rbump LQGMetric.MarkovWeyl2.rbump0
    rw [expNegInvGlue.zero_of_nonpos (by nlinarith), zero_div]
  radial := LQGMetric.MarkovWeyl2.isRad_rbump 1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window}

structure Spl (P : Measure Ω) (Z : Ω → Fld U) (w : ℂ) (R : ℝ) (Z' : Ω → Fld (ballW w R)) (Y : Ω → Fld U) (g : Ω → ℂ → ℝ) : Prop where
  zb : GFF P Z' fun _ => 0
  mY : Measurable Y
  indep : IndepFun Z' Y P
  harm : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (g ω) (Metric.ball w R)
  eq : ∀ᵐ ω ∂P, restrictField (ballW w R) (Z ω) = Z' ω + regular (ballW w R) (g ω)
  reg : ∀ᵐ ω ∂P, restrictField (ballW w R) (Y ω) = regular (ballW w R) (g ω)
  off : ∀ᵐ ω ∂P, ∀ φ : Test U, Disjoint (tsupport φ) (Metric.closedBall w R) → Z ω φ = Y ω φ

theorem exists_spl (hU : Bornology.IsBounded (points U)) {Z : Ω → Fld U} (hZ : GFF P Z fun _ => 0) {w : ℂ} {R : ℝ}
    (hw : ballW w R ≤ U) : ∃ Z' Y g, Spl P Z w R Z' Y g := by
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hZ
  obtain ⟨G, hG, hG'⟩ := InteractingSLE.GFF.exists_markovMap hw (LQGMetric.zbAdmissible_of_isBounded hU)
  have H := hG' hz
  set V := ballW w R with hV
  let p : Ω → (ℂ → ℝ) → Prop := fun ω g => InnerProductSpace.HarmonicOnNhd g (V : Set ℂ) ∧
    ∀ φ : Test V, InteractingSLE.GFF.restrictDist V (Z ω - G (Z ω)) φ = ∫ x, g x * φ x
  let g : Ω → ℂ → ℝ := fun ω => Classical.epsilon (p ω)
  have hg : ∀ᵐ ω ∂P, p ω (g ω) := by
    filter_upwards [H.ae_harmonic] with ω h using Classical.epsilon_spec h
  have hmY : Measurable fun ω => Z ω - G (Z ω) := Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    (Lib.N2_3R.measurable_fld_iff.1 hz.measurable φ).sub (Lib.N2_3R.measurable_fld_iff.1 (hG.comp hz.measurable) φ)
  have hreg : ∀ᵐ ω ∂P, restrictField V (Z ω - G (Z ω)) = regular V (g ω) := by
    filter_upwards [hg] with ω h
    rw [← S03F2.eq_regular h.2, ← Lib.N25_2.restrictField_eq hw]
  refine ⟨fun ω => InteractingSLE.GFF.restrictDist V (G (Z ω)), fun ω => Z ω - G (Z ω), g,
    gff_iff_zb.2 ⟨hP, H.isZeroBoundaryGFF⟩, hmY, ?_, hg.mono fun ω h => h.1, ?_, hreg, ?_⟩
  · exact H.indepFun.comp (InteractingSLE.GFF.measurable_restrictDist V) measurable_id
  · filter_upwards [hreg] with ω h
    rw [← h, ← Lib.N25_2.restrictField_eq hw, ← rest_add hw, add_sub_cancel]
  · filter_upwards [H.ae_restrictDist_outside_eq_zero] with ω h φ hφ
    set W := InteractingSLE.GFF.outsideOpens V U
    have hs : tsupport φ ⊆ points W := fun x hx => ⟨φ.tsupport_subset hx, fun hx' =>
      Set.disjoint_left.1 hφ hx (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx')⟩
    have e : LQGMetric.GM.testIncl W U (asTest W φ) = φ := DFunLike.ext _ _ fun x => by
      rw [congrFun (LQGMetric.GM.coe_testIncl (InteractingSLE.GFF.outsideOpens_le V U) (asTest W φ)) x]
      exact S10.asTest_coe φ.contDiff φ.hasCompactSupport hs x
    have h1 := congrArg (fun T : Fld W => T (asTest W φ)) h
    change G (Z ω) (LQGMetric.GM.testIncl W U (asTest W φ)) = 0 at h1
    rw [e] at h1
    change _ = Z ω φ - G (Z ω) φ
    rw [h1, sub_zero]

variable {Z Y : Ω → Fld U} {w : ℂ} {R : ℝ} {Z' : Ω → Fld (ballW w R)} {g : Ω → ℂ → ℝ}

theorem as_mt (hw : ballW w R ≤ U) {x : ℂ} {s : ℝ} (hx : Metric.closedBall x (Real.exp (-s)) ⊆ Metric.ball w R) :
    asTest U (mt (ballW w R) rb s x) = mt U rb s x := by
  ext y
  have h2 : Metric.closedBall x (Real.exp (-s)) ⊆ points U := hx.trans hw
  rw [S03F1.asTest_apply hw, mt_coe isMoll_rb h2, mt_coe (U := ballW w R) isMoll_rb hx]

/-- The averages of a field with values `T + g` in the disk. -/
theorem ev_add (hw : ballW w R ≤ U) {h : Fld U} {T : Fld (ballW w R)} {u : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball w R))
    (he : restrictField (ballW w R) h = T + regular (ballW w R) u) {x : ℂ} {s : ℝ}
    (hx : Metric.closedBall x (Real.exp (-s)) ⊆ Metric.ball w R) : h (mt U rb s x) = T (mt (ballW w R) rb s x) + u x := by
  rw [← as_mt hw hx, ← S03F1.restrict_eval hw, he, add_app]
  congr 1
  have hc : ContinuousOn u (points (ballW w R)) := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
  rw [reg_apply (loc_cont hc)]
  simp_rw [mt_coe (U := ballW w R) isMoll_rb hx]
  exact mean_harm isMoll_rb Metric.isOpen_ball hu hx

theorem Spl.ev (H : Spl P Z w R Z' Y g) (hw : ballW w R ≤ U) : ∀ᵐ ω ∂P, ∀ (x : ℂ) (s : ℝ),
    Metric.closedBall x (Real.exp (-s)) ⊆ Metric.ball w R →
      Z ω (mt U rb s x) = Z' ω (mt (ballW w R) rb s x) + g ω x ∧ Y ω (mt U rb s x) = g ω x := by
  filter_upwards [H.harm, H.eq, H.reg] with ω h1 h2 h3 x s hx
  refine ⟨ev_add hw h1 h2 hx, ?_⟩
  have := ev_add hw (T := 0) h1 (by rw [h3, zero_add]) hx
  rw [this]; exact zero_add _

/-! ## The variance of the harmonic part -/

/-- `g(x,x) - 2 g(x,w) + g(w,w)` for the regular part `g` of the Green function of `B_r(z)`. -/
def os (z : ℂ) (r : ℝ) (x w : ℂ) : ℝ := -zbg z r x x - 2 * -zbg z r x w + -zbg z r w w

theorem pair_diff (z : ℂ) (r : ℝ) {x w : ℂ} {s : ℝ} (hx : Metric.closedBall x (Real.exp (-s)) ⊆ Metric.ball z r)
    (hw : Metric.closedBall w (Real.exp (-s)) ⊆ Metric.ball z r) :
    S03F1.pair (zbK z r) (mt (ballW z r) rb s x - mt (ballW z r) rb s w : Test (ballW z r))
      (mt (ballW z r) rb s x - mt (ballW z r) rb s w : Test (ballW z r)) =
      (dl rb s x (atScale rb x s) - 2 * dl rb s x (atScale rb w s) + dl rb s w (atScale rb w s)) + os z r x w := by
  have H : Split (ballW z r) (zbK z r) (fun z' w => -zbg z r z' w) fun _ => 0 := split_zb z r
  have ha : ∀ y, al (ballW z r) (fun _ => 0) rb s y = 0 := fun y => by simp [al]
  rw [S03F1.pair_sub_sub H.ker, H.pair_mt isMoll_rb isMoll_rb hx hx, H.pair_mt isMoll_rb isMoll_rb hx hw,
    H.pair_mt isMoll_rb isMoll_rb hw hw, ha, ha]
  unfold os; ring

theorem gau_zb {z : ℂ} {r : ℝ} {T : Ω → Fld (ballW z r)} (hT : GFF P T fun _ => 0) : S03F1.Gau ⊤ (zbK z r) P T :=
  S03F1.isGauss_iff_gau.1 (zb_gauss (gff_iff_zb.1 hT).2)

theorem ker_zb (z : ℂ) (r : ℝ) : S03F1.Ker (ballW z r) (zbK z r) := (split_zb z r).ker

/-- The increment of the harmonic part, read by averages. -/
def inc (Y : Ω → Fld U) (s : ℝ) (w x : ℂ) (ω : Ω) : ℝ := Y ω (mt U rb s x) - Y ω (mt U rb s w)

theorem Spl.sq {z : ℂ} {r : ℝ} {Z Y : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) (H : Spl P Z w R Z' Y g) (hw : ballW w R ≤ ballW z r)
    {x : ℂ} {s : ℝ} (hx : Metric.closedBall x (Real.exp (-s)) ⊆ Metric.ball w R) (hx' : Metric.closedBall w (Real.exp (-s)) ⊆ Metric.ball w R) :
    MemLp (inc Y s w x) 2 P ∧ ∫ ω, inc Y s w x ω ^ 2 ∂P = os z r x w - os w R x w := by
  have hP := hZ.1
  set δ : Test (ballW z r) := mt (ballW z r) rb s x - mt (ballW z r) rb s w with hδ
  set δ' : Test (ballW w R) := mt (ballW w R) rb s x - mt (ballW w R) rb s w with hδ'
  have G := gau_zb hZ
  have G' := gau_zb H.zb
  have K := ker_zb z r
  have K' := ker_zb w R
  have m := G.memLp K (φ := δ) trivial
  have m' := G'.memLp K' (φ := δ') trivial
  have e : ∀ᵐ ω ∂P, Z ω δ = Z' ω δ' + inc Y s w x ω := by
    filter_upwards [H.ev hw] with ω h
    obtain ⟨h1, h2⟩ := h x s hx
    obtain ⟨h3, h4⟩ := h w s hx'
    unfold inc
    rw [hδ, hδ', map_sub, map_sub, h1, h3, h2, h4]; ring
  have mI : MemLp (inc Y s w x) 2 P := (m.sub m').ae_eq (by
    filter_upwards [e] with ω h
    simp only [Pi.sub_apply]; rw [h]; ring)
  refine ⟨mI, ?_⟩
  have hin : IndepFun (fun ω => Z' ω δ') (inc Y s w x) P :=
    H.indep.comp (S03F1.measurable_eval δ') ((S03F1.measurable_eval (mt (ballW z r) rb s x)).sub (S03F1.measurable_eval (mt (ballW z r) rb s w)))
  have h0 : ∫ ω, Z' ω δ' * inc Y s w x ω ∂P = 0 := by
    have := hin.integral_mul_eq_mul_integral m'.1 mI.1
    simp only [Pi.mul_apply] at this
    rw [this, G'.mean K' trivial, zero_mul]
  have h1 := G.sq K (φ := δ) trivial
  have h2 := G'.sq K' (φ := δ') trivial
  have h3 : ∫ ω, Z ω δ ^ 2 ∂P = ∫ ω, Z' ω δ' ^ 2 ∂P + 2 * ∫ ω, Z' ω δ' * inc Y s w x ω ∂P + ∫ ω, inc Y s w x ω ^ 2 ∂P := by
    have i1 : Integrable (fun ω => Z' ω δ' ^ 2) P := m'.integrable_sq
    have i2 : Integrable (fun ω => 2 * (Z' ω δ' * inc Y s w x ω)) P := (m'.integrable_mul mI).const_mul 2
    have i3 : Integrable (fun ω => inc Y s w x ω ^ 2) P := mI.integrable_sq
    have i12 : Integrable (fun ω => Z' ω δ' ^ 2 + 2 * (Z' ω δ' * inc Y s w x ω)) P := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_congr_ae ?_
    filter_upwards [e] with ω h
    rw [h]; ring
  rw [h1, h2, h0, hδ, hδ', pair_diff z r (hx.trans hw) (hx'.trans hw), pair_diff w R hx hx'] at h3
  linarith

end MoT.S03A10A
