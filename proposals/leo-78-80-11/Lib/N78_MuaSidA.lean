import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.ExtWangWuLevelAut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N30_2FinReflect
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N77_4DeformPole
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N77_4DeformGap
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N4_3Rep

/-! Node 78.1, the branch of the argument of a chamber chart: the points of the chart of a chamber, curves, boundedness of a trace.
Taken over from `IGBlueprint/QScratch/SideSame.lean` (commit ae51ffd5, team/w3, l. 31 to 285) of the other group, text and names unchanged. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3

variable (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
  (D : Chamber) (hD : D ∈ I.disks A second)
include hI hA hD

namespace Piece

omit hI hA hD in
/-- Two arguments of the derivative of one map on the half plane differ by a constant multiple
of `2π`. -/
theorem lift_sub_const {g : ℂ → ℂ} {τ τ' : ℂ → ℝ} (h : Lift QuantumZipper.H g τ)
    (h' : Lift QuantumZipper.H g τ') : ∃ k : ℤ, ∀ ζ ∈ QuantumZipper.H, τ' ζ = τ ζ + k * (2 * π) := by
  have hH : IsPreconnected QuantumZipper.H :=
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
  set f : ℂ → ℝ := fun ζ => (τ' ζ - τ ζ) / (2 * π) with hf
  have hfc : ContinuousOn f QuantumZipper.H := (h'.1.sub h.1).div_const _
  -- the difference of the two arguments is an integer multiple of `2π` at every point
  have hint : ∀ ζ ∈ QuantumZipper.H, ∃ n : ℤ, f ζ = n := by
    intro ζ hζ
    obtain ⟨hne, e⟩ := h.2 ζ hζ
    obtain ⟨-, e'⟩ := h'.2 ζ hζ
    have hc : cis (τ' ζ) = cis (τ ζ) := by
      have hn : (‖deriv g ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      exact mul_left_cancel₀ hn (e'.symm.trans e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    rw [hf]
    field_simp
    linarith
  have h0 : Complex.I ∈ QuantumZipper.H := by
    show (0 : ℝ) < Complex.I.im
    simp
  obtain ⟨k, hk⟩ := hint _ h0
  refine ⟨k, fun ζ hζ => ?_⟩
  obtain ⟨n, hn⟩ := hint ζ hζ
  -- a continuous integer valued function on the connected half plane is constant
  have : n = k := by
    by_contra hne
    have hmid : ∀ a b : ℤ, a < b → ∀ z ∈ QuantumZipper.H, ∀ w ∈ QuantumZipper.H,
        f z = a → f w = b → False := by
      intro a b hab z hz w hw ha hb
      have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      have hm : (a : ℝ) + 1 / 2 ∈ Icc (f z) (f w) := by
        rw [ha, hb]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨u, hu, hfu⟩ := hH.intermediate_value hz hw hfc hm
      obtain ⟨c, hc⟩ := hint u hu
      have h2 : (2 * c : ℝ) = 2 * a + 1 := by rw [← hc, hfu]; ring
      have h3 : 2 * c = 2 * a + 1 := by exact_mod_cast h2
      omega
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hmid n k hl ζ hζ _ h0 hn hk
    · exact hmid k n hl _ h0 ζ hζ hk hn
  have h2 : (τ' ζ - τ ζ) / (2 * π) = k := by
    rw [← this]
    exact hn
  have h3 := (div_eq_iff (by positivity : (2 * π : ℝ) ≠ 0)).1 h2
  linarith

omit hI hA in
/-- The chamber chart maps the half plane into the component of the cut strip which contains the
image of `i`. -/
theorem chart_mem : ∀ ζ ∈ QuantumZipper.H, localCoord D.chart ζ ∈
    connectedComponentIn (I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace)
      (localCoord D.chart Complex.I) := by
  -- A chamber lies in the open strip and off the first piece.
  have hU : ∀ w : ℂ, pt w ∈ D.U → w ∈ I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace := by
    intro w hw
    obtain ⟨z, -, e⟩ := hD.1
    have h := connectedComponentIn_subset _ _ (e ▸ hw)
    obtain ⟨v, hv, q⟩ := h.1
    exact ⟨OnePoint.coe_injective q ▸ hv, fun h' => h.2 (Or.inl h')⟩
  have hS : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hD.2.1
  -- The chart sends the half plane to finite points of the chamber.
  have hφ : ∀ ζ ∈ QuantumZipper.H,
      D.chart (pt ζ) = pt (localCoord D.chart ζ) ∧ pt (localCoord D.chart ζ) ∈ D.U := by
    intro ζ hζ
    have hu : D.chart (pt ζ) ∈ D.U := hS.1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
    obtain ⟨z, -, e⟩ := hD.1
    have h := connectedComponentIn_subset _ _ (e ▸ hu)
    obtain ⟨v, -, q⟩ := h.1
    have : localCoord D.chart ζ = v := by
      show value (D.chart (pt ζ)) = v
      rw [← q]
      rfl
    rw [this]
    exact ⟨q.symm, q ▸ hu⟩
  have hcont : ContinuousOn (localCoord D.chart) QuantumZipper.H := by
    intro ζ hζ
    refine (hS.1.1.1.2.2.2.2 ζ ⟨ζ, hζ, rfl⟩ ?_).continuousAt.continuousWithinAt
    rw [(hφ ζ hζ).1]
    exact OnePoint.coe_ne_infty _
  -- The image of the connected half plane is connected.
  have hpre : IsPreconnected (localCoord D.chart '' QuantumZipper.H) :=
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected.image _ hcont
  have hI0 : Complex.I ∈ QuantumZipper.H := by
    show (0 : ℝ) < Complex.I.im
    simp
  intro ζ hζ
  exact hpre.subset_connectedComponentIn (mem_image_of_mem _ hI0)
    (by rintro _ ⟨z, hz, rfl⟩; exact hU _ (hφ z hz).2) (mem_image_of_mem _ hζ)

omit hI hA hD in
/-- The end point of a curve given by a function is the value at time one. -/
theorem fin_ofFun {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) :
    (Curve.ofFun f).finish = f 1 := by
  show (Curve.ofRaw _).finish = f 1
  rw [IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  exact IGBlueprint.Lib.N1_2.ofFun_spec hf 1

omit hI hA hD in
/-- A curve moved by a continuous map ends at the image of its end. -/
theorem fin_map (c : Curve) {f : Sph → Sph} (hf : Continuous f) :
    (c.map f).finish = f c.finish :=
  fin_ofFun (hf.comp (IGBlueprint.Lib.N17_2Window.continuous_run c)).continuousOn

omit hI hA hD in
/-- A curve moved by a continuous map starts at the image of its start. -/
theorem start_map (c : Curve) {f : Sph → Sph} (hf : Continuous f) :
    (c.map f).start = f c.start :=
  IGBlueprint.Lib.N4_3Rep.start_ofFun
    (hf.comp (IGBlueprint.Lib.N17_2Window.continuous_run c)).continuousOn

omit hI hA hD in
/-- A part of a curve ends at the point of the curve at the end time of the part. -/
theorem part_finish (c : Curve) (a b : ℝ) : (c.part a b).finish = c.run b := by
  have cont : Continuous fun s : ℝ => c.run (a + (b - a) * s) :=
    (IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)
  unfold Curve.part
  rw [fin_ofFun cont.continuousOn]
  show c.run (a + (b - a) * 1) = c.run b
  congr 1
  ring

omit hI hA hD in
/-- Multiplication by `i` is continuous on the sphere. -/
theorem mulI_cont : Continuous (atInfinity (fun z : ℂ => z * Complex.I)) :=
  (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous

omit hI hA hD in
/-- A deck translation is continuous on the sphere. -/
theorem deck_cont (k : ℤ) : Continuous (atInfinity (deck k)) :=
  (Homeomorph.addRight ((fullTurn : ℂ) * k * Complex.I)).onePointCongr.continuous

omit hI hA hD in
/-- A deck translation is injective on the sphere. -/
theorem deck_inj (k : ℤ) : Function.Injective (atInfinity (deck k)) :=
  (Homeomorph.addRight ((fullTurn : ℂ) * k * Complex.I)).onePointCongr.injective

omit hI hA hD in
/-- The segment of the imaginary axis from height `x` to height `y` ends at height `y`. -/
theorem seg_finish (x y : ℝ) :
    ((linePiece x y).map (atInfinity (fun z => z * Complex.I))).finish =
      pt ((y : ℂ) * Complex.I) := by
  have lc : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have h : (linePiece x y).finish = realPt y := by
    show (Curve.ofFun _).finish = _
    rw [fin_ofFun lc.continuousOn]
    congr 1
    ring
  rw [fin_map _ mulI_cont, h]
  rfl

omit hI hA hD in
/-- Every point of a segment of the imaginary axis is a point of the axis. -/
theorem seg_mem {x y : ℝ} {w : Sph}
    (hw : w ∈ ((linePiece x y).map (atInfinity (fun z => z * Complex.I))).trace) :
    ∃ t : ℝ, w = pt ((t : ℂ) * Complex.I) := by
  have lc : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have h : (linePiece x y).trace = (fun t : ℝ => realPt (x + t * (y - x))) '' unitInterval :=
    IGBlueprint.Lib.N30_2Trace.trace_ofFun lc.continuousOn
  rw [IGBlueprint.Lib.N30_2Trace.trace_map _ mulI_cont, h] at hw
  obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hw
  exact ⟨x + t * (y - x), rfl⟩

omit hI hA hD in
/-- A joined curve runs only through its two parts. -/
theorem join_sub (a b : Curve) (h : a.finish = b.start) :
    (a.join b).trace ⊆ a.trace ∪ b.trace := by
  have c : Continuous fun t : ℝ => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1) := by
    refine Continuous.if_le ((IGBlueprint.Lib.N17_2Window.continuous_run a).comp (by fun_prop))
      ((IGBlueprint.Lib.N17_2Window.continuous_run b).comp (by fun_prop)) continuous_id
      continuous_const fun t ht => ?_
    have e1 : (2 : ℝ) * t = 1 := by rw [ht]; norm_num
    have e0 : (2 : ℝ) * t - 1 = 0 := by rw [e1]; norm_num
    rw [e0, e1]
    exact h
  unfold Curve.join
  rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun c.continuousOn]
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  split_ifs with h1
  · exact Or.inl ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · exact Or.inr ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

omit hI hA hD in
/-- A joined curve runs through the whole of its second part. -/
theorem join_sup (a b : Curve) (h : a.finish = b.start) : b.trace ⊆ (a.join b).trace := by
  have c : Continuous fun t : ℝ => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1) := by
    refine Continuous.if_le ((IGBlueprint.Lib.N17_2Window.continuous_run a).comp (by fun_prop))
      ((IGBlueprint.Lib.N17_2Window.continuous_run b).comp (by fun_prop)) continuous_id
      continuous_const fun t ht => ?_
    have e1 : (2 : ℝ) * t = 1 := by rw [ht]; norm_num
    have e0 : (2 : ℝ) * t - 1 = 0 := by rw [e1]; norm_num
    rw [e0, e1]
    exact h
  unfold Curve.join
  rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun c.continuousOn]
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  dsimp only
  split_ifs with h1
  · have s0 : s = 0 := by linarith [hs.1]
    subst s0
    have e : (2 : ℝ) * ((0 + 1) / 2) = 1 := by norm_num
    rw [e]
    exact h
  · congr 1
    ring

omit hI hA hD in
/-- The arc of a curve between two of its points lies on the curve and starts at the first one. -/
theorem betw_spec (c : Curve) {x y : Sph} (hx : x ∈ c.trace) (hy : y ∈ c.trace) :
    (c.between x y).trace ⊆ c.trace ∧ (c.between x y).start = x := by
  have fx := IGBlueprint.Lib.N17_2Step.firstTime_spec hx
  have fy := IGBlueprint.Lib.N17_2Step.firstTime_spec hy
  constructor
  · unfold Curve.between Curve.part
    have cont : Continuous fun s : ℝ =>
        c.run (c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * s) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun cont.continuousOn]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [hs.1, hs.2, fx.1.1, fy.1.1]
    · nlinarith [hs.1, hs.2, fx.1.2, fy.1.2]
  · unfold Curve.between
    rw [IGBlueprint.Lib.N1_1J.part_start]
    exact fx.2

omit hI hA hD in
/-- The trace of a curve is closed. -/
theorem trace_closed (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)).isClosed

omit hI hA hD in
/-- A curve which avoids infinity has bounded height. -/
theorem trace_bound {X : Curve} (hp : pole ∉ X.trace) :
    ∃ R : ℝ, ∀ z : ℂ, pt z ∈ X.trace → |z.im| ≤ R := by
  have hK : IsCompact (IGBlueprint.Lib.N77_4.uc X '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (IGBlueprint.Lib.N77_4.continuousOn_uc hp)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine ⟨R, fun z hz => ?_⟩
  obtain ⟨t, ht, e⟩ := hz
  rw [IGBlueprint.Lib.N77_4.run_eq_pt hp ht] at e
  have hz' : IGBlueprint.Lib.N77_4.uc X t = z := OnePoint.coe_injective e
  exact (Complex.abs_im_le_norm z).trans (hR _ ⟨t, ht, hz'⟩)

end Piece

end IGBlueprint.E3
