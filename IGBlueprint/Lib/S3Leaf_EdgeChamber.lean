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
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N4_5

/-! Node 78.1, the branch of the argument of a chamber chart (words: HeldMean). One leaf of the uniqueness of `ChartTurn`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3.S3Leaf.Chamber

section SideSame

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

omit hI hA hD in
/-- A crossing arc separates the strip `0 < re < m`. Let `T` contain the arc and be bounded
inside the strip. Then far up and far down the strip is free of `T`, and no component of the
rest of the strip reaches from far up to far down. -/
theorem sep_line {m h M0 : ℝ} {u : ℝ → ℂ} {T : Set ℂ} (hm : 0 < m)
    (C : IGBlueprint.Lib.N77_4.Cross m h u) (hT : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ T)
    (hb : ∀ z ∈ T, z.re ∈ Ioo 0 m → |z.im| ≤ M0) :
    ∃ M : ℝ, (∀ w : ℂ, w.re ∈ Ioo 0 m → M < |w.im| → w ∉ T) ∧
      ∀ w₁ ∈ {w : ℂ | w.re ∈ Ioo 0 m} \ T, M < w₁.im →
        ∀ w₂ ∈ connectedComponentIn ({w : ℂ | w.re ∈ Ioo 0 m} \ T) w₁, -M ≤ w₂.im := by
  have L : IGBlueprint.Lib.N29_1.ProperLine (IGBlueprint.Lib.N77_4.extPath u) :=
    C.properLine hm
  obtain ⟨-, -, hdisj, -, -, -, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩⟩ := L.sides
  -- The arc is bounded.
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_Icc.image_of_continuousOn C.cont).isBounded
  have hR' : ∀ s ∈ Icc (0 : ℝ) 1, |(u s).im| ≤ R := fun s hs =>
    (Complex.abs_im_le_norm _).trans (hR _ ⟨s, hs, rfl⟩)
  -- The line, made of the arc and two horizontal rays, stays within height `R`.
  have hrange : ∀ t : ℝ, |(IGBlueprint.Lib.N77_4.extPath u t).im| ≤ R := by
    intro t
    rcases le_or_gt t 0 with t0 | t0
    · rw [IGBlueprint.Lib.N77_4.extPath_left u t0]
      simpa using hR' 0 ⟨le_rfl, zero_le_one⟩
    rcases le_or_gt t 1 with t1 | t1
    · rw [IGBlueprint.Lib.N77_4.extPath_mid u ⟨t0.le, t1⟩]
      exact hR' t ⟨t0.le, t1⟩
    · rw [IGBlueprint.Lib.N77_4.extPath_right u t1.le]
      simpa using hR' 1 ⟨zero_le_one, le_rfl⟩
  -- Inside the strip the line runs only along the arc.
  have hin : ∀ t : ℝ, (IGBlueprint.Lib.N77_4.extPath u t).re ∈ Ioo 0 m →
      IGBlueprint.Lib.N77_4.extPath u t ∈ T := by
    intro t ht
    rcases le_or_gt t 0 with t0 | t0
    · have := C.re_left t0
      exfalso
      linarith [ht.1]
    rcases le_or_gt t 1 with t1 | t1
    · rw [IGBlueprint.Lib.N77_4.extPath_mid u ⟨t0.le, t1⟩]
      exact hT t ⟨t0.le, t1⟩
    · have := C.re_right t1.le
      exfalso
      linarith [ht.2]
  -- A point far up or far down is joined to the imaginary axis by a horizontal segment which
  -- does not meet the line.
  have seg : ∀ w : ℂ, 0 ≤ w.re → R < |w.im| → ∃ K : Set ℂ, IsPreconnected K ∧
      K ⊆ (range (IGBlueprint.Lib.N77_4.extPath u))ᶜ ∧ (w.im : ℂ) * Complex.I ∈ K ∧ w ∈ K := by
    intro w hw hRw
    have hc : Continuous fun x : ℝ => (x : ℂ) + (w.im : ℂ) * Complex.I := by fun_prop
    refine ⟨(fun x : ℝ => (x : ℂ) + (w.im : ℂ) * Complex.I) '' Icc 0 w.re,
      isPreconnected_Icc.image _ hc.continuousOn, ?_, ⟨0, ⟨le_rfl, hw⟩, by simp⟩,
      ⟨w.re, ⟨hw, le_rfl⟩, Complex.re_add_im w⟩⟩
    rintro _ ⟨x, -, rfl⟩ ⟨t, ht⟩
    have h1 := hrange t
    rw [ht] at h1
    simp at h1
    linarith
  have up : ∀ w : ℂ, 0 ≤ w.re → R < w.im → Y₁ ≤ w.im →
      w ∈ IGBlueprint.Lib.N29_1.upSet (IGBlueprint.Lib.N77_4.extPath u) := by
    intro w hw h1 h2
    obtain ⟨K, hK, hKc, h0, hwK⟩ := seg w hw (h1.trans_le (le_abs_self _))
    exact IGBlueprint.Lib.N77_4.saturated_upSet K hK hKc ⟨_, h0, hY₁ _ h2⟩ hwK
  have down : ∀ w : ℂ, 0 ≤ w.re → w.im < -R → w.im ≤ Y₂ →
      w ∈ IGBlueprint.Lib.N29_1.downSet (IGBlueprint.Lib.N77_4.extPath u) := by
    intro w hw h1 h2
    obtain ⟨K, hK, hKc, h0, hwK⟩ := seg w hw (by linarith [neg_le_abs w.im])
    exact IGBlueprint.Lib.N77_4.saturated_downSet K hK hKc ⟨_, h0, hY₂ _ h2⟩ hwK
  refine ⟨|R| + |M0| + |Y₁| + |Y₂| + 1, fun w hw hM hwT => ?_, fun w₁ hw₁ hM w₂ hw₂ => ?_⟩
  · have := hb w hwT hw
    linarith [le_abs_self M0, abs_nonneg R, abs_nonneg Y₁, abs_nonneg Y₂]
  · by_contra hlt
    rw [not_le] at hlt
    -- The component of `w₁` does not meet the line, so it lies on the upper side.
    have hsub : connectedComponentIn ({w : ℂ | w.re ∈ Ioo 0 m} \ T) w₁ ⊆
        (range (IGBlueprint.Lib.N77_4.extPath u))ᶜ := by
      rintro z hz ⟨t, rfl⟩
      have hz' := connectedComponentIn_subset _ _ hz
      exact hz'.2 (hin t hz'.1)
    have hup := IGBlueprint.Lib.N77_4.saturated_upSet _ isPreconnected_connectedComponentIn hsub
      ⟨w₁, mem_connectedComponentIn hw₁, up w₁ hw₁.1.1.le
        (by linarith [le_abs_self R, abs_nonneg M0, abs_nonneg Y₁, abs_nonneg Y₂])
        (by linarith [le_abs_self Y₁, abs_nonneg M0, abs_nonneg R, abs_nonneg Y₂])⟩
    -- A point far down lies on the lower side.
    have h2 := connectedComponentIn_subset _ _ hw₂
    have hd := down w₂ h2.1.1.le
      (by linarith [le_abs_self R, abs_nonneg M0, abs_nonneg Y₁, abs_nonneg Y₂])
      (by linarith [neg_abs_le Y₂, abs_nonneg M0, abs_nonneg Y₁, abs_nonneg R])
    exact Set.disjoint_left.1 hdisj (hup hw₂) hd

omit hD in
/-- The first piece crosses the strip: far up and far down the open strip is free of it, and no
component of the cut strip reaches both far ends. -/
theorem sep : ∃ M : ℝ, (∀ w ∈ I.openStrip, M < |w.im| → pt w ∉ (I.pieces A second).1.trace) ∧
    ∀ w₁ ∈ I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace, M < w₁.im →
      ∀ w₂ ∈ connectedComponentIn (I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace) w₁,
        -M ≤ w₂.im := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfd : I.force - I.driver ∈ Icc 0 fullTurn := hI.2.2.2.2.2.2.1
  obtain ⟨A', hord⟩ := hA
  let F : IGBlueprint.Lib.N77_4.Frame := ⟨I.modulus, I.driver, I.force⟩
  cases second
  · -- The held path is the second one of the pair; the first piece runs along its translate
    -- one turn down, from its nearest contact with the base.
    change I.ordered (A', A) at hord
    have hP := hord.1 false
    have hQ := hord.1 true
    obtain ⟨-, pA⟩ := IGBlueprint.Lib.N77_4.no_pole F A' A ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
      ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩ (fun j => ⟨(hord.2.2 j).1, (hord.2.2 j).2.1⟩)
    have CA : IGBlueprint.Lib.N77_4.Cross I.modulus I.force (IGBlueprint.Lib.N77_4.uc A) :=
      IGBlueprint.Lib.N77_4.cross_uc hm hQ.1 pA hQ.2.1 hQ.2.2.1 hQ.2.2.2.1
    have Astart : A.start = pt ((I.force : ℂ) * Complex.I) := hQ.2.1
    set B := A.map (atInfinity (deck (-1))) with hB
    -- The translate avoids infinity, is simple and lies in the closed strip.
    have pB : pole ∉ B.trace := by
      rw [hB, IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont _)]
      rintro ⟨x, hx, e⟩
      induction x using OnePoint.rec with
      | infty => exact pA hx
      | coe z => exact OnePoint.coe_ne_infty _ e
    have Bsimple : B.Simple :=
      IGBlueprint.Lib.N59_2Fin.simple_map' isCompact_univ hQ.1 (subset_univ _)
        (deck_cont _).continuousOn (fun x _ y _ e => deck_inj _ e)
    have Bclos : B.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := by
      intro w hw
      rw [hB, IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont _)] at hw
      obtain ⟨x, ⟨t, ht, rfl⟩, rfl⟩ := hw
      rw [IGBlueprint.Lib.N77_4.run_eq_pt pA ht]
      have hre : (deck (-1) (IGBlueprint.Lib.N77_4.uc A t)).re ∈ Icc 0 I.modulus := by
        simpa [deck] using CA.re t ht
      have hcl : deck (-1) (IGBlueprint.Lib.N77_4.uc A t) ∈
          closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
        have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
        rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
        exact hre
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hcl, rfl⟩
    have Bstart : B.start = pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) := by
      rw [hB, start_map _ (deck_cont _), Astart]
      show pt (deck (-1) ((I.force : ℂ) * Complex.I)) = _
      congr 1
      simp only [deck]
      push_cast
      ring
    have Bfin : B.finish ∈ pt '' {z : ℂ | z.re = I.modulus} := by
      obtain ⟨z, hz, e⟩ := hQ.2.2.1
      refine ⟨deck (-1) z, ?_, ?_⟩
      · have hz' : z.re = I.modulus := hz
        show (deck (-1) z).re = I.modulus
        simpa [deck] using hz'
      · rw [hB, fin_map _ (deck_cont _)]
        have e' : A.finish = pt z := e.symm
        rw [e']
        rfl
    -- The nearest contact of the translate with the base below the driver.
    have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
      OnePoint.continuous_coe.comp (by fun_prop)
    set u := I.nearestBase A .right with hu
    have umem : u ∈ {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
      have h : u = sSup {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
        rw [hu]
        exact if_pos rfl
      rw [h]
      refine IsClosed.csSup_mem (isClosed_Icc.inter ((trace_closed B).preimage contI)) ?_
        ⟨I.driver, fun y hy => hy.1.2⟩
      refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith [hfd.2]⟩, ?_⟩
      rw [← Bstart]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have finB : B.finish ∈ B.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have fa := IGBlueprint.Lib.N17_2Step.firstTime_spec umem.2
    have fb := IGBlueprint.Lib.N17_2Step.firstTime_spec finB
    have b1 : B.firstTime {B.finish} = 1 := Bsimple fb.1 ⟨zero_le_one, le_rfl⟩ fb.2
    have a1 : B.firstTime {pt ((u : ℂ) * Complex.I)} < 1 := by
      refine lt_of_le_of_ne fa.1.2 fun h => ?_
      obtain ⟨z, hz, e⟩ := Bfin
      have e2 : B.run 1 = pt ((u : ℂ) * Complex.I) := by
        rw [← h]
        exact fa.2
      have e3 : z = (u : ℂ) * Complex.I := OnePoint.coe_injective (e.trans e2)
      have hz' : z.re = I.modulus := hz
      rw [e3] at hz'
      simp at hz'
      linarith
    -- The arc of the translate from that contact to its end crosses the strip.
    set Y := B.between (pt ((u : ℂ) * Complex.I)) B.finish with hY
    have Ysub := betw_spec B umem.2 finB
    have pY : pole ∉ Y.trace := fun h => pB (Ysub.1 h)
    have YS : Y.Simple := by
      have e : Y = B.part (B.firstTime {pt ((u : ℂ) * Complex.I)}) (B.firstTime {B.finish}) :=
        rfl
      rw [e, b1]
      exact IGBlueprint.Lib.N4_5B.simple_part Bsimple fa.1.1 a1 le_rfl
    have Yfin : Y.finish = B.finish :=
      (part_finish B (B.firstTime {pt ((u : ℂ) * Complex.I)}) (B.firstTime {B.finish})).trans fb.2
    have CY : IGBlueprint.Lib.N77_4.Cross I.modulus u (IGBlueprint.Lib.N77_4.uc Y) :=
      IGBlueprint.Lib.N77_4.cross_uc hm YS pY Ysub.2 (by rw [Yfin]; exact Bfin)
        (fun w hw => Bclos (Ysub.1 hw))
    obtain ⟨R, hR⟩ := trace_bound pB
    have j1 : ((linePiece I.driver u).map (atInfinity (fun z => z * Complex.I))).finish =
        Y.start := by
      rw [seg_finish]
      exact Ysub.2.symm
    refine sep_line hm CY (T := pt ⁻¹' (I.pieces A false).1.trace) (M0 := R) ?_ ?_
    · intro s hs
      have h1 : pt (IGBlueprint.Lib.N77_4.uc Y s) ∈ Y.trace := by
        rw [← IGBlueprint.Lib.N77_4.run_eq_pt pY hs]
        exact ⟨s, hs, rfl⟩
      exact join_sup _ _ j1 h1
    · intro z hz hre
      have hz' : pt z ∈
          (((linePiece I.driver u).map (atInfinity (fun z => z * Complex.I))).join Y).trace := hz
      rcases join_sub _ _ j1 hz' with h | h
      · obtain ⟨t, e⟩ := seg_mem h
        have e2 := congrArg Complex.re (OnePoint.coe_injective e)
        simp at e2
        linarith [hre.1]
      · exact hR z (Ysub.1 h)
  · -- The held path is the first one of the pair; the first piece runs along it from the driver.
    change I.ordered (A, A') at hord
    have hP := hord.1 false
    have hQ := hord.1 true
    obtain ⟨pA, -⟩ := IGBlueprint.Lib.N77_4.no_pole F A A' ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
      ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩ (fun j => ⟨(hord.2.2 j).1, (hord.2.2 j).2.1⟩)
    have CA : IGBlueprint.Lib.N77_4.Cross I.modulus I.driver (IGBlueprint.Lib.N77_4.uc A) :=
      IGBlueprint.Lib.N77_4.cross_uc hm hP.1 pA hP.2.1 hP.2.2.1 hP.2.2.2.1
    have Astart : A.start = pt ((I.driver : ℂ) * Complex.I) := hP.2.1
    obtain ⟨R, hR⟩ := trace_bound pA
    have j1 : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish =
        A.start := by
      rw [seg_finish, Astart]
    refine sep_line hm CA (T := pt ⁻¹' (I.pieces A true).1.trace) (M0 := R) ?_ ?_
    · intro s hs
      have h1 : pt (IGBlueprint.Lib.N77_4.uc A s) ∈ A.trace := by
        rw [← IGBlueprint.Lib.N77_4.run_eq_pt pA hs]
        exact ⟨s, hs, rfl⟩
      exact join_sup _ _ j1 h1
    · intro z hz hre
      have hz' : pt z ∈
          (((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).join A).trace :=
        hz
      rcases join_sub _ _ j1 hz' with h | h
      · obtain ⟨t, e⟩ := seg_mem h
        have e2 := congrArg Complex.re (OnePoint.coe_injective e)
        simp at e2
        linarith [hre.1]
      · exact hR z h

omit hI hA hD in
/-- The exponential map which folds the strip `0 < re < m` onto the upper half plane, sending
its upper end to `0`. -/
def expStrip (m : ℝ) (w : ℂ) : ℂ := Complex.exp (Complex.I * ((π / m : ℝ) : ℂ) * w)

omit hI hA hD in
/-- The Cayley map, which sends the upper half plane into the unit disk. -/
def cay (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

omit hI hA hD in
/-- Real and imaginary part of `i κ w`. -/
theorem mul_I_re_im (κ : ℝ) (w : ℂ) :
    (Complex.I * (κ : ℂ) * w).re = -(κ * w.im) ∧ (Complex.I * (κ : ℂ) * w).im = κ * w.re := by
  constructor <;> simp [Complex.mul_re, Complex.mul_im]

omit hI hA hD in
theorem norm_expStrip (m : ℝ) (w : ℂ) : ‖expStrip m w‖ = Real.exp (-(π / m * w.im)) := by
  rw [expStrip, Complex.norm_exp, (mul_I_re_im (π / m) w).1]

omit hI hA hD in
/-- The fold sends the open strip into the upper half plane. -/
theorem expStrip_mem {m : ℝ} (hm : 0 < m) {w : ℂ} (h1 : 0 < w.re) (h2 : w.re < m) :
    expStrip m w ∈ QuantumZipper.H := by
  show 0 < (expStrip m w).im
  rw [expStrip, Complex.exp_im, (mul_I_re_im (π / m) w).1, (mul_I_re_im (π / m) w).2]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (div_pos Real.pi_pos hm) h1) ?_)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hm]
  exact mul_lt_mul_of_pos_left h2 Real.pi_pos

omit hI hA hD in
/-- The fold is injective on the open strip. -/
theorem expStrip_inj {m : ℝ} (hm : 0 < m) {u v : ℂ} (hu1 : 0 < u.re) (hu2 : u.re < m)
    (hv1 : 0 < v.re) (hv2 : v.re < m) (e : expStrip m u = expStrip m v) : u = v := by
  have hκ : 0 < π / m := div_pos Real.pi_pos hm
  unfold expStrip at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have key : (n : ℂ) * (2 * π * Complex.I) = Complex.I * ((2 * π * n : ℝ) : ℂ) * 1 := by
    push_cast; ring
  rw [key] at hn
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  rw [Complex.add_re, (mul_I_re_im _ u).1, (mul_I_re_im _ v).1, (mul_I_re_im _ 1).1,
    Complex.one_im, mul_zero, neg_zero, add_zero] at hre
  rw [Complex.add_im, (mul_I_re_im _ u).2, (mul_I_re_im _ v).2, (mul_I_re_im _ 1).2,
    Complex.one_re, mul_one] at him
  have him' : u.im = v.im := mul_left_cancel₀ hκ.ne' (neg_inj.1 hre)
  have a1 : π / m * u.re < π := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm]; exact mul_lt_mul_of_pos_left hu2 Real.pi_pos
  have a2 : π / m * v.re < π := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm]; exact mul_lt_mul_of_pos_left hv2 Real.pi_pos
  have b1 : 0 < π / m * u.re := mul_pos hκ hu1
  have b2 : 0 < π / m * v.re := mul_pos hκ hv1
  -- the shift `2πn` is less than `π` in absolute value, so `n = 0`
  have n1 : (n : ℝ) < 1 / 2 := by nlinarith [Real.pi_pos]
  have n2 : -(1 / 2) < (n : ℝ) := by nlinarith [Real.pi_pos]
  have n0 : n = 0 := by
    have c1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    have c2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    omega
  rw [n0, Int.cast_zero, mul_zero, add_zero] at him
  exact Complex.ext (mul_left_cancel₀ hκ.ne' him) him'

omit hI hA hD in
/-- Every point of the upper half disk of radius `exp (-(π/m) M)` is the image under the fold of
a point of the strip above height `M`. -/
theorem expStrip_surj {m M : ℝ} (hm : 0 < m) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hr : ‖ζ‖ < Real.exp (-(π / m * M))) :
    ∃ w : ℂ, 0 < w.re ∧ w.re < m ∧ M < w.im ∧ expStrip m w = ζ := by
  have hκ : 0 < π / m := div_pos Real.pi_pos hm
  have hm0 : m ≠ 0 := hm.ne'
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, Complex.zero_im] at hζ; exact lt_irrefl _ hζ
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have ha1 : 0 < Complex.arg ζ := by
    rcases (Complex.arg_nonneg_iff.2 hζ.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 hζ.ne'
  have ha2 : Complex.arg ζ < π := Complex.arg_lt_pi_iff.2 (Or.inr hζ.ne')
  have hlog : Real.log ‖ζ‖ < -(π / m * M) := (Real.log_lt_iff_lt_exp hn).2 hr
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Complex.arg ζ / (π / m) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -Real.log ‖ζ‖ / (π / m) := ⟨_, rfl⟩
  have hwre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have hwim : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_, ?_, ?_, ?_⟩
  · rw [hwre, ha]; exact div_pos ha1 hκ
  · rw [hwre, ha, div_lt_iff₀ hκ]
    have : m * (π / m) = π := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hm0]
    linarith
  · rw [hwim, hb, lt_div_iff₀ hκ]
    linarith
  · have hlogeq : Complex.I * ((π / m : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) =
        Complex.log ζ := by
      apply Complex.ext
      · rw [(mul_I_re_im _ _).1, hwim, Complex.log_re, hb, mul_div_assoc',
          mul_div_cancel_left₀ _ hκ.ne', neg_neg]
      · rw [(mul_I_re_im _ _).2, hwre, Complex.log_im, ha, mul_div_assoc',
          mul_div_cancel_left₀ _ hκ.ne']
    rw [expStrip, hlogeq, Complex.exp_log hζ0]

omit hI hA hD in
/-- A map into the strip which tends to infinity while staying above a fixed height is folded
to a map tending to `0` inside the upper half plane. -/
theorem exp_tendsto {m M : ℝ} (hm : 0 < m) {Ψ : ℂ → ℂ} {l : Filter ℂ}
    (hmaps : ∀ᶠ z in l, 0 < (Ψ z).re ∧ (Ψ z).re < m ∧ -M ≤ (Ψ z).im)
    (h : Tendsto Ψ l (cocompact ℂ)) :
    Tendsto (fun z => expStrip m (Ψ z)) l (𝓝[QuantumZipper.H] 0) := by
  have hκ : 0 < π / m := div_pos Real.pi_pos hm
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h
  -- the imaginary part tends to infinity, since the real part stays bounded
  have him : Tendsto (fun z => (Ψ z).im) l atTop := by
    have h2 := h.atTop_add (tendsto_const_nhds (x := -(m + 2 * |M|)))
    refine tendsto_atTop_mono' _ (hmaps.mono fun z hz => ?_) h2
    show ‖Ψ z‖ + -(m + 2 * |M|) ≤ (Ψ z).im
    have := Complex.norm_le_abs_re_add_abs_im (Ψ z)
    rw [abs_of_pos hz.1] at this
    have h3 : |(Ψ z).im| ≤ (Ψ z).im + 2 * |M| := by
      rcases le_or_gt 0 (Ψ z).im with h4 | h4
      · rw [abs_of_nonneg h4]; linarith [abs_nonneg M]
      · rw [abs_of_neg h4]; linarith [le_abs_self M, hz.2.2]
    linarith [hz.2.1]
  have hn : Tendsto (fun z => ‖expStrip m (Ψ z)‖) l (𝓝 0) := by
    simp only [norm_expStrip]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (him.const_mul_atTop hκ))
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.2 hn,
    hmaps.mono fun z hz => expStrip_mem hm hz.1 hz.2.1⟩

omit hI hA hD in
theorem cay_ne {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.add_im, Complex.I_im, Complex.zero_im] at this
  linarith

omit hI hA hD in
theorem cay_at {z : ℂ} (hz : 0 ≤ z.im) : DifferentiableAt ℂ cay z := by
  have h1 : DifferentiableAt ℂ (fun y : ℂ => y - Complex.I) z := differentiableAt_id.sub_const _
  have h2 : DifferentiableAt ℂ (fun y : ℂ => y + Complex.I) z := differentiableAt_id.add_const _
  exact h1.div h2 (cay_ne hz)

omit hI hA hD in
theorem cay_real_ne (x : ℝ) : cay x ≠ 1 := by
  intro h
  rw [cay, div_eq_one_iff_eq (cay_ne (Complex.ofReal_im x).ge)] at h
  have := congrArg Complex.im h
  norm_num at this

omit hI hA hD in
theorem cay_sq (z : ℂ) : ‖z - Complex.I‖ ^ 2 = z.re ^ 2 + (z.im - 1) ^ 2 ∧
    ‖z + Complex.I‖ ^ 2 = z.re ^ 2 + (z.im + 1) ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, sub_zero, add_zero]
  constructor <;> ring

omit hI hA hD in
/-- The Cayley map sends the upper half plane into the unit disk. -/
theorem cay_lt {z : ℂ} (hz : 0 < z.im) : ‖cay z‖ < 1 := by
  obtain ⟨h1, h2⟩ := cay_sq z
  have hq : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (cay_ne hz.le)
  rw [cay, norm_div, div_lt_one hq]
  nlinarith [norm_nonneg (z - Complex.I)]

omit hI hA hD in
/-- The Cayley map sends points near the real line, or far out, close to the unit circle. -/
theorem cay_near {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im)
    (h : z.im < δ ∨ 1 / δ < |z.re| ∨ 1 / δ < z.im) : 1 - 4 * δ ≤ ‖cay z‖ := by
  obtain ⟨h1, h2⟩ := cay_sq z
  have hq : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (cay_ne hz.le)
  have hlt := cay_lt hz
  have key : z.im ≤ δ * (|z.re| ^ 2 + (z.im + 1) ^ 2) := by
    rcases h with h | h | h
    · nlinarith [mul_nonneg hδ.le (sq_nonneg |z.re|), mul_pos hδ hz, mul_pos (mul_pos hδ hz) hz]
    · rw [div_lt_iff₀ hδ] at h
      nlinarith [mul_nonneg hδ.le (sq_nonneg (|z.re| - (z.im + 1))),
        mul_pos (sub_pos.2 h) (by linarith : 0 < z.im + 1)]
    · rw [div_lt_iff₀ hδ] at h
      nlinarith [mul_nonneg hδ.le (sq_nonneg |z.re|), mul_pos (sub_pos.2 h) hz, mul_pos hδ hz]
  rw [sq_abs] at key
  have hc : ‖cay z‖ * ‖z + Complex.I‖ = ‖z - Complex.I‖ := by
    rw [cay, norm_div, div_mul_cancel₀ _ hq.ne']
  have hp2 : (1 - 4 * δ) * ‖z + Complex.I‖ ^ 2 ≤ ‖z - Complex.I‖ ^ 2 := by
    rw [h1, h2]; nlinarith [key]
  have hc2 : 1 - 4 * δ ≤ ‖cay z‖ ^ 2 := by
    have : (1 - 4 * δ) * ‖z + Complex.I‖ ^ 2 ≤ ‖cay z‖ ^ 2 * ‖z + Complex.I‖ ^ 2 := by
      rw [← mul_pow, hc]; exact hp2
    exact le_of_mul_le_mul_right this (pow_pos hq 2)
  nlinarith [mul_nonneg (norm_nonneg (cay z)) (sub_nonneg.2 hlt.le)]

omit hI hA hD in
/-- A map tending to infinity still does so after the point reflection `w ↦ c - w`. -/
theorem tendsto_sub_left {l : Filter ℂ} {f : ℂ → ℂ} (c : ℂ) (h : Tendsto f l (cocompact ℂ)) :
    Tendsto (fun z => c - f z) l (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact] at h ⊢
  rw [← tendsto_norm_atTop_iff_cobounded] at h ⊢
  have h2 := h.atTop_add (tendsto_const_nhds (x := -‖c‖))
  refine tendsto_atTop_mono (fun z => ?_) h2
  show ‖f z‖ + -‖c‖ ≤ ‖c - f z‖
  have := norm_sub_norm_le (f z) c
  rw [norm_sub_rev]
  linarith

omit hI hA hD in
/-- The Cayley map tends to `1` at infinity. -/
theorem cay_inf : Tendsto cay (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 1) := by
  have h1 := tendsto_sub_left (-Complex.I) (tendsto_id (x := cocompact ℂ))
  rw [← Metric.cobounded_eq_cocompact] at h1
  have h2 := ((tendsto_inv₀_cobounded.comp h1).const_mul (2 * Complex.I)).const_add 1
  rw [mul_zero, add_zero] at h2
  refine (h2.mono_left (inf_le_left.trans Metric.cobounded_eq_cocompact.ge)).congr'
    (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
  show 1 + 2 * Complex.I * (-Complex.I - z)⁻¹ = cay z
  have hne := cay_ne (le_of_lt (show (0 : ℝ) < z.im from hz))
  have hne' : -Complex.I - z ≠ 0 := by
    rw [show -Complex.I - z = -(z + Complex.I) by ring]; exact neg_ne_zero.2 hne
  rw [cay]
  field_simp
  ring

omit hI hA hD in
/-- Infinity is approached from inside the upper half plane. -/
theorem neBot_inf : (cocompact ℂ ⊓ 𝓟 QuantumZipper.H).NeBot := by
  rw [inf_principal_neBot_iff]
  intro U hU
  obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 hU
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨((|r| + 1 : ℝ) : ℂ) * Complex.I, hKU fun hmem => ?_, ?_⟩
  · have h1 := hr hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < |r| + 1)] at h1
    linarith [le_abs_self r]
  · show 0 < (((|r| + 1 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity

omit hI hA hD in
/-- A univalent map of the half plane into a strip, bounded below, whose image contains the far
upper part of the strip, does not tend to infinity at a finite boundary point if it does so at
infinity. -/
theorem top_end {m M x : ℝ} (hm : 0 < m) {Ψ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ψ QuantumZipper.H) (hi : InjOn Ψ QuantumZipper.H)
    (hmaps : ∀ z ∈ QuantumZipper.H, 0 < (Ψ z).re ∧ (Ψ z).re < m ∧ -M ≤ (Ψ z).im)
    (hsurj : ∀ w : ℂ, 0 < w.re → w.re < m → M < w.im → w ∈ Ψ '' QuantumZipper.H)
    (hinf : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (cocompact ℂ))
    (hx : Tendsto Ψ (𝓝[QuantumZipper.H] (x : ℂ)) (cocompact ℂ)) : False := by
  -- Fold the strip by the exponential: the upper end goes to `0`.
  have hr0 : 0 < Real.exp (-(π / m * M)) := Real.exp_pos _
  set G : ℂ → ℂ := fun z => expStrip m (Ψ z) with hGdef
  have hGH : ∀ z ∈ QuantumZipper.H, G z ∈ QuantumZipper.H := fun z hz =>
    expStrip_mem hm (hmaps z hz).1 (hmaps z hz).2.1
  have hGinj : InjOn G QuantumZipper.H := fun a ha b hb e =>
    hi ha hb (expStrip_inj hm (hmaps a ha).1 (hmaps a ha).2.1 (hmaps b hb).1 (hmaps b hb).2.1 e)
  have hGd : DifferentiableOn ℂ G QuantumZipper.H := by
    have : Differentiable ℂ (expStrip m) := by unfold expStrip; fun_prop
    exact this.comp_differentiableOn hd
  -- The folded map covers a half disk around `0`.
  have hdisk : halfDisk (Real.exp (-(π / m * M))) ⊆ G '' QuantumZipper.H := by
    intro ζ hζ
    rw [IGBlueprint.Lib.N30_2Fin.mem_halfDisk] at hζ
    obtain ⟨w, h1, h2, h3, e⟩ := expStrip_surj hm hζ.1 hζ.2
    obtain ⟨z, hz, rfl⟩ := hsurj w h1 h2 h3
    exact ⟨z, hz, e⟩
  have hB : SupercriticalConformalCovariance.IsConformalBijection G QuantumZipper.H
      (G '' QuantumZipper.H) := ⟨hGd, hGinj.bijOn_image⟩
  have hF := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hB
  set F := invFunOn G QuantumZipper.H with hFdef
  have hFH : ∀ ζ ∈ G '' QuantumZipper.H, F ζ ∈ QuantumZipper.H := fun ζ hζ => hF.2.mapsTo hζ
  have hGF : ∀ ζ ∈ G '' QuantumZipper.H, G (F ζ) = ζ := fun ζ hζ => Function.invFunOn_eq hζ
  have hFG : ∀ z ∈ QuantumZipper.H, F (G z) = z := fun z hz => hGinj.leftInvOn_invFunOn hz
  -- The inverse followed by the Cayley map is a map of the half disk into the unit disk.
  have hΘd : DifferentiableOn ℂ (fun ζ => cay (F ζ)) (halfDisk (Real.exp (-(π / m * M)))) := by
    intro ζ hζ
    have hz := hFH ζ (hdisk hζ)
    exact DifferentiableAt.comp_differentiableWithinAt ζ
      (cay_at (le_of_lt (show (0 : ℝ) < (F ζ).im from hz))) ((hF.1 ζ (hdisk hζ)).mono hdisk)
  have hΘm : MapsTo (fun ζ => cay (F ζ)) (halfDisk (Real.exp (-(π / m * M)))) (Metric.ball 0 1) :=
    fun ζ hζ => mem_ball_zero_iff.2 (cay_lt (hFH ζ (hdisk hζ)))
  -- Its modulus tends to `1` at the real line, since the inverse leaves every compact set.
  have hbd : ∀ x' ∈ Ioo (-Real.exp (-(π / m * M))) (Real.exp (-(π / m * M))),
      Tendsto (fun ζ => ‖cay (F ζ)‖) (𝓝[QuantumZipper.H] (x' : ℂ)) (𝓝 1) := by
    intro x' hx'
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ0 : 0 < ε / 8 := by positivity
    have hKH : {z : ℂ | ε / 8 ≤ z.im ∧ |z.re| ≤ 1 / (ε / 8) ∧ z.im ≤ 1 / (ε / 8)} ⊆
        QuantumZipper.H := fun z hz => lt_of_lt_of_le hδ0 hz.1
    have hKc : IsCompact {z : ℂ | ε / 8 ≤ z.im ∧ |z.re| ≤ 1 / (ε / 8) ∧ z.im ≤ 1 / (ε / 8)} := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact (isClosed_le continuous_const Complex.continuous_im).inter
          ((isClosed_le Complex.continuous_re.abs continuous_const).inter
            (isClosed_le Complex.continuous_im continuous_const))
      · refine (Metric.isBounded_closedBall (x := (0 : ℂ))
          (r := 1 / (ε / 8) + 1 / (ε / 8))).subset fun z hz => ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        have := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos (lt_of_lt_of_le hδ0 hz.1)] at this
        linarith [hz.2.1, hz.2.2]
    have hGK := hKc.image_of_continuousOn (hGd.continuousOn.mono hKH)
    have hx'K : (x' : ℂ) ∉ G '' {z : ℂ | ε / 8 ≤ z.im ∧ |z.re| ≤ 1 / (ε / 8) ∧
        z.im ≤ 1 / (ε / 8)} := by
      rintro ⟨z, hz, e⟩
      have h0 : (0 : ℝ) < (G z).im := hGH z (hKH hz)
      rw [e, Complex.ofReal_im] at h0
      exact lt_irrefl _ h0
    have hnb := hGK.isClosed.isOpen_compl.mem_nhds hx'K
    filter_upwards [IGBlueprint.Lib.N30_2Fin.halfDisk_mem_nhdsWithin hx',
      mem_nhdsWithin_of_mem_nhds hnb] with ζ hζ hζK
    have hz := hFH _ (hdisk hζ)
    have hnK : ¬ (ε / 8 ≤ (F ζ).im ∧ |(F ζ).re| ≤ 1 / (ε / 8) ∧ (F ζ).im ≤ 1 / (ε / 8)) :=
      fun h => hζK ⟨F ζ, h, hGF ζ (hdisk hζ)⟩
    have hcond : (F ζ).im < ε / 8 ∨ 1 / (ε / 8) < |(F ζ).re| ∨ 1 / (ε / 8) < (F ζ).im := by
      by_contra hc
      simp only [not_or, not_lt] at hc
      exact hnK ⟨hc.1, hc.2.1, hc.2.2⟩
    have h1 := cay_near hδ0 hz hcond
    have h2 := cay_lt hz
    show dist ‖cay (F ζ)‖ 1 < ε
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  obtain ⟨ω, -, hω, -⟩ := IGBlueprint.Lib.N30_2Fin.boundary_value hr0 hΘd hΘm hbd
  -- Read through the fold, the limit at `0` is the limit of the Cayley map at infinity ...
  have hT1 : Tendsto G (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[QuantumZipper.H] 0) :=
    exp_tendsto hm (eventually_inf_principal.2 (Eventually.of_forall fun z hz => hmaps z hz)) hinf
  have hc1 : Tendsto cay (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 ω) :=
    (hω.comp hT1).congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => by
      show cay (F (G z)) = cay z
      rw [hFG z hz]))
  have : (cocompact ℂ ⊓ 𝓟 QuantumZipper.H).NeBot := neBot_inf
  have e1 : ω = 1 := tendsto_nhds_unique hc1 cay_inf
  -- ... and also its value at the finite point `x`, which differs.
  have hT2 : Tendsto G (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] 0) :=
    exp_tendsto hm (eventually_nhdsWithin_of_forall fun z hz => hmaps z hz) hx
  have hc2 : Tendsto cay (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ω) :=
    (hω.comp hT2).congr' (eventually_nhdsWithin_of_forall fun z hz => by
      show cay (F (G z)) = cay z
      rw [hFG z hz])
  have hc3 : Tendsto cay (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (cay x)) :=
    (cay_at (Complex.ofReal_im x).ge).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      (by rw [InteractingSLE.closure_H]; exact (Complex.ofReal_im x).ge)
  exact cay_real_ne x ((tendsto_nhds_unique hc3 hc2).trans e1)

omit hD in
/-- A chart of a side domain tends to infinity only at infinity. -/
theorem no_finite_end {w₀ : ℂ} {Φ : ℂ → ℂ} {α : ℂ → ℝ}
    (h : SideChart I (I.pieces A second).1 w₀ Φ α) (x : ℝ) :
    ¬ Tendsto Φ (𝓝[QuantumZipper.H] (x : ℂ)) (cocompact ℂ) := by
  intro hx
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨M, hoff, hcomp⟩ := sep I hI A second hA
  obtain ⟨S, hS⟩ : ∃ S, S = I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace := ⟨_, rfl⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = connectedComponentIn S w₀ := ⟨_, rfl⟩
  have hc := h.1
  rw [← hS, ← hΩ] at hc
  rw [← hS] at hcomp
  have hΩS : Ω ⊆ S := hΩ ▸ connectedComponentIn_subset _ _
  have hΦΩ : ∀ z ∈ QuantumZipper.H, Φ z ∈ Ω := fun z hz => by
    rw [← hc.image_eq]; exact mem_image_of_mem Φ hz
  have hstrip : ∀ w ∈ Ω, 0 < w.re ∧ w.re < I.modulus := fun w hw => by
    have := hΩS hw
    rw [hS] at this
    exact this.1
  have hTS : ∀ w : ℂ, 0 < w.re → w.re < I.modulus → M < |w.im| → w ∈ S := by
    intro w h1 h2 h3
    rw [hS]
    exact ⟨⟨h1, h2⟩, hoff w ⟨h1, h2⟩ h3⟩
  -- Every component through a point of `Ω` is `Ω`.
  have hsame : ∀ q ∈ Ω, Ω = connectedComponentIn S q := by
    intro q hq
    rw [hΩ] at hq ⊢
    exact connectedComponentIn_eq hq
  -- The side domain has a point far from the real axis, since the chart tends to infinity.
  obtain ⟨p, hpΩ, hpM⟩ : ∃ p ∈ Ω, M < |p.im| := by
    have hne : (cocompact ℂ ⊓ 𝓟 QuantumZipper.H).NeBot := by
      rw [inf_principal_neBot_iff]
      intro U hU
      obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 hU
      obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
      refine ⟨((|r| + 1 : ℝ) : ℂ) * Complex.I, hKU fun hmem => ?_, ?_⟩
      · have h1 := hr hmem
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < |r| + 1)] at h1
        linarith [le_abs_self r]
      · show 0 < (((|r| + 1 : ℝ) : ℂ) * Complex.I).im
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, zero_mul, add_zero]
        positivity
    have hK := (isCompact_closedBall (0 : ℂ) (I.modulus + |M| + 1)).compl_mem_cocompact
    have hev1 : Φ ⁻¹' (Metric.closedBall 0 (I.modulus + |M| + 1))ᶜ ∈
        cocompact ℂ ⊓ 𝓟 QuantumZipper.H := h.2.1 hK
    have hev2 : QuantumZipper.H ∈ cocompact ℂ ⊓ 𝓟 QuantumZipper.H :=
      mem_inf_of_right (mem_principal_self _)
    obtain ⟨z, hz1, hz2⟩ := Filter.nonempty_of_mem (inter_mem hev1 hev2)
    refine ⟨Φ z, hΦΩ z hz2, ?_⟩
    have hz1' : ¬ ‖Φ z‖ ≤ I.modulus + |M| + 1 := fun hle =>
      hz1 (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle)
    have hre := hstrip _ (hΦΩ z hz2)
    have := Complex.norm_le_abs_re_add_abs_im (Φ z)
    rw [abs_of_pos hre.1] at this
    linarith [le_abs_self M]
  by_cases htop : ∃ q ∈ Ω, M < q.im
  · -- The side domain reaches the top end, hence lies above `-M` and contains the top part.
    obtain ⟨q, hqΩ, hqM⟩ := htop
    have hlow : ∀ w ∈ Ω, -M ≤ w.im := fun w hw =>
      hcomp q (hΩS hqΩ) hqM w (hsame q hqΩ ▸ hw)
    have hT : {w : ℂ | 0 < w.re} ∩ ({w : ℂ | w.re < I.modulus} ∩ {w : ℂ | M < w.im}) ⊆ Ω := by
      rw [hsame q hqΩ]
      exact ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_re_lt I.modulus).inter
        (convex_halfSpace_im_gt M))).isPreconnected.subset_connectedComponentIn
        ⟨(hstrip q hqΩ).1, (hstrip q hqΩ).2, hqM⟩
        (fun w hw => hTS w hw.1 hw.2.1 (lt_of_lt_of_le hw.2.2 (le_abs_self _)))
    exact top_end hm hc.diffOn hc.injOn
      (fun z hz => ⟨(hstrip _ (hΦΩ z hz)).1, (hstrip _ (hΦΩ z hz)).2, hlow _ (hΦΩ z hz)⟩)
      (fun w h1 h2 h3 => by rw [hc.image_eq]; exact hT ⟨h1, h2, h3⟩) h.2.1 hx
  · -- Otherwise it reaches the bottom end only; reflect the strip by `w ↦ m - w`.
    simp only [not_exists, not_and, not_lt] at htop
    have hpneg : p.im < -M := by
      have := htop p hpΩ
      rcases lt_abs.1 hpM with h1 | h1
      · linarith
      · linarith
    have hT : {w : ℂ | 0 < w.re} ∩ ({w : ℂ | w.re < I.modulus} ∩ {w : ℂ | w.im < -M}) ⊆ Ω := by
      rw [hsame p hpΩ]
      exact ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_re_lt I.modulus).inter
        (convex_halfSpace_im_lt (-M)))).isPreconnected.subset_connectedComponentIn
        ⟨(hstrip p hpΩ).1, (hstrip p hpΩ).2, hpneg⟩
        (fun w hw => hTS w hw.1 hw.2.1 (by
          have : w.im < -M := hw.2.2
          rw [lt_abs]
          right
          linarith))
    refine top_end (M := M) (Ψ := fun z => (I.modulus : ℂ) - Φ z) hm
      ((differentiableOn_const _).sub hc.diffOn)
      (fun a ha b hb e => hc.injOn ha hb (sub_right_inj.1 e)) (fun z hz => ?_)
      (fun w h1 h2 h3 => ?_) (tendsto_sub_left _ h.2.1) (tendsto_sub_left _ hx)
    · have h1 := hstrip _ (hΦΩ z hz)
      have h2 := htop _ (hΦΩ z hz)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
      exact ⟨by linarith [h1.2], by linarith [h1.1], by linarith⟩
    · have hmem : (I.modulus : ℂ) - w ∈
          {w : ℂ | 0 < w.re} ∩ ({w : ℂ | w.re < I.modulus} ∩ {w : ℂ | w.im < -M}) := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
            Complex.ofReal_im] <;> linarith
      have := hT hmem
      rw [← hc.image_eq] at this
      obtain ⟨z, hz, hzw⟩ := this
      refine ⟨z, hz, ?_⟩
      show (I.modulus : ℂ) - Φ z = w
      rw [hzw]
      ring

omit hI hA hD in
/-- Two charts of one domain, where the second tends to infinity at no finite boundary point,
differ by a real affine map. -/
theorem chart_affine {Ω : Set ℂ} {Φ Φ' : ℂ → ℂ}
    (h : QuantumZipper.K3.IsConformalOnto Φ QuantumZipper.H Ω)
    (h' : QuantumZipper.K3.IsConformalOnto Φ' QuantumZipper.H Ω)
    (hinf : Tendsto Φ (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (cocompact ℂ))
    (hend : ∀ x : ℝ, ¬ Tendsto Φ' (𝓝[QuantumZipper.H] (x : ℂ)) (cocompact ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z ∈ QuantumZipper.H, Φ z = Φ' ((a : ℂ) * z + (b : ℂ)) := by
  have hHo : IsOpen QuantumZipper.H := h.isOpen
  have hB : SupercriticalConformalCovariance.IsConformalBijection Φ QuantumZipper.H Ω :=
    ⟨h.diffOn, fun z hz => by rw [← h.image_eq]; exact mem_image_of_mem Φ hz, h.injOn,
      fun w hw => by rw [← h.image_eq] at hw; exact hw⟩
  have hB' : SupercriticalConformalCovariance.IsConformalBijection Φ' QuantumZipper.H Ω :=
    ⟨h'.diffOn, fun z hz => by rw [← h'.image_eq]; exact mem_image_of_mem Φ' hz, h'.injOn,
      fun w hw => by rw [← h'.image_eq] at hw; exact hw⟩
  -- The transition map from the first chart to the second is an automorphism of the half plane.
  have hθ := InteractingSLE.isConformalBijection_comp
    (InteractingSLE.isConformalBijection_invFunOn hHo hB') hB
  have hθeq : ∀ z ∈ QuantumZipper.H, Φ' ((invFunOn Φ' QuantumZipper.H ∘ Φ) z) = Φ z :=
    fun z hz => Function.invFunOn_eq (hB'.2.surjOn (hB.2.mapsTo hz))
  rcases IGBlueprint.Lib.ExtWangWuLevel.aut_cases hθ with ⟨a, b, ha, hθa⟩ | ⟨x₀, a, b, ha, hθm⟩
  · exact ⟨a, b, ha, fun z hz => by rw [← hθeq z hz, hθa z hz]⟩
  -- If the transition map is a Möbius map with a real pole, the second chart would tend to
  -- infinity at a finite boundary point.
  exfalso
  apply hend b
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hwb : ∀ w ∈ QuantumZipper.H, w - (b : ℂ) ≠ 0 := by
    intro w hw h0
    have h1 := congrArg Complex.im h0
    have h2 : (0 : ℝ) < w.im := hw
    simp at h1
    linarith
  set σ : ℂ → ℂ := fun w => (x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹ with hσ
  have hσmem : ∀ w ∈ QuantumZipper.H, σ w ∈ QuantumZipper.H := by
    intro w hw
    have h2 : (0 : ℝ) < w.im := hw
    have hn : 0 < Complex.normSq (w - (b : ℂ)) := Complex.normSq_pos.2 (hwb w hw)
    have key : ((x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹).im =
        a * (w.im / Complex.normSq (w - (b : ℂ))) := by
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.inv_im]
      ring
    show 0 < ((x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹).im
    rw [key]
    exact mul_pos ha (div_pos h2 hn)
  have hθσ : ∀ w ∈ QuantumZipper.H, (invFunOn Φ' QuantumZipper.H ∘ Φ) (σ w) = w := by
    intro w hw
    rw [hθm _ (hσmem w hw)]
    show (a : ℂ) * (-(((x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹) - x₀)⁻¹) + b = w
    have e1 : (x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹ - x₀ = -((a : ℂ) * (w - (b : ℂ))⁻¹) := by ring
    rw [e1, inv_neg, neg_neg, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul,
      sub_add_cancel]
  have hΦ'σ : ∀ w ∈ QuantumZipper.H, Φ' w = Φ (σ w) := fun w hw => by
    rw [← hθeq _ (hσmem w hw), hθσ w hw]
  have hsub : Tendsto (fun w : ℂ => w - (b : ℂ)) (𝓝[QuantumZipper.H] (b : ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hwb w hw⟩
    have := ((continuous_sub_right (b : ℂ)).tendsto (b : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := QuantumZipper.H))
    simpa using this
  have hnorm : Tendsto (fun w => ‖σ w‖) (𝓝[QuantumZipper.H] (b : ℂ)) atTop := by
    have h1 := tendsto_norm_inv_nhdsNE_zero_atTop.comp hsub
    have h2 := (h1.const_mul_atTop ha).atTop_add
      (tendsto_const_nhds (x := -‖(x₀ : ℂ)‖))
    refine tendsto_atTop_mono' _ (eventually_nhdsWithin_of_forall fun w hw => ?_) h2
    show a * ‖(w - (b : ℂ))⁻¹‖ + -‖(x₀ : ℂ)‖ ≤ ‖(x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹‖
    rw [norm_sub_rev]
    have := norm_sub_norm_le ((a : ℂ) * (w - (b : ℂ))⁻¹) (x₀ : ℂ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at this
    linarith
  have hσT : Tendsto σ (𝓝[QuantumZipper.H] (b : ℂ)) (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (eventually_nhdsWithin_of_forall hσmem)⟩
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 hnorm
  exact (hinf.comp hσT).congr' (eventually_nhdsWithin_of_forall fun w hw => (hΦ'σ w hw).symm)

omit hI hA hD in
/-- The normalised arguments of two side charts which differ by a real affine map agree. -/
theorem arg_affine {J : AnnularCut} {E : Curve} {w₀ : ℂ} {Φ Φ' : ℂ → ℂ} {α α' : ℂ → ℝ}
    (h : SideChart J E w₀ Φ α) (h' : SideChart J E w₀ Φ' α') {a b : ℝ} (ha : 0 < a)
    (hab : ∀ z ∈ QuantumZipper.H, Φ z = Φ' ((a : ℂ) * z + (b : ℂ))) :
    ∀ z ∈ QuantumZipper.H, α z = α' ((a : ℂ) * z + (b : ℂ)) := by
  have hHo : IsOpen QuantumZipper.H := h.1.isOpen
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  -- The affine map and its inverse keep the half plane.
  have hmem : ∀ z ∈ QuantumZipper.H, (a : ℂ) * z + (b : ℂ) ∈ QuantumZipper.H := by
    intro z hz
    show 0 < ((a : ℂ) * z + (b : ℂ)).im
    have : (0 : ℝ) < z.im := hz
    simpa using mul_pos ha this
  have hinvmem : ∀ w ∈ QuantumZipper.H, (w - (b : ℂ)) / (a : ℂ) ∈ QuantumZipper.H := by
    intro w hw
    show 0 < ((w - (b : ℂ)) / (a : ℂ)).im
    have : (0 : ℝ) < w.im := hw
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos this ha
  have haffinv : ∀ w : ℂ, (a : ℂ) * ((w - (b : ℂ)) / (a : ℂ)) + (b : ℂ) = w := by
    intro w
    rw [mul_div_assoc', mul_div_cancel_left₀ _ ha0]
    ring
  have hca : Continuous fun z : ℂ => (a : ℂ) * z + (b : ℂ) := by fun_prop
  have hci : Continuous fun w : ℂ => (w - (b : ℂ)) / (a : ℂ) := by fun_prop
  -- The chain rule: the derivative of the first chart is `a` times that of the second.
  have hder : ∀ z ∈ QuantumZipper.H,
      deriv Φ z = (a : ℂ) * deriv Φ' ((a : ℂ) * z + (b : ℂ)) := by
    intro z hz
    have heq : Φ =ᶠ[𝓝 z] Φ' ∘ fun z : ℂ => (a : ℂ) * z + (b : ℂ) := by
      filter_upwards [hHo.mem_nhds hz] with w hw using hab w hw
    rw [heq.deriv_eq]
    have hd' : HasDerivAt Φ' (deriv Φ' ((a : ℂ) * z + (b : ℂ))) ((a : ℂ) * z + (b : ℂ)) :=
      ((h'.1.diffOn _ (hmem z hz)).differentiableAt (hHo.mem_nhds (hmem z hz))).hasDerivAt
    have haf : HasDerivAt (fun z : ℂ => (a : ℂ) * z + (b : ℂ)) (a : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
    rw [(hd'.comp z haf).deriv]
    ring
  -- Hence the second argument, read through the affine map, is an argument of the first chart.
  have hL : Lift QuantumZipper.H Φ (fun z => α' ((a : ℂ) * z + (b : ℂ))) := by
    refine ⟨h'.2.2.1.1.comp hca.continuousOn (fun z hz => hmem z hz), fun z hz => ?_⟩
    obtain ⟨hne, e⟩ := h'.2.2.1.2 _ (hmem z hz)
    refine ⟨by rw [hder z hz]; exact mul_ne_zero ha0 hne, ?_⟩
    show deriv Φ z = (‖deriv Φ z‖ : ℂ) * cis (α' ((a : ℂ) * z + (b : ℂ)))
    rw [hder z hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    conv_lhs => rw [e]
    push_cast
    ring
  obtain ⟨k, hk⟩ := lift_sub_const h.2.2.1 hL
  -- Both arguments tend to `π/2` at a boundary point sent to the outer edge, so `k = 0`.
  obtain ⟨ξ, y, hy, hlim⟩ := h.2.2.2.1
  have hα := h.2.2.2.2 ξ y hy hlim
  have hinvT : Tendsto (fun w : ℂ => (w - (b : ℂ)) / (a : ℂ))
      (𝓝[QuantumZipper.H] ((a * ξ + b : ℝ) : ℂ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hinvmem⟩
    have e : (((a * ξ + b : ℝ) : ℂ) - (b : ℂ)) / (a : ℂ) = ξ := by
      rw [div_eq_iff ha0]; push_cast; ring
    have := (hci.tendsto ((a * ξ + b : ℝ) : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := QuantumZipper.H))
    exact this.mono_right (le_of_eq (congrArg 𝓝 e))
  have haffT : Tendsto (fun z : ℂ => (a : ℂ) * z + (b : ℂ))
      (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝[QuantumZipper.H] ((a * ξ + b : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    have e : (a : ℂ) * (ξ : ℂ) + (b : ℂ) = ((a * ξ + b : ℝ) : ℂ) := by push_cast; ring
    have := (hca.tendsto (ξ : ℂ)).mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H))
    exact this.mono_right (le_of_eq (congrArg 𝓝 e))
  have hΦ' : Tendsto Φ' (𝓝[QuantumZipper.H] ((a * ξ + b : ℝ) : ℂ))
      (𝓝 ((J.modulus : ℂ) + y * Complex.I)) := by
    refine (hlim.comp hinvT).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    show Φ ((w - (b : ℂ)) / (a : ℂ)) = Φ' w
    rw [hab _ (hinvmem w hw), haffinv]
  have hα' := h'.2.2.2.2 (a * ξ + b) y hy hΦ'
  have h1 : Tendsto (fun z => α z + k * (2 * π)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 (π / 2)) :=
    (hα'.comp haffT).congr' (eventually_nhdsWithin_of_forall fun z hz => hk z hz)
  have h2 : Tendsto (fun z => α z + k * (2 * π)) (𝓝[QuantumZipper.H] (ξ : ℂ))
      (𝓝 (π / 2 + k * (2 * π))) := hα.add_const _
  have : (𝓝[QuantumZipper.H] (ξ : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      (by rw [InteractingSLE.closure_H]; exact (Complex.ofReal_im ξ).ge)
  have h3 := tendsto_nhds_unique h2 h1
  have hk0 : (k : ℝ) * (2 * π) = 0 := by linarith
  intro z hz
  have := hk z hz
  rw [hk0, add_zero] at this
  exact this.symm

end Piece

theorem side_same (Φ Φ' : ℂ → ℂ) (α α' : ℂ → ℝ)
    (h : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ α)
    (h' : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ' α') :
    ∀ ζ ∈ QuantumZipper.H, α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)) =
      α' (invFunOn Φ' QuantumZipper.H (localCoord D.chart ζ)) := by
  -- The two charts differ by a real affine map, since the side domain has one end only.
  obtain ⟨a, b, ha, hab⟩ := Piece.chart_affine h.1 h'.1 h.2.1
    (Piece.no_finite_end I hI A second hA h')
  intro ζ hζ
  have hw := Piece.chart_mem I A second D hD ζ hζ
  rw [← h.1.image_eq] at hw
  obtain ⟨z, hz, hzw⟩ := hw
  rw [← hzw]
  have hz' : (a : ℂ) * z + (b : ℂ) ∈ QuantumZipper.H := by
    show 0 < ((a : ℂ) * z + (b : ℂ)).im
    have : (0 : ℝ) < z.im := hz
    simpa using mul_pos ha this
  rw [h.1.injOn.leftInvOn_invFunOn hz, hab z hz, h'.1.injOn.leftInvOn_invFunOn hz']
  exact Piece.arg_affine h h' ha hab z hz

end SideSame

/-! Node 78.1, a piece of `means_flow`. -/

section EdgeChamber

variable (p : PairParameters) (P : Measure DirectedPair)

/-- Near a point of the outer edge off the full path, one translate of the half disc lies in one chamber, which
reaches the edge. -/
theorem edge_chamber (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve) (hA : HeldCross I j F A) (y : ℝ)
    (hy : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I), I.logPoint w ∈ I.region \ F.trace) :
    ∃ n : ℤ, ∃ D ∈ I.disks A (!j), (closure D.U ∩ I.oneEdge).Nonempty ∧ ∃ g : ℂ → ℂ,
      ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I),
        g w ∈ QuantumZipper.H ∧ D.chart (pt (g w)) = pt w := by
  classical
  -- A path parametrised on the unit interval, extended by a horizontal ray at each end.
  obtain ⟨E, hE⟩ : ∃ E : (ℝ → ℂ) → ℝ → ℂ, ∀ d t, E d t =
      if t < 0 then d 0 + (t : ℂ) else if t ≤ 1 then d t else d 1 + ((t - 1 : ℝ) : ℂ) :=
    ⟨fun d t => if t < 0 then d 0 + (t : ℂ) else if t ≤ 1 then d t else d 1 + ((t - 1 : ℝ) : ℂ),
      fun _ _ => rfl⟩
  have hm : 0 < I.modulus := hI.2.2.2.1
  have pinj : Function.Injective pt := OnePoint.coe_injective
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have pcont : Continuous pt := OnePoint.continuous_coe
  -- A curve given by a function depends only on its values on the unit interval.
  have hofFun : ∀ f g : ℝ → Sph, (∀ u ∈ Icc (0 : ℝ) 1, f u = g u) → Curve.ofFun f = Curve.ofFun g := by
    intro f g h
    unfold Curve.ofFun
    rw [show (fun p : RawCurve => ∀ u : unitInterval, p u = f u) = (fun p => ∀ u : unitInterval, p u = g u) from
      funext fun p => propext (forall_congr' fun u => by rw [h u u.2])]
  -- Components in the plane and on the sphere.
  have hptcc : ∀ (S : Set ℂ) (z : ℂ), z ∈ S →
      pt '' connectedComponentIn S z = connectedComponentIn (pt '' S) (pt z) := by
    intro S z hz
    apply Subset.antisymm
    · exact (isPreconnected_connectedComponentIn.image _ pcont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono (connectedComponentIn_subset _ _))
    · have hCr : connectedComponentIn (pt '' S) (pt z) ⊆ range pt :=
        (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
      have hpre : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' S) (pt z)) :=
        isPreconnected_connectedComponentIn.preimage_of_isOpenMap pinj popen hCr
      have hsub : pt ⁻¹' connectedComponentIn (pt '' S) (pt z) ⊆ connectedComponentIn S z :=
        hpre.subset_connectedComponentIn (show pt z ∈ _ from mem_connectedComponentIn (mem_image_of_mem _ hz))
          fun w hw => pinj.mem_set_image.1 (connectedComponentIn_subset _ _ hw)
      intro q hq
      obtain ⟨w, rfl⟩ := hCr hq
      exact ⟨w, hsub hq, rfl⟩
  -- A connected set off a proper line lies on one side.
  have hside : ∀ f : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine f → ∀ S : Set ℂ, IsPreconnected S →
      Disjoint S (range f) → ∀ w ∈ S,
        (w ∈ IGBlueprint.Lib.N29_1.upSet f → S ⊆ IGBlueprint.Lib.N29_1.upSet f) ∧
        (w ∈ IGBlueprint.Lib.N29_1.downSet f → S ⊆ IGBlueprint.Lib.N29_1.downSet f) := by
    intro f hf S hS hd w hw
    obtain ⟨hU, hD, hUD, hcov, -⟩ := hf.sides
    have hsub : S ⊆ IGBlueprint.Lib.N29_1.upSet f ∪ IGBlueprint.Lib.N29_1.downSet f := by
      rw [hcov]; exact fun x hx hr => Set.disjoint_left.1 hd hx hr
    exact ⟨fun h => hS.subset_left_of_subset_union hU hD hUD hsub ⟨w, hw, h⟩,
      fun h => hS.subset_right_of_subset_union hU hD hUD hsub ⟨w, hw, h⟩⟩
  -- A path across the closed strip, extended by its two rays, is a proper line.
  have hproper : ∀ d : ℝ → ℂ, ContinuousOn d (Icc 0 1) → InjOn d (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (d t).re ∈ Icc 0 I.modulus) → (d 0).re = 0 → (d 1).re = I.modulus →
      IGBlueprint.Lib.N29_1.ProperLine (E d) := by
    intro d hdc hdi hdr h0 h1
    have e1 : ∀ u, u < 0 → E d u = d 0 + (u : ℂ) := fun u h => by rw [hE, if_pos h]
    have e2 : ∀ u ∈ Icc (0 : ℝ) 1, E d u = d u := fun u h => by rw [hE, if_neg (not_lt.2 h.1), if_pos h.2]
    have e3 : ∀ u, 1 < u → E d u = d 1 + ((u - 1 : ℝ) : ℂ) := fun u h => by
      rw [hE, if_neg (by linarith), if_neg (not_le.2 h)]
    have r1 : ∀ u, u < 0 → (E d u).re = u := fun u h => by
      rw [e1 u h, Complex.add_re, Complex.ofReal_re, h0, zero_add]
    have r3 : ∀ u, 1 < u → (E d u).re = I.modulus + (u - 1) := fun u h => by
      rw [e3 u h, Complex.add_re, Complex.ofReal_re, h1]
    have r2 : ∀ u ∈ Icc (0 : ℝ) 1, (E d u).re ∈ Icc 0 I.modulus := fun u h => by
      rw [e2 u h]; exact hdr u h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hEp : E d = fun t => d (projIcc (0 : ℝ) 1 zero_le_one t) +
          ((t - projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) := by
        funext t
        rcases lt_or_ge t 0 with h | h
        · rw [e1 t h, projIcc_of_le_left zero_le_one h.le] <;> simp
        rcases le_or_gt t 1 with h' | h'
        · rw [e2 t ⟨h, h'⟩, projIcc_of_mem zero_le_one ⟨h, h'⟩] <;> simp
        · rw [e3 t h', projIcc_of_right_le zero_le_one h'.le] <;> simp
      rw [hEp]
      exact (hdc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2).add
        (Complex.continuous_ofReal.comp (continuous_id.sub (continuous_subtype_val.comp continuous_projIcc)))
    · intro s t hst
      have key : ∀ u v, u < 0 → E d u = E d v → u = v := by
        intro u v hu h
        have hr' := congrArg Complex.re h
        rw [r1 u hu] at hr'
        rcases lt_or_ge v 0 with hv | hv
        · rw [r1 v hv] at hr'; exact hr'
        rcases le_or_gt v 1 with hv' | hv'
        · exfalso; linarith [(r2 v ⟨hv, hv'⟩).1]
        · rw [r3 v hv'] at hr'; exfalso; linarith
      have key2 : ∀ u v, 1 < u → E d u = E d v → u = v := by
        intro u v hu h
        have hr' := congrArg Complex.re h
        rw [r3 u hu] at hr'
        rcases lt_or_ge v 0 with hv | hv
        · rw [r1 v hv] at hr'; exfalso; linarith
        rcases le_or_gt v 1 with hv' | hv'
        · exfalso; linarith [(r2 v ⟨hv, hv'⟩).2]
        · rw [r3 v hv'] at hr'; linarith
      rcases lt_or_ge s 0 with hs | hs
      · exact key s t hs hst
      rcases lt_or_ge t 0 with ht | ht
      · exact (key t s ht hst.symm).symm
      rcases lt_or_ge 1 s with hs' | hs'
      · exact key2 s t hs' hst
      rcases lt_or_ge 1 t with ht' | ht'
      · exact (key2 t s ht' hst.symm).symm
      · rw [e2 s ⟨hs, hs'⟩, e2 t ⟨ht, ht'⟩] at hst
        exact hdi ⟨hs, hs'⟩ ⟨ht, ht'⟩ hst
    · refine tendsto_atBot_atBot.2 fun B => ⟨min (-1) B, fun u hu => ?_⟩
      have hu0 : u < 0 := by linarith [min_le_left (-1) B]
      show (E d u).re ≤ B
      rw [r1 u hu0]; linarith [min_le_right (-1) B]
    · refine tendsto_atTop_atTop.2 fun B => ⟨max 2 (B + 1), fun u hu => ?_⟩
      have hu1 : 1 < u := by linarith [le_max_left 2 (B + 1)]
      show B ≤ (E d u).re
      rw [r3 u hu1]; linarith [le_max_right 2 (B + 1)]
  -- Deck translations commute with the extension.
  have hdeck : ∀ (d : ℝ → ℂ) (n : ℤ), deck n ∘ E d = E (deck n ∘ d) := by
    intro d n; funext t
    simp only [Function.comp_apply, hE]
    split_ifs <;> simp only [deck] <;> ring
  -- A point left of the strip lies on the side of the line given by its height.
  have hleft : ∀ d : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine (E d) →
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (d t).re) → (d 0).re = 0 → ∀ z : ℂ, z.re ≤ 0 →
      (z.im ≤ (d 0).im → z ∈ closure (IGBlueprint.Lib.N29_1.downSet (E d))) ∧
      ((d 0).im ≤ z.im → z ∈ closure (IGBlueprint.Lib.N29_1.upSet (E d))) := by
    intro d hf hd0 h0 z hz
    have e1 : ∀ u, u < 0 → E d u = d 0 + (u : ℂ) := fun u h => by rw [hE, if_pos h]
    have hre : ∀ u, 0 ≤ u → 0 ≤ (E d u).re := by
      intro u hu
      rw [hE, if_neg (not_lt.2 hu)]
      split_ifs with h1
      · exact hd0 u ⟨hu, h1⟩
      · rw [Complex.add_re, Complex.ofReal_re]
        have := hd0 1 ⟨zero_le_one, le_rfl⟩
        linarith [(not_le.1 h1)]
    have hon : ∀ w : ℂ, w.re < 0 → w ∈ range (E d) → w.im = (d 0).im := by
      rintro w hw ⟨u, rfl⟩
      rcases lt_or_ge u 0 with hu | hu
      · rw [e1 u hu, Complex.add_im, Complex.ofReal_im, add_zero]
      · exact absurd (hre u hu) (not_le.2 hw)
    have hz0 : z.im = (d 0).im → z ∈ range (E d) := by
      intro him
      rcases hz.lt_or_eq with h | h
      · refine ⟨z.re, ?_⟩
        rw [e1 _ h]; apply Complex.ext <;> simp [him, h0]
      · refine ⟨0, ?_⟩
        rw [hE, if_neg (lt_irrefl 0), if_pos zero_le_one]; apply Complex.ext <;> simp [him, h0, h]
    have hcl := hf.subset_closure_sides
    have hSc : IsPreconnected ((fun s : ℝ => z - (s : ℂ)) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (by fun_prop)
    have hz1 : z - 1 ∈ (fun s : ℝ => z - (s : ℂ)) '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hzS : z ∈ (fun s : ℝ => z - (s : ℂ)) '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hSd : z ∉ range (E d) → z.im ≠ (d 0).im →
        Disjoint ((fun s : ℝ => z - (s : ℂ)) '' Icc 0 1) (range (E d)) := by
      intro hn hne
      rw [Set.disjoint_left]
      rintro w ⟨s, hs, rfl⟩ hw
      rcases hs.1.lt_or_eq with h | h
      · have := hon _ (by simp; linarith) hw
        simp at this; exact hne this
      · rw [← h] at hw; simp at hw; exact hn hw
    constructor
    · intro him
      by_cases hn : z ∈ range (E d)
      · exact (hcl hn).2
      have hne : z.im ≠ (d 0).im := fun h => hn (hz0 h)
      have hlt : z.im < (d 0).im := lt_of_le_of_ne him hne
      apply subset_closure
      refine ((hside _ hf _ hSc (hSd hn hne) _ hz1).2 ?_) hzS
      refine hf.mem_downSet_of_ray fun t ht hr => ?_
      have := hon _ (by simp; linarith) hr
      simp at this; linarith
    · intro him
      by_cases hn : z ∈ range (E d)
      · exact (hcl hn).1
      have hne : z.im ≠ (d 0).im := fun h => hn (hz0 h)
      have hlt : (d 0).im < z.im := lt_of_le_of_ne him (Ne.symm hne)
      apply subset_closure
      refine ((hside _ hf _ hSc (hSd hn hne) _ hz1).1 ?_) hzS
      refine hf.mem_upSet_of_ray fun t ht hr => ?_
      have := hon _ (by simp; linarith) hr
      simp at this; linarith
  -- The values of a held path in the plane.
  have hheld : ∀ Y : Curve, Y.Simple → Y.finish ∈ I.oneEdge → Y.trace ⊆ closure I.strip →
      Y.firstTime I.oneEdge = 1 → pole ∉ Y.trace →
      Continuous (fun t => value (Y.run t)) ∧ InjOn (fun t => value (Y.run t)) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (value (Y.run t)).re ∈ Icc 0 I.modulus) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (value (Y.run t)).re < I.modulus) ∧ (value (Y.run 1)).re = I.modulus ∧
      ∀ t, Y.run t = pt (value (Y.run t)) := by
    intro Y hs hf htr hft hp
    have hpv : ∀ t, Y.run t = pt (value (Y.run t)) := by
      intro t
      have hnp : Y.run t ≠ pole := fun h => hp (h ▸ IGBlueprint.Lib.N9_8.run_mem_trace Y t)
      cases h : Y.run t with
      | none => exact absurd h hnp
      | some z => rfl
    have hcl : ∀ z : ℂ, pt z ∈ closure I.strip → z.re ∈ Icc 0 I.modulus := by
      intro z hz
      have h2 : z ∈ pt ⁻¹' closure I.strip := hz
      rw [popen.preimage_closure_eq_closure_preimage pcont] at h2
      unfold AnnularCut.strip at h2
      rw [preimage_image_eq _ pinj] at h2
      have hc : IsClosed (Complex.re ⁻¹' Icc 0 I.modulus) := isClosed_Icc.preimage Complex.continuous_re
      have h3 : z ∈ Complex.re ⁻¹' Icc 0 I.modulus := closure_minimal (t := Complex.re ⁻¹' Icc 0 I.modulus)
        (fun w hw => Ioo_subset_Icc_self (show w.re ∈ Ioo 0 I.modulus from hw)) hc h2
      exact h3
    have hgc : Continuous (fun t => value (Y.run t)) := by
      refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuous_iff.2 ?_
      have : ((↑) : ℂ → Sph) ∘ (fun t => value (Y.run t)) = Y.run := funext fun t => (hpv t).symm
      rw [this]; exact IGBlueprint.Lib.N17_2Window.continuous_run Y
    have hr : ∀ t ∈ Icc (0 : ℝ) 1, (value (Y.run t)).re ∈ Icc 0 I.modulus := by
      intro t ht
      apply hcl
      rw [← hpv t]
      exact htr ⟨t, ht, rfl⟩
    refine ⟨hgc, fun s hs' t ht hst => hs hs' ht
      ((hpv s).trans ((congrArg pt hst).trans (hpv t).symm)), hr, ?_, ?_, hpv⟩
    · intro t ht
      refine lt_of_le_of_ne (hr t ⟨ht.1, ht.2.le⟩).2 fun heq => ?_
      have hmem : Y.run t ∈ I.oneEdge := by rw [hpv t]; exact ⟨_, heq, rfl⟩
      have : Y.firstTime I.oneEdge ≤ t := by
        unfold Curve.firstTime
        exact csInf_le ⟨0, by rintro s (rfl | ⟨hs, -⟩); exacts [zero_le_one, hs.1]⟩
          (Or.inr ⟨⟨ht.1, ht.2.le⟩, hmem⟩)
      rw [hft] at this; linarith [ht.2]
    · obtain ⟨z, hz, hzeq⟩ := hf
      rw [show Y.run 1 = pt z from hzeq.symm]; exact hz
  have hext : ∀ Y : Curve, (I.extendedLine Y).pos = E (fun t => value (Y.run t)) := by
    intro Y; funext t; rw [hE]; rfl
  -- The force lies strictly between the driver and its translate.
  have hsepP : ∀ Q : DirectedPair, I.ordered Q → I.force - I.driver ∈ Ioo 0 fullTurn := by
    intro Q o
    have hIcc : I.force - I.driver ∈ Icc 0 fullTurn := hI.2.2.2.2.2.2.1
    have q1 : Q.1.start = I.start false := (o.1 false).2.1
    have q2 : Q.2.start = I.start true := (o.1 true).2.1
    have s1 : value Q.1.start = (I.driver : ℂ) * Complex.I := by rw [q1]; rfl
    have s2 : value Q.2.start = (I.force : ℂ) * Complex.I := by rw [q2]; rfl
    have hpos : ∀ (Y : Curve) (k : ℤ) (r : ℝ), r < 0 →
        ((I.extendedLine Y).translate k).pos r = deck k (value Y.start + r) := by
      intro Y k r hr; show deck k (if r < 0 then _ else _) = _; rw [if_pos hr]
    have hpiece : ∀ (a b : Passage), (∀ r : ℝ, r < 0 → a.pos r = b.pos r) →
        a.piece (-2) (-1) = b.piece (-2) (-1) := by
      intro a b h
      apply hofFun
      intro x hx
      show pt (a.pos _) = pt (b.pos _)
      rw [h _ (by linarith [hx.2])]
    refine ⟨lt_of_le_of_ne hIcc.1 fun h0 => ?_, lt_of_le_of_ne hIcc.2 fun h1 => ?_⟩
    · refine (o.2.2 0).2.2.1 ⟨-2, trivial, -1, trivial, -2, trivial, -1, trivial, by norm_num, by norm_num,
        hpiece _ _ fun r hr => ?_⟩
      rw [hpos _ _ _ hr, hpos _ _ _ hr, s1, s2]
      have : I.force = I.driver := by linarith
      rw [this]
    · refine (o.2.2 0).2.2.2 ⟨-2, trivial, -1, trivial, -2, trivial, -1, trivial, by norm_num, by norm_num,
        hpiece _ _ fun r hr => ?_⟩
      rw [hpos _ _ _ hr, hpos _ _ _ hr, s1, s2]
      have : I.force = I.driver + fullTurn := by linarith
      simp only [deck]; push_cast; rw [this]; push_cast; ring
  -- Each of the two held paths is a simple path across the closed strip avoiding the pole.
  have hcomp : ∀ Q : DirectedPair, I.ordered Q → ∀ (s : Bool) (Y : Curve), Y = (if s then Q.2 else Q.1) →
      Y.Simple ∧ Y.start = I.start s ∧ Y.finish ∈ I.oneEdge ∧ Y.trace ⊆ closure I.strip ∧
        Y.firstTime I.oneEdge = 1 ∧ pole ∉ Y.trace := by
    intro Q o s Y hY
    have hnp := IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
    subst hY
    cases s
    · exact ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1,
        (o.1 false).2.2.2.2.1, hnp.1⟩
    · exact ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1,
        (o.1 true).2.2.2.2.1, hnp.2⟩
  obtain ⟨X, hX⟩ := hA.1
  have hsep := hsepP _ hX
  have hAf := hcomp _ hX j A (by cases j <;> rfl)
  obtain ⟨gc, gi, gre, glt, g1, gpv⟩ := hheld A hAf.1 hAf.2.2.1 hAf.2.2.2.1 hAf.2.2.2.2.1 hAf.2.2.2.2.2
  -- The closed strip, and the continuity of the logarithmic chart on it.
  have hcls : closure I.openStrip = Complex.re ⁻¹' Icc 0 I.modulus := by
    show closure (Complex.re ⁻¹' Ioo 0 I.modulus) = _
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  have hlogc : ContinuousOn I.logPoint (Complex.re ⁻¹' Icc 0 I.modulus) := by
    have hcm : ContinuousOn I.map (closure (pt '' AnnularCut.ring I.modulus)) := hI.2.2.2.2.1.2
    show ContinuousOn (fun z => I.map (pt (Complex.exp (z - I.modulus)))) _
    have hfc : Continuous (fun z : ℂ => pt (Complex.exp (z - I.modulus))) :=
      pcont.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
    refine hcm.comp (f := fun z => pt (Complex.exp (z - I.modulus))) hfc.continuousOn ?_
    rw [← hcls]
    refine fun w hw => closure_mono ?_
      (image_closure_subset_closure_image (f := fun z => pt (Complex.exp (z - I.modulus))) hfc
        (mem_image_of_mem _ hw))
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v.re ∈ Ioo 0 I.modulus := hv
    refine ⟨_, ?_, rfl⟩
    show Real.exp (-I.modulus) < ‖_‖ ∧ ‖_‖ < 1
    rw [Complex.norm_exp]
    simp only [Complex.sub_re, Complex.ofReal_re]
    refine ⟨Real.exp_lt_exp.2 (by linarith [hv'.1]), ?_⟩
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [hv'.2])
  -- The chart is periodic under the deck translations.
  have hper : ∀ (n : ℤ) (w : ℂ), I.logPoint (deck n w) = I.logPoint w := by
    intro n w
    have : Complex.exp (deck n w - I.modulus) = Complex.exp (w - I.modulus) := by
      rw [show deck n w - (I.modulus : ℂ) = (w - I.modulus) + n * (2 * π * Complex.I) by
        unfold deck fullTurn; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    unfold AnnularCut.logPoint; rw [this]
  -- The held path is mapped into the full path.
  have hinF : ∀ t ∈ Icc (0 : ℝ) 1, I.logPoint (value (A.run t)) ∈ F.trace := by
    intro t ht
    have hFc := IGBlueprint.Lib.N17_2Window.continuous_run F
    have e : (A.map (I.logPoint ∘ value)).trace ⊆ F.trace := by
      rw [hA.2.1]
      unfold Curve.part
      rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun]
      · rintro _ ⟨s, -, rfl⟩; exact IGBlueprint.Lib.N9_8.run_mem_trace F _
      · exact Continuous.continuousOn (by fun_prop)
    apply e
    show I.logPoint (value (A.run t)) ∈ (Curve.ofFun ((I.logPoint ∘ value) ∘ A.run)).trace
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun]
    · exact ⟨t, ht, rfl⟩
    · exact hlogc.comp gc.continuousOn fun u hu => gre u hu
  -- The end of the held path is not a lift of the point of the outer edge.
  have hy0 : ∀ n : ℤ, y - fullTurn * n ≠ (value A.finish).im := by
    intro n hn
    have hend : deck n (value (A.run 1)) = (I.modulus : ℂ) + y * Complex.I := by
      apply Complex.ext
      · simp [deck, g1]
      · have : (value (A.run 1)).im = (value A.finish).im := rfl
        simp [deck, this]; linarith
    have hre1 : Tendsto (fun t => (value (A.run t)).re) (𝓝[<] 1) (𝓝 I.modulus) := by
      have := (Complex.continuous_re.comp gc).tendsto 1
      rw [Function.comp_apply, g1] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t => deck n (value (A.run t))) (𝓝[<] 1)
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hend]
        exact ((show Continuous fun t => deck n (value (A.run t)) by unfold deck; fun_prop).tendsto 1).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hre1.eventually (lt_mem_nhds hm)] with t ht hpos
        show (deck n (value (A.run t))).re ∈ Ioo 0 I.modulus
        have : (deck n (value (A.run t))).re = (value (A.run t)).re := by simp [deck]
        rw [this]
        exact ⟨hpos, glt t ⟨ht.1.le, ht.2⟩⟩
    obtain ⟨t, ht, hFt⟩ := ((show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and
      (hlim.eventually hy)).exists
    rw [hper] at hFt
    exact hFt.2 (hinF t ⟨ht.1.le, ht.2.le⟩)
  -- A segment of the imaginary axis followed by the end of a path which starts on the axis.
  have bent : ∀ (d : ℝ → ℂ) (t h0 h : ℝ), Continuous d → InjOn d (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (d s).re ∈ Icc 0 I.modulus) → (∀ s ∈ Ico (0 : ℝ) 1, (d s).re < I.modulus) →
      t ∈ Ico (0 : ℝ) 1 → d t = (h : ℂ) * Complex.I → h ≠ h0 →
      (∀ s ∈ Ioc t 1, ∀ y ∈ uIcc h0 h, d s ≠ (y : ℂ) * Complex.I) →
      ∃ b : ℝ → ℂ, ContinuousOn b (Icc 0 1) ∧ InjOn b (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, (b s).re ∈ Icc 0 I.modulus) ∧ (∀ s ∈ Ico (0 : ℝ) 1, (b s).re < I.modulus) ∧
        b 0 = (h0 : ℂ) * Complex.I ∧ b 1 = d 1 ∧
        b '' Icc 0 1 = (fun y : ℝ => (y : ℂ) * Complex.I) '' uIcc h0 h ∪
          (fun s => d (t + (1 - t) * s)) '' Icc 0 1 := by
    intro d t h0 h hdc hdi hdr hdlt ht hdt hne hav
    obtain ⟨b, hb⟩ : ∃ b : ℝ → ℂ, ∀ s, b s = if s ≤ 1 / 2 then ((h0 + 2 * s * (h - h0) : ℝ) : ℂ) * Complex.I
        else d (t + (1 - t) * (2 * s - 1)) := ⟨_, fun _ => rfl⟩
    have ht1 : 0 < 1 - t := sub_pos.2 ht.2
    have hseg : ∀ s ∈ Icc (0 : ℝ) (1 / 2), h0 + 2 * s * (h - h0) ∈ uIcc h0 h := fun s hs => by
      rw [← segment_eq_uIcc]
      exact ⟨1 - 2 * s, 2 * s, by linarith [hs.2], by linarith [hs.1], by ring,
        by simp only [smul_eq_mul]; ring⟩
    have hpar : ∀ s : ℝ, 1 / 2 < s → s ≤ 1 → t + (1 - t) * (2 * s - 1) ∈ Ioc t 1 := fun s h1 h2 =>
      ⟨by nlinarith, by nlinarith⟩
    have hpar' : ∀ s : ℝ, 1 / 2 < s → s ≤ 1 → t + (1 - t) * (2 * s - 1) ∈ Icc (0 : ℝ) 1 := fun s h1 h2 =>
      ⟨ht.1.trans (hpar s h1 h2).1.le, (hpar s h1 h2).2⟩
    have hb1 : b 1 = d 1 := by
      rw [hb, if_neg (by norm_num)]; congr 1; ring
    refine ⟨b, ?_, ?_, ?_, ?_, ?_, hb1, ?_⟩
    · rw [funext hb]
      refine (Continuous.if_le (by fun_prop) (hdc.comp (by fun_prop)) continuous_id continuous_const
        fun s (hs : s = 1 / 2) => ?_).continuousOn
      subst hs
      show (((h0 + 2 * (1 / 2) * (h - h0) : ℝ)) : ℂ) * Complex.I = d (t + (1 - t) * (2 * (1 / 2) - 1))
      rw [show h0 + 2 * (1 / 2) * (h - h0) = h by ring,
        show t + (1 - t) * (2 * (1 / 2) - 1) = t by ring, hdt]
    · have mix : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ 1 / 2 → ¬ y ≤ 1 / 2 → b x ≠ b y := by
        intro x hx y hy h1 h2 e
        rw [hb x, hb y, if_pos h1, if_neg h2] at e
        exact hav _ (hpar y (not_le.1 h2) hy.2) _ (hseg x ⟨hx.1, h1⟩) e.symm
      intro x hx y hy e
      by_cases h1 : x ≤ 1 / 2 <;> by_cases h2 : y ≤ 1 / 2
      · rw [hb x, hb y, if_pos h1, if_pos h2] at e
        have e1 := congrArg Complex.im e
        rw [Complex.mul_I_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_re] at e1
        have e2 := mul_right_cancel₀ (sub_ne_zero.2 hne) (show 2 * x * (h - h0) = 2 * y * (h - h0) by linarith)
        linarith
      · exact absurd e (mix x hx y hy h1 h2)
      · exact absurd e.symm (mix y hy x hx h2 h1)
      · rw [hb x, hb y, if_neg h1, if_neg h2] at e
        have e1 := hdi (hpar' x (not_le.1 h1) hx.2) (hpar' y (not_le.1 h2) hy.2) e
        have e2 := mul_left_cancel₀ ht1.ne' (show (1 - t) * (2 * x - 1) = (1 - t) * (2 * y - 1) by linarith)
        linarith
    · intro s hs
      rw [hb]; split_ifs with h1
      · rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]; exact ⟨le_rfl, hm.le⟩
      · exact hdr _ (hpar' s (not_le.1 h1) hs.2)
    · intro s hs
      rw [hb]; split_ifs with h1
      · rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]; exact hm
      · exact hdlt _ ⟨(hpar' s (not_le.1 h1) hs.2.le).1, by nlinarith [hs.2]⟩
    · rw [hb, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    · apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩
        rw [hb]; split_ifs with h1
        · exact Or.inl ⟨_, hseg s ⟨hs.1, h1⟩, rfl⟩
        · exact Or.inr ⟨2 * s - 1, ⟨by linarith [not_le.1 h1], by linarith [hs.2]⟩, rfl⟩
      · rintro z (⟨y, hy, rfl⟩ | ⟨s, hs, rfl⟩)
        · rw [← segment_eq_uIcc] at hy
          obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hy
          refine ⟨q / 2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hb, if_pos (by linarith : q / 2 ≤ 1 / 2)]
          exact congrArg (fun r : ℝ => (r : ℂ) * Complex.I)
            (by simp only [smul_eq_mul]; rw [show p = 1 - q by linarith]; ring)
        · rcases hs.1.lt_or_eq with h1 | h1
          · refine ⟨(s + 1) / 2, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
            rw [hb, if_neg (by linarith : ¬(s + 1) / 2 ≤ 1 / 2)]; congr 1; ring
          · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
            rw [hb, if_pos le_rfl, ← h1]
            show _ = d (t + (1 - t) * 0)
            rw [mul_zero, add_zero, hdt]
            exact congrArg (fun r : ℝ => (r : ℂ) * Complex.I) (by ring)
  -- The line of a bent path lies in a set which holds the left half-strip of the segment and the old path.
  have hrange : ∀ (S : Set ℂ) (b d : ℝ → ℂ) (t h0 h : ℝ), b 0 = (h0 : ℂ) * Complex.I → b 1 = d 1 →
      b '' Icc 0 1 = (fun y : ℝ => (y : ℂ) * Complex.I) '' uIcc h0 h ∪
        (fun s => d (t + (1 - t) * s)) '' Icc 0 1 → t ∈ Ico (0 : ℝ) 1 →
      (∀ y ∈ uIcc h0 h, ∀ z : ℂ, z.re ≤ 0 → z.im = y → z ∈ S) → (∀ s ∈ Icc (0 : ℝ) 1, d s ∈ S) →
      (∀ r : ℝ, 0 ≤ r → d 1 + (r : ℂ) ∈ S) → range (E b) ⊆ S := by
    intro S b d t h0 h h0e h1e him ht hax hd hr
    rintro _ ⟨u, rfl⟩
    rw [hE]
    split_ifs with hu hu'
    · refine hax h0 left_mem_uIcc _ ?_ ?_ <;> simp [h0e, hu.le]
    · have : b u ∈ b '' Icc 0 1 := ⟨u, ⟨not_lt.1 hu, hu'⟩, rfl⟩
      rw [him] at this
      rcases this with ⟨y, hy, e⟩ | ⟨s, hs, e⟩
      · rw [← e]; exact hax y hy _ (by simp) (by simp)
      · rw [← e]; exact hd _ ⟨by nlinarith [ht.1, ht.2, hs.1], by nlinarith [ht.2, hs.2]⟩
    · rw [h1e]; exact hr _ (by linarith [not_le.1 hu'])
  have hinE : ∀ d : ℝ → ℂ, (∀ s ∈ Icc (0 : ℝ) 1, d s ∈ range (E d)) ∧
      (∀ r : ℝ, 0 ≤ r → d 1 + (r : ℂ) ∈ range (E d)) := by
    intro d
    refine ⟨fun s hs => ⟨s, by rw [hE, if_neg (not_lt.2 hs.1), if_pos hs.2]⟩, fun r hr => ⟨1 + r, ?_⟩⟩
    rw [hE, if_neg (by linarith)]
    split_ifs with h
    · obtain rfl : r = 0 := by linarith
      simp
    · simp
  -- A path across the closed strip.
  let Pth : (ℝ → ℂ) → Prop := fun d => Continuous d ∧ InjOn d (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (d s).re ∈ Icc 0 I.modulus) ∧ (∀ s ∈ Ico (0 : ℝ) 1, (d s).re < I.modulus) ∧
    (d 0).re = 0 ∧ (d 1).re = I.modulus
  -- The two bent paths of the pieces, from the three ordered lines: below, moving, above.
  have bentk : ∀ (p1 m p2 : ℝ → ℂ) (t1 t2 h1 h2 : ℝ), Pth p1 → Pth m → Pth p2 →
      IGBlueprint.Lib.N29_5Fin.Below (E p1) (E m) → IGBlueprint.Lib.N29_5Fin.Below (E m) (E p2) →
      t1 ∈ Ico (0 : ℝ) 1 → t2 ∈ Ico (0 : ℝ) 1 → p1 t1 = (h1 : ℂ) * Complex.I → p2 t2 = (h2 : ℂ) * Complex.I →
      (p1 0).im ≤ h1 → h1 < (m 0).im → (m 0).im < h2 → h2 ≤ (p2 0).im →
      (∀ s ∈ Ioc t1 1, ∀ y ∈ Icc h1 (m 0).im, p1 s ≠ (y : ℂ) * Complex.I) →
      (∀ s ∈ Ioc t2 1, ∀ y ∈ Icc (m 0).im h2, p2 s ≠ (y : ℂ) * Complex.I) →
      ∃ b c : ℝ → ℂ,
        ContinuousOn b (Icc 0 1) ∧ InjOn b (Icc 0 1) ∧ ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (b t).re ∈ Icc 0 I.modulus) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (c t).re ∈ Icc 0 I.modulus) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, (b t).re < I.modulus) ∧ (∀ t ∈ Ico (0 : ℝ) 1, (c t).re < I.modulus) ∧
        (b 0).re = 0 ∧ b 0 = c 0 ∧ (b 1).re = I.modulus ∧ c 1 = p2 1 ∧ b 1 = p1 1 ∧
        b '' Icc 0 1 = (fun y : ℝ => (y : ℂ) * Complex.I) '' uIcc (m 0).im h1 ∪
          (fun s => p1 (t1 + (1 - t1) * s)) '' Icc 0 1 ∧
        c '' Icc 0 1 = (fun y : ℝ => (y : ℂ) * Complex.I) '' uIcc (m 0).im h2 ∪
          (fun s => p2 (t2 + (1 - t2) * s)) '' Icc 0 1 ∧
        IGBlueprint.Lib.N29_1.upSet (E b) ∩ IGBlueprint.Lib.N29_1.downSet (E c) ⊆
          IGBlueprint.Lib.N29_1.upSet (E p1) ∩ IGBlueprint.Lib.N29_1.downSet (E p2) ∧
        IGBlueprint.Lib.N29_5Fin.Below (E b) (E c) := by
    intro p1 m p2 t1 t2 h1 h2 P1 M P2 l1 l2 ht1 ht2 e1 e2 i1 i2 i3 i4 av1 av2
    obtain ⟨k1, n1, r1, s1, z1, o1⟩ := P1
    obtain ⟨km, nm, rm, -, zm, om⟩ := M
    obtain ⟨k2, n2, r2, s2, z2, o2⟩ := P2
    obtain ⟨h0, hh0⟩ : ∃ h0, h0 = (m 0).im := ⟨_, rfl⟩
    rw [← hh0] at i2 i3 av1 av2 ⊢
    have u1 : uIcc h0 h1 = Icc h1 h0 := uIcc_of_ge i2.le
    have u2 : uIcc h0 h2 = Icc h0 h2 := uIcc_of_le i3.le
    obtain ⟨b, bc, bi, br, blt, b0, b1, bim⟩ := bent p1 t1 h0 h1 k1 n1 r1 s1 ht1 e1 i2.ne (by rw [u1]; exact av1)
    obtain ⟨c, cc, ci, cr, clt, c0, c1, cim⟩ := bent p2 t2 h0 h2 k2 n2 r2 s2 ht2 e2 i3.ne' (by rw [u2]; exact av2)
    have E1 := hproper p1 k1.continuousOn n1 r1 z1 o1
    have Em := hproper m km.continuousOn nm rm zm om
    have E2 := hproper p2 k2.continuousOn n2 r2 z2 o2
    have Eb := hproper b bc bi br (by rw [b0]; simp) (by rw [b1]; exact o1)
    have Ec := hproper c cc ci cr (by rw [c0]; simp) (by rw [c1]; exact o2)
    have selfU : ∀ f : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine f → range f ⊆ closure (IGBlueprint.Lib.N29_1.upSet f) :=
      fun f hf => hf.subset_closure_sides.trans inter_subset_left
    have selfD : ∀ f : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine f → range f ⊆ closure (IGBlueprint.Lib.N29_1.downSet f) :=
      fun f hf => hf.subset_closure_sides.trans inter_subset_right
    have B1 : IGBlueprint.Lib.N29_5Fin.Below (E p1) (E b) := by
      refine IGBlueprint.Lib.N29_5Fin.below_of_up E1 Eb (hrange _ b p1 t1 h0 h1 b0 b1 bim ht1 ?_ ?_ ?_)
      · intro y hy z hz hi
        rw [u1] at hy
        exact (hleft p1 E1 (fun s hs => (r1 s hs).1) z1 z hz).2 (by rw [hi]; exact i1.trans hy.1)
      · exact fun s hs => selfU _ E1 ((hinE p1).1 s hs)
      · exact fun r hr => selfU _ E1 ((hinE p1).2 r hr)
    have C2 : IGBlueprint.Lib.N29_5Fin.Below (E c) (E p2) := by
      refine IGBlueprint.Lib.N29_5Fin.below_of_down Ec E2 (hrange _ c p2 t2 h0 h2 c0 c1 cim ht2 ?_ ?_ ?_)
      · intro y hy z hz hi
        rw [u2] at hy
        exact (hleft p2 E2 (fun s hs => (r2 s hs).1) z2 z hz).1 (by rw [hi]; exact hy.2.trans i4)
      · exact fun s hs => selfD _ E2 ((hinE p2).1 s hs)
      · exact fun r hr => selfD _ E2 ((hinE p2).2 r hr)
    have Bm : IGBlueprint.Lib.N29_5Fin.Below (E b) (E m) := by
      have D : range (E p1) ⊆ closure (IGBlueprint.Lib.N29_1.downSet (E m)) := (selfD _ E1).trans (closure_mono l1.1)
      refine IGBlueprint.Lib.N29_5Fin.below_of_down Eb Em (hrange _ b p1 t1 h0 h1 b0 b1 bim ht1 ?_ ?_ ?_)
      · intro y hy z hz hi
        rw [u1] at hy
        exact (hleft m Em (fun s hs => (rm s hs).1) zm z hz).1 (by rw [hi, ← hh0]; exact hy.2)
      · exact fun s hs => D ((hinE p1).1 s hs)
      · exact fun r hr => D ((hinE p1).2 r hr)
    have mC : IGBlueprint.Lib.N29_5Fin.Below (E m) (E c) := by
      have D : range (E p2) ⊆ closure (IGBlueprint.Lib.N29_1.upSet (E m)) := (selfU _ E2).trans (closure_mono l2.2)
      refine IGBlueprint.Lib.N29_5Fin.below_of_up Em Ec (hrange _ c p2 t2 h0 h2 c0 c1 cim ht2 ?_ ?_ ?_)
      · intro y hy z hz hi
        rw [u2] at hy
        exact (hleft m Em (fun s hs => (rm s hs).1) zm z hz).2 (by rw [hi, ← hh0]; exact hy.1)
      · exact fun s hs => D ((hinE p2).1 s hs)
      · exact fun r hr => D ((hinE p2).2 r hr)
    exact ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, by rw [b0]; simp, by rw [b0, c0], by rw [b1]; exact o1,
      c1, b1, bim, cim, fun z hz => ⟨B1.2 hz.1, C2.1 hz.2⟩, Bm.trans mC⟩
  -- The held path and its translates.
  have hfd := hsep
  have a0 : value (A.run 0) = ((if j then I.force else I.driver : ℝ) : ℂ) * Complex.I := by
    show value A.start = _
    rw [hAf.2.1]; rfl
  have htr : ∀ Y : Curve, (∀ t, Y.run t = pt (value (Y.run t))) →
      Y.trace = pt '' ((fun t => value (Y.run t)) '' Icc 0 1) := by
    intro Y h
    rw [image_image]
    exact image_congr fun t _ => h t
  have hsegtr : ∀ x y : ℝ, ((linePiece x y).map (atInfinity (fun z => z * Complex.I))).trace =
      pt '' ((fun r : ℝ => (r : ℂ) * Complex.I) '' uIcc x y) := by
    intro x y
    have lc : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    have h : (linePiece x y).trace = (fun t : ℝ => realPt (x + t * (y - x))) '' unitInterval :=
      IGBlueprint.Lib.N30_2Trace.trace_ofFun lc.continuousOn
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ Piece.mulI_cont, h, ← segment_eq_uIcc, segment_eq_image',
      image_image, image_image, image_image]
    rfl
  have hrc : ∀ d d' : ℝ → ℂ, d '' Icc 0 1 = d' '' Icc 0 1 → d 0 = d' 0 → d 1 = d' 1 →
      range (E d) ⊆ range (E d') := by
    rintro d d' him h0 h1 _ ⟨u, rfl⟩
    rcases lt_or_ge u 0 with hu | hu
    · exact ⟨u, by rw [hE, hE, if_pos hu, if_pos hu, h0]⟩
    rcases le_or_gt u 1 with hu' | hu'
    · have : d u ∈ d' '' Icc 0 1 := him ▸ ⟨u, ⟨hu, hu'⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := this
      refine ⟨s, ?_⟩
      rw [hE, hE, if_neg (not_lt.2 hs.1), if_pos hs.2, if_neg (not_lt.2 hu), if_pos hu', e]
    · exact ⟨u, by rw [hE, hE, if_neg (not_lt.2 hu), if_neg (not_le.2 hu'), if_neg (not_lt.2 hu),
        if_neg (not_le.2 hu'), h1]⟩
  have hsides : ∀ f g : ℝ → ℂ, range f = range g →
      IGBlueprint.Lib.N29_1.upSet f = IGBlueprint.Lib.N29_1.upSet g ∧
      IGBlueprint.Lib.N29_1.downSet f = IGBlueprint.Lib.N29_1.downSet g := by
    intro f g h
    unfold IGBlueprint.Lib.N29_1.upSet IGBlueprint.Lib.N29_1.downSet
    rw [h]; exact ⟨rfl, rfl⟩
  have hlift : ∀ k : ℤ, Pth (fun t => value ((IGBlueprint.AnnularCut.liftShift A k).run t)) ∧ (IGBlueprint.AnnularCut.liftShift A k).Simple ∧
      (IGBlueprint.AnnularCut.liftShift A k).start = pt (deck k (value (A.run 0))) ∧
      (IGBlueprint.AnnularCut.liftShift A k).finish = pt (deck k (value (A.run 1))) ∧
      (∀ t, (IGBlueprint.AnnularCut.liftShift A k).run t = pt (value ((IGBlueprint.AnnularCut.liftShift A k).run t))) ∧
      (fun t => value ((IGBlueprint.AnnularCut.liftShift A k).run t)) '' Icc 0 1 = (deck k ∘ fun t => value (A.run t)) '' Icc 0 1 ∧
      range (E (fun t => value ((IGBlueprint.AnnularCut.liftShift A k).run t))) = range (E (deck k ∘ fun t => value (A.run t))) := by
    intro k
    obtain ⟨B, hB⟩ : ∃ B, B = IGBlueprint.AnnularCut.liftShift A k := ⟨_, rfl⟩
    rw [← hB]
    have hBm : B = A.map (atInfinity (deck k)) := hB
    have Btr : B.trace = pt '' ((deck k ∘ fun t => value (A.run t)) '' Icc 0 1) := by
      rw [hBm, IGBlueprint.Lib.N30_2Trace.trace_map _ (Piece.deck_cont _), htr A gpv]
      simp only [image_image]
      rfl
    have Bstart : B.start = pt (deck k (value (A.run 0))) := by
      rw [hBm, Piece.start_map _ (Piece.deck_cont _), show A.start = A.run 0 from rfl, gpv 0]; rfl
    have Bfin : B.finish = pt (deck k (value (A.run 1))) := by
      rw [hBm, Piece.fin_map _ (Piece.deck_cont _), show A.finish = A.run 1 from rfl, gpv 1]; rfl
    have Bs : B.Simple := by
      rw [hBm]
      exact IGBlueprint.Lib.N59_2Fin.simple_map' isCompact_univ hAf.1 (subset_univ _)
        (Piece.deck_cont _).continuousOn (fun x _ y _ e => Piece.deck_inj _ e)
    have Bp : pole ∉ B.trace := by
      rw [Btr]
      rintro ⟨z, -, e⟩
      exact OnePoint.coe_ne_infty _ e
    have Bend : B.finish ∈ I.oneEdge := by
      rw [Bfin]
      exact ⟨_, show (deck k (value (A.run 1))).re = I.modulus by simpa [deck] using g1, rfl⟩
    have Bcl : B.trace ⊆ closure I.strip := by
      rw [Btr]
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hz : deck k (value (A.run t)) ∈ closure I.openStrip := by
        rw [hcls]
        show (deck k (value (A.run t))).re ∈ Icc 0 I.modulus
        simpa [deck] using gre t ht
      exact image_closure_subset_closure_image pcont ⟨_, hz, rfl⟩
    have Bft : B.firstTime I.oneEdge = 1 := by
      have hbd : BddBelow (insert 1 {t ∈ unitInterval | B.run t ∈ I.oneEdge}) :=
        ⟨0, by rintro s (rfl | ⟨hs, -⟩); exacts [zero_le_one, hs.1]⟩
      unfold Curve.firstTime
      refine le_antisymm (csInf_le hbd (mem_insert _ _)) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
      rintro t (rfl | ⟨ht, hmem⟩)
      · exact le_rfl
      have h1 : B.run t ∈ pt '' ((deck k ∘ fun t => value (A.run t)) '' Icc 0 1) := Btr ▸ ⟨t, ht, rfl⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h1
      obtain ⟨z, hz, ez⟩ := hmem
      have hz' : z.re = I.modulus := hz
      have e2 : z = deck k (value (A.run s)) := pinj (ez.trans e.symm)
      rw [e2] at hz'
      have hre : (value (A.run s)).re = I.modulus := by simpa [deck] using hz'
      have s1 : s = 1 := by
        by_contra hne
        exact absurd hre (glt s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩).ne
      have e3 : B.run t = B.run 1 := by
        rw [← e, s1, show B.run 1 = B.finish from rfl, Bfin]; rfl
      exact (Bs ht ⟨zero_le_one, le_rfl⟩ e3).ge
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hheld B Bs Bend Bcl Bft Bp
    have Bim : (fun t => value (B.run t)) '' Icc 0 1 = (deck k ∘ fun t => value (A.run t)) '' Icc 0 1 :=
      pinj.image_injective ((htr B q6).symm.trans Btr)
    have v0 : value (B.run 0) = deck k (value (A.run 0)) := by
      rw [show B.run 0 = B.start from rfl, Bstart]; rfl
    have v1 : value (B.run 1) = deck k (value (A.run 1)) := by
      rw [show B.run 1 = B.finish from rfl, Bfin]; rfl
    refine ⟨⟨q1, q2, q3, q4, ?_, q5⟩, Bs, Bstart, Bfin, q6, Bim,
      Subset.antisymm (hrc _ _ Bim v0 v1) (hrc _ _ Bim.symm v0.symm v1.symm)⟩
    show (value (B.run 0)).re = 0
    rw [v0]
    simp [deck, a0]
  have hlow : ∀ (Y Z : Curve) (k l : ℤ), ((I.extendedLine Y).translate k).lower ((I.extendedLine Z).translate l) →
      IGBlueprint.Lib.N29_5Fin.Below (E (deck k ∘ fun t => value (Y.run t))) (E (deck l ∘ fun t => value (Z.run t))) := by
    intro Y Z k l h
    have e : ∀ (Y : Curve) (k : ℤ), ((I.extendedLine Y).translate k).pos = E (deck k ∘ fun t => value (Y.run t)) := by
      intro Y k
      rw [← hdeck, ← hext]; rfl
    have h1 := h.1
    have h2 := h.2.1
    unfold Passage.below at h1
    unfold Passage.above at h2
    rw [e, e] at h1 h2
    exact ⟨h1, h2⟩
  have d0 : ∀ f : ℝ → ℂ, deck 0 ∘ f = f := fun f => funext fun t => by simp [deck]
  have Xf := hcomp _ hX (!j) X (by cases j <;> rfl)
  obtain ⟨mc, mi, mre, mlt, m1, -⟩ := hheld X Xf.1 Xf.2.2.1 Xf.2.2.2.1 Xf.2.2.2.2.1 Xf.2.2.2.2.2
  have x0 : value (X.run 0) = ((if (!j) then I.force else I.driver : ℝ) : ℂ) * Complex.I := by
    show value X.start = _
    rw [Xf.2.1]; rfl
  have PA : Pth (fun t => value (A.run t)) :=
    ⟨gc, gi, gre, glt, by show (value (A.run 0)).re = 0; rw [a0]; simp, g1⟩
  have PX : Pth (fun t => value (X.run t)) :=
    ⟨mc, mi, mre, mlt, by show (value (X.run 0)).re = 0; rw [x0]; simp, m1⟩
  have hshift : ∀ r : ℝ, (fun s : ℝ => r + (1 - r) * s) '' Icc 0 1 = segment ℝ r 1 := by
    intro r
    rw [segment_eq_image']
    exact image_congr fun s _ => by simp only [smul_eq_mul]; ring
  -- The two pieces, parametrised in the plane.
  have key : ∃ b c : ℝ → ℂ,
      ContinuousOn b (Icc 0 1) ∧ InjOn b (Icc 0 1) ∧ ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (b t).re ∈ Icc 0 I.modulus) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (c t).re ∈ Icc 0 I.modulus) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (b t).re < I.modulus) ∧ (∀ t ∈ Ico (0 : ℝ) 1, (c t).re < I.modulus) ∧
      (b 0).re = 0 ∧ b 0 = c 0 ∧ (b 1).re = I.modulus ∧ c 1 = b 1 + (fullTurn : ℂ) * Complex.I ∧
      (∃ k : ℤ, b 1 = deck k (value A.finish)) ∧
      (I.pieces A (!j)).1.trace = pt '' (b '' Icc 0 1) ∧ (I.pieces A (!j)).2.trace = pt '' (c '' Icc 0 1) ∧
      IGBlueprint.Lib.N29_1.upSet (E b) ∩ IGBlueprint.Lib.N29_1.downSet (E c) ⊆ I.gap A (!j) ∧
      IGBlueprint.Lib.N29_5Fin.Below (E b) (E c) := by
    cases j
    · change I.ordered (A, X) at hX
      change value (A.run 0) = (I.driver : ℂ) * Complex.I at a0
      change value (X.run 0) = (I.force : ℂ) * Complex.I at x0
      obtain ⟨PC, Cs, Cst, Cfin, Cpv, Cim, Crg⟩ := hlift 1
      have o := hX.2.2 0
      have l1 := hlow A X 0 0 o.1
      have l2 := hlow X A 0 (0 + 1) o.2.1
      rw [d0, d0] at l1
      rw [d0, zero_add] at l2
      replace l2 : IGBlueprint.Lib.N29_5Fin.Below (E fun t => value (X.run t))
          (E fun t => value ((IGBlueprint.AnnularCut.liftShift A 1).run t)) := by
        unfold IGBlueprint.Lib.N29_5Fin.Below at l2 ⊢
        rw [(hsides _ _ Crg).1, (hsides _ _ Crg).2]; exact l2
      have c0 : value ((IGBlueprint.AnnularCut.liftShift A 1).run 0) = ((I.driver + fullTurn : ℝ) : ℂ) * Complex.I := by
        rw [show (IGBlueprint.AnnularCut.liftShift A 1).run 0 = (IGBlueprint.AnnularCut.liftShift A 1).start from rfl, Cst, a0]
        show deck 1 ((I.driver : ℂ) * Complex.I) = _
        simp only [deck]; push_cast; ring
      have haxis : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc (I.force - fullTurn) I.force,
          value (A.run s) ≠ (y : ℂ) * Complex.I := by
        intro s hs y hy h
        have e : A.run s = pt ((y : ℂ) * Complex.I) := by rw [gpv s, h]
        have m1 : A.run s ∈ A.trace \ {A.start} := by
          refine ⟨⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩, fun h0 => ?_⟩
          exact hs.1.ne' (hAf.1 ⟨hs.1.le, hs.2⟩ ⟨le_rfl, zero_le_one⟩ h0)
        exact Set.disjoint_left.1 hX.2.1 m1 ⟨_, ⟨y, hy, rfl⟩, e.symm⟩
      obtain ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, z0, bc0, o1, c1, b1, bim, cim, hsub, hbel⟩ :=
        bentk (fun t => value (A.run t)) (fun t => value (X.run t)) (fun t => value ((IGBlueprint.AnnularCut.liftShift A 1).run t))
          0 0 I.driver (I.driver + fullTurn) PA PX PC l1 l2 ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩
          a0 c0 (by simp [a0]) (by simp [x0]; linarith [hfd.1]) (by simp [x0]; linarith [hfd.2])
          (by simp [c0])
          (by
            intro s hs y hy
            simp [x0] at hy
            exact haxis s hs y ⟨by linarith [hy.1, hfd.2], hy.2⟩)
          (by
            intro s hs y hy h
            simp [x0] at hy
            have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
            have : value ((IGBlueprint.AnnularCut.liftShift A 1).run s) ∈ (deck 1 ∘ fun t => value (A.run t)) '' Icc 0 1 :=
              Cim ▸ ⟨s, hsI, rfl⟩
            obtain ⟨r, hr, e⟩ := this
            have r0 : r ≠ 0 := by
              intro h0
              have e2 : value ((IGBlueprint.AnnularCut.liftShift A 1).run s) = value ((IGBlueprint.AnnularCut.liftShift A 1).run 0) := by
                rw [← e, h0, show (IGBlueprint.AnnularCut.liftShift A 1).run 0 = (IGBlueprint.AnnularCut.liftShift A 1).start from rfl, Cst]; rfl
              exact hs.1.ne' (PC.2.1 hsI ⟨le_rfl, zero_le_one⟩ e2)
            refine haxis r ⟨lt_of_le_of_ne hr.1 r0.symm, hr.2⟩ (y - fullTurn)
              ⟨by linarith [hy.1], by linarith [hy.2, hfd.1]⟩ ?_
            have e3 : deck 1 (value (A.run r)) = (y : ℂ) * Complex.I := e.trans h
            simp only [deck] at e3
            push_cast at e3 ⊢
            linear_combination e3)
      simp only [x0] at bim cim
      rw [show ((I.force : ℂ) * Complex.I).im = I.force by simp] at bim cim
      have j1 : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = A.start := by
        rw [Piece.seg_finish, hAf.2.1]; rfl
      have j2 : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish =
          (IGBlueprint.AnnularCut.liftShift A 1).start := by
        rw [Piece.seg_finish, show (IGBlueprint.AnnularCut.liftShift A 1).start = (IGBlueprint.AnnularCut.liftShift A 1).run 0 from rfl, Cpv 0, c0]
      simp only [sub_zero, one_mul, zero_add] at bim cim
      have c1e : c 1 = b 1 + (fullTurn : ℂ) * Complex.I := by
        rw [c1, b1]
        show value ((IGBlueprint.AnnularCut.liftShift A 1).run 1) = value (A.run 1) + _
        rw [show (IGBlueprint.AnnularCut.liftShift A 1).run 1 = (IGBlueprint.AnnularCut.liftShift A 1).finish from rfl, Cfin]
        show deck 1 (value (A.run 1)) = _
        simp [deck]
      refine ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, z0, bc0, o1, c1e, ⟨0, ?_⟩, ?_, ?_, ?_, hbel⟩
      · rw [b1]; simp [deck]; rfl
      · show (((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).join A).trace = _
        rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join j1, hsegtr, htr A gpv, bim, image_union]
      · show (((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).join
          (IGBlueprint.AnnularCut.liftShift A 1)).trace = _
        rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join j2, hsegtr, htr _ Cpv, cim, image_union]
      · intro z hz
        have h := hsub hz
        refine ⟨?_, ?_⟩
        · show z ∈ IGBlueprint.Lib.N29_1.upSet (I.extendedLine A).pos
          rw [hext]; exact h.1
        · show z ∈ IGBlueprint.Lib.N29_1.downSet (deck 1 ∘ (I.extendedLine A).pos)
          rw [hext, hdeck, ← (hsides _ _ Crg).2]; exact h.2
    · change I.ordered (X, A) at hX
      change value (A.run 0) = (I.force : ℂ) * Complex.I at a0
      change value (X.run 0) = (I.driver : ℂ) * Complex.I at x0
      obtain ⟨PB, Bs, Bst, Bfin, Bpv, Bim, Brg⟩ := hlift (-1)
      obtain ⟨B, hB⟩ : ∃ B, B = IGBlueprint.AnnularCut.liftShift A (-1) := ⟨_, rfl⟩
      rw [← hB] at PB Bs Bst Bfin Bpv Bim Brg
      have o0 := hX.2.2 0
      have om1 := hX.2.2 (-1)
      have l1 := hlow A X (-1) (-1 + 1) om1.2.1
      have l2 := hlow X A 0 0 o0.1
      rw [show (-1 : ℤ) + 1 = 0 by norm_num, d0] at l1
      rw [d0, d0] at l2
      replace l1 : IGBlueprint.Lib.N29_5Fin.Below (E fun t => value (B.run t)) (E fun t => value (X.run t)) := by
        unfold IGBlueprint.Lib.N29_5Fin.Below at l1 ⊢
        rw [(hsides _ _ Brg).1, (hsides _ _ Brg).2]; exact l1
      have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
        pcont.comp (by fun_prop)
      obtain ⟨u, hu⟩ : ∃ u, u = I.nearestBase A .right := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = I.nearestBase A .left := ⟨_, rfl⟩
      have hus : u = sSup {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
        rw [hu, hB]; exact if_pos rfl
      have hvs : v = sInf {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
        rw [hv]; exact if_neg (by simp)
      have umem : u ∈ {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
        rw [hus]
        refine IsClosed.csSup_mem (isClosed_Icc.inter ((Piece.trace_closed B).preimage contI)) ?_
          ⟨I.driver, fun y hy => hy.1.2⟩
        refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith [hfd.2]⟩, ?_⟩
        have e : pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) = B.run 0 := by
          rw [show B.run 0 = B.start from rfl, Bst, a0]
          congr 1
          simp only [deck]; push_cast; ring
        rw [e]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have vmem : v ∈ {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
        rw [hvs]
        refine IsClosed.csInf_mem (isClosed_Icc.inter ((Piece.trace_closed A).preimage contI)) ?_
          ⟨I.driver, fun y hy => hy.1.1⟩
        refine ⟨I.force, ⟨by linarith [hfd.1], le_rfl⟩, ?_⟩
        have e : pt ((I.force : ℂ) * Complex.I) = A.run 0 := by rw [gpv 0, a0]
        rw [e]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have hopen : ∀ (k : ℤ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
          value (A.run r) ≠ deck k ((I.driver : ℂ) * Complex.I) ∨ deck k ((I.driver : ℂ) * Complex.I) = value (A.run 0) := by
        intro k r hr
        by_cases h : value (A.run r) = deck k ((I.driver : ℂ) * Complex.I)
        swap; exact Or.inl h
        right
        have r1 : r ≠ 1 := by
          intro h1
          have := congrArg Complex.re h
          rw [h1, g1] at this
          simp [deck] at this
          linarith
        rcases hr.1.lt_or_eq with h0 | h0
        · exfalso
          refine (hX.1 true).2.2.2.2.2 k false ⟨r, ⟨h0, lt_of_le_of_ne hr.2 r1⟩, ?_⟩
          show A.run r = _
          rw [gpv r, h]; rfl
        · rw [← h, ← h0]
      have udr : u < I.driver := by
        refine lt_of_le_of_ne umem.1.2 fun h => ?_
        have h1 : pt ((u : ℂ) * Complex.I) ∈ pt '' ((fun t => value (B.run t)) '' Icc 0 1) :=
          htr B Bpv ▸ umem.2
        rw [Bim, h] at h1
        obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h1
        have e1 : value (A.run r) = deck 1 ((I.driver : ℂ) * Complex.I) := by
          have e0 := pinj e
          simp only [Function.comp_apply, deck] at e0 ⊢
          push_cast at e0 ⊢
          linear_combination e0
        rcases hopen 1 r hr with h2 | h2
        · exact h2 e1
        · have := congrArg Complex.im h2
          rw [a0] at this
          simp [deck] at this
          linarith [hfd.2]
      have dv : I.driver < v := by
        refine lt_of_le_of_ne vmem.1.1 fun h => ?_
        have h1 : pt ((v : ℂ) * Complex.I) ∈ pt '' ((fun t => value (A.run t)) '' Icc 0 1) := htr A gpv ▸ vmem.2
        rw [← h] at h1
        obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h1
        have e1 : value (A.run r) = deck 0 ((I.driver : ℂ) * Complex.I) := by
          have e0 : value (A.run r) = (I.driver : ℂ) * Complex.I := pinj e
          rw [e0]; simp [deck]
        rcases hopen 0 r hr with h2 | h2
        · exact h2 e1
        · have := congrArg Complex.im h2
          rw [a0] at this
          simp [deck] at this
          linarith [hfd.1]
      have finB : B.finish ∈ B.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have fa := IGBlueprint.Lib.N17_2Step.firstTime_spec umem.2
      have fb := IGBlueprint.Lib.N17_2Step.firstTime_spec finB
      have fv := IGBlueprint.Lib.N17_2Step.firstTime_spec vmem.2
      have finA : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have fw := IGBlueprint.Lib.N17_2Step.firstTime_spec finA
      have b1' : B.firstTime {B.finish} = 1 := Bs fb.1 ⟨zero_le_one, le_rfl⟩ fb.2
      have a1' : A.firstTime {A.finish} = 1 := hAf.1 fw.1 ⟨zero_le_one, le_rfl⟩ fw.2
      obtain ⟨t1, ht1⟩ : ∃ t, t = B.firstTime {pt ((u : ℂ) * Complex.I)} := ⟨_, rfl⟩
      obtain ⟨t2, ht2⟩ : ∃ t, t = A.firstTime {pt ((v : ℂ) * Complex.I)} := ⟨_, rfl⟩
      rw [← ht1] at fa
      rw [← ht2] at fv
      have r1 : B.run t1 = pt ((u : ℂ) * Complex.I) := fa.2
      have r2 : A.run t2 = pt ((v : ℂ) * Complex.I) := fv.2
      have w1 : value (B.run t1) = (u : ℂ) * Complex.I := by rw [r1]; rfl
      have w2 : value (A.run t2) = (v : ℂ) * Complex.I := by rw [r2]; rfl
      have t11 : t1 < 1 := by
        refine lt_of_le_of_ne fa.1.2 fun h => ?_
        have : (value (B.run 1)).re = I.modulus := PB.2.2.2.2.2
        rw [show (value (B.run 1)) = (u : ℂ) * Complex.I by rw [← h]; exact w1] at this
        simp at this
        linarith
      have t21 : t2 < 1 := by
        refine lt_of_le_of_ne fv.1.2 fun h => ?_
        have : (value (A.run 1)).re = I.modulus := g1
        rw [show (value (A.run 1)) = (v : ℂ) * Complex.I by rw [← h]; exact w2] at this
        simp at this
        linarith
      have p10 : value (B.run 0) = ((I.force - fullTurn : ℝ) : ℂ) * Complex.I := by
        rw [show B.run 0 = B.start from rfl, Bst, a0]
        show deck (-1) ((I.force : ℂ) * Complex.I) = _
        simp only [deck]; push_cast; ring
      obtain ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, z0, bc0, o1, c1, b1, bim, cim, hsub, hbel⟩ :=
        bentk (fun t => value (B.run t)) (fun t => value (X.run t)) (fun t => value (A.run t))
          t1 t2 u v PB PX PA l1 l2 ⟨fa.1.1, t11⟩ ⟨fv.1.1, t21⟩ w1 w2
          (by simp [p10]; linarith [umem.1.1]) (by simp [x0]; exact udr) (by simp [x0]; exact dv)
          (by simp [a0]; exact vmem.1.2)
          (by
            intro s hs y hy h
            simp [x0] at hy
            have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨fa.1.1.trans hs.1.le, hs.2⟩
            have ymem : y ∈ {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
              refine ⟨⟨umem.1.1.trans hy.1, hy.2⟩, ⟨s, hsI, ?_⟩⟩
              rw [Bpv s]; exact congrArg pt h
            have yu : y ≤ u := by
              rw [hus]; exact le_csSup ⟨I.driver, fun y hy => hy.1.2⟩ ymem
            have e : B.run s = B.run t1 := by
              rw [r1, Bpv s, le_antisymm hy.1 yu]; exact congrArg pt h
            exact hs.1.ne' (Bs hsI fa.1 e))
          (by
            intro s hs y hy h
            simp [x0] at hy
            have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨fv.1.1.trans hs.1.le, hs.2⟩
            have ymem : y ∈ {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
              refine ⟨⟨hy.1, hy.2.trans vmem.1.2⟩, ⟨s, hsI, ?_⟩⟩
              rw [gpv s]; exact congrArg pt h
            have vy : v ≤ y := by
              rw [hvs]; exact csInf_le ⟨I.driver, fun y hy => hy.1.1⟩ ymem
            have e : A.run s = A.run t2 := by
              rw [r2, gpv s, le_antisymm vy hy.2]; exact congrArg pt h
            exact hs.1.ne' (hAf.1 hsI fv.1 e))
      rw [show (value (X.run 0)).im = I.driver by rw [x0]; simp] at bim cim
      have e1 : B.between (pt ((u : ℂ) * Complex.I)) B.finish = B.part t1 1 := by
        show B.part (B.firstTime _) (B.firstTime _) = _
        rw [b1', ← ht1]
      have e2 : A.between (pt ((v : ℂ) * Complex.I)) A.finish = A.part t2 1 := by
        show A.part (A.firstTime _) (A.firstTime _) = _
        rw [a1', ← ht2]
      have j1 : ((linePiece I.driver u).map (atInfinity (fun z => z * Complex.I))).finish =
          (B.part t1 1).start := by
        rw [Piece.seg_finish, ← e1]
        exact (Piece.betw_spec B umem.2 finB).2.symm
      have j2 : ((linePiece I.driver v).map (atInfinity (fun z => z * Complex.I))).finish =
          (A.part t2 1).start := by
        rw [Piece.seg_finish, ← e2]
        exact (Piece.betw_spec A vmem.2 finA).2.symm
      have parttr : ∀ (Y : Curve), (∀ t, Y.run t = pt (value (Y.run t))) → ∀ r ∈ Icc (0 : ℝ) 1,
          (Y.part r 1).trace = pt '' ((fun s => value (Y.run (r + (1 - r) * s))) '' Icc 0 1) := by
        intro Y h r hr
        rw [IGBlueprint.Lib.N15_1.trace_part Y hr.1 hr.2 le_rfl, ← segment_eq_Icc hr.2, ← hshift,
          image_image, image_image]
        exact image_congr fun s _ => h _
      have c1e : c 1 = b 1 + (fullTurn : ℂ) * Complex.I := by
        rw [c1, b1]
        show value (A.run 1) = value (B.run 1) + _
        rw [show B.run 1 = B.finish from rfl, Bfin]
        show _ = deck (-1) (value (A.run 1)) + _
        simp only [deck]; push_cast; ring
      refine ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, z0, bc0, o1, c1e, ⟨-1, ?_⟩, ?_, ?_, ?_, hbel⟩
      · rw [b1]
        show value (B.run 1) = _
        rw [show B.run 1 = B.finish from rfl, Bfin]; rfl
      · have ep : (I.pieces A (!true)).1 = ((linePiece I.driver u).map (atInfinity (fun z => z * Complex.I))).join
            (B.between (pt ((u : ℂ) * Complex.I)) B.finish) := by rw [hu, hB]; rfl
        rw [ep, e1, IGBlueprint.Lib.N42_1JoinGeometry.trace_join j1, hsegtr, parttr B Bpv t1 fa.1, bim,
          image_union]
      · have ep : (I.pieces A (!true)).2 = ((linePiece I.driver v).map (atInfinity (fun z => z * Complex.I))).join
            (A.between (pt ((v : ℂ) * Complex.I)) A.finish) := by rw [hv]; rfl
        rw [ep, e2, IGBlueprint.Lib.N42_1JoinGeometry.trace_join j2, hsegtr, parttr A gpv t2 fv.1, cim,
          image_union]
      · intro z hz
        have h := hsub hz
        refine ⟨?_, ?_⟩
        · show z ∈ IGBlueprint.Lib.N29_1.upSet (deck (-1) ∘ (I.extendedLine A).pos)
          rw [hext, hdeck, ← (hsides _ _ Brg).1]; exact h.1
        · show z ∈ IGBlueprint.Lib.N29_1.downSet (I.extendedLine A).pos
          rw [hext]; exact h.2
  -- The chamber between two pieces which reaches the outer edge between their ends.
  have core : ∀ (b c : ℝ → ℂ) (y' : ℝ),
      ContinuousOn b (Icc 0 1) → InjOn b (Icc 0 1) → ContinuousOn c (Icc 0 1) → InjOn c (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (b t).re ∈ Icc 0 I.modulus) → (∀ t ∈ Icc (0 : ℝ) 1, (c t).re ∈ Icc 0 I.modulus) →
      (∀ t ∈ Ico (0 : ℝ) 1, (b t).re < I.modulus) → (∀ t ∈ Ico (0 : ℝ) 1, (c t).re < I.modulus) →
      (b 0).re = 0 → b 0 = c 0 → (b 1).re = I.modulus → (c 1).re = I.modulus →
      (b 1).im < y' → y' < (c 1).im → IGBlueprint.Lib.N29_5Fin.Below (E b) (E c) →
      ∃ K : Set ℂ, ∃ σ ∈ Icc (0 : ℝ) 1, b σ ∈ c '' Icc 0 1 ∧
        (∃ z ∈ I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1),
          K = connectedComponentIn (I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1)) z) ∧
        (∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I), w ∈ K) ∧
        K ⊆ IGBlueprint.Lib.N29_1.upSet (E b) ∩ IGBlueprint.Lib.N29_1.downSet (E c) ∧
        ∃ f, StripChart f (pt '' K) (pt (b σ)) (pt (b 1)) := by
    -- A piece of an injective path is an arc.
    have harcp : ∀ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) → InjOn g (Icc 0 1) → ∀ a b : ℝ,
        a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≠ b → ∃ w, InteractingSLE.Foundations.ThetaCurve.IsArcFrom w (g a) (g b) ∧
          InteractingSLE.Foundations.ThetaCurve.arc w = g '' uIcc a b := by
      intro g hc hi a b ha hb hab
      have hm : ∀ x ∈ Icc (0 : ℝ) 1, a + x * (b - a) ∈ uIcc a b := fun x hx => by
        rw [← segment_eq_uIcc]
        exact ⟨1 - x, x, by linarith [hx.2], hx.1, by ring, by simp only [smul_eq_mul]; ring⟩
      have hs : uIcc a b ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ha hb
      refine ⟨fun x => g (a + x * (b - a)), ⟨hc.comp (by fun_prop) fun x hx => hs (hm x hx),
        fun x hx y hy e => ?_, by simp, by simp⟩, ?_⟩
      · have h1 := hi (hs (hm x hx)) (hs (hm y hy)) e
        have h2 : (x - y) * (b - a) = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h3 | h3
        · linarith
        · exact absurd (by linarith) hab
      · ext z
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨_, hm x hx, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          rw [← segment_eq_uIcc] at hr
          obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hr
          refine ⟨q, ⟨hq, by linarith⟩, ?_⟩
          show g _ = g _
          congr 1
          simp only [smul_eq_mul]
          rw [show p = 1 - q by linarith]; ring
    -- A point whose vertical half-line misses a Jordan curve is outside it.
    have hvert : ∀ (J : Set ℂ) (w : ℂ),
        (∀ r : ℝ, 0 ≤ r → w + ((1 * r : ℝ) : ℂ) * Complex.I ∉ J) → w ∈ InteractingSLE.WangWu.jordanOut J := by
      intro J w h
      have h1 := InteractingSLE.Foundations.ThetaCurve.subset_jordanOut_of_not_isBounded (J := J)
        (S := (fun r : ℝ => w + ((1 * r : ℝ) : ℂ) * Complex.I) '' Ici 0)
        (isPreconnected_Ici.image _ (by fun_prop)) (by rintro _ ⟨r, hr, rfl⟩; exact h r hr) ?_
      · exact h1 ⟨0, self_mem_Ici, by simp⟩
      · intro hb
        obtain ⟨M, hM⟩ := hb.exists_norm_le
        have h0 : 0 ≤ M := (norm_nonneg _).trans (hM w ⟨(0 : ℝ), self_mem_Ici, by simp⟩)
        have h2 := hM _ ⟨M + ‖w‖ + 1, show (0 : ℝ) ≤ _ by positivity, rfl⟩
        have h3 : ‖((1 * (M + ‖w‖ + 1) : ℝ) : ℂ) * Complex.I‖ = M + ‖w‖ + 1 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, one_mul,
            abs_of_pos (by positivity)]
        have h4 := norm_sub_le (w + ((1 * (M + ‖w‖ + 1) : ℝ) : ℂ) * Complex.I) w
        dsimp only at h2
        rw [add_sub_cancel_left, h3] at h4
        linarith
    -- Two arcs which meet only at a common end form an arc.
    have hglue : ∀ (a b : ℝ → ℂ) (P Q R : ℂ), InteractingSLE.Foundations.ThetaCurve.IsArcFrom a P Q →
        InteractingSLE.Foundations.ThetaCurve.IsArcFrom b Q R →
        InteractingSLE.Foundations.ThetaCurve.arc a ∩ InteractingSLE.Foundations.ThetaCurve.arc b ⊆ {Q} →
        ∃ c, InteractingSLE.Foundations.ThetaCurve.IsArcFrom c P R ∧
          InteractingSLE.Foundations.ThetaCurve.arc c =
            InteractingSLE.Foundations.ThetaCurve.arc a ∪ InteractingSLE.Foundations.ThetaCurve.arc b := by
      intro a b P Q R ha hb h
      obtain ⟨a1, a2, a3, a4⟩ := ha
      obtain ⟨b1, b2, b3, b4⟩ := hb
      let c : ℝ → ℂ := fun t => if t ≤ 1 / 2 then a (2 * t) else b (2 * t - 1)
      have hl : ∀ t : ℝ, t ≤ 1 / 2 → c t = a (2 * t) := fun t ht => ite_eq_left ht
      have hr : ∀ t : ℝ, 1 / 2 ≤ t → c t = b (2 * t - 1) := fun t ht => by
        rcases ht.eq_or_lt with rfl | ht
        · rw [hl _ le_rfl]; norm_num [a4, b3]
        · exact ite_eq_right (not_le.2 ht)
      have ml : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) → 2 * t ∈ Icc (0 : ℝ) 1 := fun ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have mr : ∀ {t : ℝ}, t ∈ Icc (1 / 2 : ℝ) 1 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hU : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
        (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      have key : ∀ p ∈ Icc (0 : ℝ) (1 / 2), ∀ q ∈ Icc (1 / 2 : ℝ) 1, c p = c q → p = q := by
        intro p hp q hq he
        rw [hl p hp.2, hr q hq.1] at he
        have h1 : a (2 * p) = Q := h ⟨⟨_, ml hp, rfl⟩, ⟨_, mr hq, he.symm⟩⟩
        have h2 := a2 (ml hp) ⟨zero_le_one, le_rfl⟩ (h1.trans a4.symm)
        have h3 := b2 (mr hq) ⟨le_rfl, zero_le_one⟩ (he.symm.trans (h1.trans b3.symm))
        linarith
      refine ⟨c, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hU]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact (a1.comp (by fun_prop) fun t ht => ml ht).congr fun t ht => hl t ht.2
        · exact (b1.comp (by fun_prop) fun t ht => mr ht).congr fun t ht => hr t ht.1
      · intro p hp q hq he
        rw [hU] at hp hq
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · rw [hl p hp.2, hl q hq.2] at he
          have := a2 (ml hp) (ml hq) he; linarith
        · exact key p hp q hq he
        · exact (key q hq p hp he.symm).symm
        · rw [hr p hp.1, hr q hq.1] at he
          have := b2 (mr hp) (mr hq) he; linarith
      · rw [hl 0 (by norm_num), mul_zero, a3]
      · rw [hr 1 (by norm_num)]; norm_num [b4]
      · have e : InteractingSLE.Foundations.ThetaCurve.arc c = c '' Icc 0 (1 / 2) ∪ c '' Icc (1 / 2) 1 := by
          show c '' Icc 0 1 = _
          rw [hU, image_union]
        rw [e]
        congr 1
        · ext w; constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨_, ml ht, (hl t ht.2).symm⟩
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
              rw [hl _ (by linarith [ht.2])]; congr 1; ring⟩
        · ext w; constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨_, mr ht, (hr t ht.1).symm⟩
          · rintro ⟨t, ht, rfl⟩
            exact ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
              rw [hr _ (by linarith [ht.1])]; congr 1; ring⟩
    intro b c y' hbC hbI hcC hcI hbre hcre hblt hclt hb0 hbc0 hb1 hc1 hy1 hy2 hbelow
    have hc0 : (c 0).re = 0 := by rw [← hbc0]; exact hb0
    have hEb := hproper b hbC hbI hbre hb0 hb1
    have hEc := hproper c hcC hcI hcre hc0 hc1
    have eE : ∀ (d : ℝ → ℂ) (u : ℝ), u ∈ Icc (0 : ℝ) 1 → E d u = d u := fun d u h => by
      rw [hE, if_neg (not_lt.2 h.1), if_pos h.2]
    have hEm : ∀ d : ℝ → ℂ, (d 0).re = 0 → ∀ u : ℝ, u < 0 → (E d u).re = u := fun d h u hu => by
      rw [hE, if_pos hu, Complex.add_re, h, Complex.ofReal_re, zero_add]
    have hbm : ∀ s ∈ Icc (0 : ℝ) 1, (b s).re = I.modulus → s = 1 := fun s hs h => by
      by_contra hn; exact (hblt s ⟨hs.1, lt_of_le_of_ne hs.2 hn⟩).ne h
    have hcm : ∀ s ∈ Icc (0 : ℝ) 1, (c s).re = I.modulus → s = 1 := fun s hs h => by
      by_contra hn; exact (hclt s ⟨hs.1, lt_of_le_of_ne hs.2 hn⟩).ne h
    -- Contacts of the two pieces come in the same order on both.
    have hord : ∀ s t s' t' : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
        t' ∈ Icc (0 : ℝ) 1 → b s = c t → b s' = c t' → s < s' → t < t' := by
      intro s t s' t' hs ht hs' ht' h1 h2 hss
      have h1' : E b s = E c t := by rw [eE b s hs, eE c t ht, h1]
      have h2' : E b s' = E c t' := by rw [eE b s' hs', eE c t' ht', h2]
      obtain ⟨a1, ha1, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt s
      obtain ⟨a2, ha2, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt s'
      obtain ⟨a3, ha3, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt t
      obtain ⟨a4, ha4, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt t'
      have hI : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 → a ∈ Icc (0 : ℝ) 1 := fun ha => ⟨ha.1.le, ha.2.le⟩
      refine IGBlueprint.Lib.N29_5Fin.lt_strictMono ha3 ha4
        (IGBlueprint.Lib.N29_5Fin.contact_lt hEb hEc hbelow (hI ha1) (hI ha3) (hI ha2) (hI ha4) ?_ ?_ ?_)
      · rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid ha1, IGBlueprint.Lib.N29_5Fin.lineArc_mid ha3, h1']
      · rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid ha2, IGBlueprint.Lib.N29_5Fin.lineArc_mid ha4, h2']
      · by_contra hn
        exact absurd hss (not_lt.2 (IGBlueprint.Lib.N29_5Fin.lt_strictMono.monotoneOn ha2 ha1 (not_lt.1 hn)))
    -- The last point of the lower piece on the upper one.
    have hScl : IsClosed (Icc (0 : ℝ) 1 ∩ b ⁻¹' (c '' Icc 0 1)) :=
      hbC.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn hcC).isClosed
    obtain ⟨σ, ⟨hσI, hσC⟩, hσmax⟩ := (isCompact_Icc.of_isClosed_subset hScl inter_subset_left).exists_isGreatest
      ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, hbc0.symm⟩
    obtain ⟨τ, hτI, hστ⟩ := hσC
    have hmax : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, b s = c t → s ≤ σ :=
      fun s hs t ht e => hσmax ⟨hs, t, ht, e.symm⟩
    have hne1 : ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ b 1 := by
      intro t ht e
      rcases eq_or_lt_of_le ht.2 with h | h
      · subst h; have := congrArg Complex.im e; linarith
      · have := hclt t ⟨ht.1, h⟩; rw [e, hb1] at this; exact lt_irrefl _ this
    have hσ1 : σ < 1 := lt_of_le_of_ne hσI.2 fun h => hne1 τ hτI (by rw [hστ, h])
    have hτ1 : τ < 1 := lt_of_le_of_ne hτI.2 fun h => by
      have := hblt σ ⟨hσI.1, hσ1⟩
      rw [← hστ, h, hc1] at this; exact lt_irrefl _ this
    -- The Jordan curve made of the two last pieces and the segment of the edge between their ends.
    have hseg : ∀ z ∈ segment ℝ (c 1) (b 1), z.re = I.modulus := by
      rintro _ ⟨α, β, -, -, hαβ, rfl⟩
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hc1, hb1]
      rw [← add_mul, hαβ, one_mul]
    obtain ⟨w1, hw1, hw1a⟩ := harcp b hbC hbI σ 1 hσI ⟨zero_le_one, le_rfl⟩ hσ1.ne
    obtain ⟨w2, hw2, hw2a⟩ := harcp c hcC hcI τ 1 hτI ⟨zero_le_one, le_rfl⟩ hτ1.ne
    rw [uIcc_of_le hσI.2] at hw1a
    rw [uIcc_of_le hτI.2] at hw2a
    let l : ℝ → ℂ := AffineMap.lineMap (c 1) (b 1)
    have hw3 : InteractingSLE.Foundations.ThetaCurve.IsArcFrom l (c 1) (b 1) :=
      ⟨AffineMap.lineMap_continuous.continuousOn,
        (AffineMap.lineMap_injective ℝ (hne1 1 ⟨zero_le_one, le_rfl⟩)).injOn,
        AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _⟩
    have hw3a : InteractingSLE.Foundations.ThetaCurve.arc l = segment ℝ (c 1) (b 1) :=
      (segment_eq_image_lineMap ℝ (c 1) (b 1)).symm
    obtain ⟨v, hv, hva⟩ := hglue _ _ _ _ _ hw2 hw3 (by
      rintro z ⟨hz1, hz2⟩
      rw [hw2a] at hz1
      rw [hw3a] at hz2
      obtain ⟨t, ht, rfl⟩ := hz1
      rw [hcm t ⟨hτI.1.trans ht.1, ht.2⟩ (hseg _ hz2)]
      exact mem_singleton _)
    rw [hστ] at hv
    rw [hw3a, hw2a] at hva
    have hJ := InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union hw1 hv (by
      rintro z ⟨hz1, hz2⟩
      rw [hw1a] at hz1
      rw [hva] at hz2
      obtain ⟨s, hs, rfl⟩ := hz1
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hσI.1.trans hs.1, hs.2⟩
      rcases hz2 with ⟨t, ht, e⟩ | hz2
      · rw [le_antisymm (hmax s hs' t ⟨hτI.1.trans ht.1, ht.2⟩ e.symm) hs.1]
        exact Or.inl rfl
      · rw [hbm s hs' (hseg _ hz2)]
        exact Or.inr rfl)
    rw [hw1a, hva] at hJ
    obtain ⟨Γ, hΓ⟩ : ∃ Γ : Set ℂ, Γ = b '' Icc σ 1 ∪ (c '' Icc τ 1 ∪ segment ℝ (c 1) (b 1)) := ⟨_, rfl⟩
    rw [← hΓ] at hJ
    have hΓm : ∀ z ∈ Γ, (∃ s ∈ Icc σ 1, b s = z) ∨ (∃ t ∈ Icc τ 1, c t = z) ∨ z.re = I.modulus := by
      intro z hz
      rw [hΓ] at hz
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inl hz)
      · exact Or.inr (Or.inr (hseg _ hz))
    have hΓs : ∀ z ∈ Γ, z.re ∈ Icc 0 I.modulus := by
      intro z hz
      rcases hΓm z hz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | h
      · exact hbre s ⟨hσI.1.trans hs.1, hs.2⟩
      · exact hcre t ⟨hτI.1.trans ht.1, ht.2⟩
      · rw [h]; exact ⟨hm.le, le_rfl⟩
    -- The inside of the curve lies in the open strip.
    have hvo : ∀ x : ℂ, x.re ∉ Icc 0 I.modulus → x ∉ InteractingSLE.WangWu.jordanIn Γ := by
      intro x hx hxJ
      refine Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut Γ) hxJ
        (hvert Γ x fun r _ hr => hx ?_)
      have := hΓs _ hr
      simpa using this
    have hJs : InteractingSLE.WangWu.jordanIn Γ ⊆ I.openStrip := by
      intro x hx
      obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 (InteractingSLE.WangWu.isOpen_jordanIn hJ) x hx
      have h1 : ∀ x' ∈ Metric.ball x ε, x'.re ∈ Icc 0 I.modulus :=
        fun x' hx' => not_not.1 fun hn => hvo x' hn (hεJ hx')
      have hl := h1 (x - ((ε / 2 : ℝ) : ℂ)) (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]; linarith)
      have hr := h1 (x + ((ε / 2 : ℝ) : ℂ)) (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]; linarith)
      rw [Complex.sub_re, Complex.ofReal_re] at hl
      rw [Complex.add_re, Complex.ofReal_re] at hr
      show x.re ∈ Ioo 0 I.modulus
      exact ⟨by linarith [hl.1], by linarith [hr.2]⟩
    -- The earlier parts of the two pieces lie outside the curve.
    have hcon : ∀ T : Set ℂ, IsPreconnected T → Disjoint T Γ → ∀ x ∈ T, ∀ x' ∈ T,
        x'.re ∉ Icc 0 I.modulus → x ∉ InteractingSLE.WangWu.jordanIn Γ :=
      fun T hT hd x hx x' hx' hre hxJ =>
        hvo x' hre (InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ hT hd ⟨x, hx, hxJ⟩ hx')
    have hJB : ∀ s ∈ Icc (0 : ℝ) 1, b s ∉ InteractingSLE.WangWu.jordanIn Γ := by
      intro s hs hsJ
      rcases lt_or_ge s σ with h | h
      · refine hcon (E b '' Icc (-1) s) (isPreconnected_Icc.image _ hEb.cont.continuousOn) ?_ (b s)
          ⟨s, ⟨by linarith [hs.1], le_rfl⟩, eE b s hs⟩ (E b (-1)) ⟨-1, ⟨le_rfl, by linarith [hs.1]⟩, rfl⟩
          (by rw [hEm b hb0 (-1) (by norm_num)]; exact fun h' => by linarith [h'.1]) hsJ
        refine Set.disjoint_left.2 ?_
        rintro z ⟨u, hu, rfl⟩ hzΓ
        rcases lt_or_ge u 0 with hu0 | hu0
        · have := (hΓs _ hzΓ).1
          rw [hEm b hb0 u hu0] at this; linarith
        · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu.2.trans hs.2⟩
          rw [eE b u hu'] at hzΓ
          rcases hΓm _ hzΓ with ⟨s', hs', e⟩ | ⟨t', ht', e⟩ | e
          · have := hbI ⟨hσI.1.trans hs'.1, hs'.2⟩ hu' e
            linarith [hs'.1, hu.2]
          · have := hord u t' σ τ hu' ⟨hτI.1.trans ht'.1, ht'.2⟩ hσI hτI e.symm hστ.symm (by linarith [hu.2])
            linarith [ht'.1]
          · exact (hblt u ⟨hu0, by linarith [hu.2]⟩).ne e
      · exact hsJ.1 (by rw [hΓ]; exact Or.inl ⟨s, ⟨h, hs.2⟩, rfl⟩)
    have hJC : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ InteractingSLE.WangWu.jordanIn Γ := by
      intro t ht htJ
      rcases lt_or_ge t τ with h | h
      · refine hcon (E c '' Icc (-1) t) (isPreconnected_Icc.image _ hEc.cont.continuousOn) ?_ (c t)
          ⟨t, ⟨by linarith [ht.1], le_rfl⟩, eE c t ht⟩ (E c (-1)) ⟨-1, ⟨le_rfl, by linarith [ht.1]⟩, rfl⟩
          (by rw [hEm c hc0 (-1) (by norm_num)]; exact fun h' => by linarith [h'.1]) htJ
        refine Set.disjoint_left.2 ?_
        rintro z ⟨u, hu, rfl⟩ hzΓ
        rcases lt_or_ge u 0 with hu0 | hu0
        · have := (hΓs _ hzΓ).1
          rw [hEm c hc0 u hu0] at this; linarith
        · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu.2.trans ht.2⟩
          rw [eE c u hu'] at hzΓ
          rcases hΓm _ hzΓ with ⟨s', hs', e⟩ | ⟨t', ht', e⟩ | e
          · have hs'I : s' ∈ Icc (0 : ℝ) 1 := ⟨hσI.1.trans hs'.1, hs'.2⟩
            have h2 : s' = σ := le_antisymm (hmax s' hs'I u hu' e) hs'.1
            rw [h2, ← hστ] at e
            have := hcI hτI hu' e
            linarith [hu.2]
          · have := hcI ⟨hτI.1.trans ht'.1, ht'.2⟩ hu' e
            linarith [ht'.1, hu.2]
          · exact (hclt u ⟨hu0, by linarith [hu.2]⟩).ne e
      · exact htJ.1 (by rw [hΓ]; exact Or.inr (Or.inl ⟨t, ⟨h, ht.2⟩, rfl⟩))
    have hJsub : InteractingSLE.WangWu.jordanIn Γ ⊆ I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1) := by
      intro x hx
      refine ⟨hJs hx, ?_⟩
      rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact hJB s hs hx
      · exact hJC t ht hx
    -- The point of the edge, and a small disc about it off both lines.
    obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (I.modulus : ℂ) + y' * Complex.I := ⟨_, rfl⟩
    have hpre : p.re = I.modulus := by rw [hp]; simp
    have hpim : p.im = y' := by rw [hp]; simp
    have hpΓ : p ∈ Γ := by
      have hd : 0 < (c 1).im - (b 1).im := by linarith
      obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (y' - (b 1).im) / ((c 1).im - (b 1).im) := ⟨_, rfl⟩
      have hα0 : 0 ≤ α := by rw [hα]; exact div_nonneg (by linarith) hd.le
      have hα1 : α ≤ 1 := by rw [hα, div_le_one hd]; linarith
      have hαe : α * ((c 1).im - (b 1).im) = y' - (b 1).im := by rw [hα]; exact div_mul_cancel₀ _ hd.ne'
      rw [hΓ]
      refine Or.inr (Or.inr ⟨α, 1 - α, hα0, by linarith, by ring, ?_⟩)
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hc1, hb1, hpre]; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hpim]; linear_combination hαe
    have hpnot : ∀ d : ℝ → ℂ, (d 0).re = 0 → (∀ t ∈ Ico (0 : ℝ) 1, (d t).re < I.modulus) → (d 1).im ≠ y' →
        p ∉ range (E d) := by
      rintro d h0 hlt hne ⟨u, hu⟩
      rcases lt_or_ge u 0 with h | h
      · have := congrArg Complex.re hu
        rw [hEm d h0 u h, hpre] at this; linarith
      rcases lt_or_ge u 1 with h' | h'
      · have := congrArg Complex.re hu
        rw [eE d u ⟨h, h'.le⟩, hpre] at this
        exact (hlt u ⟨h, h'⟩).ne this
      · have := congrArg Complex.im hu
        rw [hE, if_neg (not_lt.2 h)] at this
        split_ifs at this with h2
        · rw [show u = 1 by linarith] at this; exact hne (this.trans hpim)
        · rw [Complex.add_im, Complex.ofReal_im, add_zero] at this; exact hne (this.trans hpim)
    have hclr : ∀ d : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine (E d) → IsClosed (range (E d)) := by
      intro d hd
      obtain ⟨hU, hD, -, hcov, -⟩ := hd.sides
      rw [← isOpen_compl_iff, ← hcov]; exact hU.union hD
    obtain ⟨r1, hr1, hb'⟩ := Metric.isOpen_iff.1 (hclr b hEb).isOpen_compl p (hpnot b hb0 hblt hy1.ne)
    obtain ⟨r2, hr2, hc'⟩ := Metric.isOpen_iff.1 (hclr c hEc).isOpen_compl p (hpnot c hc0 hclt hy2.ne')
    obtain ⟨r, hr0, hrb, hrc, hrm⟩ : ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ (range (E b))ᶜ ∧
        Metric.ball p r ⊆ (range (E c))ᶜ ∧ r ≤ I.modulus :=
      ⟨min (min r1 r2) I.modulus, lt_min (lt_min hr1 hr2) hm,
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hb',
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hc', min_le_right _ _⟩
    obtain ⟨ρ, hρ0, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < r := ⟨r / 2, by positivity, by linarith⟩
    -- The left half of the disc lies inside the curve.
    have hLJ : Metric.ball p r ∩ {z : ℂ | z.re < I.modulus} ⊆ InteractingSLE.WangWu.jordanIn Γ := by
      obtain ⟨z, hzb, hzJ⟩ := mem_closure_iff.1 (InteractingSLE.WangWu.mem_closure_jordanIn hJ hpΓ)
        (Metric.ball p r) Metric.isOpen_ball (Metric.mem_ball_self hr0)
      refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ
        ((convex_ball p r).inter (convex_halfSpace_re_lt I.modulus)).isPreconnected
        (Set.disjoint_left.2 fun w hw hwΓ => ?_) ⟨z, ⟨hzb, (show z.re ∈ Ioo 0 I.modulus from hJs hzJ).2⟩, hzJ⟩
      rcases hΓm w hwΓ with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | e
      · exact hrb hw.1 ⟨s, eE b s ⟨hσI.1.trans hs.1, hs.2⟩⟩
      · exact hrc hw.1 ⟨t, eE c t ⟨hτI.1.trans ht.1, ht.2⟩⟩
      · exact (show w.re < I.modulus from hw.2).ne e
    have hz0b : p - (ρ : ℂ) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0]; exact hρr
    have hqb : p + (ρ : ℂ) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0]; exact hρr
    have hz0J : p - (ρ : ℂ) ∈ InteractingSLE.WangWu.jordanIn Γ := hLJ ⟨hz0b, by
      show (p - (ρ : ℂ)).re < I.modulus
      rw [Complex.sub_re, Complex.ofReal_re, hpre]; linarith⟩
    have hz0S := hJsub hz0J
    -- The chamber is the inside of the curve.
    obtain ⟨K, hK⟩ : ∃ K : Set ℂ,
        K = connectedComponentIn (I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1)) (p - (ρ : ℂ)) := ⟨_, rfl⟩
    have hKsub : K ⊆ I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1) := by
      rw [hK]; exact connectedComponentIn_subset _ _
    have hz0K : p - (ρ : ℂ) ∈ K := by rw [hK]; exact mem_connectedComponentIn hz0S
    have hKP : IsPreconnected K := by rw [hK]; exact isPreconnected_connectedComponentIn
    have hJK : InteractingSLE.WangWu.jordanIn Γ ⊆ K := by
      rw [hK]; exact (InteractingSLE.WangWu.isPreconnected_jordanIn hJ).subset_connectedComponentIn hz0J hJsub
    have hKJ : K ⊆ InteractingSLE.WangWu.jordanIn Γ := by
      refine hKP.subset_left_of_subset_union (InteractingSLE.WangWu.isOpen_jordanIn hJ)
        isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) (fun w hw => ?_)
        ⟨_, hz0K, hz0J⟩
      by_cases hc : w ∈ closure (InteractingSLE.WangWu.jordanIn Γ)
      · rw [InteractingSLE.WangWu.closure_jordanIn hJ] at hc
        rcases hc with hc | hc
        · exact Or.inl hc
        · exfalso
          have hwS := hKsub hw
          rcases hΓm w hc with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | e
          · exact hwS.2 (Or.inl ⟨s, ⟨hσI.1.trans hs.1, hs.2⟩, rfl⟩)
          · exact hwS.2 (Or.inr ⟨t, ⟨hτI.1.trans ht.1, ht.2⟩, rfl⟩)
          · exact (show w.re ∈ Ioo 0 I.modulus from hwS.1).2.ne e
      · exact Or.inr hc
    -- Sides of the chamber.
    have hstr : ∀ d : ℝ → ℂ, (d 0).re = 0 → (d 1).re = I.modulus → ∀ w ∈ I.openStrip, w ∈ range (E d) →
        w ∈ d '' Icc 0 1 := by
      rintro d h0 h1 w hw ⟨u, rfl⟩
      have hw' : (E d u).re ∈ Ioo 0 I.modulus := hw
      rcases lt_or_ge u 0 with h | h
      · rw [hEm d h0 u h] at hw'; linarith [hw'.1]
      rcases le_or_gt u 1 with h' | h'
      · exact ⟨u, ⟨h, h'⟩, (eE d u ⟨h, h'⟩).symm⟩
      · exfalso
        rw [hE, if_neg (not_lt.2 h), if_neg (not_le.2 h'), Complex.add_re, Complex.ofReal_re, h1] at hw'
        linarith [hw'.2]
    have hKb : Disjoint K (range (E b)) := Set.disjoint_left.2 fun w hw hr =>
      (hKsub hw).2 (Or.inl (hstr b hb0 hb1 w (hKsub hw).1 hr))
    have hKc : Disjoint K (range (E c)) := Set.disjoint_left.2 fun w hw hr =>
      (hKsub hw).2 (Or.inr (hstr c hc0 hc1 w (hKsub hw).1 hr))
    have hfar : ∀ d : ℝ → ℂ, (d 0).re = 0 → (∀ t ∈ Icc (0 : ℝ) 1, (d t).re ∈ Icc 0 I.modulus) →
        ∀ w : ℂ, I.modulus < w.re → w ∈ range (E d) → w.im = (d 1).im := by
      rintro d h0 hd w hw ⟨u, rfl⟩
      rcases lt_or_ge u 0 with h | h
      · rw [hEm d h0 u h] at hw; linarith
      rcases le_or_gt u 1 with h' | h'
      · rw [eE d u ⟨h, h'⟩] at hw; linarith [(hd u ⟨h, h'⟩).2]
      · rw [hE, if_neg (not_lt.2 h), if_neg (not_le.2 h'), Complex.add_im, Complex.ofReal_im, add_zero]
    have hqup : p + (ρ : ℂ) ∈ IGBlueprint.Lib.N29_1.upSet (E b) := hEb.mem_upSet_of_ray fun t ht hr => by
      have h1 := hfar b hb0 hbre _ (by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hpre]; linarith) hr
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, hpim] at h1
      linarith
    have hqdn : p + (ρ : ℂ) ∈ IGBlueprint.Lib.N29_1.downSet (E c) := hEc.mem_downSet_of_ray fun t ht hr => by
      have h1 := hfar c hc0 hcre _ (by
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hpre]; linarith) hr
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, hpim] at h1
      linarith
    have hballP : IsPreconnected (Metric.ball p r) := (convex_ball p r).isPreconnected
    have hz0up : p - (ρ : ℂ) ∈ IGBlueprint.Lib.N29_1.upSet (E b) :=
      (hside _ hEb _ hballP (Set.disjoint_left.2 fun x hx => hrb hx) _ hqb).1 hqup hz0b
    have hz0dn : p - (ρ : ℂ) ∈ IGBlueprint.Lib.N29_1.downSet (E c) :=
      (hside _ hEc _ hballP (Set.disjoint_left.2 fun x hx => hrc hx) _ hqb).2 hqdn hz0b
    refine ⟨K, σ, hσI, ⟨τ, hτI, hστ⟩, ⟨p - (ρ : ℂ), hz0S, hK⟩, ?_,
      fun w hw => ⟨(hside _ hEb K hKP hKb _ hz0K).1 hz0up hw, (hside _ hEc K hKP hKc _ hz0K).2 hz0dn hw⟩, ?_⟩
    · rw [← hp]
      filter_upwards [inter_mem_nhdsWithin I.openStrip (Metric.ball_mem_nhds p hr0)] with w hw
      exact hJK (hLJ ⟨hw.2, (show w.re ∈ Ioo 0 I.modulus from hw.1).2⟩)
    · have hz0Γ : p - (ρ : ℂ) ∈ Γᶜ := hz0J.1
      have hbd : Bornology.IsBounded (connectedComponentIn Γᶜ (p - (ρ : ℂ))) := hz0J.2
      have hcc : connectedComponentIn Γᶜ (p - (ρ : ℂ)) = K := by
        rw [InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJ hz0Γ hbd]
        exact (Subset.antisymm hKJ hJK).symm
      have hbσΓ : b σ ∈ Γ := by rw [hΓ]; exact Or.inl ⟨σ, ⟨le_rfl, hσI.2⟩, rfl⟩
      have hb1Γ : b 1 ∈ Γ := by rw [hΓ]; exact Or.inl ⟨1, ⟨hσI.2, le_rfl⟩, rfl⟩
      obtain ⟨f, hf, -⟩ := IGBlueprint.Lib.N4_5.exists_stripChart hJ hz0Γ hbd hbσΓ hb1Γ
        fun e => hσ1.ne (hbI hσI ⟨zero_le_one, le_rfl⟩ e)
      rw [hcc] at hf
      exact ⟨f, hf⟩
  obtain ⟨b, c, hbC, hbI, hcC, hcI, hbre, hcre, hblt, hclt, hb0, hbc0, hb1, hc1, ⟨k, hbk⟩, hBtr, hCtr,
    hgap, hbelow⟩ := key
  -- A translate of the point of the edge lies strictly between the ends of the two pieces.
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, (b 1).im < y - fullTurn * n ∧ y - fullTurn * n < (c 1).im := by
    have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    have hTne : fullTurn ≠ 0 := hT.ne'
    have hb1im : (b 1).im = (value A.finish).im + fullTurn * k := by rw [hbk]; simp [deck] <;> ring
    have hc1im : (c 1).im = (b 1).im + fullTurn := by rw [hc1]; simp <;> ring
    have ht : fullTurn * ((y - (b 1).im) / fullTurn) = y - (b 1).im := by field_simp
    have h1 := Int.floor_le ((y - (b 1).im) / fullTurn)
    have h2 := Int.lt_floor_add_one ((y - (b 1).im) / fullTurn)
    have h1' := mul_le_mul_of_nonneg_left h1 hT.le
    have h2' := mul_lt_mul_of_pos_left h2 hT
    refine ⟨⌊(y - (b 1).im) / fullTurn⌋, lt_of_le_of_ne (by linarith) fun h => ?_, ?_⟩
    · apply hy0 (⌊(y - (b 1).im) / fullTurn⌋ + k)
      push_cast; rw [mul_add]; linarith
    · rw [hc1im]; rw [mul_add, mul_one] at h2'; linarith
  have hc1re : (c 1).re = I.modulus := by rw [hc1]; simp [hb1]
  obtain ⟨K, σ, hσ, hσc, ⟨z, hz, hK⟩, hev, hKs, f, hf⟩ :=
    core b c _ hbC hbI hcC hcI hbre hcre hblt hclt hb0 hbc0 hb1 hc1re hn1 hn2 hbelow
  have hD : (⟨pt '' K, pt (b σ), pt (b 1)⟩ : Chamber) ∈ I.disks A (!j) := by
    have hS : I.strip \ ((I.pieces A (!j)).1.trace ∪ (I.pieces A (!j)).2.trace) =
        pt '' (I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1)) := by
      rw [hBtr, hCtr, image_sdiff pinj, image_union]; rfl
    have h1 : IsComp (I.strip \ ((I.pieces A (!j)).1.trace ∪ (I.pieces A (!j)).2.trace)) (pt '' K) := by
      refine ⟨pt z, ?_, ?_⟩
      · rw [hS]; exact mem_image_of_mem _ hz
      · rw [hS, hK, hptcc _ _ hz]
    have h3 : pt '' K ⊆ pt '' I.gap A (!j) := image_mono (hKs.trans hgap)
    have h4 : pt (b σ) ∈ (I.pieces A (!j)).1.trace ∩ (I.pieces A (!j)).2.trace := by
      obtain ⟨τ, hτ, hτe⟩ := hσc
      rw [hBtr, hCtr]
      exact ⟨⟨b σ, ⟨σ, hσ, rfl⟩, rfl⟩, ⟨b σ, ⟨τ, hτ, hτe⟩, rfl⟩⟩
    have h5 : pt (b 1) ∈ I.oneEdge := ⟨b 1, hb1, rfl⟩
    exact ⟨h1, ⟨f, hf⟩, h3, h4, Or.inl h5⟩
  refine ⟨n, _, hD, ?_, ?_⟩
  · -- The translated point of the edge is a limit of points of the chamber.
    have hpcl : (I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I ∈ closure I.openStrip := by
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (f := fun t : ℝ => (I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I - (t : ℂ)) ?_ ?_
      · have : Tendsto (fun t : ℝ => (I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I - (t : ℂ)) (𝓝 0)
            (𝓝 ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I - ((0 : ℝ) : ℂ))) :=
          (continuous_const.sub Complex.continuous_ofReal).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hm] with t ht
        show (_ : ℂ).re ∈ Ioo 0 I.modulus
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        constructor <;> linarith [ht.1, ht.2]
    have : (𝓝[I.openStrip] ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hpcl
    refine ⟨pt ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I), ?_, _, ?_, rfl⟩
    · exact mem_closure_of_tendsto ((pcont.tendsto _).mono_left nhdsWithin_le_nhds)
        (hev.mono fun w hw => mem_image_of_mem pt hw)
    · show (_ : ℂ).re = I.modulus
      simp
  · -- The chart of the chamber is onto, so it has a right inverse near the point.
    have hsc : StripChart (Chamber.chart ⟨pt '' K, pt (b σ), pt (b 1)⟩) (pt '' K) (pt (b σ)) (pt (b 1)) :=
      Classical.epsilon_spec (p := fun f => StripChart f (pt '' K) (pt (b σ)) (pt (b 1))) ⟨f, hf⟩
    have hbij := hsc.1.1.1.2.2.1
    refine ⟨fun w => if h : ∃ ζ ∈ QuantumZipper.H,
      Chamber.chart ⟨pt '' K, pt (b σ), pt (b 1)⟩ (pt ζ) = pt w then h.choose else 0, ?_⟩
    filter_upwards [hev] with w hw
    have hex : ∃ ζ ∈ QuantumZipper.H, Chamber.chart ⟨pt '' K, pt (b σ), pt (b 1)⟩ (pt ζ) = pt w := by
      obtain ⟨q, hq, hfq⟩ := hbij.2.2 (mem_image_of_mem pt hw)
      obtain ⟨ζ, hζ, rfl⟩ := hq
      exact ⟨ζ, hζ, hfq⟩
    simp only [dif_pos hex]
    exact hex.choose_spec

end EdgeChamber

end IGBlueprint.E3.S3Leaf.Chamber
