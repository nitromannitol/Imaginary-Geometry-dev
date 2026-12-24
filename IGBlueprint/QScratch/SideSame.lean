import IGBlueprint.QScratch.HeldMean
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

/-! Node 78.1, the branch of the argument of a chamber chart (words: HeldMean). One leaf of the uniqueness of `ChartTurn`. -/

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

end IGBlueprint.E3

