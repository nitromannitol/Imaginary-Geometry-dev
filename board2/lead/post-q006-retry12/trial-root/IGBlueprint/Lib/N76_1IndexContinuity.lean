import IGBlueprint.Lib.N76_1CircleIndex
import IGBlueprint.Lib.N76_1TargetContinuity

/-! The positive-width smooth circle test has deterministic continuous
readings on the entire analytic index class. -/

set_option autoImplicit false
noncomputable section

open Set Metric MeasureTheory Topology TopologicalSpace Filter QuantumZipper
open scoped Distributions Classical

namespace IGBlueprint.Lib.N76_1IndexContinuity

open N76_1CircleIndex N76_1TargetBuffer N76_1TargetSmooth N76_1TargetContinuity

/-- The actual test family on one compact target buffer is continuous
under uniformly varying image circles and strictly positive widths. -/
theorem continuous_reading {U : Window} {R B a m : ℝ} {n : ℕ} (ha : 0<a) (g : Fld U) :
    Continuous (fun x : good U R B a m n=>g (test ha x)) := by
  let K : Compacts ℂ := ⟨(fun p : ℂ × ℂ=>p.1+p.2) '' (buffer U B a×ˢclosedBall 0 a),
    ((isCompact_buffer U B a).prod (isCompact_closedBall (0:ℂ) a)).image (continuous_fst.add continuous_snd)⟩
  have hK : (K:Set ℂ)⊆points U := buffer_sum_inside U B ha le_rfl
  let A := good U R B a m n
  let ν := circleUnif 0 1
  let M (x : A) := circleEval x.val
  let s (x : A) := x.val.2
  let φ (x : A) : 𝓓^{⊤}_{K}(ℂ,ℝ) :=
    ⟨targetKernel (s x) (ν.map (M x)),targetKernel_smooth x.property.1.1 _,by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro h
      apply hz
      have hi := support_buffer x.property.1.1 (isCompact_buffer U B a) (ae_eval_buffer x.property) h
      obtain ⟨p,hp,rfl⟩ := hi
      exact ⟨p,⟨hp.1,closedBall_subset_closedBall x.property.1.2 hp.2⟩,rfl⟩⟩
  have he (x : A) : test ha x=TestFunction.ofSupportedIn hK (φ x) := by ext z;rfl
  rw [show (fun x : A=>g (test ha x))=fun x : A=>g (TestFunction.ofSupportedIn hK (φ x)) from funext fun x=>congrArg g (he x)]
  apply continuous_iff_continuousAt.2
  intro x
  have hMb (y : A) : ∀ᵐ u∂ν,‖M y u‖≤B := by
    filter_upwards [show ∀ᵐ u∂circleUnif 0 1,‖u‖=1 by simpa using CircleMV.ae_circleUnif 0 1] with u hu
    let v : UnitCircle := ⟨u,by simpa [mem_sphere,dist_zero_right] using hu⟩
    change ‖circleEval y.val v.val‖≤B
    rw [circleEval_coe]
    simpa [mem_closedBall,dist_zero_right] using (y.property.2.1 v).1
  have hclose : ∀ ε : ℝ,0<ε→∀ᶠ y in 𝓝 x,∀ᵐ u∂ν,dist (M y u) (M x u)≤ε := by
    intro ε hε
    filter_upwards [ball_mem_nhds x hε] with y hy
    filter_upwards [show ∀ᵐ u∂circleUnif 0 1,‖u‖=1 by simpa using CircleMV.ae_circleUnif 0 1] with u hu
    let v : UnitCircle := ⟨u,by simpa [mem_sphere,dist_zero_right] using hu⟩
    change dist (circleEval y.val v.val) (circleEval x.val v.val)≤ε
    rw [circleEval_coe,circleEval_coe]
    have h1 := BoundedContinuousFunction.dist_coe_le_dist (f:=y.val.1) (g:=x.val.1) v
    have h2 : dist y.val.1 x.val.1≤dist y x := by change _≤dist y.val x.val;rw [Prod.dist_eq];exact le_max_left _ _
    exact h1.trans (h2.trans (mem_ball.1 hy).le)
  exact target_pairing_limit hK g ν M (M x) (fun y=>measurable_circleEval y.val) (measurable_circleEval x.val)
    x.property.1.1 ((continuous_snd.comp continuous_subtype_val).tendsto x) hMb (hMb x) hclose
    (φ:=φ) (ψ:=φ x) (fun _ _=>rfl) (fun _=>rfl)

end IGBlueprint.Lib.N76_1IndexContinuity

#print axioms IGBlueprint.Lib.N76_1IndexContinuity.continuous_reading
