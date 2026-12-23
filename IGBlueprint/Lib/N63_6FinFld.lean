import IGBlueprint.Lib.N63_6FinSwl
import IGBlueprint.Lib.N33_1FinBdField
import IGBlueprint.Lib.N62_4CompositeField
import IGBlueprint.Lib.N62_4TransitionLift
import IGBlueprint.Lib.N5_3LiftDivide

/-!
# Node 63.6: fields in a smaller window, before and after the change of target

`field_move`: two fields which agree in the charts `φ`, `φ'` before the change of target agree after it in all charts
`M`, `M'` that factor through the same map `m` of a smaller window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib

variable {r : ℝ}

theorem targ_lift (hr : 0 < r) : Lift QuantumZipper.H (tm r) (targetArgument (-r)) := by
  refine ⟨N33_1FinBd.cont_targetArgument, fun z hz => ?_⟩
  have hz' : 0 < z.im := hz
  have hne : z ≠ r := fun h => by rw [h] at hz'; simp at hz'
  have hw : z - r ≠ 0 := sub_ne_zero.2 hne
  rw [(tm_diff hne).deriv]
  have h0 : ArgOf (2*(z-r).arg) ((z-r)*(z-r)) := by
    have h1 : ArgOf (z-r).arg (z-r) := ⟨hw, (norm_mul_exp_arg_mul_I _).symm⟩
    have := N4_5X.argOf_mul h1 h1
    rwa [← two_mul] at this
  have h2 : ArgOf (2*π) ((r:ℂ)*r) := by
    refine ⟨by simpa using hr.ne', ?_⟩
    have : cis (2*π) = 1 := by unfold cis; push_cast; exact exp_two_pi_mul_I
    rw [this, mul_one, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]; push_cast; ring
  have h3 := N5_3LiftDivide.argOf_quotient h2 h0
  have e1 : targetArgument (-r) z = 2*π - 2*(z-r).arg := by
    unfold targetArgument
    rw [ite_eq_left (by linarith)]
    push_cast
    rw [← sub_eq_add_neg]; ring
  have e2 : (r:ℂ)*r/(r-z)^2 = r*r/((z-r)*(z-r)) := by congr 1; ring
  rw [e1, e2]; exact h3

theorem targ_zero {y : ℝ} (hy : y < r) (hr : 0 < r) : Tendsto (targetArgument (-r)) (𝓝[QuantumZipper.H] (y:ℂ)) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ => z + ((-r:ℝ):ℂ)) (𝓝[QuantumZipper.H] (y:ℂ)) (𝓝[{z | 0 ≤ z.im}] ((y:ℂ) + ((-r:ℝ):ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    show 0 ≤ (z + ((-r:ℝ):ℂ)).im
    have hz' : 0 < z.im := hz
    simpa using hz'.le
  have h2 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (y:ℂ) + ((-r:ℝ):ℂ)) (by simp; linarith) (by simp)
  have h3 := ((h2.comp h1).sub_const π).const_mul (-2)
  rw [sub_self, mul_zero] at h3
  refine h3.congr fun z => ?_
  unfold targetArgument
  rw [ite_eq_left (by linarith)]; rfl

/-- Two lifts of the same function which are close at one point agree. -/
theorem lifts_near {D : Set ℂ} (hD : IsPreconnected D) {f : ℂ → ℂ} {a b : ℂ → ℝ} (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (ha' : ∀ z ∈ D, ArgOf (a z) (f z)) (hb' : ∀ z ∈ D, ArgOf (b z) (f z)) {z₀ : ℂ} (hz : z₀ ∈ D) (h : |a z₀ - b z₀| < 2*π) :
    EqOn a b D := by
  refine N5_3LiftBase.arg_lifts_eqOn hD ha hb ha' hb' hz ?_
  have h1 := N5_3LiftDivide.argOf_quotient (ha' z₀ hz) (hb' z₀ hz)
  rw [div_self (ha' z₀ hz).1] at h1
  have h2 := h1.2
  rw [norm_one, ofReal_one, one_mul] at h2
  unfold cis at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2.symm
  have h3 : a z₀ - b z₀ = n*(2*π) := by
    have : ((a z₀ - b z₀ : ℝ):ℂ) = ((n*(2*π):ℝ):ℂ) := by
      push_cast
      have h4 := mul_right_cancel₀ I_ne_zero (show ((a z₀ - b z₀ : ℝ):ℂ)*I = (n*(2*π):ℂ)*I by rw [hn]; ring)
      push_cast at h4; exact h4
    exact ofReal_injective this
  rw [h3, abs_mul, abs_of_pos Real.two_pi_pos] at h
  have h5 : |(n:ℝ)| < 1 := by
    by_contra hcon
    nlinarith [Real.pi_pos, not_lt.1 hcon]
  have h6 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 this
  rw [h6] at h3
  linarith [show ((0:ℤ):ℝ)*(2*π) = 0 by simp]

theorem Sym.lift {φ θ : ℂ → ℂ} (S : Sym φ θ) : Lift (halfDisk 1) φ (fun u => (θ u).im) := by
  refine ⟨continuous_im.comp_continuousOn (S.thol.continuousOn.mono inter_subset_right), fun z hz => ?_⟩
  rw [← S.texp z hz.2]
  refine ⟨exp_ne_zero _, ?_⟩
  rw [norm_exp, cis, ofReal_exp, ← Complex.exp_add, re_add_im]

/-- One side of `field_move`: the argument of the inner map. -/
theorem inner_lift (hr : 0 < r) {D : Set ℂ} (hDo : IsOpen D) {φ θ m M : ℂ → ℂ} {b : ℂ → ℝ} (S : Sym φ θ)
    (hm : DifferentiableOn ℂ m D) (hmm : MapsTo m D (halfDisk 1)) (hM : DifferentiableOn ℂ M D) (hMm : MapsTo M D QuantumZipper.H)
    (hb : Lift D M b) (he : ∀ u ∈ D, tm r (M u) = φ (m u)) :
    ContinuousOn (fun u => b u + targetArgument (-r) (M u) - (θ (m u)).im) D ∧
      ∀ u ∈ D, ArgOf (b u + targetArgument (-r) (M u) - (θ (m u)).im) (deriv m u) := by
  refine ⟨(hb.1.add ((targ_lift hr).1.comp hM.continuousOn hMm)).sub (S.lift.1.comp hm.continuousOn hmm), fun u hu => ?_⟩
  have hMu := hMm hu
  have hne : M u ≠ r := fun h => by have h1 : 0 < (M u).im := hMu; rw [h] at h1; simp at h1
  have d1 := (hM.differentiableAt (hDo.mem_nhds hu)).hasDerivAt
  have d2 := (hm.differentiableAt (hDo.mem_nhds hu)).hasDerivAt
  have d3 := (tm_diff (r := r) hne).comp u d1
  have d4 := (S.deriv_at (hmm hu).2).comp u d2
  have hee : (tm r ∘ M) =ᶠ[𝓝 u] (φ ∘ m) := by filter_upwards [hDo.mem_nhds hu] with v hv using he v hv
  have h5 : r*r/(r-M u)^2 * deriv M u = exp (θ (m u)) * deriv m u := by
    rw [← d3.deriv, ← d4.deriv]; exact hee.deriv_eq
  have a1 := N4_5X.argOf_mul (hb.2 u hu) ((targ_lift hr).2 _ hMu)
  rw [(tm_diff hne).deriv, mul_comm, h5] at a1
  have a2 := S.lift.2 _ (hmm hu)
  rw [← S.texp _ (hmm hu).2] at a2
  have a3 := N5_3LiftDivide.argOf_quotient a1 a2
  rwa [mul_div_cancel_left₀ _ (exp_ne_zero _)] at a3

theorem target_coord {z : ℂ} (hz : z ∈ QuantumZipper.H) : localCoord (targetMap (-r)) z = tm r z := by
  have hz' : 0 < z.im := hz
  show value (targetMap (-r) (pt z)) = _
  rw [target_tm fun h => by rw [h] at hz'; simp at hz']; rfl

/-- **Fields before and after the change of target.** -/
theorem field_move {k s : ℝ} (hr : 0 < r) (hs : 0 < s) {V : Window} (hV : IsPreconnected (points V)) {φ θ φ' θ' m M M' : ℂ → ℂ}
    {b b' : ℂ → ℝ} (S : Sym φ θ) (S' : Sym φ' θ') {f f' : HField}
    (hf : coordField (hCap 1) φ (fun u => (θ u).im) (chi k) f = coordField (hCap 1) φ' (fun u => (θ' u).im) (chi k) f')
    (hm : DifferentiableOn ℂ m (points V)) (hmi : InjOn m (points V)) (hmm : MapsTo m (points V) (halfDisk 1))
    (hM : DifferentiableOn ℂ M (points V)) (hMi : InjOn M (points V)) (hMm : MapsTo M (points V) QuantumZipper.H)
    (hb : Lift (points V) M b)
    (hM' : DifferentiableOn ℂ M' (points V)) (hMi' : InjOn M' (points V)) (hMm' : MapsTo M' (points V) QuantumZipper.H)
    (hb' : Lift (points V) M' b')
    (he : ∀ u ∈ points V, tm r (M u) = φ (m u)) (he' : ∀ u ∈ points V, tm s (M' u) = φ' (m u))
    (hz : ∃ u ∈ points V, |b u| < 1 ∧ |b' u| < 1 ∧ |targetArgument (-r) (M u)| < 1 ∧ |targetArgument (-s) (M' u)| < 1 ∧
      |(θ (m u)).im| < 1 ∧ |(θ' (m u)).im| < 1) :
    coordField V M b (chi k) (targetField k (-r) f) = coordField V M' b' (chi k) (targetField k (-s) f') := by
  have hDo : IsOpen (points V) := V.2
  obtain ⟨c1, c2⟩ := inner_lift hr hDo S hm hmm hM hMm hb he
  obtain ⟨c1', c2'⟩ := inner_lift hs hDo S' hm hmm hM' hMm' hb' he'
  have hρ : EqOn (fun u => b u + targetArgument (-r) (M u) - (θ (m u)).im)
      (fun u => b' u + targetArgument (-s) (M' u) - (θ' (m u)).im) (points V) := by
    obtain ⟨u, hu, h1, h2, h3, h4, h5, h6⟩ := hz
    refine lifts_near hV c1 c1' c2 c2' hu ?_
    have := Real.pi_gt_three
    rw [abs_lt] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  have tdiff : ∀ {q : ℝ}, 0 < q → DifferentiableOn ℂ (localCoord (targetMap (-q))) (points hWin) ∧
      InjOn (localCoord (targetMap (-q))) (points hWin) ∧ MapsTo (localCoord (targetMap (-q))) (points hWin) (points hWin) := by
    intro q hq
    refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_⟩
    · have hz' : 0 < z.im := hz
      refine ((tm_diff (r := q) (z := z) fun h => by rw [h] at hz'; simp at hz').differentiableAt.differentiableWithinAt).congr
        (fun y hy => target_coord hy) (target_coord hz)
    · have hz' : 0 < z.im := hz
      have hw' : 0 < w.im := hw
      rw [target_coord hz, target_coord hw] at h
      exact tm_inj hq (fun h => by rw [h] at hz'; simp at hz') (fun h => by rw [h] at hw'; simp at hw') h
    · rw [target_coord hz]; exact tm_H hq hz
  have e1 : ∀ {q : ℝ}, 0 < q → ∀ {N : ℂ → ℂ} {β : ℂ → ℝ} (g : HField), DifferentiableOn ℂ N (points V) → InjOn N (points V) →
      MapsTo N (points V) QuantumZipper.H → ContinuousOn β (points V) →
      coordField V N β (chi k) (targetField k (-q) g) = coordField V (fun u => tm q (N u)) (fun u => targetArgument (-q) (N u) + β u) (chi k) g := by
    intro q hq N β g h1 h2 h3 h4
    exact N14_1.coordField_comp_on (chi k) (tdiff hq).1 (tdiff hq).2.1 (tdiff hq).2.2 N33_1FinBd.cont_targetArgument h1 h2 h3 h4
      (fun u hu => target_coord (h3 hu)) (fun u _ => rfl) g
  rw [e1 hr f hM hMi hMm hb.1, e1 hs f' hM' hMi' hMm' hb'.1]
  refine N62_4.composite_field_read (V := hCap 1) (W := V) (R := m) (a := fun u => b u + targetArgument (-r) (M u) - (θ (m u)).im)
    (by rw [hcap]; exact S.hol.mono inter_subset_right) (by rw [hcap]; exact S.inj.mono inter_subset_right) (by rw [hcap]; exact S.maps)
    (by rw [hcap]; exact S'.hol.mono inter_subset_right) (by rw [hcap]; exact S'.inj.mono inter_subset_right) (by rw [hcap]; exact S'.maps)
    hm hmi (by rw [hcap]; exact hmm) (by rw [hcap]; exact S.lift.1) (by rw [hcap]; exact S'.lift.1) c1 hf
    (fun u hu => he u hu) (fun u hu => he' u hu) (fun u hu => by ring) (fun u hu => ?_)
  have := hρ hu
  simp only at this ⊢
  linarith

end IGBlueprint.Lib.N63_6Fin
