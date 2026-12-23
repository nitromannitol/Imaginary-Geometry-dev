import IGBlueprint.Lib.N72_4FinMat
import IGBlueprint.Lib.N72_4FinFld

/-!
# Node 72.4, `SeenStep`: the field of a gate chart seen through a map of the half plane

`match_field`: a gate chart on a sheet; `C.map ∘ φ = exp ∘ Φ`. The field of the gate pair, read by `φ`, is the field of the plane read by `Φ`, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_6FieldCompose (pullAdd_rule pullAdd_comp)
open IGBlueprint.Lib.N72_5Fin (pa_rule)

/-- A regular part under a pull back. -/
theorem pull_reg {U V O : Window} (hOU : O ≤ U) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points O))
    {b m : ℂ → ℝ} (hb : ContinuousOn b (points V)) (hmc : ContinuousOn m (points O)) (h : Fld U) :
    pullAdd V F b (restrictField O h + regular O m) = pullAdd V F (fun z => b z + m (F z)) h := by
  have hb' : ContinuousOn (fun z => b z + m (F z)) (points V) := hb.add (hmc.comp hd.continuousOn hm)
  rw [← N25_6Fin.pullAdd_restr hd hi hm hOU hb']
  obtain ⟨P, p1, p2, p3, p4⟩ := pullAdd_rule hd hi hm hb
  obtain ⟨Q, q1, q2, -, q4⟩ := pullAdd_rule hd hi hm hb'
  refine N25_2.fld_ext fun φ => ?_
  have he : Q φ = P φ := by
    ext y
    by_cases hy : y ∈ F '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hne : deriv F z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hne)) ((q4 φ z hz).trans (p4 φ z hz).symm)
    · have h1 : y ∉ tsupport (Q φ : ℂ → ℝ) := fun h => hy (q1 φ h)
      have h2 : y ∉ tsupport (P φ : ℂ → ℝ) := fun h => hy (p1 φ h)
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  rw [p2, q2, he, _root_.add_apply, N25_2.regular_apply (hmc.locallyIntegrableOn O.isOpen.measurableSet), p3 m φ, add_assoc]
  congr 1
  have i1 : Integrable fun z => m (F z) * φ z := N25_2.integrable_mul_test (hmc.comp hd.continuousOn hm) φ
  have i2 : Integrable fun z => b z * φ z := N25_2.integrable_mul_test hb φ
  rw [← integral_add i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- The constant between two logarithms. -/
theorem sheet_turn {V O : Window} (hV : IsPreconnected (points V)) {l : Sheet} (hl : l.over O) (h0 : l.z = 0) {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ (points V))
    (hm : MapsTo (fun z => Complex.exp (Φ z)) (points V) (points O)) : ∃ c : ℂ, ∀ z ∈ points V, l.log (Complex.exp (Φ z)) = Φ z + c := by
  have hF : ContinuousOn (fun z => l.log (Complex.exp (Φ z)) - Φ z) (points V) := (hl.1.continuousOn.comp hΦ.cexp hm).sub hΦ
  have h1 : ∀ z ∈ points V, Complex.exp (l.log (Complex.exp (Φ z)) - Φ z) = 1 := fun z hz => by
    rw [Complex.exp_sub, hl.2 _ (hm hz), h0, sub_zero, div_self (Complex.exp_ne_zero _)]
  rcases (points V).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact ⟨0, fun z hz => absurd hz (by rw [h]; exact notMem_empty z)⟩
  · exact ⟨l.log (Complex.exp (Φ a)) - Φ a, fun z hz => by linear_combination N51_3Fin.log_const hV hF h1 hz ha⟩

/-- The argument of the derivative of a product. -/
theorem arg_mul {x y : ℝ} {z w : ℂ} (h : ArgOf x z) (h' : ArgOf y w) : ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero h.1 h'.1, ?_⟩
  rw [norm_mul]
  nth_rw 1 [h.2, h'.2]
  unfold cis; push_cast; rw [add_mul, Complex.exp_add]; ring

theorem arg_div {x y : ℝ} {z w : ℂ} (h : ArgOf x (z * w)) (h' : ArgOf y z) : ArgOf (x - y) w := by
  have hw : w ≠ 0 := right_ne_zero_of_mul h.1
  have h2 : (‖z‖ : ℂ) ≠ 0 := by simpa using h'.1
  refine ⟨hw, mul_left_cancel₀ h'.1 ?_⟩
  have e : z * ((‖w‖ : ℂ) * cis (x - y)) = (‖z‖ : ℂ) * cis y * ((‖w‖ : ℂ) * cis (x - y)) := by rw [← h'.2]
  rw [h.2, norm_mul, e]
  unfold cis; push_cast
  rw [sub_mul, Complex.exp_sub]
  field_simp

/-- **The field near a contact.** -/
theorem match_field {U V O : Window} (hOU : O ≤ U) (h : Fld U) {p : Seed} {l : Sheet} (hl : l.over O) (h0 : l.z = 0) {C : GateChart} (hC : C.good O) {G : HField}
    (hG : coordField C.cap C.map C.arg (chi p.q) (l.field O p h) = restrictField C.cap G) (hV : IsPreconnected (points V))
    {Φ φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (points V)) {α₀ : ℂ → ℝ} (hα : Lift (points V) Φ α₀) (f1 : DifferentiableOn ℂ φ (points V)) (f2 : InjOn φ (points V))
    (f3 : MapsTo φ (points V) (points C.cap)) (f4 : ∀ z ∈ points V, C.map (φ z) = Complex.exp (Φ z)) (e : ℝ) :
    ∃ (α : ℂ → ℝ) (c : ℝ), Lift (points V) φ α ∧
      shift (pullAdd V (fun z => Complex.exp (Φ z)) (fun z => -chi p.q * α₀ z - (chi p.q + p.A) * (Φ z).im - p.b * (Φ z).re) h) c = coordField V φ α (chi p.q) (shift G e) := by
  obtain ⟨c1, -, c3, c4, c5, c6, -⟩ := hC
  have hcap : points C.cap ⊆ points hWin := c1
  have hE : DifferentiableOn ℂ (fun z => Complex.exp (Φ z)) (points V) := hΦ.cexp
  have hcomp : EqOn (C.map ∘ φ) (fun z => Complex.exp (Φ z)) (points V) := f4
  have m1 : MapsTo (C.map ∘ φ) (points V) (points O) := c5.comp f3
  have m2 : MapsTo (fun z => Complex.exp (Φ z)) (points V) (points O) := fun z hz => by have := m1 hz; rwa [hcomp hz] at this
  have d1 : DifferentiableOn ℂ (C.map ∘ φ) (points V) := c3.comp f1 f3
  have i1 : InjOn (C.map ∘ φ) (points V) := c4.comp f2 f3
  obtain ⟨c, hc⟩ := sheet_turn hV hl h0 hΦ.continuousOn m2
  have hins : ContinuousOn (l.insertion p) (points O) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl.1.continuousOn)).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hl.1.continuousOn))
  set α : ℂ → ℝ := fun z => α₀ z + (Φ z).im - C.arg (φ z) with hαd
  have a1 : Lift (points V) φ α := by
    refine ⟨(hα.1.add (Complex.continuous_im.comp_continuousOn hΦ.continuousOn)).sub (c6.1.comp f1.continuousOn f3), fun z hz => ?_⟩
    have hz' := V.isOpen.mem_nhds hz
    have e1 : HasDerivAt (C.map ∘ φ) (deriv C.map (φ z) * deriv φ z) z :=
      HasDerivAt.comp z (c3.differentiableAt (C.cap.isOpen.mem_nhds (f3 hz))).hasDerivAt (f1.differentiableAt hz').hasDerivAt
    have e2 : HasDerivAt (C.map ∘ φ) (Complex.exp (Φ z) * deriv Φ z) z :=
      ((hΦ.differentiableAt hz').hasDerivAt.cexp).congr_of_eventuallyEq (eventuallyEq_of_mem hz' hcomp)
    refine arg_div ?_ (c6.2 _ (f3 hz))
    rw [e1.unique e2, add_comm]
    refine arg_mul ⟨Complex.exp_ne_zero _, ?_⟩ (hα.2 z hz)
    rw [Complex.norm_exp]; unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  refine ⟨α, -p.A * c.im - p.b * c.re + e, a1, ?_⟩
  have b1 : ContinuousOn (fun z => -chi p.q * α z) (points V) := continuousOn_const.mul a1.1
  have b2 : ContinuousOn (fun z => -chi p.q * C.arg (φ z) + -chi p.q * α z) (points V) := (continuousOn_const.mul (c6.1.comp f1.continuousOn f3)).add b1
  unfold coordField
  rw [N21_2.pullAdd_shift_window f1 f2 (fun _ hz => hcap (f3 hz)) b1, ← N25_6Fin.pullAdd_restr f1 f2 f3 (fun _ hz => hcap hz) b1, ← hG]
  unfold coordField Sheet.field
  have a3 : ContinuousOn (fun z => -chi p.q * C.arg z) (points C.cap) := continuousOn_const.mul c6.1
  rw [pullAdd_comp c3 c4 c5 a3 f1 f2 f3 b1, pull_reg hOU d1 i1 m1 b2 hins]
  have b3 : ContinuousOn (fun z => -chi p.q * α₀ z - (chi p.q + p.A) * (Φ z).im - p.b * (Φ z).re) (points V) :=
    ((continuousOn_const.mul hα.1).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hΦ.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hΦ.continuousOn))
  rw [N21_2Fin.pullAdd_congr_window (g := C.map ∘ φ) (b := fun z => -chi p.q * α₀ z - (chi p.q + p.A) * (Φ z).im - p.b * (Φ z).re) h (fun z hz => (hcomp hz).symm) fun _ _ => rfl]
  obtain ⟨P, hP⟩ := pa_rule d1 i1 (fun z hz => hOU (m1 hz))
  have b4 : ContinuousOn (fun z => -chi p.q * C.arg (φ z) + -chi p.q * α z + l.insertion p ((C.map ∘ φ) z)) (points V) := b2.add (hins.comp d1.continuousOn m1)
  have key : ∀ z ∈ points V, -chi p.q * C.arg (φ z) + -chi p.q * α z + l.insertion p ((C.map ∘ φ) z) =
      (-chi p.q * α₀ z - (chi p.q + p.A) * (Φ z).im - p.b * (Φ z).re) + (-p.A * c.im - p.b * c.re) := fun z hz => by
    rw [hcomp hz]; unfold Sheet.insertion
    rw [hc z hz, Complex.add_im, Complex.add_re, hαd]; ring
  refine N25_2.fld_ext fun ψ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, hP _ b3, hP _ b4]
  have e1 : ∫ z, (-chi p.q * C.arg (φ z) + -chi p.q * α z + l.insertion p ((C.map ∘ φ) z)) * ψ z =
      (∫ z, (-chi p.q * α₀ z - (chi p.q + p.A) * (Φ z).im - p.b * (Φ z).re) * ψ z) + (-p.A * c.im - p.b * c.re) * mass ψ := by
    unfold mass
    have i3 : Integrable fun z => (-p.A * c.im - p.b * c.re) * ψ z := N25_2.integrable_mul_test (g := fun _ => -p.A * c.im - p.b * c.re) continuousOn_const ψ
    rw [← integral_const_mul, ← integral_add (N25_2.integrable_mul_test b3 ψ) i3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · simp only; rw [key z hz]; ring
    · have : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h)
      simp only; rw [this]; ring
  rw [e1]; ring

end IGBlueprint.Lib.N72_4Fin
