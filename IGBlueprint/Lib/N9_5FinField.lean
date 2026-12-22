import IGBlueprint.S09TiltData
import IGBlueprint.Lib.N9_5M
import IGBlueprint.Lib.N9_5P
import IGBlueprint.Lib.N9_5G
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 9.5, final part: the strip fields read in the half-plane

* `pull_law`: conformal invariance of `gffLaw` with a continuous mean, for the frozen `pullAdd`;
* `two_mean`: the bounded harmonic function with one boundary value on each open ray;
* `upF`, `dnF`: the two half-plane fields of a strip field, with their laws `up_law`, `dn_law`;
* `dn_up`: the downward field is the upward one read through `J(z) = -1/z`;
* `dn_inj`: the downward reading loses nothing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N9_5Fin

open IGBlueprint IGBlueprint.Lib LQGMetric SupercriticalConformalCovariance
open IGBlueprint.Lib.N7_1F (J)

/-! ### Conformal invariance -/

section Pull

variable {U V : Window} {f : ℂ → ℂ} {g m : ℂ → ℝ}

theorem confPush_val (hF : IsConformalBijection f V U) (φ : Test V) {z : ℂ} (hz : z ∈ points V) :
    confPushTest hF φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
  have hi : InjOn f (points V) := hF.2.injOn
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv : deriv (Function.invFunOn f (points V)) (f z) = (deriv f z)⁻¹ := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hF.1 hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  have hn := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF.1 hi hz
  change (U : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
    φ (Function.invFunOn f (points V) y)) (f z) * _ = _
  rw [indicator_of_mem (show f z ∈ (U : Set ℂ) from hF.2.mapsTo hz), hderiv, hinv z hz, norm_inv]
  have hn' : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 hn
  field_simp

theorem pull_eq (hF : IsConformalBijection f V U) (hg : ContinuousOn g (points V)) (h : Fld U)
    (φ : Test V) : pullAdd V f g h φ = h (confPushTest hF φ) + ∫ z, g z * φ z := by
  obtain ⟨P, hPs, hP, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := U) hF.1 hF.2.injOn hF.2.mapsTo hg
  rw [hP]
  congr 2
  refine N9_5.push_unique (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF.1
    hF.2.injOn hz) φ (hPs φ) ?_ (hPj φ) fun z hz => confPush_val hF φ hz
  rw [show f '' points V = U from hF.2.image_eq]
  exact (confPushTest hF φ).tsupport_subset

theorem meas_pull (hF : IsConformalBijection f V U) (hg : ContinuousOn g (points V)) :
    Measurable (pullAdd V f g : Fld U → Fld V) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [pull_eq hF hg]
  exact (N25_2.measurable_eval _).add_const _

theorem gff_eq (hU : ZBAdmissible U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fld U} (hm : LocallyIntegrableOn m (points U)) (hG : GFF P h m) :
    P.map h = gffLaw U m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hU hm)
  have e1 := N25_2.map_eq_gffLaw_zero hU hZ
  have e2 := N25_2.map_eq_gffLaw_zero hU hZ'
  have hs := N25_2.measurable_sub_fld (W := U) (regular U m)
  have ha := N25_2.measurable_add_fld (W := U) (regular U m)
  have e3 := congrArg (Measure.map fun T : Fld U => T + regular U m) (e1.trans e2.symm)
  have k1 : (P.map fun ω => h ω - regular U m).map (fun T : Fld U => T + regular U m) = P.map h := by
    refine (Measure.map_map ha (hs.comp hh)).trans ?_
    congr 1; funext ω; simp
  have k2 : ((gffLaw U m).map fun ω => id ω - regular U m).map (fun T : Fld U => T + regular U m) =
      gffLaw U m := by
    refine (Measure.map_map ha (hs.comp measurable_id)).trans (Eq.trans ?_ Measure.map_id)
    congr 1; funext ω; simp
  exact k1.symm.trans (e3.trans k2)

/-- **Conformal invariance** with a continuous mean. -/
theorem pull_law (hU : ZBAdmissible U) (hV : ZBAdmissible V) (hF : IsConformalBijection f V U)
    (hm : ContinuousOn m (points U)) (hg : ContinuousOn g (points V)) :
    (gffLaw U m).map (pullAdd V f g) = gffLaw V fun x => m (f x) + g x := by
  have hms : ContinuousOn (fun x => m (f x)) (points V) :=
    hm.comp hF.1.continuousOn hF.2.mapsTo
  have hloc : LocallyIntegrableOn (fun x => m (f x) + g x) (points V) :=
    (hms.add hg).locallyIntegrableOn V.isOpen.measurableSet
  obtain ⟨hP, -, hZ⟩ := N25_2.gff_gffLaw hU (hm.locallyIntegrableOn U.isOpen.measurableSet)
  have hZ' := ZBConformal.isZBGFFProcess_pullProcess hF hZ
  refine gff_eq hV hloc ⟨hP, meas_pull hF hg, ?_⟩
  convert hZ' using 2 with φ
  funext T
  rw [pull_eq hF hg]
  unfold ZBConformal.pullProcess
  beta_reduce
  rw [ZBConformal.integral_mul_confPushTest]
  have e : ∫ x, (m (f x) + g x) * φ x = (∫ x, m (f x) * φ x) + ∫ x, g x * φ x := by
    rw [← integral_add (N4_6FieldCompose.integrable_mul_test hms φ)
      (N4_6FieldCompose.integrable_mul_test hg φ)]
    congr 1
    funext x
    ring
  rw [e]
  simp only [id_eq]
  ring

end Pull

/-! ### Two boundary values -/

/-- The harmonic function with value `A` on the positive and `B` on the negative ray. -/
def two (A B : ℝ) (z : ℂ) : ℝ := A + (B - A) * (z.arg / π)

theorem two_ext (A B : ℝ) : InteractingSLE.IsBoundedHarmonicExtension
    (fun x : ℝ => if x < 0 then B else A) {0} (two A B) := by
  have e : two A B = fun x => B + (A - B) * InteractingSLE.Impl.jumpExt 0 x := by
    funext x
    rw [InteractingSLE.Impl.jumpExt_eq, Complex.ofReal_zero, sub_zero, two]
    ring
  rw [e]
  refine ⟨(InnerProductSpace.harmonicOnNhd_const _).add
      (InteractingSLE.Impl.harmonicOnNhd_const_mul _ (InteractingSLE.Impl.harmonicOnNhd_jumpExt 0)),
    ⟨|B| + |A - B|, fun z hz => ?_⟩, fun x hx => ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (InteractingSLE.Impl.abs_jumpExt_le 0 hz) (abs_nonneg (A - B))
    linarith
  · have hx0 : (0 : ℝ) ≠ x := fun e => hx e.symm
    have hT := (tendsto_const_nhds (x := B)).add ((tendsto_const_nhds (x := A - B)).mul
      (InteractingSLE.Impl.tendsto_jumpExt hx0))
    convert hT using 2
    rcases lt_or_gt_of_ne hx0 with h | h
    · simp only [ite_eq_right (not_lt.2 h.le), ite_eq_left h.le]; ring
    · simp only [ite_eq_left h, ite_eq_right (not_le.2 h)]; ring

theorem two_mean {F : ℝ → ℝ} {S : Set ℝ} {u : ℂ → ℝ} (hS : S.Finite)
    (hu : InteractingSLE.IsBoundedHarmonicExtension F S u) {A B : ℝ} (hA : ∀ x, 0 < x → F x = A)
    (hB : ∀ x, x < 0 → F x = B) : EqOn u (two A B) QuantumZipper.H := by
  have hfin := hS.union (finite_singleton (0 : ℝ))
  refine EqOn.symm (InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hfin (g := F)
    ⟨hu.1, hu.2.1, fun x hx => hu.2.2 x fun a => hx (Or.inl a)⟩
    ⟨(two_ext A B).1, (two_ext A B).2.1, fun x hx => ?_⟩)
  have h0 : x ≠ 0 := fun a => hx (Or.inr a)
  have h := (two_ext A B).2.2 x h0
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · rw [hB x h1]; simpa only [ite_eq_left h1] using h
  · rw [hA x h1]; simpa only [ite_eq_right (not_lt.2 h1.le)] using h

theorem mean_adj (k l r : ℝ) : EqOn ((Word.adjacent l r).mean k)
    (two (lam k * (1 + r)) (-lam k * (1 + l))) QuantumZipper.H := by
  refine two_mean (N7_1H.finite_marks _) (N7_1F.mean_spec k _) (fun x hx => ?_) fun x hx => ?_
  · rw [N6_3Nest.adj_heights, ite_eq_right (not_lt.2 hx.le)]; rfl
  · rw [N6_3Nest.adj_heights, ite_eq_left hx]; rfl

/-! ### The strip coordinate -/

theorem mem_V {w : ℂ} : w ∈ points Vstrip ↔ |w.re| < 1 := by
  have h : IsOpen {z : ℂ | |z.re| < 1} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  show w ∈ interior {z : ℂ | |z.re| < 1} ↔ _
  rw [h.interior_eq]; rfl

theorem arg_rot {z : ℂ} (hz : 0 < z.im) : (-Complex.I * z).arg = z.arg - π / 2 := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h0 := Complex.arg_nonneg_iff.2 hz.le
  have h1 := Complex.arg_le_pi z
  rw [Complex.arg_mul (neg_ne_zero.2 Complex.I_ne_zero) hz0, Complex.arg_neg_I]
  · ring
  · rw [Complex.arg_neg_I]
    constructor <;> linarith [Real.pi_pos]

theorem fromH_re {z : ℂ} (hz : 0 < z.im) : (fromH z).re = 1 - 2 * (z.arg / π) := by
  have e : fromH z = ((2 / π : ℝ) : ℂ) * (Complex.I * Complex.log (-Complex.I * z)) := by
    unfold fromH; push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.log_im, arg_rot hz]
  field_simp
  ring

theorem arg_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => ?_,
    lt_of_le_of_ne (Complex.arg_le_pi z) fun h => ?_⟩
  · have := (Complex.arg_eq_zero_iff.1 h.symm).2
    linarith
  · have := (Complex.arg_eq_pi_iff.1 h).2
    linarith

theorem fromH_mem {z : ℂ} (hz : 0 < z.im) : fromH z ∈ points Vstrip := by
  obtain ⟨h0, h1⟩ := arg_pos hz
  have h2 : 0 < z.arg / π := div_pos h0 Real.pi_pos
  have h3 : z.arg / π < 1 := (div_lt_one Real.pi_pos).2 h1
  rw [mem_V, fromH_re hz, abs_lt]
  constructor <;> linarith

theorem pi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero

theorem toH_fromH {z : ℂ} (hz : 0 < z.im) : stripToH (fromH z) = z := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have e : -Complex.I * (π : ℂ) * fromH z / 2 = Complex.log (-Complex.I * z) := by
    unfold fromH
    have := pi_ne
    field_simp
    rw [Complex.I_sq]; ring
  unfold stripToH
  rw [e, Complex.exp_log (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hz0), ← mul_assoc,
    mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem fromH_toH {w : ℂ} (hw : w ∈ points Vstrip) : fromH (stripToH w) = w := by
  rw [mem_V, abs_lt] at hw
  have hp := Real.pi_pos
  have e : -Complex.I * stripToH w = Complex.exp (-Complex.I * (π : ℂ) * w / 2) := by
    unfold stripToH
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have him : (-Complex.I * (π : ℂ) * w / 2).im = -(π * w.re / 2) := by
    have : -Complex.I * (π : ℂ) * w / 2 = ((π / 2 : ℝ) : ℂ) * (-(Complex.I * w)) := by
      push_cast; ring
    rw [this, Complex.im_ofReal_mul, Complex.neg_im, Complex.I_mul_im]; ring
  unfold fromH
  rw [e, Complex.log_exp (by rw [him]; nlinarith) (by rw [him]; nlinarith)]
  have := pi_ne
  field_simp
  rw [Complex.I_sq]; ring

theorem toH_mem {w : ℂ} (hw : w ∈ points Vstrip) : stripToH w ∈ IGBlueprint.H := by
  rw [mem_V, abs_lt] at hw
  have hp := Real.pi_pos
  have e : -Complex.I * (π : ℂ) * w / 2 = ((π * w.im / 2 : ℝ) : ℂ) + ((-(π * w.re / 2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> ring
  show 0 < (stripToH w).im
  unfold stripToH
  rw [e, Complex.I_mul_im, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> simp <;> nlinarith

theorem fromH_bij : IsConformalBijection fromH hWin Vstrip :=
  ⟨fun z hz => (N9_5.hasDerivAt_fH hz).differentiableAt.differentiableWithinAt,
    fun _ hz => fromH_mem hz, fun a ha b hb h => by rw [← toH_fromH ha, h, toH_fromH hb],
    fun w hw => ⟨stripToH w, toH_mem hw, fromH_toH hw⟩⟩

theorem toH_bij : IsConformalBijection stripToH Vstrip hWin :=
  ⟨(by unfold stripToH; fun_prop : Differentiable ℂ stripToH).differentiableOn,
    fun _ hw => toH_mem hw, fun a ha b hb h => by rw [← fromH_toH ha, h, fromH_toH hb],
    fun z hz => ⟨fromH z, fromH_mem hz, toH_fromH hz⟩⟩

theorem J_bij : IsConformalBijection J hWin hWin :=
  ⟨N7_1F.differentiableOn_J, N7_1F.mapsTo_J, N7_1F.injOn_J, fun z hz =>
    ⟨J z, N7_1F.J_mem hz, N7_1F.J_J (N7_1F.ne_zero_of_mem hz)⟩⟩

theorem comp_bij {A B C : Window} {f g : ℂ → ℂ} (hf : IsConformalBijection f B C)
    (hg : IsConformalBijection g A B) : IsConformalBijection (f ∘ g) A C :=
  ⟨hf.1.comp hg.1 hg.2.mapsTo, hf.2.comp hg.2⟩

theorem arg_J {z : ℂ} (hz : 0 < z.im) : (J z).arg = π - z.arg := by
  have h1 : z.arg ≠ π := (arg_pos hz).2.ne
  show (-z⁻¹).arg = _
  have h2 : (z⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 (N7_1F.ne_zero_of_mem hz))
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h2, Complex.arg_inv, ite_eq_right h1]
  ring

theorem fromH_J {z : ℂ} (hz : 0 < z.im) : fromH (J z) = -fromH z := by
  have hz0 := N7_1F.ne_zero_of_mem hz
  have e : -Complex.I * J z = (-Complex.I * z)⁻¹ := by
    show -Complex.I * -z⁻¹ = _
    rw [mul_inv, inv_neg, Complex.inv_I]; ring
  have h1 : (-Complex.I * z).arg ≠ π := by
    rw [arg_rot hz]
    have := arg_pos hz
    have := Real.pi_pos
    intro h; linarith
  unfold fromH
  rw [e, Complex.log_inv _ h1]
  ring

theorem toH_neg {w : ℂ} (hw : w ∈ points Vstrip) : stripToH (-w) = J (stripToH w) := by
  have h1 := N7_1F.J_mem (toH_mem hw)
  rw [← toH_fromH h1, fromH_J (toH_mem hw), fromH_toH hw]

/-! ### The two readings -/

/-- The lift correction. -/
def lift (k : ℝ) (z : ℂ) : ℝ := -chi k * (π / 2 - z.arg)

theorem cont_lift (k : ℝ) : ContinuousOn (lift k) (points hWin) := fun z hz =>
  (continuousAt_const.mul (continuousAt_const.sub
    (Complex.continuousAt_arg (Or.inr (ne_of_gt hz))))).continuousWithinAt

/-- The upward field. -/
def upF (k : ℝ) (h : Fld Vstrip) : HField :=
  coordField hWin fromH (fun z => π / 2 - z.arg) (chi k) h

/-- The downward field. -/
def dnF (k : ℝ) (h : Fld Vstrip) : HField :=
  coordField hWin (fun z => -fromH z) (fun z => π / 2 - z.arg) (chi k) h

theorem dn_bij : IsConformalBijection (fun z => -fromH z) hWin Vstrip := by
  have h := comp_bij fromH_bij J_bij
  exact ⟨h.1.congr fun z hz => (fromH_J hz).symm, h.2.congr fun z hz => fromH_J hz⟩

theorem meas_up (k : ℝ) : Measurable (upF k) := meas_pull fromH_bij (cont_lift k)

theorem meas_dn (k : ℝ) : Measurable (dnF k) := meas_pull dn_bij (cont_lift k)

theorem lam_eq {k : ℝ} (hk : 0 < k) : lam k - lp k = π * chi k / 2 := by
  rw [N15_6.lp_eq hk]
  have hs := Real.sqrt_pos.2 hk
  simp only [lam, InteractingSLE.sleLambda, chi, QuantumZipper.chiC]
  field_simp
  ring

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k :=
  div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

theorem lam_quarter {k : ℝ} (hk : 0 < k) : lam k * (k / 4) = lp k := by
  rw [N15_6.lp_eq hk]
  have hs := Real.sqrt_pos.2 hk
  have h2 := Real.mul_self_sqrt hk.le
  simp only [lam, InteractingSLE.sleLambda]
  field_simp
  nlinarith

theorem weight_height {k : ℝ} (hk : 0 < k) (a : ℝ) :
    lam k * (1 + stripWeight k a) = a - π * chi k / 2 := by
  have h1 := lam_quarter hk
  have h2 := lam_eq hk
  have h3 := (lam_pos hk).ne'
  unfold stripWeight
  have : lam k * (1 + (a / lam k - 2 + k / 4)) = a - lam k + lam k * (k / 4) := by
    field_simp; ring
  rw [this, h1]; linarith

theorem cont_vert (a b : ℝ) : Continuous (verticalMean a b) := N9_5.continuous_vMean a b

theorem up_law {k : ℝ} (hk : 0 < k) (a b : ℝ) : (gffLaw Vstrip (verticalMean a b)).map (upF k) =
    (Word.adjacent (stripWeight k a) (stripWeight k b)).field k := by
  refine (pull_law N9_5.zbAdmissible_strip N7_1F.hWin_adm fromH_bij (cont_vert a b).continuousOn
    (cont_lift k)).trans (N15_6.gffLaw_congr fun z hz => ?_)
  rw [mean_adj k _ _ hz, neg_mul, weight_height hk, weight_height hk]
  have hp := Real.pi_pos
  unfold verticalMean lift two
  rw [fromH_re hz]
  field_simp
  ring

theorem dn_law {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    (gffLaw Vstrip fun z => -verticalMean a b z).map (dnF k) =
      (Word.adjacent (stripWeight k b) (stripWeight k a)).field k := by
  refine (pull_law N9_5.zbAdmissible_strip N7_1F.hWin_adm dn_bij (cont_vert a b).neg.continuousOn
    (cont_lift k)).trans (N15_6.gffLaw_congr fun z hz => ?_)
  rw [mean_adj k _ _ hz, neg_mul, weight_height hk, weight_height hk]
  have hp := Real.pi_pos
  show -verticalMean a b (-fromH z) + lift k z = _
  unfold verticalMean lift two
  rw [Complex.neg_re, fromH_re hz]
  field_simp
  ring

/-- **The downward field from the upward one.** -/
theorem dn_up (k : ℝ) (h : Fld Vstrip) :
    dnF k h = pullAdd hWin J (fun z => 2 * lift k z) (upF k h) := by
  have hc : ContinuousOn (fun z => 2 * lift k z) (points hWin) :=
    continuousOn_const.mul (cont_lift k)
  refine Eq.symm ((N4_6FieldCompose.pullAdd_comp fromH_bij.1 fromH_bij.2.injOn fromH_bij.2.mapsTo
    (cont_lift k) J_bij.1 J_bij.2.injOn J_bij.2.mapsTo hc h).trans ?_)
  refine N14_1.pullAdd_congrOn (fun z (hz : z ∈ points hWin) => fromH_J hz) (fun z hz => ?_) h
  show lift k (J z) + 2 * lift k z = -chi k * (π / 2 - z.arg)
  unfold lift
  rw [arg_J hz]; ring

theorem dn_inj (k : ℝ) : ∃ B : HField → Fld Vstrip, Measurable B ∧ ∀ h, B (dnF k h) = h := by
  have hb : IsConformalBijection (J ∘ stripToH) Vstrip hWin := comp_bij J_bij toH_bij
  have hc : ContinuousOn (fun w => -lift k ((J ∘ stripToH) w)) (points Vstrip) :=
    ((cont_lift k).comp hb.1.continuousOn hb.2.mapsTo).neg
  refine ⟨pullAdd Vstrip (J ∘ stripToH) fun w => -lift k ((J ∘ stripToH) w), meas_pull hb hc,
    fun h => ?_⟩
  refine (N4_6FieldCompose.pullAdd_comp dn_bij.1 dn_bij.2.injOn dn_bij.2.mapsTo
    (cont_lift k) hb.1 hb.2.injOn hb.2.mapsTo hc h).trans ?_
  have hid : IsConformalBijection (fun z : ℂ => z) Vstrip Vstrip := ⟨differentiableOn_id, bijOn_id _⟩
  refine (N14_1.pullAdd_congrOn (g := fun z => z) (b := fun _ => 0) (fun w hw => ?_)
    (fun w _ => add_neg_cancel _) h).trans ?_
  · show -fromH (J (stripToH w)) = w
    rw [fromH_J (toH_mem hw), neg_neg, fromH_toH hw]
  · refine N25_2.fld_ext fun φ => ?_
    rw [pull_eq hid continuousOn_const]
    have : confPushTest hid φ = φ := by
      ext z
      by_cases hz : z ∈ points Vstrip
      · have := confPush_val hid φ hz
        simpa using this
      · rw [(confPushTest hid φ).zero_on_compl hz, φ.zero_on_compl hz]
    rw [this]; simp

end IGBlueprint.Lib.N9_5Fin
