import IGBlueprint.Lib.N27_5CommonInverseRead
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N4_2Core

/-! Choose a fixed rational circle-pole label for two distinct
actual access points. With this choice the two real images are
in their prescribed order. This gives a countable measurable
selection of the positive affine normalization. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex Bornology
open scoped Classical
open QuantumZipper.CA

namespace IGBlueprint.Lib.N27_5GatePole

def realCoord (a : ℝ) (u : ℂ) : ℝ :=
  (cayleyInv ((cis a)⁻¹*u)).re

/-- An ordered pair of distinct access points admits a pole in
one of its gaps. First move the pole toward the first access so
that its real coordinate tends to minus infinity while the other
real coordinate has a finite limit. Then select a rational-angle
pole in the resulting open set of choices. -/
theorem exists_rational_pole {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hne : u≠v) :
    ∃ a : ℚ,(cis (a:ℝ))⁻¹*u≠1 ∧ (cis (a:ℝ))⁻¹*v≠1 ∧
      realCoord a u<realCoord a v := by
  have hu0 : u≠0 := norm_ne_zero_iff.1 (by rw [hu];norm_num)
  let C (t : ℝ) := cayley (-(t:ℂ))
  have hCnorm (t : ℝ) : ‖C t‖=1 := by
    simpa [C] using N4_5.norm_cayley_ofReal (-t)
  have hC0 (t : ℝ) : C t≠0 := norm_ne_zero_iff.1 (by rw [hCnorm];norm_num)
  have hCne (t : ℝ) : C t≠1 :=
    cayley_ne_one (add_I_ne_zero_of_im_nonneg (by simp))
  have hCinv (t : ℝ) : cayleyInv (C t)=-(t:ℂ) :=
    cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (by simp))
  let P (t : ℝ) := u*(C t)⁻¹
  have hPnorm (t : ℝ) : ‖P t‖=1 := by simp [P,norm_mul,norm_inv,hu,hCnorm]
  have hLeft (t : ℝ) : (P t)⁻¹*u=C t := by
    dsimp [P]
    rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel₀ hu0,mul_one]
  have ht : Tendsto (fun t : ℝ=>-(t:ℂ)) atTop (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.1
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [norm_neg,norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have hct : Tendsto C atTop (𝓝 1) := N4_5.tendsto_cayley_cobounded.comp ht
  have hpt : Tendsto P atTop (𝓝 u) := by
    simpa [P] using (hct.inv₀ one_ne_zero).const_mul u
  have hvt : Tendsto (fun t=>(P t)⁻¹*v) atTop (𝓝 (u⁻¹*v)) :=
    (hpt.inv₀ hu0).mul_const v
  have hvne : u⁻¹*v≠1 := by
    intro he
    apply hne
    calc u=u*(u⁻¹*v) := by rw [he,mul_one]
         _=v := by rw [←mul_assoc,mul_inv_cancel₀ hu0,one_mul]
  let b := (cayleyInv (u⁻¹*v)).re
  have hReal : Tendsto (fun t=>(cayleyInv ((P t)⁻¹*v)).re) atTop (𝓝 b) :=
    (continuous_re.tendsto _).comp ((differentiableAt_cayleyInv hvne).continuousAt.tendsto.comp hvt)
  obtain ⟨t,ht,hVt,hAvoid⟩ := ((eventually_gt_atTop (1-b)).and
    ((hReal.eventually_const_lt (show b-1<b by linarith)).and
      (hvt.eventually (isOpen_ne.mem_nhds hvne)))).exists
  let β := (P t).arg
  have hβ : cis β=P t := by
    have hp0 : P t≠0 := norm_ne_zero_iff.1 (by rw [hPnorm];norm_num)
    have h := (N4_2.argOf_arg hp0).2
    rw [hPnorm,ofReal_one,one_mul] at h
    exact h.symm
  let V (w : ℂ) (a : ℝ) := (cis a)⁻¹*w
  have hV (w : ℂ) : Continuous (V w) :=
    ((show Continuous cis from by unfold cis;fun_prop).inv₀ (fun _=>exp_ne_zero _)).mul continuous_const
  have hUβ : V u β≠1 := by rw [V,hβ,hLeft];exact hCne t
  have hVβ : V v β≠1 := by simpa [V,hβ] using hAvoid
  have hCu : ContinuousAt (fun a=>realCoord a u) β :=
    continuous_re.continuousAt.comp ((differentiableAt_cayleyInv hUβ).continuousAt.comp
      (hV u).continuousAt)
  have hCv : ContinuousAt (fun a=>realCoord a v) β :=
    continuous_re.continuousAt.comp ((differentiableAt_cayleyInv hVβ).continuousAt.comp
      (hV v).continuousAt)
  have hOrder : realCoord β u<realCoord β v := by
    rw [realCoord,hβ,hLeft,hCinv,neg_re,ofReal_re]
    change -t<(cayleyInv ((cis β)⁻¹*v)).re
    rw [hβ]
    linarith
  have hEvent := ((hV u).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hUβ)).and
    (((hV v).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hVβ)).and
      (hCu.eventually_lt hCv hOrder))
  obtain ⟨ε,hε,hNear⟩ := Metric.eventually_nhds_iff.1 hEvent
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show β-ε<β+ε by linarith)
  obtain ⟨hUa,hVa,hord⟩ := hNear (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
  exact ⟨a,hUa,hVa,hord⟩

/-- Eligibility for a fixed rational pole is Borel in the two
actual access coordinates. -/
theorem measurableSet_pole_eligible {Ω : Type} [MeasurableSpace Ω]
    {u v : Ω→ℂ} (hu : Measurable u) (hv : Measurable v) (a : ℚ) :
    MeasurableSet {x | (cis (a:ℝ))⁻¹*u x≠1 ∧ (cis (a:ℝ))⁻¹*v x≠1 ∧
      realCoord a (u x)<realCoord a (v x)} := by
  have hm (w : Ω→ℂ) (hw : Measurable w) :
      Measurable (fun x=>realCoord a (w x)) := by
    unfold realCoord cayleyInv
    exact measurable_re.comp ((measurable_const.mul (measurable_const.add (hw.const_mul _))).div
      (measurable_const.sub (hw.const_mul _)))
  exact (measurableSet_eq_fun (hu.const_mul _) measurable_const).compl.inter
    ((measurableSet_eq_fun (hv.const_mul _) measurable_const).compl.inter
      (measurableSet_lt (hm u hu) (hm v hv)))

end IGBlueprint.Lib.N27_5GatePole

#print axioms IGBlueprint.Lib.N27_5GatePole.exists_rational_pole
#print axioms IGBlueprint.Lib.N27_5GatePole.measurableSet_pole_eligible
