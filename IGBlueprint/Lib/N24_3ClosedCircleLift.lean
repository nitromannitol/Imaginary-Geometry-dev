import IGBlueprint.Lib.N24_3ActualRelativePhase
import IGBlueprint.Lib.N24_3CircleOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The closed argument of the actual regular phase supplies an
ordered, degree-one absolute lift of the physical circle access.
The phase is evaluated only in the analytic reflected collar. -/
theorem closed_circle_lift {A : ℂ→ℂ} {b : ℂ→ℝ} {r : ℝ}
    (hr : 0< r) (hr1 : r<1)
    (hA : DifferentiableOn ℂ A {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hAi : InjOn A {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hne : ∀ z∈{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}, A z≠0)
    (hunit : ∀ q,‖q‖=1→‖A q‖=1)
    (hinside : ∀ z, r<‖z‖→‖z‖<1→‖A z‖<1)
    (hb : ContinuousOn b (D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}))
    (hArg : ∀ z∈D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},ArgOf (b z) ((A z/z)^2/deriv A z)) :
    let ell := fun x : ℝ=>x+closedArgument b (cis x)
    Continuous ell ∧ (∀ x,cis (ell x)=A (cis x)) ∧
    (∀ x,ell (x+fullTurn)=ell x+fullTurn) ∧ StrictMono ell := by
  let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hV0 (z : ℂ) (hz : z∈V) : z≠0 := norm_pos_iff.1 (hr.trans hz.1)
  have hdn (z : ℂ) (hz : z∈V) : deriv A z≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hV hA hAi hz
  let P (z : ℂ) := (A z/z)^2/deriv A z
  have hP : DifferentiableOn ℂ P V :=
    ((hA.div differentiableOn_id hV0).pow 2).div (hA.deriv hV) hdn
  have hPn (z : ℂ) (hz : z∈V) : P z≠0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (hne z hz) (hV0 z hz))) (hdn z hz)
  obtain ⟨hbc,hbArg⟩ := closedArgument_spec hV hP hPn hb hArg
  have hqV (q : ℂ) (hq : ‖q‖=1) : q∈V := by
    change r<‖q‖ ∧ ‖q‖< r⁻¹
    rw [hq]
    exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
  have hstretch (q : ℂ) (hq : ‖q‖=1) : ∃ d : ℝ,0< d∧deriv A q=(d:ℂ)*(A q/q) := by
    apply oriented_circle_stretch hq (hunit q hq) (hA.differentiableAt (hV.mem_nhds (hqV q hq))) (hdn q (hqV q hq))
    · exact Eventually.of_forall fun u=>hunit _ (by rw [norm_mul,hq,norm_cis,one_mul])
    · have hc : ContinuousAt (fun u : ℝ=>(u:ℂ)*q) 1 :=
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
      have hv := hc.eventually (hV.mem_nhds (by simpa using hqV q hq))
      filter_upwards [nhdsWithin_le_nhds hv,self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu hu1 hu0
      have huNorm : ‖(u:ℂ)*q‖=u := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu0,hq,mul_one]
      exact (hinside _ hu.1 (by rw [huNorm];exact hu1)).le
  intro ell
  have hcis : Continuous cis := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hcisV : MapsTo cis univ (closure D∩V) := fun x _=>
    ⟨N20_2.mem_closure_D (norm_cis x),hqV _ (norm_cis x)⟩
  have hell : Continuous ell := by
    dsimp only [ell]
    exact continuous_id.add
      (continuousOn_univ.1 (hbc.comp hcis.continuousOn hcisV))
  have hphase (x : ℝ) : cis (ell x)=A (cis x) := by
    obtain ⟨d,hd,hder⟩ := hstretch _ (norm_cis x)
    have h := combined_phase_boundary (norm_cis x) (hunit _ (norm_cis x)) hd hder
      (hbArg _ (hcisV (mem_univ x)))
    dsimp [ell]
    rw [N21_2.cis_add,h,mul_comm]
    exact div_mul_cancel₀ _ (show cis x≠0 from Complex.exp_ne_zero _)
  have hturn (x : ℝ) : ell (x+fullTurn)=ell x+fullTurn := by
    dsimp [ell]
    rw [show cis (x+fullTurn)=cis x by unfold fullTurn;exact N74_1Full.cis_add_two_pi x]
    ring
  have hpos (x : ℝ) : 0< deriv ell x := by
    obtain ⟨d,hd,hder⟩ := hstretch _ (norm_cis x)
    rw [(circle_lift_derivative hell (fun x=>(hphase x).symm)
      (hA.differentiableAt (hV.mem_nhds (hqV _ (norm_cis x)))) hder).deriv]
    exact hd
  exact ⟨hell,hphase,hturn,strictMono_of_deriv_pos hpos⟩

end IGBlueprint.Lib.N24_3
