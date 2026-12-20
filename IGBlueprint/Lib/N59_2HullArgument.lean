import IGBlueprint.Lib.N59_2HullDerivative
import QuantumZipper.Proofs.Complex.HoloLog
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N59_2
open IGBlueprint InteractingSLE

/-- The far half-annulus is a single connected component. This uses
the existing vertical-ray connectivity theorem for compact exclusions. -/
theorem far_half_preconnected {R : ℝ} (hR : 0<R) :
    IsPreconnected {z : ℂ | z∈H ∧ R<‖z‖} := by
  let U : Set ℂ := {z | z∈H ∧ R<‖z‖}
  let C := closedBall (0:ℂ) R
  let p := ((R+1:ℝ):ℂ)*I
  have hp : p∈U := by
    change 0<p.im ∧ R<‖p‖
    constructor
    · dsimp [p]
      simp only [mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero]
      linarith
    · dsimp [p]
      rw [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<R+1)]
      linarith
  have hU : U=H\C := by
    ext z
    simp [U,C,mem_closedBall,dist_zero_right,not_le]
  have he : U⊆connectedComponentIn U p := by
    intro z hz
    let B := (R+‖z‖)/2
    have hB : R<B := by dsimp [B]; linarith [hz.2]
    have hB0 : 0<B := hR.trans hB
    have hCB : C⊆ball (0:ℂ) B := closedBall_subset_ball hB
    have hzB : B≤‖z‖ := by dsimp [B]; linarith [hz.2]
    have hzC := mem_connectedComponentIn_of_le_norm hB0 hCB hz.1 hzB
    let q : ℂ := ((B+1:ℝ):ℂ)*I
    let S : Set ℂ := {w | R<w.im}
    have hS : IsPreconnected S := (convex_halfSpace_gt Complex.imLm.isLinear R).isPreconnected
    have hSp : p∈S := by simp [S,p]
    have hSq : q∈S := by simp [S,q]; linarith
    have hSU : S⊆U := by
      intro w hw
      exact ⟨show 0<w.im from hR.trans hw, hw.trans_le ((le_abs_self _).trans (abs_im_le_norm w))⟩
    have hqC := hS.subset_connectedComponentIn hSp hSU hSq
    rw [connectedComponentIn_eq hqC,hU]
    exact hzC
  have hE := he.antisymm (connectedComponentIn_subset U p)
  change IsPreconnected U
  rw [hE]
  exact isPreconnected_connectedComponentIn

/-- A compact filled history has a logarithm of its mapping-out derivative
normalized to the principal branch near infinity. -/
theorem hull_calibrated_log {K : Set ℂ} {g : ℂ→ℂ} (hK : IsHPHull K) (hg : IsMapOut K g) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L ((H \ K)) ∧
      (∀ z ∈ (H \ K), exp (L z) = deriv g z) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, R < ‖z‖ → L z = log (deriv g z)) := by
  have hne (z : ℂ) (hz : z ∈ (H \ K)) : deriv g z ≠ 0 := by
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn hK.isOpen hg.1.1 hg.1.2.injOn hz
  have hoc := hK.isOpen
  have hdiff : DifferentiableOn ℂ (deriv g) ((H \ K)) := by
    exact hg.1.1.deriv hK.isOpen
  have hconn : IsPreconnected ((H \ K)) := by
    exact hK.isConnected.isPreconnected
  have hcomp : ∀ z ∉ (H \ K), ¬ Bornology.IsBounded (connectedComponentIn ((H \ K))ᶜ z) := by
    exact fun z => not_isBounded_connectedComponentIn_compl_of_isSimplyConnected hK.isOpen hK.2.2.2
  obtain ⟨L,hL,hLe⟩ := QuantumZipper.CA.Homology.exists_holo_log hoc hconn hcomp _ hdiff hne
  obtain ⟨B,hB,hest⟩ := hull_deriv_decay hK hg (ε := 1/2) (by norm_num)
  let R := max B 1
  let U := {z : ℂ | z ∈ H ∧ R < ‖z‖}
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hU : IsPreconnected U := far_half_preconnected hR
  have hsub : U ⊆ (H \ K) := fun z hz => (hest z hz.1 ((le_max_left _ _).trans hz.2.le)).1
  have hpos (z : ℂ) (hz : z ∈ U) : 0 < (deriv g z).re := by
    have h1 := (hest z hz.1 ((le_max_left _ _).trans hz.2.le)).2
    have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz.2.le
    have h2 : (1/2 : ℝ)/‖z‖ ≤ 1/2 := div_le_self (by norm_num) hz1
    have hh := abs_re_le_norm (deriv g z-1)
    rw [sub_re,one_re,abs_le] at hh
    linarith [hh.1]
  have hlog : ContinuousOn (fun z => log (deriv g z)) U :=
    fun z hz => (continuousAt_clog (Or.inl (hpos z hz))).comp_continuousWithinAt
      (hdiff.continuousOn.mono hsub z hz)
  let z₀ := ((R+1 : ℝ) : ℂ)*I
  have hz₀ : z₀ ∈ U := by
    change 0 < z₀.im ∧ R < ‖z₀‖
    constructor
    · dsimp [z₀]
      rw [mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero]
      linarith
    · dsimp [z₀]
      rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < R+1 by linarith)]
      linarith
  let c := L z₀-log (deriv g z₀)
  have hc : exp c = 1 := by
    dsimp only [c]
    rw [exp_sub,hLe z₀ (hsub hz₀),exp_log (hne z₀ (hsub hz₀)),div_self (hne z₀ (hsub hz₀))]
  let L' := fun z => L z-c
  have hL'e (z : ℂ) (hz : z ∈ (H \ K)) : exp (L' z) = deriv g z := by
    simp [L',exp_sub,hc,hLe z hz]
  have hL'd : DifferentiableOn ℂ L' ((H \ K)) := hL.sub (differentiableOn_const c)
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hEq : EqOn L' (fun z => log (deriv g z)) U := by
    have he : (fun z : U => L' z) = fun z : U => log (deriv g z) :=
      Complex.isCoveringMap_exp.eq_of_comp_eq (hL'd.continuousOn.mono hsub).domRestrict hlog.domRestrict
        (funext fun z => Subtype.ext ((hL'e z (hsub z.2)).trans (exp_log (hne z (hsub z.2))).symm))
        ⟨z₀,hz₀⟩ (by dsimp [L',c]; ring)
    exact fun z hz => congrFun he ⟨z,hz⟩
  exact ⟨L',hL'd,hL'e,R,hR,fun z hz hn => hEq ⟨hz,hn⟩⟩


/-- The compact-hull argument can be chosen continuously, tending to zero
at infinity, without any assumption on a future continuation. -/
theorem hull_argument_exists {K : Set ℂ} {g : ℂ→ℂ} (hK : IsHPHull K) (hg : IsMapOut K g) :
    ∃ α : ℂ→ℝ, Lift (H\K) g α ∧ Tendsto α (cocompact ℂ ⊓ 𝓟 (H\K)) (𝓝 0) := by
  obtain ⟨L,hL,hLe,R,hR,hfar⟩ := hull_calibrated_log hK hg
  have hder : Tendsto (deriv g) (cocompact ℂ ⊓ 𝓟 (H\K)) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S,hS,hest⟩ := hull_deriv_decay hK hg (ε:=ε/2) (by positivity)
    have hnorm : Tendsto norm (cocompact ℂ ⊓ 𝓟 (H\K)) atTop :=
      tendsto_norm_cocompact_atTop.mono_left inf_le_left
    filter_upwards [hnorm.eventually_ge_atTop (max S 1),mem_inf_of_right (mem_principal_self (H\K))] with z hz hze
    have hb := (hest z hze.1 ((le_max_left _ _).trans hz)).2
    rw [dist_eq_norm]
    exact hb.trans_lt ((div_le_self (by positivity) ((le_max_right _ _).trans hz)).trans_lt (by linarith))
  refine ⟨fun z => (L z).im,⟨continuous_im.comp_continuousOn hL.continuousOn,fun z hz => ?_⟩,?_⟩
  · rw [←hLe z hz]
    refine ⟨exp_ne_zero _,?_⟩
    rw [norm_exp,cis,exp_mul_I,ofReal_exp]
    exact exp_eq_exp_re_mul_sin_add_cos _
  · have hnorm : Tendsto norm (cocompact ℂ ⊓ 𝓟 (H\K)) atTop :=
      tendsto_norm_cocompact_atTop.mono_left inf_le_left
    have hlog : Tendsto (fun z => (deriv g z).arg) (cocompact ℂ ⊓ 𝓟 (H\K)) (𝓝 0) := by
      have h := (continuousAt_arg (x:=(1:ℂ)) (by simp [slitPlane])).tendsto.comp hder
      simpa [Function.comp_def] using h
    refine hlog.congr' ?_
    filter_upwards [hnorm.eventually_gt_atTop R,mem_inf_of_right (mem_principal_self (H\K))] with z hz he
    rw [hfar z he.1 hz,log_im]

end IGBlueprint.Lib.N59_2
