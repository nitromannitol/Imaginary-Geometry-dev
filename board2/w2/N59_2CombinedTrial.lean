import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.Hausdorff
import IGBlueprint.Lib.N59_2SobolevFourier
import IGBlueprint.Lib.N59_2CompositionBound
import Mathlib.MeasureTheory.Function.Jacobian
import IGBlueprint.Lib.N59_2LiteralMass
import IGBlueprint.Lib.N59_2ThinTest
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N25_2Pin
import QuantumZipper.Proofs.Complex.BasicsReflection
import Mathlib.Analysis.Analytic.IsolatedZeros
import InteractingSLE.Foundations.Loewner.HullBasic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import IGBlueprint.Lib.N28_3BoundaryRescale
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import IGBlueprint.Lib.N59_2ThinMass
import IGBlueprint.Lib.N28_3SmoothProfiles
import Mathlib.Analysis.Calculus.ContDiff.Bounds

section

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff
namespace IGBlueprint.Lib.N59_2

theorem iterated_fderiv_sq_integrable (g : 𝓢(ℂ,ℂ)) (j : ℕ) :
    Integrable (fun z : ℂ => ‖iteratedFDeriv ℝ j g z‖^2) := by
  have h := g.integrable_pow_mul_iteratedFDeriv volume 0 j
  have hi : Integrable (fun z : ℂ => ‖iteratedFDeriv ℝ j g z‖) := by simpa using h
  let C := SchwartzMap.seminorm ℝ 0 j g
  refine (hi.const_mul C).mono' (((g.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g j z) (norm_nonneg _)

theorem weighted_comp_integral_le {g ψ : 𝓢(ℂ,ℂ)} {f w : ℂ→ℂ} {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hS : tsupport ψ⊆K) (he : EqOn ψ (fun z => w z*g (f z)) U)
    (hf : ContDiffOn ℝ 3 f U) (hw : ContDiffOn ℝ 3 w U)
    (hi : InjOn f K) {D δ : ℝ} (hD : 1≤D) (hδ : 0<δ)
    (hfD : ∀ z∈K,∀ j : ℕ,1≤j → j≤3 → ‖iteratedFDeriv ℝ j f z‖≤D)
    (hwD : ∀ z∈K,∀ j : ℕ,j≤3 → ‖iteratedFDeriv ℝ j w z‖≤D)
    (hdet : ∀ z∈K,δ≤|(fderiv ℝ f z).det|)
    {n : ℕ} (hn : n≤3) :
    (∫ z : ℂ, ‖iteratedFDeriv ℝ n ψ z‖^2) ≤
      ((48*D^4)^2*4/δ)*∑ j : Fin 4,∫ z : ℂ,‖iteratedFDeriv ℝ j.val g z‖^2 := by
  let G (z : ℂ) := ∑ j : Fin 4,‖iteratedFDeriv ℝ j.val g z‖^2
  let C := (48*D^4)^2*4/δ
  have hD0 : 0≤D := le_trans zero_le_one hD
  have hC0 : 0≤C := by dsimp [C]; positivity
  have hG (z : ℂ) : 0≤G z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hGc : Continuous G := continuous_finsetSum _ fun j _ =>
    ((g.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2
  have hGi : Integrable G := integrable_finsetSum _ fun j _ => iterated_fderiv_sq_integrable g j.val
  have hd (z : ℂ) (hz : z∈K) : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt (by norm_num)).hasFDerivAt
  have hpoint (z : ℂ) (hz : z∈K) : ‖iteratedFDeriv ℝ n ψ z‖^2 ≤
      C* (|(fderiv ℝ f z).det| *G (f z)) := by
    have hez : ψ =ᶠ[𝓝 z] fun y => w y*g (f y) := (hU.eventually_mem (hKU hz)).mono (fun y hy => he hy)
    have hb := weighted_comp_derivative_le hU (hKU hz) (g.smooth 3) hf hw hD (hfD z hz) (hwD z hz) hn
    rw [(hez.iteratedFDeriv ℝ n).eq_of_nhds] 
    have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun j => ‖iteratedFDeriv ℝ j.val g (f z)‖) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hc
    have h1 : ‖iteratedFDeriv ℝ n (fun y => w y*g (f y)) z‖^2 ≤ (48*D^4)^2*4*G (f z) := by
      rw [mul_pow] at hb2
      refine hb2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [G,mul_comm (4:ℝ)] using hc) (sq_nonneg (48*D^4))
    calc
      _ ≤ (48*D^4)^2*4*G (f z) := h1
      _ = C*(δ*G (f z)) := by dsimp [C]; field_simp [hδ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdet z hz) (hG _)) hC0
  have hpsi : (∫ z : ℂ, ‖iteratedFDeriv ℝ n ψ z‖^2) =
      ∫ z in K, ‖iteratedFDeriv ℝ n ψ z‖^2 := by
    rw [←integral_indicator hK.measurableSet]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z∈K
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hzero : iteratedFDeriv ℝ n ψ z=0 := by
        by_contra h
        exact hz (hS (support_iteratedFDeriv_subset n h))
      rw [hzero,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  have hder : ContinuousOn (fderiv ℝ f) U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by norm_num))
  have hprod : IntegrableOn (fun z => C*(|(fderiv ℝ f z).det| *G (f z))) K :=
    ((continuousOn_const.mul (((ContinuousLinearMap.continuous_det.continuousOn.comp hder (mapsTo_univ _ _)).abs).mul
      (hGc.continuousOn.comp hf.continuousOn (mapsTo_univ _ _)))).mono hKU).integrableOn_compact hK
  rw [hpsi]
  calc
    _ ≤ ∫ z in K,C*(|(fderiv ℝ f z).det| *G (f z)) :=
      integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hprod
        ((ae_restrict_iff' hK.measurableSet).mpr (ae_of_all _ hpoint))
    _ = C*∫ z in f '' K,G z := by
      rw [integral_const_mul,integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
        (fun z hz => (hd z hz).hasFDerivWithinAt) hi G]
      rfl
    _ ≤ C*∫ z,G z := mul_le_mul_of_nonneg_left (setIntegral_le_integral hGi (ae_of_all _ hG)) hC0
    _ = _ := by rw [show (∫ z,G z)=∑ j : Fin 4,∫ z : ℂ,‖iteratedFDeriv ℝ j.val g z‖^2 from
      integral_finsetSum _ (fun j _ => iterated_fderiv_sq_integrable g j.val)]

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2

private def sobolevSq (s : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ ξ : ℂ, (1 + ‖ξ‖^2)^s *
    ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2

private def thinTest (Φ : PlaneTest) (n : ℕ) (z : ℂ) :=
  let a := (2 : ℝ)^n
  a * Φ (z.re + ↑(a*z.im)*Complex.I)

private def boundaryValue {U : Window} (h : Fld U) (I : Set ℝ) (b : ℝ) :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ H → Complex.re '' K ⊆ I →
    ∀ Φ : ℕ → PlaneTest, (∀ n, tsupport (Φ n) ⊆ K) →
      (∃ c, ∀ n, sobolevSq 3 (Φ n) ≤ c) →
      (∀ᶠ n in atTop, tsupport (thinTest (Φ n) n) ⊆ points U) ∧
      Tendsto (fun n =>
        h (asTest U (thinTest (Φ n) n)) - b * ∫ z : ℂ, (Φ n) z) atTop (𝓝 0)

/-- Readings on nested charts are unique on any nonempty common open interval. -/
theorem boundary_value_nested_unique {U V : Window} {h : Fld U} {g : Fld V}
    (hVU : V≤U) (hg : g=restrictField V h) {J I₁ I₂ : Set ℝ}
    (hJ : IsOpen J) (hN : J.Nonempty) (hJ₁ : J⊆I₁) (hJ₂ : J⊆I₂)
    {a b : ℝ} (ha : boundaryValue h I₁ a) (hb : boundaryValue g I₂ b) : a=b := by
  obtain ⟨K,hK,hKH,hKJ,φ,hφ,hφm⟩ := literal_mass_one hJ hN
  obtain ⟨hsU,h1⟩ := ha K hK hKH (hKJ.trans hJ₁) (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩
  obtain ⟨hsV,h2⟩ := hb K hK hKH (hKJ.trans hJ₂) (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩
  simp only [hφm,mul_one] at h1 h2
  have hEq : ∀ᶠ n : ℕ in atTop, g (asTest V (thinTest φ n))=
      h (asTest U (thinTest φ n)) := by
    filter_upwards [hsU,hsV] with n hnU hnV
    rw [hg,N2_3R.restrictField_apply hVU]
    congr 1
    ext z
    rw [N2_3R.asTest_eq hVU]
    simp only [N2_3R.incl,TestFunction.monoCLM_apply]
    exact (thin_asTest_apply φ (d:=(2:ℝ)^n) (by positivity) hnV z).trans
      (thin_asTest_apply φ (d:=(2:ℝ)^n) (by positivity) hnU z).symm
  have h2' := h2.congr' (hEq.mono fun n hn => congrArg (fun v : ℝ => v-b) hn)
  exact literal_constant_unique h1 h2'

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open QuantumZipper

/-- A holomorphic injective chart cannot collapse a real interval to a
single boundary point, even when that point is not real. -/
theorem no_constant_boundary_interval {F : ℂ→ℂ} {x r : ℝ} (hr : 0<r)
    (hd : DifferentiableOn ℂ F (H∩ball (x:ℂ) r))
    (hi : InjOn F (H∩ball (x:ℂ) r))
    (hc : ContinuousOn F (Hbar∩ball (x:ℂ) r)) {p : ℂ}
    (he : ∀ z∈ball (x:ℂ) r,z.im=0 → F z=p) : False := by
  let g := fun z => F z-p
  obtain ⟨G,hGd,hGe,hGsym⟩ := CA.exists_reflection_extension (hd.sub_const p) (hc.sub continuousOn_const)
    (fun z hz hz0 => by simp [g,he z hz hz0])
  have hx : (x:ℂ)∈ball (x:ℂ) r := mem_ball_self hr
  have hclose : (x:ℂ)∈closure {z∈ball (x:ℂ) r | G z=(0:ℂ) ∧ z≠(x:ℂ)} := by
    let T := Complex.ofReal '' (Ioo x (x+r))
    have hxc : x∈closure (Ioo x (x+r)) := by
      rw [closure_Ioo (by linarith : x≠x+r)]
      exact ⟨le_rfl,by linarith⟩
    have hcT : (x:ℂ)∈closure T := Complex.continuous_ofReal.continuousAt.continuousWithinAt.mem_closure_image hxc
    apply closure_mono _ hcT
    rintro _ ⟨t,ht,rfl⟩
    have htB : (t:ℂ)∈ball (x:ℂ) r := by
      rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.2 ht.1)]
      linarith [ht.2]
    refine ⟨htB,?_,fun h => ht.1.ne' (Complex.ofReal_injective h)⟩
    rw [hGe ⟨by simp [Hbar],htB⟩]
    simp [g,he _ htB (by simp)]
  have hZero : EqOn G (fun _ => (0:ℂ)) (ball (x:ℂ) r) :=
    (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure analyticOnNhd_const
      (convex_ball _ _).isPreconnected hx (by
        apply closure_mono _ hclose
        intro z hz
        exact ⟨hz.2.1,hz.2.2⟩)
  let z : ℂ := (x:ℂ)+(r/2:ℝ)*I
  let w : ℂ := (x:ℂ)+(r/3:ℝ)*I
  have hz : z∈H∩ball (x:ℂ) r := by
    refine ⟨?_,?_⟩
    · change 0<z.im
      simp [z,hr]
    · rw [mem_ball,dist_eq_norm]
      simp [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] <;> linarith
  have hw : w∈H∩ball (x:ℂ) r := by
    refine ⟨?_,?_⟩
    · change 0<w.im
      simp [w,hr]
    · rw [mem_ball,dist_eq_norm]
      simp [w,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] <;> linarith
  have hgz := hZero hz.2
  have hgw := hZero hw.2
  rw [hGe ⟨(show 0<z.im from hz.1).le,hz.2⟩] at hgz
  rw [hGe ⟨(show 0<w.im from hw.1).le,hw.2⟩] at hgw
  have heq := hi hz hw ((sub_eq_zero.1 hgz).trans (sub_eq_zero.1 hgw).symm)
  have hh := congrArg Complex.im heq
  simp [z,w] at hh
  linarith

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A compact connected continuation in the closed half-plane can be pushed
slightly upwards, preserving clearance from the old trace. Its initial
interior point therefore lies in the unbounded component whenever the
continuation reaches beyond a ball containing the old trace. -/
theorem continuation_reaches_exterior {A C : Set ℂ} (hA : IsClosed A)
    (hC : IsCompact C) (hCc : IsPreconnected C) (hdis : Disjoint C A)
    (hCH : C⊆Hbar) {R : ℝ} (hR : 0<R) (hAR : A⊆ball 0 R)
    {p q : ℂ} (hp : p∈C) (hpH : p∈H) (hq : q∈C) (hqR : R<‖q‖) :
    p∈H\fillH A := by
  obtain ⟨r,hr,hrd⟩ := Metric.exists_pos_forall_lt_edist hC hA hdis
  let d : ℝ := min (r:ℝ) (‖q‖-R)/2
  have hd : 0<d := div_pos (lt_min (by exact_mod_cast hr) (sub_pos.2 hqR)) (by norm_num)
  have hdr : d<(r:ℝ) := by dsimp [d]; linarith [min_le_left (r:ℝ) (‖q‖-R)]
  have hdR : d<‖q‖-R := by dsimp [d]; linarith [min_le_right (r:ℝ) (‖q‖-R)]
  have hclear (x : ℂ) (hx : x∈C) (y : ℂ) (hy : ‖y-x‖≤d) : y∉A := by
    intro hyA
    have h := hrd x hx y hyA
    rw [edist_dist,dist_comm,dist_eq_norm] at h
    have he : ENNReal.ofReal (‖y-x‖)≤(r:ℝ≥0∞) :=
      by simpa using ENNReal.ofReal_le_ofReal (hy.trans hdr.le)
    exact (not_lt_of_ge he) h
  let T := (fun x : ℂ => x+(d:ℂ)*I) '' C
  let J := (fun t : ℝ => p+(t:ℂ)*I) '' Icc 0 d
  have hT : IsPreconnected T := hCc.image _ (continuous_id.add continuous_const).continuousOn
  have hJ : IsPreconnected J := isPreconnected_Icc.image _ (by fun_prop)
  have hTJ : (T∩J).Nonempty := ⟨p+(d:ℂ)*I,⟨p,hp,rfl⟩,⟨d,⟨hd.le,le_rfl⟩,rfl⟩⟩
  have hsub : T∪J⊆H\A := by
    rintro y (⟨x,hx,rfl⟩|⟨t,ht,rfl⟩)
    · refine ⟨?_,hclear x hx _ ?_⟩
      · change 0<(x+(d:ℂ)*I).im
        simp only [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
        exact add_pos_of_nonneg_of_pos (hCH hx) hd
      · rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    · refine ⟨?_,hclear p hp _ ?_⟩
      · change 0<(p+(t:ℂ)*I).im
        simp only [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
        exact add_pos_of_pos_of_nonneg hpH ht.1
      · rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact ht.2
  have hpJ : p∈J := ⟨0,⟨le_rfl,hd.le⟩,by simp⟩
  have hqT : q+(d:ℂ)*I∈T := ⟨q,hq,rfl⟩
  have hqfar : R<‖q+(d:ℂ)*I‖ := by
    have hh := norm_sub_norm_le q (q+(d:ℂ)*I)
    rw [show q-(q+(d:ℂ)*I)= -((d:ℂ)*I) by ring,norm_neg,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at hh
    linarith
  have hcomp := (IsPreconnected.union' hTJ hT hJ).subset_connectedComponentIn (Or.inr hpJ) hsub (Or.inl hqT)
  have hqcomp : ¬ Bornology.IsBounded (connectedComponentIn (H\A) (q+(d:ℂ)*I)) :=
    by
      have hqmem := mem_connectedComponentIn_of_le_norm hR hAR
        (hsub (Or.inl hqT)).1 hqfar.le
      change ¬ Bornology.IsBounded (connectedComponentIn (QuantumZipper.H\A) (q+(d:ℂ)*I))
      rw [←connectedComponentIn_eq hqmem]
      exact not_isBounded_connectedComponentIn_of_lt hR hAR
  have hpcomp : ¬ Bornology.IsBounded (connectedComponentIn (H\A) p) := by
    rw [connectedComponentIn_eq hcomp]
    exact hqcomp
  refine ⟨hpH,?_⟩
  intro h
  rw [fillH,hA.closure_eq] at h
  exact h.2.elim (fun h => (disjoint_left.1 hdis hp h)) hpcomp

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
noncomputable section
open Set Function Topology Complex
open scoped ContDiff
namespace IGBlueprint.Lib.N59_2

open N28_3

theorem verticalScale_mul {r s : ℝ} (hr : r≠0) (hs : s≠0) (z : ℂ) :
    verticalScale r hr (verticalScale s hs z)=verticalScale (r*s) (mul_ne_zero hr hs) z := by
  apply Complex.ext <;> simp [mul_assoc]

theorem verticalScale_one (z : ℂ) : verticalScale 1 one_ne_zero z=z := by
  apply Complex.ext <;> simp

/-- Exact directional derivatives of the rescaled holomorphic chart.
Every vertical direction introduces a factor of the strip height. -/
theorem rescaled_chart_derivative {F : ℂ→ℂ} {r : ℝ} (hr : r≠0) (z : ℂ) (n : ℕ)
    (hF : ContDiffAt ℂ n F (verticalScale r hr z)) (m : Fin n→ℂ) :
    iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr) (F (verticalScale r hr w))) z m =
      verticalScale r⁻¹ (inv_ne_zero hr) ((∏ j, verticalScale r hr (m j))*iteratedDeriv n F (verticalScale r hr z)) := by
  let E := verticalScale r hr
  let E' := verticalScale r⁻¹ (inv_ne_zero hr)
  change iteratedFDeriv ℝ n (E' ∘ (F ∘ E)) z m = _
  rw [E'.iteratedFDeriv_comp_left]
  have he := E.iteratedFDerivWithin_comp_right F (s:=univ) uniqueDiffOn_univ (x:=z) (mem_univ _) n
  simp only [preimage_univ,iteratedFDerivWithin_univ] at he
  rw [he]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h := hF.restrictScalars_iteratedFDeriv (𝕜:=ℝ)
  rw [←h]
  simp only [Function.comp_apply,ContinuousMultilinearMap.coe_restrictScalars,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,smul_eq_mul]
  rfl

theorem verticalScale_norm_le {r : ℝ} (hr : 0<r) (hr1 : r≤1) (z : ℂ) :
    ‖verticalScale r hr.ne' z‖≤‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [←normSq_eq_norm_sq,←normSq_eq_norm_sq,normSq_apply,normSq_apply]
  simp only [verticalScale_re,verticalScale_im]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul hr1 hr1 hr.le zero_le_one) (sq_nonneg z.im)
  nlinarith

theorem verticalScale_inv_norm_le {r : ℝ} (hr : 0<r) (hr1 : r≤1) (z : ℂ) :
    ‖verticalScale r⁻¹ (inv_ne_zero hr.ne') z‖≤r⁻¹*‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow,←normSq_eq_norm_sq,←normSq_eq_norm_sq,normSq_apply,normSq_apply]
  simp only [verticalScale_re,verticalScale_im]
  have hi : (1:ℝ)≤r⁻¹ := (one_le_inv₀ hr).2 hr1
  have h := mul_le_mul_of_nonneg_right (mul_le_mul hi hi zero_le_one (by positivity)) (sq_nonneg z.re)
  nlinarith

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
noncomputable section
open Set Function Topology Complex
open scoped ContDiff
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- The apparent inverse-height singularity in a rescaled holomorphic
chart is removed by the vanishing of its pure horizontal imaginary
derivatives at the real interval. -/
theorem rescaled_chart_derivative_bound {F : ℂ→ℂ} {r M : ℝ}
    (hr : 0<r) (hr1 : r≤1) (hM : 0≤M) (z : ℂ) (n : ℕ)
    (hF : ContDiffAt ℂ n F (verticalScale r hr.ne' z))
    (hA : ‖iteratedDeriv n F (verticalScale r hr.ne' z)‖≤M)
    (hIm : |(iteratedDeriv n F (verticalScale r hr.ne' z)).im|≤r*M*|z.im|) :
    ‖iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr.ne') (F (verticalScale r hr.ne' w))) z‖≤
      (2:ℝ)^n*M*(1+|z.im|) := by
  let a := iteratedDeriv n F (verticalScale r hr.ne' z)
  let m (e : Fin n→Fin 2) (j : Fin n) : ℂ := if e j=0 then 1 else I
  let C := M*(1+|z.im|)
  have hb (e : Fin n→Fin 2) :
      ‖iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr.ne') (F (verticalScale r hr.ne' w))) z (m e)‖≤C := by
    rw [rescaled_chart_derivative hr.ne' z n hF]
    change ‖verticalScale r⁻¹ (inv_ne_zero hr.ne') ((∏ j,verticalScale r hr.ne' (m e j))*a)‖≤C
    by_cases he : ∀ j,e j=0
    · have hp : (∏ j,verticalScale r hr.ne' (m e j))=1 := by
        apply Finset.prod_eq_one
        intro j hj
        simp [m,he j,verticalScale]
      rw [hp,one_mul]
      change ‖(a.re:ℂ)+(r⁻¹*a.im:ℝ)*I‖≤C
      have hh := norm_add_le (a.re:ℂ) ((r⁻¹*a.im:ℝ)*I)
      rw [norm_real,Real.norm_eq_abs,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.2 hr)] at hh
      have him := mul_le_mul_of_nonneg_left hIm (by positivity : 0≤r⁻¹)
      have him' : r⁻¹*|a.im|≤M*|z.im| := by
        convert him using 1
        field_simp [hr.ne']
      exact hh.trans (by dsimp [C]; nlinarith [(abs_re_le_norm a).trans hA])
    · push_neg at he
      obtain ⟨j₀,hj₀⟩ := he
      have hj (j : Fin n) : ‖verticalScale r hr.ne' (m e j)‖≤1 := by
        by_cases hj : e j=0
        · simp [m,hj,verticalScale]
        · simpa [m,hj,verticalScale,abs_of_pos hr] using hr1
      have hp : ‖∏ j,verticalScale r hr.ne' (m e j)‖≤r := by
        rw [norm_prod,←Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
        have h1 : (∏ j ∈ Finset.univ.erase j₀,‖verticalScale r hr.ne' (m e j)‖)≤1 :=
          Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hj j)
        have h2 : ‖verticalScale r hr.ne' (m e j₀)‖=r := by simp [m,hj₀,verticalScale,abs_of_pos hr]
        rw [h2]
        exact mul_le_of_le_one_left hr.le h1
      have h := verticalScale_inv_norm_le hr hr1 ((∏ j,verticalScale r hr.ne' (m e j))*a)
      rw [norm_mul] at h
      have hb := mul_le_mul_of_nonneg_left (mul_le_mul hp hA (norm_nonneg _) hr.le) (by positivity : 0≤r⁻¹)
      have hbound : r⁻¹*(r*M)=M := by field_simp [hr.ne']
      rw [hbound] at hb
      exact h.trans (hb.trans (by dsimp [C]; nlinarith [mul_nonneg hM (abs_nonneg z.im)]))
  calc
    _ ≤ ∑ e : Fin n→Fin 2,‖iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr.ne') (F (verticalScale r hr.ne' w))) z (m e)‖ :=
      multilinear_norm_basis_sum _
    _ ≤ ∑ _e : Fin n→Fin 2,C := Finset.sum_le_sum fun e _ => hb e
    _ = _ := by
      simp [C,Finset.sum_const,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
noncomputable section
open Set Complex
namespace IGBlueprint.Lib.N59_2

/-- A reflected real boundary derivative has imaginary part of order
strip height, with the bound supplied by its next complex derivative. -/
theorem imaginary_vertical_bound {G : ℂ→ℂ} {x y M : ℝ}
    (hreal : (G (x:ℂ)).im=0)
    (hd : ∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℂ G ((x:ℂ)+(t*y:ℝ)*I))
    (hM : ∀ t∈Icc (0:ℝ) 1,‖deriv G ((x:ℂ)+(t*y:ℝ)*I)‖≤M) :
    |(G ((x:ℂ)+(y:ℝ)*I)).im|≤M*|y| := by
  let F (t : ℝ) := G ((x:ℂ)+(t*y:ℝ)*I)
  let D (t : ℝ) := deriv G ((x:ℂ)+(t*y:ℝ)*I)*((y:ℂ)*I)
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have hp : HasDerivAt (fun u : ℝ => (x:ℂ)+(u*y:ℝ)*I) ((y:ℂ)*I) t := by
      convert (((hasDerivAt_id t).mul_const y).ofReal_comp.mul_const I).const_add (x:ℂ) using 1 <;> simp
    exact (hd t ht).hasDerivAt.comp t hp
  have hB (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖D t‖≤M*|y| := by
    dsimp [D]
    rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM t (Ico_subset_Icc_self ht)) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hD t ht).hasDerivWithinAt) hB 1 ⟨zero_le_one,le_rfl⟩
  have hs : |(F 1).im|≤‖F 1-F 0‖ := by
    have h := abs_im_le_norm (F 1-F 0)
    simpa [F,sub_im,hreal] using h
  exact hs.trans (by simpa [F] using h)

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- Undo a vertical thin-test scaling on an actual compact smooth test. -/
def rescaleTest {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) : PlaneTest := by
  let f (z : ℂ) := d⁻¹*φ (verticalScale d⁻¹ (inv_ne_zero hd.ne') z)
  have hdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    contDiff_const.mul (φ.contDiff.comp (verticalScale d⁻¹ (inv_ne_zero hd.ne')).toContinuousLinearMap.contDiff)
  let K := verticalScale d hd.ne' '' tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport.image (verticalScale d hd.ne').continuous
  have hs : Function.support f⊆K := by
    intro z hz
    refine ⟨verticalScale d⁻¹ (inv_ne_zero hd.ne') z,subset_tsupport _ (fun h => hz (by change d⁻¹*φ (verticalScale d⁻¹ (inv_ne_zero hd.ne') z)=0; rw [h,mul_zero])),?_⟩
    rw [verticalScale_mul,mul_inv_cancel₀ hd.ne',verticalScale_one]
  exact ⟨f,hdiff,hK.of_isClosed_subset isClosed_closure (closure_minimal hs hK.isClosed),subset_univ _⟩

theorem rescaleTest_apply {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) (z : ℂ) :
    rescaleTest φ hd z=d⁻¹*φ (verticalScale d⁻¹ (inv_ne_zero hd.ne') z) := rfl

theorem rescaleTest_thin {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) (z : ℂ) :
    d*rescaleTest φ hd ((z.re:ℂ)+(d*z.im:ℝ)*I)=φ z := by
  change d*rescaleTest φ hd (verticalScale d hd.ne' z)=φ z
  rw [rescaleTest_apply,verticalScale_mul,inv_mul_cancel₀ hd.ne',verticalScale_one,
    ←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]

theorem rescaleTest_mass {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) :
    (∫ z : ℂ,rescaleTest φ hd z)=∫ z : ℂ,φ z := by
  rw [←thin_mass (rescaleTest φ hd) hd]
  exact integral_congr_ae (ae_of_all _ (rescaleTest_thin φ hd))

theorem rescaleTest_support {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) :
    tsupport (rescaleTest φ hd)⊆verticalScale d hd.ne' '' tsupport φ := by
  apply closure_minimal
  · intro z hz
    refine ⟨verticalScale d⁻¹ (inv_ne_zero hd.ne') z,subset_tsupport _ (fun h => hz (by rw [rescaleTest_apply,h,mul_zero])),?_⟩
    rw [verticalScale_mul,mul_inv_cancel₀ hd.ne',verticalScale_one]
  · exact (φ.hasCompactSupport.image (verticalScale d hd.ne').continuous).isClosed

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace IGBlueprint.Lib.N59_2

/-- A smooth chart on an open neighborhood of a compact parameter-spatial
set has uniformly bounded derivatives in the spatial variable. -/
theorem compact_parameter_derivatives {F : ℝ×ℂ→ℂ} {O S : Set (ℝ×ℂ)}
    (hO : IsOpen O) (hS : IsCompact S) (hSO : S⊆O) (hF : ContDiffOn ℝ ∞ F O)
    (n : ℕ) :
    ∃ D≥0,∀ t z,(t,z)∈S → ‖iteratedFDeriv ℝ n (fun w => F (t,w)) z‖≤D := by
  obtain ⟨δ,hδ,hδO⟩ := hS.exists_cthickening_subset_open hO hSO
  -- Choose the cutoff equal to one on a neighborhood, not only on S.
  obtain ⟨δ',hδ',hδ'S⟩ := hS.exists_cthickening_subset_open
    (Metric.isOpen_thickening (δ:=δ) (E:=S)) (Metric.self_subset_thickening hδ S)
  let K := Metric.cthickening δ' S
  have hK : IsCompact K := hS.cthickening
  obtain ⟨η,hη,-,hηsupp,hη1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n:=(⊤:ℕ∞)) (Metric.isOpen_thickening (δ:=δ) (E:=S)) hK.isClosed hδ'S
  have hηO : tsupport η⊆O := by
    rw [tsupport,hηsupp]
    exact (Metric.closure_thickening_subset_cthickening δ S).trans hδO
  let G (p : ℝ×ℂ) := (η p:ℂ)*F p
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p∈O
    · exact ((Complex.ofRealCLM.contDiff.comp hη).contDiffOn.mul hF).contDiffAt (hO.mem_nhds hp)
    · have hzero : G =ᶠ[𝓝 p] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun hp' => hp (hηO hp'))] with q hq
        simp [G,image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  obtain ⟨D,hD⟩ := (hS.image (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top))).isBounded.exists_norm_le
  refine ⟨max D 0,le_max_right _ _,fun t z hz => ?_⟩
  have hloc : (fun w => F (t,w)) =ᶠ[𝓝 z] fun w => G (t,w) := by
    have hS' : (t,z)∈Metric.thickening δ' S := Metric.self_subset_thickening hδ' S hz
    have hmem : ∀ᶠ w in 𝓝 z,(t,w)∈Metric.thickening δ' S :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually_mem
        (Metric.isOpen_thickening.mem_nhds hS')
    filter_upwards [hmem] with w hw
    have he := (hη1 (t,w)).1 (Metric.thickening_subset_cthickening _ _ hw)
    simp [G,he]
  rw [(hloc.iteratedFDeriv ℝ n).eq_of_nhds]
  let J := ContinuousLinearMap.inr ℝ ℝ ℂ
  have hshift : ContDiff ℝ ∞ (fun p : ℝ×ℂ => G (p+(t,0))) := hG.comp (contDiff_id.add contDiff_const)
  have he : (fun w => G (t,w))=(fun p : ℝ×ℂ => G (p+(t,0)))∘J := by
    funext w
    simp [J]
  rw [he,J.iteratedFDeriv_comp_right hshift z (by exact_mod_cast le_top),iteratedFDeriv_comp_add_right]
  simp only [J,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
  have hJ : ‖J‖≤1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ
  have hprod : (∏ _ : Fin n,‖J‖)≤1 := by
    rw [Finset.prod_const,Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hJ
  calc
    _ ≤ ‖iteratedFDeriv ℝ n G (t,z)‖*(∏ _ : Fin n,‖J‖) :=
      (iteratedFDeriv ℝ n G (t,z)).norm_compContinuousLinearMap_le _
    _ ≤ max D 0*1 := mul_le_mul ((hD _ (mem_image_of_mem _ hz)).trans (le_max_left _ _)) hprod (by positivity) (le_max_right _ _)
    _ = _ := mul_one _

end IGBlueprint.Lib.N59_2
end

section

set_option autoImplicit false
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N59_2

/-- A continuous chart injective on a compact arc and locally injective at
each point of the arc is injective on some open neighborhood of the arc. -/
theorem exists_injOn_thickening {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f : X→Y} (hK : IsCompact K) (hi : InjOn f K)
    (hc : ∀ x∈K,ContinuousAt f x)
    (hloc : ∀ x∈K,∃ U∈𝓝 x,InjOn f U) :
    ∃ r>0, InjOn f (Metric.thickening r K) := by
  let B : Set (X×X) := {p | p.1≠p.2 ∧ f p.1=f p.2}
  have havoid : K×ˢK⊆(closure B)ᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_compl_iff]
    by_cases h : x=y
    · subst y
      obtain ⟨U,hU,hUi⟩ := hloc x hx
      have hn : U×ˢU∈𝓝 (x,x) := by
        rw [nhds_prod_eq]
        exact prod_mem_prod hU hU
      intro hcl
      obtain ⟨⟨u,v⟩,⟨hu,hv⟩,huv⟩ := mem_closure_iff_nhds.1 hcl _ hn
      exact huv.1 (hUi hu hv huv.2)
    · have hne : f x≠f y := fun e => h (hi hx hy e)
      have hcont : ContinuousAt (fun p : X×X => (f p.1,f p.2)) (x,y) :=
        ((hc x hx).comp continuous_fst.continuousAt).prodMk ((hc y hy).comp continuous_snd.continuousAt)
      have hn : ∀ᶠ p in 𝓝 (x,y),f p.1≠f p.2 :=
        hcont.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds hne)
      intro hcl
      obtain ⟨p,hpne,hpB⟩ := mem_closure_iff_nhds.1 hcl _ hn
      exact hpne hpB.2
  obtain ⟨r,hr,hrsub⟩ := (hK.prod hK).exists_cthickening_subset_open isClosed_closure.isOpen_compl havoid
  refine ⟨r,hr,fun x hx y hy he => ?_⟩
  obtain ⟨x₀,hx₀,hdx⟩ := mem_thickening_iff.1 hx
  obtain ⟨y₀,hy₀,hdy⟩ := mem_thickening_iff.1 hy
  have hp : (x,y)∈Metric.thickening r (K×ˢK) :=
    mem_thickening_iff.2 ⟨(x₀,y₀),⟨hx₀,hy₀⟩,by rw [Prod.dist_eq,max_lt_iff]; exact ⟨hdx,hdy⟩⟩
  by_contra hne
  exact hrsub (Metric.thickening_subset_cthickening r _ hp) (subset_closure ⟨hne,he⟩)

end IGBlueprint.Lib.N59_2
end
