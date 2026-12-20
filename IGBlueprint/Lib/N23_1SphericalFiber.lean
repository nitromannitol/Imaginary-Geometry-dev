import IGBlueprint.Lib.N23_1BoundaryNull
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.SectorSeparation
import QuantumZipper.Proofs.Complex.KoebeBasic
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
attribute [local instance] CurveBorel.sphMetric

/-- A spherical coordinate sending an omitted point to infinity is
holomorphic wherever it has finite value at finite arguments. -/
theorem exists_pole_chart (q : Sph) :
    ∃ M : Sph ≃ₜ Sph, M q = pole ∧ ∀ z : ℂ, M (pt z) ≠ pole → HoloAt M z := by
  induction q using OnePoint.rec with
  | infty =>
    exact ⟨Homeomorph.refl _,rfl,fun z _ => differentiableAt_id⟩
  | coe q =>
    refine ⟨toPole q,toPole_self q,fun z hz => ?_⟩
    have hn : z ≠ q := fun h => hz (h.symm ▸ toPole_self q)
    have hd : DifferentiableAt ℂ (fun u : ℂ => (u-q)⁻¹) z :=
      (differentiableAt_inv (𝕜 := ℂ) (sub_ne_zero.2 hn)).comp z (differentiableAt_id.sub_const _)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hn] with u hu
    show (value ∘ toPole q ∘ pt) u = (u-q)⁻¹
    rw [Function.comp_apply,Function.comp_apply,toPole_apply_pt,invert_pt_of_ne (sub_ne_zero.2 hu)]
    rfl

/-- A chart avoiding the omitted point becomes an ordinary holomorphic
injection after sending that point to infinity. An isolated old pole
is removable in the new, continuous coordinates. -/
theorem finite_chart_holomorphic {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {q : Sph} (hq : q ∉ U) {M : Sph ≃ₜ Sph} (hMq : M q = pole)
    (hMh : ∀ z : ℂ, M (pt z) ≠ pole → HoloAt M z) :
    DifferentiableOn ℂ (value ∘ M ∘ f ∘ pt) D ∧ InjOn (value ∘ M ∘ f ∘ pt) D := by
  obtain ⟨⟨-, -, hbij,hfc,hhol⟩,-⟩ := hf
  let G := value ∘ M ∘ f ∘ pt
  have hfin (z : ℂ) (hz : z ∈ D) : M (f (pt z)) ≠ pole := by
    intro h
    exact hq (M.injective (h.trans hMq.symm) ▸ hbij.mapsTo (mem_image_of_mem pt hz))
  have hFca (z : ℂ) (hz : z ∈ D) : ContinuousAt f (pt z) :=
    hfc.continuousAt (isRegion_disc.1.mem_nhds (mem_image_of_mem pt hz))
  have hGca (z : ℂ) (hz : z ∈ D) : ContinuousAt G z := by
    have hpt : pt (value (M (f (pt z)))) = M (f (pt z)) :=
      SectorSeparation.pt_value_of_ne (hfin z hz)
    have hv : ContinuousAt value (M (f (pt z))) := by
      rw [← hpt]
      exact continuousAt_value _
    have hMc : ContinuousAt (M : Sph → Sph) (f (pt z)) := M.continuous.continuousAt
    have hMfc : ContinuousAt ((M : Sph → Sph) ∘ f) (pt z) := hMc.comp (hFca z hz)
    have hQca : ContinuousAt ((M : Sph → Sph) ∘ f ∘ pt) z :=
      hMfc.comp OnePoint.continuous_coe.continuousAt
    change ContinuousAt (value ∘ ((M : Sph → Sph) ∘ f ∘ pt)) z
    exact ContinuousAt.comp (g := value) (f := (M : Sph → Sph) ∘ f ∘ pt) hv hQca
  have hGd (z : ℂ) (hz : z ∈ D) (hp : f (pt z) ≠ pole) : DifferentiableAt ℂ G z := by
    have hv := SectorSeparation.pt_value_of_ne hp
    have hh : M (pt (value (f (pt z)))) ≠ pole := hv.symm ▸ hfin z hz
    exact HoloAt.comp (hhol z (mem_image_of_mem pt hz) hp) (hFca z hz) hv.symm (hMh _ hh)
  refine ⟨?_,?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases hp : f (pt z) = pole
    · apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ (hGca z hz)).differentiableAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),self_mem_nhdsWithin] with u hu hne
      apply hGd u hu
      intro he
      have h := hbij.injOn (mem_image_of_mem pt hu) (mem_image_of_mem pt hz) (he.trans hp.symm)
      exact hne (OnePoint.coe_injective h)
    · exact hGd z hz hp
  · intro z hz w hw he
    have h1 := SectorSeparation.pt_value_of_ne (hfin z hz)
    have h2 := SectorSeparation.pt_value_of_ne (hfin w hw)
    have h : M (f (pt z)) = M (f (pt w)) := h1.symm.trans ((congrArg pt he).trans h2)
    exact OnePoint.coe_injective (hbij.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) (M.injective h))

/-- A zero-free univalent holomorphic function can be replaced by a
bounded zero-free holomorphic function small wherever the original
function is small. The holomorphic square root has image disjoint
from its negative, yielding a fixed omitted disk and a uniform
denominator bound. -/
theorem exists_bounded_zero_free {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G D)
    (hn : ∀ z ∈ D, G z ≠ 0) (hi : InjOn G D) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ (∀ z ∈ D, F z ≠ 0) ∧
      ∃ M > (0 : ℝ), (∀ z ∈ D, ‖F z‖ ≤ M) ∧
        ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ z ∈ D, ‖G z‖ < ε → ‖F z‖ < δ := by
  obtain ⟨L,hLd,hLe⟩ := QuantumZipper.CA.Koebe.exists_log_of_ne_zero_ball hd hn
  let H := fun z : ℂ => Complex.exp (L z/2)
  have hHd : DifferentiableOn ℂ H D := (hLd.div_const _).cexp
  have hpow (z : ℂ) (hz : z ∈ D) : H z ^ 2 = G z := by
    rw [pow_two,show H z * H z = Complex.exp (L z/2 + L z/2) from (Complex.exp_add _ _).symm]
    rw [show L z/2 + L z/2 = L z by ring,hLe z hz]
  have hHne (z : ℂ) : H z ≠ 0 := Complex.exp_ne_zero _
  have hHi : InjOn H D := fun z hz w hw he => hi hz hw (by rw [← hpow z hz,← hpow w hw,he])
  have hneg (z : ℂ) (hz : z ∈ D) (w : ℂ) (hw : w ∈ D) : H z ≠ -H w := by
    intro h
    have he : G z = G w := by rw [← hpow z hz,← hpow w hw,h,neg_sq]
    have hzw := hi hz hw he
    rw [hzw] at h
    exact hHne w (by linear_combination h/2)
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hO := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hHd hHi
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hO (H 0) (show H 0 ∈ H '' D from ⟨0,h0D,rfl⟩)
  let a := -H 0
  have hden (z : ℂ) (hz : z ∈ D) : ε ≤ ‖H z-a‖ := by
    by_contra! h
    have hzB : -H z ∈ ball (H 0) ε := by
      rw [mem_ball,dist_eq_norm,show -H z-H 0 = -(H z-a) by dsimp [a]; ring,norm_neg]
      exact h
    obtain ⟨w,hw,hwz⟩ := hball hzB
    exact hneg w hw z hz hwz
  have hdn (z : ℂ) (hz : z ∈ D) : H z-a ≠ 0 := norm_pos_iff.1 (hε.trans_le (hden z hz))
  let F := fun z : ℂ => H z/(H z-a)
  refine ⟨F,hHd.div (hHd.sub_const _) hdn,fun z hz => div_ne_zero (hHne z) (hdn z hz),
    1+‖a‖/ε,by positivity,?_,?_⟩
  · intro z hz
    have hF : F z = 1+a/(H z-a) := by dsimp [F]; field_simp [hdn z hz]; ring
    rw [hF]
    calc
      _ ≤ ‖(1 : ℂ)‖+‖a/(H z-a)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_one,norm_div]
        exact add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg a) hε (hden z hz)) 1
  · intro δ hδ
    refine ⟨(δ*ε)^2,by positivity,fun z hz h => ?_⟩
    rw [← hpow z hz,norm_pow] at h
    have hHsmall : ‖H z‖ < δ*ε := by nlinarith [norm_nonneg (H z),mul_pos hδ hε]
    change ‖H z/(H z-a)‖ < δ
    rw [norm_div,div_lt_iff₀ (norm_pos_iff.2 (hdn z hz))]
    exact hHsmall.trans_le (mul_le_mul_of_nonneg_left (hden z hz) hδ.le)

/-- Every boundary fiber of an extended spherical disk chart has zero
angular measure, provided the complement contains a second point.
This uses only holomorphy, injectivity, and the actual continuous
extension on the closed disk. -/
theorem volume_spherical_boundary_fiber {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {p q : Sph} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) :
    volume {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) = p} = 0 := by
  obtain ⟨M,hMq,hMh⟩ := exists_pole_chart q
  let G := value ∘ M ∘ f ∘ pt
  let b := value (M p)
  let G' := fun z : ℂ => G z-b
  have ⟨hGd,hGi⟩ := finite_chart_holomorphic hf hq hMq hMh
  have hG'd : DifferentiableOn ℂ G' D := hGd.sub (differentiableOn_const b)
  have hG'i : InjOn G' D := by
    intro z hz w hw he
    change G z-b = G w-b at he
    exact hGi hz hw (by linear_combination he)
  have hpfin : M p ≠ pole := fun h => hpq (M.injective (h.trans hMq.symm))
  have hfin (z : ℂ) (hz : z ∈ D) : M (f (pt z)) ≠ pole := fun h =>
    hq (M.injective (h.trans hMq.symm) ▸ hf.1.2.2.1.mapsTo (mem_image_of_mem pt hz))
  have hG'n : ∀ z ∈ D, G' z ≠ 0 := by
    intro z hz he
    have h1 := SectorSeparation.pt_value_of_ne (hfin z hz)
    have h2 := SectorSeparation.pt_value_of_ne hpfin
    have h : M (f (pt z)) = M p := h1.symm.trans ((congrArg pt (sub_eq_zero.1 he)).trans h2)
    exact hp (M.injective h ▸ hf.1.2.2.1.mapsTo (mem_image_of_mem pt hz))
  obtain ⟨F,hFd,hFn,B,hB,hbound,hsmall⟩ := exists_bounded_zero_free hG'd hG'n hG'i
  let E := {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) = p}
  have hDcompact : IsCompact (closure D) := by rw [D,closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hcirc (θ : ℝ) : cis θ ∈ closure D := N20_2.mem_closure_D
    (by rw [cis,Complex.norm_exp_ofReal_mul_I])
  have hC : ContinuousOn (f ∘ pt) (closure D) := hf.2.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z,hz,rfl⟩)
  have hcircleC : Continuous (fun θ : ℝ => f (cpt θ)) :=
    continuousOn_univ.1 (hC.comp hcis.continuousOn fun θ _ => hcirc θ)
  have hEm : MeasurableSet E := isClosed_Icc.measurableSet.inter
    (isClosed_eq hcircleC continuous_const).measurableSet
  have hEI : E ⊆ Icc 0 fullTurn := fun _ h => h.1
  apply volume_zero_of_radial_small hFd hFn hEm hEI hB hbound
  intro δ hδ
  obtain ⟨κ,hκ,hFsmall⟩ := hsmall δ hδ
  let Q : ℂ → Sph := M ∘ f ∘ pt
  have hQc : ContinuousOn Q (closure D) := M.continuous.comp_continuousOn hC
  have hval : ContinuousAt value (M p) := by
    rw [← SectorSeparation.pt_value_of_ne hpfin]
    exact continuousAt_value _
  obtain ⟨η,hη,hv⟩ := Metric.continuousAt_iff.1 hval κ hκ
  obtain ⟨ε,hε,hU⟩ := Metric.uniformContinuousOn_iff.1
    (hDcompact.uniformContinuousOn_of_continuous hQc) η hη
  let r : ℝ := 1-min (1/2) (ε/2)
  have hr : 0 < r := by dsimp [r]; linarith [min_le_left (1/2 : ℝ) (ε/2)]
  have hr1 : r < 1 := by dsimp [r]; have := lt_min (show (0 : ℝ) < 1/2 by norm_num) (show 0 < ε/2 by positivity); linarith
  have hrε : 1-r < ε := by dsimp [r]; linarith [min_le_right (1/2 : ℝ) (ε/2)]
  refine ⟨r,⟨hr,hr1⟩,fun θ hθ => ?_⟩
  let z := (r : ℂ)*cis θ
  have hzD : z ∈ D := by
    apply mem_ball_zero_iff.2
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,cis,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hr1
  have hdist : dist z (cis θ) < ε := by
    rw [dist_eq_norm]
    dsimp [z]
    rw [show (r : ℂ)*cis θ-cis θ = ((r : ℂ)-1)*cis θ by ring,norm_mul,
      show ‖cis θ‖ = 1 by rw [cis,Complex.norm_exp_ofReal_mul_I],mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.2 hr1)]
    linarith
  have h := hU _ (subset_closure hzD) _ (hcirc θ) hdist
  have hQθ : Q (cis θ) = M p := congrArg M hθ.2
  rw [hQθ] at h
  have hg := hv h
  rw [dist_eq_norm] at hg
  exact hFsmall z hzD hg

end IGBlueprint.Lib.N23_1
