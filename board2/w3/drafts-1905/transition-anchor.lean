import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3LiftBase N5_3LiftDivide

/-- A continuous derivative lift anchored at one genuine real point
stays calibrated along any compact real interval where its derivative
has strictly positive finite boundary limits. This uses the continuous
argument on a common upper-half-plane collar. -/
theorem transition_lift_zero_on_segment {f : ℂ→ℂ} {A : ℂ→ℝ}
    (hf : DifferentiableOn ℂ f IGBlueprint.H) (hL : Lift IGBlueprint.H f A)
    {u v x : ℝ} (hx : x∈Icc u v)
    (hder : ∀ r∈Icc u v,∃ b : ℝ,0<b ∧ Tendsto (deriv f) (𝓝[IGBlueprint.H] (r:ℂ)) (𝓝 (b:ℂ)))
    (hA : Tendsto A (𝓝[IGBlueprint.H] (x:ℂ)) (𝓝 0)) :
    ∀ y∈Icc u v,Tendsto A (𝓝[IGBlueprint.H] (y:ℂ)) (𝓝 0) := by
  let K := Complex.ofReal '' Icc u v
  have hKc : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKconv : Convex ℝ K := (convex_Icc u v).linear_image Complex.ofRealCLM.toLinearMap
  let O := ⋃ (r : ℝ) (δ : ℝ),if δ>0 ∧ ∀ z∈ball (r:ℂ) δ∩IGBlueprint.H,deriv f z∈slitPlane
    then ball (r:ℂ) δ else ∅
  have hOo : IsOpen O := isOpen_iUnion fun r=>isOpen_iUnion fun δ=>by split <;> simp
  have hKO : K⊆O := by
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨b,hb,hlim⟩ := hder r hr
    have he := hlim.eventually (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.2 hb))
    obtain ⟨δ,hδ,hδE⟩ := Metric.mem_nhdsWithin_iff.1 he
    exact mem_iUnion.2 ⟨r,mem_iUnion.2 ⟨δ,by rw [if_pos ⟨hδ,hδE⟩]; exact mem_ball_self hδ⟩⟩
  have hO (z : ℂ) (hz : z∈O) (hzH : z∈IGBlueprint.H) : deriv f z∈slitPlane := by
    obtain ⟨r,hr⟩ := mem_iUnion.1 hz
    obtain ⟨δ,hδ⟩ := mem_iUnion.1 hr
    split_ifs at hδ with he
    · exact he.2 z ⟨hδ,hzH⟩
    · exact False.elim hδ
  obtain ⟨δ,hδ,hδO⟩ := hKc.exists_thickening_subset_open hOo hKO
  let S := IGBlueprint.H∩thickening δ K
  have hS : Convex ℝ S := InteractingSLE.convex_H.inter (hKconv.thickening δ)
  have hSK : ∀ r∈Icc u v,(r:ℂ)∈thickening δ K :=
    fun r hr=>self_subset_thickening hδ K (mem_image_of_mem _ hr)
  have hnh (r : ℝ) (hr : r∈Icc u v) : 𝓝[S] (r:ℂ)=𝓝[IGBlueprint.H] (r:ℂ) := by
    rw [show S=IGBlueprint.H∩thickening δ K from rfl]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_thickening.mem_nhds (hSK r hr)))
  have hcl : (x:ℂ)∈closure S := by
    have hxc : (x:ℂ)∈closure IGBlueprint.H := by
      change _∈closure {z : ℂ | 0<z.im}
      rw [Complex.closure_setOfPred_lt_im]
      simp
    exact isOpen_thickening.closure_inter ⟨hxc,hSK x hx⟩
  have hargC : ContinuousOn (fun z=>arg (deriv f z)) S := fun z hz=>
    (continuousAt_arg (hO z (hδO hz.2) hz.1)).comp_continuousWithinAt
      (((hf.deriv N1_1.isOpen_H).continuousOn _ hz.1).mono inter_subset_left)
  have hlim (r : ℝ) (hr : r∈Icc u v) :
      Tendsto (fun z=>arg (deriv f z)) (𝓝[S] (r:ℂ)) (𝓝 0) := by
    obtain ⟨b,hb,hder'⟩ := hder r hr
    have H := (continuousAt_arg (ofReal_mem_slitPlane.2 hb)).tendsto.comp hder'
    rw [arg_ofReal_of_nonneg hb.le] at H
    rw [hnh r hr]
    exact H
  have he := arg_lifts_eq_of_boundary_limit hS.isPreconnected (hL.1.mono inter_subset_left) hargC
    (fun z hz=>hL.2 z hz.1) (fun z hz=>N4_2.argOf_arg (hL.2 z hz.1).1) hcl
      (by rw [hnh x hx]; exact hA) (hlim x hx)
  intro y hy
  rw [←hnh y hy]
  exact (hlim y hy).congr' (eventually_nhdsWithin_of_forall fun z hz=>(he hz).symm)

end IGBlueprint.Lib.N3_2
