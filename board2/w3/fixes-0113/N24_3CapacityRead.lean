import IGBlueprint.Lib.N24_3Capacity
import IGBlueprint.Lib.N23_1ObserverChartBase
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N23_1 N24_5Ray

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The actual logarithmic capacity varies continuously along compact
hulls having normalized exterior charts. This also addresses the
capacity clock of conformal images, using the Hausdorff metric on the
physical hulls. -/
theorem tendsto_hullCapacity {K : NonemptyCompacts ℂ} (hK : K∈ExteriorHull)
    (L : ℕ→NonemptyCompacts ℂ) (hL : ∀ n,L n∈ExteriorHull)
    (hlim : Tendsto L atTop (𝓝 K)) :
    Tendsto (fun n=>hullCapacity (L n)) atTop (𝓝 (hullCapacity K)) := by
  have hc := tendstoLocallyUniformlyOn_recipChart
    (fun n=>reciprocal_hullChart (hL n)) (reciprocal_hullChart hK)
    (fun n=>(hL n).1) hK.1 K.isCompact (hConv_of_tendsto hlim)
  have hd := hc.deriv (Eventually.of_forall fun n=>
    differentiableOn_recipChart (reciprocal_hullChart (hL n)) (hL n).1) isOpen_ball
  have hz := hd.tendsto_at (mem_ball_self (show (0:ℝ)<1 by norm_num) : (0:ℂ)∈ball 0 1)
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hz
  have he (J : NonemptyCompacts ℂ) (hJ : J∈ExteriorHull) :
      deriv (recipChart (hullChart J)) 0=(Real.exp (-hullCapacity J):ℂ) :=
    (reciprocal_hullChart hJ).2.2
  change Tendsto (fun n=>(deriv (recipChart (hullChart (L n))) 0).re) atTop
    (𝓝 (deriv (recipChart (hullChart K)) 0).re) at hRe
  simp_rw [he _ (hL _),he K hK,Complex.ofReal_re] at hRe
  have hlog := (Real.continuousAt_log (Real.exp_pos (-hullCapacity K)).ne').tendsto.comp hRe
  simpa only [Function.comp_def,Real.log_exp,neg_neg] using hlog.neg

/-- Capacity has a Borel version on the full compact-set record,
agreeing everywhere exterior uniformization exists. -/
theorem exists_measurable_hullCapacity :
    ∃ θ : NonemptyCompacts ℂ→ℝ,Measurable θ ∧ EqOn θ hullCapacity ExteriorHull := by
  exact exists_measurable_eqOn_real fun K hK L hL hlim=>tendsto_hullCapacity hK L hL hlim

/-- Proper removal of exterior points strictly advances the actual
capacity clock. The hypothesis concerns the actual unbounded
components, so filling a pocket does not create a fictitious clock. -/
theorem hullCapacity_lt {K L : NonemptyCompacts ℂ}
    (hK : K∈ExteriorHull) (hL : L∈ExteriorHull)
    (hsub : unboundedComp (L:Set ℂ) ⊂ unboundedComp (K:Set ℂ)) :
    hullCapacity K<hullCapacity L := by
  apply reciprocal_capacity_strict hK.1 hL.1 (reciprocal_hullChart hK) (reciprocal_hullChart hL)
  change recipChart (hullChart L) '' ball 0 1 ⊂ recipChart (hullChart K) '' ball 0 1
  rw [image_recipChart (reciprocal_hullChart hL) hL.1,
    image_recipChart (reciprocal_hullChart hK) hK.1]
  refine ⟨preimage_mono hsub.1,?_⟩
  intro hrev
  apply hsub.2
  intro y hy
  have hy0 : y≠pt 0 := fun he=> (unboundedComp_subset (K:Set ℂ) hy)
    ⟨0,hK.1,he.symm⟩
  let z := value (invert y)
  have hz : invert (pt z)=y := invert_pt_value_invert hy0
  have hmem : z∈recipDom (K:Set ℂ) := by
    change invert (pt z)∈unboundedComp (K:Set ℂ)
    rwa [hz]
  have h := hrev hmem
  change invert (pt z)∈unboundedComp (L:Set ℂ) at h
  rwa [hz] at h

end IGBlueprint.Lib.N24_3
