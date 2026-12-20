import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N62_4
open N5_3LiftDivide

/-- The relative argument correction of two physical charts agrees with
the normalized lift of their transition as soon as the lifts match at one
common boundary limit. -/
theorem normalized_transition_lift {D V : Set ℂ} (ho : IsOpen D) (hc : IsPreconnected D)
    (hVo : IsOpen V) {F G T : ℂ → ℂ} {a b θ : ℂ → ℝ}
    (hFd : DifferentiableOn ℂ F D) (hTd : DifferentiableOn ℂ T V) (hFm : MapsTo F D V)
    (he : EqOn (T ∘ F) G D) (ha : Lift D F a) (hb : Lift D G b) (hθ : Lift V T θ)
    {p : ℂ} (hp : p∈closure D) (haL : Tendsto a (𝓝[D] p) (𝓝 0))
    (hbL : Tendsto b (𝓝[D] p) (𝓝 0)) (hθL : Tendsto (θ ∘ F) (𝓝[D] p) (𝓝 0)) :
    EqOn (fun z=>b z-a z) (θ ∘ F) D := by
  have harg (z : ℂ) (hz : z∈D) : ArgOf (b z-a z) (deriv T (F z)) := by
    have hh := argOf_quotient (hb.2 z hz) (ha.2 z hz)
    have hdF := (hFd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have hdT := (hTd.differentiableAt (hVo.mem_nhds (hFm hz))).hasDerivAt
    have hdG : deriv G z=deriv T (F z)*deriv F z := by
      rw [←he.deriv ho hz]
      exact (hdT.comp z hdF).deriv
    rw [hdG,mul_div_cancel_right₀ _ (ha.2 z hz).1] at hh
    exact hh
  exact arg_lifts_eq_of_boundary_limit hc (hb.1.sub ha.1) (hθ.1.comp hFd.continuousOn hFm)
    harg (fun z hz=>hθ.2 _ (hFm hz)) hp (by simpa using hbL.sub haL) hθL

end IGBlueprint.Lib.N62_4
