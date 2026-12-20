import IGBlueprint.Lib.N14_1TransitionLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- Two continuous derivative lifts on a connected region agree if their
boundary limits agree at one genuine approach point. -/
theorem lift_eq_of_common_limit {D : Set ℂ} (hD : IsPreconnected D)
    {f : ℂ → ℂ} {a b : ℂ → ℝ} (ha : Lift D f a) (hb : Lift D f b)
    {x : ℂ} [NeBot (𝓝[D] x)] {l : ℝ}
    (hla : Tendsto a (𝓝[D] x) (𝓝 l)) (hlb : Tendsto b (𝓝[D] x) (𝓝 l)) : EqOn a b D := by
  have hc : ContinuousOn (fun z => a z-b z) D := ha.1.sub hb.1
  have hmaps : MapsTo (fun z => a z-b z) D N4_5.TT := by
    intro z hz
    obtain ⟨hne,hA⟩ := ha.2 z hz
    obtain ⟨_,hB⟩ := hb.2 z hz
    have he : cis (a z) = cis (b z) := mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne) (hA.symm.trans hB)
    unfold cis at he
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hn
    simp [Complex.mul_im] at him
    have hdiff : a z-b z = (n : ℝ)*(2*Real.pi) := by linarith
    change a z-b z ∈ N4_5.TT
    rw [hdiff]; exact N4_5.mem_TT n
  intro z hz
  have hlim : Tendsto (fun u => a u-b u) (𝓝[D] x) (𝓝 0) := by simpa using hla.sub hlb
  have hconst : Tendsto (fun u => a u-b u) (𝓝[D] x) (𝓝 (a z-b z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hD.constant_of_mapsTo N4_5.isDiscrete_TT hc hmaps hz hu
  exact sub_eq_zero.1 (tendsto_nhds_unique hconst hlim)

/-- Calibrated arguments combine by the ordinary holomorphic derivative
chain rule, with the exact real lift of the product. -/
theorem lift_comp_on {D U : Set ℂ} (hD : IsOpen D) (hU : IsOpen U)
    {f g : ℂ → ℂ} {a b : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g D) (hm : MapsTo g D U)
    (ha : Lift U f a) (hb : Lift D g b) : Lift D (f ∘ g) (fun z => a (g z)+b z) := by
  refine ⟨(ha.1.comp hg.continuousOn hm).add hb.1,?_⟩
  intro z hz
  have hd := ((hf (g z) (hm hz)).differentiableAt (hU.mem_nhds (hm hz))).hasDerivAt.comp z
    ((hg z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt
  have he := hd.deriv
  obtain ⟨hfa,hea⟩ := ha.2 (g z) (hm hz)
  obtain ⟨hgb,heb⟩ := hb.2 z hz
  refine ⟨by rw [he]; exact mul_ne_zero hfa hgb,?_⟩
  calc
    deriv (f ∘ g) z = deriv f (g z)*deriv g z := he
    _ = ((‖deriv f (g z)‖ : ℂ)*cis (a (g z)))*((‖deriv g z‖ : ℂ)*cis (b z)) := congrArg₂ (· * ·) hea heb
    _ = (‖deriv (f ∘ g) z‖ : ℂ)*cis (a (g z)+b z) := by
      rw [he,norm_mul,Complex.ofReal_mul]
      unfold cis
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring

end IGBlueprint.Lib.N14_1
