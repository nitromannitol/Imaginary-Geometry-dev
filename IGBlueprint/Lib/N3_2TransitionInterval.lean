import InteractingSLE.Spec.Sec7.Lemma71OLocal
import InteractingSLE.Spec.Sec7.Lemma71OArc
import InteractingSLE.Spec.Sec7.Lemma71OBranch

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N3_2
open InteractingSLE Sec7 Lemma71O QuantumZipper

/-- If the actual transition from a pocket chart to a larger conformal
domain has real limits along one connected open interval of its real
axis, its inherited derivative argument differs by a single multiple
of 2π there. An actual calibrated base point forces this multiple to zero. -/
theorem transition_argument_zero_of_real_interval {c : Chart} {C D : Set ℂ} {L g LG : ℂ  →  ℂ}
    (hc : c.IsConformal) (hdom : (c.dom : Set ℂ)=C)
    (hL : IsDerivLog c.1 L C) (hDo : IsOpen D) (hCD : C⊆D)
    (hgd : DifferentiableOn ℂ g D) (hgi : InjOn g D)
    (hgH : MapsTo g D H) (hLG : IsDerivLog g LG D)
    {I : Set ℝ} (hIo : IsOpen I) (hI : IsPreconnected I)
    (hlim : ∀ x∈I,∃ v : ℂ,v.im=0 ∧ Tendsto (fun y=>g (c.2.1 y)) (𝓝[H] (x:ℂ)) (𝓝 v))
    {a : ℝ} (ha : a∈I)
    (hanchor : Tendsto (fun y=>(LG (c.2.1 y)-L (c.2.1 y)).im) (𝓝[H] (a:ℂ)) (𝓝 0)) :
    ∀ x∈I,Tendsto (fun y=>(LG (c.2.1 y)-L (c.2.1 y)).im) (𝓝[H] (x:ℂ)) (𝓝 0) := by
  let P := fun x : ℝ => fun m : ℤ =>
    Tendsto (fun y=>(LG (c.2.1 y)-L (c.2.1 y)).im) (𝓝[H] (x:ℂ)) (𝓝 (2*π*m))
  have huniq (x : ℝ) (hx : x∈I) (m m' : ℤ) (hm : P x m) (hm' : P x m') : m=m' := by
    letI := nhdsWithin_H_ofReal_neBot x
    have he := tendsto_nhds_unique hm hm'
    have hpi : (2*π:ℝ)≠0 := by positivity
    exact_mod_cast mul_left_cancel₀ hpi he
  have hloc (x : ℝ) (hx : x∈I) : ∃ m : ℤ,∃ ε>0,∀ y∈I,|y-x|<ε  →  P y m := by
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hIo x hx
    obtain ⟨m,ε,hε,hεr,hh⟩ := exists_int_tendsto_of_realLimits hc hdom hL hDo hCD hgd hgi hgH hLG hr
      (fun z hz hz0=>by
        have he : z=(z.re:ℂ) := InteractingSLE.eq_ofReal_re_of_im_eq_zero hz0
        rw [he] at hz ⊢
        have hzI : z.re∈I := hball (by simpa [mem_ball,dist_ofReal_ofReal] using hz)
        exact hlim _ hzI)
    refine ⟨m,ε,hε,fun y hy hdist=>?_⟩
    exact hh (y:ℂ) (by simpa [mem_ball,dist_ofReal_ofReal,Real.dist_eq] using hdist) (by simp)
  have h0 : P a 0 := by simpa [P] using hanchor
  intro x hx
  simpa [P] using eq_of_isPreconnected_of_local hI huniq hloc ha hx h0

end IGBlueprint.Lib.N3_2
