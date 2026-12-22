import IGBlueprint.Lib.N24_3ClosedCircleLift
import IGBlueprint.Lib.N24_3CommonAnnulusLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- The analytic combined phase converges uniformly on any compact
piece of the common reflected annulus. A compactness argument
avoids any bound on the singular individual physical factors. -/
theorem combined_phase_uniform_limit {U K : Set ℂ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K⊆U)
    {A : ℕ→ℂ→ℂ} {A₀ : ℂ→ℂ}
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₀i : InjOn A₀ U)
    (hn : ∀ z∈K,z≠0)
    (hlim : TendstoLocallyUniformlyOn A A₀ atTop U)
    (hder : TendstoLocallyUniformlyOn (fun n=>deriv (A n)) (deriv A₀) atTop U) :
    TendstoUniformlyOn (fun n z=>(A n z/z)^2/deriv (A n) z)
      (fun z=>(A₀ z/z)^2/deriv A₀ z) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra h
  have hbad : ∃ᶠ n in atTop,∃ z∈K,ε≤ dist ((A₀ z/z)^2/deriv A₀ z) ((A n z/z)^2/deriv (A n) z) := by
    simpa only [not_eventually,not_forall,not_lt,exists_prop] using h
  obtain ⟨j,hj,hjbad⟩ := extraction_of_frequently_atTop hbad
  choose w hw hwbad using hjbad
  obtain ⟨q,hq,k,hk,hqk⟩ := hK.tendsto_subseq hw
  let l := j ∘ k
  have hl : Tendsto l atTop atTop := (hj.tendsto_atTop).comp hk.tendsto_atTop
  have hq' : Tendsto (fun n=>w (k n)) atTop (𝓝[U] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hqk,Eventually.of_forall fun n=>hKU (hw (k n))⟩
  have hda : deriv A₀ q≠0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hU hA₀ hA₀i (hKU hq)
  have hlim' : TendstoLocallyUniformlyOn (fun n=>A (l n)) A₀ atTop U := fun u hu x hx=>
    let ⟨t,ht,hh⟩ := hlim u hu x hx
    ⟨t,ht,hl.eventually hh⟩
  have hder' : TendstoLocallyUniformlyOn (fun n=>deriv (A (l n))) (deriv A₀) atTop U := fun u hu x hx=>
    let ⟨t,ht,hh⟩ := hder u hu x hx
    ⟨t,ht,hl.eventually hh⟩
  have hA := hlim'.tendsto_comp (hA₀.continuousOn q (hKU hq)) (hKU hq) hq'
  have hD := hder'.tendsto_comp
    ((hA₀.deriv hU).continuousOn q (hKU hq)) (hKU hq) hq'
  have hP := ((hA.div hqk (hn q hq)).pow 2).div hD hda
  have hA0 := (hA₀.continuousOn q (hKU hq)).tendsto.comp hq'
  have hD0 := ((hA₀.deriv hU).continuousOn q (hKU hq)).tendsto.comp hq'
  have hP0 := ((hA0.div hqk (hn q hq)).pow 2).div hD0 hda
  have hd := hP0.dist hP
  rw [dist_self] at hd
  have hlt := hd.eventually (Iio_mem_nhds hε)
  have hcontra : ∀ᶠ n in atTop,False := hlt.mono fun n hn=>not_lt_of_ge (hwbad (k n)) hn
  obtain ⟨n,hn⟩ := hcontra.exists
  exact hn

end IGBlueprint.Lib.N24_3
