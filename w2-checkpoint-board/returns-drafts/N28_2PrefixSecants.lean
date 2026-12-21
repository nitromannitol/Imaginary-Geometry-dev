import IGBlueprint.Lib.N28_2InitialSecants
import IGBlueprint.Lib.N29_1LineArg

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The normalization from the infinite past identifies the actual
secant branch on every shared initial lifted path, even when one
maximal ray stops earlier than the other. -/
theorem normalized_prefix_secants {I J : Set ℝ} {f g : ℝ→ℂ}
    (hI : IsOpen I) (hJ : IsOpen J) (hIJ : I⊆J)
    (hId : ∀ t∈I,Iic t⊆I) (hJd : ∀ t∈J,Iic t⊆J)
    (hIne : I.Nonempty) (hfc : ContinuousOn f I) (hgc : ContinuousOn g J)
    (hfi : InjOn f I) (hgi : InjOn g J)
    (hf0 : Tendsto (Complex.re∘f) atBot atBot) (hg0 : Tendsto (Complex.re∘g) atBot atBot)
    (hfg : EqOn f g I) {s t : ℝ} (ht : t∈I) (hst : s<t) :
    logSecants I f s t=logSecants J g s t := by
  obtain ⟨ha,ha0⟩ := logSecants_spec_on_initial hI hId hIne hfc hfi hf0
  obtain ⟨hb,hb0⟩ := logSecants_spec_on_initial hJ hJd (hIne.mono hIJ) hgc hgi hg0
  have hA : MapsTo (fun u : ℝ=>(u,t)) (Iio t) (secantDomain I) :=
    fun u hu=>⟨hId t ht hu.le,ht,hu⟩
  have hB : MapsTo (fun u : ℝ=>(u,t)) (Iio t) (secantDomain J) :=
    fun u hu=>⟨hIJ (hId t ht hu.le),hIJ ht,hu⟩
  have hAc : ContinuousOn (fun u=>logSecants I f u t) (Iio t) :=
    ha.1.comp (continuous_id.prodMk continuous_const).continuousOn hA
  have hBc : ContinuousOn (fun u=>logSecants J g u t) (Iio t) :=
    hb.1.comp (continuous_id.prodMk continuous_const).continuousOn hB
  have hargs (u : ℝ) (hu : u∈Iio t) :
      ArgOf (logSecants I f u t) (f t-f u) ∧ ArgOf (logSecants J g u t) (f t-f u) := by
    refine ⟨ha.2 _ (hA hu),?_⟩
    rw [hfg ht,hfg (hId t ht hu.le)]
    exact hb.2 _ (hB hu)
  obtain ⟨u,hu,huA,huB⟩ := ((eventually_lt_atBot t).and ((ha0 t ht).and (hb0 t (hIJ ht)))).exists
  have he := N29_1.arg_lifts_sub_const isPreconnected_Iio hAc hBc hargs hst hu
  have hzero : logSecants I f u t=logSecants J g u t := by
    rw [huA,huB,hfg ht,hfg (hId t ht hu.le)]
  linarith

end IGBlueprint.Lib.N28_2
