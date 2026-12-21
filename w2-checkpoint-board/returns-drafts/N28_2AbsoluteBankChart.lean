import IGBlueprint.Lib.N28_2RetainedOpeningRead
import IGBlueprint.Lib.N25_5BankRead
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N29_1OpeningBank

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped N25Bank Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn N21_3

/-- The original physical chart of a reciprocal opening is a genuine
bank chart of the complete surviving plane region. Its real base
escapes every compact set in that region, even at prime ends where
the old trace has more than one access. -/
theorem reciprocal_opening_bank_chart {e : PlaneRay} {s : ℝ}
    (htrace : IsCompact (e.trace s)) (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {w v ρ : ℝ} {z : ℂ} {R x : ℝ} (hR : 0<R) (hz : 8*R<z.im) :
    let o := before w v ρ z R x
    let f := localCoord (e.inv s) ∘ o.f
    BankChartHyp[e.outside s,2*R,f] := by
  intro o f
  obtain ⟨hd,hi,hm⟩ := opening_chart w v ρ z R x hR hz
  have hCap : points (hCap (2*R))=halfDisk (2*R) := (N26_2.isOpen_halfDisk _).interior_eq
  have hF := isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by rw [points_punctured];exact hF.1
  have hfi : InjOn (localCoord (e.inv s)) (points punctured) := by rw [points_punctured];exact hF.2.injOn
  have hfm : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
    rw [points_punctured,←exterior_eq hf]
    exact fun u hu=>⟨u,hu,rfl⟩
  have hOut : e.exterior s⊆e.outside s := by
    intro u hu ht
    have h : pt u∈(pt '' e.trace s)ᶜ := connectedComponentIn_subset _ _ hu
    exact h ⟨u,ht,rfl⟩
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · rw [←hCap];exact hfd.comp hd hm
  · rw [←hCap];exact hfi.comp hi hm
  · rw [←hCap];exact (hfm.comp hm).mono_right hOut
  · intro u hu L hL hLcompact
    have hden : (u:ℂ)-star z≠0 := by
      intro he
      have h := congrArg Complex.im he
      simp at h
      linarith
    have hc : ContinuousAt o.f (u:ℂ) := (hasDerivAt_f w v ρ z R x hden).continuousAt
    have hreal := (N29_1.opening_real_arguments w v ρ z R x hR hz u
      ⟨by linarith [hu.1],by linarith [hu.2]⟩).2.1
    have hcirc : pt (o.f (u:ℂ))∈unitCircle := by
      rw [hreal]
      exact SectorSeparation.cpt_mem_unitCircle _
    have hK : IsClosed (pt '' e.trace s) := (htrace.image OnePoint.continuous_coe).isClosed
    have hComp : IsComp (pt '' e.trace s)ᶜ (e.domain s) := ⟨pole,
      fun ⟨z,_,he⟩=>OnePoint.coe_ne_infty _ he,rfl⟩
    have hBank := ArcNonconstancy.mapsTo_of_isComp hK hComp hf.1 hcirc
    have havoid : e.inv s (pt (o.f (u:ℂ)))∉pt '' L := by
      rintro ⟨y,hy,he⟩
      obtain ⟨z,hz,he'⟩ := hBank
      have heq : y=z := pt_injective (he.trans he'.symm)
      exact (hL hy) (heq.symm ▸ hz)
    have hMap : MapsTo (fun a=>pt (o.f a)) (halfDisk (2*R)) (closure disc) := by
      intro a ha
      have h := hm (hCap.symm ▸ ha)
      rw [points_punctured] at h
      exact subset_closure ⟨_,h.1,rfl⟩
    have hlim₀ : Tendsto (fun a=>pt (o.f a)) (𝓝[halfDisk (2*R)] (u:ℂ))
        (𝓝[closure disc] (pt (o.f (u:ℂ)))) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp (hc.tendsto.mono_left nhdsWithin_le_nhds),
        self_mem_nhdsWithin.mono hMap⟩
    have hlim := (hf.1.2 _ (ArcNonconstancy.unitCircle_subset hcirc)).tendsto.comp hlim₀
    filter_upwards [hlim.eventually ((hLcompact.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds havoid),
      self_mem_nhdsWithin] with a ha hcap hfL
    have hmid := hm (hCap.symm ▸ hcap)
    rw [points_punctured] at hmid
    have hphys : e.inv s (pt (o.f a))=pt (f a) := by
      rw [← chart_spec hf hmid]
      rfl
    exact ha ⟨f a,hfL,hphys.symm⟩

end IGBlueprint.Lib.N28_2
