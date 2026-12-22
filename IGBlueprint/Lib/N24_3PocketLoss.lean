import IGBlueprint.Lib.N24_3SwallowedLimit
import IGBlueprint.Lib.N24_3Proper
import IGBlueprint.Lib.N21_3CenterChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib

/-- A swallowed physical point inherits the corrected bank value by
the actual left-limit definition of the plane mean. The comparison
uses the inverse capacity clock at the loss time and a vanishing
regular collar difference. -/
theorem mean_at_transported_loss {p : Seed} {e e' : PlaneRay} {s t : ℝ}
    {w w' : ℂ} {a : ℝ} (hB : e.hasBanks p s)
    (hw : w∈e.outside s\e.exterior s)
    (hw' : w'∈e'.outside t\e'.exterior t)
    {ι : ℝ→ℝ}
    (hι : Tendsto ι (𝓝[<] (e'.loss w')) (𝓝[<] (e.loss w)))
    (hDiff : Tendsto (fun v=>e'.extMean p v w'-e.extMean p (ι v) w+a)
      (𝓝[<] (e'.loss w')) (𝓝 0)) :
    e'.mean p t w'=e.mean p s w-a ∧
      Tendsto (fun v=>e'.extMean p v w') (𝓝[<] (e'.loss w'))
        (𝓝 (e'.mean p t w')) := by
  have hs := (hB.2 w hw).comp hι
  have h := (hDiff.add hs).sub (tendsto_const_nhds (x:=a))
  have h' : Tendsto (fun v=>e'.extMean p v w') (𝓝[<] (e'.loss w'))
      (𝓝 (e.mean p s w-a)) := by
    have h2 := h.congr (f₂:=fun v=>e'.extMean p v w') (fun v=>by simp only [Function.comp_apply];ring)
    rwa [zero_add] at h2
  have he : e'.mean p t w'=e.mean p s w-a := by
    change (if w'∈e'.exterior t then _ else _)=_
    rw [if_neg hw'.2]
    exact h'.limUnder_eq
  exact ⟨he,he.symm ▸ h'⟩

/-- In a bounded complementary component the transformed bank is
harmonic by the exact source bank limit and the inverse chart's
harmonic argument. In the unbounded component ordinary reciprocal
mean calculus supplies harmonicity. -/
theorem banks_of_transported_loss {c : InteriorChart} (hc : c.good)
    {k : ℝ} {e e' : PlaneRay} {s t : ℝ}
    (hB : e.hasBanks (Seed.flow k 0 0) s)
    (hExt : IsOpen (e'.exterior t))
    (hExtH : Harmonic (e'.exterior t) (e'.extMean (Seed.flow k 0 0) t))
    (hPocket : IsOpen (e'.outside t\e'.exterior t))
    (hPocketV : e'.outside t\e'.exterior t⊆points c.V)
    (hSource : MapsTo c.g (e'.outside t\e'.exterior t) (e.outside s\e.exterior s))
    (hLoss : ∀ w'∈e'.outside t\e'.exterior t,∃ ι : ℝ→ℝ,
      Tendsto ι (𝓝[<] (e'.loss w')) (𝓝[<] (e.loss (c.g w'))) ∧
      Tendsto (fun v=>e'.extMean (Seed.flow k 0 0) v w'-
        e.extMean (Seed.flow k 0 0) (ι v) (c.g w')+chi k*c.a w')
        (𝓝[<] (e'.loss w')) (𝓝 0)) :
    e'.hasBanks (Seed.flow k 0 0) t := by
  let p := Seed.flow k 0 0
  have hP (w : ℂ) (hw : w∈e'.outside t\e'.exterior t) :
      e'.mean p t w=e.mean p s (c.g w)-chi k*c.a w ∧
      Tendsto (fun v=>e'.extMean p v w) (𝓝[<] (e'.loss w)) (𝓝 (e'.mean p t w)) := by
    obtain ⟨ι,hι,hd⟩ := hLoss w hw
    exact mean_at_transported_loss hB (hSource hw) hw hι hd
  refine ⟨?_,fun w hw=>(hP w hw).2⟩
  intro w hw
  by_cases h : w∈e'.exterior t
  · apply (InnerProductSpace.harmonicAt_congr_nhds (f₁:=e'.extMean p t) (f₂:=e'.mean p t) ?_).1
      (hExtH w h)
    filter_upwards [hExt.mem_nhds h] with z hz
    simp [PlaneRay.mean,hz]
  · have hp : w∈e'.outside t\e'.exterior t := ⟨hw,h⟩
    have hg := (chart_bijections hc).2.1.analyticAt (c.V.isOpen.mem_nhds (hPocketV hp))
    have ha := N4_1.harmonicOnNhd_lift c.V.isOpen (chart_bijections hc).2.1 hc.2.2.2.2.2.2 w (hPocketV hp)
    have hh := (N4_1.harmonicAt_comp (hB.1 (c.g w) (hSource hp).1) hg).sub
      (N21_3.harmonicAt_const_mul ha (chi k))
    apply (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hh
    filter_upwards [hPocket.mem_nhds hp] with z hz
    exact (hP z hz).1.symm

end IGBlueprint.Lib.N24_3
