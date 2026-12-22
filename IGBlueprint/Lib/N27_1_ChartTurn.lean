import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N25_6AbsoluteChartLift

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025
namespace Items

variable {b : PlaneRay} {s x x' : ℝ} {f g ψ q : ℂ → ℂ} {a δ θ : ℂ → ℝ} {e : Side}

/-- IG 27.1 piece 2.09: the turn of the receiving chart at the receiving point. -/
theorem chartTurn (hg : DiskData b s f a g δ θ)
    (hr : reciprocalDisk (b.trace s) s (b.inv s))
    (hfar : (x:ℂ) - Complex.I ∈ b.exterior s)
    (ho : OuterLog b s ψ)
    (hq : OpenLog b s x' g (b.jCoord s ((x:ℂ) - Complex.I)) δ q)
    {β : ℂ → ℝ} (hl : Lift (ends x') q β)
    (he : ∀ z ∈ IGBlueprint.H, β z = θ z - δ z - π)
    (hx : receives e f a x' x) :
    (∀ z ∈ IGBlueprint.H, Complex.exp (ψ (q z)) = f z) ∧
    Complex.exp (ψ (q x')) + Complex.I = (x:ℂ) ∧
    β x' + alpha b s (q x') + (ψ (q x')).im = (e.select (-1:ℤ) 1 : ℤ) * fullTurn := by
  obtain ⟨⟨hψd, -, hψw, hψe, -, -⟩, -, -, -, hαl, -, -, -⟩ := ho
  obtain ⟨⟨O, hO, hOe, hqd⟩, -, -, -, hqm, hqg, hqx⟩ := hq
  obtain ⟨-, -, -, -, hgf, -, -, -, -, -, ha, -⟩ := hg
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  have hHends : IGBlueprint.H ⊆ ends x' := fun z hz => mem_insert_of_mem _ (mem_insert_of_mem _ hz)
  have hxends : (x':ℂ) ∈ ends x' := mem_insert_of_mem _ (mem_insert _ _)
  have hqH : ∀ z ∈ IGBlueprint.H, q z ∈ rightHP := fun z hz => hqm (mem_insert_of_mem _ hz)
  have hqx' : q x' ∈ rightHP := hqm (mem_insert _ _)
  have hdisk : ∀ z ∈ IGBlueprint.H, diskLogPt b s (q z) = f z := by
    intro z hz
    unfold diskLogPt
    rw [(hqg z hz).1]
    exact (hgf z hz).symm
  have hdisk' : diskLogPt b s (q x') = (x:ℂ) - Complex.I := by
    unfold diskLogPt
    rw [hqx]
    exact N21_3.chart_jCoord hr hfar
  have hexp : ∀ z ∈ IGBlueprint.H, Complex.exp (ψ (q z)) = f z := by
    intro z hz
    rw [(hψe _ (hqH z hz)).1, hdisk z hz]
  refine ⟨hexp, by rw [(hψe _ hqx').1, hdisk']; ring, ?_⟩
  have hsum : ∀ z ∈ IGBlueprint.H, β z + alpha b s (q z) + (ψ (q z)).im = a z := by
    intro z hz
    have h1 : (ψ (q z)).im = (q z).im + b.U s + (qLog b s (f z)).im := by
      rw [hψw _ (hqH z hz), hdisk z hz]
      simp [Complex.add_im, Complex.mul_im]
    have h2 : alpha b s (q z) = (qLog b s (f z)).im - (lLog b s (f z)).im := by
      unfold alpha
      rw [hdisk z hz, Complex.sub_im]
    have h3 : exteriorPhase b s (f z) =
        2 * (qLog b s (f z)).im - (lLog b s (f z)).im - π := rfl
    rw [ha z hz, h3, he z hz, h1, h2, (hqg z hz).2]
    ring
  have hne : (𝓝[IGBlueprint.H] (x':ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    show (x':ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]; simp
  have hqc : ContinuousAt q x' := (hqd.differentiableAt (hO.mem_nhds (hOe hxends))).continuousAt
  have hβ : Tendsto β (𝓝[IGBlueprint.H] (x':ℂ)) (𝓝 (β x')) :=
    (hl.1 _ hxends).tendsto.mono_left (nhdsWithin_mono _ hHends)
  have hα : Tendsto (fun z => alpha b s (q z)) (𝓝[IGBlueprint.H] (x':ℂ))
      (𝓝 (alpha b s (q x'))) :=
    (hαl.1.continuousAt (hopen.mem_nhds hqx')).tendsto.comp
      (hqc.tendsto.mono_left nhdsWithin_le_nhds)
  have hψ : Tendsto (fun z => (ψ (q z)).im) (𝓝[IGBlueprint.H] (x':ℂ)) (𝓝 (ψ (q x')).im) :=
    (Complex.continuous_im.tendsto _).comp
      ((hψd.differentiableAt (hopen.mem_nhds hqx')).continuousAt.tendsto.comp
        (hqc.tendsto.mono_left nhdsWithin_le_nhds))
  have h1 : Tendsto a (𝓝[IGBlueprint.H] (x':ℂ))
      (𝓝 (β x' + alpha b s (q x') + (ψ (q x')).im)) :=
    ((hβ.add hα).add hψ).congr' (eventually_nhdsWithin_of_forall hsum)
  have h2 := tendsto_nhds_unique h1 hx.2.2.2
  rw [h2]
  cases e <;> simp [Side.sign, Side.select]

end Items
end IGBlueprint.Lib.N27_1.Q025
