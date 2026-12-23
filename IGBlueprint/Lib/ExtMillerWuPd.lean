import IGBlueprint.Lib.ExtMillerWuPk

/-!
# Miller–Wu, intersection dimension: the pockets of the curve as charts
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (Hbar)
open InteractingSLE
open IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region
open IGBlueprint.Lib.ExtYu (ptInj ptCont ptOpen pt_ne ptValue mem_Hbar_iff)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {c : Curve} {p : Pocket} {η : ℝ → ℂ}

theorem chart_fin (hg : Good c) (hp : p.ofChord c) {z : ℂ} (hz : z ∈ Hbar) : p.chart (pt z) ≠ pole := by
  intro h
  have hcl : p.chart (pt z) ∈ closure (onSphere p.dom) := by
    rw [← N6_6Branch.closed_image hp]; exact mem_image_of_mem _ (mem_Hbar_iff.2 hz)
  have h1 : c.run 1 = pole := hg.2.2.1
  rw [h, ← h1] at hcl
  have h2 := (run_mem hp hg.1 ⟨zero_le_one, le_rfl⟩).1 hcl
  have h3 : p.last = 1 := le_antisymm hp.2.2.1 h2.2
  have h4 : p.chart pole = pole := by rw [chart_pole hp, h3, h1]
  exact pt_ne z (chart_inj hp (mem_Hbar_iff.2 hz) N1_1.pole_mem_closure_half (h.trans h4.symm))

theorem chart_co (hg : Good c) (hp : p.ofChord c) {z : ℂ} (hz : z ∈ Hbar) :
    p.chart (pt z) = pt (localCoord p.chart z) := (ptValue (chart_fin hg hp hz)).symm

theorem shore_not_H {x : Sph} {σ : Side} (hx : x ∈ shore σ) {z : ℂ} (hz : z ∈ QuantumZipper.H) : x ≠ pt z := by
  rcases shore_cases hx with h | ⟨y, -, h⟩
  · rw [h]; exact (pt_ne z).symm
  · rw [h]
    intro h'
    have : (y : ℂ) = z := ptInj h'
    rw [← this] at hz
    exact lt_irrefl _ (show (0 : ℝ) < (y : ℂ).im from hz)

/-- **The chart of a pocket.** -/
theorem pk_of_pocket (hg : Good c) (hp : p.ofChord c) (htr : c.finiteTrace = η '' Ici 0) :
    Pk η (localCoord p.chart) (points p.dom) := by
  have hcont : ContinuousOn (localCoord p.chart) Hbar := by
    have h1 : ContinuousOn (fun z : ℂ => p.chart (pt z)) Hbar :=
      (chart_cont hp).comp ptCont.continuousOn fun z hz => mem_Hbar_iff.2 hz
    intro z hz
    have h2 := h1 z hz
    rw [ContinuousWithinAt, chart_co hg hp hz] at h2
    refine (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff (f := localCoord p.chart)).2 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact chart_co hg hp hw
  have hinj : InjOn (localCoord p.chart) Hbar := fun z hz w hw h => by
    refine ptInj (chart_inj hp (mem_Hbar_iff.2 hz) (mem_Hbar_iff.2 hw) ?_)
    rw [chart_co hg hp hz, chart_co hg hp hw, h]
  have himg : localCoord p.chart '' QuantumZipper.H = points p.dom := (N4_5J.pocket_facts hp).2.2.2.1
  refine ⟨hcont, hinj, (N4_5J.pocket_facts hp).1, himg, ?_, fun q hq hFq => ?_, fun z hz => ?_⟩
  · obtain ⟨z₀, hz₀, he⟩ := hp.2.2.2.1
    rw [htr] at hz₀ he
    exact ⟨z₀, hz₀, he⟩
  · refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    have hD : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ points p.dom := h𝒰 self_mem_nhdsWithin
    have hmem : ∀ᶠ z in (𝒰 : Filter ℂ), pt (Function.invFunOn (localCoord p.chart) QuantumZipper.H z) ∈ closure half := by
      filter_upwards [hD] with z hz
      exact mem_Hbar_iff.2 (H_sub_Hbar (Function.invFunOn_mem (by rw [← himg] at hz; exact hz)))
    obtain ⟨s, hs, hlim⟩ := (isClosed_closure.isCompact : IsCompact (closure half)).ultrafilter_le_nhds
      (𝒰.map fun z => pt (Function.invFunOn (localCoord p.chart) QuantumZipper.H z)) (le_principal_iff.2 hmem)
    have hlim' : Tendsto (fun z => pt (Function.invFunOn (localCoord p.chart) QuantumZipper.H z)) (𝒰 : Filter ℂ)
      (𝓝[closure half] s) := tendsto_nhdsWithin_iff.2 ⟨hlim, hmem⟩
    have h1 := (chart_cont hp s hs).tendsto.comp hlim'
    have h2 : Tendsto (fun z : ℂ => pt z) (𝒰 : Filter ℂ) (𝓝 (pt (localCoord p.chart q))) :=
      (ptCont.tendsto _).comp (tendsto_id'.2 (h𝒰.trans nhdsWithin_le_nhds))
    have h3 : p.chart s = pt (localCoord p.chart q) := by
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [hD] with z hz
      have h4 : z ∈ localCoord p.chart '' QuantumZipper.H := by rw [himg]; exact hz
      show pt z = p.chart (pt _)
      rw [chart_co hg hp (H_sub_Hbar (Function.invFunOn_mem h4)), Function.invFunOn_eq h4]
    rw [← chart_co hg hp hq] at h3
    have h5 := chart_inj hp hs (mem_Hbar_iff.2 hq) h3
    rw [h5] at hlim
    exact (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff (f := Function.invFunOn (localCoord p.chart) QuantumZipper.H)).2 hlim
  · have h1 : pt z ∈ closure (onSphere p.dom) := ExtYu.Pair.closure_pt.1 hz.1
    rw [← N6_6Branch.closed_image hp] at h1
    obtain ⟨s, hs, he⟩ := h1
    have hsp : s ≠ pole := by
      rintro rfl
      rw [chart_pole hp] at he
      exact shore_not_H (left_contacts hp rfl).2.2 hz.2 he
    refine ⟨value s, mem_Hbar_iff.1 (by rwa [ptValue hsp]), ?_⟩
    refine ptInj ?_
    rw [← chart_co hg hp (mem_Hbar_iff.1 (by rwa [ptValue hsp])), ptValue hsp, he]

end IGBlueprint.Lib.ExtMillerWu
