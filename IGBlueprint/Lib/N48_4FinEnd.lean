import IGBlueprint.Lib.N36_2FinRun

/-!
# Node 48.4: the end of a lift through a chart with countable fibers
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace IGBlueprint.Lib.N48_4Fin
open IGBlueprint IGBlueprint.Lib

section End
attribute [local instance] CurveBorel.sphMetric

/-- **The end of a lift.** A path in a compact set whose image converges, under a map with countable fibers, converges. -/
theorem lift_end {F : Sph → Sph} {K : Set Sph} (hK : IsCompact K) (hF : ContinuousOn F K) {δ : ℝ → Sph} {e : ℝ} (he : 0 < e)
    (hδ : ContinuousOn δ (Ico 0 e)) (hm : MapsTo δ (Ico 0 e) K) {y : Sph} (hy : Tendsto (F ∘ δ) (𝓝[<] e) (𝓝 y))
    (hc : {x ∈ K | F x = y}.Countable) : ∃ ξ ∈ K, Tendsto δ (𝓝[<] e) (𝓝 ξ) ∧ F ξ = y := by
  have hev : ∀ᶠ r in 𝓝[<] e, r ∈ Ico 0 e := Ico_mem_nhdsLT he
  have hle : Filter.map δ (𝓝[<] e) ≤ 𝓟 K := le_principal_iff.2 (hev.mono fun r hr => hm hr)
  have key : ∀ {ξ : Sph}, MapClusterPt ξ (𝓝[<] e) δ → ξ ∈ K ∧ F ξ = y := by
    intro ξ h
    have h1 : ξ ∈ K := by
      have := h.clusterPt.mem_closure_of_mem K (le_principal_iff.1 hle)
      rwa [hK.isClosed.closure_eq] at this
    refine ⟨h1, ?_⟩
    have h2 : ClusterPt (F ξ) (Filter.map F (Filter.map δ (𝓝[<] e))) := by
      have h3 : ClusterPt ξ (Filter.map δ (𝓝[<] e) ⊓ 𝓟 K) := by rw [inf_eq_left.2 hle]; exact h
      have h4 : Tendsto F (𝓝 ξ ⊓ (Filter.map δ (𝓝[<] e) ⊓ 𝓟 K)) (𝓝 (F ξ) ⊓ Filter.map F (Filter.map δ (𝓝[<] e))) := by
        refine tendsto_inf.2 ⟨?_, tendsto_map.mono_left (inf_le_right.trans inf_le_left)⟩
        exact (hF ξ h1).mono_left (inf_le_inf_left _ inf_le_right)
      have : NeBot (𝓝 ξ ⊓ (Filter.map δ (𝓝[<] e) ⊓ 𝓟 K)) := h3
      exact h4.neBot
    rw [Filter.map_map] at h2
    have h5 : ClusterPt (F ξ) (𝓝 y) := h2.mono hy
    exact eq_of_nhds_neBot h5
  have : NeBot (𝓝[<] e) := inferInstance
  obtain ⟨p, hpK, hp⟩ := hK (f := Filter.map δ (𝓝[<] e)) hle
  refine ⟨p, hpK, hK.le_nhds_of_unique_clusterPt (le_principal_iff.1 hle) fun q hqK hq => ?_, (key hp).2⟩
  by_contra hne
  have hd : 0 < dist q p := dist_pos.2 hne
  obtain ⟨ρ, hρS, hρ⟩ : ∃ ρ, ρ ∉ (fun x => dist x p) '' {x ∈ K | F x = y} ∧ ρ ∈ Ioo 0 (dist q p) := by
    obtain ⟨ρ, h1, h2⟩ := ((hc.image fun x => dist x p).dense_compl ℝ).exists_mem_open (isOpen_Ioo (a := (0:ℝ)) (b := dist q p)) ⟨dist q p / 2, by constructor <;> linarith⟩
    exact ⟨ρ, h1, h2⟩
  have hfr : ∃ᶠ r in 𝓝[<] e, δ r ∈ {x ∈ K | dist x p = ρ} := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨l, hl, hlU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' he).1 (inter_mem hU hev)
    have f1 : ∃ᶠ r in 𝓝[<] e, dist (δ r) p < ρ := by
      have := (mapClusterPt_iff_frequently.1 hp) (Metric.ball p ρ) (Metric.ball_mem_nhds p hρ.1)
      exact this
    have f2 : ∃ᶠ r in 𝓝[<] e, ρ < dist (δ r) p := by
      have := (mapClusterPt_iff_frequently.1 hq) {x | ρ < dist x p} ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hρ.2)
      exact this
    obtain ⟨r₁, h1, h1'⟩ := (f1.and_eventually (Ioo_mem_nhdsLT hl)).exists
    obtain ⟨r₂, h2, h2'⟩ := (f2.and_eventually (Ioo_mem_nhdsLT hl)).exists
    have hsub : uIcc r₁ r₂ ⊆ Ioo l e := ordConnected_Ioo.uIcc_subset h1' h2'
    have hcd : ContinuousOn (fun r => dist (δ r) p) (uIcc r₁ r₂) :=
      (continuous_id.dist (continuous_const (y := p))).comp_continuousOn (hδ.mono fun r hr => (hlU (hsub hr)).2)
    obtain ⟨r, hr, h3⟩ := intermediate_value_uIcc hcd (mem_uIcc_of_le h1.le h2.le)
    exact ⟨r, (hlU (hsub hr)).1, hm (hlU (hsub hr)).2, h3⟩
  have hcp : IsCompact {x ∈ K | dist x p = ρ} := hK.inter_right (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
  obtain ⟨z, hz, hzc⟩ := hcp.exists_mapClusterPt_of_frequently hfr
  exact hρS ⟨z, key hzc, hz.2⟩
end End
end IGBlueprint.Lib.N48_4Fin
