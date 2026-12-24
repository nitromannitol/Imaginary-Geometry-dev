import IGBlueprint.Lib.N17_2Chart

/-!
# Node 78.1, `ChamberStep`: two charts of one region which agree at the two marks

`match_charts`: `f` is a chart of `U`, `g` a chart of `W`, `K` is conformal from `U` to `W`. If `K ∘ f` and `g` have the same limits at `0` and at infinity
(read by any map `P` with a continuous extension `G` of `P ∘ g`), then `K ∘ f` is `g` after a dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_2Chart
open SupercriticalConformalCovariance (IsConformalBijection)

/-- A map into the half-plane whose image under `G` tends to a value which `G` takes only at `q₀` tends to `q₀`. -/
theorem lim_of {ι : Type} {l : Filter ι} {θ : ι → ℂ} (hθ : ∀ᶠ i in l, θ i ∈ QuantumZipper.H) {G : SphereMap} (hG : ContinuousOn G (closure half)) {e q₀ : Sph}
    (h : ∀ q ∈ closure half, G q = e → q = q₀) (ht : Tendsto (fun i => G (pt (θ i))) l (𝓝 e)) : Tendsto (fun i => pt (θ i)) l (𝓝 q₀) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro q hq
  have hmap : map (fun i => pt (θ i)) l ≤ 𝓟 half := tendsto_principal.2 (hθ.mono fun i hi => mem_half.2 hi)
  have hqc : q ∈ closure half := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq hmap)
  refine h q hqc ?_
  have hcl : MapClusterPt (G q) l (G ∘ fun i => pt (θ i)) := by
    refine MapClusterPt.tendsto_comp' ?_ hq
    exact (hG q hqc).tendsto.mono_left (inf_le_inf_left _ (hmap.trans (principal_mono.2 subset_closure)))
  exact eq_of_nhds_neBot (ClusterPt.mono hcl ht)

theorem match_charts {f K g : ℂ → ℂ} {U W : Set ℂ} (hf : IsConformalBijection f QuantumZipper.H U) (hK : IsConformalBijection K U W)
    (hg : IsConformalBijection g QuantumZipper.H W) {P : ℂ → Sph} {G : SphereMap} (hG : ContinuousOn G (closure half))
    (val : ∀ z ∈ QuantumZipper.H, G (pt z) = P (g z)) {e₀ e₁ : Sph} (h0 : ∀ q ∈ closure half, G q = e₀ → q = pt 0)
    (h1 : ∀ q ∈ closure half, G q = e₁ → q = pole) (t0 : Tendsto (fun z => P (K (f z))) (𝓝[QuantumZipper.H] 0) (𝓝 e₀))
    (t1 : Tendsto (fun z => P (K (f z))) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 e₁)) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ QuantumZipper.H, K (f z) = g ((a : ℂ) * z) := by
  set θ := Function.invFunOn g QuantumZipper.H ∘ (K ∘ f) with hθ
  have hθc : IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hg) (InteractingSLE.isConformalBijection_comp hK hf)
  have hgθ : ∀ z ∈ QuantumZipper.H, g (θ z) = K (f z) := fun z hz => (Function.invFunOn_pos (hg.2.surjOn (hK.2.mapsTo (hf.2.mapsTo hz)))).2
  have key : ∀ z ∈ QuantumZipper.H, G (pt (θ z)) = P (K (f z)) := fun z hz => by rw [val _ (hθc.2.mapsTo hz), hgθ z hz]
  have hH : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 QuantumZipper.H, z ∈ QuantumZipper.H := mem_inf_of_right (mem_principal_self _)
  have hinf : Tendsto θ (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (cobounded ℂ) := by
    have hcob : comap pt (𝓝 pole) = cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.comap_coe_nhds_infty
    refine (tendsto_comap_iff.2 ?_).mono_right hcob.le
    exact lim_of (hH.mono fun z hz => hθc.2.mapsTo hz) hG h1 (t1.congr' (hH.mono fun z hz => (key z hz).symm))
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθc hinf
  have hz : Tendsto (fun z => pt (θ z)) (𝓝[QuantumZipper.H] 0) (𝓝 (pt 0)) :=
    lim_of (eventually_mem_nhdsWithin.mono fun z hz => hθc.2.mapsTo hz) hG h0 (t0.congr' (eventually_mem_nhdsWithin.mono fun z hz => (key z hz).symm))
  have hz' : Tendsto (fun z => pt (θ z)) (𝓝[QuantumZipper.H] 0) (𝓝 (pt (b : ℂ))) := by
    have h2 : Tendsto (fun z : ℂ => (a : ℂ) * z + b) (𝓝[QuantumZipper.H] 0) (𝓝 (b : ℂ)) := by
      have : Continuous fun z : ℂ => (a : ℂ) * z + b := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((OnePoint.continuous_coe.tendsto (b : ℂ)).comp h2).congr' (eventually_mem_nhdsWithin.mono fun z hz => congrArg pt (hab z hz).symm)
  have hne : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩)
    · show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
      simp; linarith
    · rw [dist_comm, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hb : (b : ℂ) = 0 := OnePoint.coe_injective (tendsto_nhds_unique hz' hz)
  exact ⟨a, ha, fun z hz => by rw [← hgθ z hz, hab z hz, hb, add_zero]⟩

end IGBlueprint.Lib.N78_Mxh
