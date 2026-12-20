import IGBlueprint.Lib.N4_6RoundCollar
import IGBlueprint.Lib.N4_6ComponentAccess

/-! The common physical forward bank selects the same boundary value of the
normalized component's disk chart in two distinct post-stop coordinates. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N4_6CommonRotation

open SupercriticalConformalCovariance IGBlueprint.Lib.N4_6RoundCollar
open IGBlueprint.Lib.N4_1BVReflect
open QuantumZipper (H Hbar)

/-- A disk chart extends holomorphically across every real point with a
complete upper collar in its physical domain. -/
theorem disk_bank_extension {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ H)
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1)) {y : ℝ}
    {r : ℝ} (hr : 0 < r) (hcol : ball (y : ℂ) r ∩ H ⊆ U) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (y : ℂ) ρ) ∧
      EqOn G ψ (ball (y : ℂ) ρ ∩ H) ∧
      (∀ z ∈ ball (y : ℂ) ρ, z.im = 0 → ‖G z‖ = 1) := by
  have hlim (t : ℝ) (ht : (t : ℂ) ∈ ball (y : ℂ) r) :
      Tendsto (fun z => ‖ψ z‖) (𝓝[H] (t : ℂ)) (𝓝 1) := by
    refine norm_tendsto_at_boundary hU hψ (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
    · exact fun he => by have hh := hUH he; change 0 < (t : ℂ).im at hh; simp at hh
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht),self_mem_nhdsWithin] with z hz hzH
      exact hcol ⟨hz,hzH⟩
  have hn : ∀ᶠ z in 𝓝[H] (y : ℂ), ψ z ≠ 0 :=
    ((hlim y (mem_ball_self hr)).eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono
      fun z hz => norm_pos_iff.1 hz
  obtain ⟨δ,hδ,hδn⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hn)
  let ρ := min δ r / 2
  have hρ : 0 < ρ := div_pos (lt_min hδ hr) (by norm_num)
  have hρδ : ρ ≤ δ := by dsimp [ρ]; linarith [min_le_left δ r]
  have hρr : ρ ≤ r := by dsimp [ρ]; linarith [min_le_right δ r]
  obtain ⟨G,hG,hEq,hreal⟩ := disk_extension_of_norm_limit hρ
    (hψ.1.mono ((inter_subset_inter (ball_subset_ball hρr) subset_rfl).trans hcol))
    (fun z hz => hδn (ball_subset_ball hρδ hz.1) hz.2)
    (fun t ht => hlim t (ball_subset_ball hρr ht))
  exact ⟨ρ,hρ,hρr,G,hG,hEq,hreal⟩

/-- A disk chart has a genuine boundary value at every real point with a
complete upper collar in its physical domain. -/
theorem disk_bank_limit {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ H)
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1)) {y : ℝ}
    {r : ℝ} (hr : 0 < r) (hcol : ball (y : ℂ) r ∩ H ⊆ U) :
    ∃ w : ℂ, Tendsto ψ (𝓝[H] (y : ℂ)) (𝓝 w) := by
  obtain ⟨ρ,hρ,-,G,hG,hEq,-⟩ := disk_bank_extension hU hUH hψ hr hcol
  refine ⟨G (y : ℂ),?_⟩
  have hc := (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (y : ℂ) hρ),self_mem_nhdsWithin] with z hz hzH
        exact hEq ⟨hz,hzH⟩)

/-- At a common forward bank point, the reflected boundary value read in an
individual access agrees with the value read directly in physical space. -/
theorem extension_at_access {U : Set ℂ} (hUH : U ⊆ H) {ψ F G : ℂ → ℂ} {r : ℝ}
    (hFc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hFm : MapsTo F (ball (0 : ℂ) r ∩ H) U)
    (hGc : ContinuousOn G (ball (0 : ℂ) r))
    (hEq : EqOn G (ψ ∘ F) (ball (0 : ℂ) r ∩ H))
    {p y : ℝ} (hp : (p : ℂ) ∈ ball (0 : ℂ) r) (he : F p = y)
    {w : ℂ} (hψ : Tendsto ψ (𝓝[H] (y : ℂ)) (𝓝 w)) : G p = w := by
  have hF : Tendsto F (𝓝[H] (p : ℂ)) (𝓝 (y : ℂ)) := by
    rw [← he]
    exact (hFc _ ⟨hp,by simp [Hbar]⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.2 (Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp))
        ((show ∀ᶠ z in 𝓝[H] (p : ℂ), z ∈ H from self_mem_nhdsWithin).mono fun z hz => show z ∈ Hbar from le_of_lt (show 0 < z.im from hz)))))
  have hm : ∀ᶠ z in 𝓝[H] (p : ℂ), F z ∈ H := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp),self_mem_nhdsWithin] with z hz hzH
    exact hUH (hFm ⟨hz,hzH⟩)
  have hF' : Tendsto F (𝓝[H] (p : ℂ)) (𝓝[H] (y : ℂ)) := tendsto_inf.2 ⟨hF,tendsto_principal.2 hm⟩
  have hG : Tendsto (ψ ∘ F) (𝓝[H] (p : ℂ)) (𝓝 (G p)) := by
    have hc := (hGc _ hp).continuousAt (isOpen_ball.mem_nhds hp)
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp),self_mem_nhdsWithin] with z hz hzH
          exact hEq ⟨hz,hzH⟩)
  have hcl : (p : ℂ) ∈ closure H := by
    change (p : ℂ) ∈ closure QuantumZipper.H
    rw [InteractingSLE.closure_H]; simp [Hbar]
  haveI : (𝓝[H] (p : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique hG (hψ.comp hF')

/-- Two normalized disk access extensions through the same forward real bank
have identical opening values. The real access parameters may differ. -/
theorem same_opening {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ H) {ψ : ℂ → ℂ}
    (hψ : IsConformalBijection ψ U (ball 0 1))
    {F F' G G' : ℂ → ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hFc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hFc' : ContinuousOn F' (ball (0 : ℂ) r' ∩ Hbar))
    (hFm : MapsTo F (ball (0 : ℂ) r ∩ H) U)
    (hFm' : MapsTo F' (ball (0 : ℂ) r' ∩ H) U)
    (hGc : ContinuousOn G (ball (0 : ℂ) r)) (hGc' : ContinuousOn G' (ball (0 : ℂ) r'))
    (hEq : EqOn G (ψ ∘ F) (ball (0 : ℂ) r ∩ H))
    (hEq' : EqOn G' (ψ ∘ F') (ball (0 : ℂ) r' ∩ H))
    {L : Filter ℝ} [L.NeBot] {p p' : ℝ → ℝ} (hp : Tendsto p L (𝓝 0)) (hp' : Tendsto p' L (𝓝 0))
    (he : ∀ᶠ y in L, F (p y) = (y : ℂ) ∧ F' (p' y) = (y : ℂ) ∧
      ∃ ρ > 0, ball (y : ℂ) ρ ∩ H ⊆ U) : G 0 = G' 0 := by
  have hpC := (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hp
  have hpC' := (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hp'
  rw [ofReal_zero] at hpC hpC'
  have h1 := ((hGc _ (mem_ball_self hr)).continuousAt (ball_mem_nhds _ hr)).tendsto.comp hpC
  have h2 := ((hGc' _ (mem_ball_self hr')).continuousAt (ball_mem_nhds _ hr')).tendsto.comp hpC'
  have hEqL : ∀ᶠ y in L, G (p y) = G' (p' y) := by
    filter_upwards [he,hpC.eventually (ball_mem_nhds (0 : ℂ) hr),hpC'.eventually (ball_mem_nhds (0 : ℂ) hr')] with y hy hyP hyP'
    obtain ⟨hF,hF',ρ,hρ,hcol⟩ := hy
    obtain ⟨w,hw⟩ := disk_bank_limit hU hUH hψ hρ hcol
    exact (extension_at_access hUH hFc hFm hGc hEq hyP hF hw).trans
      (extension_at_access hUH hFc' hFm' hGc' hEq' hyP' hF' hw).symm
  exact tendsto_nhds_unique h1 (h2.congr' (hEqL.mono fun _ h => h.symm))

end IGBlueprint.Lib.N4_6CommonRotation
