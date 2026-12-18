import IGBlueprint.Lib.N4_1BVNearby
import IGBlueprint.Lib.N4_6Component

/-! Rectification at an accessible boundary point of a receiving component.
The boundary of the physical component is allowed to contain a slit or
accumulating contacts. The disk coordinate is reflected in the post-stop
half-plane, using escape of compact subsets of the physical component. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_6RoundCollar

open InteractingSLE
open SupercriticalConformalCovariance
open QuantumZipper.CA (cayleyInv cayley)
open IGBlueprint.Lib.N4_1BVReflect IGBlueprint.Lib.N4_1BVFlat

/-- A normalized disk chart approaches unit modulus along any sequence in its
physical domain converging to a boundary point. -/
theorem norm_tendsto_at_boundary {α : Type*} {L : Filter α} {U : Set ℂ} (hU : IsOpen U)
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1)) {f : α → ℂ} {y : ℂ}
    (hf : Tendsto f L (𝓝 y)) (hy : y ∉ U) (hm : ∀ᶠ z in L, f z ∈ U) :
    Tendsto (fun z => ‖ψ (f z)‖) L (𝓝 1) := by
  let g := invFunOn ψ U
  have hg := isConformalBijection_invFunOn hU hψ
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro s hs
    by_cases hneg : s < 0
    · exact Eventually.of_forall fun z => hneg.trans_le (norm_nonneg _)
    let K := closedBall (0 : ℂ) s
    have hK : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hs
    have hLc : IsCompact (g '' K) := (isCompact_closedBall _ _).image_of_continuousOn (hg.1.continuousOn.mono hK)
    have hLy : y ∉ g '' K := fun h => hy ((image_subset_iff.2 (hg.2.mapsTo.mono hK subset_rfl)) h)
    filter_upwards [hm,hf.eventually (hLc.isClosed.isOpen_compl.mem_nhds hLy)] with z hz hz'
    by_contra! hn
    apply hz'
    exact ⟨ψ (f z),mem_closedBall_zero_iff.2 hn,hψ.2.injOn.leftInvOn_invFunOn hz⟩
  · intro s hs
    filter_upwards [hm] with z hz
    exact (mem_ball_zero_iff.1 (hψ.2.mapsTo hz)).trans hs

/-- The disk map of a physical receiving component has a holomorphic boundary
extension in an incoming half-plane chart. The required hypothesis is only
that the image of each nearby real point is outside the receiving component.
Rotating the disk at the opening produces a half-plane chart with a genuine
upper-half-ball in its image. -/
theorem round_collar {U : Set ℂ} (hU : IsOpen U) {ψ f : ℂ → ℂ}
    (hψ : IsConformalBijection ψ U (ball 0 1)) {r : ℝ} (hr : 0 < r)
    (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) r ∩ QuantumZipper.H))
    (hm : MapsTo f (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hb : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r →
      ∃ y ∉ U, Tendsto f (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 y)) :
    ∃ δ > 0, δ < r ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (0 : ℂ) δ) ∧
      EqOn G (ψ ∘ f) (ball (0 : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → ‖G z‖ = 1) ∧
      Tendsto (ψ ∘ f) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 (G 0)) ∧
      ∃ β : ℂ, ‖β‖ = 1 ∧ β * G 0 = -1 ∧
        Tendsto (fun z => cayleyInv (β * ψ (f z))) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 0) ∧
        ∃ ε > 0, ball (0 : ℂ) ε ∩ QuantumZipper.H ⊆ (fun z => cayleyInv (β * ψ (f z))) '' (ball (0 : ℂ) δ ∩ QuantumZipper.H) := by
  let g := ψ ∘ f
  have hlim (t : ℝ) (ht : (t : ℂ) ∈ ball (0 : ℂ) r) :
      Tendsto (fun z => ‖g z‖) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 1) := by
    obtain ⟨y,hy,hfy⟩ := hb t ht
    apply norm_tendsto_at_boundary hU hψ hfy hy
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht),self_mem_nhdsWithin] with z hz hzH
    exact hm ⟨hz,hzH⟩
  have he : ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ), g z ≠ 0 := by
    have h := (hlim 0 (by simpa using (mem_ball_self hr : (0 : ℂ) ∈ ball 0 r))).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact h.mono fun z hz => norm_pos_iff.1 hz
  obtain ⟨e,he,hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 he)
  let δ := min e r / 2
  have hδ : 0 < δ := div_pos (lt_min he hr) (by norm_num)
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_right e r]
  have hδe : δ < e := by dsimp [δ]; linarith [min_le_left e r]
  have hsub : ball (0 : ℂ) δ ∩ QuantumZipper.H ⊆ ball (0 : ℂ) r ∩ QuantumZipper.H :=
    inter_subset_inter (ball_subset_ball hδr.le) subset_rfl
  have hd : DifferentiableOn ℂ g (ball (0 : ℂ) δ ∩ QuantumZipper.H) :=
    hψ.1.comp (hfd.mono hsub) (hm.mono hsub subset_rfl)
  obtain ⟨G,hG,hEq,hreal⟩ := disk_extension_of_norm_limit (x := 0) hδ hd
    (fun z hz => hball (ball_subset_ball hδe.le (by simpa using hz.1)) hz.2)
    (fun t ht => hlim t (ball_subset_ball hδr.le (by simpa using ht)))
  have hG0 : Tendsto g (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 (G 0)) := by
    have hc : ContinuousAt G (0 : ℂ) := (hG.differentiableAt
      (isOpen_ball.mem_nhds (by simpa using (mem_ball_self hδ : (0 : ℂ) ∈ ball 0 δ)))).continuousAt
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ),self_mem_nhdsWithin] with z hz hzH
    exact hEq ⟨by simpa using hz,hzH⟩
  obtain ⟨β,hβ,hβlim,ε,hε,hεsub⟩ := local_collar_of_round_extension (x := 0) hδ hG hEq hreal
    (hψ.2.mapsTo.comp (hm.mono hsub subset_rfl))
  have hβG : β * G 0 = -1 := by
    have h1 := tendsto_const_nhds (x := β) |>.mul hG0
    have h2 := ((QuantumZipper.CA.differentiableAt_cayley (by simp : (0 : ℂ)+I ≠ 0)).continuousAt.tendsto.comp hβlim)
    rw [show cayley 0 = -1 by simp [cayley, I_ne_zero]] at h2
    have h3 : Tendsto (fun z => β * g z) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 (-1)) := by
      refine h2.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ),self_mem_nhdsWithin] with z hz hzH
      have hn : β * g z ≠ 1 := by
        intro hh
        have hN : ‖β*g z‖ < 1 := by
          rw [norm_mul,hβ,one_mul]
          exact mem_ball_zero_iff.1 (hψ.2.mapsTo (hm (hsub ⟨hz,hzH⟩)))
        rw [hh,norm_one] at hN
        exact (lt_irrefl _) hN
      exact QuantumZipper.CA.cayley_cayleyInv hn
    have hcl : (0 : ℂ) ∈ closure QuantumZipper.H := by
      change (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im 0]
      simp
    haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact tendsto_nhds_unique h1 h3
  exact ⟨δ,hδ,hδr,G,by simpa using hG,by simpa [g] using hEq,by simpa using hreal,hG0,
    β,hβ,hβG,by simpa [g] using hβlim,ε,hε,by simpa [g] using hεsub⟩

end IGBlueprint.Lib.N4_6RoundCollar
