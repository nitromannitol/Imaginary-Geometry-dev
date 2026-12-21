import IGBlueprint.Lib.N8_2JordanLimit

/-! # Node 8.2, row 15 (C3): chart codes with moving disk coordinates

`N8_2DiskTransfer.tendsto_code_of_disk` reads the chart codes through a fixed coordinate map
`c : K → closedBall 0 1`. The incident charts of 7.3 are half-plane charts with distinguished
accesses (`StripChart`). Read through the normalized disk maps, their coordinates move with `n`,
because the disk preimages of the accesses move. This file allows moving coordinates `c n → c₀`
uniformly:

* `tendstoUniformly_comp_moving`: if `φ n → ψ` uniformly on a compact `S`, `ψ` is continuous on
  `S`, and `c n → c₀` uniformly with values in `S`, then `φ n ∘ c n → ψ ∘ c₀` uniformly.
* `tendsto_preimage`: boundary preimages converge. Let `φ n → g` uniformly on a compact `S`, with
  `g` continuous and injective on `S`. If `φ n (a n) = x n → g a₀`, then `a n → a₀`.
* `tendsto_code_of_disk_moving`: the chart codes `z ↦ M n (pt (φ n (c n z)))` converge in
  `C(K, Sph)`.
* `tendsto_code_curve_moving`: C3 from the boundary curves (`N8_2JordanLimit`), with moving
  coordinates.

Corollary 2.4 of Pommerenke is the explicit premise `hP`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ComplexOrder

namespace IGBlueprint.Lib.N8_2Moving

open IGBlueprint IGBlueprint.Lib

/-- **Uniform convergence along moving coordinates.** -/
theorem tendstoUniformly_comp_moving {ι X Y : Type*} [PseudoMetricSpace Y] {p : Filter ι}
    {φ : ι → ℂ → Y} {ψ : ℂ → Y} {S : Set ℂ} (hS : IsCompact S) (hψ : ContinuousOn ψ S)
    (h1 : TendstoUniformlyOn φ ψ p S) {c : ι → X → ℂ} {c₀ : X → ℂ} (hc : ∀ i x, c i x ∈ S)
    (hc₀ : ∀ x, c₀ x ∈ S) (hcu : TendstoUniformly c c₀ p) :
    TendstoUniformly (fun i x => φ i (c i x)) (fun x => ψ (c₀ x)) p := by
  have hu : UniformContinuousOn ψ S := hS.uniformContinuousOn_of_continuous hψ
  rw [Metric.tendstoUniformlyOn_iff] at h1
  rw [Metric.tendstoUniformly_iff] at hcu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  filter_upwards [hcu δ hδ, h1 (ε / 2) (half_pos hε)] with i hci hφi x
  calc dist (ψ (c₀ x)) (φ i (c i x))
      ≤ dist (ψ (c₀ x)) (ψ (c i x)) + dist (ψ (c i x)) (φ i (c i x)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add (hδε (c₀ x) (hc₀ x) (c i x) (hc i x) (hci x)) (hφi (c i x) (hc i x))
    _ = ε := add_halves ε

/-- **Boundary preimages converge** under uniformly convergent maps with an injective limit. -/
theorem tendsto_preimage {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {S : Set ℂ} (hS : IsCompact S)
    (hgc : ContinuousOn g S) (hgi : InjOn g S) (hu : TendstoUniformlyOn φ g atTop S)
    {a : ℕ → ℂ} {a₀ : ℂ} (ha : ∀ n, a n ∈ S) (ha₀ : a₀ ∈ S)
    {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 (g a₀))) (hφa : ∀ n, φ n (a n) = x n) :
    Tendsto a atTop (𝓝 a₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (S \ ball a₀ ε).eq_empty_or_nonempty with hE | hne
  · refine ⟨0, fun n _ => ?_⟩
    by_contra hcon
    have h : a n ∈ S \ ball a₀ ε := ⟨ha n, hcon⟩
    rw [hE] at h
    simp at h
  have hT : IsCompact (S \ ball a₀ ε) := hS.diff isOpen_ball
  obtain ⟨z₀, hz₀, hmin⟩ := hT.exists_isMinOn hne
    (continuous_dist.comp_continuousOn ((hgc.mono sdiff_subset).prodMk continuousOn_const))
  have hm : 0 < dist (g z₀) (g a₀) := by
    refine dist_pos.2 fun h => hz₀.2 ?_
    rw [hgi hz₀.1 ha₀ h]
    exact mem_ball_self hε
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hx _ (half_pos hm)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hu _ (half_pos hm))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  by_contra hcon
  have hT' : a n ∈ S \ ball a₀ ε := ⟨ha n, hcon⟩
  have h1 : dist (g z₀) (g a₀) ≤ dist (g (a n)) (g a₀) := isMinOn_iff.1 hmin _ hT'
  have h2 : dist (g (a n)) (φ n (a n)) < dist (g z₀) (g a₀) / 2 :=
    hN₂ n (le_of_max_le_right hn) (a n) (ha n)
  have h3 : dist (x n) (g a₀) < dist (g z₀) (g a₀) / 2 := hN₁ n (le_of_max_le_left hn)
  rw [hφa] at h2
  have h4 := dist_triangle (g (a n)) (x n) (g a₀)
  linarith

section Sphere

attribute [local instance] CurveBorel.sphMetric

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- **Chart codes converge along moving disk coordinates.** -/
theorem tendsto_code_of_disk_moving {c : ℕ → N42_1ChartRead.K → ℂ}
    {c₀ : N42_1ChartRead.K → ℂ} (hc : ∀ n z, c n z ∈ closedBall (0 : ℂ) 1)
    (hc₀ : ∀ z, c₀ z ∈ closedBall (0 : ℂ) 1) (hcu : TendstoUniformly c c₀ atTop)
    {φ : ℕ → ℂ → ℂ} {ψ : ℂ → ℂ} (hφ : ∀ n, ContinuousOn (φ n) (closedBall 0 1))
    (hψ : ContinuousOn ψ (closedBall 0 1)) (hU : TendstoUniformlyOn φ ψ atTop (ball 0 1))
    {M : ℕ → Sph → Sph} {M₀ : Sph → Sph} (hM : TendstoUniformly M M₀ atTop)
    (hM₀ : Continuous M₀) {Fn : ℕ → C(N42_1ChartRead.K, Sph)} {F : C(N42_1ChartRead.K, Sph)}
    (hFn : ∀ n z, Fn n z = M n (pt (φ n (c n z)))) (hF : ∀ z, F z = M₀ (pt (ψ (c₀ z)))) :
    Tendsto Fn atTop (𝓝 F) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have h1 : TendstoUniformlyOn φ ψ atTop (closedBall 0 1) := by
    have h := N8_2DiskTransfer.tendstoUniformlyOn_closure (s := ball (0 : ℂ) 1)
      (fun n => by rw [hcl]; exact hφ n) (by rw [hcl]; exact hψ) hU
    rwa [hcl] at h
  have hA : IsCompact (ψ '' closedBall 0 1) := (isCompact_closedBall 0 1).image_of_continuousOn hψ
  have h2 := N8_2DiskTransfer.tendstoUniformlyOn_pt_comp hA h1
  have hψpt : ContinuousOn (fun w => pt (ψ w)) (closedBall 0 1) :=
    (OnePoint.continuous_coe : Continuous pt).comp_continuousOn hψ
  have h3 := tendstoUniformly_comp_moving (isCompact_closedBall 0 1) hψpt h2 hc hc₀ hcu
  have h4 := N8_2DiskTransfer.tendstoUniformlyOn_comp_unif hM hM₀
    (h3.tendstoUniformlyOn (s := univ))
  rw [Metric.tendstoUniformlyOn_iff] at h4
  refine ContinuousMap.tendsto_iff_tendstoUniformly.2 ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h4 ε hε] with n hn z
  show dist (F z) (Fn n z) < ε
  rw [hFn, hF]
  exact hn z (mem_univ z)

/-- **Row 15 (C3) chart codes from the boundary curves, along moving disk coordinates.** It is
`N8_2JordanLimit.tendsto_code_curve` with coordinates `c n → c₀` uniformly in place of a fixed
`c`. Corollary 2.4 is the premise `hP`. -/
theorem tendsto_code_curve_moving (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ} (hfr : ∀ n, frontier (G n) = γ n '' sphere 0 1)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    {s₀ : ℂ} (hs₀ : s₀ ∈ sphere (0 : ℂ) 1) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z (γ₀ s₀) → (z ∈ G n ↔ z ∈ D))
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0)
    (hφc : ∀ n, ContinuousOn (φ n) (closedBall 0 1)) (hgc : ContinuousOn g (closedBall 0 1))
    {c : ℕ → N42_1ChartRead.K → ℂ} {c₀ : N42_1ChartRead.K → ℂ}
    (hc : ∀ n z, c n z ∈ closedBall (0 : ℂ) 1) (hc₀ : ∀ z, c₀ z ∈ closedBall (0 : ℂ) 1)
    (hcu : TendstoUniformly c c₀ atTop)
    {M : ℕ → Sph → Sph} {M₀ : Sph → Sph} (hM : TendstoUniformly M M₀ atTop)
    (hM₀ : Continuous M₀) {Fn : ℕ → C(N42_1ChartRead.K, Sph)} {F : C(N42_1ChartRead.K, Sph)}
    (hFn : ∀ n z, Fn n z = M n (pt (φ n (c n z)))) (hF : ∀ z, F z = M₀ (pt (g (c₀ z)))) :
    Tendsto Fn atTop (𝓝 F) :=
  tendsto_code_of_disk_moving hc hc₀ hcu hφc hgc
    (N8_2JordanLimit.tendstoUniformlyOn_far_curve hP hr hrR hB hfr hγc hγi hγ₀c hγ₀i hγu hs₀
      hρ hagree hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg')
    hM hM₀ hFn hF

end Sphere

end IGBlueprint.Lib.N8_2Moving
