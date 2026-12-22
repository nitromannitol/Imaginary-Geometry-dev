import IGBlueprint.Lib.N8_2Normal

/-! # Node 8.2, row 15 (C3): the limit domain from its closed-disk map

For `D = g '' ball 0 1` with `g` holomorphic and injective on the disk and continuous and
injective on the closed disk:

* `sphere_image_subset_frontier` and `frontier_eq_of_disk`: `frontier D = g '' sphere 0 1`;
* `ne_univ_of_disk`: `D ≠ univ`;
* `mem_closure_frontier_diff`: each boundary point `g s` is a limit of other frontier points.

With these the premises `hDu` and `hp` of `N8_2Normal.tendstoUniformlyOn_far'` follow, for
`p = g s₀`, and the limit boundary parametrization can be `g` itself. The consolidated statement
is `tendstoUniformlyOn_far_disk`. Corollary 2.4 is the premise `hP`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ComplexOrder

namespace IGBlueprint.Lib.N8_2DiskFrontier

/-- The circle is mapped into the frontier. -/
theorem sphere_image_subset_frontier {D : Set ℂ} {g : ℂ → ℂ} (hDo : IsOpen D)
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (him : g '' ball 0 1 = D) : g '' sphere 0 1 ⊆ frontier D := by
  intro x hx
  have hxD : x ∉ D := (N8_2ULC.boundary_of_disk hDo hgc hgi him).2 hx
  obtain ⟨s, hs, rfl⟩ := hx
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have h1 : g '' closure (ball (0 : ℂ) 1) ⊆ closure (g '' ball 0 1) :=
    ContinuousOn.image_closure (by rw [hcl]; exact hgc)
  have hgs : g s ∈ closure D := by
    rw [← him]
    exact h1 ⟨s, by rw [hcl]; exact sphere_subset_closedBall hs, rfl⟩
  rw [hDo.frontier_eq]
  exact ⟨hgs, hxD⟩

/-- **The frontier is the image of the circle.** -/
theorem frontier_eq_of_disk {D : Set ℂ} {g : ℂ → ℂ} (hDo : IsOpen D)
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (him : g '' ball 0 1 = D) : frontier D = g '' sphere 0 1 :=
  Subset.antisymm (N8_2ULC.boundary_of_disk hDo hgc hgi him).1
    (sphere_image_subset_frontier hDo hgc hgi him)

/-- The domain is not the whole plane. -/
theorem ne_univ_of_disk {D : Set ℂ} {g : ℂ → ℂ} (hDo : IsOpen D)
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (him : g '' ball 0 1 = D) : D ≠ univ := by
  intro h
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have h2 := sphere_image_subset_frontier hDo hgc hgi him (mem_image_of_mem g h1)
  rw [h, frontier_univ] at h2
  simp at h2

/-- **Boundary points are not isolated in the frontier.** -/
theorem mem_closure_frontier_diff {D : Set ℂ} {g : ℂ → ℂ} (hDo : IsOpen D)
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (him : g '' ball 0 1 = D) {s : ℂ} (hs : s ∈ sphere (0 : ℂ) 1) :
    g s ∈ closure (frontier D \ {g s}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 hgc s (sphere_subset_closedBall hs) ε hε
  obtain ⟨ρ, hρ, harc⟩ := N8_2ULC.exists_arc hδ
  obtain ⟨C, hCS, -, -, hCnt, -, -, hCd⟩ := harc s hs s hs (by rw [dist_self]; exact hρ)
  obtain ⟨u, huC, hus⟩ := hCnt.exists_ne s
  have huS : u ∈ sphere (0 : ℂ) 1 := hCS huC
  refine ⟨g u, ⟨sphere_image_subset_frontier hDo hgc hgi him (mem_image_of_mem g huS), ?_⟩, ?_⟩
  · intro h
    exact hus (hgi (sphere_subset_closedBall huS) (sphere_subset_closedBall hs) h)
  · rw [dist_comm]
    exact hcont u (sphere_subset_closedBall huS) (hCd u huC)

/-- **Row 15 (C3), the far change, from closed-disk data of the limit.** These premises of
`N8_2Normal.tendstoUniformlyOn_far'` are supplied here:
* the limit boundary parametrization is the limit map `g`, continuous and injective on the
  closed disk;
* the cap centre is a boundary point `p = g s₀`;
* `D ≠ univ` and `p ∈ closure (frontier D \ {p})`.

Corollary 2.4 is the premise `hP`. -/
theorem tendstoUniformlyOn_far_disk (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    {γ : ℕ → ℂ → ℂ} (hfr : ∀ n, frontier (G n) ⊆ γ n '' sphere 0 1)
    (hrange : ∀ n, γ n '' sphere 0 1 ⊆ (G n)ᶜ)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγu : TendstoUniformlyOn γ g atTop (sphere 0 1))
    {s₀ : ℂ} (hs₀ : s₀ ∈ sphere (0 : ℂ) 1) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z (g s₀) → (z ∈ G n ↔ z ∈ D))
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgc : ContinuousOn g (closedBall 0 1))
    (hgi : InjOn g (closedBall 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0) :
    TendstoUniformlyOn φ g atTop (ball 0 1) := by
  have hgib : InjOn g (ball 0 1) := hgi.mono ball_subset_closedBall
  have hDo : IsOpen D := by
    rw [← hgim]
    exact (N8_2Normal.open_connected_image hgd hgib).1
  have h0D : (0 : ℂ) ∈ D := by
    rw [← hgim]
    exact ⟨0, mem_ball_self one_pos, hg0⟩
  exact N8_2Normal.tendstoUniformlyOn_far' hP hr hrR hB hfr hrange hγc hγi
    (hgc.mono sphere_subset_closedBall) (hgi.mono sphere_subset_closedBall) hγu
    (ne_univ_of_disk hDo hgc hgi hgim) h0D (mem_closure_frontier_diff hDo hgc hgi hgim hs₀) hρ
    hagree hφd hφi hφim hφ0 hφ' hgd hgib hgim hg0 hg'

end IGBlueprint.Lib.N8_2DiskFrontier
