import IGBlueprint.Lib.N8_2Jordan

/-! # Node 8.2, row 15 (C3): the limit domain is the Jordan domain of the limit curve

Pockets `G n` have Jordan frontiers `γ n '' sphere 0 1`. Suppose `γ n → γ₀` uniformly on the
circle, `γ₀` is injective, and `G n` agrees with `D` off the shrinking caps
`closedBall (γ₀ s₀) (ρ n)`. Then the frontier of `D` is the limit curve:

* `frontier_eq_of_agree`: `frontier D = γ₀ '' sphere 0 1`. Away from `γ₀ s₀`, `G n` and `D`
  agree on a ball for large `n`, so their frontier points there correspond
  (`N8_2KernelFar.mem_frontier_of_local`), and uniform convergence moves them onto `γ₀`. The cap
  centre itself is a limit of other points of the curve (`N8_2ULC.exists_arc`).

Then the limit-domain premises of `N8_2Jordan` hold, namely the Jordan frontier and the cap
centre on it. So C3 needs only:
* the pockets' boundary curves `γ n`;
* their uniform limit `γ₀`;
* the agreement off the caps around `γ₀ s₀`;
* the domain being open and connected;
* Corollary 2.4 of Pommerenke, the premise `hP`.

The consolidated statements are `tendstoUniformlyOn_far_curve`,
`exists_tendstoUniformlyOn_curve` and `tendsto_code_curve`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ComplexOrder

namespace IGBlueprint.Lib.N8_2JordanLimit

open IGBlueprint IGBlueprint.Lib
open LQGMetric.JordanMap (IsJordanCurve)

/-- Agreement off the cap gives agreement on a ball that stays away from the cap. -/
theorem agree_on_ball {G : ℕ → Set ℂ} {D : Set ℂ} {p : ℂ} {ρ : ℕ → ℝ}
    (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D)) {n : ℕ} {w : ℂ} {η : ℝ}
    (hη : ρ n + η ≤ dist w p) : ∀ z ∈ ball w η, z ∈ G n ↔ z ∈ D := by
  intro z hz
  apply hagree n z
  have h1 := dist_triangle w z p
  rw [mem_ball, dist_comm] at hz
  linarith

/-- **The frontier of the limit domain is the limit curve.** -/
theorem frontier_eq_of_agree {G : ℕ → Set ℂ} {D : Set ℂ} {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ}
    (hfr : ∀ n, frontier (G n) = γ n '' sphere 0 1)
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    {s₀ : ℂ} (hs₀ : s₀ ∈ sphere (0 : ℂ) 1) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z (γ₀ s₀) → (z ∈ G n ↔ z ∈ D)) :
    frontier D = γ₀ '' sphere 0 1 := by
  have hu := Metric.tendstoUniformlyOn_iff.1 hγu
  have hρev : ∀ c > 0, ∀ᶠ n in atTop, ρ n < c := fun c hc => hρ.eventually (gt_mem_nhds hc)
  have hclosed : IsClosed (γ₀ '' sphere 0 1) :=
    ((isCompact_sphere 0 1).image_of_continuousOn hγ₀c).isClosed
  -- points of the limit curve off the cap centre are frontier points of `D`
  have hoff : ∀ t ∈ sphere (0 : ℂ) 1, γ₀ t ≠ γ₀ s₀ → γ₀ t ∈ frontier D := by
    intro t ht hne
    have hd0 : 0 < dist (γ₀ t) (γ₀ s₀) := dist_pos.2 hne
    obtain ⟨d, hdd⟩ : ∃ d, dist (γ₀ t) (γ₀ s₀) = d := ⟨_, rfl⟩
    rw [hdd] at hd0
    rw [← isClosed_frontier.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn1, hn2⟩ :=
      ((hρev (d / 4) (by linarith)).and (hu (min ε (d / 4)) (lt_min hε (by linarith)))).exists
    have hw' : γ n t ∈ frontier (G n) := by
      rw [hfr n]
      exact mem_image_of_mem _ ht
    have hdist : dist (γ₀ t) (γ n t) < min ε (d / 4) := hn2 t ht
    have hmin : min ε (d / 4) ≤ d / 4 := min_le_right _ _
    have htri := dist_triangle (γ₀ t) (γ n t) (γ₀ s₀)
    rw [hdd] at htri
    have hcond : ρ n + d / 2 ≤ dist (γ n t) (γ₀ s₀) := by linarith
    have hloc : ∀ z ∈ ball (γ n t) (d / 2), z ∈ D ↔ z ∈ G n := fun z hz =>
      (agree_on_ball hagree hcond z hz).symm
    exact ⟨γ n t, N8_2KernelFar.mem_frontier_of_local isOpen_ball
      (mem_ball_self (by linarith)) hloc hw', lt_of_lt_of_le hdist (min_le_left _ _)⟩
  -- the cap centre is a limit of other points of the curve
  have hp : γ₀ s₀ ∈ frontier D := by
    rw [← isClosed_frontier.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 hγ₀c s₀ hs₀ ε hε
    obtain ⟨η, hη, harc⟩ := N8_2ULC.exists_arc hδ
    obtain ⟨C, hCS, -, -, hCnt, -, -, hCd⟩ := harc s₀ hs₀ s₀ hs₀ (by rw [dist_self]; exact hη)
    obtain ⟨u, huC, hus⟩ := hCnt.exists_ne s₀
    have huS : u ∈ sphere (0 : ℂ) 1 := hCS huC
    have hne : γ₀ u ≠ γ₀ s₀ := fun h => hus (hγ₀i huS hs₀ h)
    refine ⟨γ₀ u, hoff u huS hne, ?_⟩
    rw [dist_comm]
    exact hcont u huS (hCd u huC)
  apply Subset.antisymm
  · intro w hw
    by_cases hwp : w = γ₀ s₀
    · rw [hwp]
      exact mem_image_of_mem γ₀ hs₀
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hd0 : 0 < dist w (γ₀ s₀) := dist_pos.2 hwp
    obtain ⟨d, hdd⟩ : ∃ d, dist w (γ₀ s₀) = d := ⟨_, rfl⟩
    rw [hdd] at hd0
    obtain ⟨n, hn1, hn2⟩ := ((hρev (d / 2) (by linarith)).and (hu ε hε)).exists
    have hcond : ρ n + d / 2 ≤ dist w (γ₀ s₀) := by
      rw [hdd]
      linarith
    have hwG : w ∈ frontier (G n) := N8_2KernelFar.mem_frontier_of_local isOpen_ball
      (mem_ball_self (by linarith)) (agree_on_ball hagree hcond) hw
    rw [hfr n] at hwG
    obtain ⟨t, ht, hwt⟩ := hwG
    refine ⟨γ₀ t, mem_image_of_mem γ₀ ht, ?_⟩
    rw [← hwt, dist_comm]
    exact hn2 t ht
  · rintro w ⟨t, ht, rfl⟩
    by_cases hne : γ₀ t = γ₀ s₀
    · rw [hne]
      exact hp
    · exact hoff t ht hne

/-- The frontier of the limit domain is a Jordan curve through the cap centre. -/
theorem isJordanCurve_of_agree {G : ℕ → Set ℂ} {D : Set ℂ} {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ}
    (hfr : ∀ n, frontier (G n) = γ n '' sphere 0 1)
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    {s₀ : ℂ} (hs₀ : s₀ ∈ sphere (0 : ℂ) 1) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z (γ₀ s₀) → (z ∈ G n ↔ z ∈ D)) :
    IsJordanCurve (frontier D) ∧ γ₀ s₀ ∈ frontier D := by
  have hfD := frontier_eq_of_agree hfr hγ₀c hγ₀i hγu hs₀ hρ hagree
  refine ⟨⟨γ₀, hγ₀c, hγ₀i, hfD.symm⟩, ?_⟩
  rw [hfD]
  exact mem_image_of_mem γ₀ hs₀

/-- **Row 15 (C3), the far change, from the boundary curves.** It is
`N8_2Jordan.tendstoUniformlyOn_far_jordan`, with the frontier of the limit domain derived from
the limit curve `γ₀`. The cap is centred at `γ₀ s₀`. Corollary 2.4 is the premise `hP`. -/
theorem tendstoUniformlyOn_far_curve (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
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
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0) :
    TendstoUniformlyOn φ g atTop (ball 0 1) := by
  obtain ⟨hDJ, hpD⟩ := isJordanCurve_of_agree hfr hγ₀c hγ₀i hγu hs₀ hρ hagree
  exact N8_2Jordan.tendstoUniformlyOn_far_jordan hP hr hrR hB hfr hγc hγi hγ₀c hγ₀i hγu hDJ hpD
    hρ hagree hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg'

/-- **Row 15 (C3) from the boundary curves, with the normalized maps constructed.** Let the
pockets `G n` be open and connected between two balls, with Jordan frontiers
`γ n '' sphere 0 1` converging uniformly to an injective `γ₀`. Let the open connected `D` agree
with `G n` off shrinking caps around `γ₀ s₀`. Then the normalized closed-disk maps of `G n` and
`D` exist and converge uniformly on the disk. Corollary 2.4 is the premise `hP`. -/
theorem exists_tendstoUniformlyOn_curve (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ}
    {D : Set ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hGo : ∀ n, IsOpen (G n)) (hGc : ∀ n, IsPreconnected (G n))
    {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ} (hfr : ∀ n, frontier (G n) = γ n '' sphere 0 1)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    (hDo : IsOpen D) (hDc : IsPreconnected D)
    {s₀ : ℂ} (hs₀ : s₀ ∈ sphere (0 : ℂ) 1) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z (γ₀ s₀) → (z ∈ G n ↔ z ∈ D)) :
    ∃ (φ : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
      (∀ n, ContinuousOn (φ n) (closedBall 0 1) ∧ InjOn (φ n) (closedBall 0 1) ∧
        DifferentiableOn ℂ (φ n) (ball 0 1) ∧ φ n 0 = 0 ∧ 0 < deriv (φ n) 0 ∧
        φ n '' ball 0 1 = G n ∧ φ n '' sphere 0 1 = frontier (G n)) ∧
      (ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
        DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧ 0 < deriv g 0 ∧
        g '' ball 0 1 = D ∧ g '' sphere 0 1 = frontier D) ∧
      TendstoUniformlyOn φ g atTop (ball 0 1) := by
  obtain ⟨hDJ, hpD⟩ := isJordanCurve_of_agree hfr hγ₀c hγ₀i hγu hs₀ hρ hagree
  exact N8_2Jordan.exists_tendstoUniformlyOn_jordan hP hr hrR hB hGo hGc hfr hγc hγi hγ₀c
    hγ₀i hγu hDo hDc hDJ hpD hρ hagree

section Sphere

attribute [local instance] CurveBorel.sphMetric

/-- **Row 15 (C3) chart codes from the boundary curves.** The chart codes factor through the
normalized maps and converge in `C(K, Sph)`. Corollary 2.4 is the premise `hP`. -/
theorem tendsto_code_curve (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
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
    {c : N42_1ChartRead.K → ℂ} (hc : ∀ z, c z ∈ closedBall (0 : ℂ) 1)
    {M : ℕ → Sph → Sph} {M₀ : Sph → Sph} (hM : TendstoUniformly M M₀ atTop)
    (hM₀ : Continuous M₀) {Fn : ℕ → C(N42_1ChartRead.K, Sph)} {F : C(N42_1ChartRead.K, Sph)}
    (hFn : ∀ n z, Fn n z = M n (pt (φ n (c z)))) (hF : ∀ z, F z = M₀ (pt (g (c z)))) :
    Tendsto Fn atTop (𝓝 F) := by
  obtain ⟨hDJ, hpD⟩ := isJordanCurve_of_agree hfr hγ₀c hγ₀i hγu hs₀ hρ hagree
  exact N8_2Jordan.tendsto_code_jordan hP hr hrR hB hfr hγc hγi hγ₀c hγ₀i hγu hDJ hpD hρ
    hagree hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg' hφc hgc hc hM hM₀ hFn hF

end Sphere

end IGBlueprint.Lib.N8_2JordanLimit
