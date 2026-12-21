import IGBlueprint.Lib.N8_2DiskFrontier
import IGBlueprint.Lib.N4_6StayComponent
import LQGMetric.Complex.JordanMapCurve

/-! # Node 8.2, row 15 (C3): Jordan pockets

The normalized-map premises of C3 hold for every bounded domain whose frontier is a Jordan
curve (`LQGMetric.JordanMap.IsJordanCurve`: the image of the unit circle under a map continuous
and injective on the circle). The premises in question are holomorphic square roots, a ULC
frontier and no cut points, as in `N8_2Normal.exists_normalized_closedDisc`.

* `isPreconnected_compl`: the complement of an open set with preconnected frontier is
  preconnected. The closure of each component of the exterior is a connected set that reaches
  the frontier.
* `not_isBounded_component`: so, for a bounded such set, every component of the complement is
  unbounded. This is QuantumZipper's hypothesis `hasHoloSqrt_of_unbounded_compl`.
* `exists_normalized_jordan`: a bounded Jordan domain containing `0` has a normalized
  closed-disk map. It uses Leo's `jm_ulc_of_isJordanCurve` and
  `jm_isPreconnected_diff_of_isJordanCurve`, with `N8_2Normal.exists_normalized_closedDisc`.
* `mem_closure_diff_of_isJordanCurve`: no point of a Jordan curve is isolated in it.
* `tendstoUniformlyOn_far_jordan`: C3 for pockets whose frontiers are the Jordan curves
  `γ n '' sphere 0 1`, with a limit domain whose frontier is a Jordan curve through the cap
  centre.
* `exists_tendstoUniformlyOn_jordan`: in that setting the normalized maps exist, and they
  converge uniformly on the disk. Here `0 ∈ D` and the boundedness of `D` are derived from the
  agreement off the cap.
* `tendsto_code_jordan`: the chart codes converge, for charts factoring through the normalized
  maps.

Corollary 2.4 of Pommerenke is the explicit premise `hP`. The External `cor_2_4` is not used.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ComplexOrder

namespace IGBlueprint.Lib.N8_2Jordan

open IGBlueprint IGBlueprint.Lib
open LQGMetric.JordanMap (IsJordanCurve)

/-- **The complement of an open set with preconnected frontier is preconnected.** -/
theorem isPreconnected_compl {U : Set ℂ} (hUo : IsOpen U) (hfr : IsPreconnected (frontier U)) :
    IsPreconnected Uᶜ := by
  rcases (frontier U).eq_empty_or_nonempty with hne | ⟨x₀, hx₀⟩
  · rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 hne) with h | h
    · rw [h, compl_empty]
      exact isPreconnected_univ
    · rw [h, compl_univ]
      exact isPreconnected_empty
  have hfrc : frontier U ⊆ Uᶜ := fun y hy => by
    rw [hUo.frontier_eq] at hy
    exact hy.2
  have hEo : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  by_cases hyc : y ∈ closure U
  · refine ⟨frontier U, hfrc, hx₀, ?_, hfr⟩
    rw [hUo.frontier_eq]
    exact ⟨hyc, hy⟩
  have hyV : y ∈ connectedComponentIn (closure U)ᶜ y := mem_connectedComponentIn hyc
  have hVsub : connectedComponentIn (closure U)ᶜ y ⊆ (closure U)ᶜ :=
    connectedComponentIn_subset _ _
  have hVo : IsOpen (connectedComponentIn (closure U)ᶜ y) := hEo.connectedComponentIn
  have hclV : closure (connectedComponentIn (closure U)ᶜ y) ⊆ Uᶜ := by
    intro z hz
    rw [mem_compl_iff]
    intro hzU
    obtain ⟨w, hwU, hwV⟩ := _root_.mem_closure_iff.1 hz U hUo hzU
    exact absurd (subset_closure hwU) (hVsub hwV)
  have hfV : (frontier (connectedComponentIn (closure U)ᶜ y)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨y, hyV⟩, fun h => ?_⟩
    have hx : x₀ ∈ connectedComponentIn (closure U)ᶜ y := by
      rw [h]
      exact mem_univ x₀
    exact absurd (frontier_subset_closure hx₀) (hVsub hx)
  obtain ⟨z, hz⟩ := hfV
  have hzcl : z ∈ closure (connectedComponentIn (closure U)ᶜ y) := frontier_subset_closure hz
  have hzfr : z ∈ frontier U := by
    rw [hUo.frontier_eq]
    refine ⟨?_, hclV hzcl⟩
    by_contra hzc
    have hzV := N4_6StayComponent.mem_component_of_mem_closure hEo hzcl hzc
    rw [hVo.frontier_eq] at hz
    exact hz.2 hzV
  exact ⟨frontier U ∪ closure (connectedComponentIn (closure U)ᶜ y), union_subset hfrc hclV,
    Or.inl hx₀, Or.inr (subset_closure hyV),
    IsPreconnected.union z hzfr hzcl hfr isPreconnected_connectedComponentIn.closure⟩

/-- **Every complementary component of a bounded open set with preconnected frontier is
unbounded.** -/
theorem not_isBounded_component {U : Set ℂ} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hfr : IsPreconnected (frontier U)) (a : ℂ) (ha : a ∉ U) :
    ¬ Bornology.IsBounded (connectedComponentIn Uᶜ a) := by
  rw [(isPreconnected_compl hUo hfr).connectedComponentIn ha]
  intro hb
  apply NormedSpace.unbounded_univ ℂ ℂ
  rw [← union_compl_self U]
  exact hUb.union hb

/-- A Jordan curve is preconnected. -/
theorem isPreconnected_of_isJordanCurve {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) :
    IsPreconnected Γ := by
  obtain ⟨γ, hγc, -, rfl⟩ := hΓ
  exact LQGMetric.JordanMap.jm_isPreconnected_sphere.image γ hγc

/-- **Normalized closed-disk map of a bounded Jordan domain.** -/
theorem exists_normalized_jordan {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (h0 : (0 : ℂ) ∈ U) (hUb : Bornology.IsBounded U) (hJ : IsJordanCurve (frontier U)) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      DifferentiableOn ℂ φ (ball 0 1) ∧ φ 0 = 0 ∧ 0 < deriv φ 0 ∧ φ '' ball 0 1 = U ∧
      φ '' sphere 0 1 = frontier U :=
  N8_2Normal.exists_normalized_closedDisc hUo hUc h0 hUb
    (QuantumZipper.CA.RMT.hasHoloSqrt_of_unbounded_compl hUo hUc
      (not_isBounded_component hUo hUb (isPreconnected_of_isJordanCurve hJ)))
    (LQGMetric.JordanMap.jm_ulc_of_isJordanCurve hJ)
    (LQGMetric.JordanMap.jm_isPreconnected_diff_of_isJordanCurve hJ)

/-- **No point of a Jordan curve is isolated in it.** -/
theorem mem_closure_diff_of_isJordanCurve {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {p : ℂ}
    (hp : p ∈ Γ) : p ∈ closure (Γ \ {p}) := by
  obtain ⟨γ, hγc, hγi, rfl⟩ := hΓ
  obtain ⟨s, hs, rfl⟩ := hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 hγc s hs ε hε
  obtain ⟨ρ, hρ, harc⟩ := N8_2ULC.exists_arc hδ
  obtain ⟨C, hCS, -, -, hCnt, -, -, hCd⟩ := harc s hs s hs (by rw [dist_self]; exact hρ)
  obtain ⟨u, huC, hus⟩ := hCnt.exists_ne s
  have huS : u ∈ sphere (0 : ℂ) 1 := hCS huC
  refine ⟨γ u, ⟨mem_image_of_mem γ huS, ?_⟩, ?_⟩
  · intro h
    exact hus (hγi huS hs h)
  · rw [dist_comm]
    exact hcont u huS (hCd u huC)

/-- The cap centre lies outside the inner ball, when the limit domain is open and the cap
centre is a non-isolated frontier point. -/
theorem le_norm_of_agree {G : ℕ → Set ℂ} {D : Set ℂ} {r : ℝ} (hBr : ∀ n, ball 0 r ⊆ G n)
    (hDo : IsOpen D) {p : ℂ} (hp : p ∈ closure (frontier D \ {p})) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0)) (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D)) :
    r ≤ ‖p‖ := by
  by_contra hlt
  have hlt' : ‖p‖ < r := not_le.1 hlt
  obtain ⟨q, ⟨hqf, hqp⟩, hpq⟩ := Metric.mem_closure_iff.1 hp (r - ‖p‖) (sub_pos.2 hlt')
  have hqp' : q ≠ p := hqp
  have hq0 : 0 < dist q p := dist_pos.2 hqp'
  obtain ⟨n, hn⟩ := (hρ.eventually (gt_mem_nhds hq0)).exists
  have hqr : q ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    have h1 := norm_sub_norm_le q p
    rw [dist_comm, dist_eq_norm] at hpq
    linarith
  have hqD : q ∈ D := (hagree n q hn).1 (hBr n hqr)
  rw [hDo.frontier_eq] at hqf
  exact hqf.2 hqD

/-- The limit domain contains `0`. -/
theorem zero_mem_of_agree {G : ℕ → Set ℂ} {D : Set ℂ} {r : ℝ} (hBr : ∀ n, ball 0 r ⊆ G n)
    (hr : 0 < r) {p : ℂ} (hrp : r ≤ ‖p‖) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D)) : (0 : ℂ) ∈ D := by
  obtain ⟨n, hn⟩ := (hρ.eventually (gt_mem_nhds hr)).exists
  have h0p : ρ n < dist 0 p := by
    rw [dist_comm, dist_zero_right]
    linarith
  exact (hagree n 0 h0p).1 (hBr n (mem_ball_self hr))

/-- The limit domain is bounded. -/
theorem isBounded_of_agree {G : ℕ → Set ℂ} {D : Set ℂ} {R : ℝ} (hBR : ∀ n, G n ⊆ ball 0 R)
    {p : ℂ} {ρ : ℕ → ℝ} (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D)) :
    Bornology.IsBounded D := by
  have hb : Bornology.IsBounded (ball (0 : ℂ) R ∪ closedBall p (ρ 0)) :=
    isBounded_ball.union isBounded_closedBall
  refine hb.subset fun z hz => ?_
  by_cases hzp : ρ 0 < dist z p
  · exact Or.inl ((hBR 0) ((hagree 0 z hzp).2 hz))
  · exact Or.inr (mem_closedBall.2 (not_lt.1 hzp))

/-- **Row 15 (C3), the far change, for Jordan pockets.** These premises of
`N8_2Normal.tendstoUniformlyOn_far'` are supplied here:
* the frontier inclusions, from `frontier (G n) = γ n '' sphere 0 1`;
* `D ≠ univ`, `0 ∈ D` and `p ∈ closure (frontier D \ {p})`, from the frontier of `D` being a
  Jordan curve through the cap centre `p`.

Corollary 2.4 is the premise `hP`. -/
theorem tendstoUniformlyOn_far_jordan (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ} (hfr : ∀ n, frontier (G n) = γ n '' sphere 0 1)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    (hDJ : IsJordanCurve (frontier D)) {p : ℂ} (hpD : p ∈ frontier D)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D))
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0) :
    TendstoUniformlyOn φ g atTop (ball 0 1) := by
  have hGo : ∀ n, IsOpen (G n) := fun n => by
    rw [← hφim n]
    exact (N8_2Normal.open_connected_image (hφd n) (hφi n)).1
  have hrange : ∀ n, γ n '' sphere 0 1 ⊆ (G n)ᶜ := fun n y hy => by
    rw [← hfr n, (hGo n).frontier_eq] at hy
    exact hy.2
  have hDu : D ≠ univ := by
    intro h
    rw [h, frontier_univ] at hpD
    simp at hpD
  have h0D : (0 : ℂ) ∈ D := by
    rw [← hgim]
    exact ⟨0, mem_ball_self one_pos, hg0⟩
  exact N8_2Normal.tendstoUniformlyOn_far' hP hr hrR hB (fun n => (hfr n).le) hrange hγc hγi
    hγ₀c hγ₀i hγu hDu h0D (mem_closure_diff_of_isJordanCurve hDJ hpD) hρ hagree hφd hφi hφim
    hφ0 hφ' hgd hgi hgim hg0 hg'

/-- **Row 15 (C3) for Jordan pockets, with the normalized maps constructed.** For open connected
pockets `G n` between two balls, with Jordan frontiers `γ n '' sphere 0 1` that converge
uniformly to an injective limit parametrization, and an open connected limit domain `D` whose
frontier is a Jordan curve through the cap centre `p`, agreeing with `G n` off shrinking caps:
the normalized closed-disk maps of `G n` and `D` exist and converge uniformly on the disk.
`0 ∈ D` and the boundedness of `D` are derived. Corollary 2.4 is the premise `hP`. -/
theorem exists_tendstoUniformlyOn_jordan (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ}
    {D : Set ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hGo : ∀ n, IsOpen (G n)) (hGc : ∀ n, IsPreconnected (G n))
    {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ} (hfr : ∀ n, frontier (G n) = γ n '' sphere 0 1)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    (hDo : IsOpen D) (hDc : IsPreconnected D) (hDJ : IsJordanCurve (frontier D))
    {p : ℂ} (hpD : p ∈ frontier D) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D)) :
    ∃ (φ : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
      (∀ n, ContinuousOn (φ n) (closedBall 0 1) ∧ InjOn (φ n) (closedBall 0 1) ∧
        DifferentiableOn ℂ (φ n) (ball 0 1) ∧ φ n 0 = 0 ∧ 0 < deriv (φ n) 0 ∧
        φ n '' ball 0 1 = G n ∧ φ n '' sphere 0 1 = frontier (G n)) ∧
      (ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
        DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧ 0 < deriv g 0 ∧
        g '' ball 0 1 = D ∧ g '' sphere 0 1 = frontier D) ∧
      TendstoUniformlyOn φ g atTop (ball 0 1) := by
  have hp := mem_closure_diff_of_isJordanCurve hDJ hpD
  have hrp := le_norm_of_agree (fun n => (hB n).1) hDo hp hρ hagree
  have h0D := zero_mem_of_agree (fun n => (hB n).1) hr hrp hρ hagree
  have hDb := isBounded_of_agree (fun n => (hB n).2) hagree
  choose φ hφ using fun n => exists_normalized_jordan (hGo n) (hGc n)
    ((hB n).1 (mem_ball_self hr)) (isBounded_ball.subset (hB n).2)
    ⟨γ n, hγc n, hγi n, (hfr n).symm⟩
  obtain ⟨g, hg⟩ := exists_normalized_jordan hDo hDc h0D hDb hDJ
  refine ⟨φ, g, hφ, hg, ?_⟩
  obtain ⟨-, hgi, hgd, hg0, hg', hgim, -⟩ := hg
  exact tendstoUniformlyOn_far_jordan hP hr hrR hB hfr hγc hγi hγ₀c hγ₀i hγu hDJ hpD hρ hagree
    (fun n => (hφ n).2.2.1) (fun n => (hφ n).2.1.mono ball_subset_closedBall)
    (fun n => (hφ n).2.2.2.2.2.1) (fun n => (hφ n).2.2.2.1) (fun n => (hφ n).2.2.2.2.1)
    hgd (hgi.mono ball_subset_closedBall) hgim hg0 hg'

section Sphere

attribute [local instance] CurveBorel.sphMetric

/-- **Row 15 (C3) chart codes for Jordan pockets.** The chart codes `Fn n` and `F` factor through
the normalized maps; they converge in `C(K, Sph)`. Corollary 2.4 is the premise `hP`. -/
theorem tendsto_code_jordan (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ} (hfr : ∀ n, frontier (G n) = γ n '' sphere 0 1)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    (hDJ : IsJordanCurve (frontier D)) {p : ℂ} (hpD : p ∈ frontier D)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D))
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0)
    (hφc : ∀ n, ContinuousOn (φ n) (closedBall 0 1)) (hgc : ContinuousOn g (closedBall 0 1))
    {c : N42_1ChartRead.K → ℂ} (hc : ∀ z, c z ∈ closedBall (0 : ℂ) 1)
    {M : ℕ → Sph → Sph} {M₀ : Sph → Sph} (hM : TendstoUniformly M M₀ atTop)
    (hM₀ : Continuous M₀) {Fn : ℕ → C(N42_1ChartRead.K, Sph)} {F : C(N42_1ChartRead.K, Sph)}
    (hFn : ∀ n z, Fn n z = M n (pt (φ n (c z)))) (hF : ∀ z, F z = M₀ (pt (g (c z)))) :
    Tendsto Fn atTop (𝓝 F) :=
  N8_2DiskTransfer.tendsto_code_of_disk hc hφc hgc
    (tendstoUniformlyOn_far_jordan hP hr hrR hB hfr hγc hγi hγ₀c hγ₀i hγu hDJ hpD hρ hagree
      hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg')
    hM hM₀ hFn hF

end Sphere

end IGBlueprint.Lib.N8_2Jordan
