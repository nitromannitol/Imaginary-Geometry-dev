import IGBlueprint.Lib.N8_2Kernel
import IGBlueprint.Lib.N8_2KernelFar
import IGBlueprint.Lib.N8_2ULC
import IGBlueprint.Lib.N8_2DiskTransfer

/-! # Node 8.2, row 15 (C3): the inverse charts converge, with Pommerenke Cor. 2.4 as a premise

The downward step of the printed proof of 8.2 (IG.tex 3317-3333) applies Pommerenke 1992,
Theorem 1.8 and Corollary 2.4. Theorem 1.8 is Leo's `caratheodory_kernel_theorem`. Corollary 2.4
is the External `IGBlueprint.External.Pommerenke.cor_2_4`, which is not proved in the package and
is not in the reviewed named-external ledger of the 76th publication. Here it is never used:
every theorem below takes the proposition `N8_2.PommerenkeCor24` as an explicit premise `hP`.
The Lib proof `N8_2.pommerenkeCor24` of that proposition goes through the External, and this
file does not call it.

* `kernel_uniform_of_cor24`: Lib `N8_2.kernel_uniform` with `hP` in place of the External.
* `tendstoUniformlyOn_far`: the same, with kernel convergence (`N8_2KernelFar`) and uniform local
  connectivity (`N8_2ULC`) supplied from the far-change data. That data is the agreement of `G n`
  with `D` off a shrinking cap, plus boundary parametrizations on the unit circle that converge
  uniformly to an injective limit.
* `tendsto_code_far`: the chart codes converge in `C(K, Sph)` (`N8_2DiskTransfer`), given the
  per-pocket factorization `F n z = M n (pt (φ n (c z)))`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ComplexOrder

namespace IGBlueprint.Lib.N8_2C3

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Kernel (KernelConvergesTo)

/-- **Uniform convergence of the normalized maps** from kernel convergence (Pommerenke 1.8 and
2.4), with Corollary 2.4 as the premise `hP`. -/
theorem kernel_uniform_of_cor24 (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n)) (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hU : N8_2.UnifLocConn fun n => (G n)ᶜ)
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0)
    (hker : KernelConvergesTo G D 0) :
    TendstoUniformlyOn φ g atTop (ball 0 1) := by
  have hloc := QuantumZipper.CA.Kernel.caratheodory_kernel_theorem hφd hφi hφim hφ0 hφ' hgd hgi
    hgim hg0 hg' hker
  exact hP G φ g r R hr hrR hG hB hU (fun n => ⟨hφd n, hφi n, hφim n, hφ0 n⟩)
    fun z hz => hloc.tendsto_at hz

/-- A set between two centred balls has nonempty frontier. -/
theorem frontier_nonempty_of_ball {U : Set ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (h : ball 0 r ⊆ U ∧ U ⊆ ball 0 R) : (frontier U).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨⟨0, h.1 (mem_ball_self hr)⟩, fun hU => ?_⟩
  have hR : ((R : ℝ) : ℂ) ∈ U := by rw [hU]; exact mem_univ _
  have hRb := h.2 hR
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < R)] at hRb
  exact lt_irrefl R hRb

/-- **Row 15 (C3), the far change: uniform convergence of the normalized maps.** Kernel
convergence comes from the agreement of `G n` with `D` off the balls `B(p, ρ n)`, `ρ n → 0`, and
uniform local connectivity of the complements from boundary parametrizations `γ n` on the unit
circle that converge uniformly to an injective `γ₀`. Corollary 2.4 is the premise `hP`. -/
theorem tendstoUniformlyOn_far (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n)) (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ} (hfr : ∀ n, frontier (G n) ⊆ γ n '' sphere 0 1)
    (hrange : ∀ n, γ n '' sphere 0 1 ⊆ (G n)ᶜ)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    {p : ℂ} {ρ : ℕ → ℝ} (hDo : IsOpen D) (hDc : IsConnected D) (hDu : D ≠ univ)
    (h0D : (0 : ℂ) ∈ D) (hp : p ∈ closure (frontier D \ {p})) (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D))
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0) :
    TendstoUniformlyOn φ g atTop (ball 0 1) :=
  kernel_uniform_of_cor24 hP hr hrR hG hB
    (N8_2ULC.unifLocConn_of_boundary (fun n => (hG n).1) hfr hrange hγc hγi hγ₀c hγ₀i hγu)
    hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg'
    (N8_2KernelFar.kernelConvergesTo_of_agree_far hDo hDc hDu h0D hp hρ hagree
      fun n => frontier_nonempty_of_ball hr hrR (hB n))

section Sphere

attribute [local instance] CurveBorel.sphMetric

/-- **Row 15 (C3), the far change: the chart codes converge in `C(K, Sph)`.** It combines
`tendstoUniformlyOn_far` with the transfer `N8_2DiskTransfer.tendsto_code_of_disk`. The maps
must be continuous on the closed disk (Carathéodory extension) and the codes must factor as
`F n z = M n (pt (φ n (c z)))`. Corollary 2.4 is the premise `hP`. -/
theorem tendsto_code_far (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n)) (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ} (hfr : ∀ n, frontier (G n) ⊆ γ n '' sphere 0 1)
    (hrange : ∀ n, γ n '' sphere 0 1 ⊆ (G n)ᶜ)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    {p : ℂ} {ρ : ℕ → ℝ} (hDo : IsOpen D) (hDc : IsConnected D) (hDu : D ≠ univ)
    (h0D : (0 : ℂ) ∈ D) (hp : p ∈ closure (frontier D \ {p})) (hρ : Tendsto ρ atTop (𝓝 0))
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
    (tendstoUniformlyOn_far hP hr hrR hG hB hfr hrange hγc hγi hγ₀c hγ₀i hγu hDo hDc hDu h0D hp
      hρ hagree hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg')
    hM hM₀ hFn hF

end Sphere

end IGBlueprint.Lib.N8_2C3
