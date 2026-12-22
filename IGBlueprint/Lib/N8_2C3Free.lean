import IGBlueprint.Lib.N8_2C3
import IGBlueprint.Lib.N8_2Moving

/-! # Node 8.2, row 15 (C3) without the premise `hP`

The C3 theorems of `N8_2C3`, `N8_2JordanLimit` and `N8_2Moving` take Pommerenke's Corollary 2.4
as the explicit premise `hP : N8_2.PommerenkeCor24`. With the repaired `N8_2Kernel`, the Lib
theorem `N8_2.pommerenkeCor24` proves it through `N8_2Cor24.pommerenke_cor_2_4`, from Leo's
quantitative Prop. 2.3. Each theorem below is the same statement with `hP` removed, and the proof
supplies `hP := N8_2.pommerenkeCor24`. Nothing here uses `External.Pommerenke.cor_2_4`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ComplexOrder

namespace IGBlueprint.Lib.N8_2C3Free

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Kernel (KernelConvergesTo)

/-- **Kernel convergence with uniform local connectivity gives uniform convergence on the disk**,
with Corollary 2.4 proved (`N8_2C3.kernel_uniform_of_cor24` without `hP`). -/
theorem kernel_uniform_proved {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n)) (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hU : N8_2.UnifLocConn fun n => (G n)ᶜ)
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0)
    (hker : KernelConvergesTo G D 0) :
    TendstoUniformlyOn φ g atTop (ball 0 1) :=
  N8_2C3.kernel_uniform_of_cor24 N8_2.pommerenkeCor24 hr hrR hG hB hU hφd hφi hφim hφ0
    hφ' hgd hgi hgim hg0 hg' hker

/-- **C3 from the boundary curves, uniform convergence of the normalized maps**, with Corollary 2.4
proved. -/
theorem tendstoUniformlyOn_far_curve_proved {G : ℕ → Set ℂ} {D : Set ℂ}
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
    TendstoUniformlyOn φ g atTop (ball 0 1) :=
  N8_2JordanLimit.tendstoUniformlyOn_far_curve N8_2.pommerenkeCor24 hr hrR hB hfr hγc
    hγi hγ₀c hγ₀i hγu hs₀ hρ hagree hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg'

/-- **C3 from the boundary curves, with the normalized maps constructed**, with Corollary 2.4
proved. -/
theorem exists_tendstoUniformlyOn_curve_proved {G : ℕ → Set ℂ}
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
      TendstoUniformlyOn φ g atTop (ball 0 1) :=
  N8_2JordanLimit.exists_tendstoUniformlyOn_curve N8_2.pommerenkeCor24 hr hrR hB hGo
    hGc hfr hγc hγi hγ₀c hγ₀i hγu hDo hDc hs₀ hρ hagree

section Sphere

attribute [local instance] CurveBorel.sphMetric

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- **Row 15 (C3) chart codes from the boundary curves**, with Corollary 2.4 proved. -/
theorem tendsto_code_curve_proved {G : ℕ → Set ℂ} {D : Set ℂ}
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
    Tendsto Fn atTop (𝓝 F) :=
  N8_2JordanLimit.tendsto_code_curve N8_2.pommerenkeCor24 hr hrR hB hfr hγc hγi hγ₀c
    hγ₀i hγu hs₀ hρ hagree hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg' hφc hgc hc hM hM₀ hFn hF

/-- **Row 15 (C3) chart codes from the boundary curves, with moving disk coordinates**, with
Corollary 2.4 proved. -/
theorem tendsto_code_curve_moving_proved {G : ℕ → Set ℂ} {D : Set ℂ}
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
  N8_2Moving.tendsto_code_curve_moving N8_2.pommerenkeCor24 hr hrR hB hfr hγc hγi hγ₀c
    hγ₀i hγu hs₀ hρ hagree hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg' hφc hgc hc hc₀ hcu hM hM₀ hFn
    hF

end Sphere

end IGBlueprint.Lib.N8_2C3Free
