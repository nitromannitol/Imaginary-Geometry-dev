import IGBlueprint.Lib.MathlibAll
import QuantumZipper.Proofs.Complex.KernelTheorem
import IGBlueprint.Lib.N8_2Cor24

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ComplexOrder

/-! # Node 8.2: uniform convergence of the inverse strip charts

The downward step of the printed proof of 8.2 (IG.tex 3317-3333) applies Pommerenke, *Boundary
Behaviour of Conformal Maps* (1992), Theorem 1.8 and Corollary 2.4. Theorem 1.8 (Carathéodory's
kernel theorem) is `QuantumZipper.CA.Kernel.caratheodory_kernel_theorem` in Leo's library.
The proposition `PommerenkeCor24` states Corollary 2.4. `pommerenkeCor24` proves it as
`IGBlueprint.Lib.N8_2Cor24.pommerenke_cor_2_4`, from Leo's quantitative Carathéodory modulus
(`QuantumZipper.CA.Car.exists_modulus`, Pommerenke Prop. 2.3). No External theorem is used.

* `kernel_uniform`: kernel convergence, the normalization at `0` and uniform local connectivity
  of the complements give uniform convergence of the maps on the disk.
-/

namespace IGBlueprint.Lib.N8_2

open QuantumZipper.CA.Kernel (KernelConvergesTo)

/-- **Uniformly locally connected** closed sets (Pommerenke 1992, Sect. 2.2): for every `ε > 0`
there is `δ > 0`, independent of `n`, such that two points of `A n` closer than `δ` are joined by
a continuum in `A n` of diameter smaller than `ε`. A continuum is a compact connected set with
more than one point. -/
def UnifLocConn (A : ℕ → Set ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ A n, ∀ b ∈ A n, ‖a - b‖ < δ →
    ∃ B ⊆ A n, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε

/-- **Pommerenke, Boundary Behaviour of Conformal Maps (1992), Corollary 2.4.** Let `G n` be
bounded domains with `B(0,r) ⊆ G n ⊆ B(0,R)` for some `0 < r < R` and with `ℂ \ G n` uniformly
locally connected. Let `φ n` map `𝔻` conformally onto `G n` with `φ n 0 = 0`. If `φ n → ψ`
pointwise on `𝔻`, then the convergence is uniform on `𝔻`. -/
def PommerenkeCor24 : Prop :=
  ∀ (G : ℕ → Set ℂ) (φ : ℕ → ℂ → ℂ) (ψ : ℂ → ℂ) (r R : ℝ), 0 < r → r < R →
    (∀ n, IsOpen (G n) ∧ IsConnected (G n)) →
    (∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R) → UnifLocConn (fun n => (G n)ᶜ) →
    (∀ n, DifferentiableOn ℂ (φ n) (ball 0 1) ∧ InjOn (φ n) (ball 0 1) ∧
      φ n '' ball 0 1 = G n ∧ φ n 0 = 0) →
    (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n => φ n z) atTop (𝓝 (ψ z))) →
    TendstoUniformlyOn φ ψ atTop (ball 0 1)

/-- `PommerenkeCor24` holds: it is `N8_2Cor24.pommerenke_cor_2_4`, whose uniform local
connectivity hypothesis is `UnifLocConn` unfolded. -/
theorem pommerenkeCor24 : PommerenkeCor24 := by
  intro G φ ψ r R hr hrR hG hB hU hφ hlim
  exact N8_2Cor24.pommerenke_cor_2_4 hr hrR hG hB hU hφ hlim

/-- **Uniform convergence of the normalized maps** from kernel convergence (Pommerenke 1.8 and
2.4). -/
theorem kernel_uniform {G : ℕ → Set ℂ} {D : Set ℂ} {φ : ℕ → ℂ → ℂ}
    {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n)) (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hU : UnifLocConn fun n => (G n)ᶜ)
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0)
    (hker : KernelConvergesTo G D 0) :
    TendstoUniformlyOn φ g atTop (ball 0 1) := by
  have hloc := QuantumZipper.CA.Kernel.caratheodory_kernel_theorem hφd hφi hφim hφ0 hφ' hgd hgi
    hgim hg0 hg' hker
  refine pommerenkeCor24 G φ g r R hr hrR hG hB hU (fun n => ⟨hφd n, hφi n, hφim n, hφ0 n⟩) fun z hz => ?_
  exact hloc.tendsto_at hz

end IGBlueprint.Lib.N8_2
