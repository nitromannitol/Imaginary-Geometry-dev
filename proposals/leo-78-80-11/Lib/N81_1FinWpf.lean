import IGBlueprint.Lib.N81_1FinFst
import IGBlueprint.Lib.N81_2FinRay
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N77_2FinCrv

/-!
# Node 81.1: `WpFirst`

`wpFirst`: the whole-plane ray of the canonical law is generated, and its first end is the parameter `c`.

The rate of the argument at the first visits of small circles is `2qμ/(ρ+2)` on the whole path (`Piece.ray_end`). With `μ = -c/√q`, `ρ+2 = r√q/π` and
`γ = r/2π` this is `c` (`rate_eq`). A lift on the whole path is a germ (`germ_of_argLift`), and the path and its prefix have the same germ (`germ_of_prefix`,
with the clock `Kap` of 77.2).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Root811
open IGBlueprint.Root811.Germ

/-- A lift on the whole path is a germ at the start. -/
theorem germ_of_argLift (p : PairParameters) {A : Curve} {c : ℝ} {θ : ℝ → ℝ} (h0 : A.run 0 = pt 0) (h : A.argLift θ)
    (hc : Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)) : germEnd p A c :=
  ⟨h0, 1, one_pos, le_rfl, θ, h, hc⟩

/-- The weight of a good pair, and the rate of the argument in the units of the end. -/
theorem rate_eq {p : PairParameters} (hp : p.good) (c : ℝ) :
    -2 < p.ρ ∧ -(AnnularCut.γ p)*(2*p.q*(-c/Real.sqrt p.q)/(p.ρ+2)) = c := by
  have hq : 0 < p.q := hp.1.1
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hlam : lam p.q = π/Real.sqrt p.q := rfl
  have hρ2 : p.ρ+2 = p.r*Real.sqrt p.q/π := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    rw [hlam]
    field_simp
    ring
  refine ⟨by linarith [div_pos (mul_pos hr hsq) Real.pi_pos], ?_⟩
  have h1 : Real.sqrt p.q*Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.le
  have hs : Real.sqrt p.q ≠ 0 := hsq.ne'
  have hr' : p.r ≠ 0 := hr.ne'
  unfold AnnularCut.γ fullTurn
  rw [hρ2]
  field_simp
  linear_combination (-c)*h1

/-- **`WpFirst`**: the whole-plane ray is generated and has the first end `c`. -/
theorem wpFirst : WpFirst := by
  intro p hp c
  obtain ⟨hρ, hrate⟩ := rate_eq hp c
  filter_upwards [IGBlueprint.Lib.N38_6Fin.wp_reg (-c/Real.sqrt p.q) hp.1.1 hρ,
    IGBlueprint.Piece.ray_end (-c/Real.sqrt p.q) hp.1.1 hρ] with e ⟨hg, ht, _⟩ ⟨θ, hθ, hlim⟩
  obtain ⟨κ, hκ⟩ := IGBlueprint.Lib.N77_2Fin.exists_kap hg ht
  have hne : e.path.start ≠ e.path.finish := by
    have h0 : e.path.start = pt 0 := hκ.run0
    have h1 : e.path.finish = pole := hκ.run1
    rw [h0, h1]
    exact OnePoint.coe_ne_infty _
  refine ⟨hg, (germ_of_prefix p (hg 0) (IGBlueprint.Lib.N81_1Fin.rep_nc hne)
    ⟨κ 0, Ioo_subset_Icc_self (hκ.mem 0), hκ.part_eq 0⟩ c).2 (germ_of_argLift p hκ.run0 hθ ?_)⟩
  have h2 := hlim.const_mul (-(AnnularCut.γ p))
  rw [hrate] at h2
  exact h2.congr fun r => (mul_div_assoc _ _ _).symm

end IGBlueprint.Root811
