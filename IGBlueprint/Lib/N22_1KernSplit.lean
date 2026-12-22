import IGBlueprint.Lib.N22_1KernDir
import IGBlueprint.Lib.N22_1FinDictB

/-!
# Node 22.1, the conditional law of the ray: splitting a test of the window

Let `K ⊆ O ⊆ U` with `K` compact. The Riesz vector of a test `φ` of `U` is a sum `a + y`, where `a`
is a limit of directions `θ` supported off `K`, `y` is a limit of the vectors of tests supported in
`O`, and `y` is orthogonal to all directions off `K` (`exists_split_test`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace ContDiff

namespace IGBlueprint.Lib.N22_1Kern

open IGBlueprint LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3 LQGMetric.MarkovNorm LQGMetric.MarkovHarm
  IGBlueprint.Lib.N22_1Fin

variable {U : Opens ℂ}

/-- a test of `U` as a test of the plane -/
def ex (φ : Test U) : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

theorem ex_add (φ ψ : Test U) : ex (φ + ψ) = ex φ + ex ψ := by ext z; rfl

theorem ex_neg (φ : Test U) : ex (-φ) = -ex φ := by ext z; rfl

theorem ex_lap (θ : zsSub (U : Set ℂ)) : ex (cmTestOn θ) = lapT θ := by ext z; rfl

theorem exists_split_test (hU : Anch U) (hUne : (U : Set ℂ).Nonempty) {K : Set ℂ}
    (hK : IsCompact K) {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) (hOU : O ⊆ U) (φ : Test U) :
    ∃ (θ : ℕ → zsSub (U : Set ℂ)) (χ : ℕ → Test U) (a y : HE U),
      (∀ n, tsupport (θ n).1 ⊆ Kᶜ) ∧ (∀ n, tsupport (χ n) ⊆ O) ∧
      Tendsto (fun n => gradLin U (θ n)) atTop (𝓝 a) ∧
      Tendsto (fun n => rz U (ex (χ n))) atTop (𝓝 y) ∧ a + y = rz U (ex φ) ∧
      ∀ θ : zsSub (U : Set ℂ), tsupport θ.1 ⊆ Kᶜ → ⟪gradLin U θ, y⟫ = 0 := by
  obtain ⟨ψ, hψ, hψc, hψO, W, hW, hKW, hψ1⟩ := exists_mult hK hO hKO
  let D : Opens ℂ := U ⊓ ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  have hDU : D ≤ U := inf_le_left
  have hDne : (D : Set ℂ).Nonempty := ne_diff hUne hK (hKO.trans hOU)
  have hD : Anch D := hU.mono hDU
  have hoff : tsupport (fun z => 1 - ψ z) ⊆ Kᶜ := fun z hz hzK => by
    have h1 : (Function.support fun z => 1 - ψ z) ⊆ Wᶜ := fun w hw hwW => hw (by
      show 1 - ψ w = 0; rw [hψ1 w hwW, sub_self])
    exact closure_minimal h1 hW.isClosed_compl hz (hKW hzK)
  have hψD : ∀ f ∈ zeroSpace (U : Set ℂ), (fun z => (1 - ψ z) * f z) ∈ zeroSpace (D : Set ℂ) :=
    fun f hf => mul_mem_zs hψ.one_sub.smooth hf fun z hz => ⟨hf.2.2 hz.2, hoff hz.1⟩
  obtain ⟨C, hC, hmul⟩ := gc_mul hD hDne hU hUne hψ.one_sub hψD
  choose g hg using fun n : ℕ => exists_grad_approx hD (rz D (ex φ))
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hlim : Tendsto (fun n => ‖rz D (ex φ) - gradLin D (g n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hg n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hgD : Tendsto (fun n => gradLin D (g n)) atTop (𝓝 (rz D (ex φ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hlim.congr fun n => norm_sub_rev _ _
  have hUc : CauchySeq fun n => gradLin U (up hDU (g n)) := by
    have hc := hgD.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn k hk => ?_⟩
    rw [dist_eq_norm, norm_sub_up hDU, ← dist_eq_norm]
    exact hN n hn k hk
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hUc
  let ζ : ℕ → TestC := fun n => ex φ - lapT (g n)
  let χ : ℕ → Test U := fun n => ⟨mulT ψ hψ.smooth (ζ n), (mulT ψ hψ.smooth (ζ n)).contDiff,
    (mulT ψ hψ.smooth (ζ n)).hasCompactSupport, (tsupport_mulT_left _ _ _).trans (hψO.trans hOU)⟩
  let ξ : ℕ → TestC := fun n => mulT _ hψ.one_sub.smooth (ζ n)
  have hsum : ∀ n, ex (χ n) = ex φ - ξ n - lapT (up hDU (g n)) := fun n => by
    ext z
    show ψ z * (φ z - lapT (g n) z) = φ z - (1 - ψ z) * (φ z - lapT (g n) z) - lapT (g n) z
    ring
  have hrz : ∀ n, rz U (ex (χ n)) = rz U (ex φ) - rz U (ξ n) - gradLin U (up hDU (g n)) := fun n => by
    rw [hsum, rz_sub hU hUne, rz_sub hU hUne, rz_lap hU hUne]
  have hξ : Tendsto (fun n => rz U (ξ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => C * ‖rz D (ex φ) - gradLin D (g n)‖ ^ 2) atTop (𝓝 0) := by
      have := (hlim.pow 2).const_mul C
      simpa using this
    have h2 : Tendsto (fun n => ‖rz U (ξ n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => by
        rw [← gc_self hU, ← gc_sub_lap hD hDne]; exact hmul _) h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    exact h3.congr fun n => Real.sqrt_sq (norm_nonneg _)
  refine ⟨fun n => up hDU (g n), χ, a, rz U (ex φ) - a, fun n z hz => ((g n).2.2.2 hz).2,
    fun n => (tsupport_mulT_left ψ hψ.smooth (ζ n)).trans hψO, ha, ?_, add_sub_cancel _ _, fun θ hθ => ?_⟩
  · have := (tendsto_const_nhds (x := rz U (ex φ))).sub hξ |>.sub ha
    rw [sub_zero] at this
    exact this.congr fun n => (hrz n).symm
  · let θ' : zsSub (D : Set ℂ) := ⟨θ.1, θ.2.1, θ.2.2.1, fun z hz => ⟨θ.2.2.2 hz, hθ hz⟩⟩
    have h1 : ⟪rz U (ex φ), gradLin U θ⟫ = ⟪rz D (ex φ), gradLin D θ'⟫ := by
      rw [inner_rz hU hUne, inner_rz hD hDne]
    have h2 : ∀ n, ⟪gradLin U (up hDU (g n)), gradLin U θ⟫ = ⟪gradLin D (g n), gradLin D θ'⟫ :=
      fun n => by
        rw [← rz_lap hU hUne, ← rz_lap hD hDne, inner_rz hU hUne, inner_rz hD hDne]; rfl
    have h3 : ⟪a, gradLin U θ⟫ = ⟪rz D (ex φ), gradLin D θ'⟫ :=
      tendsto_nhds_unique ((ha.inner tendsto_const_nhds).congr h2)
        (hgD.inner tendsto_const_nhds)
    rw [real_inner_comm, inner_sub_left, h1, h3, sub_self]

end IGBlueprint.Lib.N22_1Kern
