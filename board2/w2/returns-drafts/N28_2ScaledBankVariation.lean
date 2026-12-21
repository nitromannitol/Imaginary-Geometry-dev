import IGBlueprint.Lib.N28_2ScaledWall
import IGBlueprint.Lib.N22_1MeasureCore
import IGBlueprint.Lib.N25_2Far

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric QuantumZipper N4_1

/-- The explicit reflected wall cutoff at normalized radius four
has vanishing variation along any interior seeds approaching the
chosen bank access. No conic approach or bound on the ratio of
horizontal to vertical distance is required. -/
theorem scaled_bank_variation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld hWin} (hh : IsZeroBoundaryGFF hWin h P)
    {V ψ : ℂ→ℝ} {x r L B : ℝ}
    (hr : 0<r) (hL : 0≤L) (hB : 0≤B)
    (hV : ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ) V (ball (x:ℂ) r))
    (hBound : ∀ z∈ball (x:ℂ) r,|V z|≤L*|z.im| ∧ ‖fderiv ℝ V z‖≤L)
    (hψ : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ) ψ) (hψB : ∀ z,|ψ z|≤1 ∧ ‖fderiv ℝ ψ z‖≤B)
    (hψK : tsupport ψ⊆closedBall (0:ℂ) 4) (hψOne : ∀ z∈ball (0:ℂ) 3,ψ z=1)
    (a y : ℕ→ℝ) (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0)) :
    let G := fun (n : ℕ) (z : ℂ)=>ψ z*V ((a n:ℂ)+y n•z)
    Tendsto (fun n=>tv ((P.map h).map (·+regular hWin (G n))) (P.map h)) atTop (𝓝 0) := by
  intro G
  let C : ℝ := (2*Real.pi)⁻¹*(volume (closedBall (0:ℂ) 4)).toReal
  let M := fun n=>L*y n*(1+4*B)
  have hSmall : ∀ᶠ n in atTop,|a n-x|+4*y n<r := by
    have ht := ((continuous_abs.tendsto (x-x)).comp (ha.sub_const x)).add (hyLim.const_mul 4)
    simpa using ht.eventually (eventually_lt_nhds hr)
  have hM : Tendsto M atTop (𝓝 0) := by
    simpa [M] using (hyLim.const_mul L).mul_const (1+4*B)
  have hC : 0≤C := by dsimp [C];positivity
  have hHi : ∀ᶠ n in atTop,tv ((P.map h).map (·+regular hWin (G n))) (P.map h)≤
      Real.sqrt (Real.exp (C*(M n)^2)-1) := by
    filter_upwards [hSmall] with n hn
    obtain ⟨hc,_,_,he⟩ := scaled_wall_cut hr hL hB hV hBound hψ hψB hψK hψOne (hy n) hn
    have hN : (points hWin).Nonempty := ⟨Complex.I,by simp [hWin,QuantumZipper.H]⟩
    have hTv := tv_shift_halfCut (W:=hWin) subset_rfl hN hh hc
    apply hTv.trans
    apply Real.sqrt_le_sqrt
    apply sub_le_sub_right
    exact Real.exp_le_exp.2 (by simpa [C,M,mul_assoc] using he)
  have hUpper : Tendsto (fun n=>Real.sqrt (Real.exp (C*(M n)^2)-1)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (Real.exp (C*0^2)-1)).comp
      (((Real.continuous_exp.tendsto (C*0^2)).comp ((hM.pow 2).const_mul C)).sub_const 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _=>N25_2.tv_nonneg) hHi

end IGBlueprint.Lib.N28_2
