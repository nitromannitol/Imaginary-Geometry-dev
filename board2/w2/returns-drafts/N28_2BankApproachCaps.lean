import IGBlueprint.Lib.N28_2BankApproachLabels
import IGBlueprint.Lib.N28_2ScaledBankVariation

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint QuantumZipper

/-- No bound on tangential approach is needed for the physical
shrinking cap. The affine radius-four images lie in every prescribed
neighborhood of the genuine bank access, by its one-sided
continuous chart extension. -/
theorem bank_approach_caps_shrink {F : ℂ→ℂ} {x : ℝ} {p : ℂ}
    (hF : Tendsto F (𝓝[H] (x:ℂ)) (𝓝 p)) (a y : ℕ→ℝ)
    (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0)) :
    ∀ N∈𝓝 p,∀ᶠ n in atTop,
      (fun z=>F ((a n:ℂ)+y n•z)) '' halfDisk 4⊆N := by
  intro N hN
  have hpre : F ⁻¹' N∈𝓝[H] (x:ℂ) := hF hN
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  have hSmall : ∀ᶠ n in atTop,|a n-x|+4*y n<δ := by
    have ht := ((continuous_abs.tendsto (x-x)).comp (ha.sub_const x)).add (hyLim.const_mul 4)
    simpa using ht.eventually (eventually_lt_nhds hδ)
  filter_upwards [hSmall] with n hn u hu
  obtain ⟨z,hz,rfl⟩ := hu
  have hIm : ((a n:ℂ)+y n•z)∈H := by
    change 0<((a n:ℂ)+y n•z).im
    simpa [Complex.real_smul] using mul_pos (hy n) hz.1
  have hNear : (a n:ℂ)+y n•z∈ball (x:ℂ) δ := by
    have hz' := mem_ball_zero_iff.1 hz.2
    rw [mem_ball,Complex.dist_eq,show (a n:ℂ)+y n•z-(x:ℂ)=((a n:ℂ)-(x:ℂ))+y n•z by abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,abs_of_pos (hy n)]
    nlinarith [hy n]
  exact hsub ⟨hNear,hIm⟩

/-- The actual shrinking trial observations avoid each fixed compact
subset of the surviving physical complement. This is exactly the
hypothesis used in the conditional Gaussian tail-zero-one proof. -/
theorem bank_approach_caps_avoid {F : ℂ→ℂ} {x : ℝ} {p : ℂ} {W : Window}
    (hF : Tendsto F (𝓝[H] (x:ℂ)) (𝓝 p)) (hp : p∉points W) (a y : ℕ→ℝ)
    (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0))
    (V : ℕ→Window) (hV : ∀ᶠ n in atTop,points (V n)⊆(fun z=>F ((a n:ℂ)+y n•z)) '' halfDisk 4) :
    ∀ C : Set ℂ,IsCompact C → C⊆points W → ∀ᶠ n in atTop,Disjoint C (points (V n)) := by
  intro C hC hCW
  have hN : Cᶜ∈𝓝 p := hC.isClosed.isOpen_compl.mem_nhds (fun h=>hp (hCW h))
  have hShrink := bank_approach_caps_shrink hF a y hy ha hyLim Cᶜ hN
  filter_upwards [hV,hShrink] with n hn hs
  exact disjoint_left.2 fun u hu hv=>(hs (hn hv)) hu

end IGBlueprint.Lib.N28_2
