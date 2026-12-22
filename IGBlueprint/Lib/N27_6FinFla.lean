import IGBlueprint.Lib.N27_6FinFlz

/-!
# Node 27.6: part 3, the value on the side of the path

`flank`: the corrected mean tends to the wall value plus the wall gap at the flank on the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall Rig nst mem_H

/-- The numbers. -/
theorem flank_value (p : Seed) (e : Side) (j j' : ℤ) :
    e.select (-lam p.q) (lam p.q - p.r) - p.σ * (((j - j' : ℤ) : ℝ) * fullTurn) - p.A * (((j - e.select 0 1 : ℤ) : ℝ) * fullTurn) =
      -0 * p.σ - j * p.r + j' * period p.q + e.select (-lam p.q) (lam p.q - period p.q) := by
  have hA : p.A * fullTurn = p.r - p.σ * fullTurn := by
    unfold Seed.A
    have := fullTurn_pos.ne'
    field_simp
  have hper : period p.q = p.σ * fullTurn := by unfold period Seed.σ fullTurn; ring
  rw [show p.A * (((j - e.select 0 1 : ℤ) : ℝ) * fullTurn) = ((j - e.select 0 1 : ℤ) : ℝ) * (p.A * fullTurn) by ring, hA, hper]
  cases e
  · have e1 : ((j - Side.left.select 0 1 : ℤ) : ℝ) = j := by simp [Side.select]
    rw [e1]
    show -lam p.q - _ - _ = _ + -lam p.q
    push_cast; ring
  · have e1 : ((j - Side.right.select 0 1 : ℤ) : ℝ) = j - 1 := by simp [Side.select]
    rw [e1]
    show lam p.q - p.r - _ - _ = _ + (lam p.q - p.σ * fullTurn)
    push_cast; ring

/-- **Part 3.** -/
theorem flank : Flank := by
  intro p U m W γ μ V g hp hq hU hW hN hnp hP F j x hl e d hd S α hS y hy hyr
  obtain ⟨j', hj, hdv⟩ := hd
  obtain ⟨ω, hω⟩ := exists_flk hW hN.fine hl hS
  obtain ⟨hy1, hy2⟩ := ray_abs hy
  have hw₀ : |y| ∈ Ioo 0 S.r := ⟨hy2, hyr⟩
  have hyf : (y : ℂ) = fp e |y| := congrArg Complex.ofReal hy1
  obtain ⟨ℓ, hℓd, hℓb⟩ := arg_log (halfDisk_simply hW.1.1).1 hW.1.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1
  have hℓe : ∀ z ∈ halfDisk W.r, Complex.exp (ℓ z) = W.f z := fun z hz => by
    have h1 := hW.2.2.2.2.2.1 z hz
    obtain ⟨a1, a2⟩ := hℓb z hz
    rw [← Complex.re_add_im (ℓ z), Complex.exp_add, a1, a2, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h1.1)]
    exact h1.2.symm
  obtain ⟨q, r, ε, hε, hr, hqA, hclk, hin, B⟩ := flank_bank hω hP hW hN hU hl hnp hS hj hℓd hℓe (fun z hz => (hℓb z hz).1) hw₀
  obtain ⟨⟨θ, ρ, hρ, hcov, G, hGt, hGv⟩, hread⟩ := B.read hp
  have hexp : ∀ z ∈ halfDisk ε, Complex.exp (flog ℓ S e j |y| z) = W.f (S.f (fp e |y| + z)) := fun z hz => by
    have h1 : S.f (fp e |y| + z) ∈ halfDisk W.r := hS.2.2.2.2.2.2.2.1 (hin z hz)
    unfold flog
    rw [N29_7Fin.exp_deck', ← hℓe _ h1, show ℓ (S.f (fp e |y| + z)) - (j * fullTurn : ℝ) * Complex.I =
      deck (-j) (ℓ (S.f (fp e |y| + z))) by unfold deck; push_cast; ring, N29_7Fin.exp_deck']
  have hhalf : ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), z ∈ halfDisk ε := by
    rw [Complex.ofReal_zero]; exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hε)
  have h1 := (F.path q r hr hqA hclk θ ρ hρ fun w hw => by
    obtain ⟨z, hz, he⟩ := hcov w hw
    show Complex.exp (N29_7Fin.Psi r q w) ∈ _
    rw [he, hexp z hz]
    exact F.maps hW hS (hin z hz)).comp hGt
  have h2 := (h1.add hread).sub_const (p.A * (((j - e.select 0 1 : ℤ) : ℝ) * fullTurn))
  rw [zero_add, flank_value] at h2
  have h3 : W.value + d = -0 * p.σ - j * p.r + j' * period p.q + e.select (-lam p.q) (lam p.q - period p.q) := by
    rw [hdv, arm_offset]; ring
  rw [← h3] at h2
  have h4 : Tendsto (fun z => secMean p W S α g (fp e |y| + z)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (W.value + d)) := by
    refine h2.congr' ?_
    filter_upwards [hhalf] with z hz
    have h5 : S.f (fp e |y| + z) ∈ halfDisk W.r := hS.2.2.2.2.2.2.2.1 (hin z hz)
    obtain ⟨a1, a2⟩ := hℓb _ h5
    have b1 : (flog ℓ S e j |y| z).im = W.branch (S.f (fp e |y| + z)) - ((j - e.select 0 1 : ℤ) : ℝ) * fullTurn := by
      unfold flog deck
      rw [← a1]; simp; ring
    have b2 : (flog ℓ S e j |y| z).re = Real.log ‖W.f (S.f (fp e |y| + z))‖ := by
      unfold flog deck
      rw [← a2]; simp
    simp only [Function.comp_apply]
    rw [hGv z hz, hexp z hz, b1, b2]
    unfold secMean WallCollar.correction
    ring
  -- move the point to the origin
  rw [hyf]
  have h5 : Tendsto (fun z : ℂ => z - fp e |y|) (𝓝[H] (fp e |y|)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h6 := (by fun_prop : Continuous fun z : ℂ => z - fp e |y|).tendsto (fp e |y|)
      rw [sub_self] at h6
      rw [Complex.ofReal_zero]
      exact h6.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h7 : 0 < z.im := hz
      show 0 < (z - fp e |y|).im
      unfold fp
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h7
  refine (h4.comp h5).congr fun z => ?_
  simp only [Function.comp_apply, add_sub_cancel]

end IGBlueprint.Lib.N27_6Fin
