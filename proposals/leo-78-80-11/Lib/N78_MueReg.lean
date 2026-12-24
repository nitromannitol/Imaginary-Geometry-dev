import IGBlueprint.Lib.N78_MucRef
import IGBlueprint.Lib.N78_MuaReg

/-!
# Node 78.1, `pair_agree_boundary`: regular points of a side chart

`edge_reg`: where a side chart `Φ` tends to a point of the outer edge off the cut, `-i (Φ - M)` is regular. `line_reg`: `ψ = Φ⁻¹ ∘ f` is regular where the values of
`f` near `x` lie off the image of `Φ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint
open QuantumZipper.K3 (IsConformalOnto isConformalOnto_symm)
open Function (invFunOn invFunOn_mem invFunOn_eq)
open IGBlueprint.Lib.N78_Mua (Reg reg_of real_cl)
open IGBlueprint.Lib.N78_Muc (vst half_disc inv_small)

theorem edge_reg {M y : ℝ} {K : Set ℂ} {w₀ : ℂ} {Φ : ℂ → ℂ} (hK : IsClosed K) (hM : 0 < M) (hΦ : IsConformalOnto Φ H (connectedComponentIn (vst M \ K) w₀))
    {q₀ : ℝ} (hp : (M : ℂ) + y * Complex.I ∉ K) (h : Tendsto Φ (𝓝[H] (q₀ : ℂ)) (𝓝 ((M : ℂ) + y * Complex.I))) :
    Reg (fun w => -Complex.I * (Φ w - M)) q₀ y := by
  set p : ℂ := (M : ℂ) + y * Complex.I with hpd
  have pre : p.re = M := by simp [hpd]
  set U := connectedComponentIn (vst M \ K) w₀ with hU
  have hin : ∀ z ∈ H, Φ z ∈ U := fun z hz => hΦ.image_eq ▸ mem_image_of_mem Φ hz
  have hUs : ∀ w ∈ U, w.re < M := fun w hw => (connectedComponentIn_subset _ _ hw).1.2
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.isOpen_iff.1 hK.isOpen_compl p hp
  set r := min r₀ M with hr
  have r0 : 0 < r := lt_min hr₀ hM
  have hdis : Disjoint (ball p r) K := disjoint_left.2 fun z hz hz' => hr₀' (ball_subset_ball (min_le_left _ _) hz) hz'
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h.eventually (ball_mem_nhds p (half_pos r0))))
  have key : ∀ t : ℝ, dist (t : ℂ) q₀ < δ → Tendsto (fun z => (-Complex.I * (Φ z - M)).im) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    rw [Metric.tendsto_nhds]
    intro η hη
    have near : ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ H ∧ Φ z ∈ ball p (r / 2) := eventually_nhdsWithin_iff.2 (by
      filter_upwards [isOpen_ball.mem_nhds (show (t : ℂ) ∈ ball (q₀ : ℂ) δ from ht)] with z hz hz' using ⟨hz', hb hz hz'⟩)
    set K₁ : Set ℂ := closedBall p (r / 2) ∩ {w | w.re ≤ M - η} with hK₁
    have hK₁c : IsCompact K₁ := (isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_re continuous_const)
    have hbt := N78_Mua.real_bot t
    obtain ⟨z₁, z1, z2⟩ := near.exists
    have hsub : K₁ ⊆ U := fun w hw => by
      refine half_disc pre (min_le_right _ _) hdis (ball_subset_ball (by linarith) z2) (hUs _ (hin z₁ z1)) (hin z₁ z1) ⟨?_, ?_⟩
      · exact closedBall_subset_ball (by linarith) hw.1
      · have : w.re ≤ M - η := hw.2
        show w.re < M; linarith
    have hi : IsCompact (invFunOn Φ H '' K₁) := hK₁c.image_of_continuousOn ((isConformalOnto_symm hΦ).diffOn.continuousOn.mono hsub)
    have hn : (t : ℂ) ∉ invFunOn Φ H '' K₁ := by
      rintro ⟨w, hw, e⟩
      have h1 : invFunOn Φ H w ∈ H := invFunOn_mem (by have := hsub hw; rw [← hΦ.image_eq] at this; exact this)
      rw [e] at h1
      have : (0 : ℝ) < ((t : ℂ)).im := h1
      simp at this
    filter_upwards [near, mem_nhdsWithin_of_mem_nhds (hi.isClosed.isOpen_compl.mem_nhds hn)] with z hz hz'
    have h1 : ¬ Φ z ∈ K₁ := fun h2 => hz' ⟨Φ z, h2, by
      have h3 : ∃ a ∈ H, Φ a = Φ z := ⟨z, hz.1, rfl⟩
      exact hΦ.injOn (invFunOn_mem h3) hz.1 (invFunOn_eq h3)⟩
    have h2 : M - η < (Φ z).re := by
      by_contra h3
      exact h1 ⟨ball_subset_closedBall hz.2, not_lt.1 h3⟩
    have h3 := hUs _ (hin z hz.1)
    have e : (-Complex.I * (Φ z - M)).im = M - (Φ z).re := by simp
    rw [e, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hm : MapsTo (fun w => -Complex.I * (Φ w - M)) H H := fun w hw => by
    show 0 < (-Complex.I * (Φ w - M)).im
    have := hUs _ (hin w hw)
    simp; linarith
  obtain ⟨p', hp'⟩ := reg_of (ψ := fun w => -Complex.I * (Φ w - M)) (x := q₀) ((hΦ.diffOn.sub_const _).const_mul _) hm (by
    have : ∀ᶠ t : ℝ in 𝓝 q₀, (t : ℂ) ∈ ball (q₀ : ℂ) δ := Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))
    filter_upwards [this] with t ht using key t ht)
  have hbot := N78_Mua.real_bot q₀
  have h1 := tendsto_nhds_unique hp'.lim ((h.sub_const (M : ℂ)).const_mul (-Complex.I))
  have h2 : (p' : ℂ) = y := by
    rw [h1, hpd]; linear_combination (-(y : ℂ)) * Complex.I_mul_I
  have h3 : p' = y := by exact_mod_cast h2
  rw [← h3]; exact hp'

/-- The change of charts at a point of the cut. -/
theorem line_reg {U : Set ℂ} {f Φ : ℂ → ℂ} (hΦ : IsConformalOnto Φ H U) (hinf : Tendsto Φ (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ)) (fd : DifferentiableOn ℂ f H)
    (fc : ContinuousOn f (closure H)) (hU : MapsTo f H U) {x : ℝ} (hx : ∀ᶠ t : ℝ in 𝓝 x, f t ∉ U) :
    (DifferentiableOn ℂ (fun z => invFunOn Φ H (f z)) H ∧ MapsTo (fun z => invFunOn Φ H (f z)) H H ∧ ∀ z ∈ H, Φ (invFunOn Φ H (f z)) = f z) ∧
      ∃ p : ℝ, Reg (fun z => invFunOn Φ H (f z)) x p := by
  have ex : ∀ z ∈ H, ∃ a ∈ H, Φ a = f z := fun z hz => by have := hU hz; rwa [← hΦ.image_eq] at this
  have a1 : DifferentiableOn ℂ (fun z => invFunOn Φ H (f z)) H := (isConformalOnto_symm hΦ).diffOn.comp fd hU
  have a2 : MapsTo (fun z => invFunOn Φ H (f z)) H H := fun z hz => invFunOn_mem (ex z hz)
  have a3 : ∀ z ∈ H, Φ (invFunOn Φ H (f z)) = f z := fun z hz => invFunOn_eq (ex z hz)
  refine ⟨⟨a1, a2, a3⟩, reg_of a1 a2 (hx.mono fun t ht => ?_)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto f (𝓝[H] (t : ℂ)) (𝓝 (f t)) := (fc _ (real_cl t)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  filter_upwards [h1.eventually (inv_small hΦ hinf ht hε), self_mem_nhdsWithin] with z h2 h3
  have h4 : 0 < (invFunOn Φ H (f z)).im := a2 h3
  rw [Real.dist_eq, sub_zero, abs_of_pos h4]
  exact h2 _ (a2 h3) (a3 z h3)

end IGBlueprint.Lib.N78_Mue
