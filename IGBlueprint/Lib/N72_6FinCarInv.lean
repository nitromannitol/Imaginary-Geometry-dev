import IGBlueprint.Lib.N66_1FinRRid
import IGBlueprint.Lib.N66_1FinCelFlt
import IGBlueprint.Lib.N66_1FinRWal
import IGBlueprint.Lib.N11_1FinCyc

/-!
# Node 72.6, `CarryStep`: the local inverse of a chart

`Inv f a V ψ T b`: `ψ` is conformal on the open set `V` and inverts there the chart `f` of a domain in the half-plane; `T` is its turn, and `b = -a ∘ ψ`.
`inv_in`: such an inverse exists at the image of an inner point. `inv_real`: also at the image of a real point near which `f` is real.
`joint`: the turn is near its diagonal value at all near pairs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Car

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N66_1Fin (pair_ball' wall_core plate_id)

/-- **The turn near the diagonal.** -/
theorem joint {O : Set ℂ} (ho : IsOpen O) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f O) (hi : InjOn f O) {L : ℂ → ℂ → ℝ} (hL : PairLift O f L)
    {α : ℂ → ℝ} (hα : ∀ z ∈ O, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) {z₀ : ℂ} (hz₀ : z₀ ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ball z₀ δ, ∀ w ∈ ball z₀ δ, z ≠ w → |L z w - α z₀| < ε := by
  have hdn : deriv f z₀ ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn ho hd hi hz₀
  set β := (deriv f z₀).arg with hβ
  have hv : cis (-β) * deriv f z₀ = (‖deriv f z₀‖ : ℂ) := by
    have h1 : deriv f z₀ = (‖deriv f z₀‖ : ℂ) * cis β := (Complex.norm_mul_exp_arg_mul_I _).symm
    have h2 : cis (-β) * cis β = 1 := by unfold cis; rw [← Complex.exp_add]; simp
    calc _ = cis (-β) * ((‖deriv f z₀‖ : ℂ) * cis β) := by rw [← h1]
      _ = (cis (-β) * cis β) * (‖deriv f z₀‖ : ℂ) := by ring
      _ = _ := by rw [h2, one_mul]
  have hc : ContinuousAt (fun z => (cis (-β) * deriv f z).re) z₀ :=
    Complex.continuous_re.continuousAt.comp (((N27_4Fin.deriv_cont ho hd).continuousAt (ho.mem_nhds hz₀)).const_mul _)
  have h0 : 0 < (cis (-β) * deriv f z₀).re := by rw [hv]; exact norm_pos_iff.2 hdn
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (ho.mem_nhds hz₀) (hc.eventually (lt_mem_nhds h0)))
  have hsub : ball z₀ r ⊆ O := fun z hz => (hrs hz).1
  have hzr : z₀ ∈ ball z₀ r := mem_ball_self hr
  obtain ⟨c, h1, h2⟩ := N27_4Fin.local_diag isOpen_ball (convex_ball _ _) ⟨z₀, hzr⟩ (hd.mono hsub)
    (fun z hz => (hrs hz).2) (N27_4Fin.PairLift.mono' hL hsub) (α := fun z => β + (cis (-β) * deriv f z).arg) fun z _ => rfl
  have h3 : α z₀ = β + (cis (-β) * deriv f z₀).arg + c := tendsto_nhds_unique (hα z₀ hz₀) (h2 z₀ hzr)
  have h4 := IGBlueprint.Lib.N11_1FinCyc.slope_cont ho hd hz₀
  have h5 : Tendsto (fun p : ℂ × ℂ => (cis (-β) * if p.1 = p.2 then deriv f p.1 else (f p.1 - f p.2) / (p.1 - p.2)).arg) (𝓝 (z₀, z₀))
      (𝓝 (cis (-β) * deriv f z₀).arg) := (Complex.continuousAt_arg (Or.inl h0)).tendsto.comp (h4.const_mul _)
  have h6 := (Metric.tendsto_nhds.1 h5 ε hε).and ((isOpen_ball.prod isOpen_ball).mem_nhds (⟨hzr, hzr⟩ : ((z₀, z₀) : ℂ × ℂ) ∈ ball z₀ r ×ˢ ball z₀ r))
  obtain ⟨δ, hδ, h7⟩ := Metric.eventually_nhds_iff_ball.1 h6
  refine ⟨δ, hδ, fun z hz w hw hzw => ?_⟩
  obtain ⟨h8, h9⟩ := h7 (z, w) (by rw [← ball_prod_same]; exact ⟨hz, hw⟩)
  dsimp only at h8
  rw [ite_eq_right hzw, Real.dist_eq] at h8
  rw [h1 z h9.1 w h9.2 hzw, h3]
  have e : N27_4Fin.quot f z w = (f z - f w) / (z - w) := by
    unfold N27_4Fin.quot; rw [← neg_sub (f z), ← neg_sub z, neg_div_neg_eq]
  rw [e]
  convert h8 using 2; ring

/-- **A local inverse of the chart** `f` with the derivative lift `a`. -/
structure Inv (f : SphereMap) (a : ℂ → ℝ) (V : Set ℂ) (ψ : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (b : ℂ → ℝ) : Prop where
  op : IsOpen V
  diff : DifferentiableOn ℂ ψ V
  inj : InjOn ψ V
  pair : PairLift V ψ T
  diag : ∀ z ∈ V, Tendsto (T z) (𝓝[≠] z) (𝓝 (b z))
  bc : ContinuousOn b V
  up : ∀ z ∈ V, z ∈ H → ψ z ∈ H ∧ localCoord f (ψ z) = z ∧ b z = -a (ψ z)

variable {f : SphereMap} {a : ℂ → ℝ}

/-- The inverse of a conformal extension of the chart. -/
theorem inv_of {g : ℂ → ℂ} {a' : ℂ → ℝ} {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hd : DifferentiableOn ℂ g (ball z₀ δ)) (hi : InjOn g (ball z₀ δ))
    (ha : Lift (ball z₀ δ) g a') (h1 : ∀ z ∈ ball z₀ δ, 0 ≤ z.im → g z = localCoord f z) (h2 : ∀ z ∈ ball z₀ δ, z ∈ H → a' z = a z)
    (h3 : ∀ z ∈ ball z₀ δ, g z ∈ H → z ∈ H) :
    ∃ V ψ T b, Inv f a V ψ T b ∧ g z₀ ∈ V ∧ ∀ᶠ z in 𝓝 z₀, 0 ≤ z.im → localCoord f z ∈ V ∧ ψ (localCoord f z) = z := by
  have hz₀ : z₀ ∈ ball z₀ δ := mem_ball_self hδ
  have hW : IsOpen (g '' ball z₀ δ) := N24_3Fin.isOpen_image isOpen_ball hd hi
  set ψ := Function.invFunOn g (ball z₀ δ) with hψ
  have g1 : ∀ w ∈ g '' ball z₀ δ, ψ w ∈ ball z₀ δ ∧ g (ψ w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have g2 : DifferentiableOn ℂ ψ (g '' ball z₀ δ) := N11_1FinGeo.inv_diff isOpen_ball hd hi
  have g3 : InjOn ψ (g '' ball z₀ δ) := fun w hw w' hw' e => by rw [← (g1 w hw).2, ← (g1 w' hw').2, e]
  have g4 : Lift (g '' ball z₀ δ) ψ fun w => -a' (ψ w) := by
    refine ⟨(ha.1.comp g2.continuousOn fun w hw => (g1 w hw).1).neg, fun w hw => ?_⟩
    have hne := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi (g1 w hw).1
    have e : deriv ψ w = (deriv g (ψ w))⁻¹ := by
      have e1 : deriv g (ψ w) * deriv ψ w = 1 := by
        have k1 := (hd.differentiableAt (isOpen_ball.mem_nhds (g1 w hw).1)).hasDerivAt
        have k2 := (g2.differentiableAt (hW.mem_nhds hw)).hasDerivAt
        have k3 := k1.comp w k2
        have k4 : g ∘ ψ =ᶠ[𝓝 w] id := by filter_upwards [hW.mem_nhds hw] with y hy using (g1 y hy).2
        exact (k3.congr_of_eventuallyEq k4.symm).unique (hasDerivAt_id w)
      exact eq_inv_of_mul_eq_one_right e1
    rw [e]; exact N27_1Fin.argOf_inv' (ha.2 _ (g1 w hw).1)
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW _ (mem_image_of_mem g hz₀)
  obtain ⟨T, hT, hTd⟩ := pair_ball' hR (g2.mono hRW) (g3.mono hRW) ⟨g4.1.mono hRW, fun z hz => g4.2 z (hRW hz)⟩
  have hVW : ball (g z₀) (R / 2) ⊆ g '' ball z₀ δ := (ball_subset_ball (by linarith)).trans hRW
  refine ⟨ball (g z₀) (R / 2), ψ, T, _, ⟨isOpen_ball, g2.mono hVW, g3.mono hVW, hT, hTd, g4.1.mono hVW, fun z hz hzH => ?_⟩, mem_ball_self (half_pos hR), ?_⟩
  · obtain ⟨k1, k2⟩ := g1 z (hVW hz)
    have k3 : ψ z ∈ H := h3 _ k1 (by rw [k2]; exact hzH)
    exact ⟨k3, by rw [← h1 _ k1 (le_of_lt k3), k2], by rw [h2 _ k1 k3]⟩
  · filter_upwards [ball_mem_nhds z₀ hδ, (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)).eventually (ball_mem_nhds _ (half_pos hR))] with z k1 k2 k3
    rw [← h1 z k1 k3]
    exact ⟨k2, hi.leftInvOn_invFunOn k1⟩

/-- **The inverse at the image of an inner point.** -/
theorem inv_in (hd : DifferentiableOn ℂ (localCoord f) H) (hi : InjOn (localCoord f) H) (ha : Lift H (localCoord f) a) {z₀ : ℂ} (hz : z₀ ∈ H) :
    ∃ V ψ T b, Inv f a V ψ T b ∧ localCoord f z₀ ∈ V ∧ ∀ᶠ z in 𝓝 z₀, 0 ≤ z.im → localCoord f z ∈ V ∧ ψ (localCoord f z) = z := by
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H z₀ hz
  exact inv_of hδ (hd.mono hs) (hi.mono hs) ⟨ha.1.mono hs, fun z h => ha.2 z (hs h)⟩ (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun z h _ => hs h

/-- **The inverse at the image of a real point**, near which the chart is real. -/
theorem inv_real (hd : DifferentiableOn ℂ (localCoord f) H) (hi : InjOn (localCoord f) H) (hm : MapsTo (localCoord f) H H) (ha : Lift H (localCoord f) a)
    {x₀ ρ : ℝ} (hρ : 0 < ρ) (hc : ∀ z ∈ base ρ, ContinuousWithinAt (localCoord f) {z | 0 ≤ z.im} (x₀ + z)) (hre : ∀ x ∈ Ioo (-ρ) ρ, (localCoord f ((x₀ : ℂ) + (x : ℝ))).im = 0) :
    ∃ V ψ T b, Inv f a V ψ T b ∧ localCoord f x₀ ∈ V ∧ ∀ᶠ z in 𝓝 (x₀ : ℂ), 0 ≤ z.im → localCoord f z ∈ V ∧ ψ (localCoord f z) = z := by
  have him : ∀ z : ℂ, ((x₀ : ℂ) + z).im = z.im := fun z => by simp
  have hup : ∀ z ∈ halfDisk ρ, (x₀ : ℂ) + z ∈ H := fun z hz => by
    show (0 : ℝ) < ((x₀ : ℂ) + z).im
    rw [him]; exact hz.1
  obtain ⟨G, δ, n, hδ, hδρ, hG, hGl, hGd, hGF, key⟩ := wall_core (Ξ := fun z => localCoord f (x₀ + z)) (α := fun z => a (x₀ + z)) plate_id hρ
    (fun z hz => (hc z hz).comp (by fun_prop) fun w hw => by show 0 ≤ ((x₀ : ℂ) + w).im; rw [him]; exact hw.1)
    (hd.comp (by fun_prop) hup) (fun z hz w hw e => add_left_cancel (hi (hup z hz) (hup w hw) e))
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hm (hup z hz), rfl⟩)
    (fun x hx => by rintro ⟨z, hz, e⟩; have h1 : 0 < z.im := hz; rw [show z = localCoord f ((x₀ : ℂ) + (x : ℝ)) from e, hre x hx] at h1; exact lt_irrefl _ h1)
    ⟨ha.1.comp (by fun_prop) hup, fun z hz => by
      have e : deriv (fun z => localCoord f (x₀ + z)) z = deriv (localCoord f) (x₀ + z) := deriv_comp_const_add (localCoord f) (x₀ : ℂ) z
      rw [e]; exact ha.2 _ (hup z hz)⟩
  obtain ⟨Ψ, r, ρ', hr, hrδ, gg⟩ := N59_2Fin.exists_germ hδ hG hGl hGd
  have hrs : ball ((0 : ℝ) : ℂ) r ⊆ ball ((0 : ℝ) : ℂ) δ := ball_subset_ball hrδ
  have hsh : MapsTo (fun z : ℂ => z - x₀) (ball (x₀ : ℂ) r) (ball ((0 : ℝ) : ℂ) r) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢; simpa using hz
  have hGi : InjOn G (ball ((0 : ℝ) : ℂ) r) := fun z hz w hw e => by rw [← gg.left z hz, ← gg.left w hw, e]
  have hb : ∀ {z : ℂ}, z ∈ ball ((0 : ℝ) : ℂ) r → 0 ≤ z.im → z ∈ base δ := fun {z} hz h => by rw [base_ball]; exact ⟨hrs hz, h⟩
  have himm : ∀ z : ℂ, (z - x₀).im = z.im := fun z => by simp
  have hne : ∀ z ∈ ball ((0 : ℝ) : ℂ) δ, deriv G z ≠ 0 := fun z hz h => by have := hGd z hz; rw [h] at this; simp at this
  have h1 : ∀ z ∈ ball (x₀ : ℂ) r, 0 ≤ z.im → G (z - x₀) = localCoord f z := fun z hz h => by
    have := hGF _ (hb (hsh hz) (by rw [himm]; exact h))
    rw [show G (z - x₀) = localCoord f (x₀ + (z - x₀)) from this, add_sub_cancel]
  have := inv_of (f := f) (a := a) (g := fun z => G (z - x₀)) (a' := fun z => Complex.arg (deriv G (z - x₀)) + n * (2 * π)) hr
    (hG.diff.comp (by fun_prop) fun z hz => hrs (hsh hz)) (fun z hz w hw e => sub_left_injective (hGi (hsh hz) (hsh hw) e))
    ⟨((N59_2Fin.continuousOn_arg_deriv hG hGd).comp (by fun_prop) fun z hz => hrs (hsh hz)).add continuousOn_const, fun z hz => by
      have e : deriv (fun z => G (z - x₀)) z = deriv G (z - x₀) := deriv_comp_sub_const G (x₀ : ℂ) z
      rw [e]; exact N27_3Fin.argOf_add_turn (N27_1Fin.argOf_arg (hne _ (hrs (hsh hz)))) n⟩ h1
    (fun z hz hzH => by
      have hz' : z - x₀ ∈ halfDisk δ := by rw [half_eq]; exact ⟨hrs (hsh hz), by show (0 : ℝ) < (z - x₀).im; rw [himm]; exact hzH⟩
      have := key _ hz'
      rw [add_sub_cancel] at this
      rw [this]; ring)
    fun z hz hzH => by
      have h2 : 0 < (G (z - x₀)).im := hzH
      rcases lt_trichotomy z.im 0 with h | h | h
      · have := hGl _ (hrs (hsh hz)) (by rw [himm]; exact h)
        linarith
      · have e : z - x₀ = ((z.re - x₀ : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
        have := hG.real (z.re - x₀) (by rw [← e]; exact hrs (hsh hz))
        rw [← e] at this; linarith
      · exact h
  rwa [show G ((x₀ : ℂ) - x₀) = localCoord f x₀ from h1 _ (mem_ball_self hr) (by simp)] at this

end IGBlueprint.Lib.N72_6Fin.Car
