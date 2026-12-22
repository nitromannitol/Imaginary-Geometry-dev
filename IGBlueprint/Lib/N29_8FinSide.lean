import IGBlueprint.Lib.N29_8FinPos
import IGBlueprint.Lib.N29_8FinMean

/-!
# Node 29.8: the position of the new banks

`exists_side`: the comparison chart `ζ`, its real values `z` between the edges, the driver at the tip, and
the place of the points on either side of the driver on the two banks of the ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_4Fin

variable {e : PlaneRay} {l : Lens} {X : HalfPath} {κ : ℝ≥0 → ℝ} {s : ℝ≥0} {W : ℝ≥0 → ℝ}

/-- The driver is strictly between the edges when the tip is off the line. -/
theorem driver_mid (ha : X.valid) (hi : Function.Injective X.η) (hW : X.driven W) (hsH : X.η s ∈ H) :
    W s ∈ Ioo (X.edge .left s) (X.edge .right s) := by
  have h1 := driven_mem ha hi hW s
  have h2 := tip_eq ha hi hW s
  have key : ∀ d : Side, X.edge d s ≠ W s := fun d h => by
    have h3 := Fi_edge ha (d := d) (t := s)
    rw [h, h2] at h3
    rw [h3] at hsH
    exact absurd (show 0 < ((d.sign * X.extent d s : ℝ) : ℂ).im from hsH) (by simp)
  exact ⟨lt_of_le_of_ne h1.1 (key .left), lt_of_le_of_ne h1.2 (key .right).symm⟩

/-- The comparison of the two charts. -/
structure Side2 (e : PlaneRay) (l : Lens) (X : HalfPath) (κ : ℝ≥0 → ℝ) (W : ℝ≥0 → ℝ) (s : ℝ≥0)
    (ζ : ℂ → ℂ) (z : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℂ ζ H
  maps : MapsTo ζ H H
  inj : InjOn ζ H
  eq : ∀ y ∈ H, Psi e (κ s) (ζ y) = gl l X s y
  edge : Edge ζ (X.edge .left s) (X.edge .right s) z
  tip : z (W s) = -e.U (κ s)

theorem exists_side (h : Cross e l X κ) (hW : X.driven W) (hs : 0 < s) (hsH : X.η s ∈ H) :
    ∃ ζ z, Side2 e l X κ W s ζ z := by
  obtain ⟨ζ, hd, hm, hi, he⟩ := exists_zeta h.fine.gen (κ s) (gl_diff h s) (gl_inj h s) fun y hy => gl_ext h hs hy
  obtain ⟨z, hz⟩ := exists_edge hd hm hi fun x hx => by
    obtain ⟨a, ha, h1⟩ := gl_exp h hs (Fi_mid h.val h.inj hW hx)
    exact zeta_im h.fine.gen (κ s) hm he inf_le_right ha h1
  refine ⟨ζ, z, hd, hm, hi, he, hz, ?_⟩
  have hWm := driver_mid h.val h.inj hW hsH
  have : (𝓝[H] ((W s : ℝ) : ℂ)).NeBot := nhds_H_neBot (by simp)
  obtain ⟨hv, hp⟩ := psi_lim h.fine (F := 𝓝[H] ((W s : ℝ) : ℂ)) (t := κ s)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hm hy, he y hy⟩) (hz.lim _ hWm)
    (gl_lim h hs (tip_eq h.val h.inj hW s))
  exact Complex.ofReal_injective (tip_unique h.fine hv hp)

section
variable {ζ : ℂ → ℂ} {z : ℝ → ℝ} (h : Cross e l X κ) (hW : X.driven W) (hs : 0 < s)
  (hS : Side2 e l X κ W s ζ z)
include h hW hs hS

omit hs in
theorem side_val {x : ℝ} (hx : x ∈ Ioo (X.edge .left s) (X.edge .right s)) (hF : Fi X s x ∈ H) :
    Vis e (κ s) (z x : ℂ) ∧ ∀ c : ℝ, ∀ k : ℤ, k ≠ 0 → Psi e (κ s) (z x : ℂ) ≠ e.tipLog c + 2 * π * k * I := by
  obtain ⟨u, hu, hxu⟩ := Fi_mid h.val h.inj hW hx
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne zero_le fun h0 => ?_
    rw [← hxu, ← h0, h.val.2.1] at hF
    exact absurd (show 0 < (0 : ℂ).im from hF) (by simp)
  have : (𝓝[H] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
  obtain ⟨hv, hp⟩ := psi_lim h.fine (F := 𝓝[H] (x : ℂ)) (t := κ s)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hS.maps hy, hS.eq y hy⟩) (hS.edge.lim x hx)
    (gl_lim h hu0 hxu.symm)
  refine ⟨hv, fun c k hk => ?_⟩
  rw [hp, ← h.on u hu0]
  exact h.sep _ (by rw [hxu]; exact hF) c k hk

omit hs in
/-- A point off the line with real value in a given interval. -/
theorem side_target {x₁ x₂ α β : ℝ} (h1 : x₁ ∈ Ioo (X.edge .left s) (X.edge .right s))
    (h2 : x₂ ∈ Ioo (X.edge .left s) (X.edge .right s)) (h12 : x₁ < x₂) (hαβ : α < β) (ha : z x₁ < β)
    (hb : α < z x₂) : ∃ x ∈ Ioo x₁ x₂, Fi X s x ∈ H ∧ z x ∈ Ioo α β := by
  have hz12 := hS.edge.mono h1 h2 h12
  have hsub : Icc x₁ x₂ ⊆ Ioo (X.edge .left s) (X.edge .right s) := fun x hx =>
    ⟨h1.1.trans_le hx.1, hx.2.trans_lt h2.2⟩
  have hαβ' : max α (z x₁) < min β (z x₂) := max_lt (lt_min hαβ hb) (lt_min ha hz12)
  have hiv := intermediate_value_Icc h12.le (hS.edge.cont.mono hsub)
  obtain ⟨p, hp, hpe⟩ := hiv ⟨le_max_right α _, (hαβ'.trans_le (min_le_right _ _)).le⟩
  obtain ⟨q, hq, hqe⟩ := hiv ⟨(le_max_right α _).trans hαβ'.le, min_le_right β _⟩
  have hpq : p < q := (hS.edge.mono.lt_iff_lt (hsub hp) (hsub hq)).1 (by rw [hpe, hqe]; exact hαβ')
  obtain ⟨x, hx, hF⟩ := no_real (s := s) h.val h.inj hW hpq fun x hx => hsub ⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩
  have hxs : x ∈ Ioo (X.edge .left s) (X.edge .right s) := hsub ⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩
  refine ⟨x, ⟨hp.1.trans_lt hx.1, hx.2.trans_le hq.2⟩, hF, ?_, ?_⟩
  · have := hS.edge.mono (hsub hp) hxs hx.1
    rw [hpe] at this; exact (le_max_left _ _).trans_lt this
  · have := hS.edge.mono hxs (hsub hq) hx.2
    rw [hqe] at this; exact this.trans_le (min_le_left _ _)

omit hs in
/-- **To the right of the driver** lies the bank after the tip. -/
theorem side_right' (hsH : X.η s ∈ H) {x : ℝ} (hx : x ∈ Ioo (W s) (X.edge .right s)) :
    z x + e.U (κ s) ∈ Ioo 0 (2 * π - e.X (κ s)) := by
  have hWm := driver_mid h.val h.inj hW hsH
  have hxm : x ∈ Ioo (X.edge .left s) (X.edge .right s) := ⟨hWm.1.trans hx.1, hx.2⟩
  have hX := X_mem h.fine.gen (κ s)
  have h0 := hS.edge.mono hWm hxm hx.1
  rw [hS.tip] at h0
  refine ⟨by linarith, ?_⟩
  by_contra hcon
  obtain ⟨x', hx'⟩ := exists_between hx.2
  have hxm' : x' ∈ Ioo (X.edge .left s) (X.edge .right s) := ⟨hxm.1.trans hx'.1, hx'.2⟩
  have h1 := hS.edge.mono hxm hxm' hx'.1
  have h2 : 2 * π - e.X (κ s) < z x' + e.U (κ s) := (not_lt.1 hcon).trans_lt (by linarith)
  have hWx : W s < x' := hx.1.trans hx'.1
  rcases eq_or_lt_of_le hX.1 with hX0 | hX0
  · -- the bank after the tip fills the circle
    obtain ⟨y, hy, hyF, hyz⟩ := side_target h hW hS hWm hxm' hWx (α := 2 * π - e.U (κ s))
      (β := 4 * π - e.U (κ s)) (by linarith [Real.pi_pos]) (by rw [hS.tip]; linarith [Real.pi_pos])
      (by rw [← hX0] at h2; linarith)
    have hym : y ∈ Ioo (X.edge .left s) (X.edge .right s) := ⟨hWm.1.trans hy.1, hy.2.trans hxm'.2⟩
    obtain ⟨hv, hne⟩ := side_val h hW hS hym hyF
    have hv' := vis_shift hv 1
    obtain ⟨c, -, -, hc⟩ := bank_lower h.fine hv' (by
      push_cast; rw [← hX0]; exact ⟨by linarith [hyz.1], by linarith [hyz.2]⟩)
    refine hne c (-1) (by decide) ?_
    rw [← hc, psi_shift]
    simp only [deck, fullTurn]; push_cast; ring
  · obtain ⟨y, hy, hyF, hyz⟩ := side_target h hW hS hWm hxm' hWx (α := 2 * π - e.X (κ s) - e.U (κ s))
      (β := 2 * π - e.U (κ s)) (by linarith [Real.pi_pos]) (by rw [hS.tip]; linarith [Real.pi_pos])
      (by linarith)
    have hym : y ∈ Ioo (X.edge .left s) (X.edge .right s) := ⟨hWm.1.trans hy.1, hy.2.trans hxm'.2⟩
    obtain ⟨hv, hne⟩ := side_val h hW hS hym hyF
    obtain ⟨c, -, -, hc⟩ := bank_upper h.fine hv ⟨by linarith [hyz.1], by linarith [hyz.2]⟩
    refine hne c (-1) (by decide) ?_
    rw [hc]; push_cast; ring

omit hs in
/-- **To the left of the driver** lies the bank before the tip. -/
theorem side_left' (hsH : X.η s ∈ H) {x : ℝ} (hx : x ∈ Ioo (X.edge .left s) (W s)) :
    z x + e.U (κ s) ∈ Ioo (-e.X (κ s)) 0 := by
  have hWm := driver_mid h.val h.inj hW hsH
  have hxm : x ∈ Ioo (X.edge .left s) (X.edge .right s) := ⟨hx.1, hx.2.trans hWm.2⟩
  have hX := X_mem h.fine.gen (κ s)
  have h0 := hS.edge.mono hxm hWm hx.2
  rw [hS.tip] at h0
  refine ⟨?_, by linarith⟩
  by_contra hcon
  obtain ⟨x', hx'⟩ := exists_between hx.1
  have hxm' : x' ∈ Ioo (X.edge .left s) (X.edge .right s) := ⟨hx'.1, hx'.2.trans hxm.2⟩
  have h1 := hS.edge.mono hxm' hxm hx'.2
  have h2 : z x' + e.U (κ s) < -e.X (κ s) := lt_of_lt_of_le (by linarith) (not_lt.1 hcon)
  have hWx : x' < W s := hx'.2.trans hx.2
  rcases eq_or_lt_of_le hX.2 with hX0 | hX0
  · obtain ⟨y, hy, hyF, hyz⟩ := side_target h hW hS hxm' hWm hWx (α := -4 * π - e.U (κ s))
      (β := -2 * π - e.U (κ s)) (by linarith [Real.pi_pos]) (by rw [hX0] at h2; linarith)
      (by rw [hS.tip]; linarith [Real.pi_pos])
    have hym : y ∈ Ioo (X.edge .left s) (X.edge .right s) := ⟨hxm'.1.trans hy.1, hy.2.trans hWm.2⟩
    obtain ⟨hv, hne⟩ := side_val h hW hS hym hyF
    have hv' := vis_shift hv (-2)
    obtain ⟨c, -, -, hc⟩ := bank_upper h.fine hv' (by
      push_cast; rw [hX0]; exact ⟨by linarith [hyz.1], by linarith [hyz.2]⟩)
    refine hne c 1 (by decide) ?_
    rw [psi_shift] at hc
    simp only [deck, fullTurn] at hc; push_cast at hc ⊢
    linear_combination hc
  · obtain ⟨y, hy, hyF, hyz⟩ := side_target h hW hS hxm' hWm hWx (α := -2 * π - e.U (κ s))
      (β := -e.X (κ s) - e.U (κ s)) (by linarith [Real.pi_pos]) (by linarith)
      (by rw [hS.tip]; linarith [Real.pi_pos])
    have hym : y ∈ Ioo (X.edge .left s) (X.edge .right s) := ⟨hxm'.1.trans hy.1, hy.2.trans hWm.2⟩
    obtain ⟨hv, hne⟩ := side_val h hW hS hym hyF
    have hv' := vis_shift hv (-1)
    obtain ⟨c, -, -, hc⟩ := bank_lower h.fine hv' (by
      push_cast; exact ⟨by linarith [hyz.1], by linarith [hyz.2]⟩)
    refine hne c 1 (by decide) ?_
    rw [psi_shift] at hc
    simp only [deck, fullTurn] at hc; push_cast at hc ⊢
    linear_combination hc

end

end IGBlueprint.Lib.N29_8Fin
