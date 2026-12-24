import IGBlueprint.Lib.N79_1FedRwfDor
import IGBlueprint.Lib.N5_3FinGap

/-!
# `BranchPart` of `RawFlat` (node 79.1)

`c` is the wall line, `L` a line pasted along `c` on the side `s` without an arc on `c`, and `d` a door at `c`. At a contact in the door `L` leaves `c`, so it is in the open
door and in its pocket `p`. Hence `p` is on the side `s` (`side_eq`), and on the closed pocket the points of `L` are those of the branch (`N5_3Fin.avoid_closed`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedRwb

open IGBlueprint IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwf

/-- Two pockets of a chord with one domain are on one side. -/
theorem side_eq {c : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c) (h : onSphere p.dom = onSphere q.dom) : p.side = q.side := by
  have hb : q.chart (realPt q.side.sign) ∈ q.base := ⟨_, ⟨q.side.sign, by
    show 0 < q.side.sign * q.side.sign; cases q.side <;> norm_num [Side.sign], rfl⟩, rfl⟩
  have h1 := N6_6Region.base_closure hq hb
  rw [← h] at h1
  obtain ⟨y, hy, e⟩ := hq.2.2.2.2.2.1 hb
  rcases N6_6Region.closed_cases hp h1 with h2 | h2 | ⟨t, -, h2⟩
  · rw [← e] at h2
    exact absurd ((N6_6Region.dom_in hp h2).1) (N4_5B.realPt_mem_frontier y).2
  · obtain ⟨x, hx, e'⟩ := hp.2.2.2.2.2.1 h2
    have hxy : x = y := N4_5D.realPt_inj (e'.trans e.symm)
    subst hxy
    have hx : 0 < p.side.sign * x := hx
    have hy : 0 < q.side.sign * x := hy
    cases h3 : p.side <;> cases h4 : q.side <;> rw [h3] at hx <;> rw [h4] at hy <;> simp only [Side.sign] at hx hy <;> first | rfl | (exfalso; linarith)
  · exact absurd (h2 ▸ N9_8.run_mem_trace c t) (disjoint_left.1 hq.2.2.2.2.2.2.1 hb)

/-- A pocket which the pasted line visits is on its side. -/
theorem side_of_visit {c L : Curve} {s : Side} (h : Pasted c L s) {p : Pocket} (hp : p.ofChord c) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hm : L.run t ∈ onSphere p.dom) : p.side = s := by
  have h1 := N6_6Region.dom_in hp hm
  have hn : t ∉ N5_3Fin.contacts s L := fun h2 => by
    rcases N5_3Fin.shore_cases h2.2 with e | ⟨x, -, e⟩
    · obtain ⟨z, -, e'⟩ := h1.1
      exact OnePoint.coe_ne_infty z (e'.trans e)
    · exact (N4_5B.realPt_mem_frontier x).2 (e ▸ h1.1)
  obtain ⟨q, hq, hqs, hv⟩ := N5_3Fin.visit h ht hn
  have h2 : L.run t ∈ closure (onSphere q.dom) := by
    refine (h.2.2.2.1 q hq hqs).2 ?_
    rw [N5_3Fin.between_trace h hq hqs]; exact ⟨t, hv, rfl⟩
  have h3 := N6_6Region.dom_closed hq ⟨h2, h1⟩
  rw [← hqs]
  exact side_eq hp hq (N6_6Region.region_eq (N6_6Region.dom_region hp) (N6_6Region.dom_region hq) (N6_6Region.dom_in hp) (N6_6Region.dom_in hq)
    (N6_6Region.dom_closed hp) (N6_6Region.dom_closed hq) ⟨_, hm, h3⟩)

/-- **`BranchPart`.** -/
theorem branchPart : BranchPart := by
  intro c L s hc hL hA d o ρ hd p hp Φ a hΦ hray hΘ τ hτ hAt
  have hc' : c.Simple ∧ halfChord c := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  obtain ⟨⟨x₁, hx₁, e1⟩, hev⟩ := hAt
  replace e1 : L.run τ = pt (d.Θ x₁) := e1
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have core_low : ∀ ζ ∈ d.core, ζ ∈ d.low := fun ζ h => ⟨h.1, h.2.trans (by linarith)⟩
  have hx₂ : ‖(x₁ : ℂ) + (d.c : ℝ)‖ < d.ε := by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact hx₁
  have x_low : (x₁ : ℂ) ∈ d.low := core_low _ ⟨by simp, hx₂⟩
  -- the chart keeps the closed half-plane
  have Φ_cl : ∀ ζ ∈ d.low, pt (Φ ζ) ∈ closure half := fun ζ hζ => by
    refine N4_5.pt_mem_closure_half ?_
    have hζ1 : 0 ≤ ζ.im := hζ.1
    rcases hζ1.lt_or_eq with h | h
    · exact (hΦ.up ζ hζ.2 h).le
    · have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h2 : ‖ζ + (d.c : ℝ)‖ < 2 * (d.ε : ℝ) := hζ.2
      rw [e, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h2
      rw [e]; exact (hΦ.real _ h2).ge
  -- near `τ` the line is off `c` at some time, and then it is in the pocket
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hs : p.side = s := by
    obtain ⟨t, ht, hn⟩ := hA τ (min 1 (τ + δ)) hτ.1.le (lt_min hτ.2 (by linarith)) (min_le_left _ _)
    have ht1 : t < τ + δ := ht.2.trans_le (min_le_right _ _)
    obtain ⟨ζ, hζ, e⟩ := hball (y := t) (by rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith)
    replace e : pt (d.Θ ζ) = L.run t := e
    have hζ1 : 0 ≤ ζ.im := hζ.1
    have him : 0 < ζ.im := by
      refine lt_of_le_of_ne hζ1 fun h => hn ?_
      have e' : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h2 : ‖ζ + (d.c : ℝ)‖ < 2 * (d.ε : ℝ) := (core_low ζ hζ).2
      rw [e', ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h2
      rw [← e, e']; exact (hd.wall _ h2).2
    refine side_of_visit hL hp ⟨hτ.1.le.trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩ ?_
    rw [← e, ← hΘ ζ (core_low ζ hζ), ← N9_8.image_half hp]
    exact mem_image_of_mem _ (N4_5.pt_mem_half (hΦ.up ζ (core_low ζ hζ).2 him))
  -- on the closed pocket the line is its branch
  have key : ∀ ζ ∈ d.low, pt (d.Θ ζ) ∈ L.trace → pt (Φ ζ) ∈ (p.branch L).trace := fun ζ hζ h => by
    by_contra hn
    exact N5_3Fin.avoid_closed hc' hL hp hs (Φ_cl ζ hζ) hn (by rw [hΘ ζ hζ]; exact h)
  have back : ∀ ζ ∈ d.low, pt (Φ ζ) ∈ (p.branch L).trace → pt (d.Θ ζ) ∈ L.trace := fun ζ hζ h => by
    have h1 : p.chart (pt (Φ ζ)) ∈ p.chart '' (p.branch L).trace := mem_image_of_mem _ h
    rw [N5_3Fin.branch_run hL hp hs, hΘ ζ hζ] at h1
    obtain ⟨u, -, e⟩ := h1
    rw [← e]; exact N9_8.run_mem_trace L u
  refine ⟨hs, x₁, hx₁, e1, ?_, fun O' hO' => ?_⟩
  · obtain ⟨σ, hσ, e⟩ := key _ x_low (by rw [← e1]; exact N9_8.run_mem_trace L τ)
    obtain ⟨-, b0, b1, -⟩ := N6_6Branch.branch_geometry hp hL.2.1 (hL.2.2.2.1 p hp hs)
    refine ⟨σ, ⟨lt_of_le_of_ne hσ.1 fun h => ?_, lt_of_le_of_ne hσ.2 fun h => ?_⟩, e⟩
    · have h1 : pt (0 : ℂ) = pt (Φ x₁) := b0.symm.trans ((congrArg (p.branch L).run h).trans e)
      have h2 : 0 < p.side.opp.sign * (Φ x₁).re := hray x₁ (hx₁.trans (by linarith))
      rw [← OnePoint.coe_injective h1] at h2; simp at h2
    · exact OnePoint.coe_ne_infty (Φ x₁) (e.symm.trans ((congrArg (p.branch L).run h).trans b1))
  · have hW : Φ ⁻¹' O' ∈ 𝓝 (x₁ : ℂ) := by
      refine (hΦ.diff.continuousOn.continuousAt ?_).preimage_mem_nhds hO'
      exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (hx₂.trans (by linarith))
    obtain ⟨O₁, hO₁, h1⟩ := door_near hd hx₁ hW
    -- away from `τ` the line is away from the contact
    have hcl : IsClosed (L.run '' (Icc 0 1 \ ball τ δ)) :=
      ((isCompact_Icc.diff isOpen_ball).image (N17_2Window.continuous_run L)).isClosed
    have hnot : L.run τ ∈ (L.run '' (Icc 0 1 \ ball τ δ))ᶜ := by
      rintro ⟨u, hu, e⟩
      have := hL.2.1 hu.1 ⟨hτ.1.le, hτ.2.le⟩ e
      exact hu.2 (this ▸ mem_ball_self hδ)
    refine ⟨O₁ ∩ (L.run '' (Icc 0 1 \ ball τ δ))ᶜ, inter_mem (e1 ▸ hO₁) (hcl.isOpen_compl.mem_nhds hnot), fun w hw => ⟨?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      have hub : u ∈ ball τ δ := by by_contra h; exact hw.2 ⟨u, ⟨hu, h⟩, rfl⟩
      obtain ⟨ζ, hζ, e⟩ := hball hub
      replace e : pt (d.Θ ζ) = L.run u := e
      refine ⟨ζ, core_low ζ hζ, h1 ζ hζ.1 hζ.2.le (by rw [e]; exact hw.1), key ζ (core_low ζ hζ) ?_, e.symm⟩
      rw [e]; exact ⟨u, hu, rfl⟩
    · rintro ⟨ζ, k1, -, k3, rfl⟩
      exact back ζ k1 k3

end IGBlueprint.Lib.N79_1FedRwb
