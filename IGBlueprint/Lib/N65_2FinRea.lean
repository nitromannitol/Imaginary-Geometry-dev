import IGBlueprint.Lib.N65_2FinArc

/-!
# Node 65.2: real points of the cover

`real_turn`: over one turn `(0, 2π)` of the logarithmic coordinate the real line is passed once, from the left to the right. `sheet_of`: a path in the
disc from `cis θ₀` to a point of the circle; the point `cis (θ₀ + ρ)` is still accessible from `0`. Then the turn of the path is the angle `η` of its end point
in `(0, 2π)` if `η < ρ`, and `η - 2π` if `ρ < η`. `stem_closure`: a connected set in the closed disc off a compact set `A`, with a point in the
component of `0` in the disc without `A`, is in the closure of this component.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (kap kap_pos mob ne_zero_of_H)
open IGBlueprint.Lib.N57_2Fin (wp wp_up wp_ne)
open IGBlueprint.Lib.N49_3Fin (exists_cis)

/-- The real point over the logarithmic coordinate `η`. -/
def zz (u : ℂ) (η : ℝ) : ℝ := (-u⁻¹).re + kap u / 2 * Real.tan ((η - π) / 2)

theorem half_mem {η : ℝ} (h : η ∈ Ioo 0 (2 * π)) : (η - π) / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [h.1], by linarith [h.2]⟩

theorem zz_mono {u : ℂ} (hu : u ∈ H) : StrictMonoOn (zz u) (Ioo 0 (2 * π)) := fun a ha b hb hab => by
  have h1 := Real.strictMonoOn_tan (half_mem ha) (half_mem hb) (show (a - π) / 2 < (b - π) / 2 by linarith)
  have h2 := kap_pos hu
  unfold zz; nlinarith

theorem zz_surj {u : ℂ} (hu : u ∈ H) (z : ℝ) : ∃ η ∈ Ioo 0 (2 * π), zz u η = z := by
  have h2 := kap_pos hu
  set y := (z - (-u⁻¹).re) * 2 / kap u with hy
  refine ⟨2 * Real.arctan y + π, ⟨by linarith [Real.neg_pi_div_two_lt_arctan y], by linarith [Real.arctan_lt_pi_div_two y]⟩, ?_⟩
  unfold zz
  rw [show (2 * Real.arctan y + π - π) / 2 = Real.arctan y by ring, Real.tan_arctan, hy]
  field_simp; ring

theorem real_turn {u : ℂ} (hu : u ∈ H) {η : ℝ} (h : η ∈ Ioo 0 (2 * π)) : coverOut u (wp η) = realPt (zz u η) := by
  have hu0 := ne_zero_of_H hu
  set φ := (η - π) / 2 with hφ
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (half_mem h)
  have hc' : (Real.cos φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hex : N59_2Fin.ex (wp η) = -(Complex.exp (φ * Complex.I) * Complex.exp (φ * Complex.I)) := by
    rw [wp_up, N62_7Fin.ex_up, ← Complex.exp_add, show Complex.I * (η : ℂ) = (φ * Complex.I + φ * Complex.I) + π * Complex.I by
      rw [hφ]; push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have he : Complex.exp (φ * Complex.I) = Real.cos φ + Real.sin φ * Complex.I := by rw [Complex.exp_mul_I]; push_cast; rfl
  set e := Complex.exp (φ * Complex.I) with hedef
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hsq : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq φ
  have h1 : 1 - -(e * e) = 2 * Real.cos φ * e := by rw [he]; linear_combination hsq * (-1) + (Real.sin φ : ℂ) ^ 2 * Complex.I_sq
  have hne : N59_2Fin.ex (wp η) ≠ 1 := fun h' => by
    have h2 : 1 - -(e * e) = 0 := by rw [← hex, h']; ring
    rw [h1] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc') he0 h2
  rw [N59_2Fin.coverOut_of_ne hu (wp_ne _) hne, hex]
  unfold realPt
  congr 1
  unfold mob
  rw [h1]
  have h3 : -(e * e) / (2 * Real.cos φ * e) = -(1 + Real.tan φ * Complex.I) / 2 := by
    have h4 : (Real.tan φ : ℂ) * Real.cos φ = Real.sin φ := by
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, div_mul_cancel₀ _ hc']
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hc') he0) two_ne_zero]
    linear_combination (-2 * e) * he + (2 * e * Complex.I) * h4
  rw [h3]
  have him : (-u⁻¹).im = kap u / 2 := by
    unfold kap; rw [Complex.neg_im, Complex.inv_im]; ring
  have hsplit : -u⁻¹ = ((-u⁻¹).re : ℂ) + (kap u / 2 : ℝ) * Complex.I := by rw [← him]; exact (Complex.re_add_im _).symm
  have hz : (zz u η : ℂ) = ((-u⁻¹).re : ℂ) + (kap u / 2 : ℝ) * (Real.tan φ : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]; rfl
  rw [hz]
  conv_lhs => rw [hsplit]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination (-(kap u : ℂ) / 2 * Real.tan φ) * Complex.I_sq

/-- **The sheet of the end point of a path**, read from an accessible point. -/
theorem sheet_of {P : ℝ → ℂ} {a b θ₀ ρ η : ℝ} {U : Set ℂ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (him : ∀ t ∈ Icc a b, 0 ≤ (P t).im)
    (hU : IsPreconnected U) (hUA : U ⊆ D \ (fun t => Complex.exp (Complex.I * P t)) '' Icc a b) (h0 : (0 : ℂ) ∈ U)
    (hx : cis (θ₀ + ρ) ∉ (fun t => Complex.exp (Complex.I * P t)) '' Icc a b) (hxU : cis (θ₀ + ρ) ∈ closure U) (hρ : ρ ∈ Ioo 0 (2 * π))
    (hη : η ∈ Ioo 0 (2 * π)) (e : Complex.exp (Complex.I * P a) = cis θ₀) (e' : Complex.exp (Complex.I * P b) = cis (θ₀ + η)) :
    η ≠ ρ ∧ P b - P a = ((if η < ρ then η else η - 2 * π : ℝ) : ℂ) := by
  have hne : η ≠ ρ := fun h => hx ⟨b, ⟨hab, le_rfl⟩, by rw [← h]; exact e'⟩
  refine ⟨hne, ?_⟩
  have hc : cis (θ₀ + ρ - 2 * π) = cis (θ₀ + ρ) := by
    have := N61_2Fin.cis_two_pi (θ₀ + ρ - 2 * π); rw [← this]; unfold fullTurn; rw [sub_add_cancel]
  have hc' : cis (θ₀ + (η - 2 * π)) = cis (θ₀ + η) := by
    have := N61_2Fin.cis_two_pi (θ₀ + (η - 2 * π)); rw [← this]; unfold fullTurn; congr 1; ring
  rw [← hc] at hx hxU
  have hpi := Real.two_pi_pos
  split_ifs with h
  · rw [arc_value hab hP him hU hUA h0 hx hxU (θ := θ₀) (θ' := θ₀ + η) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      ⟨by linarith [hρ.2, hη.1], by linarith⟩ e e']
    push_cast; ring
  · have h2 : ρ < η := lt_of_le_of_ne (not_lt.1 h) hne.symm
    rw [arc_value hab hP him hU hUA h0 hx hxU (θ := θ₀) (θ' := θ₀ + (η - 2 * π)) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      ⟨by linarith, by linarith [hη.2, hρ.1]⟩ e (e'.trans hc'.symm)]
    push_cast; ring

theorem stem_closure {A S : Set ℂ} (hA : IsClosed A) (hS : IsPreconnected S) (hn : ∀ z ∈ S, ‖z‖ ≤ 1) (hd : Disjoint S A) {p : ℂ} (hp : p ∈ S)
    (hpU : p ∈ connectedComponentIn (D \ A) 0) : S ⊆ closure (connectedComponentIn (D \ A) 0) := by
  set U := connectedComponentIn (D \ A) 0 with hU
  -- the points of `S` in the closure form an open part of `S`
  have key : ∀ z ∈ S, z ∈ closure U → ∃ ρ > 0, S ∩ ball z ρ ⊆ closure U := fun z hz hzU => by
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hA.isOpen_compl z (disjoint_left.1 hd hz)
    refine ⟨ρ, hρ, fun y hy => ?_⟩
    obtain ⟨z', hz', hd'⟩ := Metric.mem_closure_iff.1 hzU ρ hρ
    have h1 : z' ∈ D ∩ ball z ρ := ⟨(connectedComponentIn_subset _ _ hz').1, by rw [mem_ball, dist_comm]; exact hd'⟩
    have h2 : D ∩ ball z ρ ⊆ U := by
      have := ((convex_ball (0 : ℂ) 1).inter (convex_ball z ρ)).isPreconnected.subset_connectedComponentIn h1
        (F := D \ A) fun w hw => ⟨hw.1, hb hw.2⟩
      rwa [← connectedComponentIn_eq hz'] at this
    refine closure_mono h2 ?_
    have h3 : y ∈ closure D ∩ ball z ρ := ⟨by rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact hn y hy.1, hy.2⟩
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨h3.2, h3.1⟩
  by_contra hcon
  obtain ⟨z, hz, hzU⟩ := not_subset.1 hcon
  choose! f hf0 hf using key
  have h4 := hS (⋃ y ∈ S ∩ closure U, ball y (f y)) (closure U)ᶜ (isOpen_biUnion fun _ _ => isOpen_ball) isClosed_closure.isOpen_compl
    (fun y hy => by
      by_cases h : y ∈ closure U
      · exact Or.inl (mem_biUnion (show y ∈ S ∩ closure U from ⟨hy, h⟩) (mem_ball_self (hf0 y hy h)))
      · exact Or.inr h) ⟨p, hp, mem_biUnion (show p ∈ S ∩ closure U from ⟨hp, subset_closure hpU⟩) (mem_ball_self (hf0 p hp (subset_closure hpU)))⟩
    ⟨z, hz, hzU⟩
  obtain ⟨w, hw, hw1, hw2⟩ := h4
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hw1
  exact hw2 (hf y hy.1 hy.2 ⟨hw, hwy⟩)

end IGBlueprint.Lib.N65_2Fin
