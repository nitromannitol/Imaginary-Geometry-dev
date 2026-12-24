import IGBlueprint.Lib.N14_1FinTrcRomSlt
import IGBlueprint.Lib.N14_1FinTrcSrgTim
import IGBlueprint.Lib.N10_7FinWts

/-!
# Node 14.1, room at a tip: the far part

`q` is a point far below the slit. A path `γ` leads from `q` to the ray, a path `δ` from `q` towards `X`.

* `real_wall`, `real_cut`: these paths end on the two sides of the chart.
* `near_wall`, `near_cut`: the ends are not much farther from the origin of the chart than the image of `q`.
* `ang_wall`, `ang_cut`: the image of `q` is not close to the real line.
* **`outer`**: the parts of the region above some level are closer to the origin of the chart than the image of `q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [-instance] curveTopology

variable {Φ : SphereMap} {j σ : Side} {X S : Set Sph} {τ : Sph} {u : ℂ → ℝ} {E : ℝ}

theorem opp_neg {x : ℝ} : x ∈ j.opp.ray ↔ j.sign * x < 0 := by
  show 0 < j.opp.sign * x ↔ _
  cases j <;> simp only [Side.sign, Side.opp] <;> constructor <;> intro h <;> linarith

theorem abs_ray {x : ℝ} (h : x ∈ j.ray) : j.sign * x = |x| := by
  have h' : 0 < j.sign * x := h
  cases j <;> simp only [Side.sign] at h' ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem Slt.real_wall (h : Slt Φ j σ X S τ) (hτ : τ ∈ S) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) (h0 : Φ p ≠ pt 0) (hS : Φ p ∉ S)
    (hX : Φ p ∉ X) : ∃ x ∈ j.ray, p = realPt x := by
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact absurd h1 hn
  · exact absurd h.top h0
  · refine ⟨x, ?_, rfl⟩
    rcases lt_trichotomy (j.sign * x) 0 with h1 | h1 | h1
    · exact ((h.wall x (opp_neg.2 h1)).elim hS hX).elim
    · have : x = 0 := by cases j <;> simp only [Side.sign] at h1 <;> linarith
      subst this; exact absurd (by rw [show realPt 0 = pt 0 by simp [realPt], h.zero]; exact hτ) hS
    · exact h1

theorem Slt.real_cut (h : Slt Φ j σ X S τ) (hτ : τ ∈ S) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) (h0 : Φ p ≠ pt 0) (hS : Φ p ∉ S)
    (hX : Φ p ∉ σ.physicalRay) : ∃ x ∈ j.opp.ray, p = realPt x := by
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact absurd h1 hn
  · exact absurd h.top h0
  · refine ⟨x, ?_, rfl⟩
    rcases lt_trichotomy (j.sign * x) 0 with h1 | h1 | h1
    · exact opp_neg.2 h1
    · have : x = 0 := by cases j <;> simp only [Side.sign] at h1 <;> linarith
      subst this; exact absurd (by rw [show realPt 0 = pt 0 by simp [realPt], h.zero]; exact hτ) hS
    · exact ((h.free x h1).elim hS hX).elim

/-- The end of the path is not much farther than its start. -/
theorem near_end (hΦ : Zp Φ) (hu : Tfn u E) {i : Side} {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) (h1 : ∀ p ∈ K, ext u (Φ p) = 1)
    (h0 : ∀ x ∈ i.opp.ray, ext u (Φ (realPt x)) = 0) {z : ℂ} (hz : pt z ∈ K) (hz0 : z ≠ 0) {x : ℝ} (hx : realPt x ∈ K) :
    |x| ≤ Real.exp (2 * π * E) * ‖z‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hE := hu.nonneg
  have he : 1 ≤ Real.exp (2 * π * E) := Real.one_le_exp (by have := Real.pi_pos; positivity)
  by_contra hn
  rw [not_le] at hn
  have hlt : ‖z‖ < |x| := lt_of_le_of_lt (by nlinarith) hn
  have h2 := ratio hΦ hu (c := 0) (r₁ := ‖z‖) (r₂ := |x|) (c₀ := 1) (c₁ := 0) (by simp) hz' hlt (by norm_num) (fun r hr => by
      obtain ⟨w, a, b, c⟩ := hit (c := 0) hK hKc hz (r := r) (by simpa using hr.1) (.inr ⟨x, hx, by simpa using hr.2⟩)
      exact ⟨w, h1 _ a, b, c⟩) (fun r hr => by
      have hr0 : 0 < r := hz'.trans hr.1
      refine ⟨((i.opp.sign * r : ℝ) : ℂ), h0 _ ?_, by simp, ?_⟩
      · show 0 < i.opp.sign * (i.opp.sign * r)
        cases i <;> simp only [Side.sign, Side.opp] <;> linarith
      · rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
        cases i <;> simp [Side.sign, Side.opp])
  have h3 : Real.exp (2 * π * E) < |x| / ‖z‖ := (lt_div_iff₀ hz').2 hn
  have h4 := (Real.lt_log_iff_exp_lt (div_pos (hz'.trans hlt) hz')).2 h3
  linarith

/-- **The far part.** `O` is what lies beyond the end of the path to the ray. -/
theorem Slt.outer (h : Slt Φ j σ X S τ) (hu : Tfn u E) (hE : E ≤ 1 / 100) {b : ℝ} (hl : ∀ p, low b p → ext u p = 1)
    {I : Set Sph} (hI : IsPreconnected I) (hIc : I ⊆ closure half) (hI0 : pt 0 ∈ I) (hIu : ∀ p ∈ I, ext u (Φ p) = 0)
    {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) (hKu : ∀ p ∈ K, low b (Φ p)) {x : ℝ} (hx : x ∈ j.ray) (hxK : realPt x ∈ K)
    (hxS : Φ (realPt x) ∉ S) : (∀ v z : ℂ, pt v ∈ I → pt z ∈ K → ‖v‖ < ‖z‖) ∧ ∀ (v : ℂ) (x' : ℝ), pt v ∈ I → j.sign * x ≤ j.sign * x' → ‖v‖ < |x'| := by
  set R : Set ℝ := {x' | j.sign * x ≤ j.sign * x'}
  have hR : IsPreconnected R := by
    refine Convex.isPreconnected (convex_iff_forall_pos.2 fun a ha b hb s t hs ht hst => ?_)
    show j.sign * x ≤ j.sign * (s * a + t * b)
    have ha' : j.sign * x ≤ j.sign * a := ha
    have hb' : j.sign * x ≤ j.sign * b := hb
    have e1 : s * (j.sign * x) + t * (j.sign * x) = j.sign * x := by rw [← add_mul, hst, one_mul]
    have e2 : j.sign * (s * a + t * b) = s * (j.sign * a) + t * (j.sign * b) := by ring
    linarith [mul_le_mul_of_nonneg_left ha' hs.le, mul_le_mul_of_nonneg_left hb' ht.le]
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hpole : pole ∈ closure (realPt '' R) := by
    have hT := N10_7Fin.far_pole j
    refine mem_closure_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop (j.sign * x)] with n hn
    refine ⟨_, ?_, rfl⟩
    show _ ≤ j.sign * (j.sign * n)
    cases j <;> simp only [Side.sign] at hn ⊢ <;> linarith
  have hO1 : IsPreconnected (insert pole (realPt '' R)) :=
    (hR.image _ hc.continuousOn).subset_closure (subset_insert _ _) (insert_subset hpole subset_closure)
  have hO : IsPreconnected (K ∪ insert pole (realPt '' R)) := hK.union _ hxK (.inr ⟨x, le_refl (j.sign * x), rfl⟩) hO1
  have hOc : K ∪ insert pole (realPt '' R) ⊆ closure half := by
    refine union_subset hKc (insert_subset N1_1.pole_mem_closure_half ?_)
    rintro _ ⟨y, -, rfl⟩; exact real_closed y
  have hOu : ∀ p ∈ K ∪ insert pole (realPt '' R), ext u (Φ p) = 1 := by
    rintro p (hp | rfl | ⟨y, hy, rfl⟩)
    · exact hl _ (hKu p hp)
    · rw [h.top]; exact hl _ (.inl rfl)
    · exact hl _ (h.far x hx hxS y hy b (hKu _ hxK))
  have key : ∀ v z : ℂ, pt v ∈ I → pt z ∈ K ∪ insert pole (realPt '' R) → ‖v‖ < ‖z‖ := fun v z hv hz =>
    order h.zp hu hE (c₀ := 0) (c₁ := 1) (by norm_num) hI hIc hI0 hIu hO hOc (.inr (.inl rfl)) hOu hv hz
  refine ⟨fun v z hv hz => key v z hv (.inl hz), fun v x' hv hx' => ?_⟩
  have := key v (x' : ℂ) hv (.inr (.inr ⟨x', hx', rfl⟩))
  simpa using this

end IGBlueprint.Lib.N14_1FinTrcRom
