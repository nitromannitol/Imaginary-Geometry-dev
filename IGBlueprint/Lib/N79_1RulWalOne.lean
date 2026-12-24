import IGBlueprint.Lib.N79_1RulWalFla
import IGBlueprint.Lib.N79_1RulWalChr

/-!
# `WallStep` (step 1b of 79.1): one side of one disk

`Half2`: all data of one side. `Half2.nearest`: the joint is the place `nearest` in the first disk. `Half2.places`: the three kinds of places.
`Set2.contact`: if the second line is held, a common point of the new lines is their beginning or it is behind both joints.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_2 N29_5Fin N79_1RulHld
open IGBlueprint.Lib.N79_1Rul (rail baseRange RailAt BaseAt EdgeAt IsFirst nearest)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

theorem Set2.contact {l l' : ℝ → ℂ} {φ φ' : ℝ → ℝ} {e e' s₀ s₀' h₀ Y Y' : ℝ} (X : Set2 I A false l l' φ φ' e e' s₀ s₀' h₀ Y Y')
    {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : dev l s₀ h₀ a = dev l' s₀' h₀ b) : (a = 0 ∧ b = 0) ∨ (1 < a ∧ 1 < b) := by
  have Q := X.P.X
  have hl := Q.lt
  have hl' := Q.lt'
  rcases le_or_gt a 1 with h1 | h1 <;> rcases le_or_gt b 1 with h2 | h2
  · left
    rw [dev_mid a0 h1, dev_mid b0 h2] at h
    have h3 := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero] at h3
    have h4 : 0 ≤ a * (h₀ - (l s₀).im) := mul_nonneg a0 (by linarith)
    have h5 : 0 ≤ b * ((l' s₀').im - h₀) := mul_nonneg b0 (by linarith)
    have h6 : a * (h₀ - (l s₀).im) = 0 := by linarith
    have h7 : b * ((l' s₀').im - h₀) = 0 := by linarith
    exact ⟨(mul_eq_zero.1 h6).resolve_right (by linarith), (mul_eq_zero.1 h7).resolve_right (by linarith)⟩
  · exfalso
    have h3 := mid_uIcc (H := h₀) (h := (l s₀).im) a0 h1
    rw [uIcc_of_le hl.le] at h3
    rw [dev_mid a0 h1, dev_right Q.D'.re0 h2.le] at h
    exact X.miss rfl _ (by rw [← h]; simp) (by rw [← h]; simpa using h3)
  · exfalso
    have h3 := mid_uIcc (H := h₀) (h := (l' s₀').im) b0 h2
    rw [uIcc_of_ge hl'.le] at h3
    rw [dev_mid b0 h2, dev_right Q.D.re0 h1.le] at h
    exact X.miss' rfl _ (by rw [h]; simp) (by rw [h]; simpa using h3)
  · exact Or.inr ⟨h1, h2⟩

/-- One side of a disk. -/
structure Half2 (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (e : Side) (l G : ℝ → ℂ)
    (φ ρ : ℝ → ℝ) (c s₀ h₀ T₁ Y h a a' : ℝ) : Prop where
  B : Bank l (rail I A second e) G φ c s₀ h₀ T₁ I.modulus Y h
  L : Flank e f G a a' T ρ
  a0 : 0 ≤ a
  a1 : a' ≤ T₁
  oH : e.select (h₀ < (l s₀).im) ((l s₀).im < h₀)
  oY : e.select (h ≤ Y) (Y ≤ h)
  base : ∀ y, e.select (y ∈ Ioo h₀ (l s₀).im) (y ∈ Ioo (l s₀).im h₀) → y ∈ baseRange I second e
  enter : D.enter = pt (G a)
  height : second = false → h₀ = I.driver
  near : second = false → I.nearestBase A e = (l s₀).im
  first : second = false → a = 0 ∧ 1 < a' ∨ 1 < a

namespace Half2
variable {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {e : Side} {l G : ℝ → ℂ} {φ ρ : ℝ → ℝ} {c s₀ h₀ T₁ Y h a a' : ℝ} {l₁ l₂ : ℝ → ℂ}
variable (S : Half2 I A second D f T e l G φ ρ c s₀ h₀ T₁ Y h a a') (P : Plane I D f l₁ l₂)

include S in
theorem first_iff : IsFirst I second D ↔ second = false ∧ a = 0 := by
  unfold IsFirst
  refine and_congr_right fun hs => ?_
  have h0 : I.start false = pt (G 0) := by
    rw [S.B.mid le_rfl zero_le_one, S.height hs]; show pt ((I.driver : ℂ) * Complex.I) = _; simp
  rw [h0, S.enter]
  exact ⟨fun h => S.B.X.proper.inj (pt_emb.injective h), fun h => by rw [h]⟩

include S P in
/-- In the first disk the joint is the place of the nearest contact. -/
theorem nearest (hD : D.marked) (h1 : IsFirst I second D) : ∃ x ∈ e.ray, ρ |x| = 1 ∧ N79_1Rul.nearest I A D e = |x| := by
  obtain ⟨hs, ha⟩ := S.first_iff.1 h1
  have h2 : 1 < a' := by
    rcases S.first hs with h | h
    · exact h.2
    · linarith
  obtain ⟨x, hx, hx1⟩ := S.L.surj (t := 1) ⟨by rw [ha]; exact one_pos, h2⟩
  refine ⟨x, hx, hx1, ?_⟩
  have h3 : D.chart (realPt x) = pt (I.nearestBase A e * Complex.I) := by
    show D.chart (pt (x : ℂ)) = _
    rw [P.val _ (real_cl x), ← S.L.eq hx, hx1, S.B.mid zero_le_one le_rfl, S.near hs]; congr 2; push_cast; ring
  have h4 : InverseOn D.chart (closure half) (pt (I.nearestBase A e * Complex.I)) = realPt x := by
    have h5 := Classical.epsilon_spec (p := fun u => u ∈ closure half ∧ D.chart u = pt (I.nearestBase A e * Complex.I))
      ⟨realPt x, N9_8.realPt_mem_closure_half x, h3⟩
    exact N79_1Rul.chart_inj hD h5.1 (N9_8.realPt_mem_closure_half x) (h5.2.trans h3.symm)
  unfold N79_1Rul.nearest
  rw [h4]
  show e.sign * ((x : ℂ)).re = _
  rw [Complex.ofReal_re]
  have h6 := (ray_abs hx).1
  have h7 : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  calc e.sign * x = e.sign * (e.sign * |x|) := by rw [h6]
    _ = |x| := by rw [← mul_assoc, h7, one_mul]

include S P

omit S in
theorem edge_iff {x : ℝ} : D.chart (realPt x) ∈ I.oneEdge ↔ (f (x : ℂ)).re = I.modulus := by
  show D.chart (pt (x : ℂ)) ∈ I.oneEdge ↔ _
  rw [P.val _ (real_cl x)]
  exact pt_emb.injective.mem_set_image

variable (hT : PairLift (closure H) f T) {α : ℂ → ℝ}
  (hα : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (α z)))
include hT hα

theorem edge {x : ℝ} (hx : x ∈ e.ray) (h1 : 2 - s₀ < ρ |x|) :
    (∃ y, EdgeAt I D x y) ∧ Tendsto α (𝓝[H] (x : ℂ)) (𝓝 (e.select (-(3*π/2)) (π/2))) := by
  obtain ⟨h2, h3, h4⟩ := edge_at S.B S.L P.diff P.cont (P.inj.mono subset_closure) hT hα P.strip S.a1 S.oY hx h1
  refine ⟨⟨(f (x : ℂ)).im, ?_, h3.mono fun y hy => (edge_iff P).2 hy⟩, h4⟩
  show D.chart (pt (x : ℂ)) = _
  rw [P.val _ (real_cl x)]
  exact congrArg pt (Complex.ext (by simpa using h2) (by simp))

theorem dense {x : ℝ} (hx : x ∈ e.ray) (h1 : D.chart (realPt x) ∈ I.oneEdge) : x ∈ closure {t ∈ e.ray | ∃ y, EdgeAt I D t y} := by
  refine closure_mono ?_ (edge_dense S.B S.L hx ((edge_iff P).1 h1))
  exact fun y hy => ⟨hy.1, (S.edge P hT hα hy.1 hy.2).1⟩

/-- **The three kinds of places.** -/
theorem places (hD : D.marked) {x : ℝ} (hx : x ∈ e.ray) (n1 : ρ |x| ≠ 1) (n2 : ρ |x| ≠ 2 - s₀) :
    (RailAt I A second D e x ∧ (IsFirst I second D → N79_1Rul.nearest I A D e < |x|)) ∨
    (∃ y ∈ baseRange I second e, BaseAt I D x y ∧ Tendsto α (𝓝[H] (x : ℂ)) (𝓝 (-(π/2))) ∧
      (second = false → IsFirst I second D ∧ |x| < N79_1Rul.nearest I A D e)) ∨
    ∃ y, EdgeAt I D x y ∧ Tendsto α (𝓝[H] (x : ℂ)) (𝓝 (e.select (-(3*π/2)) (π/2))) ∧
      (IsFirst I second D → N79_1Rul.nearest I A D e < |x|) := by
  have hs1 := S.B.s1
  have after : 1 < ρ |x| → IsFirst I second D → N79_1Rul.nearest I A D e < |x| := fun h1 hF => by
    obtain ⟨x₁, -, h3, h4⟩ := S.nearest P hD hF
    rw [h4]; exact S.L.abs_lt (by rw [h3]; exact h1)
  rcases lt_or_gt_of_ne n1 with h1 | h1
  · right; left
    obtain ⟨h2, h3, h4⟩ := base_at S.B S.L P.diff P.cont (P.inj.mono subset_closure) hT hα P.strip S.a0 S.oH hx h1
    have h0 := S.a0.trans_lt (S.L.gt hx)
    refine ⟨h₀ + ρ |x| * ((l s₀).im - h₀), S.base _ ?_, ⟨?_, h3.mono fun y hy => ?_⟩, h4, fun hs => ?_⟩
    · have oH := S.oH
      cases e
      · have oH : h₀ < (l s₀).im := oH
        exact ⟨by nlinarith, by nlinarith⟩
      · have oH : (l s₀).im < h₀ := oH
        exact ⟨by nlinarith, by nlinarith⟩
    · show D.chart (pt (x : ℂ)) = _
      rw [P.val _ (real_cl x), h2]
    · show D.chart (pt (y : ℂ)) ∈ _
      rw [P.val _ (real_cl y)]; exact ⟨_, hy, rfl⟩
    · have ha : a = 0 := by
        rcases S.first hs with h | h
        · exact h.1
        · linarith [S.L.gt hx]
      have hF := S.first_iff.2 ⟨hs, ha⟩
      obtain ⟨x₁, -, h5, h6⟩ := S.nearest P hD hF
      exact ⟨hF, by rw [h6]; exact S.L.abs_lt (by rw [h5]; exact h1)⟩
  rcases lt_or_gt_of_ne n2 with h2 | h2
  · left
    refine ⟨?_, after h1⟩
    filter_upwards [rail_at S.B S.L hx h1 h2] with y hy
    refine ⟨fun h => hy.1.ne ((edge_iff P).1 h), ?_⟩
    obtain ⟨s, hs, h3⟩ := hy.2
    exact ⟨s, hs, (P.val _ (real_cl y)).trans (congrArg pt h3)⟩
  · right; right
    obtain ⟨⟨y, h3⟩, h4⟩ := S.edge P hT hα hx h2
    exact ⟨y, h3, h4, after h1⟩

omit P hT hα in
theorem finite (t : ℝ) : {x ∈ e.ray | ρ |x| = t}.Finite := by
  refine Set.Subsingleton.finite fun x hx y hy => ?_
  have h1 : |x| = |y| := S.L.run.mono.injOn (abs_nonneg x) (abs_nonneg y) (hx.2.trans hy.2.symm)
  rw [← (ray_abs hx.1).1, h1, (ray_abs hy.1).1]

end Half2

end IGBlueprint.Lib.N79_1RulWal
