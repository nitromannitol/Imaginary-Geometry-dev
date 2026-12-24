import IGBlueprint.Lib.N11_4SqkMob
import IGBlueprint.Lib.N11_4SqgDefs

/-! # Node 11.4, the middle of a walk, `RoomStep`: the corners in the new coordinates

`quad_change`: with `x ↦ A / (y - x) + B`, `y` beyond the last corner, a chart with four corners is again one with four corners. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N11_4Sqk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sqg

variable {N C : Set Sph} {a b : Curve} {f₀ f₁ : SphereMap} {p₁ q₁ q₂ p₂ y A B : ℝ}

/-- The corner `x` in the new coordinates. -/
def nw (y A B x : ℝ) : ℝ := A / (y - x) + B

theorem nw_lt (hA : 0 < A) {x x' : ℝ} (h : x < x') (hx' : x' < y) : nw y A B x < nw y A B x' :=
  add_lt_add_left (div_lt_div_of_pos_left hA (by linarith) (by linarith)) _

theorem gt_nw (hA : 0 < A) {x : ℝ} (hx : x < y) : B < nw y A B x := by
  have := div_pos hA (sub_pos.2 hx); unfold nw; linarith

/-- The old coordinate. -/
def od (y A B u : ℝ) : ℝ := y - A / (u - B)

theorem od_lt (hA : 0 < A) {u u' : ℝ} (hu : B < u) (h : u < u') : od y A B u < od y A B u' :=
  sub_lt_sub_left (div_lt_div_of_pos_left hA (by linarith) (by linarith)) _

theorem od_nw (hA : 0 < A) {x : ℝ} (_hx : x < y) : od y A B (nw y A B x) = x := by
  unfold od nw
  rw [add_sub_cancel_right, div_div_cancel₀ hA.ne', sub_sub_cancel]

theorem od_gt (hA : 0 < A) {x u : ℝ} (hx : x < y) (h : nw y A B x < u) : x < od y A B u := by
  have := od_lt (y := y) hA (gt_nw hA hx) h; rwa [od_nw hA hx] at this

theorem od_ge (hA : 0 < A) {x u : ℝ} (hx : x < y) (h : nw y A B x ≤ u) : x ≤ od y A B u := by
  rcases h.eq_or_lt with h | h
  · rw [← h, od_nw hA hx]
  · exact (od_gt hA hx h).le

theorem lt_od (hA : 0 < A) {x u : ℝ} (hx : x < y) (hu : B < u) (h : u < nw y A B x) : od y A B u < x := by
  have := od_lt (y := y) hA hu h; rwa [od_nw hA hx] at this

theorem le_od (hA : 0 < A) {x u : ℝ} (hx : x < y) (hu : B < u) (h : u ≤ nw y A B x) : od y A B u ≤ x := by
  rcases h.eq_or_lt with h | h
  · rw [h, od_nw hA hx]
  · exact (lt_od hA hx hu h).le

/-- **The corners in the new coordinates.** -/
theorem quad_change (hA : 0 < A) (hy : p₂ < y) (he : EqOn f₁ (f₀ ∘ mb y A B) (closure half)) (Q : Quad N C a b f₀ p₁ q₁ q₂ p₂) :
    Quad N C a b f₁ (nw y A B p₁) (nw y A B q₁) (nw y A B q₂) (nw y A B p₂) := by
  have l1 := Q.lt₁
  have l2 := Q.le
  have l3 := Q.lt₂
  have h1 : p₁ < y := by linarith
  have h2 : q₁ < y := by linarith
  have h3 : q₂ < y := by linarith
  have ev : ∀ u : ℝ, u ≠ B → f₁ (realPt u) = f₀ (realPt (od y A B u)) := fun u hu => by
    rw [he (N7_3Fin.realPt_mem u)]
    show f₀ (mb y A B (realPt u)) = _
    rw [mb_real hu]; rfl
  have eB : f₁ (realPt B) = f₀ pole := (he (N7_3Fin.realPt_mem B)).trans (congrArg f₀ mb_B)
  have evo : ∀ {x : ℝ} {u : ℝ}, x < y → nw y A B x < u → f₁ (realPt u) = f₀ (realPt (od y A B u)) := fun hx hu =>
    ev _ ((gt_nw hA hx).trans hu).ne'
  refine ⟨nw_lt hA l1 h2, ?_, nw_lt hA l3 hy, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rcases l2.eq_or_lt with h | h
    · rw [h]
    · exact (nw_lt hA h h3).le
  · have hB : B < r := (gt_nw hA h2).trans_le hr.1
    rw [ev r hB.ne']
    exact Q.inner _ ⟨od_ge hA h2 hr.1, le_od hA h3 hB hr.2⟩
  · rcases lt_trichotomy r B with h | h | h
    · rw [ev r h.ne]
      refine Q.outer _ (Or.inr ?_)
      have : A / (r - B) < 0 := div_neg_of_pos_of_neg hA (by linarith)
      unfold od; linarith
    · rw [h, eB]; exact Q.far
    · rw [ev r h.ne']
      exact Q.outer _ (hr.imp (fun h' => le_od hA h1 h h') fun h' => od_ge hA hy h')
  · rw [he N17_2Chart.pole_mem]
    show f₀ (mb y A B pole) ∈ _
    rw [mb_pole]; exact Q.outer y (Or.inr hy.le)
  · obtain ⟨s₀, s₁, hs, α, m1, m2, m3⟩ := Q.left
    have hm : MapsTo (od y A B) (Ioo (nw y A B p₁) (nw y A B q₁)) (Ioo p₁ q₁) := fun r hr =>
      ⟨od_gt hA h1 hr.1, lt_od hA h2 ((gt_nw hA h1).trans hr.1) hr.2⟩
    refine ⟨s₀, s₁, hs, α ∘ od y A B, fun r hr r' hr' h => m1 (hm hr) (hm hr') (od_lt hA ((gt_nw hA h1).trans hr.1) h), m2.comp hm, fun r hr => ?_⟩
    rw [evo h1 hr.1]; exact m3 _ (hm hr)
  · obtain ⟨s₀, s₁, hs, α, m1, m2, m3⟩ := Q.right
    have hm : MapsTo (od y A B) (Ioo (nw y A B q₂) (nw y A B p₂)) (Ioo q₂ p₂) := fun r hr =>
      ⟨od_gt hA h3 hr.1, lt_od hA hy ((gt_nw hA h3).trans hr.1) hr.2⟩
    refine ⟨s₀, s₁, hs, α ∘ od y A B, fun r hr r' hr' h => m1 (hm hr) (hm hr') (od_lt hA ((gt_nw hA h3).trans hr.1) h), m2.comp hm, fun r hr => ?_⟩
    rw [evo h3 hr.1]; exact m3 _ (hm hr)

end IGBlueprint.Lib.N11_4Sqk
