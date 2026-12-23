import IGBlueprint.Lib.N50_2FinYDet

/-!
# Node 50.2, step `LowStep`: a typical mark with the same disk

`pick_sim`: a disk of a point `p` with small neighbourhoods is, after a similarity of the plane, a disk of all points close to the image of `p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (closed_contour)
open LastZ (Sm sd)

/-- The similarity of the plane. -/
def smh {a : ℂ} (ha : a ≠ 0) (β : ℂ) : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight β)

theorem comp_img (φ : ℂ ≃ₜ ℂ) {A U : Set ℂ} (h : IsComp A U) : IsComp (φ '' A) (φ '' U) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨φ x, mem_image_of_mem φ hx, φ.image_connectedComponentIn hx⟩

variable {c₁ c₂ : Contour} {a β p : ℂ} {κ τ t : ℝ} {U : Set ℂ} {s : Side}

theorem sd_sim (ha : a ≠ 0) (hκ : 0 < κ) (hc : ∀ t, a * c₂.η t + β = c₁.η (κ * t + τ)) (r : ℝ) (s : Side) :
    smh ha β '' sd c₂ r s = sd c₁ (κ * r + τ) s := by
  let φ : ℝ ≃o ℝ := (OrderIso.mulLeft₀ κ hκ).trans (OrderIso.addRight τ)
  have e : ∀ A : Set ℝ, smh ha β '' (c₂.η '' A) = c₁.η '' (φ '' A) := fun A => by
    rw [image_image, image_image]
    exact image_congr fun x _ => hc x
  have h1 : φ '' Ici r = Ici (κ * r + τ) := φ.image_Ici r
  have h2 : φ '' Iic r = Iic (κ * r + τ) := φ.image_Iic r
  cases s
  · show smh ha β '' (c₂.η '' Ici r)ᶜ = (c₁.η '' Ici _)ᶜ
    rw [image_compl_eq (smh ha β).bijective, e, h1]
  · show smh ha β '' (c₂.η '' Iic r)ᶜ = (c₁.η '' Iic _)ᶜ
    rw [image_compl_eq (smh ha β).bijective, e, h2]

/-- **The disk at all close points.** -/
theorem pick_sim (h₂ : c₂.proper) (ha : a ≠ 0) (hκ : 0 < κ) (hc : ∀ t, a * c₂.η t + β = c₁.η (κ * t + τ)) (h1 : ∀ r, c₂.η r = p → r = t)
    (hp : c₂.η t = p) (h : Sm c₂ t p) (hU : IsComp (sd c₂ t s) U) :
    ∃ ρ > 0, ∀ r, c₁.η r ∈ ball (a * p + β) ρ → IsComp (sd c₁ r s) ((fun z => a * z + β) '' U) := by
  obtain ⟨-, -, -, δ, hδ, h3⟩ := h.near h₂ h1 hp hU
  have h4 : IsClosed (c₂.η '' (ball t δ)ᶜ) := closed_contour h₂ _ isOpen_ball.isClosed_compl
  have h5 : p ∉ c₂.η '' (ball t δ)ᶜ := fun ⟨r, hr, e⟩ => hr (h1 r e ▸ mem_ball_self hδ)
  have h6 : (smh ha β '' (c₂.η '' (ball t δ)ᶜ))ᶜ ∈ 𝓝 (a * p + β) := by
    refine ((smh ha β).isClosedMap _ h4).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, e⟩
    exact h5 ((smh ha β).injective e ▸ hx)
  obtain ⟨ρ, hρ, h7⟩ := Metric.mem_nhds_iff.1 h6
  refine ⟨ρ, hρ, fun r hr => ?_⟩
  set r' := (r - τ) / κ with hr'
  have e : κ * r' + τ = r := by rw [hr']; field_simp; ring
  have h8 : r' ∈ ball t δ := by
    by_contra hn
    refine h7 hr ⟨c₂.η r', ⟨r', hn, rfl⟩, ?_⟩
    show a * _ + β = _
    rw [hc, e]
  have h9 := comp_img (smh ha β) (h3 r' (by rwa [mem_ball, Real.dist_eq] at h8))
  rw [sd_sim ha hκ hc, e] at h9
  exact h9

end IGBlueprint.Lib.N50_2Fin.LowY
