import IGBlueprint.Lib.N32_3FinLi
import IGBlueprint.Lib.N32_3FinCu
import IGBlueprint.Lib.N32_3FinEq
import IGBlueprint.Lib.N32_3FinCo

/-!
# Node 32.3, step `PastStep`: the left side of the contour at `v` determines the two rays from `v`

The left side gives the past of `v` in area time (`same_past`). The lift of the past in the logarithmic chart about `v` fills one
closed band (`past_band`), so it gives the band up to a translation by turns, and the band has the two rays as its walls
(`band_rays`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ} {d : ℤ}

/-- The bands are translates of each other. -/
theorem bnd_shift (W : World k e e' S) (hv : v ∈ S) (n : ℤ) :
    (fun a => a + turn n) '' Bnd e e' d 0 v = Bnd e e' d n v := by
  have key : ∀ q, q + turn n ∈ Bnd e e' d n v ↔ q ∈ Bnd e e' d 0 v := fun q => by
    have h1 := (shift_sides (W.nL v hv) 0 n q).1
    have h2 := (shift_sides (W.nR v hv) (0 + 1 - d) n q).2
    rw [show 0 + n = n by ring] at h1
    rw [show 0 + 1 - d + n = n + 1 - d by ring] at h2
    exact and_congr h1 h2
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (key q).2 hq
  · intro hp
    exact ⟨p - turn n, (key _).1 (by rw [sub_add_cancel]; exact hp), sub_add_cancel _ _⟩

/-- **The left side at `v` determines the two rays from `v`.** -/
theorem pastStep : PastStep := by
  intro k e e' e₁ e₁' S W W₁ hD c T c₁ T₁ F F₁ v hv h
  have hS : Dense S := dense_dy.mono hD
  obtain ⟨d, hd⟩ := W.alt v hv
  obtain ⟨d₁, hd₁⟩ := W₁.alt v hv
  obtain ⟨b, hb, hp, hB⟩ := past_lift W hS F hv
  obtain ⟨b₁, hb₁, hp₁, hB₁⟩ := past_lift W₁ hS F₁ hv
  have h1 : ∀ x, c.η (bk (T v) x) = c₁.η (bk (T₁ v) x) := fun x => by
    have := same_past F.area F₁.area h (Real.exp_pos (-x)).le
    rwa [through_eq F hv, through_eq F₁ hv] at this
  obtain ⟨n, hn⟩ := lifts_differ hb₁ hb (fun x => add_right_cancel (b := v) ((hp₁ x).trans ((h1 x).symm.trans (hp x).symm))) 0
  have h2 : closure (range b₁) = closure (Bnd e e' d n v) := by
    rw [← bnd_shift W hv n, show range b₁ = (fun a => a + turn n) '' range b by
      rw [← range_comp]; exact congrArg range (funext hn)]
    have h3 := fun A : Set ℂ => (Homeomorph.addRight (turn n)).image_closure A
    exact (h3 _).symm.trans ((congrArg _ (past_band W hS F hv hd hb hB)).trans (h3 _))
  exact band_rays W W₁ hv hd hd₁ (h2.symm.trans (past_band W₁ hS F₁ hv hd₁ hb₁ hB₁))

end IGBlueprint.Lib.N32_3Fin
