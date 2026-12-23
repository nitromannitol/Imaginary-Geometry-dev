import IGBlueprint.Lib.N62_6FinFrw
import IGBlueprint.Lib.N62_6FinInv

/-!
# Node 62.6: a line at the western corner runs along a probe

`west_follow`: if the line of the sampled field from `ξ` stays outside a disk, then its image runs along the probe from the image of `ξ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ φ c₀ l : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {h g T : HField} {i : Idx} {R' : ℝ} {B : Set ℂ} {J Ξ : Set ℝ} {U : Set (Word × (Curve × HField))} {E : Set (Word × (Stage × HField))} {d₀ : ℕ → ℂ}

/-- The map of the frame, for a record. -/
def westF (p : Side → Rec → ℝ) (r : Rec) : ℂ → ℂ := hf r.1 ∘ fun z => (p .left r : ℂ) - z⁻¹

/-- The argument of the frame, for a record. -/
def westA (p : Side → Rec → ℝ) (r : Rec) : ℂ → ℝ := fun z => r.1.hydroArg ((p .left r : ℂ) - z⁻¹) + -2 * z.arg

theorem frame_rec (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) (hl : Loc d Φ p x .left i (ρ h))
    (hg : restrictField (capW (i.2.2.2/2)) g = cFld k θ p .left (i.2.2.2/2) (ρ h, Z h)) (hR' : 2 / (i.2.2.2 : ℝ) ≤ R') :
    Frame k (westΨ ⟨k,θ,d,z,h⟩) (westF p (ρ h)) (westA p (ρ h)) (outer R') .right (invM k g) h := by
  have h1 := (frame_west hR hh hl hg hR').1
  have hst : (⟨k,θ,d,z,h⟩ : Arrival).stem = (ρ h).1 := congrArg Prod.fst (hR.record h hh)
  have hc : (⟨k,θ,d,z,h⟩ : Arrival).port .left = p .left (ρ h) := hR.port h hh .left
  simp only [hst, hc] at h1
  exact h1

theorem westF_real (p : Side → Rec → ℝ) (r : Rec) (y : ℝ) : westF p r y = hf r.1 ((p .left r - y⁻¹ : ℝ) : ℂ) := by
  show hf r.1 ((p .left r : ℂ) - ((y:ℂ))⁻¹) = _
  push_cast; rfl

theorem westF_mono (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) : StrictMonoOn (fun y : ℝ => (westF p (ρ h) y).re) (Ioi 0) := by
  have S : Slit (⟨k,θ,d,z,h⟩ : Arrival).stem z (⟨k,θ,d,z,h⟩ : Arrival).x (⟨k,θ,d,z,h⟩ : Arrival).port (⟨k,θ,d,z,h⟩ : Arrival).seam := (hR.known h hh).slit
  have hst : (⟨k,θ,d,z,h⟩ : Arrival).stem = (ρ h).1 := congrArg Prod.fst (hR.record h hh)
  have hc : (⟨k,θ,d,z,h⟩ : Arrival).port .left = p .left (ρ h) := hR.port h hh .left
  rw [hst] at S
  have hm := (slit_mono S).1
  rw [hc] at hm
  intro y hy y' hy' hlt
  show (westF p (ρ h) y).re < (westF p (ρ h) y').re
  have h0 : (0:ℝ) < y := hy
  have h0' : (0:ℝ) < y' := hy'
  rw [westF_real, westF_real]
  have h1 := inv_pos.2 h0
  have h2 := inv_pos.2 h0'
  have h3 : y'⁻¹ < y⁻¹ := inv_strictAnti₀ h0 hlt
  exact hm (show p .left (ρ h) - y⁻¹ ≤ _ by linarith) (show p .left (ρ h) - y'⁻¹ ≤ _ by linarith) (by linarith)

/-- **The line runs along the probe.** -/
theorem west_follow (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) (hlo : Loc d Φ p x .left i (ρ h))
    (hg : restrictField (capW (i.2.2.2/2)) g = cFld k θ p .left (i.2.2.2/2) (ρ h, Z h)) (hR' : 2 / (i.2.2.2 : ℝ) ≤ R') (hU : Marked k U)
    (Ho : Host k φ c₀ d B T U d₀ J h) (Gu : Guest k φ (two l c₀) U d₀ Ξ (westF p (ρ h)) (westA p (ρ h)) (outer R') (invM k g))
    (hB : IsOpen B) (hBJ : ∀ z ∈ B, z.im = 0 → z.re ∈ J) (maps : MapsTo (westF p (ρ h)) ({z | 0 ≤ z.im} ∩ outer R') B)
    (hΞ : ∀ y : ℝ, 0 < y → (westF p (ρ h) y).re ∈ range ((↑) : ℚ → ℝ) → y ∈ Ξ) (hl : l + φ * chi k < lam k)
    (hE : Held E k φ d d₀ h (Passage.ray hWin z (halfRay k θ d z h) k θ)) (hd₀ : ∀ j, d₀ j ∈ H) {ξ : ℝ} (hξ : 0 < ξ) (hξR : R' < ξ) {v : ℚ}
    (hv : (v:ℝ) = (westF p (ρ h) ξ).re) {X : Stage} (hX : X.path = chd (two l c₀) k ξ φ (invM k g))
    (mX : ((two l c₀).word k ξ φ, (X, mvf k ξ φ (invM k g))) ∈ E) (stay : ∀ s ∈ Ico (0:ℝ) 1, translate (ξ:ℂ) (X.path.run s) ∈ shut (outer R')) :
    ∀ S ∈ Ioo (0:ℝ) 1, Upto (img (westΨ ⟨k,θ,d,z,h⟩) ξ X.path) (d.line k v φ h).run S := by
  intro S hS
  have Fr := frame_rec hR hh hlo hg hR'
  obtain ⟨-, hR0, h1R⟩ := frame_west hR hh hlo hg hR'
  have hξO : ξ ∈ gen (outer R') := ⟨by show R' < ‖(ξ:ℂ)‖; rwa [Complex.norm_real, Real.norm_of_nonneg hξ.le], hξ⟩
  have hvJ : (v:ℝ) ∈ J := by
    have h1 := maps (x := (ξ:ℂ)) ⟨(Complex.ofReal_im ξ).ge, hξO.1⟩
    rw [hv]
    exact hBJ _ h1 (Fr.real ξ hξO.1 (by show 0 < (1:ℝ) * ξ; linarith))
  have St := steps_of Fr Ho Gu hB hBJ maps ((westF_mono hR hh).mono fun y hy => hy.2) (fun y hy h1 => hΞ y hy.2 h1) hξO hv
    (fun s hs hin y hy hy0 hsy => by
      have hy0' : y < 0 := by have : (1:ℝ) * y < 0 := hy0; linarith
      rw [← hX] at hin hsy ⊢
      exact wall_goes hk.1 Fr hξ hy hy0' hl (wall_west hR hh hR0 h1R Fr.sphere.2.1 hy hy0') hE mX
        (by rw [hX]; exact (Gu.facts ξ (hΞ ξ hξ ⟨v, hv⟩)).1) (Ho.rider v hvJ) hd₀ hs hin hsy)
  rw [hX]
  refine frame_follow hU Fr St hS fun r hr => ?_
  rw [← hX]
  exact stay r ⟨hr.1, hr.2.trans_lt hS.2⟩

end IGBlueprint.Lib.N62_6Fin
