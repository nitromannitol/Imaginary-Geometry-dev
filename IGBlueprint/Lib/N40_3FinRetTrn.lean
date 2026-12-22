import IGBlueprint.Lib.N40_3FinRetDsk

/-!
# Node 40.3: a radial path, and the paths after two changes of the angle

`beg_turn`: near its start the path read from a field has a rich common part with the path after a change of the angle.
`beg_two`: the same for the paths after two different changes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N40_2Rep (Choice fieldLaw fieldLaw_turn measurable_shiftD)

variable {p : Seed} {j j₁ j₂ : ℕ} {a : CircleWord} {F : CircleWord → DiskField → Radial} {d θ θ₁ θ₂ : ℝ}

/-- The weight of a turn by `θ`. -/
def wgt (p : Seed) (θ : ℝ) : ℝ := θ * p.σ / lam p.q

theorem wgt_lam (hk : flowing p.q) (θ : ℝ) : wgt p θ * lam p.q = θ * p.σ :=
  div_mul_cancel₀ _ (N42_1Fin.lam_pos hk.1).ne'

theorem beg_turn (hF : Choice p F) (hk : flowing p.q) (S₁ : Strict p.q j₁ a) (S₂ : Strict p.q j₂ (a.turn (wgt p θ)))
    (hθ : θ * p.σ ≠ 0) (hd0 : 0 ≤ d) (hd1 : d < gd p.q |θ * p.σ|) :
    ∀ᵐ h ∂fieldLaw p a, Beg d (F a h).W (F (a.turn (wgt p θ)) (shift h (θ * p.σ))).W := by
  obtain ⟨⟨a', z, R, x⟩, rfl, ho⟩ := N24_2Fin.exists_opening S₁.legal
  have v := ho.valid
  have hz : 0 < z.im := (geo_of_valid v).z_pos
  refine disk_pair hF hk v (valid_turn hk v S₂.legal) S₁ S₂ rfl (finite_singleton 0) (fun y hy => ?_) (fun h => ?_)
    (fieldLaw_turn hk.1 _ θ) hθ hd0 hd1
  · rw [heights_turn hk hz hy, wgt_lam hk]
  · rw [← wgt_lam hk]; exact localField_turn hk v h

theorem beg_two (hF : Choice p F) (hk : flowing p.q) (S : Strict p.q j a) (S₁ : Strict p.q j₁ (a.turn (wgt p θ₁)))
    (S₂ : Strict p.q j₂ (a.turn (wgt p θ₂)))
    (hθ : (θ₂ - θ₁) * p.σ ≠ 0) (hd0 : 0 ≤ d) (hd1 : d < gd p.q |(θ₂ - θ₁) * p.σ|) :
    ∀ᵐ h ∂fieldLaw p a, Beg d (F (a.turn (wgt p θ₁)) (shift h (θ₁ * p.σ))).W
      (F (a.turn (wgt p θ₂)) (shift h (θ₂ * p.σ))).W := by
  obtain ⟨⟨a', z, R, x⟩, rfl, ho⟩ := N24_2Fin.exists_opening S.legal
  have v := ho.valid
  have hz : 0 < z.im := (geo_of_valid v).z_pos
  have hs (h : DiskField) (s t : ℝ) : shift (shift h s) t = shift h (s + t) := N25_2Pin.shift_shift h s t
  have e12 : θ₁ * p.σ + (θ₂ - θ₁) * p.σ = θ₂ * p.σ := by ring
  have h1 := disk_pair hF hk (valid_turn hk v S₁.legal) (valid_turn hk v S₂.legal) S₁ S₂ rfl (finite_singleton 0)
    (c₀ := (θ₂ - θ₁) * p.σ) (fun y hy => ?_) (fun h => ?_) ?_ hθ hd0 hd1
  · have h2 := fieldLaw_turn (p := p) hk.1 a' θ₁
    rw [show θ₁ * p.σ / lam p.q = wgt p θ₁ from rfl] at h2
    rw [h2] at h1
    filter_upwards [ae_of_ae_map (measurable_shiftD (θ₁ * p.σ)).aemeasurable h1] with h h3
    rwa [hs, e12] at h3
  · rw [heights_turn hk hz hy, heights_turn hk hz hy, wgt_lam hk, wgt_lam hk]; ring
  · have h2 := localField_turn (δ := wgt p θ₁) (b := p.b) (C := p.C) hk v (shift h (-(θ₁ * p.σ)))
    have h3 := localField_turn (δ := wgt p θ₂) (b := p.b) (C := p.C) hk v (shift h (-(θ₁ * p.σ)))
    rw [wgt_lam hk, hs, neg_add_cancel, N25_2Pin.shift_zero] at h2
    rw [wgt_lam hk, hs, show -(θ₁ * p.σ) + θ₂ * p.σ = (θ₂ - θ₁) * p.σ by ring] at h3
    exact h3.trans (by rw [h2, N25_2Pin.shift_shift, e12])
  · have h2 := fieldLaw_turn (p := p) hk.1 a' θ₁
    have h3 := fieldLaw_turn (p := p) hk.1 a' θ₂
    show fieldLaw p (a'.turn (wgt p θ₂)) = (fieldLaw p (a'.turn (wgt p θ₁))).map _
    unfold wgt
    rw [h2, h3, Measure.map_map (measurable_shiftD _) (measurable_shiftD _)]
    congr 1; funext h
    simp only [Function.comp, hs, e12]

end IGBlueprint.Lib.N40_3Fin
