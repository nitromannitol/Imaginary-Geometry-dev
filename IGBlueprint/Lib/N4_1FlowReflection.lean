import IGBlueprint.Lib.N4_1VelocityFamily
import IGBlueprint.Lib.N4_1ReflectedTime

/-! Desingularize the capacity-normalized Loewner transition in a
reflected disk. Real observations can coincide with the driver. -/
set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N4_1

theorem velocity_on_slab {T : ℝ} {O : Set ℂ} {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ}
    (ho : IsOpen O) (hc : Convex ℝ O)
    (hw : ContinuousOn w (Icc 0 T)) (hwO : ∀ t ∈ Icc 0 T, (w t : ℂ) ∈ O)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ Icc 0 T, InjOn (f t) O) (ha : ∀ t ∈ Icc 0 T, deriv (f t) (w t) ≠ 0)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 T ×ˢ O))
    (h₂ : ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (Icc 0 T ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => chartVelocity (f p.1) (w p.1) p.2) (Icc 0 T ×ˢ O) := by
  let X := ↥(Icc 0 T ×ˢ O)
  let t := fun p : X => p.val.1
  have ht : Continuous t := continuous_subtype_val.fst
  have hx : ∀ p : X, t p ∈ Icc 0 T := fun p => p.property.1
  have hp : Continuous (fun p : X × ℂ => (t p.1,p.2)) := (ht.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun p : X × ℂ => (t p.1,p.2)) (univ ×ˢ O) (Icc 0 T ×ˢ O) :=
    fun p h => ⟨hx p.1,h.2⟩
  apply continuousOn_iff_continuous_domRestrict.2
  exact continuous_chartVelocity (f := fun p => f (t p))
    (w := fun p => (w (t p) : ℂ)) (v := fun p : X => p.val.2)
    ho hc (Complex.continuous_ofReal.comp (hw.comp_continuous ht hx)) continuous_subtype_val.snd
    (fun p => hwO _ (hx p)) (fun p => p.property.2) (fun p => hf _ (hx p))
    (fun p => hi _ (hx p)) (fun p => ha _ (hx p))
    (h₁.comp hp.continuousOn hm) (h₂.comp hp.continuousOn hm)

theorem chart_flow_reflection {T : ℝ} {O : Set ℂ} {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ}
    (ho : IsOpen O) (hT : 0 ≤ T) (hwO : ∀ t ∈ Icc 0 T, (w t : ℂ) ∈ O)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ Icc 0 T, InjOn (f t) O)
    (hv : ContinuousOn (fun p : ℝ × ℂ => chartVelocity (f p.1) (w p.1) p.2) (Icc 0 T ×ˢ O))
    (he : ∀ t ∈ Icc 0 T, ∀ z ∈ O, z.im ≠ 0 → f t z = f 0 z + ∫ u in (0 : ℝ)..t,
      2 * deriv (f u) (w u) ^ 2 / (f u z - f u (w u)) - 2 * deriv (f u) z / (z - w u)) :
    ∀ z ∈ O, ContinuousOn (fun t => f t z) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => f u z) (chartVelocity (f t) (w t) z) t := by
  refine reflected_time (R := fun t => chartVelocity (f t) (w t)) ho hT
    (fun t h => (hf t h).continuousOn) hv ?_
  intro t ht z hz hn
  rw [he t ht z hz hn]
  apply congrArg (f 0 z + ·)
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht.1] at hu
  have h : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
  have e : (w u : ℂ) ≠ z := fun he' => hn (he' ▸ Complex.ofReal_im _)
  exact (chartVelocity_off e (fun he' => e (hi u h (hwO u h) hz he'))).symm

end IGBlueprint.Lib.N4_1
