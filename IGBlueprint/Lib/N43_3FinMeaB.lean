import IGBlueprint.Lib.N43_3FinMeaA
import IGBlueprint.Lib.N43_3FinInnC

/-!
# Node 43.3: the assembly of `MeasStep`

`measStep_of`: the two arms are functions of the field, from `SecondMeas` and the steps `VertexStep`, `GapStep`,
`MirrorStep`, `ExchangeStep` of the node (they say that the second stage is always started as in `SecondMeas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {z : ℂ}

theorem exists_strip : ∃ (f : SphereMap) (a b : Sph), StripChart f (onSphere dWin) a b := by
  have h1 : (Complex.I) ∈ H := by show 0 < Complex.I.im; simp
  refine ⟨N34_5Fin.rmob Complex.I 1 h1 one_ne_zero, _, _, ⟨?_, rfl, rfl⟩, (Homeomorph.injective _).injOn⟩
  have h2 : onSphere dWin = disc := by
    show pt '' (win D : Set ℂ) = pt '' D
    have : (win D : Set ℂ) = D := Metric.isOpen_ball.interior_eq
    rw [this]
  rw [h2]
  exact N34_5Fin.rmob_ext h1 (by simp) one_ne_zero

/-- The second stage is always started after a wrong landing at a point of negative cumulative. -/
theorem ae_launch (h43 : Frozen43_2) (hV : VertexStep) (hG : GapStep) (hM : MirrorStep) (hE : ExchangeStep) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) :
    ∀ᵐ h ∂(w.unsigned K).law, (inp K w z h).land s ∉ s.ray → Wrong (launch flip (inp K w z h) s) := by
  obtain ⟨f, p, q, hf⟩ := exists_strip
  filter_upwards [ae_reg h43 hV innerStep hG hK hw hz ∅ hf, ae_rays hM hE hK hw hz] with h hR hY hs
  obtain ⟨r, τ, hL⟩ := exists_launch hR.ends.1.1 hY s
  exact hR.launch_wrong hL hY ((hR.side s).resolve_left hs)

theorem cont_mirror : Continuous mirror := N1_1.iso_mirror.continuous
theorem cont_anti : Continuous antiExchange := sym_anti.iso.continuous

/-- The event that the second stage starts in the exchanged frame. -/
theorem mea_lg (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) :
    NullMeasurableSet {h | Lg (inp K w z h) s} (w.unsigned K).law := by
  have key : ∀ (v : Word) (u : ℂ), u ∈ H →
      NullMeasurableSet {h | crit K < v.cum .right ((inp K v u h).land .left)} (v.unsigned K).law := fun v u hu =>
    nullMeasurableSet_lt aemeasurable_const
      (((N7_3Fin.measurable_cum .right).comp (measurable_const.prodMk measurable_id)).comp_aemeasurable (aem_land hK hu .left))
  cases s
  · exact key w z hz
  · exact (key w.swap (-star z) (sigma_H hz)).preimage ⟨meas_flip, by
      show (w.unsigned K).law.map flip ≪ _
      rw [law_swap hw.1.1]⟩

/-- **One arm is a function of the field.** -/
theorem aem_arm (hS : SecondMeas) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side)
    (hW : ∀ᵐ h ∂(w.unsigned K).law, (inp K w z h).land s ∉ s.ray → Wrong (launch flip (inp K w z h) s)) :
    AEMeasurable (fun h => arm flip (inp K w z h) s) (w.unsigned K).law := by
  have hK0 := K_pos hK
  have hzJ : -z⁻¹ ∈ H := N7_1F.J_mem hz
  have hc := compl_twoEnded hw
  have hE : NullMeasurableSet {h | (inp K w z h).land s ∈ s.ray} (w.unsigned K).law :=
    (aem_land hK hz s).nullMeasurableSet_preimage (mea_ray s)
  have h0 : AEMeasurable (fun h => (⟨(inp K w z h).incoming s, (inp K w z h).contactGap s, none, (inp K w z h).initial s,
      (inp K w z h).contactGap s⟩ : MatchedArm)) (w.unsigned K).law :=
    measurable_mk.comp_aemeasurable ((mea_incoming hK hz s).aemeasurable.prodMk ((aem_contact hK hz s).prodMk
      (aemeasurable_const.prodMk ((aem_initial hK hz s).prodMk (aem_contact hK hz s)))))
  -- the four frames
  have h1 : ∃ Φ : HField → MatchedArm, AEMeasurable Φ (w.unsigned K).law ∧
      ∀ᵐ h ∂(w.unsigned K).law, h ∈ {h | Lg (inp K w z h) s} → (inp K w z h).land s ∉ s.ray →
        arm flip (inp K w z h) s = Φ h := by
    cases s
    · refine arm_part hS hK hz .left (v := (w.complement K).swap) (u := -star (-z⁻¹)) (swap_twoEnded hc) (sigma_H hzJ)
        (T := fun h => flip (exchangeField (dual K) h)) (meas_flip.comp (meas_exch (dual K))) ?_ (ρ := id ∘ antiExchange)
        cont_anti (fun h hL => ⟨ite_eq_left hL, restore_pos hL⟩) hW
      rw [show (fun h => flip (exchangeField (dual K) h)) = flip ∘ exchangeField (dual K) from rfl,
        ← Measure.map_map meas_flip (meas_exch _), law_compl hK0 hw.1.1, law_swap hc.1.1]
    · refine arm_part hS hK hz .right (v := w.complement K) (u := -z⁻¹) hc hzJ (meas_exch (dual K)) (law_compl hK0 hw.1.1)
        (ρ := mirror ∘ antiExchange) (cont_mirror.comp cont_anti) (fun h hL => ⟨?_, restore_pos hL⟩) hW
      have e : launch flip (inp K w z h) .right = mirrored flip (mirrored flip (inp K w z h)).reversed := ite_eq_left hL
      rw [e, ← mirrored_reversed, mirrored_mirrored]
      rfl
  have h2 : ∃ Φ : HField → MatchedArm, AEMeasurable Φ (w.unsigned K).law ∧
      ∀ᵐ h ∂(w.unsigned K).law, h ∈ {h | ¬ Lg (inp K w z h) s} → (inp K w z h).land s ∉ s.ray →
        arm flip (inp K w z h) s = Φ h := by
    cases s
    · exact arm_part hS hK hz .left hw hz measurable_id Measure.map_id (ρ := id ∘ id) continuous_id
        (fun h hL => ⟨ite_eq_right hL, restore_neg hL⟩) hW
    · exact arm_part hS hK hz .right (swap_twoEnded hw) (sigma_H hz) meas_flip (law_swap hw.1.1) (ρ := mirror ∘ id)
        cont_mirror (fun h hL => ⟨ite_eq_right hL, restore_neg hL⟩) hW
  obtain ⟨Φ₁, a1, a2⟩ := h1
  obtain ⟨Φ₂, b1, b2⟩ := h2
  have h3 : AEMeasurable (fun h => if Lg (inp K w z h) s then Φ₁ h else Φ₂ h) (w.unsigned K).law :=
    aem_cases (mea_lg hK hw hz s) a1 b1 (ae_of_all _ fun h hL => ite_eq_left hL) (ae_of_all _ fun h hL => ite_eq_right hL)
  refine aem_cases hE h0 h3 (ae_of_all _ fun h hs => Reg.arm_right hs) ?_
  filter_upwards [a2, b2] with h e1 e2 hs
  by_cases hL : Lg (inp K w z h) s
  · exact (e1 hL hs).trans (ite_eq_left hL).symm
  · exact (e2 hL hs).trans (ite_eq_right hL).symm

/-- **The two arms are functions of the field**, from the second stage and the other steps of the node. -/
theorem measStep_of (h43 : Frozen43_2) (hV : VertexStep) (hG : GapStep) (hM : MirrorStep) (hE : ExchangeStep)
    (hS : SecondMeas) : MeasStep := by
  intro K w z hK hw hz
  have h1 : AEMeasurable (fun h => arms flip (inp K w z h)) (w.unsigned K).law :=
    (aem_arm hS hK hw hz .left (ae_launch h43 hV hG hM hE hK hw hz .left)).prodMk
      (aem_arm hS hK hw hz .right (ae_launch h43 hV hG hM hE hK hw hz .right))
  rw [← field_unsigned] at h1
  exact h1.comp_measurable N7_1F.measurable_neg_fld

end IGBlueprint.Lib.N43_3Fin
