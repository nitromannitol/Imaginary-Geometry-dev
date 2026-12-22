import IGBlueprint.Lib.N43_5FinTwA

/-!
# Node 43.5: the frames of an arm

`Fr K w z s w' z' E ρ g`: the first arc of colour `s` from `(w, z)` is the `g`-image of the first positive arc of the twin `(w', z')`.
`fr_first`: the frame of the colour itself. `fr_launch`: the frame of the second stage, for each of the two cases of `Lg`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin

/-- A frame of the arm of colour `s`. -/
structure Fr (K : ℝ) (w : Word) (z : ℂ) (s : Side) (w' : Word) (z' : ℂ) (E : HField → HField) (ρ : ℂ → ℂ) (g : SphereMap) : Prop where
  tw : Tw K w w' E ρ g
  ends : w'.twoEnded K
  up : z' ∈ H
  sym : ∃ r τ, Symm g r τ
  first : ∀ᵐ h ∂(w.unsigned K).law, (inp K w' z' (E h)).first.map g = (inp K w z h).initial s

variable {K : ℝ} {w : Word} {z : ℂ}

theorem rays_ae (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) : ∀ᵐ h ∂(w.unsigned K).law, Rays (inp K w z h) :=
  ae_rays mirrorStep exchangeStep hK hw hz

theorem fr_first (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) : ∃ w' z' E ρ g, Fr K w z s w' z' E ρ g := by
  cases s
  · exact ⟨w, z, id, id, id, tw_id, hw, hz, ⟨_, _, sym_id⟩, ae_of_all _ fun h => map_id _⟩
  · refine ⟨w.swap, -star z, flip, fun z => -star z, mirror, tw_flip hK hw.1.1, swap_twoEnded hw, sigma_H hz, ⟨_, _, sym_mirror⟩, ?_⟩
    filter_upwards [rays_ae hK hw hz] with h R
    show ((mirrored flip (inp K w z h)).first).map mirror = _
    rw [R.mir]; exact sym_mirror.map_map _

/-- **The frame of the second stage.** -/
theorem fr_launch (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) (β : Prop) : ∃ w' z' E ρ g, Fr K w z s w' z' E ρ g ∧
    ∀ h, (Lg (inp K w z h) s ↔ β) → launch flip (inp K w z h) s = inp K w' z' (E h) ∧ restore flip (inp K w z h) s = g := by
  have hc := compl_twoEnded hw
  have hzJ : -z⁻¹ ∈ H := N7_1F.J_mem hz
  by_cases hβ : β
  · cases s
    · refine ⟨(w.complement K).swap, -star (-z⁻¹), flip ∘ exchangeField (dual K), (fun z => -z⁻¹) ∘ (fun z => -star z), exchange ∘ mirror,
        ⟨(tw_exch hK hw.1.1).comp (tw_flip hK hc.1.1), swap_twoEnded hc, sigma_H hzJ, ?_, ?_⟩, fun h hh => ?_⟩
      · have e : exchange ∘ mirror = antiExchange := funext fun p => N6_5Fin.mirror_exchange p
        rw [e]; exact ⟨_, _, sym_anti⟩
      · filter_upwards [rays_ae hK hw hz] with h R
        have e : exchange ∘ mirror = antiExchange := funext fun p => N6_5Fin.mirror_exchange p
        rw [e]
        show ((mirrored flip (inp K w z h).reversed).first).map antiExchange = (inp K w z h).first
        rw [R.mirX, show (inp K w z h).reversed.initial .right = _ from R.exch .left, map_comp N6_3.iso_exchange N1_1.iso_mirror]
        exact sym_anti.map_map _
      · have hL := hh.2 hβ
        refine ⟨ite_eq_left hL, (restore_pos hL).trans (funext fun p => ?_)⟩
        exact (N6_5Fin.mirror_exchange p).symm
    · refine ⟨w.complement K, -z⁻¹, exchangeField (dual K), fun z => -z⁻¹, exchange,
        ⟨tw_exch hK hw.1.1, hc, hzJ, ⟨_, _, sym_exchange⟩, ?_⟩, fun h hh => ?_⟩
      · filter_upwards [rays_ae hK hw hz] with h R
        show ((inp K w z h).reversed.initial .left).map exchange = _
        rw [show (inp K w z h).reversed.initial .left = _ from R.exch .right]
        exact sym_exchange.map_map _
      · have hL := hh.2 hβ
        refine ⟨?_, (restore_pos hL).trans (funext mirror_anti)⟩
        refine (ite_eq_left hL).trans ?_
        show mirrored flip (mirrored flip (inp K w z h)).reversed = _
        rw [← mirrored_reversed, mirrored_mirrored]; rfl
  · cases s
    · refine ⟨w, z, id, id, id, ⟨tw_id, hw, hz, ⟨_, _, sym_id⟩, ae_of_all _ fun h => map_id _⟩, fun h hh => ?_⟩
      have hL : ¬ Lg (inp K w z h) .left := fun h' => hβ (hh.1 h')
      exact ⟨ite_eq_right hL, restore_neg hL⟩
    · refine ⟨w.swap, -star z, flip, fun z => -star z, mirror, ⟨tw_flip hK hw.1.1, swap_twoEnded hw, sigma_H hz, ⟨_, _, sym_mirror⟩, ?_⟩, fun h hh => ?_⟩
      · filter_upwards [rays_ae hK hw hz] with h R
        show ((mirrored flip (inp K w z h)).first).map mirror = _
        rw [R.mir]; exact sym_mirror.map_map _
      · have hL : ¬ Lg (inp K w z h) .right := fun h' => hβ (hh.1 h')
        exact ⟨ite_eq_right hL, restore_neg hL⟩

/-- An arm is determined by its ray, the first arc of its frame, and the second stage. -/
theorem arm_congr {a a' : ArmInput} {s : Side} (hK : a.K = a'.K) (hw : a.w = a'.w) (hz : a.z = a'.z) (hi : a.incoming s = a'.incoming s)
    (hbK : (launch flip a s).K = (launch flip a' s).K) (hbw : (launch flip a s).w = (launch flip a' s).w)
    (hf : (launch flip a s).first = (launch flip a' s).first) (hr : restore flip a s = restore flip a' s)
    (h2 : a.land s ∉ s.ray → (launch flip a s).slit.second (launch flip a s) = (launch flip a' s).slit.second (launch flip a' s)) :
    arm flip a s = arm flip a' s := by
  have h0 : a.initial s = a'.initial s := by unfold ArmInput.initial; rw [hi, hz]
  have h1 : a.land s = a'.land s := by unfold ArmInput.land; rw [h0]
  have h3 : a.contactGap s = a'.contactGap s := by unfold ArmInput.contactGap; rw [h1, hK, hw]; unfold ArmInput.k; rw [hK]
  by_cases hs : a.land s ∈ s.ray
  · rw [Reg.arm_right hs, Reg.arm_right (h1 ▸ hs), hi, h3, h0]
  · have e : arm flip a s = _ := ite_eq_right hs
    have e' : arm flip a' s = _ := ite_eq_right (h1 ▸ hs)
    have hsl : (launch flip a s).slit = (launch flip a' s).slit := by
      unfold ArmInput.slit ArmSlit.valid; rw [hf]
    have hwd : (launch flip a s).slit.word (launch flip a s) = (launch flip a' s).slit.word (launch flip a' s) := by
      rw [hsl]
      unfold ArmSlit.word ArmSlit.steps ArmSlit.cum ArmSlit.switches ArmInput.k
      rw [hbK, hbw]
    have ht : (launch flip a s).slit.tail (launch flip a s) = (launch flip a' s).slit.tail (launch flip a' s) := by
      unfold ArmSlit.tail; rw [h2 hs, hsl]
    rw [e, e']
    rw [hi, h3, hwd, h2 hs, h0, ht, hr, hw, hK]

end IGBlueprint.Lib.N43_5Fin
