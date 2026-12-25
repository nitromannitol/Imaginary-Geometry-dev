import MoT.S08JF

/-!
# Piece 8j, part G: all clauses of `Run.Geom` for the radial exploration
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal Real Classical

namespace MoT.S08J
open Anc6 Anc7 Anc8 Sk08 S08C S08D S08E S07I

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {a : Ω → PlaneRay} {Γ : Set Ω}

theorem tip_aux (hΓ : MeasurableSet Γ) {t : ℝ≥0} (hm : Measurable fun ω => mark (a ω) (-(t : ℝ))) :
    Measurable fun ω => if ω ∈ Γ then rayTip (a ω) t else 0 := Measurable.ite hΓ (measurable_fst.comp hm) measurable_const

theorem force_aux (hΓ : MeasurableSet Γ) {t : ℝ≥0} (hm : Measurable fun ω => mark (a ω) (-(t : ℝ))) :
    Measurable fun ω => if ω ∈ Γ then rayForce (a ω) t else 0 := by
  refine Measurable.ite hΓ ?_ measurable_const
  simp only [rayForce_eq]
  exact (measurable_fst.comp hm).mul (S03F1.continuous_cis.measurable.comp (measurable_snd.comp hm).neg)

variable (hG : ∀ ω ∈ Γ, Ray (a ω))
include hG

/-- The displacement between two times in one gap, in both orders. -/
theorem shift_eq (s t : ℝ≥0) (ω : Ω) :
    (if stopO a Γ 0 ω ≤ min s t ∧ ∀ r ∈ uIcc s t, 0 < sepO a Γ r ω then
      some (if s ≤ t then jD (pathO a Γ t ω, t - s) else -jD (pathO a Γ s ω, s - t)) else none) =
    if Together (sepO a Γ) (stopO a Γ) ω s t then some (posO a t ω - posO a s ω) else none := by
  by_cases h : Together (sepO a Γ) (stopO a Γ) ω s t
  · have h' : stopO a Γ 0 ω ≤ min s t ∧ ∀ r ∈ uIcc s t, 0 < sepO a Γ r ω := h
    rw [ite_eq_left h, ite_eq_left h']
    obtain ⟨h1, h2⟩ := h'
    congr 1
    rcases le_or_gt s t with hst | hst
    · rw [ite_eq_left hst]
      rw [min_eq_left hst] at h1
      rw [uIcc_of_le hst] at h2
      exact (displacement hG hst h1 h2).symm
    · rw [ite_eq_right hst.not_ge]
      rw [min_eq_right hst.le] at h1
      rw [uIcc_of_ge hst.le] at h2
      rw [← displacement hG hst.le h1 h2]; ring
  · have h' : ¬ (stopO a Γ 0 ω ≤ min s t ∧ ∀ r ∈ uIcc s t, 0 < sepO a Γ r ω) := h
    rw [ite_eq_right h, ite_eq_right h']

variable (ha : Measurable a) (hΓ : MeasurableSet Γ) (k : ℝ≥0 → Ω → Fld dWin)

/-- **The geometry of the radial exploration.** -/
theorem run_geom : (run ha hΓ k).Geom where
  adapted := adapted_sepO ha hΓ
  cont := sepO_cont hG
  nonneg := sepO_nonneg
  stopping j t := by
    have e : {ω | ((stopO a Γ j ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} = {ω | stopO a Γ j ω ≤ t} := by ext ω; exact WithTop.coe_le_coe
    show MeasurableSet[infoF ha hΓ t] {ω | ((stopO a Γ j ω : ℝ≥0) : WithTop ℝ≥0) ≤ t}
    rw [e]; exact stopO_meas ha hΓ hG j t
  mono ω i j hij := firstAt_mono (sepO_cont hG ω) (sepO_zeros hG ω) (add_le_add_right (Nat.cast_le.2 hij) _)
  zero := stopO_sep hG
  exhaust ω t := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, hn.trans ((le_add_of_nonneg_left zero_le).trans (firstAt_mem (sepO_cont hG ω) (sepO_zeros hG ω) _).1)⟩
  meas_tip t := @tip_aux Ω (infoF ha hΓ t) a Γ (good_info ha hΓ t) t (known_mark ha hΓ t _ le_rfl)
  meas_force t := @force_aux Ω (infoF ha hΓ t) a Γ (good_info ha hΓ t) t (known_mark ha hΓ t _ le_rfl)
  conf ω s t hst := by
    show Conf (mapO a Γ s t ω) dWin dWin
    unfold mapO; split_ifs with h
    · exact conf_flow (hG ω h).gen (NNReal.coe_le_coe.2 hst)
    · exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  map_self ω t z hz := by
    show mapO a Γ t t ω z = z
    unfold mapO; split_ifs with h
    · exact flow_self (hG ω h).gen _ (mem_dWin.1 hz)
    · rfl
  map_map ω s t u hst htu z hz := by
    show mapO a Γ t u ω (mapO a Γ s t ω z) = mapO a Γ s u ω z
    unfold mapO; split_ifs with h
    · exact flow_flow (hG ω h).gen (NNReal.coe_le_coe.2 hst) (NNReal.coe_le_coe.2 htu) (mem_dWin.1 hz)
    · rfl
  meas_map z hz T := @map_aux Ω (infoF ha hΓ T) a Γ T (good_info ha hΓ T) hG (known_mark ha hΓ T) z (mem_dWin.1 hz)
  free ω t h := free_at hG h
  meas_chart z _ T := by
    refine (congrArg (@Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (infoF ha hΓ T)) _) (funext fun p => ?_)).mp
      (@chart_aux Ω (infoF ha hΓ T) a Γ T (good_info ha hΓ T) hG (known_mark ha hΓ T) (stopO a Γ 0)
        (fun t ht => (infoF ha hΓ).mono ht _ (stopO_meas ha hΓ hG 0 t)) z)
    show _ = if (run ha hΓ k).Active p.1 p.2 then (run ha hΓ k).chart p.1 p.2 z else 0
    by_cases h : stopO a Γ 0 p.2 ≤ p.1 ∧ 0 < sepO a Γ p.1 p.2
    · have h' : (run ha hΓ k).Active p.1 p.2 := h
      rw [ite_eq_left h, ite_eq_left h']; rfl
    · have h' : ¬ (run ha hΓ k).Active p.1 p.2 := h
      rw [ite_eq_right h, ite_eq_right h']
  move ω s t hst h z hz := by
    have h1 := h.1
    have h2 := h.2
    rw [min_eq_left hst] at h1
    rw [uIcc_of_le hst] at h2
    exact move_chart hG hst h1 h2 hz
  cut ω g := cut_at_gap hG g
  shift T := by
    refine (congrArg (@Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (infoF ha hΓ T)) _) (funext fun p => shift_eq hG _ _ _)).mp
      (@shift_aux Ω (infoF ha hΓ T) a Γ T (good_info ha hΓ T) hG (known_mark ha hΓ T) (stopO a Γ 0)
        (fun t ht => (infoF ha hΓ).mono ht _ (stopO_meas ha hΓ hG 0 t)))
  apart ω s r t hsr hrt h0 h := by
    have h1 := apart_at hG hsr hrt h0 h
    show Disjoint (mapO a Γ s t ω '' points Anc6.Frame.disk.win) _
    rw [S08F.points_disk]; exact h1

end MoT.S08J
