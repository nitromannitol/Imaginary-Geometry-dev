import IGBlueprint.Lib.N49_2FinPro
import IGBlueprint.Lib.N49_2FinUni

/-!
# Node 49.2, step `OrdStep`: the order in a block
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (crd_eq pt_inj)
open IGBlueprint.Lib.N36_2Fin (NC)

local notation "I" => unitInterval

/-- A curve with two points is constant on no interval. -/
theorem nc_of_ne {A : Curve} {a b : I} (hne : A.run a ≠ A.run b) : NC A.run := by
  have hr : ∀ t, Curve.clock A.rep t = (t : ℝ) * Curve.clock A.rep 1 := (Classical.epsilon_spec (N4_3Rep.hasRep A)).2
  have e : ∀ t : I, A.run t = A.rep t := fun t => N17_2Chart.run_coe A t
  have hL : 0 < Curve.clock A.rep 1 := N5_2.clock_pos_of_ne A.rep (by rwa [e, e] at hne)
  intro x hx y hy hxy
  by_contra h
  push Not at h
  have h1 := N1_1.clock_eq_of_const A.rep (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy.le fun t ht ht' => by
    have := h t ⟨ht, ht'⟩
    rw [e t] at this
    exact this.trans (e ⟨x, hx⟩)
  rw [hr ⟨x, hx⟩, hr ⟨y, hy⟩] at h1
  have : x = y := mul_right_cancel₀ hL.ne' h1
  exact hxy.ne this

variable {G B : Curve} {f : SphereMap} {U : Region} {ι : I → I}

theorem Bl.first (h : Bl f U G B ι) {v : ℂ} (hv : v ∈ H) : G.firstTime {f (pt v)} = ι ⟨B.firstTime {pt v}, (N17_2Step.firstTime_spec (h.tr ▸ subset_closure ⟨v, hv, rfl⟩ : pt v ∈ B.trace)).1⟩ := by
  have hvh : pt v ∈ half := ⟨v, hv, rfl⟩
  have hm : pt v ∈ B.trace := h.tr ▸ subset_closure hvh
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hm
  set τ : I := ⟨B.firstTime {pt v}, h1⟩
  have h3 : G.run (ι τ) = f (pt v) := by rw [h.run]; exact congrArg f h2
  have hGm : f (pt v) ∈ G.trace := ⟨ι τ, (ι τ).2, h3⟩
  obtain ⟨h4, h5⟩ := N17_2Step.firstTime_spec hGm
  refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inr ⟨(ι τ).2, h3⟩)) ?_
  · rintro t (rfl | ht)
    · exact zero_le_one
    · exact ht.1.1
  · obtain ⟨t, e⟩ := h.mem ⟨_, h4⟩ (by show G.run (G.firstTime _) ∈ U; rw [h5]; exact h.ext.1.2.2.1.mapsTo hvh)
    have e' : ((ι t : I) : ℝ) = G.firstTime {f (pt v)} := congrArg Subtype.val e
    have h6 : B.run t = pt v := (h.inj hvh (h.run_mem t) (by rw [← h.run, e', h5])).symm
    rw [← e']
    refine h.mono.monotone (show B.firstTime {pt v} ≤ (t : ℝ) from csInf_le ⟨0, ?_⟩ (Or.inr ⟨t.2, h6⟩))
    rintro t (rfl | ht)
    · exact zero_le_one
    · exact ht.1.1

/-- **The step `OrdStep`.** -/
theorem ordStep : OrdStep := by
  intro G B f U hG hB sB hf hU h1 h2 v hv w hw
  have hn : NC G.run := by
    have a1 : pt 0 ∈ G.trace := hG ▸ N17_2Chart.pt_zero_mem
    have a2 : pt v ∈ G.trace := hG ▸ subset_closure ⟨v, hv, rfl⟩
    obtain ⟨a, ha, e⟩ := a1
    obtain ⟨b, hb, e'⟩ := a2
    refine nc_of_ne (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) ?_
    show G.run a ≠ G.run b
    rw [e, e']; exact fun h' => ne_zero_H hv (pt_inj h').symm
  obtain ⟨ι, i1, i2, i3, i4⟩ := block_clock0 hn sB hB.2.2.2.1 hf h1 h2
  have h : Bl f U G B ι := ⟨hf, hU, hB.2.2.2.1, i1, i3, i4⟩
  unfold Prior
  rw [← (crd_eq hf hU hv).1, ← (crd_eq hf hU hw).1, h.first hv, h.first hw]
  exact i1.lt_iff_lt

end IGBlueprint.Lib.N49_2Fin
