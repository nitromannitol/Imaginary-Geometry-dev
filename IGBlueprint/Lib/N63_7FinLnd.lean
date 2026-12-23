import IGBlueprint.Lib.N63_7FinRay
import IGBlueprint.Lib.N63_7FinRot
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N62_2FinAsm

/-!
# Node 63.7: the landing of the rays of a root word

`landStep`: the outward data of a root word are constant, so the ray lands at a real point (43.2, 62.2); the point `0`, the only declared change,
is not a landing point since the data without this change have the same ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib

theorem neg_seed {v : ℂ} (hv : v ∈ H) : -v⁻¹ ∈ H := N7_1F.J_mem hv

/-- **The ray of a root word lands at a regular point.** -/
theorem landStep : LandStep := fun h25 K s v e hK hv => by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hk2 : dual K ∈ Ioo 2 4 := by
    refine ⟨?_, hk.2⟩
    show 2 < 16 / K
    rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]
  have hz := neg_seed hv
  set b := (s.rootWord K).outerSteps K with hb
  have hbv : b.valid := N47_2Fin.outerSteps_valid K _
  set c := s.rootHeight K - π * chi (dual K) with hc
  have hval : ∀ x ∉ b.changes, b.value x = c := fun x hx => outer_value hK s fun h0 => hx (by rw [hb, outer_changes, h0]; simp)
  let b' : Steps := ⟨fun _ => c, ∅⟩
  have hbv' : b'.valid := fun y _ => Eventually.of_forall fun _ => rfl
  have h1 := N62_2Fin.level_landed (θ := e.θ + π - π) h25 hk2 hz hbv N62_2Fin.endStep ⟨c, hval⟩
  obtain ⟨-, -, h2, -⟩ := N43_2Fin.n43_2 h25 (dual K) (e.θ + π - π) b' (-v⁻¹) hk hbv' hz
  have h3 := (h2 half (pt 0) pole id N17_2Close.stripChart_id).2 {0} (by simp [b']) (by simp)
  obtain ⟨hS, h4⟩ := rayStep (dual K) (e.θ + π - π) (e.θ + π - π) b b' (-v⁻¹) 0 hk hbv hbv' hz fun x hx _ => by
    rw [hval x hx]; simp [b']
  have h5 := ae_of_ae_map hS.1 (by rw [hS.2]; exact h3)
  have h6 : ∀ᵐ h ∂b.law, (⟨dual K, e.θ + π - π, b, -v⁻¹, h⟩ : Arrival).regularHit := by
    filter_upwards [h1, h4, h5] with h a1 a2 a3
    refine ⟨a1, fun hx => a3 ?_⟩
    have hx0 : (⟨dual K, e.θ + π - π, b, -v⁻¹, h⟩ : Arrival).x = 0 := by
      have : (⟨dual K, e.θ + π - π, b, -v⁻¹, h⟩ : Arrival).x ∈ b.changes := hx
      rwa [hb, outer_changes, Finset.mem_singleton] at this
    have h7 : (halfPath (dual K) (e.θ + π - π) b (-v⁻¹) h).finish = realPt _ := a1.2.2
    rw [hx0] at h7
    exact ⟨realPt 0, ⟨0, rfl, rfl⟩, by rw [← h7, a2.1]⟩
  rw [hb, ← N56_9Fin.out_law K _] at h6
  exact ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h6

end IGBlueprint.Lib.N63_7Fin
