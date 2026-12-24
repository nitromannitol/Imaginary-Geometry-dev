import IGBlueprint.Lib.N65_4FinEnd
import IGBlueprint.Lib.N67_1FinLap
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 65.4: `RealStep` from the rule with the lap

`N67_1Fin.LapRule'` (used by node 67.1) describes the banks at real points with the data `clean (w.outerSteps K)` and with the number of turns read off the
lap. `realStep_of`: it gives `RealStep`, with 64.5 and the rooted banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N67_1Fin (LapRule' RealTurn)

theorem realAt_of_turn {C : Set N62_8Fin.Sample} {K : ℝ} {b : Steps} {s σ : Side} {g : HField} {X : Curve} {t y : ℝ} {m : ℕ}
    (h : RealTurn C K b s g X t y m σ) : RealAt C K b s g X t y := by
  obtain ⟨r, S, A, t', h1, h2, h3, h4, -⟩ := h
  exact ⟨m, σ, r, S, A, t', h1, h2, h3, h4⟩

/-- **The times of the bank come from times of its lift.** -/
theorem exists_time {A : Curve} {Φ : SphereMap} (hc : ContinuousOn Φ A.trace) {t' : ℝ} (ht : t' ∈ Ioo (0 : ℝ) 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (A.map Φ).part 0 t' = (A.part 0 t).map Φ ∧ (A.map Φ).run t' = Φ (A.run t) := by
  have hF : ContinuousOn (Φ ∘ A.run) (Icc 0 1) := hc.comp (N17_2Window.continuous_run A).continuousOn fun s hs => ⟨s, hs, rfl⟩
  have hB : A.map Φ = Curve.ofFun (Φ ∘ A.run) := by
    have h1 := N47_2Fin.map_ofFun (F := A.run) (Φ := Φ) (N17_2Window.continuous_run A).continuousOn hc
    rwa [N62_7Fin.ofFun_run] at h1
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  obtain ⟨t, ht1, e⟩ := hφ.surj ⟨ht.1.le, ht.2.le⟩
  have h0 : t ≠ 0 := fun h => ht.1.ne' (by rw [← e, h, hφ.zero])
  have h1 : t ≠ 1 := fun h => ht.2.ne (by rw [← e, h, hφ.one])
  have ht0 : 0 < t := lt_of_le_of_ne ht1.1 (Ne.symm h0)
  refine ⟨t, ⟨ht0, lt_of_le_of_ne ht1.2 h1⟩, ?_, by rw [hB, ← e, hφ.run t ht1]; rfl⟩
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, t * s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨mul_nonneg ht0.le hs.1, (mul_le_of_le_one_right ht0.le hs.2).trans ht1.2⟩
  rw [N60_4Fin.part_map le_rfl ht0.le ht1.2 hc]
  show Curve.ofFun (fun s => (A.map Φ).run (0 + (t' - 0) * s)) = _
  refine (N62_7Fin.ofFun_reparam (g := fun s => (A.map Φ).run (0 + (t' - 0) * s)) (φ := fun s => φ (t * s) / t')
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun s hs => ?_).symm
  · intro a ha b hb hab
    exact div_le_div_of_nonneg_right (hφ.mono (hI a ha) (hI b hb) (mul_le_mul_of_nonneg_left hab ht0.le)) ht.1.le
  · intro s hs
    refine ⟨div_nonneg (hφ.maps (hI s hs)).1 ht.1.le, (div_le_one ht.1).2 ?_⟩
    rw [← e]; exact hφ.mono (hI s hs) ht1 (mul_le_of_le_one_right ht0.le hs.2)
  · intro r hr
    have hr' : t' * r ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1.le hr.1, (mul_le_of_le_one_right ht.1.le hr.2).trans ht.2.le⟩
    obtain ⟨x, hx, hxe⟩ := hφ.surj hr'
    have key : ∃ x ∈ Icc (0 : ℝ) t, φ x = t' * r := by
      rcases le_total x t with h | h
      · exact ⟨x, ⟨hx.1, h⟩, hxe⟩
      · refine ⟨t, ⟨ht0.le, le_rfl⟩, le_antisymm ((hφ.mono ht1 hx h).trans hxe.le) ?_⟩
        rw [e]; exact mul_le_of_le_one_right ht.1.le hr.2
    obtain ⟨x, hx, hxe⟩ := key
    refine ⟨x / t, ⟨div_nonneg hx.1 ht0.le, (div_le_one ht0).2 hx.2⟩, ?_⟩
    show φ (t * (x / t)) / t' = r
    rw [mul_div_cancel₀ _ ht0.ne', hxe, mul_div_cancel_left₀ _ ht.1.ne']
  · show (A.map Φ).run (0 + (t' - 0) * (φ (t * s) / t')) = Φ (A.run (0 + (t - 0) * s))
    rw [sub_zero, zero_add, mul_div_cancel₀ _ ht.1.ne', sub_zero, zero_add, hB, hφ.run _ (hI s hs)]; rfl

/-- **`RealStep` from the rule with the lap.** -/
theorem realStep_of (h : LapRule') (h64 : Open64_5)
    (hr : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, Rooted (fusedAt K w g u)) : RealStep := by
  intro K hK C hC w hw
  refine ⟨N59_1Fin.clean (w.outerSteps K), fun u hu => ?_⟩
  filter_upwards [h K hK C hC w hw u hu, h64 K w u hK hw hu, hr K w u hK hw hu] with g h1 h2 h3 s t' ht' y hy
  obtain ⟨t, ht, e1, e2⟩ := exists_time (out_joined hu h2 h3 s) ht'
  obtain ⟨m, σ, h4, -⟩ := (h1 s t ht).2 t' ht' e1 y (e2.symm.trans hy)
  exact realAt_of_turn h4

end IGBlueprint.Lib.N65_4Fin
