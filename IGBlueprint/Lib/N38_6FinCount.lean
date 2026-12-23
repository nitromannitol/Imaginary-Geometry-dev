import IGBlueprint.Lib.N38_6FinBack
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N38_1FinCo
import IGBlueprint.Lib.N38_1FinJoin
import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N20_1Interior

/-!
# Node 38.6: the visits of the completed curves are visits of the paths

`le_visits_iff`: a continuous parametrization which is at `z` on no interval visits `z` as often as its class does in its
clock. The disk path and the plane ray are constant on no interval (`tip_moves`, `not_const_eta`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

attribute [-instance] curveTopology

/-- **Times of a parametrization and visits of its class.** -/
theorem le_visits_iff (p : RawCurve) (h0 : p 0 ≠ p 1) {z : Sph}
    (hne : ∀ a b : unitInterval, a < b → ∃ m ∈ Icc a b, p m ≠ z) (k : ℕ) :
    (k : ℕ∞) ≤ (Curve.ofRaw p).visits z ↔ ∃ t : Fin k → unitInterval, StrictMono t ∧ ∀ i, p (t i) = z := by
  have hs : (Curve.ofRaw p).start ≠ (Curve.ofRaw p).finish := by
    rw [N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw]; exact h0
  rw [← N38_1Fin.countStep _ hs k z, N38_1Fin.many_ofRaw]
  constructor
  · rintro ⟨δ, hδ, t, h1, h2, h3⟩
    refine ⟨fun i => t (2 * i), fun i j hij => ?_, fun i => h2 i i.2⟩
    have hij' : (i : ℕ) < j := hij
    refine lt_of_le_of_ne (h1 (by omega)) fun he => ?_
    have h4 : t (2 * i + 1) = t (2 * i) := le_antisymm ((h1 (by omega)).trans he.ge) (h1 (by omega))
    have h5 := h3 i (by omega)
    rw [h4, h2 i (by omega), CurveBorel.sdist_self] at h5
    linarith
  · rintro ⟨t, htm, ht⟩
    let s : ℕ → unitInterval := fun n => if h : n < k then t ⟨n, h⟩ else 1
    have hsk : ∀ n (h : n < k), s n = t ⟨n, h⟩ := fun n h => dite_eq_left h
    have hs1 : ∀ n, ¬ n < k → s n = 1 := fun n h => dite_eq_right h
    have hm : ∀ n, ∃ m, s n ≤ m ∧ m ≤ s (n + 1) ∧ (n + 1 < k → p m ≠ z) := fun n => by
      by_cases hn : n + 1 < k
      · have hlt : s n < s (n + 1) := by
          rw [hsk n (by omega), hsk (n + 1) hn]; exact htm (Fin.mk_lt_mk.2 n.lt_succ_self)
        obtain ⟨m, hm, h⟩ := hne _ _ hlt
        exact ⟨m, hm.1, hm.2, fun _ => h⟩
      · refine ⟨s n, le_rfl, ?_, fun h => absurd h hn⟩
        rw [hs1 (n + 1) hn]; exact unitInterval.le_one _
    choose m hm1 hm2 hm3 using hm
    have hδ : ∃ δ > 0, ∀ i, i + 1 < k → δ ≤ sdist z (p (m i)) := by
      have hf : ∀ N : ℕ, N ≤ k → ∃ δ > 0, ∀ i, i + 1 < N → δ ≤ sdist z (p (m i)) := by
        intro N
        induction N with
        | zero => exact fun _ => ⟨1, one_pos, fun i hi => absurd hi (by omega)⟩
        | succ N ih =>
          intro hN
          obtain ⟨δ, hδ, h⟩ := ih (by omega)
          by_cases h1 : N = 0
          · exact ⟨δ, hδ, fun i hi => absurd hi (by omega)⟩
          · have h2 := N38_1Fin.sdist_pos (hm3 (N - 1) (by omega)).symm
            refine ⟨min δ _, lt_min hδ h2, fun i hi => ?_⟩
            by_cases h3 : i = N - 1
            · rw [h3]; exact min_le_right _ _
            · exact (min_le_left _ _).trans (h i (by omega))
      exact hf k le_rfl
    obtain ⟨δ, hδ, hd⟩ := hδ
    refine ⟨δ, hδ, fun n => if n % 2 = 0 then s (n / 2) else m (n / 2), monotone_nat_of_le_succ fun n => ?_,
      fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
      · have e1 : (2 * c) % 2 = 0 := by omega
        have e2 : ¬ (2 * c + 1) % 2 = 0 := by omega
        have e3 : 2 * c / 2 = c := by omega
        have e4 : (2 * c + 1) / 2 = c := by omega
        simp only [e1, e2, e3, e4, ite_true, ite_false]
        exact hm1 c
      · have e1 : (2 * c + 1 + 1) % 2 = 0 := by omega
        have e2 : ¬ (2 * c + 1) % 2 = 0 := by omega
        have e3 : (2 * c + 1 + 1) / 2 = c + 1 := by omega
        have e4 : (2 * c + 1) / 2 = c := by omega
        simp only [e1, e2, e3, e4, ite_true, ite_false]
        exact hm2 c
    · have e1 : (2 * i) % 2 = 0 := by omega
      have e3 : 2 * i / 2 = i := by omega
      simp only [e1, e3, ite_true]
      rw [hsk i hi]; exact ht _
    · have e2 : ¬ (2 * i + 1) % 2 = 0 := by omega
      have e4 : (2 * i + 1) / 2 = i := by omega
      simp only [e2, e4, ite_false]
      exact hd i hi

/-- The disk path is constant on no interval. -/
theorem tip_moves {W : Angle} (hA : AllGen W) {a b : ℝ≥0} (hab : a < b) (z : ℂ) :
    ∃ m ∈ Icc a b, radialTip W m ≠ z := by
  by_contra! h
  have hA' := N28_1Fin.allGen_shift hA a
  obtain ⟨s, hs, hsD⟩ := N20_1.exists_interior_tip hA'.cont (tsub_pos_of_lt hab) (hA'.gen0 _)
  have hg := hA.gen0 a
  have h1 := tip_split hA (le_self_add : a ≤ a + s)
  rw [add_tsub_cancel_left, h _ ⟨le_self_add, by
    have := add_le_add_right hs.2 a
    rwa [add_tsub_cancel_of_le hab.le] at this⟩] at h1
  have h2 := hg.2.2.1.mapsTo hsD
  rw [← h1, ← h a ⟨le_rfl, hab.le⟩] at h2
  have h3 := radialInv_circle_mem_frontier hA.cont hg (z := cis (W a)) (mem_sphere_zero_iff_norm.2 (norm_cis _))
  rw [(RadGen.isOpen_radialDomain (RadSew.contW hA.cont a)).frontier_eq] at h3
  exact h3.2 h2

end IGBlueprint.Lib.N38_6Fin
