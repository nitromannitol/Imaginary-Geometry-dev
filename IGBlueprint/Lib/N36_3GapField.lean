import IGBlueprint.Lib.N36_3Gap

/-!
The gap of each radial probe branch of the bare field is continuous and reaches an end of the circle
at arbitrarily late times: the branch has the radial law by 35.3, and only its force point carries a
weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

theorem radialTarget_law {K : ℝ} {w : Word} {u : ℂ} (hK : 0 < K) (hG : interiorGraph K w u) :
    HasLawOn (w.field K) (radialTarget K w u) (radial K 0 (w.circular K u)) := by
  obtain ⟨ha, -, -, -, hlaw, -⟩ := hG
  have hfst : (diskK K 0 (w.diskConstant K u) (w.circular K u)).map Prod.fst =
      radial K 0 (w.circular K u) := by
    have h := ((Classical.epsilon_spec (p := DiskKernels K 0 (w.diskConstant K u))
      (IGBlueprint.Lib.N21_1Pair.exists_diskKernels_all K 0 (w.diskConstant K u) hK)).2
        (w.circular K u) ha.1).1.1
    rw [zero_div] at h
    exact h
  have hm : AEMeasurable (radialTarget K w u) (w.field K) := hlaw.1.fst
  refine ⟨hm, ?_⟩
  rw [← hfst, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
  rfl

theorem bare_gap_returns {K : ℝ} (hK4 : 4 < K) (hK8 : K < 8) (z : SeedList)
    (hG : ∀ q, interiorGraph K .bare (z q)) :
    ∀ᵐ h ∂Word.bare.field K, ∀ q,
      Continuous (fun s => gapAt (radialTarget K .bare (z q) h) 1 s) ∧
        ∀ s, ∃ t, s ≤ t ∧ (gapAt (radialTarget K .bare (z q) h) 1 t = 0 ∨
          gapAt (radialTarget K .bare (z q) h) 1 t = fullTurn) := by
  refine ae_all_iff.2 fun q => ?_
  have hK : (0 : ℝ) < K := by linarith
  set a := Word.bare.circular K (z q) with ha
  have hlen : a.data.length = 3 := rfl
  set j : a.Idx := ⟨1, by omega⟩ with hj
  have hρj : a.ρ j = K - 6 := by
    change Word.bare.balance K = K - 6
    have h0 : ∀ s, Word.bare.total s = 0 := fun s => by
      cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    simp [Word.balance, h0]
  have hturn : a.turns j = 0 := rfl
  have hw : ∀ i, i ≠ j → a.ρ i = 0 := by
    intro i hi
    have h3 : i.val < 3 := i.isLt
    have h1 : i.val ≠ 1 := fun h => hi (Fin.ext h)
    obtain h | h : i.val = 0 ∨ i.val = 2 := by omega
    · have : i = ⟨0, by omega⟩ := Fin.ext h
      rw [this]; rfl
    · have : i = ⟨2, by omega⟩ := Fin.ext h
      rw [this]; rfl
  have hr := ae_gap_zero_late (μ := 0) hK (hG q).1 j hw (by rw [hρj]; linarith)
    (by rw [hρj]; linarith)
  have hlaw := radialTarget_law hK (hG q)
  rw [← ha, HasLawOn] at hlaw
  rw [← hlaw.2] at hr
  filter_upwards [ae_of_ae_map hlaw.1 hr] with h hh
  set r := radialTarget K .bare (z q) h with hr'
  have hval : ∀ s, gapAt r 1 s = fullTurn - r.gap a j s := by
    intro s
    have h0 : a.offset j = 0 := by simp [CircleWord.offset, hturn]
    have hj1 : j.val = 1 := rfl
    simp only [gapAt, Radial.gap, h0, hj1, add_zero]
    ring
  refine ⟨?_, fun s => ?_⟩
  · simp only [hval]
    exact continuous_const.sub hh.1
  · obtain ⟨t, ht, h0⟩ := hh.2 ⌈s⌉₊
    refine ⟨t, (Nat.le_ceil s).trans ht, Or.inr ?_⟩
    rw [hval, h0, sub_zero]

end IGBlueprint.Lib.N36_3
