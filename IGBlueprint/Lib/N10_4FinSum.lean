import IGBlueprint.Lib.N10_4FinJoin
import IGBlueprint.Lib.N10_4FinCut
import IGBlueprint.Lib.N10_3Fin

/-!
# Node 10.4: small and large disks

`disk_single`: the disk estimate at a protected bank, uniformly over words with at most one mark a side.
`few_large`, `radius_le`: in a cover with `∑ r ^ β ≤ T` only a bounded number of radii are at least `t`,
and all radii are bounded. `small_part`: the disks smaller than `t` cost `t ^ β T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_4Fin

open IGBlueprint
open IGBlueprint.Lib.N10_3Fin (Qd exists_U bdd_U wt_gt ready_U)

/-- **Small disks at a protected bank.** -/
theorem disk_single {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ C ∧ ∀ (w : Word) (s : Side), w.single l r → w.protects k s →
      ∀ x : ℂ, x.im = bankCoord s → ∀ h ∈ Ioo (0 : ℝ) 1,
        (chordal k w).real {c | enters c (ball x h)} ≤ C * h ^ a := by
  obtain ⟨a, C, ha, hC, H⟩ := N9_3Fin.disk_side hk (B := |l| + |r|) (by positivity)
  refine ⟨min a 1, max C 1, by positivity, min_le_right _ _, le_max_right _ _,
    fun w s hw hp x hx h hh => ?_⟩
  obtain ⟨l', r', y, h1, h2, hy, h3, h4⟩ := exists_U hk.1 hw
  have hB := bdd_U hl hr h1 h2 hy
  have h5 := H _ s.opp (ready_U (wt_gt hl h1) (wt_gt hr h2) hy.1 hy.2)
    (fun z hz => (le_abs_self _).trans (hB.abs _ z hz))
    (fun z hz => by rw [N9_3Fin.opp_opp, ← h4 s z hz]; exact hp z hz)
    x (by rw [N9_3Fin.opp_opp]; exact hx) h hh
  rw [h3]
  refine h5.trans ?_
  have h6 : h ^ a ≤ h ^ min a 1 := Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le (min_le_left _ _)
  have h7 : 0 ≤ h ^ a := (Real.rpow_pos_of_pos hh.1 _).le
  exact mul_le_mul (le_max_left _ _) h6 h7 (by positivity)

variable {S : Set ℂ} {r : ℂ → ℝ} {β T : ℝ}

/-- **Few radii are large.** -/
theorem few_large (hr : ∀ y ∈ S, 0 < r y) (hβ : 0 < β) (hsum : Summable fun y : S => r y ^ β)
    (hT : ∑' y : S, r y ^ β ≤ T) {t : ℝ} (ht : 0 < t) :
    ∃ F : Finset ℂ, (∀ y ∈ S, t ≤ r y → y ∈ F) ∧ ↑F ⊆ S ∧ (F.card : ℝ) * t ^ β ≤ T := by
  have htβ : 0 < t ^ β := Real.rpow_pos_of_pos ht _
  have key : ∀ F : Finset ℂ, ↑F ⊆ {y ∈ S | t ≤ r y} → (F.card : ℝ) * t ^ β ≤ T := by
    intro F hF
    refine le_trans ?_ hT
    calc (F.card : ℝ) * t ^ β = ∑ _y ∈ F, t ^ β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ F, r y ^ β := Finset.sum_le_sum fun y hy =>
          Real.rpow_le_rpow ht.le (hF hy).2 hβ.le
      _ = ∑ y ∈ F.subtype (· ∈ S), r y ^ β :=
          (Finset.sum_subtype_of_mem (fun y => r y ^ β) fun y hy => (hF hy).1).symm
      _ ≤ _ := hsum.sum_le_tsum _ fun y _ => (Real.rpow_pos_of_pos (hr y y.2) _).le
  have hfin : {y ∈ S | t ≤ r y}.Finite := by
    by_contra hn
    obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq hn (⌊T / t ^ β⌋₊ + 1)
    have h1 := key F hF
    rw [← le_div_iff₀ htβ, hc] at h1
    have h2 := Nat.lt_floor_add_one (T / t ^ β)
    push_cast at h1
    linarith
  refine ⟨hfin.toFinset, fun y hy h => hfin.mem_toFinset.2 ⟨hy, h⟩, fun y hy => ?_, ?_⟩
  · exact (hfin.mem_toFinset.1 hy).1
  · exact key _ (by rw [hfin.coe_toFinset])

theorem radius_le (hr : ∀ y ∈ S, 0 < r y) (hβ : 0 < β) (hsum : Summable fun y : S => r y ^ β)
    (hT : ∑' y : S, r y ^ β ≤ T) {y : ℂ} (hy : y ∈ S) : r y ≤ T ^ (1 / β) := by
  have h1 : r y ^ β ≤ T := le_trans (hsum.le_tsum ⟨y, hy⟩ fun j _ =>
    (Real.rpow_pos_of_pos (hr j j.2) _).le) hT
  have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (hr y hy) _).le h1 (z := 1 / β) (by positivity)
  rwa [← Real.rpow_mul (hr y hy).le, mul_one_div_cancel hβ.ne', Real.rpow_one] at h2

/-- **The small disks.** -/
theorem small_part (hr : ∀ y ∈ S, 0 < r y) (hβ : 0 < β) (hsum : Summable fun y : S => r y ^ β)
    (hT : ∑' y : S, r y ^ β ≤ T) {t : ℝ} :
    ∑' y : {y ∈ S | r y < t}, ENNReal.ofReal (r y ^ (β + β)) ≤ ENNReal.ofReal (t ^ β * T) := by
  by_cases ht : 0 < t
  swap
  · have : IsEmpty {y ∈ S | r y < t} := ⟨fun y => ht ((hr y y.2.1).trans y.2.2)⟩
    rw [tsum_empty]; exact zero_le
  have htβ : 0 ≤ t ^ β := (Real.rpow_pos_of_pos ht _).le
  calc ∑' y : {y ∈ S | r y < t}, ENNReal.ofReal (r y ^ (β + β))
      ≤ ∑' y : {y ∈ S | r y < t}, ENNReal.ofReal (t ^ β * r y ^ β) := by
        refine ENNReal.summable.tsum_le_tsum (fun y => ENNReal.ofReal_le_ofReal ?_) ENNReal.summable
        have h0 := hr y y.2.1
        rw [Real.rpow_add h0]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le y.2.2.le hβ.le)
          (Real.rpow_pos_of_pos h0 _).le
    _ ≤ ∑' y : S, ENNReal.ofReal (t ^ β * r y ^ β) :=
        ENNReal.tsum_mono_subtype (fun y => ENNReal.ofReal (t ^ β * r y ^ β)) (sep_subset _ _)
    _ = ENNReal.ofReal (∑' y : S, t ^ β * r y ^ β) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun y : S =>
          mul_nonneg htβ (Real.rpow_pos_of_pos (hr y y.2) _).le) (hsum.mul_left _)).symm
    _ ≤ _ := by
        rw [tsum_mul_left]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT htβ)

end IGBlueprint.Lib.N10_4Fin
