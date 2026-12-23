import IGBlueprint.Lib.N30_3FinPl
import IGBlueprint.Lib.N30_3FinLi
import LQGMetric.Field.MarkovGermVer3A

/-!
# Node 30.5: costs of plates along increasing sets

`plane_one`: in the plane there are functions of small energy which are one near a given compact set. `cost_shift`:
hence the cost in the plane does not change if one integer is added to all values. `tail`: two increasing sequences of
plates which have the same functions from some stage on have the same bounded costs and the same limits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N30_5FinMov

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovGermVer
  QuantumZipper QuantumZipper.K3

variable {U : Window} {m m' : ℕ}

/-! ### The plane -/

/-- **Functions of small energy which are one near a compact set.** -/
theorem plane_one (hU : U = ⊤) {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : zsSub (U : Set ℂ), (∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ.1 y = 1) ∧ ‖gd (up χ)‖ ≤ ε := by
  subst hU
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
  set r : ℝ := max r₀ 1 with hr
  have hr1 : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  have ht : Tendsto (fun R : ℝ => (2 * π)⁻¹ * (2 * π * logCutoffConst ^ 2 / Real.log (R / (2 * r)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => Real.log (R / (2 * r))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
    simpa using (h1.const_div_atTop (2 * π * logCutoffConst ^ 2)).const_mul (2 * π)⁻¹
  obtain ⟨R, hR1, hR2⟩ := ((ht.eventually (ge_mem_nhds (pow_pos hε 2))).and (eventually_gt_atTop (2 * r))).exists
  refine ⟨⟨logInf r R, logInf_mem_zeroSpace hr1 hR2⟩, fun x hx => ?_, ?_⟩
  · have h1 : ‖x‖ < 2 * r := by
      have h2 := hr₀ hx
      rw [mem_ball_zero_iff] at h2
      linarith [le_max_left r₀ 1]
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with y hy
    exact logInf_eq_one hr1 hR2 (le_of_lt hy)
  · refine le_of_sq_le_sq ?_ hε.le
    rw [norm_gd_sq]
    refine le_trans ?_ hR1
    show (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ (logInf r R) z‖ ^ 2 ≤ _
    exact mul_le_mul_of_nonneg_left (integral_norm_fderiv_logInf_sq_le hr1 hR2) (by positivity)

/-! ### Plates -/

variable {E E' : Plates m} {a a' : Charges m} {g : ℂ → ℝ}

/-- A plate as an element of the energy space. -/
def pz (hg : plateValues U E a g) : zsSub (U : Set ℂ) := ⟨g, hg.1, hg.2.1, hg.2.2.1⟩

theorem plate_near (hg : plateValues U E a g) {i : Fin m} {x : ℂ} (hx : x ∈ E i) : ∀ᶠ y in 𝓝 x, g y = a i := by
  obtain ⟨V, h1, h2, h3⟩ := hg.2.2.2 i
  filter_upwards [h1.mem_nhds (h2 hx)] with y hy using h3 hy

theorem plate_mono (h : ∀ i, E i ⊆ E' i) (hg : plateValues U E' a g) : plateValues U E a g :=
  N30_3Fin.plateValues_of (pz hg) fun i _ hx => plate_near hg (h i hx)

theorem cost_le (hg : plateValues U E a g) : plateCost U E a ≤ energy (points U) g := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  exact (sq_nonneg _).trans_eq (N30_3FinPl.energy_gd (pz hf)).symm

/-- **One integer added to all values**, in the plane. -/
theorem plate_shift (hU : U = ⊤) (hE : ∀ i, IsCompact (E i)) {c : ℤ} (h : ∀ i, (E i).Nonempty → a i = a' i + c)
    (hg : plateValues U E a' g) {ε : ℝ} (hε : 0 < ε) :
    ∃ g', plateValues U E a g' ∧ energy (points U) g' ≤ energy (points U) g + ε := by
  set s : ℝ := ‖gd (up (pz hg))‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  set δ : ℝ := min 1 (ε / (2 * s + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨χ, h1, h2⟩ := plane_one hU (isCompact_iUnion hE) (ε := δ / (|(c : ℝ)| + 1)) (by positivity)
  refine ⟨(pz hg + (c : ℝ) • χ).1, N30_3Fin.plateValues_of _ fun i x hx => ?_, ?_⟩
  · filter_upwards [plate_near hg hx, h1 x (mem_iUnion.2 ⟨i, hx⟩)] with y h3 h4
    show g y + (c : ℝ) * χ.1 y = a i
    rw [h3, h4, h i ⟨x, hx⟩]; push_cast; ring
  · rw [N30_3FinPl.energy_gd (U := U), show energy (points U) g = s ^ 2 from N30_3FinPl.energy_gd (pz hg)]
    have h3 : gd (up (pz hg + (c : ℝ) • χ)) = gd (up (pz hg)) + (c : ℝ) • gd (up χ) := by
      have e1 : up (pz hg + (c : ℝ) • χ) = up (pz hg) + (c : ℝ) • up χ := rfl
      rw [e1, map_add, map_smul]
    have h4 : ‖(c : ℝ) • gd (up χ)‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |(c : ℝ)| * ‖gd (up χ)‖ ≤ |(c : ℝ)| * (δ / (|(c : ℝ)| + 1)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = |(c : ℝ)| / (|(c : ℝ)| + 1) * δ := by ring
        _ ≤ 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ0.le
          rw [div_le_one (by positivity)]; linarith
        _ = δ := one_mul _
    have h5 : ‖gd (up (pz hg + (c : ℝ) • χ))‖ ≤ s + δ := by
      rw [h3]; exact (norm_add_le _ _).trans (by linarith)
    have h6 : δ * (2 * s + 1) ≤ ε := by
      have := min_le_right 1 (ε / (2 * s + 1))
      rw [← hδ, le_div_iff₀ (by positivity)] at this
      exact this
    have h7 : δ ≤ 1 := min_le_left _ _
    calc ‖gd (up (pz hg + (c : ℝ) • χ))‖ ^ 2 ≤ (s + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      _ ≤ s ^ 2 + ε := by nlinarith

theorem cost_shift_le (hU : U = ⊤) (hE : ∀ i, IsCompact (E i)) {c : ℤ} (h : ∀ i, (E i).Nonempty → a i = a' i + c)
    (hex : ∃ g, plateValues U E a' g) : plateCost U E a ≤ plateCost U E a' := by
  obtain ⟨g₀, hg₀⟩ := hex
  refine le_csInf ⟨_, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g', h1, h2⟩ := plate_shift hU hE h hg hε
  exact (cost_le h1).trans h2

/-- **The cost in the plane does not see a common integer.** -/
theorem cost_shift (hU : U = ⊤) (hE : ∀ i, IsCompact (E i)) {c : ℤ} (h : ∀ i, (E i).Nonempty → a i = a' i + c) :
    ((∃ g, plateValues U E a g) ↔ ∃ g, plateValues U E a' g) ∧
      ((∃ g, plateValues U E a' g) → plateCost U E a = plateCost U E a') := by
  have h' : ∀ i, (E i).Nonempty → a' i = a i + (-c : ℤ) := fun i hi => by rw [h i hi]; ring
  have e1 : (∃ g, plateValues U E a g) → ∃ g, plateValues U E a' g := fun ⟨g, hg⟩ =>
    (plate_shift hU hE h' hg one_pos).imp fun _ h => h.1
  have e2 : (∃ g, plateValues U E a' g) → ∃ g, plateValues U E a g := fun ⟨g, hg⟩ =>
    (plate_shift hU hE h hg one_pos).imp fun _ h => h.1
  exact ⟨⟨e1, e2⟩, fun hex => le_antisymm (cost_shift_le hU hE h hex) (cost_shift_le hU hE h' (e2 hex))⟩

/-! ### Increasing sequences -/

section Tail

variable {F : ℕ → Plates m} {F' : ℕ → Plates m'} {b : Charges m} {b' : Charges m'} {N : ℕ}

theorem tail_le (hF : ∀ i, Monotone fun j => F j i) (hN : ∀ j ≥ N, (∃ g, plateValues U (F' j) b' g) →
      (∃ g, plateValues U (F j) b g) ∧ plateCost U (F j) b = plateCost U (F' j) b')
    (h : finiteCost U F' b') : finiteCost U F b ∧ limitingCost U F b ≤ limitingCost U F' b' := by
  have hex : ∀ j, ∃ g, plateValues U (F j) b g := fun j => by
    obtain ⟨g, hg⟩ := (hN (max j N) (le_max_right _ _) (h.1 _)).1
    exact ⟨g, plate_mono (fun i => hF i (le_max_left j N)) hg⟩
  have hle : ∀ j, plateSeq U F b j ≤ limitingCost U F' b' := fun j => by
    have h1 := hN (max j N) (le_max_right _ _) (h.1 _)
    refine (N30_3FinLi.cost_mono (fun i => hF i (le_max_left j N)) (hex _)).trans ?_
    rw [h1.2]
    exact le_csSup h.2 ⟨_, rfl⟩
  exact ⟨⟨hex, ⟨_, by rintro _ ⟨j, rfl⟩; exact hle j⟩⟩, csSup_le (range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hle j)⟩

/-- **Two increasing sequences with the same costs from some stage on.** -/
theorem tail (hF : ∀ i, Monotone fun j => F j i) (hF' : ∀ i, Monotone fun j => F' j i)
    (hN : ∀ j ≥ N, (∃ g, plateValues U (F j) b g) ↔ ∃ g, plateValues U (F' j) b' g)
    (hC : ∀ j ≥ N, (∃ g, plateValues U (F' j) b' g) → plateCost U (F j) b = plateCost U (F' j) b') :
    (finiteCost U F b ↔ finiteCost U F' b') ∧ (finiteCost U F' b' → limitingCost U F b = limitingCost U F' b') := by
  have h1 := fun h => tail_le (N := N) hF (fun j hj h => ⟨(hN j hj).2 h, hC j hj h⟩) h
  have h2 := fun h => tail_le (N := N) hF' (fun j hj h => ⟨(hN j hj).1 h, (hC j hj ((hN j hj).1 h)).symm⟩) h
  exact ⟨⟨fun h => (h2 h).1, fun h => (h1 h).1⟩, fun h => le_antisymm (h1 h).2 (h2 (h1 h).1).2⟩

end Tail

end IGBlueprint.Lib.N30_5FinMov
