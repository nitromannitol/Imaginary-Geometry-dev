import IGBlueprint.Lib.N10_10FinPath
import IGBlueprint.Lib.N10_9FinSp

/-!
# Node 10.10: long paths are rare

`long_bound`: if each finite set of `n` sites is bad with probability at most `θ ^ n` and `θ < 1/16`, then a long path to a column has an exponentially
small probability. `sp_of_sparse`, `sp_vertex`: from the bad steps to the bad vertices.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_10Fin

open IGBlueprint IGBlueprint.Lib.N10_9Fin

/-- One word. -/
theorem word_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → BadMask} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hB : Sp P (ρ ^ 2) fun s ω => B ω s = true) (y : Site) (w : List (Fin 4)) :
    P {ω | Ok (B ω) y w ∧ (verts y w).Nodup} ≤ ENNReal.ofReal (ρ ^ w.length) := by
  rcases eq_empty_or_nonempty {ω | Ok (B ω) y w ∧ (verts y w).Nodup} with he | ⟨ω₀, h2, h3⟩
  · rw [he, measure_empty]; exact zero_le
  · have hn := bads_nodup h3
    have hc := ok_count h2
    refine (measure_mono fun ω hω => ?_).trans ((hB (bads y w).toFinset).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact fun s hs => ok_bads hω.1 s (List.mem_toFinset.1 hs)
    · rw [List.toFinset_card_of_nodup hn, ← pow_mul]
      exact pow_le_pow_of_le_one h0 h1 (by omega)

/-- All words of one length. -/
theorem length_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → BadMask} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hB : Sp P (ρ ^ 2) fun s ω => B ω s = true) (j : ℤ) (n : ℕ) :
    P {ω | ∃ (h : ℕ) (w : List (Fin 4)), w.length = n ∧ Ok (B ω) (j, h) w ∧ (verts (j, h) w).Nodup} ≤
      ENNReal.ofReal ((n + 1) * (4 * ρ) ^ n) := by
  have hsub : {ω | ∃ (h : ℕ) (w : List (Fin 4)), w.length = n ∧ Ok (B ω) (j, h) w ∧ (verts (j, h) w).Nodup} ⊆
      ⋃ h ∈ Finset.range (n + 1), ⋃ f ∈ (Finset.univ : Finset (Fin n → Fin 4)),
        {ω | Ok (B ω) (j, h) (List.ofFn f) ∧ (verts (j, h) (List.ofFn f)).Nodup} := by
    rintro ω ⟨h, w, rfl, h2, h3⟩
    refine mem_iUnion₂.2 ⟨h, Finset.mem_range.2 (Nat.lt_succ_of_le (ok_height h2)), mem_iUnion₂.2 ⟨w.get, Finset.mem_univ _, ?_⟩⟩
    show Ok _ _ _ ∧ _
    rw [List.ofFn_get]
    exact ⟨h2, h3⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun h _ =>
    (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun f _ => (word_bound h0 h1 hB (j, h) (List.ofFn f)).trans
      (by rw [List.length_ofFn]))).trans (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  congr 2
  · rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]
  · rw [ENNReal.ofReal_pow (by norm_num)]
    push_cast
    norm_num

/-- **Long paths are rare.** -/
theorem long_bound {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 16) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → BadMask}, (Sp P θ fun s ω => B ω s = true) →
      ∀ (j : ℤ) (m : ℕ), P {ω | Long (B ω) j m} ≤ ENNReal.ofReal (C * Real.exp (-c * m)) := by
  set ρ := √θ with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 h0
  have hρ2 : ρ ^ 2 = θ := Real.sq_sqrt h0.le
  have hρ1 : ρ < 1 / 4 := by nlinarith
  set s := √(4 * ρ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 4 * ρ := Real.sq_sqrt (by positivity)
  have hs1 : s < 1 := by nlinarith
  obtain ⟨K, hK⟩ := (tendsto_self_mul_const_pow_of_lt_one hs0.le hs1).bddAbove_range
  have hK0 : 0 ≤ K := by simpa using hK ⟨0, rfl⟩
  have hKn : ∀ n : ℕ, ((n : ℝ) + 1) * (4 * ρ) ^ n ≤ (K + 1) * s ^ n := fun n => by
    have h2 : (n : ℝ) * s ^ n ≤ K := hK ⟨n, rfl⟩
    have h3 : s ^ n ≤ 1 := pow_le_one₀ hs0.le hs1.le
    rw [← hs2, ← pow_mul, mul_comm 2 n, pow_mul, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h1s : 0 < 1 - s := by linarith
  refine ⟨(K + 1) / (1 - s), -Real.log s, by positivity, by linarith [Real.log_neg hs0 hs1], fun {Ω} _ {P B} hB j m => ?_⟩
  have hB' : Sp P (ρ ^ 2) fun s ω => B ω s = true := by rwa [hρ2]
  have hsub : {ω | Long (B ω) j m} ⊆ ⋃ n : ℕ, {ω | ∃ (h : ℕ) (w : List (Fin 4)), w.length = m + n ∧
      Ok (B ω) (j, h) w ∧ (verts (j, h) w).Nodup} := by
    rintro ω ⟨h, w, h2, h3, h4⟩
    exact mem_iUnion.2 ⟨w.length - m, h, w, by omega, h3, h4⟩
  have hsum : HasSum (fun n : ℕ => (K + 1) * s ^ m * s ^ n) ((K + 1) * s ^ m * (1 - s)⁻¹) :=
    (hasSum_geometric_of_lt_one hs0.le hs1).mul_left _
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n =>
    (length_bound hρ0.le (by linarith) hB' j (m + n)).trans (ENNReal.ofReal_le_ofReal (?_ : _ ≤ (K + 1) * s ^ m * s ^ n))).trans
      (le_of_eq ?_)))
  · rw [mul_assoc, ← pow_add]
    exact hKn (m + n)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]
    congr 1
    have e : Real.exp (- -Real.log s * m) = s ^ m := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hs0]
    rw [e]
    ring

/-! ### From steps to vertices -/

theorem sp_of_sparse {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {q : ℝ} {U : ι → Ω → Prop}
    (h : Sparse P q U) : Sp P q U := fun S => by
  have h1 := h S.card (fun i => (S.equivFin.symm i : ι)) fun a b hab => S.equivFin.symm.injective (Subtype.ext hab)
  have e : {ω | ∀ i, U (S.equivFin.symm i : ι) ω} = {ω | ∀ i ∈ S, U i ω} := ext fun ω =>
    ⟨fun H i hi => by have := H (S.equivFin ⟨i, hi⟩); rwa [Equiv.symm_apply_apply] at this,
      fun H i => H _ (S.equivFin.symm i).2⟩
  rw [e] at h1
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h1

theorem sp_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {U : Site → Ω → Prop} (h : Sp P q U) :
    Sp P q (fun (z : Site) ω => U (z.1 - 1, z.2) ω) := fun S => by
  have hi : Function.Injective fun z : Site => ((z.1 - 1, z.2) : Site) := fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    exact Prod.ext (by omega) h2
  have h1 := h (S.image fun z : Site => ((z.1 - 1, z.2) : Site))
  rw [Finset.card_image_of_injective _ hi] at h1
  exact (measure_mono fun ω hω z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hω x hx).trans h1

/-- **The bad vertices.** One step accounts for at most two of them. -/
theorem sp_vertex {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {q : ℝ} (hq : 0 < q)
    (hq1 : 2 * √q < 1 / 16) {U : Site → Ω → Prop} (h : Sparse P q U) :
    Sp P (2 * √q) fun (z : Site) ω => ∃ j ∈ ({z.1 - 1, z.1} : Set ℤ), U (j, z.2) ω := by
  have h1 : Sp P (√q ^ 2) U := by rw [Real.sq_sqrt hq.le]; exact sp_of_sparse h
  refine (Sp.union (Real.sqrt_nonneg q) (by linarith) (sp_shift h1) h1).mono (by positivity) le_rfl
    (.of_forall fun ω z => ?_)
  rintro ⟨j, rfl | rfl, H⟩
  · exact Or.inl H
  · exact Or.inr H

end IGBlueprint.Lib.N10_10Fin
