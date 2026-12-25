import MoT.S04L6F
import MoT.S04L6D
import MoT.S10Se

/-!
# 4.L6, part G: no mass of the approximations at the insertion (text: "no mass is lost in the punctured limit in probability")
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04L6

open MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03S2 MoT.S10

variable {γ α : ℝ}

/-- The density of the field with an insertion against the lateral one. -/
theorem dens_ins (hγ : 0 < γ) (α : ℝ) (X : C(ℝ, ℝ)) (j : ℕ) : ∃ x₀ ∈ Icc (-(j : ℝ) - 3) (-j + 1), ∀ (Y : HField) (s t : ℝ), j ≤ s → Adm s j t →
    ENNReal.ofReal (lenDens γ (insF hWin α (X, Y)) s t) ≤
      ENNReal.ofReal (Real.exp (γ / 2 * (X x₀ + (α * j + 3 * |α|)))) * ENNReal.ofReal (lenDens γ Y s t) := by
  obtain ⟨x₀, h₀, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : -(j : ℝ) - 3 ≤ -j + 1)) X.continuous.continuousOn
  refine ⟨x₀, h₀, fun Y s t hs ht => ?_⟩
  set M := X x₀ + (α * j + 3 * |α|) with hM
  have hl : LocallyIntegrableOn (uu (-α) X) (points hWin) := loc_cont ((cont_uu _ _).mono fun z hz => half_nz hz)
  have h1 : ∫ z, uu (-α) X z * edT s t z ≤ M := by
    have i2 : Integrable fun z => M * edT s t z := (int_test (W := hWin) (g := fun _ => M) (loc_cont continuousOn_const) (edT s t))
    have h2 : ∫ z, M * edT s t z = M := by rw [integral_const_mul, edT_integral, mul_one]
    rw [← h2]
    refine integral_mono (int_test hl _) i2 fun z => ?_
    by_cases hz : z ∈ edK s t
    · refine mul_le_mul_of_nonneg_right ?_ (edT_nonneg s t z)
      have hL := log_edK hs ht hz
      have h3 : X (Real.log ‖z‖) ≤ X x₀ := hx hL
      have h4 : -α * (Real.log ‖z‖ + j) ≤ |α| * 3 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hL.1], by linarith [hL.2]⟩) (abs_nonneg _)
      show X (Real.log ‖z‖) + -α * Real.log ‖z‖ ≤ M
      rw [hM]; linarith
    · simp only [edT_zero hz, mul_zero, le_refl]
  have e : ∀ g : HField, lenDens γ g s t = Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * g (edT s t)) := fun _ => rfl
  have e2 : insF hWin α (X, Y) (edT s t) = Y (edT s t) + ∫ z, uu (-α) X z * edT s t z := by
    rw [← reg_apply hl]; rfl
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, e, e, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_left_comm, ← Real.exp_add (γ / 2 * M)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ / 2 by linarith)
  linarith

/-- **Moments of the pieces of the approximations, uniformly in the scale.** -/
theorem apx_moment (hγ : γ ∈ Ioo 0 2) (α : ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (j : ℕ) (A : Set ℝ), j ≤ s → MeasurableSet A → (∀ t ∈ A, Adm s j t) →
      ∫⁻ h, apx γ s A h ^ p ∂modelH α ≤
        ENNReal.ofReal (C * Real.exp ((-(p * (γ / 2) * (Q γ - α)) + p ^ 2 * (γ / 2) ^ 2) * j)) := by
  have h0 := hγ.1
  obtain ⟨C, hC, h1⟩ := lat_apx γ
  obtain ⟨D, hD, h2⟩ := lintegral_wW zero_le_two (p * (γ / 2))
  refine ⟨D * (Real.exp (p * (γ / 2) * (3 * |α|)) * C ^ p), by positivity, fun s j A hs mA hA => ?_⟩
  have L := ins_law_H α
  rw [← L.2]
  refine (lintegral_map_le _ L.1).trans ?_
  have key : ∀ (X : C(ℝ, ℝ)) (Y : HField), apx γ s A (insF hWin α (X, Y)) ^ p ≤
      wW (p * (γ / 2)) j X * (ENNReal.ofReal (Real.exp (p * (γ / 2) * (α * j + 3 * |α|))) * apx γ s A Y ^ p) := fun X Y => by
    obtain ⟨x₀, hx₀, h⟩ := dens_ins h0 α X j
    have a1 : apx γ s A (insF hWin α (X, Y)) ≤ ENNReal.ofReal (Real.exp (γ / 2 * (X x₀ + (α * j + 3 * |α|)))) * apx γ s A Y := by
      unfold apx
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' mA fun t ht => h Y s t hs (hA t ht)
    refine (ENNReal.rpow_le_rpow a1 hp.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [show γ / 2 * (X x₀ + (α * j + 3 * |α|)) * p = p * (γ / 2) * X x₀ + p * (γ / 2) * (α * j + 3 * |α|) by ring, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' (le_wW _ X hx₀) le_rfl
  have fin : ∀ X : C(ℝ, ℝ), wW (p * (γ / 2)) j X ≠ ⊤ := fun X => by
    unfold wW
    exact (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨wS_lt_top _ _ _, wS_lt_top _ _ _⟩,
      ENNReal.add_lt_top.2 ⟨wS_lt_top _ _ _, wS_lt_top _ _ _⟩⟩).ne
  refine (lintegral_prod_le _).trans ?_
  calc _ ≤ ∫⁻ X, wW (p * (γ / 2)) j X * (ENNReal.ofReal (Real.exp (p * (γ / 2) * (α * j + 3 * |α|))) *
        ENNReal.ofReal ((C * Real.exp (-(1 + γ ^ 2 / 4) * j)) ^ p)) ∂radLaw 2 := by
        refine lintegral_mono fun X => (lintegral_mono fun Y => key X Y).trans ?_
        rw [lintegral_const_mul' _ _ (fin X), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (h1 s j A p hs mA hA hp hp'))
    _ ≤ ENNReal.ofReal (D * Real.exp ((p * (γ / 2)) ^ 2 * 2 / 2 * j)) * (ENNReal.ofReal (Real.exp (p * (γ / 2) * (α * j + 3 * |α|))) *
        ENNReal.ofReal ((C * Real.exp (-(1 + γ ^ 2 / 4) * j)) ^ p)) := by
        rw [lintegral_mul_const _ (measurable_wW _ _)]
        exact mul_le_mul' (h2 j) le_rfl
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul,
          show D * Real.exp ((p * (γ / 2)) ^ 2 * 2 / 2 * j) * (Real.exp (p * (γ / 2) * (α * j + 3 * |α|)) *
            (C ^ p * Real.exp (-(1 + γ ^ 2 / 4) * j * p))) = D * C ^ p * (Real.exp ((p * (γ / 2)) ^ 2 * 2 / 2 * j) *
            Real.exp (p * (γ / 2) * (α * j + 3 * |α|)) * Real.exp (-(1 + γ ^ 2 / 4) * j * p)) by ring, ← Real.exp_add, ← Real.exp_add,
          show D * (Real.exp (p * (γ / 2) * (3 * |α|)) * C ^ p) * Real.exp ((-(p * (γ / 2) * (Q γ - α)) + p ^ 2 * (γ / 2) ^ 2) * j) =
            D * C ^ p * (Real.exp (p * (γ / 2) * (3 * |α|)) * Real.exp ((-(p * (γ / 2) * (Q γ - α)) + p ^ 2 * (γ / 2) ^ 2) * j)) by ring,
          ← Real.exp_add]
        congr 2
        unfold Q QuantumZipper.Qc
        field_simp
        ring

/-- The pieces: shells for `j < J`, the disk for `j = J`. -/
def piece (J j : ℕ) : Set ℝ := if j < J then {t | |t| ≤ Real.exp (-j) ∧ Real.exp (-(j + 1)) ≤ |t|} else {t | |t| ≤ Real.exp (-j)}

theorem measurableSet_piece (J j : ℕ) : MeasurableSet (piece J j) := by
  unfold piece
  split_ifs
  · exact (measurableSet_le measurable_id.abs measurable_const).inter (measurableSet_le measurable_const measurable_id.abs)
  · exact measurableSet_le measurable_id.abs measurable_const

theorem piece_cover {n J : ℕ} (h : n ≤ J) : Ioo (-Real.exp (-n)) (Real.exp (-n)) ⊆ ⋃ i ∈ Finset.range (J + 1 - n), piece J (n + i) := by
  intro t ht
  have ht1 : |t| < Real.exp (-n) := abs_lt.2 ht
  suffices H : ∃ j, n ≤ j ∧ j ≤ J ∧ t ∈ piece J j by
    obtain ⟨j, a, b, c⟩ := H
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le a
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) c
  by_cases hJ : |t| ≤ Real.exp (-J)
  · exact ⟨J, h, le_rfl, by unfold piece; rw [ite_eq_right (lt_irrefl _)]; exact hJ⟩
  · have hJ := not_le.1 hJ
    have t0 : 0 < |t| := (Real.exp_pos _).trans hJ
    have l1 : (n : ℝ) < -Real.log |t| := by have := (Real.log_lt_iff_lt_exp t0).2 ht1; linarith
    have l2 : -Real.log |t| < J := by have := (Real.lt_log_iff_exp_lt t0).2 hJ; linarith
    have l0 : 0 ≤ -Real.log |t| := (Nat.cast_nonneg n).trans l1.le
    have f1 := Nat.floor_le l0
    have f2 := Nat.lt_floor_add_one (-Real.log |t|)
    have hlt : ⌊-Real.log |t|⌋₊ < J := by exact_mod_cast f1.trans_lt l2
    refine ⟨⌊-Real.log |t|⌋₊, Nat.le_floor l1.le, hlt.le, ?_⟩
    unfold piece
    rw [ite_eq_left hlt]
    exact ⟨(Real.log_le_iff_le_exp t0).1 (by linarith), (Real.le_log_iff_exp_le t0).1 (by linarith)⟩

theorem sum_rpow_le {ι : Type} (S : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) : (∑ i ∈ S, f i) ^ p ≤ ∑ i ∈ S, f i ^ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp').trans (add_le_add_right ih _)

theorem apx_union (γ s : ℝ) (h : HField) {A : Set ℝ} (mA : MeasurableSet A) {B : ℕ → Set ℝ} (mB : ∀ i, MeasurableSet (B i)) {S : Finset ℕ}
    (hA : A ⊆ ⋃ i ∈ S, B i) : apx γ s A h ≤ ∑ i ∈ S, apx γ s (B i) h := by
  have e : ∀ D : Set ℝ, MeasurableSet D → apx γ s D h = volume.withDensity (fun t => ENNReal.ofReal (lenDens γ h s t)) D := fun D mD =>
    (withDensity_apply _ mD).symm
  rw [e A mA, Finset.sum_congr rfl fun i _ => e _ (mB i)]
  exact (measure_mono hA).trans (measure_biUnion_finset_le _ _)

/-- **No mass at the insertion.** -/
theorem no_mass (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) (η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀,
    modelH α {h | ENNReal.ofReal η ≤ ∫⁻ x in Ioo (-δ) δ, ENNReal.ofReal (lenDens γ h s x)} ≤ ENNReal.ofReal η := by
  have h0 := hγ.1
  obtain ⟨p, p0, p1, p2⟩ := small_order (lam := γ / 2) (d := Q γ - α) (w := (γ / 2) ^ 2) (m := 1) (by positivity) (by linarith)
    (by positivity) one_pos
  obtain ⟨C, hC, H⟩ := apx_moment hγ α p0 p1.le
  set θ := -(p * (γ / 2) * (Q γ - α)) + p ^ 2 * (γ / 2) ^ 2 with hθ
  set r := Real.exp θ with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := Real.exp_lt_one_iff.2 p2
  have er : ∀ j : ℕ, Real.exp (θ * j) = r ^ j := fun j => by rw [hr, ← Real.exp_nat_mul, mul_comm]
  have lim : Tendsto (fun n : ℕ => C * r ^ n * (1 - r)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul C).mul_const (1 - r)⁻¹
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (show 0 < η ^ p * η by positivity))).exists
  refine ⟨Real.exp (-n), Real.exp_pos _, n, fun s hs => ?_⟩
  set S := Ioo (-Real.exp (-n)) (Real.exp (-n)) with hS
  have s0 : 0 ≤ s := (Nat.cast_nonneg n).trans hs
  set J := ⌊s⌋₊ with hJ
  have J1 : (J : ℝ) ≤ s := Nat.floor_le s0
  have J2 : s ≤ J + 1 := (Nat.lt_floor_add_one s).le
  have nJ : n ≤ J := Nat.le_floor hs
  have adm : ∀ i ∈ Finset.range (J + 1 - n), ∀ t ∈ piece J (n + i), Adm s (n + i) t := fun i hi t ht => by
    have hi := Finset.mem_range.1 hi
    unfold piece at ht
    split_ifs at ht with hlt
    · exact ⟨ht.1, Or.inl ht.2⟩
    · have : n + i = J := by omega
      rw [this] at ht ⊢
      exact ⟨ht, Or.inr J2⟩
  have m1 : ∫⁻ h, apx γ s S h ^ p ∂modelH α ≤ ENNReal.ofReal (η ^ p * η) := by
    calc _ ≤ ∫⁻ h, ∑ i ∈ Finset.range (J + 1 - n), apx γ s (piece J (n + i)) h ^ p ∂modelH α := by
          refine lintegral_mono fun h => ?_
          refine (ENNReal.rpow_le_rpow (apx_union γ s h measurableSet_Ioo (fun i => measurableSet_piece J (n + i)) (piece_cover nJ)) p0.le).trans ?_
          exact sum_rpow_le _ _ p0 p1.le
      _ = ∑ i ∈ Finset.range (J + 1 - n), ∫⁻ h, apx γ s (piece J (n + i)) h ^ p ∂modelH α :=
          lintegral_finsetSum _ fun i _ => (measurable_apx γ s _).pow_const p
      _ ≤ ∑ i ∈ Finset.range (J + 1 - n), ENNReal.ofReal (C * r ^ n * r ^ i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : ((n + i : ℕ) : ℝ) ≤ s := by
            have := Finset.mem_range.1 hi
            exact (Nat.cast_le.2 (by omega : n + i ≤ J)).trans J1
          refine (H s (n + i) _ hle (measurableSet_piece J _) (adm i hi)).trans (le_of_eq ?_)
          rw [er, pow_add, mul_assoc]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range (J + 1 - n), C * r ^ n * r ^ i) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ hn.le)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := (summable_geometric_of_lt_one r0.le r1).sum_le_tsum (Finset.range (J + 1 - n)) fun i _ => by positivity
          rwa [tsum_geometric_of_lt_one r0.le r1] at this
  have hηp : ENNReal.ofReal (η ^ p) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc _ ≤ modelH α {h | ENNReal.ofReal (η ^ p) ≤ apx γ s S h ^ p} := by
        refine measure_mono fun h hh => ?_
        show ENNReal.ofReal (η ^ p) ≤ apx γ s S h ^ p
        rw [← ENNReal.ofReal_rpow_of_pos hη]
        exact ENNReal.rpow_le_rpow hh p0.le
    _ ≤ (∫⁻ h, apx γ s S h ^ p ∂modelH α) / ENNReal.ofReal (η ^ p) :=
        meas_ge_le_lintegral_div ((measurable_apx γ s S).pow_const p).aemeasurable hηp ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (η ^ p * η) / ENNReal.ofReal (η ^ p) := ENNReal.div_le_div_right m1 _
    _ = ENNReal.ofReal η := by
        rw [ENNReal.ofReal_mul (by positivity), mul_comm, ENNReal.mul_div_cancel_right hηp ENNReal.ofReal_ne_top]

end MoT.S04L6
