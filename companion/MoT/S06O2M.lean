import MoT.S06O2B

/-!
# O2, part M: measurability, sums, translations, the field to the left of a cut
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O2

/-! ## Measurability -/

theorem icc_sub_of_rat {S : Set ℝ} (hS : IsClosed S) {a b : ℝ} (hab : a < b)
    (h : ∀ q : ℚ, (q : ℝ) ∈ Icc a b → (q : ℝ) ∈ S) : Icc a b ⊆ S := by
  have h1 : Ioo a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  rw [← closure_Ioo hab.ne]
  refine closure_minimal (h1.trans (closure_minimal ?_ hS)) hS
  rintro _ ⟨hx, q, rfl⟩
  exact h q (Ioo_subset_Icc_self hx)

theorem bandSup_eq_rat {f : ℝ → ℝ} (hf : Continuous f) (j : ℤ) :
    bandSup f j = ⨆ q : ℚ, if (q : ℝ) ∈ Icc (j : ℝ) (j + 1) then ‖f q‖ₑ else 0 := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup_le fun q => ?_)
  · refine icc_sub_of_rat (S := {x | ‖f x‖ₑ ≤ ⨆ q : ℚ, if (q : ℝ) ∈ Icc (j : ℝ) (j + 1) then ‖f q‖ₑ else 0})
      (isClosed_le (continuous_enorm.comp hf) continuous_const) (by linarith : (j : ℝ) < j + 1) (fun q hq => ?_) hx
    refine le_trans ?_ (le_iSup (fun q : ℚ => if (q : ℝ) ∈ Icc (j : ℝ) (j + 1) then ‖f q‖ₑ else 0) q)
    simp only [ite_eq_left hq]; exact le_rfl
  · split_ifs with h
    · exact le_iSup₂ (f := fun x (_ : x ∈ Icc (j : ℝ) (j + 1)) => ‖f x‖ₑ) (q : ℝ) h
    · exact zero_le

theorem measurable_pairing (φ : Test quantumStrip) : Measurable fun h : Fld quantumStrip => h φ :=
  Lib.N2_3R.measurable_fld_iff.1 measurable_id φ

theorem measurable_pre (n k l : ℕ) : Measurable fun p : Fld quantumStrip × ℝ => pre n k l p.1 p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : ℝ) (h : Fld quantumStrip) => pre n k l h x)
    (fun h => continuous_pre n k l h) (fun x => measurable_pairing _)
  exact h.comp measurable_swap

theorem measurable_mode' (n : ℕ) : Measurable fun p : Fld quantumStrip × ℝ => mode n p.1 p.2 :=
  (StronglyMeasurable.limUnder fun k => (measurable_pre n k k).stronglyMeasurable).measurable

theorem measurable_mode_left (n : ℕ) (x : ℝ) : Measurable fun h : Fld quantumStrip => mode n h x :=
  (StronglyMeasurable.limUnder fun k => (measurable_pairing _).stronglyMeasurable).measurable

theorem measurableSet_close (n k l k' l' : ℕ) (j : ℤ) (ε : ℝ) :
    MeasurableSet {h : Fld quantumStrip | ∀ x ∈ Icc (j : ℝ) (j + 1), |pre n k l h x - pre n k' l' h x| ≤ ε} := by
  have e : {h : Fld quantumStrip | ∀ x ∈ Icc (j : ℝ) (j + 1), |pre n k l h x - pre n k' l' h x| ≤ ε} =
      ⋂ q : ℚ, {h | (q : ℝ) ∈ Icc (j : ℝ) (j + 1) → |pre n k l h q - pre n k' l' h q| ≤ ε} := by
    ext h
    rw [mem_iInter]
    refine ⟨fun H q hq => H q hq, fun H => ?_⟩
    exact icc_sub_of_rat (S := {x | |pre n k l h x - pre n k' l' h x| ≤ ε})
      (isClosed_le ((continuous_pre n k l h).sub (continuous_pre n k' l' h)).abs continuous_const)
      (by linarith : (j : ℝ) < j + 1) H
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc (j : ℝ) (j + 1)
  · simp only [hq, true_imp_iff]
    exact measurableSet_le ((measurable_pairing _).sub (measurable_pairing _)).abs measurable_const
  · simp only [hq, false_imp_iff, ofPred_true, MeasurableSet.univ]

theorem measurableSet_tame (n : ℕ) (j : ℤ) : MeasurableSet {h : Fld quantumStrip | Tame h n j} := by
  have e : {h : Fld quantumStrip | Tame h n j} = ⋂ m : ℕ, ⋃ N : ℕ,
      ((⋂ k ≥ N, ⋂ k' ≥ N, ⋂ l, {h | ∀ x ∈ Icc (j : ℝ) (j + 1), |pre n k l h x - pre n k' l h x| ≤ 1 / ((m : ℝ) + 1)}) ∩
        ⋂ l ≥ N, ⋂ l' ≥ N, ⋂ k, {h | ∀ x ∈ Icc (j : ℝ) (j + 1), |pre n k l h x - pre n k l' h x| ≤ 1 / ((m : ℝ) + 1)}) := by
    ext h
    simp only [Tame, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k' =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun l => measurableSet_close n k l k' l j _
  · exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun l' =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k => measurableSet_close n k l k l' j _

theorem measurableSet_modeGood' : MeasurableSet {h : Fld quantumStrip | ModeGood h} := by
  let B : ℤ → ℕ → Fld quantumStrip → ℝ≥0∞ := fun j n h =>
    ⨆ q : ℚ, if (q : ℝ) ∈ Icc (j : ℝ) (j + 1) then ‖mode n h q‖ₑ else 0
  have hB : ∀ j n, Measurable (B j n) := fun j n => Measurable.iSup fun q => by
    by_cases hq : (q : ℝ) ∈ Icc (j : ℝ) (j + 1)
    · simp only [ite_eq_left hq]; exact (measurable_mode_left n q).enorm
    · simp only [ite_eq_right hq]; exact measurable_const
  let S : ℤ → Fld quantumStrip → ℝ≥0∞ := fun j h =>
    B j 0 h + ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ * B j (n + 1) h
  have hS : ∀ j, Measurable (S j) := fun j =>
    (hB j 0).add (Measurable.tsum fun n => (hB j (n + 1)).const_mul _)
  have e : {h : Fld quantumStrip | ModeGood h} = (⋂ n, ⋂ j, {h | Tame h n j}) ∩
      ⋃ C : ℕ, ⋂ j : ℤ, {h | S j h ≤ C * (1 + (j.natAbs : ℝ≥0∞)) ^ 3} := by
    ext h
    have key : (∀ n j, Tame h n j) → ∀ j, bandSize h j = S j h := fun ht j => by
      have h1 : ∀ n, bandSup (mode n h) j = B j n h := fun n => bandSup_eq_rat (tame_continuous (ht n)) j
      simp only [bandSize, S, h1]
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun H => ⟨H.tame, ?_⟩, fun H => ⟨H.1, ?_⟩⟩
    · obtain ⟨C, hC⟩ := H.size
      exact ⟨C, fun j => by rw [← key H.tame j]; exact hC j⟩
    · obtain ⟨C, hC⟩ := H.2
      exact ⟨C, fun j => by rw [key H.1 j]; exact hC j⟩
  rw [e]
  exact (MeasurableSet.iInter fun n => MeasurableSet.iInter fun j => measurableSet_tame n j).inter
    (MeasurableSet.iUnion fun C => MeasurableSet.iInter fun j => measurableSet_le (hS j) measurable_const)

/-! ## Sums -/

theorem Tame.add {h h' : Fld quantumStrip} {n : ℕ} {j : ℤ} (H : Tame h n j) (H' : Tame h' n j) :
    Tame (h + h') n j := fun m => by
  obtain ⟨N, hN⟩ := H (2 * m + 1)
  obtain ⟨N', hN'⟩ := H' (2 * m + 1)
  have e : 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) + 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
    push_cast; field_simp; ring
  have key : ∀ {a b a' b' : ℝ}, |a - b| ≤ 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) → |a' - b'| ≤ 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) →
      |(a + a') - (b + b')| ≤ 1 / ((m : ℝ) + 1) := fun {a b a' b'} h1 h2 => by
    rw [← e, add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨max N N', fun k hk k' hk' l x hx => ?_, fun l hl l' hl' k x hx => ?_⟩
  · exact key (hN.1 k (le_of_max_le_left hk) k' (le_of_max_le_left hk') l x hx)
      (hN'.1 k (le_of_max_le_right hk) k' (le_of_max_le_right hk') l x hx)
  · exact key (hN.2 l (le_of_max_le_left hl) l' (le_of_max_le_left hl') k x hx)
      (hN'.2 l (le_of_max_le_right hl) l' (le_of_max_le_right hl') k x hx)

theorem mode_add {h h' : Fld quantumStrip} {n : ℕ} (H : ∀ j, Tame h n j) (H' : ∀ j, Tame h' n j) (x : ℝ) :
    mode n (h + h') x = mode n h x + mode n h' x :=
  tendsto_nhds_unique (tame_tendsto_mode (fun j => (H j).add (H' j)) x)
    ((tame_tendsto_mode H x).add (tame_tendsto_mode H' x))

theorem bandSup_add_le {f g u : ℝ → ℝ} (hu : ∀ x, u x = f x + g x) (j : ℤ) :
    bandSup u j ≤ bandSup f j + bandSup g j := iSup₂_le fun x hx => by
  rw [hu]
  exact (enorm_add_le _ _).trans (add_le_add
    (le_iSup₂ (f := fun x (_ : x ∈ Icc (j : ℝ) (j + 1)) => ‖f x‖ₑ) x hx)
    (le_iSup₂ (f := fun x (_ : x ∈ Icc (j : ℝ) (j + 1)) => ‖g x‖ₑ) x hx))

theorem ModeGood.add {h h' : Fld quantumStrip} (H : ModeGood h) (H' : ModeGood h') : ModeGood (h + h') := by
  refine ⟨fun n j => (H.tame n j).add (H'.tame n j), ?_⟩
  obtain ⟨C, hC⟩ := H.size
  obtain ⟨C', hC'⟩ := H'.size
  refine ⟨C + C', fun j => ?_⟩
  have h1 : ∀ n, bandSup (mode n (h + h')) j ≤ bandSup (mode n h) j + bandSup (mode n h') j := fun n =>
    bandSup_add_le (mode_add (H.tame n) (H'.tame n)) j
  calc bandSize (h + h') j ≤ bandSize h j + bandSize h' j := by
        unfold bandSize
        rw [add_add_add_comm, ← ENNReal.tsum_add]
        refine add_le_add (h1 0) (ENNReal.tsum_le_tsum fun n => ?_)
        rw [← mul_add]; exact mul_le_mul_right (h1 (n + 1)) _
    _ ≤ _ := by push_cast; rw [add_mul]; exact add_le_add (hC j) (hC' j)

/-! ## Translations -/

theorem points_shift (x₀ : ℝ) : MapsTo (fun z : ℂ => z + x₀) (points quantumStrip) (points quantumStrip) :=
  fun z hz => mem_strip.2 (by simpa using mem_strip.1 hz)

theorem moveX_prodTest (x₀ : ℝ) (h : Fld quantumStrip) {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q)
    (hf' : Hor fun x => f (x - x₀)) :
    moveX x₀ h (prodTest f q) = h (prodTest (fun x => f (x - x₀)) q) := by
  obtain ⟨P, hP1, hP2, -, hP4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := quantumStrip) (V := quantumStrip)
    (f := fun z : ℂ => z + x₀) (b := fun _ => 0) (by fun_prop) (fun a _ b _ hab => add_right_cancel hab)
    (points_shift x₀) continuousOn_const
  have h1 : moveX x₀ h (prodTest f q) = h (P (prodTest f q)) := by
    show pullAdd quantumStrip _ _ h _ = _
    rw [hP2]; simp
  rw [h1]
  congr 1
  refine test_ext fun z => ?_
  rw [prodTest_apply hf' hq]
  have h2 : z = (z - x₀) + x₀ := by ring
  by_cases hz : z ∈ points quantumStrip
  · have h3 : z - x₀ ∈ points quantumStrip := mem_strip.2 (by simpa using mem_strip.1 hz)
    have h4 := hP4 (prodTest f q) (z - x₀) h3
    have h5 : deriv (fun z : ℂ => z + x₀) (z - x₀) = 1 := by simp
    rw [h5, norm_one, one_pow, mul_one, prodTest_apply hf hq] at h4
    rw [← h2] at h4
    rw [h4]; simp
  · have h3 : P (prodTest f q) z = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
      obtain ⟨w, hw, rfl⟩ := hP1 _ h'
      exact hz (points_shift x₀ hw)
    rw [h3, ← prodTest_apply hf' hq]
    exact (image_eq_zero_of_notMem_tsupport fun h' => hz ((prodTest _ q).tsupport_subset h')).symm

theorem pre_moveX (n k l : ℕ) (x₀ : ℝ) (h : Fld quantumStrip) (x : ℝ) :
    pre n k l (moveX x₀ h) x = pre n k l h (x + x₀) := by
  have e : (fun t => rho k (x - (t - x₀))) = fun t => rho k (x + x₀ - t) := by funext t; congr 1; ring
  have h1 := (fam_rho k).hor (x + x₀)
  rw [pre_eq, moveX_prodTest x₀ h ((fam_rho k).hor x) (ver_chi l n) (by rw [e]; exact h1), e]; rfl

theorem mode_moveX' (n : ℕ) (h : Fld quantumStrip) (x₀ x : ℝ) : mode n (moveX x₀ h) x = mode n h (x + x₀) := by
  unfold mode; simp only [pre_moveX]

theorem shift_band (x₀ : ℝ) (j : ℤ) {x : ℝ} (hx : x ∈ Icc (j : ℝ) (j + 1)) :
    x + x₀ ∈ Icc ((j + ⌊x₀⌋ : ℤ) : ℝ) ((j + ⌊x₀⌋ : ℤ) + 1) ∨
      x + x₀ ∈ Icc ((j + ⌊x₀⌋ + 1 : ℤ) : ℝ) ((j + ⌊x₀⌋ + 1 : ℤ) + 1) := by
  have h1 := Int.floor_le x₀
  have h2 := Int.lt_floor_add_one x₀
  rcases le_total (x + x₀) (j + ⌊x₀⌋ + 1) with h | h
  · left; push_cast; exact ⟨by linarith [hx.1], h⟩
  · right; push_cast; exact ⟨h, by linarith [hx.2]⟩

theorem modeGood_moveX' {h : Fld quantumStrip} (hh : ModeGood h) (x₀ : ℝ) : ModeGood (moveX x₀ h) := by
  refine ⟨fun n j m => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hh.tame n (j + ⌊x₀⌋) m
    obtain ⟨N', hN'⟩ := hh.tame n (j + ⌊x₀⌋ + 1) m
    refine ⟨max N N', fun k hk k' hk' l x hx => ?_, fun l hl l' hl' k x hx => ?_⟩ <;> simp only [pre_moveX]
    · rcases shift_band x₀ j hx with h1 | h1
      · exact hN.1 k (le_of_max_le_left hk) k' (le_of_max_le_left hk') l _ h1
      · exact hN'.1 k (le_of_max_le_right hk) k' (le_of_max_le_right hk') l _ h1
    · rcases shift_band x₀ j hx with h1 | h1
      · exact hN.2 l (le_of_max_le_left hl) l' (le_of_max_le_left hl') k _ h1
      · exact hN'.2 l (le_of_max_le_right hl) l' (le_of_max_le_right hl') k _ h1
  · obtain ⟨C, hC⟩ := hh.size
    set i := ⌊x₀⌋
    have h1 : ∀ n j, bandSup (mode n (moveX x₀ h)) j ≤ bandSup (mode n h) (j + i) + bandSup (mode n h) (j + i + 1) :=
      fun n j => iSup₂_le fun x hx => by
        rw [mode_moveX']
        rcases shift_band x₀ j hx with h1 | h1
        · exact (le_iSup₂ (f := fun x (_ : x ∈ Icc ((j + i : ℤ) : ℝ) ((j + i : ℤ) + 1)) => ‖mode n h x‖ₑ) _ h1).trans
            le_self_add
        · exact (le_iSup₂ (f := fun x (_ : x ∈ Icc ((j + i + 1 : ℤ) : ℝ) ((j + i + 1 : ℤ) + 1)) => ‖mode n h x‖ₑ) _ h1).trans
            le_add_self
    refine ⟨2 * C * (2 + i.natAbs) ^ 3, fun j => ?_⟩
    have h2 : ∀ j' : ℤ, j'.natAbs ≤ j.natAbs + (i.natAbs + 1) →
        bandSize h j' ≤ C * ((2 + i.natAbs) ^ 3 * (1 + (j.natAbs : ℝ≥0∞)) ^ 3) := fun j' hj' => by
      refine (hC j').trans ?_
      rw [← mul_pow]
      gcongr
      have h3 : 1 + j'.natAbs ≤ (2 + i.natAbs) * (1 + j.natAbs) := by
        have h4 : (2 + i.natAbs) * (1 + j.natAbs) = 2 + 2 * j.natAbs + i.natAbs + i.natAbs * j.natAbs := by ring
        rw [h4]; omega
      exact_mod_cast h3
    calc bandSize (moveX x₀ h) j ≤ bandSize h (j + i) + bandSize h (j + i + 1) := by
          unfold bandSize
          rw [add_add_add_comm, ← ENNReal.tsum_add]
          refine add_le_add (h1 0 j) (ENNReal.tsum_le_tsum fun n => ?_)
          rw [← mul_add]; exact mul_le_mul_right (h1 (n + 1) j) _
      _ ≤ _ := add_le_add (h2 _ (by omega)) (h2 _ (by omega))
      _ = _ := by push_cast; ring

/-! ## The field to the left of a cut -/

theorem mode_left' (n : ℕ) (x₀ : ℝ) : ∃ Φ : Fld (leftStrip x₀) → ℝ, Measurable Φ ∧
    ∀ h : Fld quantumStrip, mode n h x₀ = Φ (restrictField (leftStrip x₀) h) := by
  have hsub : leftStrip x₀ ≤ quantumStrip := fun z hz => mem_strip.2 hz.1
  have hex : ∀ k, ∃ φ : Test (leftStrip x₀), ∀ z, φ z = bandTest n k (fun t => rho k (x₀ - t)) z := fun k => by
    set ψ := bandTest n k fun t => rho k (x₀ - t)
    have hψ : ∀ z, ψ z = rho k (x₀ - z.re) * (chi k z.im * wave n z.im) := prodTest_apply ((fam_rho k).hor x₀) (ver_chi k n)
    have hs : tsupport (ψ : ℂ → ℝ) ⊆ leftStrip x₀ := by
      have h0 : tsupport (ψ : ℂ → ℝ) ⊆ {z | z.re ≤ x₀ - (1 / 2) ^ k / 8} := by
        refine closure_minimal (fun z hz => ?_) (isClosed_le Complex.continuous_re continuous_const)
        have h1 : rho k (x₀ - z.re) ≠ 0 := fun h0 => hz (by rw [hψ, h0, zero_mul])
        have h2 : 2 ^ k * (x₀ - z.re) ∈ Function.support (bump.normed volume) := right_ne_zero_of_mul h1
        rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h2
        have h3 : bump.rOut = 1 / 4 := rfl
        rw [h3] at h2
        have h4 : (0 : ℝ) < 2 ^ k := by positivity
        have h5 : (1 / 2 : ℝ) ^ k / 8 ≤ x₀ - z.re := by
          rw [one_div, inv_pow, div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ h4]; linarith [h2.1]
        show z.re ≤ _; linarith
      intro z hz
      have h1 : z.re ≤ x₀ - (1 / 2) ^ k / 8 := h0 hz
      have h2 : (0 : ℝ) < (1 / 2) ^ k / 8 := by positivity
      exact ⟨mem_strip.1 (ψ.tsupport_subset hz), show z.re < x₀ by linarith⟩
    exact ⟨⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hs⟩, fun z => rfl⟩
  choose φ hφ using hex
  refine ⟨fun g => limUnder atTop fun k => g (φ k), ?_, fun h => ?_⟩
  · exact (StronglyMeasurable.limUnder fun k =>
      (Lib.N2_3R.measurable_fld_iff.1 measurable_id (φ k)).stronglyMeasurable).measurable
  · unfold mode
    congr 1
    funext k
    rw [Lib.N2_3R.restrictField_apply hsub, Lib.N2_3R.asTest_eq hsub]
    show h _ = h _
    congr 1
    refine test_ext fun z => ?_
    simp only [Lib.N2_3R.incl, TestFunction.monoCLM_apply, hsub]
    simp [hφ]

end MoT.S06O2
