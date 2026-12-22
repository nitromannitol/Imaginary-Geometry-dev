import IGBlueprint.Lib.N8_3FinFar
import IGBlueprint.Lib.N8_3FinGlue
import IGBlueprint.Lib.N8_1FinAlign

/-!
# Node 8.3: the coupling of the chords

`pair_coupling`: the chords of `w` and of `v n` with a last left change at `-L n` can be coupled so
that, up to the exit from a ball whose radius tends to infinity, the second is the first one moved by
the rescaling of node 8.1, with probability tending to one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin

/-- A diagonal choice. -/
theorem exists_diag {f : ℕ → ℕ → ℝ≥0∞} (h : ∀ m, Tendsto (f m) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (fun n => f (φ n) n) atTop (𝓝 0) := by
  classical
  set P : ℕ → ℕ → Prop := fun n m => ∀ n' ≥ n, f m n' ≤ ((m : ℝ≥0∞) + 1)⁻¹ with hP
  have hex : ∀ m, ∃ N, P N m := fun m => by
    have h1 : (0 : ℝ≥0∞) < ((m : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
    exact eventually_atTop.1 ((h m).eventually (ge_mem_nhds h1))
  have hmono : ∀ {n n' m}, n ≤ n' → P n m → P n' m := fun hn hp k hk => hp k (hn.trans hk)
  have hφ : Tendsto (fun n => Nat.findGreatest (P n) n) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N, hN⟩ := hex M
    filter_upwards [eventually_ge_atTop (max M N)] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) (hmono ((le_max_right _ _).trans hn) hN)
  refine ⟨_, hφ, ?_⟩
  have h2 : Tendsto (fun n => (((Nat.findGreatest (P n) n : ℕ) : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h3 : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    exact h3.comp hφ
  obtain ⟨N, hN⟩ := hex 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Nat.findGreatest_spec (P := P n) (Nat.zero_le n) (hmono hn hN) n le_rfl

variable {w : Word} {v : ℕ → Word} {L : ℕ → ℝ}

theorem total_eq_sum (u : Word) (s : Side) : u.total s = ((u.atSide s).map Prod.snd).sum := by
  unfold Word.total
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (u.atSide s) Prod.snd

theorem total_moving (hM : Moving w v) (n : ℕ) (s : Side) : (v n).total s = w.total s := by
  rw [total_eq_sum, total_eq_sum, hM.2.2.1 n s]

theorem mem_marks_left {u : Word} {m : ℝ × ℝ} (hm : m ∈ u.left) : m.1 ∈ u.marks := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
  exact .inr (.inl ⟨i, rfl⟩)

theorem beyond_pos {u : Word} {B : ℝ} (h : Beyond u B) : 0 < B := by
  have := h 0 (.inl rfl)
  rwa [abs_zero] at this

theorem pair_coupling {k : ℝ} (hk : ordinary k) (hM : Moving w v) (hd : ∀ x, ¬ SplitAt w v x)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) :
    ∃ (ρ : ℕ → ℝ) (J : ℕ → Measure (Curve × Curve)), Tendsto ρ atTop atTop ∧
      (∀ n, (J n).map Prod.fst = chordal k w ∧
        (J n).map Prod.snd = chordal k ((v n).lastLeft (L n))) ∧
      Tendsto (fun n => J n {p | cut (ρ n) (shiftC w (v n) p.1) ≠ cut (ρ n) p.2}) atTop (𝓝 0) := by
  obtain ⟨J₀, hJ₀, hlim₀⟩ := shift_coupling hk hM fun x hx => absurd hx (hd x)
  have hPw : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hM.1.1
  have hrl : ∀ n, ((v n).lastLeft (L n)).ready := fun n =>
    ready_last (hM.2.1 n) (beyond_pos (hb n)) (fun m hm => hb n _ (mem_marks_left hm))
      (cum_of_ready (hM.2.1 n))
  have hPv : ∀ n, IsProbabilityMeasure (chordal k ((v n).lastLeft (L n))) := fun n =>
    StageLaw.isProbabilityMeasure_chordal hk.1 (hrl n).1
  have hsm : ∀ n, Measurable (shiftC w (v n)) := fun n => measurable_shiftC _ _ fun p =>
    (fac_pos hM.1.1 (hM.2.1 n).1 (hM.2.2.2.1 n) p).ne'
  set c := w.total .left with hc
  set g : ℝ → ℕ → ℝ≥0∞ := fun R n => ENNReal.ofReal
    (Real.sqrt (Real.exp ((2 + c) ^ 2 * R ^ 2 / (L n - 5 * R) ^ 2 / k) - 1)) with hg
  have hglim : ∀ R, Tendsto (g R) atTop (𝓝 0) := by
    intro R
    have h1 : Tendsto (fun n => (L n - 5 * R) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ hL)
    have h2 : Tendsto (fun n => (2 + c) ^ 2 * R ^ 2 / (L n - 5 * R) ^ 2 / k) atTop (𝓝 0) := by
      have := (h1.const_div_atTop ((2 + c) ^ 2 * R ^ 2)).div_const k
      rwa [zero_div] at this
    have h3 := ((Real.continuous_exp.tendsto 0).comp h2).sub_const 1
    rw [Real.exp_zero, sub_self] at h3
    have h4 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h3)
    rwa [Real.sqrt_zero, ENNReal.ofReal_zero] at h4
  set δ : ℕ → ℕ → ℝ≥0∞ := fun m n => J₀ n (Bad w (v n)) +
    if 5 * ((m : ℝ) + 1) < L n then g (m + 1) n else 1 with hδ
  have hδlim : ∀ m, Tendsto (δ m) atTop (𝓝 0) := by
    intro m
    have h1 : Tendsto (fun n => if 5 * ((m : ℝ) + 1) < L n then g (m + 1) n else 1) atTop (𝓝 0) := by
      refine (hglim (m + 1)).congr' ?_
      filter_upwards [hL.eventually_gt_atTop (5 * ((m : ℝ) + 1))] with n hn
      rw [ite_eq_left hn]
    simpa using hlim₀.add h1
  obtain ⟨φ, hφ, hφ0⟩ := exists_diag hδlim
  have hle : ∀ (n m : ℕ) (A : Set Curve), MeasurableSet A →
      chordal k w ((fun c => cut ((m : ℝ) + 1) (shiftC w (v n) c)) ⁻¹' A) ≤
        chordal k ((v n).lastLeft (L n)) (cut ((m : ℝ) + 1) ⁻¹' A) + δ m n := by
    intro n m A hA
    have hAm := measurable_cut ((m : ℝ) + 1) hA
    have h1 : chordal k w ((fun c => cut ((m : ℝ) + 1) (shiftC w (v n) c)) ⁻¹' A) ≤
        chordal k (v n) (cut ((m : ℝ) + 1) ⁻¹' A) + J₀ n (Bad w (v n)) := by
      have hTm : MeasurableSet ((fun c => cut ((m : ℝ) + 1) (shiftC w (v n) c)) ⁻¹' A) := hsm n hAm
      rw [← (hJ₀ n).1, ← (hJ₀ n).2, Measure.map_apply measurable_fst hTm,
        Measure.map_apply measurable_snd hAm]
      refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
      by_cases h : p.2 = shiftC w (v n) p.1
      · exact .inl (show cut _ p.2 ∈ A by rw [h]; exact hp)
      · exact .inr h
    refine h1.trans ?_
    show _ ≤ _ + (J₀ n (Bad w (v n)) + if 5 * ((m : ℝ) + 1) < L n then g (m + 1) n else 1)
    rw [add_comm (J₀ n (Bad w (v n))), ← add_assoc]
    refine add_le_add ?_ le_rfl
    split_ifs with h
    · have h2 := tv_last hk.1 (hM.2.1 n) (R := (m : ℝ) + 1) (by positivity) h
        (fun m hm => hb n _ (mem_marks_left hm)) A hA
      rwa [total_moving hM] at h2
    · have hPv' : IsProbabilityMeasure (chordal k (v n)) :=
        StageLaw.isProbabilityMeasure_chordal hk.1 (hM.2.1 n).1
      exact prob_le_one.trans le_add_self
  have hdiag : MeasurableSet {p : Curve × Curve | p.1 = p.2} := isClosed_diagonal.measurableSet
  choose J hJ1 hJ2 hJ3 using fun n => fiber_coupling (chordal k w)
    (chordal k ((v n).lastLeft (L n))) ((measurable_cut ((φ n : ℝ) + 1)).comp (hsm n))
    (measurable_cut ((φ n : ℝ) + 1)) hdiag (hle n (φ n))
  refine ⟨fun n => (φ n : ℝ) + 1, J, ?_, fun n => ⟨hJ1 n, hJ2 n⟩, ?_⟩
  · exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ0 (fun _ => zero_le) hJ3

end IGBlueprint.Lib.N8_3Fin
