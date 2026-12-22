import IGBlueprint.Lib.N29_4FinShiftApp

/-! # Node 29.4: the capacity is almost surely unbounded -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e e' : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

/-- The charge matters only once the capacity is positive. -/
theorem Core.congr_e (h : Core P F X q w b G Wb e)
    (he : ∀ ω ∈ G, (∃ t, 0 < (X ω).cap t) → e ω = e' ω) : Core P F X q w b G Wb e' := by
  have hA : ∀ ω ∈ G, ∀ t, Al X w Wb e' ω t = Al X w Wb e ω t := fun ω hω t => by
    by_cases ht : 0 < (X ω).cap t
    · unfold Al; rw [he ω hω ⟨t, ht⟩]
    · exact Ap_flat (h.val ω hω) (le_antisymm (not_lt.1 ht) zero_le) _ _
  have hN : ∀ ω ∈ G, ∀ t z, Nz (X ω) q w b t (Wb ω t) (e' ω) z = Nz (X ω) q w b t (Wb ω t) (e ω) z :=
    fun ω hω t z => by
      by_cases ht : 0 < (X ω).cap t
      · rw [he ω hω ⟨t, ht⟩]
      · exact Nz_flat (h.val ω hω) (le_antisymm (not_lt.1 ht) zero_le) _ _
  have hZ : Zs X w G Wb e' = Zs X w G Wb e := by
    funext t ω; unfold Zs
    by_cases hω : ω ∈ G
    · rw [if_pos hω, if_pos hω, hA ω hω]
    · rw [if_neg hω, if_neg hω]
  have hS : ∀ M, Sg X w G Wb e' M = Sg X w G Wb e M := fun M => by
    funext ω; unfold Sg; rw [hZ]
  exact {
    Gm := h.Gm, G0 := h.G0, val := h.val, ηm := h.ηm, Wc := h.Wc, Wi := h.Wi, Wa := h.Wa
    Aa := fun t => by
      convert h.Aa t using 2 with ω
      split_ifs with hω
      · exact hA ω hω t
      · rfl
    fair1 := fun z => by
      obtain ⟨c, hc⟩ := h.fair1 z
      refine ⟨c, fun M hM hz θ hθ hle => ?_⟩
      rw [← hc M hM hz θ hθ (by rwa [hS M] at hle)]
      refine integral_congr_ae ?_
      filter_upwards [h.ae] with ω hω using hN ω hω _ z
    fair2 := fun z v hd => by
      obtain ⟨c, hc⟩ := h.fair2 z v hd
      refine ⟨c, fun M hM hz hv θ hθ hle => ?_⟩
      rw [← hc M hM hz hv θ hθ (by rwa [hS M] at hle)]
      refine integral_congr_ae ?_
      filter_upwards [h.ae] with ω hω
      rw [hN ω hω _ z, hN ω hω _ v] }

theorem Pre.Sg_mono (h : Pre P F X w G Wb e) (hw : w.legal) {M M' : ℝ} (hM : A0 w ≤ M) (hMM : M < M') :
    Sg X w G Wb e M ω ≤ Sg X w G Wb e M' ω :=
  le_Sg ((Sg_le (by linarith [A0_ge w])).trans hMM.le) fun s hs => (h.Sbd hw hM hs.le).trans_lt hMM

theorem Al_zero (h : Pre P F X w G Wb e) (hw : w.legal) (hω : ω ∈ G) :
    Al X w Wb e ω 0 = (∑ i, rr w i * xx w i) / 2 := by
  have ha := h.val ω hω
  have hV : ∀ i, VV (X ω) w 0 i = xx w i := fun i =>
    (((n29_3 _ ha).2.2.2.2.2.1 (sd w i)).2.2.2 _ (sign_xx hw i)).1
  unfold Al Ap AA
  rw [h.W0 hω, edge_flat ha (cap_zero ha), edge_flat ha (cap_zero ha)]; simp only [hV]; ring

section
variable [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb e) (hw : w.legal) (hq : 0 < q)
include hc hw hq

/-- Tail bound for the first coefficient while the capacity stays bounded. -/
theorem tail {κ : ℝ≥0} (hM : A0 w ≤ M) {l : ℝ} (hl : 0 < l) :
    l ^ 2 * P.real {ω | ω ∈ G ∧ (∀ t, (X ω).cap t ≤ κ) ∧ ∃ t ≤ Sg X w G Wb e M ω, l ≤ |Al X w Wb e ω t|} ≤
      ((∑ i, rr w i * xx w i) / 2) ^ 2 + (κ + 1) / cc q ^ 2 := by
  have hcc := cc_pos hq
  set A : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ G then Al X w Wb e ω t else 0 with hA
  set C : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ G then ((X ω).cap t : ℝ) else 0 with hC
  have hAc : ∀ ω, Continuous (A · ω) := fun ω => by
    simp only [hA]
    by_cases hω : ω ∈ G
    · simp only [hω, if_true]; exact hc.Ac hw hω
    · simp only [hω, if_false]; exact continuous_const
  have hCc : ∀ ω, Continuous (C · ω) := fun ω => by
    simp only [hC]
    by_cases hω : ω ∈ G
    · simp only [hω, if_true]; exact NNReal.continuous_coe.comp (cap_cont (hc.val ω hω))
    · simp only [hω, if_false]; exact continuous_const
  have hSc : IsClosed {x : ℝ | l ≤ |x|} := isClosed_le continuous_const continuous_abs
  set N := M.toNNReal
  set hA' := hittingBtwn A {x : ℝ | l ≤ |x|} 0 N
  set hC' := hittingBtwn C (Ici ((κ : ℝ) + 1)) 0 N
  have s1 : ST (nullAugmented F P) hA' :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := nullAugmented F P)
      (fun t => hc.Aa t) hAc hSc _
  have s2 : ST (nullAugmented F P) hC' :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := nullAugmented F P)
      (fun t => hc.mcap t) hCc isClosed_Ici _
  set θ : Ω → ℝ≥0 := fun ω => min (min (hA' ω) (hC' ω)) (Sg X w G Wb e M ω) with hθ
  have hθs : ST (nullAugmented F P) θ := by
    have := (s1.min s2).min (hc.Sst hw M)
    convert this using 2 with ω
    simp only [hθ, WithTop.coe_min]
  have hθle : ∀ ω, θ ω ≤ Sg X w G Wb e M ω := fun ω => min_le_right _ _
  have hf := fairAA hc hw hq hM
  have h1 := hf.fair θ hθs hθle
  have rA := (hc.regA hw hM).mul (hc.regA hw hM)
  have rC := hc.regC hw hM
  have i1 := rA.int hc.ae hθs hθle
  have i2 := rC.int hc.ae hθs hθle
  set a0 : ℝ := (∑ i, rr w i * xx w i) / 2 with ha0
  have h2 : ∫ ω, (cc q ^ 2 * Al X w Wb e ω 0 ^ 2 - ((X ω).cap 0 : ℝ)) ∂P = cc q ^ 2 * a0 ^ 2 := by
    rw [integral_congr_ae (g := fun _ => cc q ^ 2 * a0 ^ 2)]
    · simp
    · filter_upwards [hc.ae] with ω hω
      rw [Al_zero hc.toPre hw hω, cap_zero (hc.val ω hω)]; simp [ha0]
  have h3 : ∫ ω, ((X ω).cap (θ ω) : ℝ) ∂P ≤ κ + 1 := by
    have : ∫ ω, ((X ω).cap (θ ω) : ℝ) ∂P ≤ ∫ _ω, ((κ : ℝ) + 1) ∂P := by
      refine integral_mono_ae i2 (integrable_const _) ?_
      filter_upwards [hc.ae] with ω hω
      have h4 := Zhan.mem_closure_compl_of_le_hittingBtwn (X := C) (hCc ω)
        (F := Ici ((κ : ℝ) + 1)) (by
          simp only [hC, hω, if_true, cap_zero (hc.val ω hω), mem_Ici, not_le]
          simp only [NNReal.coe_zero]; positivity)
        (t := θ ω) (N := N) ((min_le_left _ _).trans (min_le_right _ _))
      rw [compl_Ici, closure_Iio] at h4
      simpa only [hC, hω, if_true, mem_Iic] using h4
    simpa using this
  have h4 : cc q ^ 2 * ∫ ω, Al X w Wb e ω (θ ω) * Al X w Wb e ω (θ ω) ∂P ≤ cc q ^ 2 * a0 ^ 2 + (κ + 1) := by
    have h5 : ∫ ω, (cc q ^ 2 * Al X w Wb e ω (θ ω) ^ 2 - ((X ω).cap (θ ω) : ℝ)) ∂P =
        cc q ^ 2 * ∫ ω, Al X w Wb e ω (θ ω) * Al X w Wb e ω (θ ω) ∂P - ∫ ω, ((X ω).cap (θ ω) : ℝ) ∂P := by
      rw [← integral_const_mul, ← integral_sub (i1.const_mul _) i2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only; ring
    rw [h5, h2] at h1
    linarith
  have h6 := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω => mul_self_nonneg (Al X w Wb e ω (θ ω))) i1 (l ^ 2)
  have h7 : P.real {ω | ω ∈ G ∧ (∀ t, (X ω).cap t ≤ κ) ∧ ∃ t ≤ Sg X w G Wb e M ω, l ≤ |Al X w Wb e ω t|} ≤
      P.real {ω | l ^ 2 ≤ Al X w Wb e ω (θ ω) * Al X w Wb e ω (θ ω)} := by
    refine measureReal_mono ?_
    rintro ω ⟨hω, hκ, t, ht, hlt⟩
    have hSN : Sg X w G Wb e M ω ≤ N := hittingBtwn_le ω
    have hmt : A t ω ∈ {x : ℝ | l ≤ |x|} := by simp only [hA, hω, if_true, mem_ofPred_eq]; exact hlt
    have hmem : ∃ j ∈ Icc 0 N, A j ω ∈ {x : ℝ | l ≤ |x|} := ⟨t, ⟨zero_le, ht.trans hSN⟩, hmt⟩
    have h8 := hit_mem (hAc ω) hSc hmem
    have h9 : hA' ω ≤ Sg X w G Wb e M ω := (hittingBtwn_le_of_mem zero_le (ht.trans hSN) hmt).trans ht
    have h10 : hC' ω = N := by
      have : ¬ ∃ j ∈ Icc 0 N, C j ω ∈ Ici ((κ : ℝ) + 1) := by
        rintro ⟨j, -, hj⟩
        simp only [hC, hω, if_true, mem_Ici] at hj
        have := NNReal.coe_le_coe.2 (hκ j); linarith
      show hittingBtwn C (Ici ((κ : ℝ) + 1)) 0 N ω = N
      unfold hittingBtwn; rw [if_neg this]
    have h11 : θ ω = hA' ω := by
      show min (min (hA' ω) (hC' ω)) (Sg X w G Wb e M ω) = hA' ω
      rw [h10, min_eq_left (h9.trans hSN), min_eq_left h9]
    show l ^ 2 ≤ _
    rw [h11]
    simp only [hA, hω, if_true, mem_ofPred_eq] at h8
    rw [← abs_mul_abs_self]
    nlinarith
  have h12 : l ^ 2 * P.real {ω | l ^ 2 ≤ Al X w Wb e ω (θ ω) * Al X w Wb e ω (θ ω)} ≤ a0 ^ 2 + (κ + 1) / cc q ^ 2 := by
    refine h6.trans ?_
    have hc2 : 0 < cc q ^ 2 := by positivity
    rw [← mul_le_mul_iff_right₀ hc2, mul_add, mul_div_cancel₀ _ hc2.ne']
    exact h4
  exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans h12

end

/-- A bounded capacity forces an unbounded first coefficient. -/
theorem unbounded (hc : Core P F X q w b G Wb fun _ => 0) (hch : Chain X G Wb) (hw : w.legal)
    (hω : ω ∈ G) {κ : ℝ≥0} (hκ : ∀ t, (X ω).cap t ≤ κ) (l : ℝ) :
    ∃ t, l ≤ |Al X w Wb (fun _ => 0) ω t| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨R, hR⟩ := grow hw l κ
  have hbd : ∀ t, ‖(X ω).η t‖ ≤ R := fun t => by
    obtain ⟨u, hu⟩ := hch ω hω (t + 1)
    exact hR _ u _ (t + 1) hu (by exact_mod_cast hκ _) (fun s _ => (hcon s).le) t (lt_add_one t)
  have h1 := N29_3.tendsto_norm_of_pole (hc.val ω hω).2.2.2.1
  obtain ⟨t, ht⟩ := (h1.eventually (eventually_gt_atTop R)).exists
  exact absurd (hbd t) (not_le.2 ht)

/-- **The capacity is almost surely unbounded.** -/
theorem cap_unbdd [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb fun _ => 0) (hch : Chain X G Wb)
    (hw : w.legal) (hq : 0 < q) : ∀ᵐ ω ∂P, ∀ κ : ℝ≥0, ∃ t, κ < (X ω).cap t := by
  have key : ∀ k : ℕ, P {ω | ω ∈ G ∧ ∀ t, (X ω).cap t ≤ (k : ℝ≥0)} = 0 := by
    intro k
    set B := {ω | ω ∈ G ∧ ∀ t, (X ω).cap t ≤ (k : ℝ≥0)} with hB
    set D := ((∑ i, rr w i * xx w i) / 2) ^ 2 + (((k : ℝ≥0) : ℝ) + 1) / cc q ^ 2 with hD
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (A0 w)
    have h1 : ∀ l : ℕ, 0 < l → P B ≤ ENNReal.ofReal (D / (l : ℝ) ^ 2) := fun l hl => by
      have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      set E : ℕ → Set Ω := fun n => {ω | ω ∈ G ∧ (∀ t, (X ω).cap t ≤ (k : ℝ≥0)) ∧
        ∃ t ≤ Sg X w G Wb (fun _ => 0) ((n₀ + n : ℕ) : ℝ) ω, (l : ℝ) ≤ |Al X w Wb (fun _ => 0) ω t|} with hE
      have hA : ∀ n : ℕ, A0 w ≤ ((n₀ + n : ℕ) : ℝ) := fun n => hn₀.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmono : Monotone E := monotone_nat_of_le_succ fun n ω ⟨h2, h3, t, ht, h4⟩ =>
        ⟨h2, h3, t, ht.trans (hc.Sg_mono hw (hA n) (by push_cast; linarith)), h4⟩
      have hsub : B ⊆ ⋃ n, E n := fun ω hω => by
        obtain ⟨t, ht⟩ := unbounded hc hch hw hω.1 hω.2 l
        obtain ⟨M₀, hM₀⟩ := hc.exhaust hw ω t
        obtain ⟨n, hn⟩ := exists_nat_ge M₀
        exact mem_iUnion.2 ⟨n, hω.1, hω.2, t, hM₀ _ (hn.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n₀])), ht⟩
      refine (measure_mono hsub).trans ?_
      rw [hmono.measure_iUnion]
      refine iSup_le fun n => ?_
      have h5 := tail hc hw hq (κ := (k : ℝ≥0)) (hA n) hl'
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h5
    have h2 : Tendsto (fun l : ℕ => ENNReal.ofReal (D / (l : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun l : ℕ => D / (l : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      have := (ENNReal.continuous_ofReal.tendsto 0).comp h3
      rwa [ENNReal.ofReal_zero] at this
    exact le_antisymm (ge_of_tendsto h2 ((eventually_gt_atTop 0).mono fun l hl => h1 l hl)) zero_le
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, ¬ (ω ∈ G ∧ ∀ t, (X ω).cap t ≤ (k : ℝ≥0)) :=
    ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (key k)
  filter_upwards [h1, hc.ae] with ω h2 hω κ
  obtain ⟨k, hk⟩ := exists_nat_ge κ
  have h3 := h2 k
  push Not at h3
  obtain ⟨t, ht⟩ := h3 hω
  exact ⟨t, hk.trans_lt ht⟩

end IGBlueprint.Lib.N29_4Fin
