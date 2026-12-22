import IGBlueprint.Lib.N29_4FinSep

/-! # Node 29.4: no charge at the edges -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

/-- Reflection of the shift data. -/
theorem ShiftData.reflect [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {A W L R S : ℝ≥0 → Ω → ℝ} {E : Set Ω} {τ : Ω → ℝ≥0}
    {δ sL sR K C : ℝ} (h : ShiftData 𝓖 P A W L R S E τ δ sL sR K C) :
    ShiftData 𝓖 P (fun t ω => -A t ω) (fun t ω => -W t ω) (fun t ω => -R t ω) (fun t ω => -L t ω)
      (fun t ω => -S t ω) E τ δ sR sL K C where
  mart := h.mart.neg
  Dm t := by have := h.Dm t; simpa [sub_eq_add_neg, add_comm] using this
  Ab t ω := by rw [abs_neg]; exact h.Ab t ω
  Em := h.Em
  E0 := h.E0
  τ0 := h.τ0
  Wc ω hω := (h.Wc ω hω).neg
  Lc ω hω := (h.Rc ω hω).neg
  Rc ω hω := (h.Lc ω hω).neg
  Lb t ω hω := by rw [abs_neg]; exact h.Rb t ω hω
  Rb t ω hω := by rw [abs_neg]; exact h.Lb t ω hω
  LW t ω hω := neg_le_neg (h.WR t ω hω)
  WR t ω hω := neg_le_neg (h.LW t ω hω)
  La ω hω := fun s t hst => neg_le_neg (h.Rm ω hω hst)
  Rm ω hω := fun s t hst => neg_le_neg (h.La ω hω hst)
  D0 ω hω := by have := h.D0 ω hω; linarith
  Dl t ω hω := by have := h.Dl t ω hω; linarith
  Seq t ω hω := by have := h.Seq t ω hω; linarith
  Sl s t hst ω hω := by
    have := h.Sl s t hst ω hω
    rwa [show -S t ω - -S s ω = -(S t ω - S s ω) by ring, abs_neg]
  cell s t hst ω hω η hη := by
    have := h.cell s t hst ω hω η fun r hr => by
      have h1 := hη r hr
      constructor
      · have := h1.2; rwa [show (-W r ω - -R r ω) - (-W t ω - -R t ω) = (R r ω - W r ω) - (R t ω - W t ω) by ring] at this
      · have := h1.1; rwa [show (-L r ω - -W r ω) - (-L t ω - -W t ω) = (W r ω - L r ω) - (W t ω - L t ω) by ring] at this
    rw [abs_sub_comm]
    convert this using 2 <;> ring

section
variable (hc : Core P F X q w b G Wb e) (hf : FlatW X G Wb) (hch : Chain X G Wb) (hw : w.legal)
  (hq : 0 < q) (hF : F.IsRightContinuous) (hM : A0 w ≤ M) {m : ℝ} (hm : 0 < m)
  (hsep : ∀ i, xx w i ≠ 0 → m ≤ |xx w i|)

theorem ends_N (X : Ω → HalfPath) (G : Set Ω) (N : ℝ≥0) : Ends X G (Ici N) :=
  ⟨isUpperSet_Ici N, fun _ _ _ => ⟨N, Or.inr (mem_Ici.2 le_rfl)⟩⟩

include hc hf hch hw hq hF hM hm hsep in
theorem shiftData [IsProbabilityMeasure P] (k δ : ℝ) : ∃ (𝓖 : Filtration ℝ≥0 mΩ) (A W L R S : ℝ≥0 → Ω → ℝ) (K C : ℝ),
    0 ≤ K ∧ 0 ≤ C ∧ ShiftData 𝓖 P A W L R S
      {ω | ω ∈ G ∧ 0 < (X ω).cap (Sq X w G Wb e m M ω) ∧ e ω = k}
      (fun ω => (X ω).cap (Sq X w G Wb e m M ω)) δ (t0 w .left - k) (t0 w .right + k) K C := by
  have hM1 : 1 ≤ M := (A0_ge w).trans hM
  set S' := Sq X w G Wb e m M with hS'
  set J : Set ℝ≥0 := Ici M.toNNReal with hJdef
  have hJ : Ends X G J := ends_N X G _
  have hG0 := hc.Gt 0
  have hS't : ST (nullAugmented F P) S' := hc.Sq_st hw m M
  have hle : ∀ ω, S' ω ≤ Sg X w G Wb e M ω := fun ω => Sq_le m
  have hSJ : ∀ ω, ∀ t ∈ J, S' ω ≤ t := fun ω t ht => (Sq_le_N m).trans ht
  have hρ : ∀ u, ST (nullAugmented F P) (Rh X G J u) := hc.Rh_st hF hJ
  have hmono : ∀ ω, Monotone fun u => Rh X G J u ω := Rh_mono hJ
  -- the stopped processes
  have rA := (fairA hc hw hq hM).sub hG0 hS't hle
  have rW := (hc.regW hw hM).sub hG0 hS't hle
  have rL := (hc.regE hw hM .left).sub hG0 hS't hle
  have rR := (hc.regE hw hM .right).sub hG0 hS't hle
  have rC := (hc.regC hw hM).sub hG0 hS't hle
  have rV := fun c => (hc.regS hw hM c).sub hG0 hS't hle
  set c1 : Ix w → ℝ := fun i => (if xx w i = 0 then 0 else rr w i) with hc1
  -- the pathwise clock
  have clk : ∀ ω ∈ G, ∃ u, Clk (X ω) u (Wb ω) (S' ω) (fun v => min (Rh X G J v ω) (S' ω)) ((X ω).cap (S' ω)) :=
    fun ω hω => by
      obtain ⟨u, hu⟩ := hch ω hω (S' ω)
      exact ⟨u, hu, fun s t h => min_le_min_right _ (hmono ω h), fun v => min_le_right _ _, fun v =>
        cap_Rh hJ hω (hc.val ω hω) (hSJ ω) v⟩
  have hst : ∀ (f : Ω → ℝ≥0 → ℝ) t, ∀ ω ∈ G, St G S' f (Rh X G J t ω) ω = f ω (min (Rh X G J t ω) (S' ω)) :=
    fun f t ω hω => by unfold St; rw [if_pos hω]
  have hcont : ∀ (f : Ω → ℝ≥0 → ℝ), Reg P F G S' f → (∀ ω ∈ G, ∀ r t, (X ω).cap r = (X ω).cap t → f ω r = f ω t) →
      ∀ ω ∈ G, Continuous fun u => St G S' f (Rh X G J u ω) ω := fun f hfr hfl ω hω => by
    have := clock_cont hJ hω (hc.val ω hω) (hSJ ω) (hfr.cont ω hω) (hfl ω hω)
    refine this.congr fun u => ?_
    exact (hst f u ω hω).symm
  have hEm : ∀ ε : ℝ≥0, 0 < ε → MeasurableSet[N1_1.tcFilt hρ hmono ε]
      ({ω | ω ∈ G ∧ 0 < (X ω).cap (S' ω) ∧ e ω = k} ∩ {ω | ε ≤ (X ω).cap (S' ω)}) := by
    intro ε hε
    have r1 := ((rA.toReg.add (rW.cmul (-1))).add (rV (fun i => -(rr w i / 2)))).add
      ((rR.add (rL.cmul (-1))).cmul (-(k / 2)))
    have m1 := r1.tc hρ hmono ε
    have m2 := rC.tc hρ hmono ε
    have e1 : ({ω | ω ∈ G ∧ 0 < (X ω).cap (S' ω) ∧ e ω = k} ∩ {ω | ε ≤ (X ω).cap (S' ω)}) =
        (fun ω => St G S' (fun ω t => Al X w Wb e ω t + -1 * Wb ω t + ∑ i, -(rr w i / 2) * VV (X ω) w t i +
          -(k / 2) * ((X ω).edge .right t + -1 * (X ω).edge .left t)) (Rh X G J ε ω) ω) ⁻¹' {0} ∩
        (fun ω => St G S' (fun ω s => ((X ω).cap s : ℝ)) (Rh X G J ε ω) ω) ⁻¹' Ici (ε : ℝ) := by
      ext ω
      by_cases hω : ω ∈ G
      · obtain ⟨u, hu⟩ := clk ω hω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, mem_Ici, hω, true_and]
        rw [hst _ _ ω hω, hst _ _ ω hω, hu.cap]
        set r := min (Rh X G J ε ω) (S' ω) with hr
        have hcr : (X ω).cap r = min ε ((X ω).cap (S' ω)) := hu.cap ε
        have e2 : Al X w Wb e ω r + -1 * Wb ω r + ∑ i, -(rr w i / 2) * VV (X ω) w r i +
            -(k / 2) * ((X ω).edge .right r + -1 * (X ω).edge .left r) =
            (e ω - k) / 2 * ((X ω).edge .right r - (X ω).edge .left r) := by
          unfold Al Ap AA
          have : ∑ i, -(rr w i / 2) * VV (X ω) w r i = -((∑ i, rr w i * VV (X ω) w r i) / 2) := by
            rw [Finset.sum_div, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]; ring
        rw [e2]
        have hwid : (ε ≤ (X ω).cap (S' ω)) → (X ω).edge .right r - (X ω).edge .left r ≠ 0 := fun h1 => by
          have h2 := hu.width ε
          have h3 : 0 < Real.sqrt ((min ε ((X ω).cap (S' ω)) : ℝ≥0) : ℝ) :=
            Real.sqrt_pos.2 (NNReal.coe_pos.2 (lt_min hε (hε.trans_le h1)))
          exact (h3.trans_le h2).ne'
        have h4 : (ε : ℝ) ≤ ((min ε ((X ω).cap (S' ω)) : ℝ≥0) : ℝ) ↔ ε ≤ (X ω).cap (S' ω) := by
          rw [NNReal.coe_le_coe, le_min_iff]; exact ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩
        rw [h4]
        constructor
        · rintro ⟨⟨-, h1⟩, h2⟩
          exact ⟨by rw [h1]; ring, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨hε.trans_le h2, ?_⟩, h2⟩
          have := (mul_eq_zero.1 h1).resolve_right (hwid h2)
          linarith
      · simp only [mem_inter_iff, mem_ofPred_eq, hω, false_and, mem_preimage, mem_singleton_iff, mem_Ici, St,
          if_false, false_iff, not_and, not_le]
        exact fun _ => by exact_mod_cast hε
    rw [e1]
    exact (m1 (measurableSet_singleton 0)).inter (m2 measurableSet_Ici)
  set K := M + UU w M with hK
  have hU := UU_nonneg w (by linarith : 0 ≤ M)
  have hbdd := fun ω (hω : ω ∈ G) (v : ℝ≥0) => fun s (hs : s ≤ min (Rh X G J v ω) (S' ω)) =>
    hc.bd hw hω hM ((hs.trans (min_le_right _ _)).trans (hle ω))
  set C := (∑ i, |c1 i|) * (2 / m) with hC
  refine ⟨N1_1.tcFilt hρ hmono, fun u ω => St G S' (Al X w Wb e) (Rh X G J u ω) ω,
    fun u ω => St G S' Wb (Rh X G J u ω) ω, fun u ω => St G S' (fun ω => (X ω).edge .left) (Rh X G J u ω) ω,
    fun u ω => St G S' (fun ω => (X ω).edge .right) (Rh X G J u ω) ω,
    fun u ω => St G S' (fun ω s => ∑ i, c1 i / 2 * VV (X ω) w s i) (Rh X G J u ω) ω, K, C, by positivity,
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity), ?_⟩
  exact {
    mart := rA.martT hc.ae hS't hρ hmono
    Dm := fun t => (rR.tc hρ hmono t).sub (rL.tc hρ hmono t)
    Ab := fun t ω => by
      unfold St
      split_ifs with hω
      · exact (hbdd ω hω t _ le_rfl).2.trans (by linarith)
      · rw [abs_zero]; positivity
    Em := hEm
    E0 := by
      have e1 : {ω | ω ∈ G ∧ 0 < (X ω).cap (S' ω) ∧ e ω = k} = ⋃ n : ℕ,
          ({ω | ω ∈ G ∧ 0 < (X ω).cap (S' ω) ∧ e ω = k} ∩ {ω | 1 / ((n : ℝ≥0) + 1) ≤ (X ω).cap (S' ω)}) := by
        ext ω
        simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt h.2.1
          exact ⟨n, h, hn.le⟩
        · rintro ⟨n, h, -⟩; exact h
      rw [e1]
      exact MeasurableSet.iUnion fun n => (N1_1.tcFilt hρ hmono).le _ _ (hEm _ (by positivity))
    τ0 := fun ω hω => hω.2.1
    Wc := fun ω hω => hcont _ rW (fun ω hω => hf ω hω) ω hω.1
    Lc := fun ω hω => hcont _ rL (fun ω hω => edge_fl (hc.val ω hω) .left) ω hω.1
    Rc := fun ω hω => hcont _ rR (fun ω hω => edge_fl (hc.val ω hω) .right) ω hω.1
    Lb := fun t ω hω => by
      rw [hst _ _ ω hω.1]
      exact (edge_le' (hc.val ω hω.1) hM1 (fun s hs => (hbdd ω hω.1 t s hs).1) .left).trans (by linarith)
    Rb := fun t ω hω => by
      rw [hst _ _ ω hω.1]
      exact (edge_le' (hc.val ω hω.1) hM1 (fun s hs => (hbdd ω hω.1 t s hs).1) .right).trans (by linarith)
    LW := fun t ω hω => by rw [hst _ _ ω hω.1, hst _ _ ω hω.1]; exact (hc.Wi ω hω.1 _).1
    WR := fun t ω hω => by rw [hst _ _ ω hω.1, hst _ _ ω hω.1]; exact (hc.Wi ω hω.1 _).2
    La := fun ω hω s t h => by
      show St _ _ _ _ _ ≤ St _ _ _ _ _
      rw [hst _ _ ω hω.1, hst _ _ ω hω.1]
      have := edge_mono (hc.val ω hω.1) .left (min_le_min_right (S' ω) (hmono ω h))
      simp only [Side.sign] at this; linarith
    Rm := fun ω hω s t h => by
      show St _ _ _ _ _ ≤ St _ _ _ _ _
      rw [hst _ _ ω hω.1, hst _ _ ω hω.1]
      have := edge_mono (hc.val ω hω.1) .right (min_le_min_right (S' ω) (hmono ω h))
      simp only [Side.sign] at this; linarith
    D0 := fun ω hω => by
      obtain ⟨u, hu⟩ := clk ω hω.1
      rw [hst _ _ ω hω.1, hst _ _ ω hω.1]
      have h0 : (X ω).cap (min (Rh X G J 0 ω) (S' ω)) = 0 := by
        rw [hu.cap 0]; exact min_eq_left zero_le
      rw [edge_flat (hc.val ω hω.1) h0, edge_flat (hc.val ω hω.1) h0, sub_self]
    Dl := fun t ω hω => by
      obtain ⟨u, hu⟩ := clk ω hω.1
      rw [hst _ _ ω hω.1, hst _ _ ω hω.1]
      exact hu.width t
    Seq := fun t ω hω => by
      simp only [hst _ _ ω hω.1]
      set r := min (Rh X G J t ω) (S' ω)
      have h1 := sum_split (hc.val ω hω.1) w r
      have h2 : ∑ i, c1 i / 2 * VV (X ω) w r i = (∑ i, c1 i * VV (X ω) w r i) / 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      unfold Al Ap AA
      rw [h1, hω.2.2]
      ring
    Sl := fun s t h ω hω => by
      obtain ⟨u, hu⟩ := clk ω hω.1
      rw [hst _ _ ω hω.1, hst _ _ ω hω.1, ← Finset.sum_sub_distrib, hC, Finset.sum_mul, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub, abs_mul]
      by_cases hx : xx w i = 0
      · simp [hc1, hx]
      · have h1 := hu.lip hw i (c := m / 2) (by positivity) (fun y hy =>
          hc.Sq_far hf hw hm hω.1 hy i (hsep i hx)) h
        have h2 : |c1 i / 2| = |c1 i| / 2 := by rw [abs_div, abs_two]
        rw [h2]
        calc |c1 i| / 2 * _ ≤ |c1 i| / 2 * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by field_simp
    cell := fun s t h ω hω η hη => by
      obtain ⟨u, hu⟩ := clk ω hω.1
      simp only [hst _ _ ω hω.1] at hη ⊢
      exact hu.cell2 h hη }

end

/-- **No integer multiple of the period survives.** -/
theorem shift_zero [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb e) (hf : FlatW X G Wb)
    (hch : Chain X G Wb) (hw : w.legal) (hq : 0 < q) (hF : F.IsRightContinuous) {p : ℝ} (hp : 0 < p)
    (hcum : ∀ s, 2 + w.cum s 0 ∈ Ioc 0 (p / 2)) {k : ℝ} (hk : p ≤ |k|) :
    ∀ᵐ ω ∂P, ω ∈ G → (∃ t, 0 < (X ω).cap t) → e ω ≠ k := by
  obtain ⟨m, hm, hsep⟩ := exists_sep w
  have hL := hcum .left
  have hR := hcum .right
  rw [t0_eq] at hL hR
  have h1 : ∀ n : ℕ, A0 w ≤ n →
      P {ω | ω ∈ G ∧ 0 < (X ω).cap (Sq X w G Wb e m n ω) ∧ e ω = k} = 0 := fun n hn => by
    obtain ⟨𝓖, A, W, L, R, S, K, C, hK, hC, hD⟩ := shiftData hc hf hch hw hq hF hn hm hsep k (p / 4)
    rcases le_or_gt 0 k with h0 | h0
    · rw [abs_of_nonneg h0] at hk
      exact hD.null (by positivity) hC hK (by linarith [hL.2]) (by linarith [hR.1])
    · rw [abs_of_neg h0] at hk
      exact hD.reflect.null (by positivity) hC hK (by linarith [hR.2]) (by linarith [hL.1])
  have h2 : ∀ᵐ ω ∂P, ∀ n : ℕ, A0 w ≤ n → ¬ (ω ∈ G ∧ 0 < (X ω).cap (Sq X w G Wb e m n ω) ∧ e ω = k) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : A0 w ≤ n
    · have := measure_eq_zero_iff_ae_notMem.1 (h1 n hn)
      filter_upwards [this] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hn
  filter_upwards [h2] with ω h3 hω ⟨t, ht⟩ he
  obtain ⟨M₀, hM₀⟩ := hc.Sq_pos hf hw hm hω ht
  obtain ⟨n, hn⟩ := exists_nat_ge (max M₀ (A0 w))
  exact h3 n ((le_max_right _ _).trans hn) ⟨hω, hM₀ n ((le_max_left _ _).trans hn), he⟩

end IGBlueprint.Lib.N29_4Fin
