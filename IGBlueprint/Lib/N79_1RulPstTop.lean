import IGBlueprint.Lib.N79_1RulPstFct

/-!
# `PastRun` from its parts

`pastRun_of_law`: `PastRun` from the clock, the measurable line and the conditional law at one stop. `pastRun_of`: from the five parts of
`N79_1RulPstPts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr run_cont)
open IGBlueprint.Lib.N79_1RulWst (runTo firstAt PastRun)

attribute [local instance] N22_1Fin.fldStd

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {n : ℕ} {h : Fld I.window}

/-- There is at most one line up to a level. -/
theorem reach_unique (hn : ∀ L M, I.lineBefore p h second L → I.lineBefore p h second M → L.Prefix M ∨ M.Prefix L) {L M : Curve}
    (hL : Reach p I second n h L) (hM : Reach p I second n h M) : L = M := by
  have key : ∀ L M : Curve, Reach p I second n h L → Reach p I second n h M → L.Prefix M → L = M := fun L M hL hM ⟨t, ht, e⟩ => by
    obtain ⟨w, hw, hw'⟩ := hL.2.1
    have h1 : M.run t = pt w := by rw [← hw, ← e, part_finish]
    have h2 : t = 1 := by
      by_contra h3
      have h4 := hM.2.2 t ⟨ht.1, lt_of_le_of_ne ht.2 h3⟩
      rw [h1] at h4
      exact h4.ne hw'
    rw [← e, h2, part_all]
  rcases hn L M hL.1 hM.1 with h1 | h1
  · exact key L M hL hM h1
  · exact (key M L hM hL h1).symm

theorem mover_reach (H : ∃ L, Reach p I second n h L) : Reach p I second n h (mover p I second n h) := by
  unfold mover; rw [dite_eq_left H]; exact H.choose_spec

/-- **One field.** From the track to the facts on the stops. -/
theorem facts_of_tracks (hI : I.marked) {D : Chamber} (hD : D.marked)
    (hn : ∀ L M, I.lineBefore p h second L → I.lineBefore p h second M → L.Prefix M ∨ M.Prefix L) {X : HalfPath} (hX : X.valid)
    (hi : Function.Injective X.η) {c : ℝ≥0∞} (hT : RunTracks p I second D n h X c) {κ : Curve → ℝ≥0} (hκ : ∀ s : ℝ≥0, κ (runTo X s) = s) :
    Facts I D n (mover p I second n h) X c fun C => κ (back D C) := by
  by_cases H : ∃ L, Reach p I second n h L
  · have hR := mover_reach H
    set L := mover p I second n h with hL
    by_cases hc : D.enter ∈ L.trace ∧ L.finish ≠ D.enter
    · have hC : Comes p I second D n h L := ⟨hR.1, hR.2.1, hR.2.2, hc.1, hc.2⟩
      obtain ⟨h0, t, ht, h1, e⟩ := hT.1 L hC
      have hfm : D.first L ∈ Icc (0 : ℝ) 1 := first_mem L _
      have hfl : D.first L < 1 := lt_of_le_of_ne hfm.2 fun h7 => hc.2 (by
        have h8 := (N17_2Step.firstTime_spec hc.1).2
        rw [← h8]; show L.run 1 = L.run (D.first L); rw [h7])
      obtain ⟨r₀, ρ, hW, hW1⟩ := exists_walk hR.1.1 hfm.1 hfl (chart_cont hD) (chart_inj hD) hX hi h0 ht h1 e
      have hfin : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (L.run t)) = L.run t := fun t ht => (N79_1Gwg.run_left hI.2.2.2.1 hR.1.2.2.2.1 ht).2
      refine facts_of_tr (r₀ := r₀) (ρ := ρ) ⟨hD, hX, hR.1.1, hc.1, hc.2, ?_, fun t ht => ?_, fun t ht => ?_, hW, hW1⟩ hκ
      · obtain ⟨w, hw, hw'⟩ := hR.2.1; exact ⟨w, hw', hw.symm⟩
      · rintro ⟨w, hw, e⟩
        have h2 := hR.2.2 t ht
        rw [← e] at h2
        exact h2.ne hw
      · rw [← hfin t ht]; exact OnePoint.coe_ne_infty _
    · have h0 : c = 0 := hT.2 fun ⟨M, hM⟩ => hc (by
        rw [reach_unique hn hR ⟨hM.1, hM.2.1, hM.2.2.1⟩]; exact hM.2.2.2)
      rw [h0]
      exact facts_of_none (none_of_simple hR.1.1 fun h1 => by_contra fun h2 => hc ⟨h1, h2⟩)
  · have h0 : c = 0 := hT.2 fun ⟨M, hM⟩ => H ⟨M, hM.1, hM.2.1, hM.2.2.1⟩
    rw [h0]
    have h1 : mover p I second n h = Curve.const (I.start second) := by unfold mover; rw [dite_eq_right H]
    rw [h1]
    exact facts_of_none (none_of_const _)

/-- What is known at a stop is known at a later one: the earlier stop `T` is read from the later one `T'` by the map `u`. -/
theorem nest_read {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {T T' : Ω → Curve} {u : Curve → Curve} {V V' : Set Curve} {clk : Curve → ℝ≥0}
    {N E : Set Ω} (hT : Measurable T) (hT' : Measurable T') (hu : Measurable u) (hV : MeasurableSet V) (hV' : MeasurableSet V') (hc : Measurable clk)
    (hE : MeasurableSet[readSigma Q T] E) (hB : MeasurableSet[readSigma Q T] (T ⁻¹' V ∩ Nᶜ)) (hB' : MeasurableSet[readSigma Q T'] (T' ⁻¹' V' ∩ Nᶜ))
    (hN : ∀ᵐ x ∂Q, x ∉ N) (h1 : ∀ x, x ∉ N → T x ∈ V → T' x ∈ V' → clk (T x) < clk (T' x) → u (T' x) = T x) (h2 : ∀ x, u (T' x) ∈ V → u (T' x) = T x) :
    MeasurableSet[readSigma Q T'] (E ∩ (T ⁻¹' V ∩ Nᶜ) ∩ (T' ⁻¹' V' ∩ Nᶜ ∩ {x | clk (T x) < clk (T' x)})) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hE'⟩ := N21_3.known_of_readSigma Q T hE
  have m1 := N21_3.readSigma_le Q T
  have m2 := N21_3.readSigma_le Q T'
  have hcu : Measurable fun C => clk (u C) := hc.comp hu
  have hU'm : MeasurableSet (u ⁻¹' U ∩ (u ⁻¹' V ∩ (V' ∩ {C | clk (u C) < clk C}))) :=
    (hu hU).inter ((hu hV).inter (hV'.inter (measurableSet_lt hcu hc)))
  have hc1 : Measurable fun x => clk (T x) := hc.comp hT
  have hc2 : Measurable fun x => clk (T' x) := hc.comp hT'
  refine N42_1Fin.mem_readSigma.2 ⟨((m1 _ hE).inter (m1 _ hB)).inter ((m2 _ hB').inter (measurableSet_lt hc1 hc2)), _, ⟨_, hU'm, rfl⟩, ?_⟩
  filter_upwards [hE', hN] with x b1 b2
  constructor
  · rintro ⟨⟨a1, a2⟩, a3, a4⟩
    have h5 := h1 x b2 a2.1 a3.1 a4
    refine ⟨?_, ?_, a3.1, ?_⟩
    · show u (T' x) ∈ U; rw [h5]; exact b1.1 a1
    · show u (T' x) ∈ V; rw [h5]; exact a2.1
    · show clk (u (T' x)) < clk (T' x); rw [h5]; exact a4
  · rintro ⟨a1, a2, a3, a4⟩
    have h5 := h2 x a2
    have a1 : u (T' x) ∈ U := a1
    have a2 : u (T' x) ∈ V := a2
    have a4 : clk (u (T' x)) < clk (T' x) := a4
    rw [h5] at a1 a2 a4
    exact ⟨⟨b1.2 a1, a2, b2⟩, ⟨a3, b2⟩, a4⟩

/-- **`PastRun` from the conditional law at one stop.** -/
theorem pastRun_of_law (hM : MoverStep) (hC : ClockStep) (hS : StopLaw) : PastRun := by
  obtain ⟨κ, η, hκm, hηm, hcl⟩ := hC
  intro p hp hL I hI hs hm second K hK
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin' : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have t1 := push (T := fun A => ∀ᵐ h ∂K A, Lines p I second h) hK.1
    (N8_1Fin.given_ae hK (p := fun z => Lines p I second z.2) (lines_ae hL hI hs second))
  -- measurable versions of the line
  choose! Λ l1 l2 using fun (n : ℕ) (hn : 1 / ((n : ℝ) + 1) < I.modulus) => (hM p hp hL I hI hs hm second n hn)
  have t2 := push (T := fun A => ∀ᵐ h ∂K A, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → mover p I second n h = Λ n h) hK.1
    (N8_1Fin.given_ae hK (p := fun z => ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → mover p I second n z.2 = Λ n z.2) (by
      refine ae_all_iff.2 fun n => ?_
      by_cases hn : 1 / ((n : ℝ) + 1) < I.modulus
      · exact (ae_restrict_of_ae (l2 n hn)).mono fun h hh _ => hh
      · exact .of_forall fun h h' => absurd h' hn))
  filter_upwards [t1, t2, hS p hp hL I hI hs hm second K hK] with A a1 a2 a3 D hD a w g1 g2 g3 n hn X c hX hT
  have hQ : IsProbabilityMeasure (K A) := by
    have h1 : IsProbabilityMeasure ((K A).map (readDisk p I second D a)) := by rw [g3.2]; exact N7_1F.isProb_word p.q w
    exact Measure.isProbabilityMeasure_of_map g3.1
  have hdm : D.marked := (hD.elim (fun h => h.1) fun h => h.1).2.1
  set Q := K A with hQd
  choose X' θ v1 v2 v3 v4 v5 using fun h => hcl (X h) (hX h).1 (hX h).2
  set c' : Fld I.window → ℝ≥0∞ := fun h => if c h = ⊤ then ⊤ else (θ h (c h).toNNReal : ℝ≥0) with hc'
  have e1 : ∀ h, c h = ⊤ ↔ c' h = ⊤ := fun h => by
    simp only [hc']; split_ifs with h1
    · exact ⟨fun _ => rfl, fun _ => h1⟩
    · exact ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 ENNReal.coe_ne_top⟩
  have e2 : ∀ h, c h = 0 ↔ c' h = 0 := fun h => by
    simp only [hc']; split_ifs with h1
    · rw [h1]
    · have h0 : θ h 0 = 0 := le_antisymm (by simpa using (θ h).monotone (zero_le (a := (θ h).symm 0))) (zero_le (a := _))
      rw [ENNReal.coe_eq_zero]
      conv_rhs => rw [← h0, (θ h).injective.eq_iff]
      exact ⟨fun h2 => by rw [h2]; rfl, fun h2 => (ENNReal.toNNReal_eq_zero_iff _).1 h2 |>.resolve_right h1⟩
  have e3 : ∀ h, runTo (X' h) (c' h) = upTo (X h) (c h) := fun h => by
    simp only [hc']; split_ifs with h1
    · rw [h1]; unfold runTo upTo ending; rw [ite_eq_left rfl, ite_eq_left rfl, part_all, v3]
    · rw [v4, ENNReal.coe_toNNReal h1]
  have hT' : ∀ᵐ h ∂Q, RunTracks p I second D n h (X' h) (c' h) := by
    filter_upwards [hT] with h b1
    refine ⟨fun L hL => ?_, fun h0 => (e2 h).1 (b1.2 h0)⟩
    obtain ⟨h1, t, ht, h2, h3⟩ := b1.1 L hL
    exact ⟨pos_iff_ne_zero.2 fun h0 => h1.ne' ((e2 h).2 h0), t, ht, h2.imp id (e1 h).1, by rw [e3]; exact h3⟩
  set L := Λ n with hLd
  have hLm : Measurable L := l1 n hn
  have hLe : L =ᵐ[Q] mover p I second n := a2.mono fun h hh => (hh n hn).symm
  set clk : Curve → ℝ≥0 := fun C => κ (back D C) with hclk
  have hclkm : Measurable clk := hκm.comp (measurable_back hdm)
  have hF : ∀ᵐ h ∂Q, Facts I D n (L h) (X' h) (c' h) clk := by
    filter_upwards [a1, hT', hLe] with h b1 b2 b3
    rw [b3]
    exact facts_of_tracks hI hdm b1.2 (v1 h) (v2 h) b2 fun s => (v5 h s 0).1
  -- the good fields
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hF)
  have hG : ∀ h, h ∉ N → Facts I D n (L h) (X' h) (c' h) clk := fun h hh => by_contra fun h1 => hh (hN1 h1)
  have hNae : ∀ᵐ h ∂Q, h ∉ N := measure_eq_zero_iff_ae_notMem.1 hN3
  set S : ℕ → Fld I.window → Curve := fun i h => (L h).through (ball i) with hSd
  have hSm : ∀ i, Measurable (S i) := fun i => (N37_3.measurable_through (isClosed_ball i)).comp hLm
  set B : ℕ → Set (Fld I.window) := fun i => S i ⁻¹' Live I D n i ∩ Nᶜ with hBd
  set τ : ℕ → Fld I.window → ℝ≥0 := fun i h => clk (S i h) with hτd
  have hnull : ∀ i s, MeasurableSet s → Q s = 0 → MeasurableSet[readSigma Q (S i)] s := fun i s h1 h2 => N42_1Fin.readSigma_null s h1 h2
  have hB : ∀ i, MeasurableSet[readSigma Q (S i)] (B i) := fun i =>
    @MeasurableSet.inter _ (readSigma Q (S i)) _ _ (N42_1Fin.observed_le_readSigma (hSm i) _ ⟨_, measurableSet_live I D n i, rfl⟩)
      (@MeasurableSet.compl _ _ (readSigma Q (S i)) (hnull i N hN2 hN3))
  have hread : ∀ i {Y : Type} [MeasurableSpace Y] {g : Curve → Y}, Measurable g → Measurable[readSigma Q (S i)] fun h => g (S i h) :=
    fun i _ _ g hg => N21_3.measurable_readSigma Q hg (hg.comp (hSm i)) fun _ => rfl
  have hStop : ∀ i, ∀ᵐ h ∂Q, (L h).through (ball i) ∈ Live I D n i →
      (τ i h : ℝ≥0∞) < c' h ∧ onward D ((L h).through (ball i)) = (runTo (X' h) (τ i h)).map D.chart := fun i =>
    hF.mono fun h b1 b2 => ⟨(b1.time i b2).1, (b1.time i b2).2.1⟩
  choose W w1 w2 w3 w4 using fun i => a3 D hD a w g1 g2 g3 n hn X' c' (fun h => ⟨v1 h, v2 h⟩) hT' L hLm hLe i (τ i) (hStop i)
  refine ⟨X', c', fun i => readSigma Q (S i), B, τ, W, fun h => ⟨v1 h, v2 h⟩, .of_forall fun h => ⟨e1 h, e2 h, e3 h⟩, ?_,
    ae_all_iff.2 fun i => (w2 i).mono fun h b1 b2 => (b1 b2.1).2, exitSet I D n, isClosed_exitSet I hdm n, hF.mono fun h b1 => b1.exit⟩
  refine
    { le := fun i => N21_3.readSigma_le _ _
      null := hnull
      here := hB
      time := fun i => (hread i hclkm).indicator (hB i)
      path := fun i t => ?_
      nest := fun i j E hE => ?_
      inj := ?_
      early := ?_
      dense := ?_
      drive := fun i => (w1 i).indicator (hB i)
      mem := ?_
      law := fun i φ => (w3 i φ).mono fun h b1 b2 => b1 b2.1
      proj := fun i V hV g Ξ E hE hEB => w4 i V hV g Ξ E hE fun h hh => ⟨(hEB h hh).1.1, (hEB h hh).2⟩ }
  · have h1 : (B i).indicator (fun h => (X' h).η (min t (τ i h))) = (B i).indicator fun h => η (back D (S i h)) t := by
      refine indicator_congr fun h hh => ?_
      have h2 := ((hG h hh.2).time i hh.1).2.2
      show (X' h).η (min t (clk (S i h))) = η (back D ((L h).through (ball i))) t
      rw [h2, (v5 h _ t).2]
    rw [h1]
    exact (hread i ((hηm t).comp (measurable_back hdm))).indicator (hB i)
  · refine nest_read (hSm i) (hSm j) (N37_3.measurable_through (isClosed_ball i)) (measurableSet_live I D n i) (measurableSet_live I D n j) hclkm hE
      (hB i) (hB j) hNae (fun h h1 h2 h3 h4 => (hG h h1).nest i j h3 h2 h4) fun h h1 => Tr.stop_back h1
  · exact hF.mono fun h b1 i j hi hj e => b1.inj i j hi.1 hj.1 e
  · exact hF.mono fun h b1 i hi => (b1.time i hi.1).1
  · filter_upwards [hF, hNae] with h b1 b2 s t hst ht
    obtain ⟨i, h1, h2, h3⟩ := b1.dense s t hst ht
    exact ⟨i, ⟨h1, b2⟩, h2, h3⟩
  · refine ae_all_iff.2 fun i => (w2 i).mono fun h b1 b2 => (b1 b2.1).1

/-- **`PastRun` from the five parts.** -/
theorem pastRun_of (hM : MoverStep) (hC : ClockStep) (hP : PairLocStep) (hV : ValueStep) (hS : CondStep) : PastRun :=
  pastRun_of_law hM hC (hS hM hP hV)

end IGBlueprint.Lib.N79_1RulPst
