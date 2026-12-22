import IGBlueprint.Lib.N11_2FinDefs
import IGBlueprint.Lib.N5_3FinArms
import IGBlueprint.Lib.N6_3FinMeet
import IGBlueprint.Lib.N7_3FinTrav

/-!
# Node 11.2, the step `Scale`

`follows_map`: the image of a curve follows a tube if the images of its successive parts lie in the patches; the clock of
the image is another one, so the division is moved by the change of clock. `scale`: the word is read at the scale `b`
of `Tube.room`, and the chord of the word of the chart is the dilated chord of the word at scale one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_2FinSca

open IGBlueprint IGBlueprint.Lib.N11_2FinDefs

local notation "I" => unitInterval

/-- The times of a division lie in the unit interval. -/
theorem div_mem {T : Tube} {a : ℕ → ℝ} (h : T.division a) : ∀ i ≤ T.n, a i ∈ I := by
  obtain ⟨h0, h1, h2⟩ := h
  have lo : ∀ i ≤ T.n, 0 ≤ a i := by
    intro i
    induction i with
    | zero => exact fun _ => h0.ge
    | succ i ih => exact fun hi => (ih (by omega)).trans (h2 i hi)
  have hi : ∀ j ≤ T.n, a (T.n - j) ≤ 1 := by
    intro j
    induction j with
    | zero => exact fun _ => h1.le
    | succ j ih =>
      intro hj
      refine le_trans ?_ (ih (by omega))
      have := h2 (T.n - (j + 1)) (by omega)
      rwa [show T.n - (j + 1) + 1 = T.n - j by omega] at this
  intro i h
  refine ⟨lo i h, ?_⟩
  have := hi (T.n - i) (by omega)
  rwa [show T.n - (T.n - i) = i by omega] at this

/-- **The image of a curve follows the tube of the images of its parts.** -/
theorem follows_map {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half) (hf : ContinuousOn f (closure half))
    {T : Tube} {a : ℕ → ℝ} (ha : T.division a)
    (h : ∀ i < T.n, ∀ q ∈ (c.part (a i) (a (i+1))).trace, f q ∈ T.patch i) : T.follows (c.map f) := by
  have hI := div_mem ha
  have hF : ContinuousOn (f ∘ c.run) I := hf.comp (N1_2.continuousOn_run c) fun t ht => hc ⟨t, ht, rfl⟩
  have hp : ∀ i < T.n, ∀ t ∈ Icc (a i) (a (i+1)), f (c.run t) ∈ T.patch i := fun i hi t ht => h i hi _ (by
    rw [N15_1.trace_part c (hI i hi.le).1 (ha.2.2 i hi) (hI (i+1) hi).2]
    exact ⟨t, ht, rfl⟩)
  by_cases hL : 0 < Curve.clock (N5_2.rawOf (f ∘ c.run)) 1
  · set Φ := N4_3Rep.Phi (N5_2.rawOf (f ∘ c.run)) with hΦ
    have hmo : Monotone Φ := fun _ _ h => N4_3Rep.Phi_mono _ h
    have hrun : ∀ u : I, (c.map f).run (Φ u) = f (c.run u) := fun u => N5_2.run_Phi hF hL u
    have hj : ∀ i ≤ T.n, ((projIcc (0 : ℝ) 1 zero_le_one (a i) : I) : ℝ) = a i := fun i hi => by
      rw [projIcc_of_mem _ (hI i hi)]
    have hb : T.division fun i => (Φ (projIcc (0 : ℝ) 1 zero_le_one (a i)) : ℝ) := by
      refine ⟨?_, ?_, fun i hi => hmo (monotone_projIcc _ (ha.2.2 i hi))⟩
      · have : projIcc (0 : ℝ) 1 zero_le_one (a 0) = (0 : I) := Subtype.ext ((hj 0 (Nat.zero_le _)).trans ha.1)
        show (Φ (projIcc (0 : ℝ) 1 zero_le_one (a 0)) : ℝ) = 0
        rw [this, hΦ, N4_3Rep.Phi_zero _ hL]; rfl
      · have : projIcc (0 : ℝ) 1 zero_le_one (a T.n) = (1 : I) := Subtype.ext ((hj T.n le_rfl).trans ha.2.1)
        show (Φ (projIcc (0 : ℝ) 1 zero_le_one (a T.n)) : ℝ) = 1
        rw [this, hΦ, N4_3Rep.Phi_one _ hL]; rfl
    refine ⟨_, hb, fun i hi => ?_⟩
    rw [N15_1.trace_part _ (div_mem hb i hi.le).1 (hb.2.2 i hi) (div_mem hb (i+1) hi).2]
    rintro _ ⟨t, ⟨t1, t2⟩, rfl⟩
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj _ hL ⟨t, (div_mem hb i hi.le).1.trans t1, t2.trans (div_mem hb (i+1) hi).2⟩
    have hut : ((Φ u : I) : ℝ) = t := congrArg Subtype.val hu
    rw [← hut] at t1 t2 ⊢
    rcases lt_or_ge (u : ℝ) (a i) with h1 | h1
    · have e : Φ u = Φ (projIcc (0 : ℝ) 1 zero_le_one (a i)) :=
        le_antisymm (hmo (show (u : ℝ) ≤ _ by rw [hj i hi.le]; exact h1.le)) t1
      rw [e, hrun, hj i hi.le]
      exact hp i hi _ ⟨le_rfl, ha.2.2 i hi⟩
    rcases lt_or_ge (a (i+1)) (u : ℝ) with h2 | h2
    · have e : Φ u = Φ (projIcc (0 : ℝ) 1 zero_le_one (a (i+1))) :=
        le_antisymm t2 (hmo (show _ ≤ (u : ℝ) by rw [hj (i+1) hi]; exact h2.le))
      rw [e, hrun, hj (i+1) hi]
      exact hp i hi _ ⟨ha.2.2 i hi, le_rfl⟩
    rw [hrun]
    exact hp i hi _ ⟨h1, h2⟩
  · have hcon : ∀ s ∈ I, (c.map f).run s = (c.map f).start := fun s hs => by
      by_contra hne
      exact hL (N6_3Fin.clock_pos_of_run hF hs hne)
    refine ⟨a, ha, fun i hi => ?_⟩
    rw [N15_1.trace_part _ (hI i hi.le).1 (ha.2.2 i hi) (hI (i+1) hi).2]
    rintro _ ⟨t, ⟨t1, t2⟩, rfl⟩
    have h1 : f (c.run (a i)) ∈ (c.map f).trace := by
      rw [N19_2.trace_map_eq hc hf]
      exact ⟨_, ⟨_, hI i hi.le, rfl⟩, rfl⟩
    obtain ⟨s, hs, hse⟩ := h1
    rw [hcon t ⟨(hI i hi.le).1.trans t1, t2.trans (hI (i+1) hi).2⟩, ← hcon s hs, hse]
    exact hp i hi _ ⟨le_rfl, ha.2.2 i hi⟩

/-- **The step `Scale` of 11.2.** -/
theorem scale : Scale := by
  rintro k δ B N r d T hk hδ ⟨hrd, hext, -⟩ hb hT ⟨b, hb0, hcum, c, a, hc, ha, hbuf⟩
  have hbi : 0 < b⁻¹ := inv_pos.2 hb0
  have hC := N5_3Fin.cum_wdil_div hbi d.w
  have ho : (N61_1.wdil b⁻¹ d.w).ordered := N61_1.ordered_wdil hbi hrd.1
  have hf : ContinuousOn d.f (closure half) := hext.2
  have hD := N17_2Rev.continuous_dilation hb0
  have hDc := N15_6P.dil_closure hb0
  refine ⟨N61_1.wdil b⁻¹ d.w, c, a, ⟨ho, fun s => ?_, fun s x hx => ?_, fun s x hx h => ?_, fun s x hx h => ?_⟩,
    hc, ha, fun U hU => ?_⟩
  · have : ((N61_1.wdil b⁻¹ d.w).atSide s).length = (d.w.atSide s).length := by
      cases s
      · exact (N61_1.length_left _ _).symm
      · exact (N61_1.length_right _ _).symm
    rw [this]; exact (hb s).1
  · rw [hC]; exact (hb s).2 _ (div_nonneg hx hbi.le)
  · rw [hC, div_inv_eq_mul]
    exact (hcum s _ (mul_nonneg hx hb0.le)).1 (mul_lt_mul_of_pos_right h hb0)
  · rw [hC, div_inv_eq_mul]
    refine (hcum s _ (mul_nonneg hx hb0.le)).2 ?_
    have := mul_lt_mul_of_pos_right h hb0
    linarith
  -- the chord of `d.w` is the dilated chord
  have e : chordal k d.w = (chordal k (N61_1.wdil b⁻¹ d.w)).map fun X => X.map (dilation b) := by
    rw [N61_1.chordal_wdil' hk hrd.1 hbi, Measure.map_map (N61_1.measurable_cmap hD) (N61_1.measurable_cmap
      (N17_2Rev.continuous_dilation hbi))]
    have h1 : (fun X : Curve => X.map (dilation b)) ∘ (fun X => X.map (dilation b⁻¹)) = id := funext fun X => by
      have := N61_1.map_map_dil hbi X
      rwa [inv_inv] at this
    rw [h1, Measure.map_id]
  have h1 : T.complete d k univ = chordal k d.w {X | X.finish = pole ∧ T.follows (X.map d.f)} := by
    show Measure.map _ _ _ = _
    rw [Measure.map_apply_of_aemeasurable
      ((N14_1.aemeasurable_map_chordal hk hrd.1 hf).mono_measure Measure.restrict_le_self) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
  rw [h1, e]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply (N61_1.measurable_cmap hD).aemeasurable _)
  filter_upwards [N3_2.ae_trace hk ho] with X hX
  rintro ⟨hfin, a', ha', h'⟩
  refine ⟨?_, ?_⟩
  · have := (N7_3Fin.map_facts hX hD.continuousOn).2.1
    show (X.map (dilation b)).finish = pole
    rw [this, show X.finish = pole from hfin]; rfl
  · show T.follows ((X.map (dilation b)).map d.f)
    rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hX hD.continuousOn hDc hf]
    refine follows_map hX (hf.comp hD.continuousOn hDc) (T := T) ha' fun i hi q hq => ?_
    have hI := div_mem ha'
    have hqc : q ∈ closure half :=
      hX (N6_4Fin.trace_part_sub (hI i hi.le).1 (ha'.2.2 i hi) (hI (i+1) hi).2 hq)
    obtain ⟨z, hz, hzq⟩ := hU i hi q ⟨h' i hi hq, hqc⟩
    exact hbuf i hi z hz ⟨hzq, hqc⟩

end IGBlueprint.Lib.N11_2FinSca
