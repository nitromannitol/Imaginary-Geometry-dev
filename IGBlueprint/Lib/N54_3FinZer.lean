import IGBlueprint.Lib.N54_3FinDefs

/-!
# Node 54.3: contacts of two rays over one field exist almost surely or almost never

`exists_meet_set`: a contact of two measurable families of lines is a measurable event. `zero_one_step`: step 3. The two lines
are read from the reduced field. A change of scale by 2 moves both lines by one common translation, and it is mixing (24.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N54_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N54_2Fin (Meet Folds frame_pair)

variable {p : Seed}

/-- Contacts of two continuous lines, seen at rational times. -/
theorem exists_meet_set {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ → ℂ} (hf : ∀ q : ℚ, Measurable fun x => f x q)
    (hg : ∀ q : ℚ, Measurable fun x => g x q) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ x, Continuous (f x) → Continuous (g x) → (x ∈ E ↔ Meet (f x) (g x)) := by
  refine ⟨⋃ N : ℕ, ⋂ k : ℕ, ⋃ s : ℚ, ⋃ u : ℚ, {x | |(s : ℝ)| ≤ N ∧ |(u : ℝ)| ≤ N ∧ ‖f x s - g x u‖ < 1 / (k + 1 : ℝ)},
    ?_, fun x h1 h2 => ?_⟩
  · refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun u => ?_
    have h3 : MeasurableSet {x | ‖f x s - g x u‖ < 1 / (k + 1 : ℝ)} :=
      measurableSet_lt ((hf s).sub (hg u)).norm measurable_const
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter h3)
  · simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    set G : ℝ × ℝ → ℝ := fun q => ‖f x q.1 - g x q.2‖ with hG
    have hGc : Continuous G := ((h1.comp continuous_fst).sub (h2.comp continuous_snd)).norm
    constructor
    · rintro ⟨N, hN⟩
      have hK : IsCompact (Icc (-(N : ℝ)) N ×ˢ Icc (-(N : ℝ)) N) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨(0, 0), by simp⟩ hGc.continuousOn
      refine ⟨q.1, q.2, ?_⟩
      have h0 : G q = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨s, u, hs, hu, h⟩ := hN k
        have h3 : G q ≤ G (s, u) := hmin ⟨abs_le.1 hs, abs_le.1 hu⟩
        have h4 : G (s, u) < 1 / (k + 1 : ℝ) := h
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)
    · rintro ⟨s, u, h⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (|s| + |u| + 1)
      refine ⟨N, fun k => ?_⟩
      have h0 : G (s, u) < 1 / (k + 1 : ℝ) := by
        have : G (s, u) = 0 := by simp [hG, h]
        rw [this]; positivity
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hGc continuous_const) (s, u) h0
      obtain ⟨s', a1, a2⟩ := exists_rat_btwn (show s < s + min δ 1 by linarith [lt_min hδ one_pos])
      obtain ⟨u', b1, b2⟩ := exists_rat_btwn (show u < u + min δ 1 by linarith [lt_min hδ one_pos])
      have m1 := min_le_left δ 1
      have m2 := min_le_right δ 1
      refine ⟨s', u', ?_, ?_, ?_⟩
      · have := abs_add_le s (s' - s); rw [add_sub_cancel, abs_of_pos (sub_pos.2 a1)] at this
        linarith [abs_nonneg u]
      · have := abs_add_le u (u' - u); rw [add_sub_cancel, abs_of_pos (sub_pos.2 b1)] at this
        linarith [abs_nonneg s]
      · have h5 : ((s' : ℝ), (u' : ℝ)) ∈ Metric.ball (s, u) δ := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨by rw [abs_of_pos (sub_pos.2 a1)]; linarith, by rw [abs_of_pos (sub_pos.2 b1)]; linarith⟩
        exact hb h5

theorem meet_iff (f g : ℝ → ℂ) : Meet f g ↔ (range f ∩ range g).Nonempty := by
  constructor
  · rintro ⟨s, t, h⟩; exact ⟨f s, ⟨s, rfl⟩, t, h.symm⟩
  · rintro ⟨_, ⟨s, rfl⟩, t, h⟩; exact ⟨s, t, h.symm⟩

/-- Contacts after a common translation of both lines. -/
theorem meet_move {f g f' g' : ℝ → ℂ} {w : ℂ} (hf : range f' = (fun z => z + w) '' range f)
    (hg : range g' = (fun z => z + w) '' range g) : Meet f' g' ↔ Meet f g := by
  rw [meet_iff, meet_iff, hf, hg, ← image_inter (add_left_injective w), image_nonempty]

theorem meet_deck (f g : ℝ → ℂ) (n : ℤ) : Meet (deck n ∘ f) (deck n ∘ g) ↔ Meet f g :=
  exists_congr fun _ => exists_congr fun _ => ⟨N54_2Fin.deck_inj, congrArg _⟩

/-- **Step 3.** -/
theorem zero_one_step (hp : p.good) (hk : p.q < 4) : ZeroOne p := by
  intro Φ S F α β n hne
  have hr := r_pos hp
  have hΦ := F.version
  have hg := frame_pair hp F α β
  have hwp : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  have := hwp.1
  set d : ℝ := (β - α) * p.σ with hd
  -- the reader of the lines, and the change of scale
  have hMix := N24_5.Closed.n24_4 p hp
  obtain ⟨J, L, hJ, hshape, hLm, hprop, hread⟩ := N29_2.exists_canonical_line_reader_with_index hp hΦ.1
  have hreg₀ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ N29_1.LogProps e :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and (N28_4Fin.Rk.ae_logProps hp hk)
  have hreg : ∀ᵐ y ∂wpField p.r, ((Φ y).generated ∧ N29_1.LogProps (Φ y)) ∧ Continuous (Φ y).tipLog :=
    N29_2Closed.ae_planeVersion_of_property hp hΦ (Q := fun e => (e.generated ∧ N29_1.LogProps e) ∧ Continuous e.tipLog)
      (hreg₀.and (N28_4Fin.Rk.ae_continuous_tipLog hp hk))
  have hgen : ∀ᵐ y ∂wpField p.r, (Φ y).generated ∧ (Φ y).normalized :=
    N29_2Closed.ae_planeVersion_of_property hp hΦ (Q := fun e => e.generated ∧ e.normalized)
      ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => ⟨he.1, he.2.2⟩)
  obtain ⟨B, hB, hBe⟩ := N29_1.exists_measurable_bankRead p
  have hlim := N29_2Closed.ae_canonicalBank_limit hp (hg.2.2.2.1 0) hΦ hreg₀ J hJ L hshape hread B hB hBe
  have heq := N29_2Closed.ae_dyadic_bank_equality hp hΦ hMix.1 hgen J B hBe hlim
  have hdiff := N29_1.relative_driver_of_bank_equality hp J d heq
  have htrans := N29_2Closed.canonical_covariance_of_relative_driver hp d hΦ hMix.1 J L
    (hreg.mono fun _ h => ⟨h.1.1, h.1.2.ne⟩) hshape hdiff
  have hD := N29_2Closed.wpField_mixing_of_joint hp hMix
  have hDm : Measurable (dyadicField p) := N24_5.measurable_inChart_scale hr two_ne_zero _
  have hRm := N29_1.measurable_modField_raise hr d
  -- the event
  let f := fun y : WPField p.r => deck (N29_2.angleOffset p d y) ∘ L (y.raise d)
  let g := fun y : WPField p.r => deck n ∘ L y
  have hfm (q : ℚ) : Measurable fun y => f y q := by
    have h1 := (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp (N29_2.measurable_angleOffset hp d)
    exact ((hLm q).comp hRm).add ((h1.const_mul _).mul_const _)
  have hgm (q : ℚ) : Measurable fun y => g y q := (hLm q).add measurable_const
  obtain ⟨E, hE, hEm⟩ := exists_meet_set hfm hgm
  have hdc : ∀ i : ℤ, Continuous (deck i) := fun i => by unfold deck; fun_prop
  have hLc : ∀ᵐ y ∂wpField p.r, Continuous (L y) := by
    filter_upwards [hreg] with y hy
    rw [hshape y hy.1.1 hy.1.2.ne]
    exact (hdc _).comp hy.2
  have hLrc : ∀ᵐ y ∂wpField p.r, Continuous (L (y.raise d)) := by
    refine ae_of_ae_map hRm.aemeasurable (p := fun y => Continuous (L y)) ?_
    rwa [N29_1.wpField_map_raise hp d]
  have hiff : ∀ᵐ y ∂wpField p.r, y ∈ E ↔ Meet (f y) (g y) := by
    filter_upwards [hLc, hLrc] with y h1 h2
    exact hEm y ((hdc _).comp h2) ((hdc _).comp h1)
  have hiffD : ∀ᵐ y ∂wpField p.r, dyadicField p y ∈ E ↔ Meet (f (dyadicField p y)) (g (dyadicField p y)) := by
    refine ae_of_ae_map hDm.aemeasurable (p := fun y => y ∈ E ↔ Meet (f y) (g y)) ?_
    rwa [hD.1.2]
  have hinv : dyadicField p ⁻¹' E =ᵐ[wpField p.r] E := by
    filter_upwards [hiff, hiffD, htrans] with y h1 h2 ⟨w, h3, h4⟩
    refine propext (h2.trans ((meet_move h4 ?_).trans h1.symm))
    show range (deck n ∘ L (dyadicField p y)) = (fun z => z + w) '' range (deck n ∘ L y)
    rw [range_comp, range_comp, h3, image_image, image_image]
    congr 1
    funext z
    simp [deck, add_right_comm]
  -- the lines of the samples
  let Y := fun h : PlaneField => reduceField p.r (moveField ⊤ 0 (α * p.σ) h)
  have hY : HasLawOn (plaw p) Y (wpField p.r) := N29_2Closed.RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hYr : ∀ᵐ h ∂plaw p, (Meet (lf p S h β 0) (lf p S h α n) ↔ Y h ∈ E) := by
    have h1 : ∀ᵐ h ∂plaw p, Y h ∈ E ↔ Meet (f (Y h)) (g (Y h)) :=
      ae_of_ae_map hY.1 (p := fun y => y ∈ E ↔ Meet (f y) (g y)) (by rwa [hY.2])
    filter_upwards [h1, N29_2Closed.ae_canonical_pair_readout hp hg hΦ L hread hreg₀] with h h2 h3
    rw [h2]
    set m := ⌊moveField ⊤ 0 (α * p.σ) h (unitTest ⊤) / p.r⌋
    have a1 : lf p S h α 0 = deck m ∘ L (Y h) := h3.1
    have a2 : lf p S h β 0 = deck m ∘ f (Y h) := h3.2.1
    have a3 : lf p S h α n = deck m ∘ g (Y h) := funext fun s => by
      have := lf_deck (p := p) (S := S) (h := h) (α := α) 0 n s
      rw [zero_add, a1] at this
      rw [this]
      show deck n (deck m _) = deck m (deck n _)
      rw [N29_1.deck_deck, N29_1.deck_deck, add_comm]
    rw [a2, a3, meet_deck]
  rcases N29_2.mixing_zero_one_ae hD hDm hE hinv with h0 | h1
  · refine absurd ?_ hne
    have h2 : ∀ᵐ h ∂plaw p, Y h ∉ E :=
      ae_of_ae_map hY.1 (p := fun y => y ∉ E) (by rw [hY.2]; exact measure_eq_zero_iff_ae_notMem.1 h0)
    filter_upwards [h2, hYr] with h a b c using a (b.1 c)
  · have h2 : ∀ᵐ h ∂plaw p, Y h ∈ E :=
      ae_of_ae_map hY.1 (p := fun y => y ∈ E) (by rw [hY.2]; exact (mem_ae_iff_prob_eq_one hE).2 h1)
    filter_upwards [h2, hYr] with h a b using b.2 a

end IGBlueprint.Lib.N54_3Fin
