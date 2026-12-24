import IGBlueprint.Lib.N11_4SqeBeg

/-! # Node 11.4, the strokes: tools for the Borel conditions

`meas_meets`: two curves do not meet in a closed set. `low_cover`: the places with reading at most `-2` are a countable union of closed sets.
`meet_iff`, `first_iff`: a simple curve meets a set only at its start, or only at its finish, in terms of its parts. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Sofar wnd core wal rdg)
open IGBlueprint.Lib.N11_4Sdj (Geo meas_path meas_cross meas_out meas_arc meas_after)
open IGBlueprint.Lib.N11_3Fin (meas_finish)
open Strand (Based)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {A : Scheme}

/-! ### Two curves which meet in a closed set -/

theorem meas_meets {C : Set Sph} (hC : IsClosed C) : MeasurableSet {p : Curve × Curve | Disjoint p.1.trace (p.2.trace ∩ C)} := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  let F : Curve × Curve → ℝ × ℝ → ℝ := fun p s => max (dist (p.1.run s.1) (p.2.run s.2)) (Metric.infDist (p.1.run s.1) C)
  have cF : ∀ p, Continuous (F p) := fun p =>
    (((N17_2Window.continuous_run p.1).comp continuous_fst).dist ((N17_2Window.continuous_run p.2).comp continuous_snd)).max
      ((Metric.continuous_infDist_pt C).comp ((N17_2Window.continuous_run p.1).comp continuous_fst))
  have mF : ∀ s, Measurable fun p => F p s := fun s =>
    (((N1_1.measurable_run s.1).comp measurable_fst).dist ((N1_1.measurable_run s.2).comp measurable_snd)).max
      ((Metric.continuous_infDist_pt C).measurable.comp ((N1_1.measurable_run s.1).comp measurable_fst))
  have e : {p : Curve × Curve | Disjoint p.1.trace (p.2.trace ∩ C)} =
      ⋃ n : ℕ, ⋂ q : ℚ × ℚ, {p | ((q.1 : ℝ), (q.2 : ℝ)) ∈ I ×ˢ I → 1 / ((n : ℝ) + 1) ≤ F p (q.1, q.2)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      have hK : IsCompact (I ×ˢ I : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn ⟨((0 : ℝ), (0 : ℝ)), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ (cF p).continuousOn
      have hpos : 0 < F p s := by
        refine lt_of_le_of_ne (dist_nonneg.trans (le_max_left _ _)) fun h0 => ?_
        have h1 : dist (p.1.run s.1) (p.2.run s.2) = 0 := le_antisymm (h0 ▸ le_max_left _ _) dist_nonneg
        have h2 : Metric.infDist (p.1.run s.1) C = 0 := le_antisymm (h0 ▸ le_max_right _ _) Metric.infDist_nonneg
        have h3 : p.1.run s.1 ∈ C := (hC.mem_iff_infDist_zero hne).2 h2
        exact disjoint_left.1 h ⟨s.1, hs.1, rfl⟩ ⟨⟨s.2, hs.2, (dist_eq_zero.1 h1).symm⟩, h3⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, fun q hq => hn.le.trans (hmin hq)⟩
    · rintro ⟨n, h⟩
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨⟨t, ht, e⟩, h3⟩
      have h0 : F p (s, t) = 0 := by
        show max (dist _ _) _ = 0
        rw [e, dist_self, Metric.infDist_zero_of_mem h3, max_self]
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hcl : IsClosed {v : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ F p v} := isClosed_le continuous_const (cF p)
      have hd : (I ×ˢ I : Set (ℝ × ℝ)) ⊆ closure {v : ℝ × ℝ | v ∈ I ×ˢ I ∧ ∃ q : ℚ × ℚ, ((q.1 : ℝ), (q.2 : ℝ)) = v} := by
        have h1 : (I : Set ℝ) ⊆ closure {v : ℝ | v ∈ I ∧ ∃ q : ℚ, (q : ℝ) = v} := by
          have h2 : (Ioo (0:ℝ) 1) ⊆ closure (Ioo (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo
          have h3 : closure (Ioo (0:ℝ) 1) = I := closure_Ioo zero_ne_one
          refine h3.symm.subset.trans (closure_minimal (h2.trans (closure_mono ?_)) isClosed_closure)
          rintro v ⟨hv, q, rfl⟩
          exact ⟨Ioo_subset_Icc_self hv, q, rfl⟩
        refine (prod_mono h1 h1).trans ?_
        rw [← closure_prod_eq]
        refine closure_mono ?_
        rintro ⟨a, b⟩ ⟨⟨ha, q, rfl⟩, hb, q', rfl⟩
        exact ⟨⟨ha, hb⟩, (q, q'), rfl⟩
      have := closure_minimal (show _ ⊆ {v : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ F p v} by rintro _ ⟨hv, q, rfl⟩; exact h q hv) hcl (hd (show ((s, t) : ℝ × ℝ) ∈ I ×ˢ I from ⟨hs, ht⟩))
      have : 1 / ((n : ℝ) + 1) ≤ F p (s, t) := this
      rw [h0] at this
      exact absurd this (not_le.2 hn)
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => measurableSet_imp _ (measurableSet_le measurable_const (mF _))

/-! ### The reading on the flank -/

/-- A `Gδ` set of distances gives a `Gδ` set of points. -/
theorem gdelta_norm {R : Set ℝ} (h1 : IsGδ R) : IsGδ {q : Sph | ‖value q‖ ∈ R} := by
  have h2 : IsGδ ((fun z : ℂ => (z : Sph)) '' {z : ℂ | ‖z‖ ∈ R}) := by
    obtain ⟨U, hU, e⟩ := (isGδ_iff_eq_iInter_nat).1 (h1.preimage (continuous_norm (E := ℂ)))
    have e : {z : ℂ | ‖z‖ ∈ R} = ⋂ n, U n := e
    rw [e, (OnePoint.coe_injective.injOn).image_iInter_eq]
    exact IsGδ.iInter fun n => (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hU n)).isGδ
  have e : {q : Sph | ‖value q‖ ∈ R} = (fun z : ℂ => (z : Sph)) '' {z : ℂ | ‖z‖ ∈ R} ∪ {q | q = pole ∧ ‖value q‖ ∈ R} := by
    ext q
    induction q using OnePoint.rec with
    | infty =>
      constructor
      · intro h; exact Or.inr ⟨rfl, h⟩
      · rintro (⟨z, -, h⟩ | h)
        · exact absurd h (OnePoint.coe_ne_infty z)
        · exact h.2
    | coe z =>
      constructor
      · intro h; exact Or.inl ⟨z, h, rfl⟩
      · rintro (⟨w, hw, h⟩ | h)
        · rw [← h]; exact hw
        · exact absurd h.1 (OnePoint.coe_ne_infty z)
  rw [e]
  refine h2.union ?_
  exact ((finite_singleton pole).subset fun q h => h.1).isClosed.isGδ

/-- What the values of a wall satisfy holds on a `Gδ` set of points. -/
theorem gdelta_wall (u : Wall) (P : ℝ → Prop) : IsGδ {q : Sph | P (u.val ‖value q‖)} := by
  have h1 : IsGδ {r : ℝ | P (u.val r)} := by
    have e : {r : ℝ | P (u.val r)} = ⋃ J : {J : Finset u.Idx // P (u.bottom + ∑ i ∈ J, u.diff i)},
        ⋂ i : u.Idx, if i ∈ J.1 then Ici (u.pos i) else Iio (u.pos i) := by
      ext r
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      have hv : u.val r = u.bottom + ∑ i ∈ Finset.univ.filter (fun i => u.pos i ≤ r), u.diff i := by
        unfold Wall.val; rw [Finset.sum_filter]
      constructor
      · intro h
        refine ⟨⟨Finset.univ.filter (fun i => u.pos i ≤ r), hv ▸ h⟩, fun i => ?_⟩
        by_cases hi : u.pos i ≤ r
        · simp [hi]
        · simp [hi, not_le.1 hi]
      · rintro ⟨⟨J, hJ⟩, h⟩
        have : Finset.univ.filter (fun i => u.pos i ≤ r) = J := by
          ext i
          have := h i
          by_cases hi : i ∈ J
          · simp only [hi, ite_true, mem_Ici] at this
            simp [hi, this]
          · simp only [hi, ite_false, mem_Iio] at this
            simp [hi, this]
        rw [hv, this]; exact hJ
    rw [e]
    refine IsGδ.iUnion fun J => IsGδ.iInter fun i => ?_
    split_ifs
    · exact isClosed_Ici.isGδ
    · exact isOpen_Iio.isGδ
  exact gdelta_norm h1

theorem low_cover (Φ : Strand A) : ∃ K : ℕ → Set Sph, (∀ n, IsClosed (K n)) ∧ {q | rdg Φ q ≤ -2} = ⋃ n, K n := by
  have h : IsGδ {q | -2 < rdg Φ q} := by
    by_cases hi : Φ.i = true
    · have e : {q | -2 < rdg Φ q} = {q : Sph | 0 < Φ.u.val ‖value q‖} := by
        ext q; simp only [rdg, hi, ite_true, mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [e]; exact gdelta_wall _ _
    · have e : {q | -2 < rdg Φ q} = closure Φ.s.physicalRay ∩ {q : Sph | Φ.u.val ‖value q‖ < 0} := by
        ext q
        simp only [rdg, hi, Bool.false_eq_true, ite_false, mem_ofPred_eq, mem_inter_iff]
        split_ifs with h
        · simp only [h, true_and]
          constructor
          · intro h1
            by_contra h2
            rw [max_eq_left (by linarith [not_lt.1 h2])] at h1
            linarith
          · intro h1
            have := le_max_right 0 (-Φ.u.val ‖value q‖)
            linarith
        · simp [h]
      rw [e]; exact isClosed_closure.isGδ.inter (gdelta_wall _ (· < 0))
  obtain ⟨U, hU, e⟩ := (isGδ_iff_eq_iInter_nat).1 h
  refine ⟨fun n => (U n)ᶜ, fun n => (hU n).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← e]
  ext q; simp

theorem meas_low (Φ : Strand A) : MeasurableSet {q | rdg Φ q ≤ -2} := by
  obtain ⟨K, hK, e⟩ := low_cover Φ
  rw [e]; exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-! ### The clauses in terms of parts -/

theorem meet_iff {σ : Curve} (hs : σ.Simple) (P : Set Sph) :
    σ.trace ∩ P ⊆ {σ.start} ↔ ∀ n : ℕ, Disjoint (σ.part (1 / ((n : ℝ) + 2)) 1).trace P := by
  have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := fun n =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  constructor
  · intro h n
    rw [N15_1.trace_part _ (hn n).1.le (hn n).2.le le_rfl, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hP
    have ht0 : 0 < t := (hn n).1.trans_le ht.1
    exact ht0.ne' (hs ⟨ht0.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h ⟨⟨t, ⟨ht0.le, ht.2⟩, rfl⟩, hP⟩))
  · rintro h _ ⟨⟨t, ht, rfl⟩, hP⟩
    rcases ht.1.eq_or_lt with e | h0
    · rw [← e]; rfl
    · obtain ⟨n, hn1⟩ := exists_nat_one_div_lt h0
      have h2 : 1 / ((n : ℝ) + 2) ≤ t := (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn1.le
      refine absurd hP (disjoint_left.1 (h n) ?_)
      rw [N15_1.trace_part _ (hn n).1.le (hn n).2.le le_rfl]
      exact ⟨t, ⟨h2, ht.2⟩, rfl⟩

theorem first_iff {σ : Curve} (hs : σ.Simple) (V W : Set Sph) :
    σ.trace ∩ (V ∪ (W \ {σ.start})) ⊆ {σ.finish} ↔ ∀ n : ℕ, Disjoint (σ.part 0 (1 - 1 / ((n : ℝ) + 3))).trace V ∧
      Disjoint (σ.part (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))).trace W := by
  have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) < 1 / 2 := fun n =>
    ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])⟩
  have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  constructor
  · intro h n
    obtain ⟨h1, h2⟩ := hn n
    rw [N15_1.trace_part _ le_rfl (by linarith) (by linarith), N15_1.trace_part _ h1.le (by linarith) (by linarith), disjoint_left, disjoint_left]
    constructor
    · rintro _ ⟨t, ht, rfl⟩ hP
      have htI : t ∈ I := ⟨ht.1, by linarith [ht.2]⟩
      have := hs htI one (h ⟨⟨t, htI, rfl⟩, Or.inl hP⟩)
      linarith [ht.2]
    · rintro _ ⟨t, ht, rfl⟩ hP
      have htI : t ∈ I := ⟨h1.le.trans ht.1, by linarith [ht.2]⟩
      have := hs htI one (h ⟨⟨t, htI, rfl⟩, Or.inr ⟨hP, fun e => ?_⟩⟩)
      · linarith [ht.2]
      · have := hs htI ⟨le_rfl, zero_le_one⟩ e
        linarith [ht.1]
  · rintro h _ ⟨⟨t, ht, rfl⟩, hP⟩
    rcases ht.2.eq_or_lt with e | h1
    · rw [e]; rfl
    exfalso
    rcases hP with hP | hP
    · obtain ⟨n, hn1⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
      have h2 : 1 / ((n : ℝ) + 3) ≤ 1 - t := (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn1.le
      refine disjoint_left.1 (h n).1 ?_ hP
      rw [N15_1.trace_part _ le_rfl (by linarith [(hn n).2]) (by linarith [(hn n).1])]
      exact ⟨t, ⟨ht.1, by linarith⟩, rfl⟩
    · have h0 : 0 < t := lt_of_le_of_ne ht.1 fun e => hP.2 (by rw [← e]; rfl)
      obtain ⟨n, hn1⟩ := exists_nat_one_div_lt (lt_min h0 (sub_pos.2 h1))
      have h2 : 1 / ((n : ℝ) + 3) ≤ min t (1 - t) := (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn1.le
      refine disjoint_left.1 (h n).2 ?_ hP.1
      rw [N15_1.trace_part _ (hn n).1.le (by linarith [(hn n).2]) (by linarith [(hn n).1])]
      exact ⟨t, ⟨h2.trans (min_le_left _ _), by linarith [h2.trans (min_le_right _ _)]⟩, rfl⟩

end IGBlueprint.Lib.N11_4Sqe
