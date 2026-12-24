import IGBlueprint.Lib.N11_4SqeMet
import IGBlueprint.Lib.N11_4ShhBrl
import IGBlueprint.Lib.N11_4SdoLin
import IGBlueprint.Lib.N9_3FinMarks

/-! # Node 11.4, the middle of a walk, `BackStep`: the dead points of the flank

For the second walk the set `ded Φ y` depends on `y`. `ded_iff`: a dead point is in the fixed set `Dst` (which is a countable union of closed sets), or it is the
first point of `y` on the ray after a gap which begins at a rational point. `ana_miss`: that a curve misses `wal Φ y ∩ ded Φ y` is an analytic condition on the
two curves. `meas_dead`: `q ∈ ded Φ y` is a Borel condition. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (wal rdg ded)
open IGBlueprint.Lib.N11_4Sqe (meas_meets low_cover)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem ana_union {X : Type} [MeasurableSpace X] {S T : Set X} (hS : Ana S) (hT : Ana T) : Ana (S ∪ T) := by
  have h := ana_iUnion (S := fun n : ℕ => if n = 0 then S else T) fun n => by
    show Ana (if n = 0 then S else T)
    split_ifs
    · exact hS
    · exact hT
  refine (congrArg Ana (Set.ext fun x => ?_)).mp h
  constructor
  · rintro ⟨n, hn⟩
    have hn : x ∈ if n = 0 then S else T := hn
    split_ifs at hn
    · exact Or.inl hn
    · exact Or.inr hn
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-! ### Sets which depend on the modulus -/

theorem gdelta_norm {S : Set ℝ} (h1 : IsGδ S) : IsGδ {q : Sph | ‖value q‖ ∈ S} := by
  have h2 : IsGδ ((fun z : ℂ => (z : Sph)) '' {z : ℂ | ‖z‖ ∈ S}) := by
    obtain ⟨U, hU, e⟩ := (isGδ_iff_eq_iInter_nat).1 (h1.preimage (continuous_norm (E := ℂ)))
    have e : {z : ℂ | ‖z‖ ∈ S} = ⋂ n, U n := e
    rw [e, (OnePoint.coe_injective.injOn).image_iInter_eq]
    exact IsGδ.iInter fun n => (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hU n)).isGδ
  have e : {q : Sph | ‖value q‖ ∈ S} = (fun z : ℂ => (z : Sph)) '' {z : ℂ | ‖z‖ ∈ S} ∪ {q | q = pole ∧ ‖value q‖ ∈ S} := by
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
  exact h2.union ((finite_singleton pole).subset fun q h => h.1).isClosed.isGδ

/-- Just before `t` the wall is negative. -/
def Neg (u : Wall) : Set ℝ := Ioi 0 ∩ {t | u.prior t < 0}

theorem gdelta_neg (u : Wall) : IsGδ (Neg u) := by
  refine isOpen_Ioi.isGδ.inter ?_
  have e : {r : ℝ | u.prior r < 0} = ⋃ J : {J : Finset u.Idx // u.bottom + ∑ i ∈ J, u.diff i < 0},
      ⋂ i : u.Idx, if i ∈ J.1 then Ioi (u.pos i) else Iic (u.pos i) := by
    ext r
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    have hv : u.prior r = u.bottom + ∑ i ∈ Finset.univ.filter (fun i => u.pos i < r), u.diff i := by
      unfold Wall.prior; rw [Finset.sum_filter]
    constructor
    · intro h
      refine ⟨⟨Finset.univ.filter (fun i => u.pos i < r), hv ▸ h⟩, fun i => ?_⟩
      by_cases hi : u.pos i < r
      · simp [hi]
      · simp [hi, not_lt.1 hi]
    · rintro ⟨⟨J, hJ⟩, h⟩
      have : Finset.univ.filter (fun i => u.pos i < r) = J := by
        ext i
        have := h i
        by_cases hi : i ∈ J
        · simp only [hi, ite_true, mem_Ioi] at this
          simp [hi, this]
        · simp only [hi, ite_false, mem_Iic] at this
          simp [hi, this]
      rw [hv, this]; exact hJ
  rw [e]
  refine IsGδ.iUnion fun J => IsGδ.iInter fun i => ?_
  split_ifs
  · exact isOpen_Ioi.isGδ
  · exact isClosed_Iic.isGδ

/-! ### The points of the ray -/

variable {A : Scheme} (Φ : Strand A)

/-- The point of the ray at the distance `r`. -/
def pnt (r : ℝ) : Sph := realPt (Φ.s.sign * r)

theorem pnt_cont : Continuous (pnt Φ) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

variable {Φ}

theorem pnt_ray {r : ℝ} (hr : 0 < r) : pnt Φ r ∈ closure Φ.s.physicalRay := subset_closure ⟨_, (N11_4Sdo.ray_sign hr).1, rfl⟩

theorem pnt_norm {r : ℝ} (hr : 0 ≤ r) : ‖value (pnt Φ r)‖ = r := by
  show ‖((Φ.s.sign * r : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, N10_7Fin.abs_sgn, abs_of_nonneg hr]

theorem ray_pnt {q : Sph} (hq : q ∈ closure Φ.s.physicalRay) (h0 : 0 < ‖value q‖) : q = pnt Φ ‖value q‖ := by
  rw [N10_7Fin.closure_ray] at hq
  rcases N9_3Fin.rim_cases hq with rfl | ⟨t', ht, rfl⟩
  · exact absurd h0 (by show ¬(0 < ‖(0 : ℂ)‖); simp)
  obtain ⟨t, rfl⟩ : ∃ t, t' = Φ.s.sign * t := ⟨Φ.s.sign * t', by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]⟩
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul] at ht
  exact congrArg (pnt Φ) (pnt_norm (Φ := Φ) ht).symm

theorem pnt_neg {r : ℝ} (hr : r < 0) : pnt Φ r ∉ closure Φ.s.physicalRay := fun h => by
  rw [N10_7Fin.closure_ray] at h
  rcases N9_3Fin.rim_cases h with h | ⟨t, ht, h⟩
  · exact OnePoint.coe_ne_infty _ h
  · have := N7_3Fin.realPt_inj h
    rw [← this, ← mul_assoc, N7_3Fin.sign_sq, one_mul] at ht
    exact absurd ht (not_le.2 hr)

theorem rdg_neg (hi : Φ.i = false) {r : ℝ} (hr : r < 0) : rdg Φ (pnt Φ r) = -2 := by
  unfold rdg; rw [hi, ite_eq_right Bool.false_ne_true, ite_eq_right (pnt_neg hr)]

theorem rdg_pos (hi : Φ.i = false) {r : ℝ} (hr : 0 < r) : rdg Φ (pnt Φ r) = -2 + max 0 (-Φ.u.val r) := by
  unfold rdg; rw [hi, ite_eq_right Bool.false_ne_true, ite_eq_left (pnt_ray hr), pnt_norm hr.le]

theorem wal_y (hi : Φ.i = false) (y : Curve) : wal Φ y = y.trace := by
  unfold wal flk; rw [ite_eq_left rfl, hi, ite_eq_right Bool.false_ne_true]

/-! ### The dead points of the second walk -/

/-- The points which are dead for every first walk. -/
def Dst (Φ : Strand A) : Set Sph := {q | ¬(q ∈ closure Φ.s.physicalRay ∧ ‖value q‖ ∈ Neg Φ.u)}

theorem dst_cover (Φ : Strand A) : ∃ K : ℕ → Set Sph, (∀ n, IsClosed (K n)) ∧ Dst Φ = ⋃ n, K n := by
  obtain ⟨U, hU, e⟩ := (isGδ_iff_eq_iInter_nat).1 (isClosed_closure.isGδ.inter (gdelta_norm (gdelta_neg Φ.u)) :
    IsGδ (closure Φ.s.physicalRay ∩ {q : Sph | ‖value q‖ ∈ Neg Φ.u}))
  refine ⟨fun n => (U n)ᶜ, fun n => (hU n).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← e]
  rfl

/-- The flank `y` leaves the ray free from `a` to `t`. -/
def Free (Φ : Strand A) (y : Curve) (a t : ℝ) : Prop := ∀ r ∈ Ico a t, pnt Φ r ∉ y.trace

/-- **The dead points of the second walk.** -/
theorem ded_iff (hi : Φ.i = false) (y : Curve) (q : Sph) :
    q ∈ ded Φ y ↔ q ∈ Dst Φ ∨ ∃ a : ℚ, 0 ≤ (a : ℝ) ∧ (a : ℝ) < ‖value q‖ ∧ Free Φ y a ‖value q‖ := by
  have e : q ∈ ded Φ y ↔ (q ∈ closure Φ.s.physicalRay → ∀ᶠ r : ℝ in 𝓝[<] ‖value q‖, pnt Φ r ∈ wal Φ y → rdg Φ (pnt Φ r) ≤ -2) := by
    show (if Φ.i then _ else _) ↔ _
    rw [hi, ite_eq_right Bool.false_ne_true]; rfl
  rw [e, wal_y hi]
  have hpr := N9_3Fin.val_left Φ.u ‖value q‖
  constructor
  · intro h
    by_cases hd : q ∈ Dst Φ
    · exact Or.inl hd
    right
    obtain ⟨hq, h0, h1⟩ := not_not.1 hd
    have h0 : 0 < ‖value q‖ := h0
    have h1 : Φ.u.prior ‖value q‖ < 0 := h1
    have h2 : ∀ᶠ r : ℝ in 𝓝[<] ‖value q‖, pnt Φ r ∉ y.trace := by
      filter_upwards [h hq, hpr, Ioo_mem_nhdsLT h0] with r a b c hy
      have := a hy
      rw [rdg_pos hi c.1, b] at this
      linarith [le_max_right 0 (-Φ.u.prior ‖value q‖)]
    obtain ⟨a, ha, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := ‖value q‖)).1 h2
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (max_lt ha h0)
    exact ⟨b, ((le_max_right _ _).trans_lt hb1).le, hb2, fun r hr => h3 ⟨(le_max_left _ _).trans_lt (hb1.trans_le hr.1), hr.2⟩⟩
  · rintro (h | ⟨a, -, h1, h2⟩) hq
    · rcases (norm_nonneg (value q)).lt_or_eq with h0 | h0
      · have h1 : 0 ≤ Φ.u.prior ‖value q‖ := not_lt.1 fun h1 => h ⟨hq, h0, h1⟩
        filter_upwards [hpr, Ioo_mem_nhdsLT h0] with r b c _
        rw [rdg_pos hi c.1, b, max_eq_left (by linarith)]; norm_num
      · rw [← h0]
        filter_upwards [self_mem_nhdsWithin] with r hr _
        exact (rdg_neg hi hr).le
    · filter_upwards [Ioo_mem_nhdsLT h1] with r hr h3
      exact absurd h3 (h2 r ⟨hr.1.le, hr.2⟩)

/-! ### Borel -/

theorem isC (a b : ℝ) : IsClosed (pnt Φ '' Icc a b) := (isCompact_Icc.image (pnt_cont Φ)).isClosed

theorem free_iff (y : Curve) (a t : ℝ) : Free Φ y a t ↔ ∀ b : ℚ, (b : ℝ) < t → Disjoint y.trace (pnt Φ '' Icc a b) := by
  constructor
  · rintro h b hb
    refine disjoint_left.2 ?_
    rintro _ h1 ⟨r, hr, rfl⟩
    exact h r ⟨hr.1, hr.2.trans_lt hb⟩ h1
  · intro h r hr h1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hr.2
    exact disjoint_left.1 (h b hb2) h1 ⟨r, ⟨hr.1, hb1.le⟩, rfl⟩

theorem meas_free (a : ℝ) {X : Type} [MeasurableSpace X] {t : X → ℝ} {y : X → Curve} (mt : ∀ b : ℝ, MeasurableSet {x | b < t x}) (my : Measurable y) :
    MeasurableSet {x | Free Φ (y x) a (t x)} := by
  simp only [free_iff]
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun b => MeasurableSet.imp (mt b) (my (N6_3Fin.measurableSet_miss (isC a b)))

theorem meas_norm (b : ℝ) : MeasurableSet {q : Sph | b < ‖value q‖} := (gdelta_norm (S := Ioi b) isOpen_Ioi.isGδ).measurableSet

/-- **The dead points are Borel.** -/
theorem meas_dead (Φ : Strand A) : MeasurableSet {p : Sph × Curve | p.1 ∈ ded Φ p.2} := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · have e : {p : Sph × Curve | p.1 ∈ ded Φ p.2} = Prod.fst ⁻¹' {q | rdg Φ q ≤ -2} := by
      ext p; show (if Φ.i then _ else _) ↔ _; rw [ite_eq_left hi]; rfl
    rw [e]; exact measurable_fst (N11_4Sqe.meas_low Φ)
  · obtain ⟨K, hK, eK⟩ := dst_cover Φ
    have mD : MeasurableSet (Dst Φ) := by rw [eK]; exact MeasurableSet.iUnion fun n => (hK n).measurableSet
    have m2 : MeasurableSet (⋃ a : ℚ, {p : Sph × Curve | 0 ≤ (a : ℝ) ∧ (a : ℝ) < ‖value p.1‖ ∧ Free Φ p.2 a ‖value p.1‖}) :=
      MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter ((measurable_fst (meas_norm a)).inter
        (meas_free a (fun b => measurable_fst (meas_norm b)) measurable_snd))
    refine (congrArg MeasurableSet (Set.ext fun p => ?_)).mp ((measurable_fst mD).union m2)
    refine Iff.trans ?_ (ded_iff hi p.2 p.1).symm
    exact or_congr Iff.rfl mem_iUnion

/-- After `a` the first point of `y` on the ray is not on `c`. -/
def Gap (Φ : Strand A) (a : ℝ) (p : Curve × Curve) : Prop :=
  (∀ n : ℕ, Disjoint p.2.trace (pnt Φ '' Icc a (a + n))) ∨ pnt Φ a ∈ p.2.trace ∨
    ∃ t : ℝ, a < t ∧ pnt Φ t ∈ p.2.trace ∧ Free Φ p.2 a t ∧ pnt Φ t ∉ p.1.trace

theorem ana_gap (a : ℝ) : Ana {p : Curve × Curve | Gap Φ a p} := by
  have h1 : MeasurableSet {p : Curve × Curve | ∀ n : ℕ, Disjoint p.2.trace (pnt Φ '' Icc a (a + n))} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurable_snd (N6_3Fin.measurableSet_miss (isC _ _))
  have h2 : MeasurableSet {p : Curve × Curve | pnt Φ a ∈ p.2.trace} :=
    (measurable_const.prodMk measurable_snd : Measurable fun p : Curve × Curve => (pnt Φ a, p.2)) ExtWangWuLevel.measurableSet_mem_trace_pair
  have mt : Measurable fun q : (Curve × Curve) × ℝ => pnt Φ q.2 := (pnt_cont Φ).measurable.comp measurable_snd
  have h3 : MeasurableSet {q : (Curve × Curve) × ℝ | a < q.2 ∧ pnt Φ q.2 ∈ q.1.2.trace ∧ Free Φ q.1.2 a q.2 ∧ pnt Φ q.2 ∉ q.1.1.trace} :=
    (measurableSet_lt measurable_const measurable_snd).inter (((mt.prodMk measurable_fst.snd) ExtWangWuLevel.measurableSet_mem_trace_pair).inter
      ((meas_free a (fun b => measurableSet_lt measurable_const measurable_snd) measurable_fst.snd).inter
        ((mt.prodMk measurable_fst.fst) ExtWangWuLevel.measurableSet_mem_trace_pair).compl))
  exact ana_union h1.ana (ana_union h2.ana h3.ana.proj)

/-- A curve misses the dead points of the second walk. -/
theorem miss_iff (hi : Φ.i = false) {K : ℕ → Set Sph} (eK : Dst Φ = ⋃ n, K n) (p : Curve × Curve) :
    Disjoint p.1.trace (wal Φ p.2 ∩ ded Φ p.2) ↔ (∀ l, Disjoint p.1.trace (p.2.trace ∩ K l)) ∧ ∀ a : ℚ, 0 ≤ (a : ℝ) → Gap Φ a p := by
  rw [wal_y hi]
  constructor
  · intro h
    refine ⟨fun l => disjoint_left.2 fun q hc hq => disjoint_left.1 h hc ⟨hq.1, (ded_iff hi _ _).2 (Or.inl (by rw [eK]; exact mem_iUnion.2 ⟨l, hq.2⟩))⟩, fun a ha => ?_⟩
    by_cases h1 : pnt Φ a ∈ p.2.trace
    · exact Or.inr (Or.inl h1)
    by_cases h2 : ∃ t : ℝ, a < t ∧ pnt Φ t ∈ p.2.trace
    · right; right
      let T : Set ℝ := Ici (a : ℝ) ∩ pnt Φ ⁻¹' p.2.trace
      have cT : IsClosed T := isClosed_Ici.inter ((N37_3.isCompact_trace _).isClosed.preimage (pnt_cont Φ))
      have bT : BddBelow T := ⟨a, fun r hr => hr.1⟩
      obtain ⟨t, ht, ht'⟩ := h2
      have m := cT.csInf_mem ⟨t, mem_Ici.2 ht.le, ht'⟩ bT
      set r₀ := sInf T
      have hlt : (a : ℝ) < r₀ := lt_of_le_of_ne m.1 fun e => h1 (by rw [e]; exact m.2)
      have hF : Free Φ p.2 a r₀ := fun r hr h3 => absurd (csInf_le bT ⟨hr.1, h3⟩) (not_le.2 hr.2)
      refine ⟨r₀, hlt, m.2, hF, fun h3 => disjoint_left.1 h h3 ⟨m.2, (ded_iff hi _ _).2 (Or.inr ⟨a, ha, ?_⟩)⟩⟩
      rw [pnt_norm (ha.trans hlt.le)]
      exact ⟨hlt, hF⟩
    · left
      refine fun n => disjoint_left.2 ?_
      rintro _ h3 ⟨r, hr, rfl⟩
      rcases hr.1.lt_or_eq with h4 | h4
      · exact h2 ⟨r, h4, h3⟩
      · rw [← h4] at h3; exact h1 h3
  · rintro ⟨h1, h2⟩
    refine disjoint_left.2 fun q hc hq => ?_
    by_cases hd : q ∈ Dst Φ
    · rw [eK] at hd
      obtain ⟨l, hl⟩ := mem_iUnion.1 hd
      exact disjoint_left.1 (h1 l) hc ⟨hq.1, hl⟩
    obtain ⟨a, ha, h3, h4⟩ := ((ded_iff hi _ _).1 hq.2).resolve_left hd
    have hray := (not_not.1 hd).1
    have e := ray_pnt hray (ha.trans_lt h3)
    set t := ‖value q‖
    rcases h2 a ha with h5 | h5 | ⟨t', h5, h6, h7, h8⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge (t - a)
      exact disjoint_left.1 (h5 n) hq.1 ⟨t, ⟨h3.le, by linarith⟩, e.symm⟩
    · exact h4 a ⟨le_rfl, h3⟩ h5
    · rcases lt_trichotomy t t' with h9 | h9 | h9
      · exact h7 t ⟨h3.le, h9⟩ (e ▸ hq.1)
      · exact h8 (by rw [← h9, ← e]; exact hc)
      · exact h4 t' ⟨h5.le, h9⟩ h6

/-- **That a curve misses the dead points of the flank is an analytic condition.** -/
theorem ana_miss (Φ : Strand A) : Ana {p : Curve × Curve | Disjoint p.1.trace (wal Φ p.2 ∩ ded Φ p.2)} := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨K, hK, eK⟩ := low_cover Φ
    have hW : ∀ y, wal Φ y = (alongRay Φ.s).trace := fun y => by unfold wal flk; rw [ite_eq_left rfl, ite_eq_left hi]
    have hd : ∀ y, ded Φ y = {q | rdg Φ q ≤ -2} := fun y => by ext q; show (if Φ.i then _ else _) ↔ _; rw [ite_eq_left hi]; rfl
    have h : MeasurableSet {p : Curve × Curve | ∀ l, Disjoint p.1.trace ((alongRay Φ.s).trace ∩ K l)} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun l => measurable_fst (N6_3Fin.measurableSet_miss ((N37_3.isCompact_trace _).isClosed.inter (hK l)))
    refine (congrArg Ana (Set.ext fun p => ?_)).mp h.ana
    show _ ↔ Disjoint _ _
    rw [hW, hd, eK, inter_iUnion, disjoint_iUnion_right]; rfl
  · obtain ⟨K, hK, eK⟩ := dst_cover Φ
    have h : MeasurableSet {p : Curve × Curve | ∀ l, Disjoint p.1.trace (p.2.trace ∩ K l)} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun l => meas_meets (hK l)
    refine (congrArg Ana (Set.ext fun p => ?_)).mp (h.ana.inter (Ana.iInter fun a : ℚ => Ana.imp (0 ≤ (a : ℝ)) (ana_gap (Φ := Φ) (a : ℝ))))
    refine Iff.trans ?_ (miss_iff hi eK p).symm
    exact and_congr Iff.rfl mem_iInter

end IGBlueprint.Lib.N11_4Shh
