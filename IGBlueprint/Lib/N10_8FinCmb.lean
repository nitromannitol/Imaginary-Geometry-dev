import IGBlueprint.Lib.N10_8FinStp

/-!
# Node 10.8: many cuts

`late_bound`: among `N` crosscuts at levels that increase by at least `D`, the probability that at least `q`
of them are followed by a low visit is at most `2 ^ N * (2 θ) ^ q` with `θ = K exp (-c D)`. The proof goes
through the first visits of the crosscuts one after the other: a visit after the cut `m` that belongs to a
cut with an earlier index `i` is `m + 1 - i` levels deep.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid)

attribute [local instance] PathMeasurable.sph_borel

variable {k : ℝ} {w : Word}

/-- The first visit time of a closed set, infinite if there is no visit. -/
def τ (F : Set Sph) (a : Stage) : ℝ≥0∞ := aliveHitE (closedHit F) a

theorem τ_ES {F : Set Sph} (hF : IsClosed F) {a : Stage} (ha : a ∈ ES (closedHit F)) :
    τ F a = Tm (closedHit F) a := (ES_spec (closedHit_valid hF) ha).2.2.2

theorem τ_lt {F : Set Sph} (hF : IsClosed F) (h0 : pt 0 ∉ F) {a : Stage} (h : Full w a) {t : ℝ≥0} :
    τ F a < t ↔ ∃ s < t, pt (a.η s) ∈ F := by
  constructor
  · intro ht
    have ha : a ∈ ES (closedHit F) := ES_of_lt_top h.gd (ht.trans ENNReal.coe_lt_top)
    rw [τ_ES hF ha] at ht
    exact ⟨_, ENNReal.coe_lt_coe.1 ht, (hit_spec hF h0 ha).2.2⟩
  · rintro ⟨s, hs, hsF⟩
    have h5 := (of_hit (closedHit_valid hF) h.gd (h.lt s) (not_disjoint_iff.2
      ⟨pt (a.η s), (mem_seg h.facts.gen).2 ⟨s, le_rfl, rfl⟩, hsF⟩)).2.2
    exact h5.trans_lt (ENNReal.coe_lt_coe.2 hs)

theorem τ_empty {a : Stage} (h : Full w a) : τ ∅ a = ⊤ := by
  by_contra hn
  have ha : a ∈ ES (closedHit ∅) := ES_of_lt_top h.gd (lt_top_iff_ne_top.2 hn)
  exact (hit_spec isClosed_empty (notMem_empty _) ha).2.2

/-- A visit of `O` before `T` and after a visit of `F`. -/
def Lt (F O : Set Sph) (a : Stage) (T : ℝ≥0∞) : Prop :=
  ∃ s t : ℝ≥0, s < t ∧ (t : ℝ≥0∞) < T ∧ pt (a.η s) ∈ F ∧ pt (a.η t) ∈ O

theorem measurable_τ {F : Set Sph} (hF : IsClosed F) : Measurable (τ F) :=
  measurable_aliveHitE (closedHit_valid hF)

/-- The measurable version of the event `Lt`. -/
def LtM (F O : Set Sph) (T : Stage → ℝ≥0∞) : Set Stage :=
  ⋃ q : ℚ, {a | τ F a < (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < T a ∧
    pt (a.η (q : ℝ).toNNReal) ∈ O}

theorem measurableSet_LtM {F O : Set Sph} (hF : IsClosed F) (hO : IsOpen O) {T : Stage → ℝ≥0∞}
    (hT : Measurable T) : MeasurableSet (LtM F O T) := by
  refine MeasurableSet.iUnion fun q => (measurableSet_lt (measurable_τ hF) measurable_const).inter
    ((measurableSet_lt measurable_const hT).inter ?_)
  exact (PathMeasurable.measurable_pt.comp (PathMeasurable.measurable_eta_at _)) hO.measurableSet

theorem mem_LtM {F O : Set Sph} (hF : IsClosed F) (h0 : pt 0 ∉ F) (hO : IsOpen O) {T : Stage → ℝ≥0∞}
    {a : Stage} (h : Full w a) : a ∈ LtM F O T ↔ Lt F O a (T a) := by
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, h1, h2, h3⟩
    obtain ⟨s, hs, hsF⟩ := (τ_lt hF h0 h).1 h1
    exact ⟨s, _, hs, h2, hsF, h3⟩
  · rintro ⟨s, t, hst, htT, hsF, htO⟩
    have hη : Continuous a.η := h.cont
    have h4 : ∀ᶠ u : ℝ≥0 in 𝓝 t, s < u ∧ (u : ℝ≥0∞) < T a ∧ pt (a.η u) ∈ O :=
      (lt_mem_nhds hst).and ((ENNReal.continuous_coe.continuousAt.eventually_lt continuousAt_const htT).and
        ((OnePoint.continuous_coe.comp hη).continuousAt.eventually (hO.mem_nhds htO)))
    have h5 : ∀ᶠ x : ℝ in 𝓝 (t : ℝ), s < x.toNNReal ∧ ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < T a ∧
        pt (a.η x.toNNReal) ∈ O := by
      have := (continuous_real_toNNReal.tendsto (t : ℝ))
      rw [Real.toNNReal_coe] at this
      exact this.eventually h4
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε by linarith)
    have h7 := @h6 (q : ℝ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact mem_iUnion.2 ⟨q, (τ_lt hF h0 h).2 ⟨s, h7.1, hsF⟩, h7.2⟩

/-- Stages with the same cut agree up to the cut. -/
theorem same_cut {F : Set Sph} (hF : IsClosed F) {a a' : Stage} (h : Full w a) (h' : Full w a')
    (ha : a ∈ ES (closedHit F)) (ha' : a' ∈ ES (closedHit F))
    (hc : cutM (closedHit F) a = cutM (closedHit F) a') :
    τ F a = τ F a' ∧ ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ F a → a.η s = a'.η s := by
  have hS := closedHit_valid hF
  obtain ⟨h1, -, h2, -⟩ := ES_spec hS ha
  obtain ⟨h1', -, h2', -⟩ := ES_spec hS ha'
  rw [cutM_eq h.gd, cutM_eq h'.gd, ← h2, ← h2'] at hc
  obtain ⟨h3, h4⟩ := seg_det (Gd.gst h.gd) (Gd.gst h'.gd) h1 h1' hc
  refine ⟨by rw [τ_ES hF ha, τ_ES hF ha', h3], fun s hs => ?_⟩
  rw [τ_ES hF ha] at hs
  refine N8_2Fin.eta_congr (N8_2Fin.Pre.of_facts h.facts) (N8_2Fin.Pre.of_facts h'.facts)
    (h.lt (Tm (closedHit F) a)) (h'.lt _) (fun r hr => ?_) (ENNReal.coe_lt_coe.1 hs).le
  have h5 := h4 (x := (r : ℝ)) ⟨r.2, NNReal.coe_le_coe.2 hr⟩
  simpa [Drive.realDriver] using h5

theorem Lt_congr {F O : Set Sph} {a a' : Stage} {T : ℝ≥0∞}
    (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → a.η s = a'.η s) (hl : Lt F O a T) : Lt F O a' T := by
  obtain ⟨s, t, hst, htT, h1, h2⟩ := hl
  exact ⟨s, t, hst, htT, h s ((ENNReal.coe_lt_coe.2 hst).trans htT) ▸ h1, h t htT ▸ h2⟩

/-- The number of the first `m` cuts with a later visit before `T`. -/
def Cnt (F O : ℕ → Set Sph) (m : ℕ) (a : Stage) (T : ℝ≥0∞) : ℕ :=
  ((Finset.range m).filter fun i => Lt (F i) (O i) a T).card

/-- The measurable event that at least `q` of the first `m` cuts have a later visit. -/
def CntM (F O : ℕ → Set Sph) (m q : ℕ) (T : Stage → ℝ≥0∞) : Set Stage :=
  ⋃ J ∈ (Finset.range m).powerset.filter fun J => q ≤ J.card, ⋂ i ∈ J, LtM (F i) (O i) T

theorem measurableSet_CntM {F O : ℕ → Set Sph} (hF : ∀ i, IsClosed (F i)) (hO : ∀ i, IsOpen (O i))
    (m q : ℕ) {T : Stage → ℝ≥0∞} (hT : Measurable T) : MeasurableSet (CntM F O m q T) :=
  Finset.measurableSet_biUnion _ fun J _ => Finset.measurableSet_biInter J fun i _ =>
    measurableSet_LtM (hF i) (hO i) hT

theorem mem_CntM {F O : ℕ → Set Sph} (hF : ∀ i, IsClosed (F i)) (h0 : ∀ i, pt 0 ∉ F i)
    (hO : ∀ i, IsOpen (O i)) (m q : ℕ) {T : Stage → ℝ≥0∞} {a : Stage} (h : Full w a) :
    a ∈ CntM F O m q T ↔ q ≤ Cnt F O m a (T a) := by
  simp only [CntM, mem_iUnion, mem_iInter, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨J, ⟨hJ, hq⟩, h1⟩
    refine hq.trans (Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨hJ hi, ?_⟩)
    exact (mem_LtM (hF i) (h0 i) (hO i) h).1 (h1 i hi)
  · intro hq
    refine ⟨_, ⟨Finset.filter_subset _ _, hq⟩, fun i hi => ?_⟩
    exact (mem_LtM (hF i) (h0 i) (hO i) h).2 (Finset.mem_filter.1 hi).2

/-- Among new late cuts one has a small index. -/
theorem exists_new {F O : ℕ → Set Sph} {m q p : ℕ} {a : Stage} {T T' : ℝ≥0∞}
    (hq : q ≤ Cnt F O (m + 1) a T') (hp : Cnt F O m a T = p) (hpq : p < q) :
    ∃ i, i + (q - p) ≤ m + 1 ∧ Lt (F i) (O i) a T' ∧ (i < m → ¬ Lt (F i) (O i) a T) := by
  set A := (Finset.range (m + 1)).filter fun i => Lt (F i) (O i) a T' with hA
  set A₀ := (Finset.range m).filter fun i => Lt (F i) (O i) a T with hA₀
  have h1 : q - p ≤ (A \ A₀).card := by
    have := Finset.le_card_sdiff A₀ A
    have e1 : A.card = Cnt F O (m + 1) a T' := rfl
    have e2 : A₀.card = Cnt F O m a T := rfl
    omega
  by_contra hn
  push Not at hn
  have h2 : A \ A₀ ⊆ Finset.Ico (m + 2 - (q - p)) (m + 1) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨hi3, hi4⟩ := Finset.mem_filter.1 hi1
    have hi5 := Finset.mem_range.1 hi3
    refine Finset.mem_Ico.2 ⟨?_, hi5⟩
    by_contra hlt
    obtain ⟨h6, h7⟩ := hn i (by omega) hi4
    exact hi2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h6, h7⟩)
  have h3 := h1.trans (Finset.card_le_card h2)
  rw [Nat.card_Ico] at h3
  omega

theorem low_mem {ℓ : ℝ} {p : Sph} (h : low ℓ p) : p ∈ lowC (Real.exp ℓ) := by
  have h1 : p ∈ {z | low ℓ z} := h
  rw [N14_1.low_eq_disk] at h1
  exact image_mono ball_subset_closedBall h1

/-- The part of the closed half-plane where a chart is low comes from an open set. -/
theorem open_low {Φ : SphereMap} (hΦ : ContinuousOn Φ (closure half)) (ℓ : ℝ) :
    ∃ O : Set Sph, IsOpen O ∧ ∀ p ∈ closure half, (p ∈ O ↔ low ℓ (Φ p)) := by
  obtain ⟨O, hO, h⟩ := continuousOn_iff'.1 hΦ _ (N14_1.isOpen_low ℓ)
  refine ⟨O, hO, fun p hp => ?_⟩
  have h1 : p ∈ Φ ⁻¹' {z | low ℓ z} ∩ closure half ↔ p ∈ O ∩ closure half := by rw [h]
  exact ⟨fun hpO => (h1.2 ⟨hpO, hp⟩).1, fun hpl => (h1.1 ⟨hpl, hp⟩).1⟩

theorem low_mono {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') {p : Sph} (hp : low ℓ p) : low ℓ' p :=
  hp.imp_right fun h1 => ⟨h1.1, h1.2.trans_le h⟩

/-- A point on a level is not strictly below a lower level. -/
theorem not_low_of_level {ℓ ℓ' : ℝ} (h : ℓ' ≤ ℓ) {p : Sph} (hp : p ∈ atLevel ℓ) : ¬ low ℓ' p :=
  fun h1 => hp.2 (low_mono h h1)

/-- **Many late cuts are unlikely.** -/
theorem late_bound (hk : ordinary k) {r₀ B : ℝ} (hr₀ : -2 < r₀) (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {Φ : SphereMap} {N : ℕ} {γ : ℕ → ℝ → Sph}
      {r : ℕ → Side → ℝ} {h : ℕ → ℝ} {b D : ℝ},
      w.legal → (∀ σ z, 0 ≤ z → r₀ ≤ w.cum σ z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) → Zp Φ →
      (∀ i < N, Wc (γ i) (r i)) → (∀ i < N, ∀ p ∈ tr (γ i), Φ p ∈ atLevel (h i)) →
      (∀ i j, i < j → j < N → h i + D ≤ h j) → 0 ≤ b → 2 ≤ D →
      (∀ i < N, ∀ᵐ a ∂stageLaw k w, FreeRoute Φ (a.path.through (tr (γ i))) {z | high (h i - b - 1/2) z}) →
      ∀ q : ℕ, stageLaw k w {a | q ≤ ((Finset.range N).filter fun i => ∃ s t : ℝ≥0, s < t ∧
        pt (a.η s) ∈ tr (γ i) ∧ low (h i - b - D + 1/2) (Φ (pt (a.η t)))).card} ≤
        2 ^ N * (2 * ENNReal.ofReal (K * Real.exp (-c * D))) ^ q := by
  obtain ⟨K₀, c, hK₀, hc, hstep⟩ := step_bound hk hr₀ hB
  refine ⟨max K₀ 1 * Real.exp c, c, by positivity, hc,
    fun {w Φ N γ r h b D} hw hin hb hΦ hγ hlev hh hb0 hD hrt q => ?_⟩
  have hwr := N5_2.ready_of_legal hw
  have := isProbabilityMeasure_stageLaw' hk.1 hw.1
  set θ : ℝ≥0∞ := ENNReal.ofReal (max K₀ 1 * Real.exp c * Real.exp (-c * D)) with hθ
  set F : ℕ → Set Sph := fun i => if i < N then tr (γ i) else ∅ with hFd
  have hFi : ∀ i < N, F i = tr (γ i) := fun i hi => ite_eq_left hi
  have hF : ∀ i, IsClosed (F i) := fun i => by
    by_cases hi : i < N
    · rw [hFi i hi]; exact (hγ i hi).closed
    · simp only [hFd, hi, ite_false]; exact isClosed_empty
  have h0 : ∀ i, pt 0 ∉ F i := fun i => by
    by_cases hi : i < N
    · rw [hFi i hi]; exact (hγ i hi).ne_zero
    · simp only [hFd, hi, ite_false]; exact notMem_empty _
  choose Ol hOl hOl' using open_low hΦ.cont
  set O : ℕ → Set Sph := fun i => Ol (h i - b - D + 1/2) with hOd
  have hO : ∀ i, IsOpen (O i) := fun i => hOl _
  have hle : ∀ i j, i ≤ j → j < N → h i ≤ h j := fun i j hij hj => by
    rcases hij.lt_or_eq with h1 | rfl
    · have := hh i j h1 hj; linarith
    · exact le_rfl
  have hdeep : ∀ κ i j : ℕ, i + κ = j → j < N → h i + κ * D ≤ h j := by
    intro κ
    induction κ with
    | zero => intro i j hij _; simp at hij; simp [hij]
    | succ κ ih =>
      intro i j hij hj
      have h1 := ih i (i + κ) rfl (by omega)
      have h2 := hh (i + κ) j (by omega) hj
      push_cast; linarith
  have hcl : ∀ (a : Stage), Full w a → ∀ t, pt (a.η t) ∈ closure half := fun a ha t => mem_closed.2 (ha.im t)
  -- the main induction
  have main : ∀ m ≤ N, ∀ q, stageLaw k w (CntM F O m q (τ (F m))) ≤ 2 ^ m * (2 * θ) ^ q := by
    intro m
    induction m with
    | zero =>
      intro _ q
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simpa using prob_le_one
      · refine le_trans (le_of_eq ?_) zero_le
        refine (measure_eq_zero_iff_ae_notMem).2 ?_
        filter_upwards [ae_full hk hw] with a ha hn
        have := (mem_CntM hF h0 hO 0 q ha).1 hn
        simp [Cnt] at this
        omega
    | succ m ih =>
      intro hm q
      have hmN : m < N := by omega
      set E : ℕ → Set Stage := fun p => CntM F O m p (τ (F m)) with hE
      have hEm : ∀ p, MeasurableSet (E p) := fun p => measurableSet_CntM hF hO m p (measurable_τ (hF m))
      set X : ℕ → Set Stage := fun p => {a | a ∈ ES (closedHit (tr (γ m))) ∧ a ∈ E p ∧ ∃ t : ℝ≥0,
        Tm (closedHit (tr (γ m))) a < t ∧ (t : ℝ≥0∞) < a.life ∧
          pt (a.η t) ∈ Ol (h m - b - 1/2 - ((q - p : ℕ) * D - 1))} with hX
      have hcov : ∀ᵐ a ∂stageLaw k w, a ∈ CntM F O (m + 1) q (τ (F (m + 1))) →
          a ∈ E q ∪ ⋃ p ∈ Finset.range q, X p := by
        filter_upwards [ae_full hk hw] with a ha haq
        have h1 := (mem_CntM hF h0 hO (m + 1) q ha).1 haq
        by_cases hpq : q ≤ Cnt F O m a (τ (F m) a)
        · exact Or.inl ((mem_CntM hF h0 hO m q ha).2 hpq)
        push Not at hpq
        obtain ⟨i, hi, ⟨s, t, hst, htT, hsF, htO⟩, hold⟩ := exists_new h1 rfl hpq
        have him : i ≤ m := by omega
        have hiN : i < N := by omega
        have htl : low (h i - b - D + 1/2) (Φ (pt (a.η t))) := (hOl' _ _ (hcl a ha t)).1 htO
        have hτ : τ (F m) a < t := by
          rcases him.lt_or_eq with h2 | rfl
          · have h3 : τ (F m) a ≤ t := by
              by_contra h4
              exact hold h2 ⟨s, t, hst, not_le.1 h4, hsF, htO⟩
            refine lt_of_le_of_ne h3 fun h4 => ?_
            have h5 : a ∈ ES (closedHit (F m)) := ES_of_lt_top ha.gd (h3.trans_lt ENNReal.coe_lt_top)
            have h6 := (hit_spec (hF m) (h0 m) h5).2.2
            rw [τ_ES (hF m) h5, ENNReal.coe_inj] at h4
            rw [h4, hFi m hmN] at h6
            refine not_low_of_level ?_ (hlev m hmN _ h6) htl
            have := hle i m him hmN
            linarith
          · exact (τ_lt (hF i) (h0 i) ha).2 ⟨s, hst, hsF⟩
        have h5 : a ∈ ES (closedHit (F m)) := ES_of_lt_top ha.gd (hτ.trans ENNReal.coe_lt_top)
        rw [τ_ES (hF m) h5] at hτ
        refine Or.inr (mem_iUnion₂.2 ⟨_, Finset.mem_range.2 hpq, ?_⟩)
        rw [hFi m hmN] at h5 hτ
        refine ⟨h5, (mem_CntM hF h0 hO m _ ha).2 le_rfl, t, ENNReal.coe_lt_coe.1 hτ, ha.lt t, ?_⟩
        refine (hOl' _ _ (hcl a ha t)).2 (low_mono ?_ htl)
        have h7 : (1 : ℕ) ≤ q - Cnt F O m a (τ (F m) a) := by omega
        have h8 := hdeep (q - Cnt F O m a (τ (F m) a) - 1) i
          (i + (q - Cnt F O m a (τ (F m) a) - 1)) rfl (by omega)
        have h9 := hle (i + (q - Cnt F O m a (τ (F m) a) - 1)) m (by omega) hmN
        rw [Nat.cast_sub h7] at h8
        push_cast at h8 ⊢
        linarith
      have hXb : ∀ p ∈ Finset.range q, stageLaw k w (X p) ≤ θ ^ (q - p) * (2 ^ m * (2 * θ) ^ p) := by
        intro p hp
        have hpq := Finset.mem_range.1 hp
        have h7 : (1 : ℝ) ≤ ((q - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - p)
        have h8 := hstep (h := h m - b - 1/2) (L := ((q - p : ℕ) : ℝ) * D - 1) hw hin hb hΦ (hγ m hmN)
          (by nlinarith) (hrt m hmN) (hOl (h m - b - 1/2 - (((q - p : ℕ) : ℝ) * D - 1)))
          (fun x hx hxO => low_mem ((hOl' _ x hx).1 hxO)) (hEm p)
          (Q := fun c => ∃ a', Full w a' ∧ a' ∈ ES (closedHit (tr (γ m))) ∧
            cutM (closedHit (tr (γ m))) a' = c ∧ a' ∈ E p) (by
          filter_upwards [ae_full hk hw] with a ha haE
          refine ⟨fun h => ⟨a, ha, haE, rfl, h⟩, ?_⟩
          rintro ⟨a', ha', haE', hcc, h⟩
          rw [← hFi m hmN] at haE haE' hcc
          obtain ⟨e1, e2⟩ := same_cut (hF m) ha' ha haE' haE hcc
          rw [hE, mem_CntM hF h0 hO m p ha'] at h
          rw [hE, mem_CntM hF h0 hO m p ha]
          refine h.trans (Finset.card_le_card fun i hi => ?_)
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, e1 ▸ Lt_congr e2 hi.2⟩)
        refine h8.trans (mul_le_mul' ?_ ((measure_mono inter_subset_right).trans (ih (by omega) p)))
        rw [hθ, ← ENNReal.ofReal_pow (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, ← Real.exp_nat_mul]
        have e1 : Real.exp (-c * (((q - p : ℕ) : ℝ) * D - 1)) =
            Real.exp c * Real.exp (((q - p : ℕ) : ℝ) * (-c * D)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h9 : 1 ≤ max K₀ 1 * Real.exp c := by
          have := le_max_right K₀ 1
          have := Real.one_le_exp hc.le
          nlinarith
        calc K₀ * Real.exp c ≤ max K₀ 1 * Real.exp c :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
          _ ≤ (max K₀ 1 * Real.exp c) ^ (q - p) := le_self_pow₀ h9 (by omega)
      have hterm : ∀ p ∈ Finset.range q, θ ^ (q - p) * (2 ^ m * (2 * θ) ^ p) = 2 ^ m * θ ^ q * 2 ^ p := by
        intro p hp
        have hpq := Finset.mem_range.1 hp
        have : θ ^ q = θ ^ (q - p) * θ ^ p := by rw [← pow_add]; congr 1; omega
        rw [this, mul_pow]; ring
      calc stageLaw k w (CntM F O (m + 1) q (τ (F (m + 1))))
          ≤ stageLaw k w (E q ∪ ⋃ p ∈ Finset.range q, X p) := measure_mono_ae hcov
        _ ≤ stageLaw k w (E q) + ∑ p ∈ Finset.range q, stageLaw k w (X p) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
        _ ≤ 2 ^ m * (2 * θ) ^ q + ∑ p ∈ Finset.range q, 2 ^ m * θ ^ q * 2 ^ p := by
            refine add_le_add (ih (by omega) q) (Finset.sum_le_sum fun p hp => ?_)
            rw [← hterm p hp]; exact hXb p hp
        _ = 2 ^ m * θ ^ q * (2 ^ q + ∑ p ∈ Finset.range q, 2 ^ p) := by
            rw [← Finset.mul_sum, mul_pow, mul_add]; ring
        _ ≤ 2 ^ m * θ ^ q * (2 ^ q + 2 ^ q) := by
            refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
            have h1 : ∑ p ∈ Finset.range q, 2 ^ p ≤ 2 ^ q := by
              have := Nat.geomSum_eq (le_refl 2) q
              rw [this]; simp
            exact_mod_cast h1
        _ = 2 ^ (m + 1) * (2 * θ) ^ q := by rw [mul_pow]; ring
  refine le_trans (measure_mono_ae ?_) (main N le_rfl q)
  filter_upwards [ae_full hk hw] with a ha haq
  refine (mem_CntM hF h0 hO N q ha).2 (haq.trans (Finset.card_le_card fun i hi => ?_))
  obtain ⟨hi1, s, t, hst, h1, h2⟩ := Finset.mem_filter.1 hi
  have hiN := Finset.mem_range.1 hi1
  refine Finset.mem_filter.2 ⟨hi1, s, t, hst, ?_, by rw [hFi i hiN]; exact h1,
    (hOl' _ _ (hcl a ha t)).2 h2⟩
  have : F N = ∅ := by simp [hFd]
  rw [this, τ_empty ha]
  exact ENNReal.coe_lt_top

end IGBlueprint.Lib.N10_8Fin
