import IGBlueprint.Lib.N76_4WeldSelect
import IGBlueprint.Lib.N76_5Steps

/-! Node 76.5, step (4): the kernel of the diagonal welds is measurable on the square.

First, welds are almost surely unique under a bridge law: this follows from the measurability of
every choice of welds (`Stmt76_4`), applied to the bridge with an independent uniform mark stored
in the bank parametrisations, which the welding relation does not read.  Then the mass which the
kernel gives to a Borel set of curves is the mass of a section of an analytic set under a measurable
kernel, so that its strict superlevel sets are analytic (capacitability); since this holds for the
complement too, it is measurable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Kernel

open IGBlueprint IGBlueprint.N765 IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N76_4
  IGBlueprint.Lib.N76_4Code IGBlueprint.Lib.N76_4Weld IGBlueprint.Lib.N76_4Select

attribute [local instance] sphMetric sph_secondCountable

/-! ### Capacitability -/

/-- Strict superlevel sets of the mass of the sections of an analytic set under a measurable
kernel are analytic. -/
theorem analytic_mass_gt {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (κ : Kernel X Y) [IsFiniteKernel κ] {E : Set (X × Y)} (hE : AnalyticSet E) (r : ℝ≥0∞) :
    AnalyticSet {x | r < κ x (Prod.mk x ⁻¹' E)} := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable X
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  rw [AnalyticSet] at hE
  rcases hE with rfl | ⟨g, hg, rfl⟩
  · have : {x | r < κ x (Prod.mk x ⁻¹' (∅ : Set (X × Y)))} = ∅ := by
      ext x; simp
    rw [this]; exact analyticSet_empty
  set N : (n : ℕ) → (Fin n → ℕ) → Set (ℕ → ℕ) := fun n s => {τ | ∀ i : Fin n, τ i ≤ s i} with hN
  set H : (n : ℕ) → (Fin n → ℕ) → X → Set Y := fun n s x =>
    closure {y | ∃ τ ∈ N n s, (g τ).2 = y ∧ dist (g τ).1 x < 1/((n:ℝ)+1)} with hH
  have hNopen : ∀ n s, IsOpen (N n s) := by
    intro n s
    have : N n s = ⋂ i : Fin n, (fun τ : ℕ → ℕ => τ i) ⁻¹' Iic (s i) := by
      ext τ; simp [hN]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_discrete _).preimage (continuous_apply (i:ℕ))
  have hHm : ∀ n s, Measurable fun x => κ x (H n s x) := by
    intro n s
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (N n s)
    set M : Set (X × Y) := ⋂ m : ℕ, ⋃ τ ∈ D,
      {p | dist (g (τ:ℕ → ℕ)).1 p.1 < 1/((n:ℝ)+1) ∧
        dist (g (τ:ℕ → ℕ)).2 p.2 < 1/((m:ℝ)+1)} with hM
    have hMm : MeasurableSet M := by
      refine MeasurableSet.iInter fun m => MeasurableSet.biUnion hDc fun τ _ => ?_
      refine (IsOpen.and ?_ ?_).measurableSet
      · exact isOpen_lt (continuous_const.dist continuous_fst) continuous_const
      · exact isOpen_lt (continuous_const.dist continuous_snd) continuous_const
    have hsec : ∀ x, Prod.mk x ⁻¹' M = H n s x := by
      intro x
      ext y
      simp only [mem_preimage, hM, mem_iInter, mem_iUnion, hH]
      constructor
      · intro h
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨τ, -, h1, h2⟩ := h m
        exact ⟨(g τ).2, ⟨τ, τ.2, rfl, h1⟩, by rw [dist_comm]; exact h2.trans hm⟩
      · intro h m
        obtain ⟨_, ⟨τ, hτ, rfl, h1⟩, h2⟩ :=
          Metric.mem_closure_iff.1 h (1/((m:ℝ)+1)) (by positivity)
        set O : Set (N n s) := {τ | dist (g (τ:ℕ → ℕ)).1 x < 1/((n:ℝ)+1) ∧
          dist (g (τ:ℕ → ℕ)).2 y < 1/((m:ℝ)+1)} with hO
        have hOo : IsOpen O := by
          refine IsOpen.and ?_ ?_
          · exact isOpen_lt ((hg.comp continuous_subtype_val).fst.dist continuous_const)
              continuous_const
          · exact isOpen_lt ((hg.comp continuous_subtype_val).snd.dist continuous_const)
              continuous_const
        have hOne : O.Nonempty := ⟨⟨τ, hτ⟩, h1, by rw [dist_comm]; exact h2⟩
        obtain ⟨τ', hD', hO'⟩ := hDd.exists_mem_open hOo hOne
        exact ⟨τ', hD', hO'⟩
    have := Kernel.measurable_kernel_prodMk_left (κ := κ) hMm
    simpa only [hsec] using this
  set res : (n : ℕ) → (ℕ → ℕ) → Fin n → ℕ := fun n σ i => σ i with hres
  have hjoint : ∀ n, Measurable fun p : X × (ℕ → ℕ) => κ p.1 (H n (res n p.2) p.1) := by
    intro n
    have h1 : Measurable fun q : X × (Fin n → ℕ) => κ q.1 (H n q.2 q.1) :=
      measurable_from_prod_countable_left fun s => hHm n s
    exact h1.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (i:ℕ)).comp measurable_snd))
  have key : {x | r < κ x (Prod.mk x ⁻¹' range g)} =
      Prod.fst '' {p : X × (ℕ → ℕ) | ∃ k : ℕ, ∀ n,
        r + ((k:ℝ≥0∞)+1)⁻¹ ≤ κ p.1 (H n (res n p.2) p.1)} := by
    ext x
    constructor
    · intro hx
      have hrt : r ≠ ⊤ := (lt_of_lt_of_le hx le_top).ne
      obtain ⟨k, hk⟩ : ∃ k : ℕ, r + ((k:ℝ≥0∞)+1)⁻¹ < κ x (Prod.mk x ⁻¹' range g) := by
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hx).ne'
        refine ⟨k, ?_⟩
        have : ((k:ℝ≥0∞)+1)⁻¹ ≤ (k:ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
        exact lt_tsub_iff_left.1 (this.trans_lt hk)
      set q := r + ((k:ℝ≥0∞)+1)⁻¹ with hq
      set A : ℕ → (ℕ → ℕ) → Set Y := fun n σ =>
        {y | ∃ τ : ℕ → ℕ, (∀ i < n, τ i ≤ σ i) ∧ g τ = (x, y)} with hA
      have hA0 : ∀ σ, A 0 σ = Prod.mk x ⁻¹' range g := by
        intro σ; ext y; simp [hA]
      have hAcongr : ∀ n σ σ', (∀ i < n, σ i = σ' i) → A n σ = A n σ' := by
        intro n σ σ' h
        ext y
        refine exists_congr fun τ => and_congr_left' (forall₂_congr fun i hi => ?_)
        rw [h i hi]
      have hstep : ∀ n σ, q < κ x (A n σ) →
          ∃ m : ℕ, q < κ x (A (n+1) (Function.update σ n m)) := by
        intro n σ h
        have hU : A n σ = ⋃ m : ℕ, A (n+1) (Function.update σ n m) := by
          ext y
          simp only [hA, mem_iUnion, mem_ofPred_eq]
          constructor
          · rintro ⟨τ, h1, h2⟩
            refine ⟨τ n, τ, fun i hi => ?_, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
            · rw [Function.update_of_ne h.ne]; exact h1 i h
            · rw [Function.update_self]
          · rintro ⟨m, τ, h1, h2⟩
            refine ⟨τ, fun i hi => ?_, h2⟩
            have := h1 i (Nat.lt_succ_of_lt hi)
            rwa [Function.update_of_ne hi.ne] at this
        have hmono : Monotone fun m : ℕ => A (n+1) (Function.update σ n m) := by
          intro a b hab y
          rintro ⟨τ, h1, h2⟩
          refine ⟨τ, fun i hi => (h1 i hi).trans ?_, h2⟩
          rcases eq_or_ne i n with rfl | hne
          · simpa only [Function.update_self]
          · simp only [Function.update_of_ne hne, le_refl]
        rw [hU, hmono.measure_iUnion] at h
        exact lt_iSup_iff.1 h
      have hbase : q < κ x (A 0 0) := by rw [hA0]; exact hk
      let S : (n : ℕ) → {σ : ℕ → ℕ // q < κ x (A n σ)} := fun n =>
        Nat.rec (motive := fun n => {σ : ℕ → ℕ // q < κ x (A n σ)}) ⟨0, hbase⟩
          (fun n s => ⟨Function.update s.1 n (hstep n s.1 s.2).choose,
            (hstep n s.1 s.2).choose_spec⟩) n
      have hS : ∀ n, (S (n+1)).1 = Function.update (S n).1 n (hstep n (S n).1 (S n).2).choose :=
        fun n => rfl
      set σ : ℕ → ℕ := fun i => (S (i+1)).1 i with hσ
      have hagree : ∀ n i, i < n → (S n).1 i = σ i := by
        intro n
        induction n with
        | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
        | succ n ih =>
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · rw [hS, Function.update_of_ne h.ne]; exact ih i h
          · rfl
      refine ⟨(x, σ), ⟨k, fun n => ?_⟩, rfl⟩
      have h1 : q < κ x (A n σ) := by
        rw [← hAcongr n (S n).1 σ (hagree n)]; exact (S n).2
      refine h1.le.trans (measure_mono ?_)
      rintro y ⟨τ, hτ, hgτ⟩
      refine subset_closure ⟨τ, fun i => hτ i i.2, by rw [hgτ], ?_⟩
      rw [hgτ, dist_self]; positivity
    · rintro ⟨⟨x, σ⟩, ⟨k, hk⟩, rfl⟩
      dsimp only at hk ⊢
      have hrt : r ≠ ⊤ := by
        rintro rfl
        have := hk 0
        rw [top_add, top_le_iff] at this
        exact measure_ne_top _ _ this
      set I : ℕ → Set Y := fun n => H n (res n σ) x with hI
      have hanti : Antitone I := by
        refine antitone_nat_of_succ_le fun n => closure_mono ?_
        rintro y ⟨τ, hτ, e, hd⟩
        refine ⟨τ, fun i => hτ i.castSucc, e, hd.trans_le ?_⟩
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; linarith
      have hmeas : κ x (⋂ n, I n) = ⨅ n, κ x (I n) :=
        hanti.measure_iInter (fun n => isClosed_closure.measurableSet.nullMeasurableSet)
          ⟨0, measure_ne_top _ _⟩
      have hsub : (⋂ n, I n) ⊆ Prod.mk x ⁻¹' range g := by
        intro y hy
        have hτ : ∀ n : ℕ, ∃ τ : ℕ → ℕ, (∀ i < n, τ i ≤ σ i) ∧
            dist (g τ).1 x < 1/((n:ℝ)+1) ∧ dist (g τ).2 y < 1/((n:ℝ)+1) := by
          intro n
          obtain ⟨_, ⟨τ, hτ, rfl, h1⟩, h2⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hy n)
            (1/((n:ℝ)+1)) (by positivity)
          exact ⟨τ, fun i hi => hτ ⟨i, hi⟩, h1, by rw [dist_comm]; exact h2⟩
        choose τ hb h1 h2 using hτ
        set b : ℕ → ℕ := fun i => σ i ⊔ (Finset.range (i+1)).sup (fun n => τ n i) with hbb
        have hmem : ∀ n, τ n ∈ univ.pi fun i => Iic (b i) := by
          intro n i _
          rcases lt_or_ge i n with h | h
          · exact (hb n i h).trans le_sup_left
          · exact le_sup_of_le_right (Finset.le_sup (f := fun m => τ m i)
              (Finset.mem_range.2 (Nat.lt_succ_of_le h)))
        have hcpt : IsCompact (univ.pi fun i => Iic (b i)) :=
          isCompact_univ_pi fun i => (finite_Iic _).isCompact
        obtain ⟨t, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq hmem
        have hzero : Tendsto (fun n => 1/((φ n : ℝ)+1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        have hg1 : Tendsto (fun n => g (τ (φ n))) atTop (𝓝 (x, y)) := by
          refine Tendsto.prodMk_nhds ?_ ?_
          · refine tendsto_iff_dist_tendsto_zero.2 ?_
            exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h1 (φ n)).le) hzero
          · refine tendsto_iff_dist_tendsto_zero.2 ?_
            exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h2 (φ n)).le) hzero
        exact ⟨t, tendsto_nhds_unique ((hg.tendsto t).comp hlim) hg1⟩
      have hle : r + ((k:ℝ≥0∞)+1)⁻¹ ≤ κ x (Prod.mk x ⁻¹' range g) := by
        refine le_trans ?_ (measure_mono hsub)
        rw [hmeas]; exact le_iInf hk
      exact lt_of_lt_of_le (ENNReal.lt_add_right hrt (ENNReal.inv_ne_zero.2 (by simp))) hle
  rw [key]
  refine AnalyticSet.image_of_continuous (MeasurableSet.analyticSet ?_) continuous_fst
  have : {p : X × (ℕ → ℕ) | ∃ k : ℕ, ∀ n, r + ((k:ℝ≥0∞)+1)⁻¹ ≤ κ p.1 (H n (res n p.2) p.1)}
      = ⋃ k : ℕ, ⋂ n : ℕ, {p | r + ((k:ℝ≥0∞)+1)⁻¹ ≤ κ p.1 (H n (res n p.2) p.1)} := by
    ext p; simp
  rw [this]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    measurableSet_le measurable_const (hjoint n)

/-! ### A set which is not Lebesgue measurable -/

theorem exists_not_nullMeasurable :
    ∃ V : Set ℝ, V ⊆ Icc 0 1 ∧ ¬ NullMeasurableSet V volume := by
  let s : Setoid (Icc (0:ℝ) 1) :=
    { r := fun x y => ∃ q : ℚ, (y:ℝ) - x = q
      iseqv := ⟨fun x => ⟨0, by simp⟩,
        fun ⟨q, hq⟩ => ⟨-q, by push_cast; rw [← hq]; ring⟩,
        fun ⟨q, hq⟩ ⟨q', hq'⟩ => ⟨q + q', by push_cast; rw [← hq, ← hq']; ring⟩⟩ }
  set V : Set ℝ := range fun c : Quotient s => ((Quotient.out c : Icc (0:ℝ) 1) : ℝ) with hV
  have hsub : V ⊆ Icc 0 1 := by
    rintro _ ⟨c, rfl⟩; exact (Quotient.out c).2
  refine ⟨V, hsub, fun hm => ?_⟩
  set Q : Set ℚ := {q | (q:ℝ) ∈ Icc (-1:ℝ) 1} with hQ
  set T : Q → Set ℝ := fun q => (fun y => y + (-((q:ℚ):ℝ))) ⁻¹' V with hT
  have hTm : ∀ q, NullMeasurableSet (T q) volume := fun q =>
    hm.preimage (measurePreserving_add_right volume _).quasiMeasurePreserving
  have hTv : ∀ q, volume (T q) = volume V := fun q =>
    measure_preimage_add_right _ _ _
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro q q' hne
    refine Set.disjoint_left.2 fun y ⟨c, hc⟩ ⟨c', hc'⟩ => hne ?_
    have hr : s.r (Quotient.out c) (Quotient.out c') := by
      refine ⟨(q:ℚ) - (q':ℚ), ?_⟩
      dsimp only at hc hc'
      push_cast; rw [hc, hc']; ring
    have e : c = c' := by
      have := Quotient.sound (s := s) hr
      rwa [Quotient.out_eq, Quotient.out_eq] at this
    subst e
    dsimp only at hc hc'
    have : ((q:ℚ):ℝ) = ((q':ℚ):ℝ) := by linarith
    exact Subtype.ext (by exact_mod_cast this)
  have hcov : Icc (0:ℝ) 1 ⊆ ⋃ q, T q := by
    intro x hx
    set c : Quotient s := Quotient.mk s ⟨x, hx⟩ with hc
    have hr : s.r (Quotient.out c) ⟨x, hx⟩ := Quotient.exact (by rw [Quotient.out_eq])
    obtain ⟨q, hq⟩ := hr
    have h2 := (Quotient.out c).2
    have hqQ : q ∈ Q := by
      show (q:ℝ) ∈ Icc (-1:ℝ) 1
      rw [← hq]
      exact ⟨by dsimp only; linarith [h2.2, hx.1], by dsimp only; linarith [h2.1, hx.2]⟩
    refine mem_iUnion.2 ⟨⟨q, hqQ⟩, c, ?_⟩
    dsimp only at hq ⊢
    linarith
  have hup : (⋃ q, T q) ⊆ Icc (-1:ℝ) 2 := by
    refine iUnion_subset fun q y hy => ?_
    have h1 := hsub hy
    have h2 : ((q:ℚ):ℝ) ∈ Icc (-1:ℝ) 1 := q.2
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hQinf : Infinite Q := by
    refine Infinite.of_injective (β := ℕ)
      (fun n => ⟨1/((n:ℚ)+1), ?_⟩) fun a b h => ?_
    · show ((1/((n:ℚ)+1) : ℚ) : ℝ) ∈ Icc (-1:ℝ) 1
      push_cast
      refine ⟨le_trans (by norm_num) (by positivity : (0:ℝ) ≤ 1/((n:ℝ)+1)), ?_⟩
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    · have e := congrArg Subtype.val h
      simp only [one_div, inv_inj, add_left_inj, Nat.cast_inj] at e
      exact e
  have hsum : volume (⋃ q, T q) = ∑' _ : Q, volume V := by
    rw [measure_iUnion₀ (fun a b h => (hdisj h).aedisjoint) hTm]
    exact tsum_congr hTv
  have h0 : volume V = 0 := by
    by_contra h
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h] at hsum
    have := measure_mono (μ := volume) hup
    rw [hsum, Real.volume_Icc, top_le_iff] at this
    exact ENNReal.ofReal_ne_top this
  have := measure_mono (μ := volume) hcov
  rw [hsum, h0, tsum_zero, Real.volume_Icc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  norm_num at this

/-! ### Almost sure uniqueness of the welds -/

/-- The bridge sample with the mark `u` stored in the bank parametrisations. -/
def mark (p : BeadSequence × ℝ) : BeadSequence := fun n =>
  ((p.1 n).1, { (p.1 n).2 with bank := fun _ _ => p.2 })

lemma measurable_mark : Measurable mark := by
  refine Measurable.of_eval fun n => ?_
  have h : Measurable fun p : BeadSequence × ℝ => p.1 n :=
    (measurable_pi_apply n).comp measurable_fst
  refine h.fst.prodMk ?_
  refine measurable_comap_iff.2 ?_
  have h0 : Measurable fun B : QuantumBead => (B.strip, B.field, B.bank) :=
    comap_measurable _
  have h1 := h0.comp h.snd
  exact h1.fst.prodMk (h1.snd.fst.prodMk (Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => measurable_snd))

/-- The properties of a bead sample used by the welding relation. -/
def Good₀ (γ T ℓ : ℝ) (D : BeadSequence) : Prop :=
  ((∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) ∧
      InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}) ∧
    ∀ n, (D n).1 ∈ Ioo 0 T → ∀ s, (D n).2.length γ s univ ≠ 0

lemma nice_of_good {γ T ℓ : ℝ} {D : BeadSequence} (h : Good₀ γ T ℓ D) : Nice γ T D :=
  ⟨h.1.2, fun s => by rw [h.1.1 s]; exact ENNReal.ofReal_lt_top, h.2⟩

lemma measurable_length (γ : ℝ) (s : Side) (n : ℕ) :
    Measurable fun D : BeadSequence => (D n).2.length γ s univ := by
  have h := (measurable_phi γ).comp (IGBlueprint.Lib.N76_4.measurable_beadPoint n)
  cases s
  exacts [h.snd.fst.fst, h.snd.snd.fst]

lemma measurable_time (n : ℕ) : Measurable fun D : BeadSequence => (D n).1 :=
  measurable_fst.comp (measurable_pi_apply n)

lemma measurableSet_bridge (γ T ℓ : ℝ) : MeasurableSet {D : BeadSequence |
    (∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) ∧
      InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}} := by
  have hact : ∀ n, MeasurableSet {D : BeadSequence | (D n).1 ∈ Ioo 0 T} := fun n =>
    measurableSet_Ioo.preimage (measurable_time n)
  refine MeasurableSet.inter (s₁ := {D : BeadSequence |
    ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ}) ?_ ?_
  · have : {D : BeadSequence | ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ}
        = ⋂ s : Side, {D | sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ} := by
      ext; simp
    rw [this]
    have hs : ∀ s : Side, MeasurableSet
        {D : BeadSequence | sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ} := by
      intro s
      refine measurableSet_eq_fun ?_ measurable_const
      unfold sideMass
      exact Measurable.tsum fun n =>
        Measurable.ite (hact n) (measurable_length γ s n) measurable_const
    exact MeasurableSet.inter (s₁ := {D : BeadSequence |
      sideMass γ D .left (Ioo 0 T) = ENNReal.ofReal ℓ}) (hs .left) (hs .right) |> fun h => by
        convert h using 1
        ext D
        simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h => ⟨h _, h _⟩, fun h s => by cases s; exacts [h.1, h.2]⟩
  · have : {D : BeadSequence | InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}}
        = ⋂ n : ℕ, ⋂ k : ℕ, ({D | (D n).1 ∈ Ioo 0 T}ᶜ ∪ {D | (D k).1 ∈ Ioo 0 T}ᶜ
          ∪ {D | (D n).1 = (D k).1}ᶜ ∪ {_D | n = k}) := by
      ext D
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      constructor
      · intro h n k
        by_cases h1 : (D n).1 ∈ Ioo 0 T
        swap
        · exact Or.inl (Or.inl (Or.inl h1))
        by_cases h2 : (D k).1 ∈ Ioo 0 T
        swap
        · exact Or.inl (Or.inl (Or.inr h2))
        by_cases h3 : (D n).1 = (D k).1
        swap
        · exact Or.inl (Or.inr h3)
        exact Or.inr (h h1 h2 h3)
      · intro h n h1 k h2 h3
        rcases h n k with ((h | h) | h) | h
        exacts [absurd h1 h, absurd h2 h, absurd h3 h, h]
    show MeasurableSet {D : BeadSequence | InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}}
    rw [this]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => ?_
    exact (((hact n).compl.union (hact k).compl).union
      (measurableSet_eq_fun (measurable_time n) (measurable_time k)).compl).union
      (MeasurableSet.const _)

lemma measurableSet_good (γ T ℓ : ℝ) : MeasurableSet {D | Good₀ γ T ℓ D} := by
  refine MeasurableSet.inter (measurableSet_bridge γ T ℓ) ?_
  have : {D : BeadSequence | ∀ n, (D n).1 ∈ Ioo 0 T → ∀ s, (D n).2.length γ s univ ≠ 0}
      = ⋂ n : ℕ, ({D | (D n).1 ∈ Ioo 0 T}ᶜ ∪
        ({D | (D n).2.length γ .left univ = 0}ᶜ ∩ {D | (D n).2.length γ .right univ = 0}ᶜ)) := by
    ext D
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff]
    refine forall_congr' fun n => ?_
    rw [imp_iff_not_or]
    refine or_congr_right ⟨fun h => ⟨h _, h _⟩, fun h s => ?_⟩
    cases s
    exacts [h.1, h.2]
  show MeasurableSet {D : BeadSequence | ∀ n, (D n).1 ∈ Ioo 0 T → ∀ s,
    (D n).2.length γ s univ ≠ 0}
  rw [this]
  exact MeasurableSet.iInter fun n => (measurableSet_Ioo.preimage (measurable_time n)).compl.union
    ((measurableSet_eq_fun (measurable_length γ _ n) measurable_const).compl.inter
      (measurableSet_eq_fun (measurable_length γ _ n) measurable_const).compl)

/-- The code of the configuration of duration `T`. -/
def code (γ T : ℝ) (D : BeadSequence) : Code := kappa γ (bridgeConfiguration T D)

lemma measurable_code (γ T : ℝ) : Measurable (code γ T) :=
  (measurable_kappa γ).comp (IGBlueprint.Lib.N76_4.config_measurable T)

/-- One relation serves all durations up to `2`. -/
theorem mem_iff {γ T ℓ : ℝ} (hT : T ∈ Icc (1:ℝ) 2) {D : BeadSequence} (hD : Nice γ T D)
    (A : Curve) (S : Set Curve) :
    ((ℓ, code γ T D), A) ∈ Gset 3 S ↔ diagonalWeld γ ℓ D T A ∧ A ∈ S := by
  set D' : BeadSequence := fun n => if (D n).1 ∈ Ioo 0 T then D n else (5, (D n).2) with hD'
  have hin : ∀ n, (D n).1 ∈ Ioo 0 T → D' n = D n := fun n h => if_pos h
  have hact : ∀ n, (D' n).1 ∈ Ioo 0 3 ↔ (D n).1 ∈ Ioo 0 T := by
    intro n
    by_cases h : (D n).1 ∈ Ioo 0 T
    · rw [hin n h]
      exact iff_of_true ⟨h.1, by linarith [h.2, hT.2]⟩ h
    · have : (D' n).1 = 5 := by simp only [hD', if_neg h]
      rw [this]
      exact iff_of_false (fun h => by norm_num at h) h
  have hsum : ∀ {M : Type} [AddCommMonoid M] [TopologicalSpace M] (f : ℕ → ℝ × QuantumBead → M),
      (∑' n, if (D' n).1 ∈ Ioo 0 3 then f n (D' n) else 0)
        = ∑' n, if (D n).1 ∈ Ioo 0 T then f n (D n) else 0 := by
    intro M _ _ f
    refine tsum_congr fun n => ?_
    by_cases h : (D n).1 ∈ Ioo 0 T
    · rw [if_pos h, if_pos ((hact n).2 h), hin n h]
    · rw [if_neg h, if_neg (mt (hact n).1 h)]
  have hconf : bridgeConfiguration 3 D' = bridgeConfiguration T D := by
    unfold bridgeConfiguration
    congr 1
    funext n
    by_cases h : (D n).1 ∈ Ioo 0 T
    · rw [if_pos h, if_pos ((hact n).2 h), hin n h]
    · rw [if_neg h, if_neg (mt (hact n).1 h)]
  have hside : ∀ s, ∀ t ≤ T, sideMass γ D' s (Ioo 0 t) = sideMass γ D s (Ioo 0 t) := by
    intro s t ht
    unfold sideMass
    refine tsum_congr fun n => ?_
    by_cases h : (D n).1 ∈ Ioo 0 T
    · rw [hin n h]
    · have e : (D' n).1 = 5 := by simp only [hD', if_neg h]
      rw [if_neg, if_neg]
      · exact fun h' => h ⟨h'.1, h'.2.trans_le ht⟩
      · rw [e]; exact fun h' => by linarith [h'.2, hT.2]
  have hsideT : ∀ s, sideMass γ D' s (Ioo 0 3) = sideMass γ D s (Ioo 0 T) := by
    intro s
    unfold sideMass
    refine tsum_congr fun n => ?_
    by_cases h : (D n).1 ∈ Ioo 0 T
    · rw [if_pos h, if_pos ((hact n).2 h), hin n h]
    · rw [if_neg h, if_neg (mt (hact n).1 h)]
  have hnice : Nice γ 3 D' := by
    refine ⟨fun a ha b hb h => ?_, fun s => ?_, fun n hn s => ?_⟩
    · have ha' := (hact a).1 ha
      have hb' := (hact b).1 hb
      dsimp only at h
      rw [hin a ha', hin b hb'] at h
      exact hD.inj ha' hb' h
    · rw [hsideT]; exact hD.fin s
    · have hn' := (hact n).1 hn
      rw [hin n hn']; exact hD.pos n hn' s
  have hbs : ∀ E s, bridgeShore γ D' E 3 s = bridgeShore γ D E T s := by
    intro E s
    unfold bridgeShore
    congr 1
    funext n
    by_cases h : (D n).1 ∈ Ioo 0 T
    · rw [if_pos h, if_pos ((hact n).2 h)]
    · rw [if_neg h, if_neg (mt (hact n).1 h)]
  have hseam : seamRelation γ D' (Ioo 0 3) = seamRelation γ D (Ioo 0 T) := by
    have hgen : {z : ℝ × ℝ | ∃ n, (D' n).1 ∈ Ioo 0 3 ∧
          (z = beadTotals γ D' (Ioo 0 (D' n).1) ∨ z = beadTotals γ D' (Ioc 0 (D' n).1))}
        = {z : ℝ × ℝ | ∃ n, (D n).1 ∈ Ioo 0 T ∧
          (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))} := by
      ext z
      refine exists_congr fun n => ?_
      rw [hact]
      refine and_congr_right fun h => ?_
      rw [hin n h]
      have h1 : beadTotals γ D' (Ioo 0 (D n).1) = beadTotals γ D (Ioo 0 (D n).1) := by
        unfold beadTotals
        rw [hside _ _ h.2.le, hside _ _ h.2.le]
      have h2 : beadTotals γ D' (Ioc 0 (D n).1) = beadTotals γ D (Ioc 0 (D n).1) := by
        have : ∀ s, sideMass γ D' s (Ioc 0 (D n).1) = sideMass γ D s (Ioc 0 (D n).1) := by
          intro s
          unfold sideMass
          refine tsum_congr fun k => ?_
          by_cases hk : (D k).1 ∈ Ioo 0 T
          · rw [hin k hk]
          · have e : (D' k).1 = 5 := by simp only [hD', if_neg hk]
            rw [if_neg, if_neg]
            · exact fun h' => hk ⟨h'.1, h'.2.trans_lt h.2⟩
            · rw [e]; exact fun h' => by linarith [h'.2, h.2, hT.2]
        unfold beadTotals
        rw [this, this]
      rw [h1, h2]
    funext x y
    unfold seamRelation
    rw [hgen]
  have hord : ∀ E A, orderedBeads D' E (Ioo 0 3) A ↔ orderedBeads D E (Ioo 0 T) A := by
    intro E A
    unfold orderedBeads
    have hset : {n | (D' n).1 ∈ Ioo 0 3} = {n | (D n).1 ∈ Ioo 0 T} := Set.ext hact
    rw [hset]
    refine and_congr_right fun _ => forall₂_congr fun n k => ?_
    rw [hact, hact]
    refine forall₂_congr fun hn hk => ?_
    rw [hin n hn, hin k hk]
  have hweld : diagonalWeld γ ℓ D' 3 A ↔ diagonalWeld γ ℓ D T A := by
    unfold diagonalWeld clockQuotient
    refine and_congr_right fun _ => exists_congr fun E => ?_
    simp only [hbs, hseam, hord]
    refine and_congr_left' (forall_congr' fun n => ?_)
    rw [hact]
    refine forall_congr' fun h => ?_
    rw [hin n h]
  have := mem_Gset_iff (γ := γ) (T := 3) (ℓ := ℓ) (D := D') (A := A) (S := S) hnice
  rw [hconf, hweld] at this
  exact this

/-- Under a bridge law the welds are almost surely unique. -/
theorem weld_unique (h4 : Stmt76_4) (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2) (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) (R : Measure BeadSequence)
    (hR : bridgeBeads γ T ℓ P q R) (A₀ : BeadSequence → Curve)
    (hA₀ : ∀ᵐ D ∂ R, diagonalWeld γ ℓ D T (A₀ D)) :
    (∀ᵐ D ∂ R, Good₀ γ T ℓ D) ∧
      ∀ᵐ D ∂ R, ∀ a b, diagonalWeld γ ℓ D T a → diagonalWeld γ ℓ D T b → a = b := by
  haveI := hR.1
  haveI : PolishSpace Curve := (curve_polish).1
  haveI : BorelSpace Curve := (curve_polish).2
  have hgood : ∀ᵐ D ∂ R, Good₀ γ T ℓ D := by
    filter_upwards [hR.2.1, hA₀] with D h1 h2
    exact ⟨h1, pos_of_weld h1.2 h2⟩
  refine ⟨hgood, ?_⟩
  set Wℓ : Set Code := {c | ∃ A, ((ℓ, c), A) ∈ Gset 3 univ} with hWℓ
  have hWa : AnalyticSet Wℓ := by
    have : Wℓ = Prod.fst '' ((fun p : Code × Curve => ((ℓ, p.1), p.2)) ⁻¹' Gset 3 univ) := by
      ext c
      constructor
      · rintro ⟨A, h⟩; exact ⟨(c, A), h, rfl⟩
      · rintro ⟨⟨c', A⟩, h, rfl⟩; exact ⟨A, h⟩
    rw [this]
    refine AnalyticSet.image_of_continuous ?_ continuous_fst
    exact (analytic_Gset 3 MeasurableSet.univ).preimage
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hWn : ∀ μ : Measure Code, IsFiniteMeasure μ → NullMeasurableSet Wℓ μ := fun μ _ =>
    QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hWa μ
  set l : Measure ℝ := volume.restrict (Icc 0 1) with hl
  haveI : IsProbabilityMeasure l := ⟨by
    rw [hl, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  set R' : Measure BeadSequence := (R.prod l).map mark with hR'
  haveI : IsProbabilityMeasure R' :=
    (Measure.isProbabilityMeasure_map_iff measurable_mark.aemeasurable).2 inferInstance
  have hmap : ∀ {Z : Type} [MeasurableSpace Z] (f : BeadSequence → Z), Measurable f →
      (∀ p, f (mark p) = f p.1) → R'.map f = R.map f := by
    intro Z _ f hf h
    rw [hR', Measure.map_map hf measurable_mark]
    have : f ∘ mark = f ∘ Prod.fst := funext h
    rw [this, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hfst : ∀ {p : BeadSequence → Prop}, (∀ᵐ D ∂ R, p D) → ∀ᵐ x ∂(R.prod l), p x.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  have hbr : bridgeBeads γ T ℓ P q R' := by
    refine ⟨inferInstance, ?_, fun t ht => ?_⟩
    · rw [hR', ae_map_iff measurable_mark.aemeasurable (measurableSet_bridge γ T ℓ)]
      exact (hfst hR.2.1).mono fun x hx => hx
    · rw [hmap _ (IGBlueprint.Lib.N76_4.config_measurable t) fun _ => rfl]
      exact hR.2.2 t ht
  have hgood' : ∀ᵐ D ∂ R', Good₀ γ T ℓ D := by
    rw [hR', ae_map_iff measurable_mark.aemeasurable (measurableSet_good γ T ℓ)]
    exact (hfst hgood).mono fun x hx => hx
  have hex : ∀ᵐ D ∂ R, code γ T D ∈ Wℓ := by
    filter_upwards [hgood, hA₀] with D h1 h2
    exact ⟨A₀ D, (mem_iff hT (nice_of_good h1) _ _).2 ⟨h2, mem_univ _⟩⟩
  have hex' : ∀ᵐ D ∂ R', code γ T D ∈ Wℓ := by
    refine ae_of_ae_map (p := fun c => c ∈ Wℓ) (measurable_code γ T).aemeasurable ?_
    rw [hmap _ (measurable_code γ T) fun _ => rfl, ae_iff]
    change (R.map (code γ T)) Wℓᶜ = 0
    rw [Measure.map_apply₀ (measurable_code γ T).aemeasurable (hWn _ inferInstance).compl]
    exact ae_iff.1 hex
  haveI : Nonempty Curve := by
    obtain ⟨D, h⟩ := hA₀.exists
    exact ⟨A₀ D⟩
  set Ws : BeadSequence → Set Curve := fun D => {a | diagonalWeld γ ℓ D T a} with hWs
  set pick : Set Curve → Curve × Curve := fun s =>
    if h : ∃ p : Curve × Curve, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 then h.choose
    else (Classical.epsilon (· ∈ s), Classical.epsilon (· ∈ s)) with hpick
  have hpickmem : ∀ s : Set Curve, s.Nonempty → (pick s).1 ∈ s ∧ (pick s).2 ∈ s := by
    intro s hs
    simp only [hpick]
    split
    case isTrue h => exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    case isFalse h => exact ⟨Classical.epsilon_spec hs, Classical.epsilon_spec hs⟩
  obtain ⟨V, hV01, hV⟩ := exists_not_nullMeasurable
  set A : BeadSequence → Curve := fun D =>
    if (D 0).2.bank .left 0 ∈ V then (pick (Ws D)).2 else (pick (Ws D)).1 with hA
  have hAweld : ∀ᵐ D ∂ R', diagonalWeld γ ℓ D T (A D) := by
    filter_upwards [hgood', hex'] with D h1 h2
    obtain ⟨a, ha⟩ := h2
    have hne : (Ws D).Nonempty := ⟨a, ((mem_iff hT (nice_of_good h1) _ _).1 ha).1⟩
    have := hpickmem _ hne
    simp only [hA]
    split
    exacts [this.2, this.1]
  have hAm : AEMeasurable A R' := h4 γ W T ℓ hγ hW hT hℓ P q hP hq R' hbr A hAweld
  have hAm' : AEMeasurable (A ∘ mark) (R.prod l) := hAm.comp_measurable measurable_mark
  have hsec : ∀ᵐ D ∂ R, AEMeasurable (fun u => (A ∘ mark) (D, u)) l := by
    obtain ⟨g, hg, he⟩ := hAm'
    filter_upwards [Measure.ae_ae_of_ae_prod he] with D hD
    exact ⟨fun u => g (D, u), hg.comp measurable_prodMk_left, hD⟩
  filter_upwards [hsec] with D hD a b ha hb
  by_contra hab
  have hex2 : ∃ p : Curve × Curve, p.1 ∈ Ws D ∧ p.2 ∈ Ws D ∧ p.1 ≠ p.2 := ⟨(a, b), ha, hb, hab⟩
  have hne : (pick (Ws D)).1 ≠ (pick (Ws D)).2 := by
    simp only [hpick, dif_pos hex2]
    exact hex2.choose_spec.2.2
  have e : (fun u => (A ∘ mark) (D, u))
      = fun u => if u ∈ V then (pick (Ws D)).2 else (pick (Ws D)).1 := by
    funext u
    have : Ws (mark (D, u)) = Ws D := rfl
    simp only [Function.comp, hA, this]
    rfl
  rw [e] at hD
  have h2 := hD.nullMeasurable (measurableSet_singleton (pick (Ws D)).2)
  have hpre : (fun u => if u ∈ V then (pick (Ws D)).2 else (pick (Ws D)).1) ⁻¹'
      {(pick (Ws D)).2} = V := by
    ext u
    by_cases hu : u ∈ V
    · simp [hu]
    · simp [hu, hne]
  rw [hpre, hl, nullMeasurableSet_restrict measurableSet_Icc.nullMeasurableSet,
    inter_eq_left.2 hV01] at h2
  exact hV h2

/-! ### The kernel -/

/-- Sets of measures bounded on finitely many sets: a generating π-system. -/
def boxes (α : Type*) [MeasurableSpace α] : Set (Set (Measure α)) :=
  {S | ∃ l : List (Set α × ℝ≥0∞), (∀ p ∈ l, MeasurableSet p.1) ∧ S = {μ | ∀ p ∈ l, μ p.1 ≤ p.2}}

lemma isPiSystem_boxes (α : Type*) [MeasurableSpace α] : IsPiSystem (boxes α) := by
  rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩ -
  refine ⟨l ++ l', fun p hp => ?_, ?_⟩
  · rcases List.mem_append.1 hp with h | h
    exacts [hl p h, hl' p h]
  · ext μ
    simp only [mem_inter_iff, mem_ofPred_eq, List.mem_append]
    exact ⟨fun h p hp => hp.elim (h.1 p) (h.2 p),
      fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩⟩

lemma measurableSet_box {α : Type*} [MeasurableSpace α] (l : List (Set α × ℝ≥0∞))
    (hl : ∀ p ∈ l, MeasurableSet p.1) : MeasurableSet {μ : Measure α | ∀ p ∈ l, μ p.1 ≤ p.2} := by
  have : {μ : Measure α | ∀ p ∈ l, μ p.1 ≤ p.2} = ⋂ p ∈ {p | p ∈ l}, {μ | μ p.1 ≤ p.2} := by
    ext μ; simp
  rw [this]
  exact MeasurableSet.biInter l.finite_toSet.countable fun p hp =>
    measurableSet_le (Measure.measurable_coe (hl p hp)) measurable_const

lemma generateFrom_boxes (α : Type*) [MeasurableSpace α] :
    (inferInstance : MeasurableSpace (Measure α)) = MeasurableSpace.generateFrom (boxes α) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  swap
  · rintro _ ⟨l, hl, rfl⟩; exact measurableSet_box l hl
  refine iSup₂_le fun s hs => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  show borel ℝ≥0∞ ≤ _
  rw [borel_eq_generateFrom_Iic]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨a, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨[(s, a)], fun p hp => ?_, ?_⟩
  · rw [List.mem_singleton.1 hp]; exact hs
  · ext μ; simp

/-- The law of the configuration of a bridge depends measurably on duration and length. -/
theorem measurable_configLaw (γ : ℝ) (P : Measure BeadSequence) [SFinite P]
    (q : ℝ → ℝ × ℝ → ℝ) (hq : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => q x.1 x.2) (Ioi 0 ×ˢ univ))
    (R : ↥square → Measure BeadSequence)
    (hR : ∀ x : ↥square, bridgeBeads γ x.1.1 x.1.2 P q (R x)) :
    Measurable fun x => (R x).map (bridgeConfiguration x.1.1) := by
  have hcm := IGBlueprint.Lib.N76_4.config_measurable
  have hT0 : ∀ x : ↥square, 0 < x.1.1 := fun x => lt_of_lt_of_le one_pos x.2.1.1
  set t : ℕ → ↥square → ℝ := fun n x => x.1.1 - x.1.1/((n:ℝ)+2) with ht
  have htm : ∀ n, Measurable (t n) := fun n => by
    have : Measurable fun x : ↥square => x.1.1 := measurable_fst.comp measurable_subtype_coe
    exact this.sub (this.div_const _)
  have htI : ∀ n x, t n x ∈ Ioo 0 x.1.1 := by
    intro n x
    have h0 := hT0 x
    have h2 : (1:ℝ) < (n:ℝ)+2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    refine ⟨?_, ?_⟩
    · simp only [ht, sub_pos]; exact div_lt_self h0 h2
    · simp only [ht, sub_lt_self_iff]; positivity
  haveI : ∀ x, IsProbabilityMeasure (R x) := fun x => (hR x).1
  haveI : ∀ x : ↥square, IsProbabilityMeasure ((R x).map (bridgeConfiguration x.1.1)) := fun x =>
    (Measure.isProbabilityMeasure_map_iff (hcm _).aemeasurable).2 inferInstance
  refine Measurable.measure_of_isPiSystem (generateFrom_boxes _) (isPiSystem_boxes _) ?_
    (by simp only [measure_univ]; exact measurable_const)
  rintro _ ⟨l, hl, rfl⟩
  set S : Set (Measure (ℝ × Fld quantumStrip)) := {μ | ∀ p ∈ l, μ p.1 ≤ p.2} with hS
  have hSm : MeasurableSet S := measurableSet_box l hl
  -- the configuration of duration `T` is the increasing limit of the shorter ones
  have hres : ∀ (T s : ℝ), s ≤ T → ∀ D : BeadSequence,
      bridgeConfiguration s D = (bridgeConfiguration T D).restrict (Prod.fst ⁻¹' Iio s) := by
    intro T s hs D
    have hm : MeasurableSet (Prod.fst ⁻¹' Iio s : Set (ℝ × Fld quantumStrip)) :=
      measurableSet_Iio.preimage measurable_fst
    unfold bridgeConfiguration
    rw [Measure.restrict_sum _ hm]
    congr 1
    funext n
    by_cases h1 : (D n).1 ∈ Ioo 0 T
    swap
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.trans_le hs⟩), Measure.restrict_zero]
    rw [if_pos h1, MeasureTheory.restrict_dirac' hm]
    by_cases h2 : (D n).1 < s
    · rw [if_pos (show (D n).1 ∈ Ioo 0 s from ⟨h1.1, h2⟩),
        if_pos (show ((D n).1, (D n).2.field) ∈ Prod.fst ⁻¹' Iio s from h2)]
    · rw [if_neg (fun h => h2 h.2),
        if_neg (show ((D n).1, (D n).2.field) ∉ Prod.fst ⁻¹' Iio s from h2)]
  have hlim : ∀ (x : ↥square) (D : BeadSequence), bridgeConfiguration x.1.1 D ∈ S ↔
      ∀ n, bridgeConfiguration (t n x) D ∈ S := by
    intro x D
    constructor
    · intro h n p hp
      rw [hres x.1.1 _ (htI n x).2.le]
      exact (Measure.restrict_apply_le _ _).trans (h p hp)
    intro h p hp
    have hmono : Monotone fun n => (Prod.fst ⁻¹' Iio (t n x) : Set (ℝ × Fld quantumStrip)) := by
      intro a b hab
      refine preimage_mono (Iio_subset_Iio ?_)
      have h0 := hT0 x
      simp only [ht]
      refine sub_le_sub_left (div_le_div_of_nonneg_left h0.le (by positivity) ?_) _
      exact add_le_add (Nat.cast_le.2 hab) le_rfl
    have hU : (⋃ n, (Prod.fst ⁻¹' Iio (t n x) : Set (ℝ × Fld quantumStrip)))
        = Prod.fst ⁻¹' Iio x.1.1 := by
      refine Subset.antisymm (iUnion_subset fun n => preimage_mono (Iio_subset_Iio (htI n x).2.le))
        fun z hz => mem_iUnion.2 ?_
      have h0 := hT0 x
      have hz' : z.1 < x.1.1 := hz
      obtain ⟨n, hn⟩ := exists_nat_gt (x.1.1/(x.1.1 - z.1))
      refine ⟨n, ?_⟩
      show z.1 < x.1.1 - x.1.1/((n:ℝ)+2)
      have hd : 0 < x.1.1 - z.1 := sub_pos.2 hz'
      rw [div_lt_iff₀ hd] at hn
      have : x.1.1/((n:ℝ)+2) < x.1.1 - z.1 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hfull : bridgeConfiguration x.1.1 D p.1
        = (bridgeConfiguration x.1.1 D).restrict (⋃ n, Prod.fst ⁻¹' Iio (t n x)) p.1 := by
      rw [hU, ← hres x.1.1 _ le_rfl]
    rw [hfull, Measure.restrict_apply (hl p hp), inter_iUnion,
      Monotone.measure_iUnion (fun a b hab => inter_subset_inter_right _ (hmono hab))]
    refine iSup_le fun n => ?_
    have := h n p hp
    rwa [hres x.1.1 _ (htI n x).2.le, Measure.restrict_apply (hl p hp)] at this
  have heq : ∀ x : ↥square, ((R x).map (bridgeConfiguration x.1.1)) S
      = ⨅ n, ((R x).map (bridgeConfiguration (t n x))) S := by
    intro x
    have hpre : bridgeConfiguration x.1.1 ⁻¹' S = ⋂ n, bridgeConfiguration (t n x) ⁻¹' S := by
      ext D
      simp only [mem_preimage, mem_iInter]
      exact hlim x D
    have hanti : Antitone fun n => bridgeConfiguration (t n x) ⁻¹' S := by
      intro a b hab D hD p hp
      have h0 := hT0 x
      have hab' : t a x ≤ t b x := by
        simp only [ht]
        refine sub_le_sub_left (div_le_div_of_nonneg_left h0.le (by positivity) ?_) _
        exact add_le_add (Nat.cast_le.2 hab) le_rfl
      rw [hres _ _ hab']
      exact (Measure.restrict_apply_le _ _).trans (hD p hp)
    rw [Measure.map_apply (hcm _) hSm, hpre,
      hanti.measure_iInter (fun n => (hSm.preimage (hcm _)).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩]
    exact iInf_congr fun n => (Measure.map_apply (hcm _) hSm).symm
  simp only [heq]
  refine Measurable.iInf fun n => ?_
  -- each shorter law is an integral against the wedge law
  have htime : ∀ m, Measurable fun z : ↥square × BeadSequence => (z.2 m).1 := fun m =>
    measurable_fst.comp ((measurable_pi_apply m).comp measurable_snd)
  have hon : ∀ m, MeasurableSet {z : ↥square × BeadSequence | (z.2 m).1 ∈ Ioo 0 (t n z.1)} :=
    fun m => (measurableSet_lt measurable_const (htime m)).inter
      (measurableSet_lt (htime m) ((htm n).comp measurable_fst))
  have hconf : Measurable fun z : ↥square × BeadSequence => bridgeConfiguration (t n z.1) z.2 := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp only [IGBlueprint.Lib.N76_4.configuration_apply _ _ hE]
    refine Measurable.tsum fun m => Measurable.ite (hon m) ?_ measurable_const
    exact (measurable_one.indicator hE).comp
      ((IGBlueprint.Lib.N76_4.measurable_beadPoint m).comp measurable_snd)
  have hside : ∀ s, Measurable fun z : ↥square × BeadSequence =>
      sideMass γ z.2 s (Ioo 0 (t n z.1)) := by
    intro s
    unfold sideMass
    exact Measurable.tsum fun m => Measurable.ite (hon m)
      ((measurable_length γ s m).comp measurable_snd) measurable_const
  have hx1 : Measurable fun z : ↥square × BeadSequence => z.1.1.1 :=
    measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)
  have hx2 : Measurable fun z : ↥square × BeadSequence => z.1.1.2 :=
    measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)
  have hqm : ∀ (a : ↥square × BeadSequence → ℝ) (b : ↥square × BeadSequence → ℝ × ℝ),
      Measurable a → Measurable b → (∀ z, 0 < a z) → Measurable fun z => q (a z) (b z) := by
    intro a b ha hb h0
    have h := hq.domRestrict
    exact h.measurable.comp (Measurable.subtype_mk (ha.prodMk hb)
      (h := fun z => ⟨h0 z, mem_univ _⟩))
  set dens : ↥square × BeadSequence → ℝ≥0∞ := fun z => ENNReal.ofReal
    (q (z.1.1.1 - t n z.1) ((z.1.1.2, z.1.1.2) - beadTotals γ z.2 (Ioo 0 (t n z.1)))
      / q z.1.1.1 (z.1.1.2, z.1.1.2)) with hdens
  have hdm : Measurable dens := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · refine hqm _ _ (hx1.sub ((htm n).comp measurable_fst)) ?_
        (fun z => sub_pos.2 (htI n z.1).2)
      exact (hx2.prodMk hx2).sub ((hside .left).ennreal_toReal.prodMk
        (hside .right).ennreal_toReal)
    · exact hqm _ _ hx1 (hx2.prodMk hx2) fun z => hT0 z.1
  have hint : ∀ x : ↥square, ((R x).map (bridgeConfiguration (t n x))) S
      = ∫⁻ D, (bridgeConfiguration (t n x) ⁻¹' S).indicator (fun D => dens (x, D)) D ∂ P := by
    intro x
    rw [(hR x).2.2 _ (htI n x), Measure.map_apply (hcm _) hSm, lintegral_indicator
      (hSm.preimage (hcm _))]
    exact withDensity_apply _ (hSm.preimage (hcm _))
  simp only [hint]
  refine Measurable.lintegral_prod_right' (f := fun z : ↥square × BeadSequence =>
    (bridgeConfiguration (t n z.1) ⁻¹' S).indicator (fun D => dens (z.1, D)) z.2) ?_
  have : (fun z : ↥square × BeadSequence =>
      (bridgeConfiguration (t n z.1) ⁻¹' S).indicator (fun D => dens (z.1, D)) z.2)
      = ((fun z : ↥square × BeadSequence => bridgeConfiguration (t n z.1) z.2) ⁻¹' S).indicator
        dens := rfl
  rw [this]
  exact hdm.indicator (hSm.preimage hconf)

/-- **Step (4).** The kernel of the diagonal welds is measurable on the square. -/
theorem kernelMeasurable : KernelMeasurable := by
  intro h4 γ W P D q K hS _ _ _
  haveI : PolishSpace Curve := (curve_polish).1
  haveI : BorelSpace Curve := (curve_polish).2
  set B₀ := ((zipperOrientedLaw γ W).prod P).map D with hB₀
  have hwedge : quantumWedge γ W B₀ := hS.hLaw
  have hq : hasBeadDensities γ B₀ q := hS.hq
  haveI : IsProbabilityMeasure B₀ := hwedge.1
  have hsqm : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  haveI : PolishSpace ↥square := (isClosed_Icc.prod isClosed_Icc).polishSpace
  have hK : ∀ x : ↥square, ∃ R A, bridgeBeads γ x.1.1 x.1.2 B₀ q R ∧ K x.1 = R.map A ∧
      ∀ᵐ X ∂ R, diagonalWeld γ x.1.2 X x.1.1 (A X) := fun x =>
    hS.hK x.1.1 x.1.2 x.2.1 x.2.2
  choose R A hR hKe hA using hK
  haveI : ∀ x, IsProbabilityMeasure (R x) := fun x => (hR x).1
  have hAm : ∀ x, AEMeasurable (A x) (R x) := fun x =>
    h4 γ W x.1.1 x.1.2 hS.hγ hS.hW x.2.1 x.2.2 B₀ q hwedge hq (R x) (hR x) (A x) (hA x)
  have hlaw := measurable_configLaw γ B₀ q hq.1 R hR
  have hcode : ∀ x : ↥square, (R x).map (code γ x.1.1)
      = ((R x).map (bridgeConfiguration x.1.1)).map (kappa γ) := fun x =>
    (Measure.map_map (measurable_kappa γ) (IGBlueprint.Lib.N76_4.config_measurable _)).symm
  set κ : Kernel ↥square Code := ⟨fun x => (R x).map (code γ x.1.1), by
    simp only [hcode]
    exact (Measure.measurable_map _ (measurable_kappa γ)).comp hlaw⟩ with hκ
  haveI : IsMarkovKernel κ := ⟨fun x =>
    (Measure.isProbabilityMeasure_map_iff (measurable_code γ _).aemeasurable).2 inferInstance⟩
  set E : Set Curve → Set (↥square × Code) := fun B =>
    {p | ∃ a, ((p.1.1.2, p.2), a) ∈ Gset 3 B} with hE
  have hEa : ∀ B, MeasurableSet B → AnalyticSet (E B) := by
    intro B hB
    have : E B = Prod.fst '' ((fun p : (↥square × Code) × Curve =>
        ((p.1.1.1.2, p.1.2), p.2)) ⁻¹' Gset 3 B) := by
      ext p
      constructor
      · rintro ⟨a, h⟩; exact ⟨(p, a), h, rfl⟩
      · rintro ⟨⟨p', a⟩, h, rfl⟩; exact ⟨a, h⟩
    rw [this]
    refine AnalyticSet.image_of_continuous ?_ continuous_fst
    refine (analytic_Gset 3 hB).preimage ((Continuous.prodMk ?_ ?_).prodMk continuous_snd)
    · exact continuous_snd.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))
    · exact continuous_snd.comp continuous_fst
  have key : ∀ (x : ↥square) B, MeasurableSet B → K x.1 B = κ x (Prod.mk x ⁻¹' E B) := by
    intro x B hB
    have hn : NullMeasurableSet (Prod.mk x ⁻¹' E B) ((R x).map (code γ x.1.1)) :=
      QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet
        ((hEa B hB).preimage (Continuous.prodMk_right x)) _
    show K x.1 B = ((R x).map (code γ x.1.1)) (Prod.mk x ⁻¹' E B)
    rw [hKe x, Measure.map_apply_of_aemeasurable (hAm x) hB,
      Measure.map_apply₀ (measurable_code γ _).aemeasurable hn]
    obtain ⟨hgood, huniq⟩ := weld_unique h4 γ W x.1.1 x.1.2 hS.hγ hS.hW x.2.1 x.2.2 B₀ q hwedge
      hq (R x) (hR x) (A x) (hA x)
    refine measure_congr ?_
    filter_upwards [hgood, huniq, hA x] with X h1 h2 h3
    refine propext ⟨fun h => ?_, ?_⟩
    · exact ⟨A x X, (mem_iff x.2.1 (nice_of_good h1) _ _).2 ⟨h3, h⟩⟩
    · rintro ⟨a, ha⟩
      obtain ⟨hw, haB⟩ := (mem_iff x.2.1 (nice_of_good h1) _ _).1 ha
      show A x X ∈ B
      rwa [h2 _ _ h3 hw]
  have hmeas : ∀ B, MeasurableSet B → Measurable fun x : ↥square => K x.1 B := by
    intro B hB
    have hprob : ∀ x : ↥square, IsProbabilityMeasure (K x.1) := fun x => by
      rw [hKe x]; exact (Measure.isProbabilityMeasure_map_iff (hAm x)).2 inferInstance
    have hfin : ∀ (x : ↥square) C, K x.1 C ≠ ⊤ := fun x C => by
      haveI := hprob x; exact measure_ne_top _ _
    have hsum : ∀ x : ↥square, (K x.1 B).toReal + (K x.1 Bᶜ).toReal = 1 := fun x => by
      haveI := hprob x
      rw [← ENNReal.toReal_add (hfin _ _) (hfin _ _), measure_add_measure_compl hB, measure_univ,
        ENNReal.toReal_one]
    have han : ∀ C, MeasurableSet C → ∀ r : ℝ,
        AnalyticSet {x : ↥square | r < (K x.1 C).toReal} := by
      intro C hC r
      rcases lt_or_ge r 0 with hr | hr
      · have : {x : ↥square | r < (K x.1 C).toReal} = univ :=
          eq_univ_of_forall fun x => lt_of_lt_of_le hr ENNReal.toReal_nonneg
        rw [this]; exact MeasurableSet.univ.analyticSet
      have : {x : ↥square | r < (K x.1 C).toReal}
          = {x | ENNReal.ofReal r < κ x (Prod.mk x ⁻¹' E C)} := by
        ext x
        show r < (K x.1 C).toReal ↔ ENNReal.ofReal r < κ x (Prod.mk x ⁻¹' E C)
        rw [← key x C hC, ENNReal.ofReal_lt_iff_lt_toReal hr (hfin _ _)]
      rw [this]
      exact analytic_mass_gt κ (hEa C hC) _
    have hreal : Measurable fun x : ↥square => (K x.1 B).toReal := by
      refine measurable_of_Ioi fun r => ?_
      refine (han B hB r).measurableSet_of_compl ?_
      have : {x : ↥square | r < (K x.1 B).toReal}ᶜ
          = ⋂ n : ℕ, {x | 1 - r - 1/((n:ℝ)+1) < (K x.1 Bᶜ).toReal} := by
        ext x
        simp only [mem_compl_iff, not_lt, mem_iInter, mem_ofPred_eq]
        have h := hsum x
        constructor
        · intro hle n
          have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
          linarith
        · intro hn
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
          have := hn n
          linarith
      rw [this]
      exact AnalyticSet.iInter fun n => han _ hB.compl _
    have : (fun x : ↥square => K x.1 B) = fun x => ENNReal.ofReal (K x.1 B).toReal :=
      funext fun x => (ENNReal.ofReal_toReal (hfin _ _)).symm
    rw [this]
    exact ENNReal.measurable_ofReal.comp hreal
  refine ⟨fun x => if x ∈ square then K x else 0, ?_, fun x hx => if_pos hx⟩
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have : (fun x => (if x ∈ square then K x else 0 : Measure Curve) B)
      = fun x => if h : x ∈ square then K (⟨x, h⟩ : ↥square).1 B else 0 := by
    funext x
    by_cases h : x ∈ square
    · rw [if_pos h, dif_pos h]
    · rw [if_neg h, dif_neg h, Measure.coe_zero, Pi.zero_apply]
  rw [this]
  exact Measurable.dite (s := square) (hmeas B hB) measurable_const hsqm

end IGBlueprint.Lib.N76_5Kernel
