import MoT.LevRegenDef
import MoT.Pf.S02_B4a

/-!
# Section 2, piece B5, part a: renewal processes of closed sets

`D t` is the first point after `t` of a random closed set which contains `0` and is unbounded.
If at every passage time the process after it is a copy of the process, independent of the past
values, then the one time laws fix the law of the whole process. Also the measurability of `t ↦ inf (closure (range a) ∩ [t,∞))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B4a
open scoped NNReal ENNReal

namespace MoT.Pf.S02_B5

/-! ## The next point of a closed set -/

/-- The next point is left continuous. -/
theorem tendsto_nx_left {A : Set ℝ≥0} (h : Good A) {t : ℝ≥0} {x : ℕ → ℝ≥0} (hx : ∀ n, x n ≤ t)
    (hxt : Tendsto x atTop (𝓝 t)) : Tendsto (fun n => nx A (x n)) atTop (𝓝 (nx A t)) := by
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => Eventually.of_forall fun n => (nx_mono h (hx n)).trans_lt hy⟩
  by_contra hc
  have hfr : ∃ᶠ n in atTop, nx A (x n) ∈ Icc 0 y := by
    refine (not_eventually.1 hc).mono fun n hn => ⟨zero_le, not_lt.1 hn⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hfr
  have haA : a ∈ A := h.closed.mem_of_tendsto hlim (Eventually.of_forall fun n => (nx_spec h _).1)
  have hta : t ≤ a :=
    le_of_tendsto_of_tendsto' (hxt.comp hφ.tendsto_atTop) hlim fun n => (nx_spec h _).2
  exact (not_le.2 hy) ((nx_le haA hta).trans ha.2)

/-- The dyadic limsup of a function; it is the function itself when this is left continuous. -/
def lc (d : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 := (limsup (fun n => (d (dy n t) : ℝ≥0∞)) atTop).toNNReal

theorem measurable_lc : Measurable fun p : (ℝ≥0 → ℝ≥0) × ℝ≥0 => lc p.1 p.2 := by
  refine Measurable.ennreal_toNNReal (Measurable.limsup fun n => Measurable.coe_nnreal_ennreal ?_)
  have h1 : Measurable fun p : ℕ × (ℝ≥0 → ℝ≥0) => p.2 ((p.1 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)
  have h2 : Measurable fun p : (ℝ≥0 → ℝ≥0) × ℝ≥0 => (⌊p.2 * 2 ^ n⌋₊, p.1) :=
    (Nat.measurable_floor.comp (measurable_snd.mul_const _)).prodMk measurable_fst
  exact h1.comp h2

theorem lc_eq {A : Set ℝ≥0} (h : Good A) {d : ℝ≥0 → ℝ≥0} (hd : ∀ t, d t = nx A t) (t : ℝ≥0) : lc d t = d t := by
  have h1 : Tendsto (fun n => (d (dy n t) : ℝ≥0∞)) atTop (𝓝 (d t : ℝ≥0∞)) := by
    simp only [hd]
    exact ENNReal.tendsto_coe.2 (tendsto_nx h t)
  rw [lc, h1.limsup_eq, ENNReal.toNNReal_coe]

/-- The closed range meets `[t,x]`. -/
theorem meets_iff (a : ℕ → ℝ≥0) (t x : ℝ≥0) :
    (closure (range a) ∩ Icc t x).Nonempty ↔
      t ≤ x ∧ ∀ k : ℕ, ∃ n, a n ∈ Icc (t - 1 / (k + 1)) (x + 1 / (k + 1)) := by
  have h0 : Tendsto (fun k : ℕ => (1 : ℝ≥0) / (k + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · rintro ⟨y, hy, hty, hyx⟩
    refine ⟨hty.trans hyx, fun k => ?_⟩
    have hk : (0 : ℝ≥0) < 1 / (k + 1) := by positivity
    obtain ⟨z, hz, n, rfl⟩ := Metric.mem_closure_iff.1 hy ((1 : ℝ≥0) / (k + 1) : ℝ≥0) (by exact_mod_cast hk)
      |>.imp fun z h => (⟨h.2, h.1⟩ : _ ∧ z ∈ range a)
    refine ⟨n, ?_⟩
    rw [NNReal.dist_eq, abs_lt] at hz
    obtain ⟨z1, z2⟩ := hz
    constructor
    · rw [tsub_le_iff_right]
      have : (t : ℝ) ≤ (a n : ℝ) + ((1 / (k + 1) : ℝ≥0) : ℝ) := by
        have : (t : ℝ) ≤ y := by exact_mod_cast hty
        linarith
      exact_mod_cast this
    · have : (a n : ℝ) ≤ (x : ℝ) + ((1 / (k + 1) : ℝ≥0) : ℝ) := by
        have : (y : ℝ) ≤ x := by exact_mod_cast hyx
        linarith
      exact_mod_cast this
  · rintro ⟨htx, h⟩
    choose n hn using h
    have hmem : ∀ k, a (n k) ∈ Icc 0 (x + 1) := by
      refine fun k => ⟨zero_le, (hn k).2.trans (add_le_add le_rfl ?_)⟩
      rw [div_le_one (by positivity)]
      exact le_add_self
    obtain ⟨y, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    have h1 := h0.comp hφ.tendsto_atTop
    refine ⟨y, mem_closure_of_tendsto hlim (Eventually.of_forall fun k => mem_range_self _), ?_, ?_⟩
    · have h2 : Tendsto (fun k => t - 1 / ((φ k : ℝ≥0) + 1)) atTop (𝓝 (t - 0)) := tendsto_const_nhds.sub h1
      rw [tsub_zero] at h2
      exact le_of_tendsto_of_tendsto' h2 hlim fun k => (hn (φ k)).1
    · have h2 : Tendsto (fun k => x + 1 / ((φ k : ℝ≥0) + 1)) atTop (𝓝 (x + 0)) := tendsto_const_nhds.add h1
      rw [add_zero] at h2
      exact le_of_tendsto_of_tendsto' hlim h2 fun k => (hn (φ k)).2

theorem measurable_next_closure (t : ℝ≥0) : Measurable fun a : ℕ → ℝ≥0 => next (closure (range a)) t := by
  have hN : ∀ x : ℝ≥0, MeasurableSet {a : ℕ → ℝ≥0 | (closure (range a) ∩ Icc t x).Nonempty} := by
    intro x
    have e : {a : ℕ → ℝ≥0 | (closure (range a) ∩ Icc t x).Nonempty} = {a : ℕ → ℝ≥0 | t ≤ x} ∩
        ⋂ k : ℕ, ⋃ n, {a : ℕ → ℝ≥0 | a n ∈ Icc (t - 1 / (k + 1)) (x + 1 / (k + 1))} := by
      ext a
      simp only [mem_setOf_eq, meets_iff, mem_inter_iff, mem_iInter, mem_iUnion]
    rw [e]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      (measurable_pi_apply n) measurableSet_Icc)
  refine measurable_of_Iic fun x => ?_
  have e : (fun a : ℕ → ℝ≥0 => next (closure (range a)) t) ⁻¹' Iic x
      = (⋃ m : ℕ, {a : ℕ → ℝ≥0 | (closure (range a) ∩ Icc t m).Nonempty})ᶜ
        ∪ {a : ℕ → ℝ≥0 | (closure (range a) ∩ Icc t x).Nonempty} := by
    ext a
    simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists]
    show sInf (closure (range a) ∩ Ici t) ≤ x ↔ _
    rcases (closure (range a) ∩ Ici t).eq_empty_or_nonempty with he | hne
    · rw [he, NNReal.sInf_empty]
      refine ⟨fun _ => Or.inl fun m => ?_, fun _ => zero_le⟩
      rintro ⟨y, hy, hy'⟩
      exact (Set.eq_empty_iff_forall_notMem.1 he) y ⟨hy, hy'.1⟩
    · have hmem := (isClosed_closure.inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)
      constructor
      · exact fun h => Or.inr ⟨_, hmem.1, hmem.2, h⟩
      · rintro (h | ⟨y, hy, hty, hyx⟩)
        · obtain ⟨y, hy, hty⟩ := hne
          obtain ⟨m, hm⟩ := exists_nat_ge y
          exact absurd ⟨y, hy, hty, hm⟩ (h m)
        · exact (csInf_le (OrderBot.bddBelow _) (show y ∈ closure (range a) ∩ Ici t from ⟨hy, hty⟩)).trans hyx
  rw [e]
  exact (MeasurableSet.iUnion fun m : ℕ => hN m).compl.union (hN x)

/-! ## The renewal property -/

variable {Ω : Type*} [MeasurableSpace Ω] {Ω' : Type*} [MeasurableSpace Ω']

/-- What comes after the passage time `D q`, seen from it. -/
def after (D : ℝ≥0 → Ω → ℝ≥0) (q : ℝ≥0) (ω : Ω) (t : ℝ≥0) : ℝ≥0 := D (D q ω + t) ω - D q ω

structure Renews (P : Measure Ω) (D : ℝ≥0 → Ω → ℝ≥0) : Prop where
  meas : Measurable (Function.uncurry D)
  good : ∀ᵐ ω ∂P, ∃ A, Good A ∧ ∀ t, D t ω = nx A t
  law : ∀ q, IdentDistrib (after D q) (fun ω t => D t ω) P P
  indep : ∀ (n : ℕ) (s : Fin n → ℝ≥0) (q : ℝ≥0), (∀ i, s i ≤ q) →
    IndepFun (fun ω => (fun i => D (s i) ω, D q ω)) (after D q) P

variable {P : Measure Ω} {P' : Measure Ω'} {D : ℝ≥0 → Ω → ℝ≥0} {D' : ℝ≥0 → Ω' → ℝ≥0}

theorem Renews.meas_t (h : Renews P D) (t : ℝ≥0) : Measurable (D t) := h.meas.comp measurable_prodMk_left

theorem Renews.meas_after (h : Renews P D) (q : ℝ≥0) : Measurable (after D q) := by
  refine Measurable.of_eval fun t => Measurable.sub ?_ (h.meas_t q)
  exact h.meas.comp (((h.meas_t q).add measurable_const).prodMk measurable_id)

/-- The value at a later time, read after the passage time. -/
theorem Renews.later (h : Renews P D) (q : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ q', q ≤ q' → D q' ω = D q ω + lc (after D q ω) (q' - D q ω) := by
  filter_upwards [h.good] with ω hω q' hq'
  obtain ⟨A, hA, hv⟩ := hω
  set S := D q ω with hS
  have hSA : S ∈ A := by rw [hS, hv q]; exact (nx_spec hA q).1
  have hB : Good {t : ℝ≥0 | S + t ∈ A} := by
    refine ⟨hA.closed.preimage (by fun_prop), by simpa using hSA, fun ⟨b, hb⟩ => hA.unbdd ⟨S + b, fun x hx => ?_⟩⟩
    rcases le_or_gt x S with hxS | hSx
    · exact hxS.trans le_self_add
    · have hx' : S + (x - S) ∈ A := by rwa [add_tsub_cancel_of_le hSx.le]
      have := add_le_add (le_refl S) (hb hx')
      rwa [add_tsub_cancel_of_le hSx.le] at this
  have haft : ∀ u, after D q ω u = nx {t : ℝ≥0 | S + t ∈ A} u := by
    intro u
    show D (S + u) ω - S = _
    rw [hv, nx_add hA S u, add_tsub_cancel_left]
  rw [lc_eq hB haft, haft]
  have hDS : D q' ω = nx A (S + (q' - S)) := by
    rcases le_or_gt q' S with h1 | h1
    · rw [tsub_eq_zero_of_le h1, add_zero, hv q']
      have hSS : nx A S = S := le_antisymm (nx_le hSA le_rfl) (nx_spec hA S).2
      have hSq : S = nx A q := hS.trans (hv q)
      have h2 : S ≤ nx A q' := hSq.le.trans (nx_mono hA hq')
      rw [hSS]
      exact le_antisymm (nx_le hSA h1) h2
    · rw [add_tsub_cancel_of_le h1.le, hv q']
  rw [hDS, nx_add hA S]

/-! ## The finite dimensional laws -/

/-- Append to the past values the value at a later time, computed from what comes after the last one. -/
def extend {n : ℕ} (q' : ℝ≥0) (x : Fin (n + 1) → ℝ≥0) (d : ℝ≥0 → ℝ≥0) : Fin (n + 2) → ℝ≥0 :=
  Fin.snoc x (x (Fin.last n) + lc d (q' - x (Fin.last n)))

attribute [local irreducible] lc in
theorem measurable_extend (n : ℕ) (q' : ℝ≥0) :
    Measurable fun p : (Fin (n + 1) → ℝ≥0) × (ℝ≥0 → ℝ≥0) => extend q' p.1 p.2 := by
  have hl : Measurable fun p : (Fin (n + 1) → ℝ≥0) × (ℝ≥0 → ℝ≥0) => p.1 (Fin.last n) :=
    (measurable_pi_apply _).comp measurable_fst
  have h3 : Measurable fun p : (Fin (n + 1) → ℝ≥0) × (ℝ≥0 → ℝ≥0) => (p.2, q' - p.1 (Fin.last n)) :=
    measurable_snd.prodMk (measurable_const.sub hl)
  have h2 : Measurable fun p : (Fin (n + 1) → ℝ≥0) × (ℝ≥0 → ℝ≥0) => lc p.2 (q' - p.1 (Fin.last n)) := by
    exact measurable_lc.comp h3
  have h1 : Measurable fun p : (Fin (n + 1) → ℝ≥0) × (ℝ≥0 → ℝ≥0) =>
      p.1 (Fin.last n) + lc p.2 (q' - p.1 (Fin.last n)) := hl.add h2
  refine Measurable.of_eval fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa only [extend, Fin.snoc_last] using h1
  | cast i =>
    simp only [extend, Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst

/-- The law of the next tuple from the law of the past and the one time laws. -/
theorem Renews.map_snoc [IsProbabilityMeasure P] (h : Renews P D) {n : ℕ} (s : Fin (n + 2) → ℝ≥0) (hs : Monotone s)
    {A : Set (Fin (n + 2) → ℝ≥0)} (hA : MeasurableSet A) :
    P.map (fun ω i => D (s i) ω) A
      = ∫⁻ x, P {ω | Fin.snoc x (x (Fin.last n) + D (s (Fin.last (n + 1)) - x (Fin.last n)) ω) ∈ A}
          ∂P.map (fun ω (i : Fin (n + 1)) => D (s i.castSucc) ω) := by
  set q := s (Fin.last n).castSucc with hq
  set q' := s (Fin.last (n + 1)) with hq'
  set past : Ω → Fin (n + 1) → ℝ≥0 := fun ω i => D (s i.castSucc) ω with hpast
  have mpast : Measurable past := Measurable.of_eval fun i => h.meas_t _
  have maft := h.meas_after q
  have hqq' : q ≤ q' := hs (Fin.le_last _)
  have hsq : ∀ i : Fin (n + 1), s i.castSucc ≤ q := fun i => hs (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
  have hind : IndepFun past (after D q) P := by
    have h1 := h.indep (n + 1) (fun i => s i.castSucc) q hsq
    exact h1.comp measurable_fst measurable_id
  have htup : (fun ω i => D (s i) ω) =ᵐ[P] fun ω => extend q' (past ω) (after D q ω) := by
    filter_upwards [h.later q] with ω hω
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [extend, Fin.snoc_last]
      exact hω q' hqq'
    | cast i =>
      simp only [extend, Fin.snoc_castSucc, hpast]
  have hm := measurable_extend n q'
  have hpair : P.map (fun ω => (past ω, after D q ω)) = (P.map past).prod (P.map (after D q)) :=
    (indepFun_iff_map_prod_eq_prod_map_map mpast.aemeasurable maft.aemeasurable).1 hind
  have e1 : P.map (fun ω i => D (s i) ω)
      = ((P.map past).prod (P.map (after D q))).map (fun p => extend q' p.1 p.2) := by
    rw [Measure.map_congr htup, ← hpair, Measure.map_map hm (mpast.prodMk maft)]
    rfl
  rw [e1, Measure.map_apply hm hA, Measure.prod_apply (hm hA)]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun d : ℝ≥0 → ℝ≥0 => extend q' x d := hm.comp measurable_prodMk_left
  show P.map (after D q) ((fun d => extend q' x d) ⁻¹' A) = _
  rw [(h.law q).map_eq]
  have mD : Measurable fun ω t => D t ω := Measurable.of_eval fun t => h.meas_t t
  rw [Measure.map_apply mD (hx hA)]
  refine measure_congr ?_
  filter_upwards [h.good] with ω hω
  obtain ⟨B, hB, hv⟩ := hω
  have e : lc (fun t => D t ω) (q' - x (Fin.last n)) = D (q' - x (Fin.last n)) ω := lc_eq hB hv _
  refine propext ?_
  show extend q' x (fun t => D t ω) ∈ A ↔ _
  rw [extend, e]

/-- Two renewal processes with the same one time laws have the same finite dimensional laws. -/
theorem map_tuple [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (h : Renews P D) (h' : Renews P' D')
    (h1 : ∀ t, IdentDistrib (D t) (D' t) P P') (n : ℕ) (s : Fin n → ℝ≥0) (hs : Monotone s) :
    P.map (fun ω i => D (s i) ω) = P'.map (fun ω i => D' (s i) ω) := by
  induction n with
  | zero =>
    have e : (fun (ω : Ω') (i : Fin 0) => D' (s i) ω) = fun _ i => i.elim0 := by
      funext ω i; exact i.elim0
    have e' : (fun (ω : Ω) (i : Fin 0) => D (s i) ω) = fun _ i => i.elim0 := by
      funext ω i; exact i.elim0
    rw [e, e', Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ m ih =>
    cases m with
    | zero =>
      have mc : Measurable fun (x : ℝ≥0) (_ : Fin 1) => x := Measurable.of_eval fun _ => measurable_id
      have e : ∀ {Θ : Type _} [MeasurableSpace Θ] (Q : Measure Θ) (G : ℝ≥0 → Θ → ℝ≥0), Measurable (G (s 0)) →
          Q.map (fun ω i => G (s i) ω) = (Q.map (G (s 0))).map (fun x (_ : Fin 1) => x) := by
        intro Θ _ Q G hG
        rw [Measure.map_map mc hG]
        congr 1
        funext ω i
        rw [Fin.fin_one_eq_zero i]
        rfl
      have e2 : ∀ (Q : Measure Ω') (G : ℝ≥0 → Ω' → ℝ≥0), Measurable (G (s 0)) →
          Q.map (fun ω i => G (s i) ω) = (Q.map (G (s 0))).map (fun x (_ : Fin 1) => x) := by
        intro Q G hG
        rw [Measure.map_map mc hG]
        congr 1
        funext ω i
        rw [Fin.fin_one_eq_zero i]
        rfl
      rw [e P D (h.meas_t _), e2 P' D' (h'.meas_t _), (h1 (s 0)).map_eq]
    | succ k =>
      ext A hA
      rw [h.map_snoc s hs hA, h'.map_snoc s hs hA,
        ih (fun i => s i.castSucc) (hs.comp Fin.strictMono_castSucc.monotone)]
      refine lintegral_congr fun x => ?_
      have hf : Measurable fun y : ℝ≥0 => (Fin.snoc x (x (Fin.last k) + y) : Fin (k + 2) → ℝ≥0) := by
        refine Measurable.of_eval fun i => ?_
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact measurable_const.add measurable_id
        | cast i =>
          simp only [Fin.snoc_castSucc]
          exact measurable_const
      exact (h1 _).measure_mem_eq (hf hA)

/-- Two renewal processes with the same one time laws have the same law. -/
theorem identDistrib_of_renews [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (h : Renews P D)
    (h' : Renews P' D') (h1 : ∀ t, IdentDistrib (D t) (D' t) P P') :
    IdentDistrib (fun ω t => D t ω) (fun ω t => D' t ω) P P' := by
  have mD : Measurable fun ω t => D t ω := Measurable.of_eval fun t => h.meas_t t
  have mD' : Measurable fun ω t => D' t ω := Measurable.of_eval fun t => h'.meas_t t
  refine ⟨mD.aemeasurable, mD'.aemeasurable, ?_⟩
  have hfin : ∀ I : Finset ℝ≥0,
      (P.map fun ω t => D t ω).map I.restrict = (P'.map fun ω t => D' t ω).map I.restrict := by
    intro I
    set s : Fin I.card → ℝ≥0 := fun i => I.orderEmbOfFin rfl i with hs
    set back : (Fin I.card → ℝ≥0) → (I → ℝ≥0) := fun v a => v ((I.orderIsoOfFin rfl).symm a) with hback
    have mb : Measurable back := Measurable.of_eval fun a => measurable_pi_apply _
    have hsa : ∀ a : I, s ((I.orderIsoOfFin rfl).symm a) = a := by
      intro a
      show ((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm a) : ℝ≥0) = a
      rw [OrderIso.apply_symm_apply]
    have m1 : Measurable fun ω i => D (s i) ω := Measurable.of_eval fun i => h.meas_t _
    have m1' : Measurable fun ω i => D' (s i) ω := Measurable.of_eval fun i => h'.meas_t _
    have e : (I.restrict ∘ fun ω t => D t ω) = back ∘ fun ω i => D (s i) ω := by
      funext ω a
      simp only [Function.comp_apply, Finset.restrict, hback, hsa]
    have e' : (I.restrict ∘ fun ω t => D' t ω) = back ∘ fun ω i => D' (s i) ω := by
      funext ω a
      simp only [Function.comp_apply, Finset.restrict, hback, hsa]
    rw [Measure.map_map (Finset.measurable_restrict _) mD, Measure.map_map (Finset.measurable_restrict _) mD', e, e',
      ← Measure.map_map mb m1, ← Measure.map_map mb m1',
      map_tuple h h' h1 _ s (I.orderEmbOfFin rfl).monotone]
  have hp : IsProjectiveLimit (P.map fun ω t => D t ω) fun I => (P.map fun ω t => D t ω).map I.restrict :=
    fun _ => rfl
  have hp' : IsProjectiveLimit (P'.map fun ω t => D' t ω) fun I => (P.map fun ω t => D t ω).map I.restrict :=
    fun I => (hfin I).symm
  exact hp.unique hp'

end MoT.Pf.S02_B5
