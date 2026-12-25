import IGBlueprint.Lib.N76_4WeldIff
import IGBlueprint.Lib.N76_4SeamSet

/-!
# The analytic relation is length welding, and the measurable selection of a weld
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Weld

open IGBlueprint.Lib.N76_4Geom IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N76_4Code
  IGBlueprint.Lib.N76_4Select
open IGBlueprint.Lib.N76_4 (SeamRemovable)

attribute [local instance] sphMetric sph_secondCountable IGBlueprint.Lib.N76_4Geom.countable_side
  borel_sph

variable {γ T ℓ : ℝ} {D : BeadSequence} {A : Curve}

lemma run_rep (A : Curve) (t : unitInterval) : A.run t = A.rep t := by
  rw [Curve.run, dif_pos t.2]

lemma run_zero (A : Curve) : A.start = A.rep 0 := run_rep A 0
lemma run_one (A : Curve) : A.finish = A.rep 1 := run_rep A 1

lemma trace_eq (A : Curve) : A.trace = range A.rep := by
  unfold Curve.trace
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (run_rep A ⟨t, ht⟩).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, run_rep A t⟩

lemma pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

lemma proj_eq (hA : A.start = pt 0) : beadProjection A = proj false := by
  funext z
  unfold beadProjection proj
  rw [if_neg (hA ▸ pt_ne_pole 0)]
  rfl

lemma geom_iff (w : Wit) (h0 : A.start = pt 0) (h1 : A.finish = pole) :
    Geom A w ↔ Geom' false A.rep w := by
  have hp := proj_eq h0
  have hrun : ∀ t ∈ Ioo (0:ℝ) 1, ∀ h : t ∈ unitInterval, A.run t = A.rep ⟨t, h⟩ :=
    fun t _ h => run_rep A ⟨t, h⟩
  constructor
  · intro h
    refine
      { inj := h.inj, lift := fun t => ?_, order := h.order, enter_eq := h.enter_eq
        leave_eq := h.leave_eq, disj := h.disj, chart_inj := h.chart_inj, holo := h.holo
        at_edge := h.at_edge, at_zero := h.at_zero, at_pole := h.at_pole, mono := h.mono
        range_eq := h.range_eq, proj_inj := hp ▸ h.proj_inj, off := fun z hz t e => ?_ }
    · rw [← hp, h.lift t t.2, hrun t t.2 (Ioo_subset_Icc_self t.2)]
    · refine h.off z hz ?_
      rw [trace_eq, hp, e]; exact mem_range_self t
  · intro h
    refine
      { ends := Or.inl ⟨h0, h1⟩, inj := h.inj, lift := fun t ht => ?_, order := h.order
        enter_eq := h.enter_eq, leave_eq := h.leave_eq, disj := h.disj
        chart_inj := h.chart_inj, holo := h.holo, at_edge := h.at_edge, at_zero := h.at_zero
        at_pole := h.at_pole, mono := h.mono, range_eq := h.range_eq
        proj_inj := hp.symm ▸ h.proj_inj, off := fun z hz hc => ?_ }
    · rw [hp, h.lift ⟨t, ht⟩, hrun t ht (Ioo_subset_Icc_self ht)]
    · rw [trace_eq] at hc
      obtain ⟨t, e⟩ := hc
      exact h.off z hz t (by rw [← hp, e])

instance : Inhabited Wit := ⟨⟨0, ((0, 0), (0, 0)), (0, 0), 0⟩⟩

lemma component_eq {X : Type} [TopologicalSpace X] {S U V : Set X} (hU : U ∈ componentsOf S)
    (hV : V ∈ componentsOf S) {x : X} (hx : x ∈ U) (hy : x ∈ V) : U = V := by
  obtain ⟨a, -, rfl⟩ := hU
  obtain ⟨b, -, rfl⟩ := hV
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

lemma isOpen_of_component (hU : IsOpen (A.traceᶜ)) {U : Set Sph}
    (h : U ∈ componentsOf A.traceᶜ) : IsOpen U ∧ U.Nonempty ∧ U ⊆ A.traceᶜ := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨hU.connectedComponentIn, ⟨a, mem_connectedComponentIn ha⟩,
    connectedComponentIn_subset _ _⟩

lemma isOpen_compl_trace (A : Curve) : IsOpen (A.traceᶜ) := by
  rw [trace_eq]
  exact (isCompact_range A.rep.continuous).isClosed.isOpen_compl

lemma exists_dense_mem {U : Set Sph} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ j, pt (TopologicalSpace.denseSeq ℂ j) ∈ U := by
  have hd : DenseRange pt := OnePoint.denseRange_coe
  have h := (hd.comp (TopologicalSpace.denseRange_denseSeq ℂ) continuous_pt).exists_mem_open hU hne
  exact h

lemma bk_mem {w : Wit} {b : Bool} {r : RC} (h : Geom' b r w) (s : Side) (y : ℝ) :
    bk w s y ∈ Ioo (lo w s) (hi w s) := h.range_eq s ▸ mem_range_self y

/-! ### The shores -/

lemma bank_meas (w : Wit) (s : Side) :
    Measurable fun y : ℝ => bk w s (if s = .left then -y else y) := by
  refine (bk w s).continuous.measurable.comp ?_
  split_ifs
  exacts [measurable_neg, measurable_id]

/-- The shore measure of beads given by witnesses. -/
def shore (γ T : ℝ) (D : BeadSequence) (w : ℕ → Wit) (s : Side) : Measure ℝ :=
  Measure.sum fun n => if (D n).1 ∈ Ioo 0 T then
    ((D n).2.length γ s).map (fun y => bk (w n) s (if s = .left then -y else y)) else 0

lemma shore_apply (w : ℕ → Wit) (s : Side) {B : Set ℝ} (hB : MeasurableSet B) :
    shore γ T D w s B = ∑' n, if (D n).1 ∈ Ioo 0 T then
      (D n).2.length γ s ((fun y => bk (w n) s (if s = .left then -y else y)) ⁻¹' B) else 0 := by
  rw [shore, Measure.sum_apply _ hB]
  refine tsum_congr fun n => ?_
  by_cases hn : (D n).1 ∈ Ioo 0 T
  · rw [if_pos hn, if_pos hn, Measure.map_apply (bank_meas _ _) hB]
  · rw [if_neg hn, if_neg hn, Measure.coe_zero, Pi.zero_apply]

lemma shore_univ (w : ℕ → Wit) (s : Side) :
    shore γ T D w s univ = sideMass γ D s (Ioo 0 T) := by
  rw [shore_apply w s MeasurableSet.univ]
  simp only [preimage_univ]
  unfold sideMass
  exact tsum_congr fun n => by split_ifs <;> rfl

lemma len_finite (hD : Nice γ T D) {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) (s : Side) :
    IsFiniteMeasure ((D n).2.length γ s) := by
  refine ⟨lt_of_le_of_lt ?_ (hD.fin s)⟩
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
  rw [if_pos hn]

lemma mu_eq_shore (hD : Nice γ T D) {w : ℕ → Wit} {r : RC}
    (hw : ∀ n, act T (zD γ D) n → Geom' false r (w n)) (s : Side) (q : ℝ) :
    mu T (zD γ D) w s q = shore γ T D w s (Iic q) := by
  rw [shore_apply w s measurableSet_Iic]
  refine tsum_congr fun n => ?_
  by_cases hn : (D n).1 ∈ Ioo 0 T
  · have hn' : act T (zD γ D) n := hn
    rw [if_pos hn', if_pos hn]
    haveI := len_finite hD hn s
    have e : sel (zD γ D n).2 s = scode ((D n).2.length γ s) := by cases s <;> rfl
    rw [e, mass_eq s _ _ ((hw n hn').mono s), Measure.map_apply (bank_meas _ _) measurableSet_Iic]
  · have hn' : ¬ act T (zD γ D) n := hn
    rw [if_neg hn', if_neg hn]

lemma shore_outside (hD : Nice γ T D) {w : ℕ → Wit} {r : RC}
    (hw : ∀ n, act T (zD γ D) n → Geom' false r (w n)) (s : Side) :
    shore γ T D w s (Iic 0) = 0 ∧ shore γ T D w s (Ioi 1) = 0 := by
  have key : ∀ B : Set ℝ, MeasurableSet B → Disjoint B (Ioo 0 1) → shore γ T D w s B = 0 := by
    intro B hB hd
    rw [shore_apply w s hB, ENNReal.tsum_eq_zero]
    intro n
    by_cases hn : (D n).1 ∈ Ioo 0 T
    swap
    · rw [if_neg hn]
    rw [if_pos hn]
    refine measure_mono_null (t := ∅) (fun y hy => ?_) (by simp)
    have h1 := bk_mem (hw n hn) s (if s = .left then -y else y)
    have h2 := (hw n hn).order s
    exact Set.disjoint_left.1 hd hy ⟨h2.1.trans h1.1, h1.2.trans h2.2.2⟩
  exact ⟨key _ measurableSet_Iic (Set.disjoint_left.2 fun x hx h => absurd h.1 (not_lt.2 hx)),
    key _ measurableSet_Ioi (Set.disjoint_left.2 fun x hx h => absurd h.2 (not_lt.2 (le_of_lt hx)))⟩

lemma measure_Icc_of_null {ν : Measure ℝ} (h : ν (Iic 0) = 0) (t : ℝ) :
    ν (Icc 0 t) = ν (Iic t) := by
  refine le_antisymm (measure_mono Icc_subset_Iic_self) ?_
  calc ν (Iic t) ≤ ν (Icc 0 t ∪ Iic 0) := by
        refine measure_mono fun x hx => ?_
        rcases le_total x 0 with h0 | h0
        · exact Or.inr h0
        · exact Or.inl ⟨h0, hx⟩
    _ ≤ ν (Icc 0 t) + ν (Iic 0) := measure_union_le _ _
    _ = ν (Icc 0 t) := by rw [h, add_zero]

/-- A continuous monotone function which agrees with the distribution function of a finite
measure at the rationals of the unit interval agrees with it on the unit interval. -/
lemma cdf_eq_clock {ν : Measure ℝ} [IsFiniteMeasure ν] (c : C(unitInterval, ℝ)) (hm : Monotone c)
    (h : ∀ (q : ℚ) (hq : (q:ℝ) ∈ unitInterval), c ⟨q, hq⟩ = (ν (Iic (q:ℝ))).toReal)
    (t : unitInterval) : c t = (ν (Iic (t:ℝ))).toReal := by
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · have h' : ((1:ℚ):ℝ) ∈ unitInterval := by simp
    have e : t = ⟨((1:ℚ):ℝ), h'⟩ := Subtype.ext (by simp [h1])
    have e2 : (t:ℝ) = ((1:ℚ):ℝ) := by simp [h1]
    rw [e2, ← h 1 h', ← e]
  have hq : ∀ n : ℕ, ∃ q : ℚ, (t:ℝ) < q ∧ (q:ℝ) < min 1 ((t:ℝ) + 1/((n:ℝ)+1)) := by
    intro n
    refine exists_rat_btwn (lt_min h1 (lt_add_of_pos_right _ (by positivity)))
  choose q hq1 hq2 using hq
  have hmem : ∀ n, (q n : ℝ) ∈ unitInterval := fun n =>
    ⟨t.2.1.trans (hq1 n).le, ((hq2 n).trans_le (min_le_left _ _)).le⟩
  have hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (t:ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (t:ℝ))
      (h := fun n : ℕ => (t:ℝ) + 1/((n:ℝ)+1)) tendsto_const_nhds ?_ (fun n => (hq1 n).le)
      (fun n => ((hq2 n).trans_le (min_le_right _ _)).le)
    have := (tendsto_const_nhds (x := (t:ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  have hc : Tendsto (fun n => c ⟨q n, hmem n⟩) atTop (𝓝 (c t)) :=
    (c.continuous.tendsto t).comp (tendsto_subtype_rng.2 hlim)
  apply le_antisymm
  swap
  · refine ge_of_tendsto' hc fun n => ?_
    rw [h]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 (hq1 n).le))
  · have hsub : ∀ n, c t ≤ (ν (Iic (q n : ℝ))).toReal := fun n => by
      rw [← h (q n) (hmem n)]
      exact hm (show (t:ℝ) ≤ q n from (hq1 n).le)
    have hinf : ⨅ n, ν (Iic (q n : ℝ)) ≤ ν (Iic (t:ℝ)) := by
      have hI : (⋂ n, Iic (q n : ℝ)) ⊆ Iic (t:ℝ) := fun x hx =>
        ge_of_tendsto' hlim fun n => mem_iInter.1 hx n
      refine le_trans (le_of_eq ?_) (measure_mono hI)
      refine (Directed.measure_iInter (fun n => measurableSet_Iic.nullMeasurableSet) ?_
        ⟨0, measure_ne_top _ _⟩).symm
      intro a b
      rcases le_total (q a) (q b) with hab | hab
      · exact ⟨a, Subset.rfl, Iic_subset_Iic.2 (by exact_mod_cast hab)⟩
      · exact ⟨b, Iic_subset_Iic.2 (by exact_mod_cast hab), Subset.rfl⟩
    have h2 : ENNReal.ofReal (c t) ≤ ν (Iic (t:ℝ)) :=
      le_trans (le_iInf fun n => ENNReal.ofReal_le_of_le_toReal (hsub n)) hinf
    have h0 : 0 ≤ c t := by
      have h0' : ((0:ℚ):ℝ) ∈ unitInterval := by simp
      have : c ⟨((0:ℚ):ℝ), h0'⟩ ≤ c t := hm (show ((0:ℚ):ℝ) ≤ t by simpa using t.2.1)
      rw [h 0 h0'] at this
      exact ENNReal.toReal_nonneg.trans this
    have := ENNReal.toReal_mono (measure_ne_top _ _) h2
    rwa [ENNReal.toReal_ofReal h0] at this

lemma ext_rat {μ ν : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ q : ℚ, μ (Iic q) = ν (Iic q))
    (hu : μ univ = ν univ) : μ = ν := by
  refine ext_of_generate_finite (⋃ q : ℚ, {Iic (q:ℝ)}) Real.borel_eq_generateFrom_Iic_rat
    Real.isPiSystem_Iic_rat ?_ hu
  intro s hs
  obtain ⟨q, hq⟩ := mem_iUnion.1 hs
  rw [mem_singleton_iff.1 hq]; exact h q

/-! ### The seam -/

def gens (γ T : ℝ) (D : BeadSequence) : Set (ℝ × ℝ) :=
  {z | ∃ n, (D n).1 ∈ Ioo 0 T ∧
    (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))}

lemma seam_eq : {p : ℝ × ℝ | seamRelation γ D (Ioo 0 T) p.1 p.2} = closure (gens γ T D) := rfl

lemma gen_mem_gens {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) (i : Bool) :
    gen (zD γ D) n i ∈ gens γ T D := by
  refine ⟨n, hn, ?_⟩
  rw [zD_gen]
  cases i
  exacts [Or.inl rfl, Or.inr rfl]

lemma gens_eq_gen {x : ℝ × ℝ} (hx : x ∈ gens γ T D) :
    ∃ n i, act T (zD γ D) n ∧ x = gen (zD γ D) n i := by
  obtain ⟨n, hn, h | h⟩ := hx
  · exact ⟨n, false, hn, by rw [zD_gen]; exact h⟩
  · exact ⟨n, true, hn, by rw [zD_gen]; exact h⟩

lemma gens_Icc (hℓ : 0 ≤ ℓ) (htot : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) :
    gens γ T D ⊆ Icc 0 ℓ ×ˢ Icc 0 ℓ := by
  have key : ∀ (J : Set ℝ), J ⊆ Ioo 0 T → ∀ s, (sideMass γ D s J).toReal ∈ Icc 0 ℓ := by
    intro J hJ s
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have : sideMass γ D s J ≤ sideMass γ D s (Ioo 0 T) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      split_ifs with h1 h2
      exacts [le_rfl, absurd (hJ h1) h2, zero_le, le_rfl]
    have := ENNReal.toReal_mono (by rw [htot]; exact ENNReal.ofReal_ne_top) this
    rwa [htot, ENNReal.toReal_ofReal hℓ] at this
  rintro z ⟨n, hn, rfl | rfl⟩
  · have hJ : Ioo 0 (D n).1 ⊆ Ioo 0 T := fun x hx => ⟨hx.1, hx.2.trans hn.2⟩
    exact ⟨key _ hJ _, key _ hJ _⟩
  · have hJ : Ioc 0 (D n).1 ⊆ Ioo 0 T := fun x hx => ⟨hx.1, hx.2.trans_lt hn.2⟩
    exact ⟨key _ hJ _, key _ hJ _⟩

lemma clamp_mem (hℓ : 0 ≤ ℓ) (q : ℚ) : clamp ℓ q ∈ Icc 0 ℓ :=
  ⟨le_max_left _ _, max_le hℓ (min_le_right _ _)⟩

lemma exists_clamp {x : ℝ} (hx : x ∈ Icc 0 ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, dist (clamp ℓ q) x ≤ ε := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  refine ⟨q, ?_⟩
  rw [Real.dist_eq, abs_le]
  unfold clamp
  have h3 : x - ε ≤ min (q:ℝ) ℓ := le_min h1.le (by linarith [hx.2])
  constructor
  · have := le_max_right (0:ℝ) (min (q:ℝ) ℓ); linarith
  · have : max 0 (min (q:ℝ) ℓ) ≤ x + ε :=
      max_le (by linarith [hx.1]) ((min_le_left _ _).trans h2.le)
    linarith

/-- Exact chains of the seam relation are approximated by paths of codes. -/
lemma chain_approx (hℓ : 0 ≤ ℓ) (htot : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (n : ℕ) : ∀ p ∈ chain (closure (gens γ T D)) n, p.1 ∈ Icc 0 ℓ → p.2 ∈ Icc 0 ℓ ∧
      ∀ ε > 0, ∃ u : Fin (n+1) → Ix,
        (∀ j : Fin n, dist (Q T ℓ (zD γ D) (u j.castSucc)).2 (Q T ℓ (zD γ D) (u j.succ)).1 ≤ ε) ∧
        dist (Q T ℓ (zD γ D) (u 0)).1 p.1 ≤ ε ∧
        dist (Q T ℓ (zD γ D) (u (Fin.last n))).2 p.2 ≤ ε := by
  set V := Q T ℓ (zD γ D) with hV
  have hS : closure (gens γ T D) ⊆ Icc 0 ℓ ×ˢ Icc 0 ℓ :=
    closure_minimal (gens_Icc hℓ htot) (isClosed_Icc.prod isClosed_Icc)
  have diag : ∀ (x : ℝ), x ∈ Icc 0 ℓ → ∀ ε > 0, ∃ j : Ix,
      dist (V j).1 x ≤ ε ∧ dist (V j).2 x ≤ ε := by
    intro x hx ε hε
    obtain ⟨q, hq⟩ := exists_clamp hx hε
    exact ⟨.inr q, hq, hq⟩
  have snoc : ∀ (n : ℕ) (u : Fin (n+1) → Ix) (j' : Ix) (ε : ℝ),
      (∀ j : Fin n, dist (V (u j.castSucc)).2 (V (u j.succ)).1 ≤ ε) →
      dist (V (u (Fin.last n))).2 (V j').1 ≤ ε →
      ∀ j : Fin (n+1), dist (V (Fin.snoc (α := fun _ => Ix) u j' j.castSucc)).2
        (V (Fin.snoc (α := fun _ => Ix) u j' j.succ)).1 ≤ ε := by
    intro n u j' ε h1 h2 j
    rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.succ_last, Fin.snoc_last]; exact h2
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc]; exact h1 i
  induction n with
  | zero =>
    intro p hp h1
    have e : p.1 = p.2 := hp
    refine ⟨e ▸ h1, fun ε hε => ?_⟩
    obtain ⟨j, hj1, hj2⟩ := diag p.1 h1 ε hε
    exact ⟨fun _ => j, fun i => i.elim0, hj1, e ▸ hj2⟩
  | succ n ih =>
    rintro p (hp | ⟨y, hy, hstep⟩) h1
    · obtain ⟨h2, hu⟩ := ih p hp h1
      refine ⟨h2, fun ε hε => ?_⟩
      obtain ⟨u, hl, hf, hlast⟩ := hu (ε/2) (by positivity)
      obtain ⟨j', hj1, hj2⟩ := diag p.2 h2 (ε/2) (by positivity)
      refine ⟨Fin.snoc (α := fun _ => Ix) u j', ?_, ?_, ?_⟩
      · refine snoc n u j' ε (fun j => (hl j).trans (by linarith)) ?_
        have := dist_triangle_right (V (u (Fin.last n))).2 (V j').1 p.2
        linarith
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact hf.trans (by linarith)
      · rw [Fin.snoc_last]; exact hj2.trans (by linarith)
    · obtain ⟨hyI, hu⟩ := ih (p.1, y) hy h1
      have h2 : p.2 ∈ Icc 0 ℓ := by
        rcases hstep with h | h
        exacts [(hS h).2, (hS h).1]
      refine ⟨h2, fun ε hε => ?_⟩
      obtain ⟨u, hl, hf, hlast⟩ := hu (ε/2) (by positivity)
      have : ∃ j' : Ix, dist (V j').1 y ≤ ε/2 ∧ dist (V j').2 p.2 ≤ ε/2 := by
        rcases hstep with h | h
        · obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 h (ε/2) (by positivity)
          obtain ⟨m, i, hm, rfl⟩ := gens_eq_gen hx
          rw [dist_comm, Prod.dist_eq, max_lt_iff] at hd
          refine ⟨.inl (m, i, false), ?_⟩
          simp only [hV, Q, if_pos hm, Bool.false_eq_true, if_false]
          exact ⟨hd.1.le, hd.2.le⟩
        · obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 h (ε/2) (by positivity)
          obtain ⟨m, i, hm, rfl⟩ := gens_eq_gen hx
          rw [dist_comm, Prod.dist_eq, max_lt_iff] at hd
          refine ⟨.inl (m, i, true), ?_⟩
          simp only [hV, Q, if_pos hm, if_true, Prod.fst_swap, Prod.snd_swap]
          exact ⟨hd.2.le, hd.1.le⟩
      obtain ⟨j', hj1, hj2⟩ := this
      refine ⟨Fin.snoc (α := fun _ => Ix) u j', ?_, ?_, ?_⟩
      · refine snoc n u j' ε (fun j => (hl j).trans (by linarith)) ?_
        have := dist_triangle_right (V (u (Fin.last n))).2 (V j').1 y
        have h3 : dist (V (u (Fin.last n))).2 y ≤ ε/2 := hlast
        linarith
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact hf.trans (by linarith)
      · rw [Fin.snoc_last]; exact hj2.trans (by linarith)

/-! ### Members are welds -/

theorem weld_of_mem {S : Set Curve} (hD : Nice γ T D)
    (hmem : ((ℓ, kappa γ (bridgeConfiguration T D)), A) ∈ Gset T S) :
    diagonalWeld γ ℓ D T A ∧ A ∈ S := by
  obtain ⟨z, w₀, c, hg₀, hk, hS⟩ := hmem
  dsimp only at hg₀ hk hS
  refine ⟨?_, hS⟩
  have hk' : k0 (counting' T z) = k0 (counting' T (zD γ D)) := by
    rw [hk, kappa, map_config]
  have hzfin : tot z (Ioo 0 T) .left < ⊤ := by
    rw [hg₀.total]; exact ENNReal.ofReal_lt_top
  have hzD : ∀ n, act T (zD γ D) n → (zD γ D n).2.1.1 ≠ 0 := fun n hn => hD.pos n hn .left
  have hcount := code_inj hzfin hg₀.pos hzD hk'
  rw [counting'_eq, counting'_eq] at hcount
  obtain ⟨e, he⟩ := exists_matching (Z := Z) (fun x => x.1) z (zD γ D) {n | act T z n}
    {n | act T (zD γ D) n} (fun a ha b hb h => hg₀.dist_times a b ha hb h)
    (fun a ha b hb h => hD.inj ha hb h) hcount
  obtain ⟨w, hg⟩ := hg₀.reindex e he
  have hw : ∀ n, act T (zD γ D) n → Geom' false A.rep (w n) := hg.geom
  have h0 : A.start = pt 0 := (run_zero A).trans hg.start
  have h1 : A.finish = pole := (run_one A).trans hg.finish
  have hbp : beadProjection A = proj false := proj_eq h0
  have hdisk : ∀ n, disk A (w n) = disk' (w n) := fun n => by
    unfold disk disk'; rw [hbp]
  have hG : ∀ n, (D n).1 ∈ Ioo 0 T → Geom A (w n) := fun n hn =>
    (geom_iff (w n) h0 h1).2 (hw n hn)
  set E : ℕ → QuantumBead := fun n => bead A (w n) (D n).2.field with hE
  have hbs : ∀ s, bridgeShore γ D E T s = shore γ T D w s := by
    intro s
    unfold bridgeShore shore
    congr 1
  have hsu : ∀ s, shore γ T D w s univ = ENNReal.ofReal ℓ := fun s => by
    rw [shore_univ, ← zD_tot_eq]; exact hg.total s
  haveI : ∀ s, IsFiniteMeasure (shore γ T D w s) := fun s =>
    ⟨by rw [hsu]; exact ENNReal.ofReal_lt_top⟩
  have hLR : shore γ T D w .left = shore γ T D w .right := by
    refine ext_rat (fun q => ?_) (by rw [hsu, hsu])
    rw [← mu_eq_shore hD hw, ← mu_eq_shore hD hw]; exact hg.same q
  have hclock : ∀ t : unitInterval, c t = (shore γ T D w .left (Icc 0 (t:ℝ))).toReal := by
    intro t
    rw [measure_Icc_of_null (shore_outside hD hw .left).1]
    refine cdf_eq_clock c hg.mono (fun q hq => ?_) t
    rw [← mu_eq_shore hD hw]; exact hg.clock q hq
  have hstrict : StrictMono c := by
    intro a b hab
    have hab' : (a:ℝ) < b := hab
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab'
    obtain ⟨q', hq3, hq4⟩ := exists_rat_btwn hq2
    have m1 : (q:ℝ) ∈ unitInterval :=
      ⟨a.2.1.trans hq1.le, (hq2.trans_le b.2.2).le⟩
    have m2 : (q':ℝ) ∈ unitInterval :=
      ⟨a.2.1.trans (hq1.trans hq3).le, hq4.le.trans b.2.2⟩
    calc c a ≤ c ⟨q, m1⟩ := hg.mono (show (a:ℝ) ≤ q from hq1.le)
      _ < c ⟨q', m2⟩ := hg.smono q q' m1 m2 (by exact_mod_cast hq3)
      _ ≤ c b := hg.mono (show (q':ℝ) ≤ b from hq4.le)
  have hℓ : 0 ≤ ℓ := by
    have := hg.mono (show (0 : unitInterval) ≤ 1 from zero_le_one)
    rwa [hg.zero, hg.one] at this
  have htot : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ := fun s => by
    rw [← zD_tot_eq]; exact hg.total s
  -- the curve identifies exactly what the seam identifies
  set P : Set (ℝ × ℝ) := {x | ∃ t u : unitInterval, c t = x.1 ∧ c u = x.2 ∧ A.rep t = A.rep u}
    with hP
  have hPc : IsClosed P := by
    have := m_gensSet.preimage (f := fun x : ℝ × ℝ => (A.rep, c, x))
      (by fun_prop)
    exact this
  have hSP : closure (gens γ T D) ⊆ P := by
    refine closure_minimal (fun x hx => ?_) hPc
    obtain ⟨n, i, hn, rfl⟩ := gens_eq_gen hx
    exact hg.gens n hn i
  have hEqv : ∀ x y, Relation.EqvGen (seamRelation γ D (Ioo 0 T)) x y → x = y ∨ (x, y) ∈ P := by
    intro x y h
    induction h with
    | rel x y h => exact Or.inr (hSP h)
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | ⟨t, u, a, b, r⟩
      exacts [Or.inl rfl, Or.inr ⟨u, t, b, a, r.symm⟩]
    | trans x y v _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨t, u, a, b, r⟩
      · exact ih2
      rcases ih2 with rfl | ⟨t', u', a', b', r'⟩
      · exact Or.inr ⟨t, u, a, b, r⟩
      have e : u = t' := hstrict.injective (b.trans a'.symm)
      exact Or.inr ⟨t, u', a, b', r.trans (e ▸ r')⟩
  have hquot : ∀ t u : unitInterval, A.rep t = A.rep u ↔
      Relation.EqvGen (seamRelation γ D (Ioo 0 T)) (c t) (c u) := by
    intro t u
    constructor
    swap
    · intro h
      rcases hEqv _ _ h with h | ⟨t', u', a, b, r⟩
      · rw [hstrict.injective h]
      · rwa [hstrict.injective a, hstrict.injective b] at r
    intro htu
    rcases eq_or_ne (c t) (c u) with he | hne
    · rw [he]; exact .refl _
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨N, hN⟩ := hg.chain m
    set V := Q T ℓ (zD γ D) with hV
    have hdiag : IsClosed {p : ℝ × ℝ | p.1 = p.2} := isClosed_eq continuous_fst continuous_snd
    have hrange : range V ⊆ (gens γ T D ∪ Prod.swap '' gens γ T D) ∪
        {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∈ Icc 0 ℓ} := by
      have h00 : ((0:ℝ), (0:ℝ)) ∈ {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∈ Icc 0 ℓ} := ⟨rfl, le_rfl, hℓ⟩
      rintro _ ⟨(⟨n, i, sw⟩ | q), rfl⟩
      swap
      · exact Or.inr ⟨rfl, clamp_mem hℓ q⟩
      by_cases hn : act T (zD γ D) n
      · have hmem := gen_mem_gens (γ := γ) (T := T) hn i
        cases sw
        · simp only [hV, Q, if_pos hn, Bool.false_eq_true, if_false]
          exact Or.inl (Or.inl hmem)
        · simp only [hV, Q, if_pos hn, if_true]
          exact Or.inl (Or.inr ⟨_, hmem, rfl⟩)
      · simp only [hV, Q, if_neg hn]
        exact Or.inr h00
    set R := closure (range V) with hR
    have hRsub : R ⊆ (closure (gens γ T D) ∪ Prod.swap '' closure (gens γ T D)) ∪
        {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∈ Icc 0 ℓ} := by
      have hcpt : IsCompact (closure (gens γ T D)) :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
          (closure_minimal (gens_Icc hℓ htot) (isClosed_Icc.prod isClosed_Icc))
      refine closure_minimal (hrange.trans (union_subset_union (union_subset_union subset_closure
        (image_mono subset_closure)) Subset.rfl)) ?_
      exact (isClosed_closure.union (hcpt.image continuous_swap).isClosed).union
        (hdiag.inter (isClosed_Icc.preimage continuous_fst))
    have hRc : IsCompact R := by
      refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
        (closure_minimal (s := range V) (t := Icc (0:ℝ) ℓ ×ˢ Icc 0 ℓ) (fun x hx => ?_)
          (isClosed_Icc.prod isClosed_Icc))
      rcases hrange hx with (h | ⟨y, hy, rfl⟩) | ⟨h1, h2⟩
      · exact gens_Icc hℓ htot h
      · exact ⟨(gens_Icc hℓ htot hy).2, (gens_Icc hℓ htot hy).1⟩
      · exact ⟨h2, h1 ▸ h2⟩
    have hstep : ∀ v ∈ R, Relation.EqvGen (seamRelation γ D (Ioo 0 T)) v.1 v.2 := by
      intro v hv
      rcases hRsub hv with (h | ⟨y, hy, rfl⟩) | ⟨h, -⟩
      · exact .rel _ _ h
      · exact .symm _ _ (.rel _ _ hy)
      · rw [h]; exact .refl _
    have happ : ∀ k : ℕ, ∃ p : Fin (N+1) → Ix, Approx V N k p ∧
        dist (ends V N p) (c t, c u) < 1/((k:ℝ)+1) := by
      intro k
      obtain ⟨_, ⟨p, hp, rfl⟩, hd⟩ :=
        Metric.mem_closure_iff.1 (hN k t u htu hm.le) (1/((k:ℝ)+1)) (by positivity)
      exact ⟨p, hp, by rwa [dist_comm]⟩
    choose p hp hd using happ
    have hcpt : IsCompact (univ.pi fun _ : Fin (N+1) => R) := isCompact_univ_pi fun _ => hRc
    obtain ⟨v, hv, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
      (x := fun k j => V (p k j)) (fun k j _ => subset_closure (mem_range_self _))
    have hj : ∀ j, Tendsto (fun k => V (p (φ k) j)) atTop (𝓝 (v j)) := fun j =>
      (tendsto_pi_nhds.1 hlim) j
    have hzero : Tendsto (fun k => 1/((φ k : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hlink : ∀ j : Fin N, (v j.castSucc).2 = (v j.succ).1 := by
      intro j
      refine dist_le_zero.1 (le_of_tendsto_of_tendsto' ?_ hzero fun k => hp (φ k) j)
      exact ((continuous_snd.tendsto _).comp (hj _)).dist ((continuous_fst.tendsto _).comp (hj _))
    have hends : ((v 0).1, (v (Fin.last N)).2) = (c t, c u) := by
      refine tendsto_nhds_unique (((continuous_fst.tendsto _).comp (hj 0)).prodMk_nhds
        ((continuous_snd.tendsto _).comp (hj (Fin.last N)))) ?_
      refine tendsto_iff_dist_tendsto_zero.2 ?_
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hd (φ k)).le) hzero
    have hchain : ∀ j : Fin (N+1),
        Relation.EqvGen (seamRelation γ D (Ioo 0 T)) (v 0).1 (v j).2 := by
      intro j
      induction j using Fin.induction with
      | zero => exact hstep _ (hv 0 (mem_univ _))
      | succ i ih =>
        have := hstep _ (hv i.succ (mem_univ _))
        rw [← hlink i] at this
        exact .trans _ _ _ ih this
    have := hchain (Fin.last N)
    rwa [show (v 0).1 = c t from congrArg Prod.fst hends,
      show (v (Fin.last N)).2 = c u from congrArg Prod.snd hends] at this
  -- assemble the weld
  refine ⟨⟨h0, h1, ?_⟩, E, fun n hn => ⟨rfl, geometry_of_geom (hG n hn) γ _⟩, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hmem
    have h := hg.proper ⟨t, Ioo_subset_Icc_self ht⟩ ht
    rw [← run_rep] at h
    rcases hmem with e | e
    exacts [h.1 e, h.2 e]
  · have hdc : ∀ n, (D n).1 ∈ Ioo 0 T → disk A (w n) ∈ componentsOf A.traceᶜ := fun n hn =>
      disk_comp (hG n hn)
    have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
    have hmemI : ∀ n, proj false (chart (w n) Complex.I) ∈ disk' (w n) := fun n =>
      ⟨_, ⟨Complex.I, hI, rfl⟩, rfl⟩
    refine ⟨⟨fun n hn => hdc n hn, fun n hn k hk h => ?_, fun U hU => ?_⟩,
      fun n k hn hk hlt s y y' => ?_⟩
    · by_contra hne
      have h' : disk' (w n) = disk' (w k) := by
        rw [← hdisk, ← hdisk]; exact h
      exact hg.apart n k hn hk hne (h' ▸ hmemI n)
    · obtain ⟨hUo, hUne, hUsub⟩ := isOpen_of_component (isOpen_compl_trace A) hU
      obtain ⟨j, hj⟩ := exists_dense_mem hUo hUne
      have hnt : ∀ t, A.rep t ≠ pt (TopologicalSpace.denseSeq ℂ j) := fun t e => by
        refine hUsub hj ?_
        rw [trace_eq]; exact ⟨t, e⟩
      obtain ⟨n, hn, hx⟩ := hg.cover j hnt
      refine ⟨n, hn, ?_⟩
      rw [← hdisk] at hx
      exact component_eq (hdc n hn) hU hx hj
    · have hy : bk (w n) s (if s = .left then -y else y) ∈ Ioo (lo (w n) s) (hi (w n) s) :=
        bk_mem (hw n hn) s _
      have hy' : bk (w k) s (if s = .left then -y' else y') ∈ Ioo (lo (w k) s) (hi (w k) s) :=
        bk_mem (hw k hk) s _
      exact hy.2.trans_le ((hg.ord n k hn hk hlt s).trans hy'.1.le)
  · rw [hbs, hbs]; exact hLR
  · rw [hbs]; exact hsu .left
  · simp only [hbs]
    have hcc : EqOn (fun t => (shore γ T D w .left (Icc 0 t)).toReal)
        (fun t => c (Set.projIcc 0 1 zero_le_one t)) unitInterval := by
      intro t ht
      dsimp only
      rw [Set.projIcc_of_mem zero_le_one ht]
      exact (hclock ⟨t, ht⟩).symm
    have h00 : (0:ℝ) ∈ unitInterval := unitInterval.zero_mem
    have h11 : (1:ℝ) ∈ unitInterval := unitInterval.one_mem
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (c.continuous.comp continuous_projIcc).continuousOn.congr hcc
    · intro a ha b hb hab
      dsimp only
      rw [← hclock ⟨a, ha⟩, ← hclock ⟨b, hb⟩]
      exact hstrict hab
    · exact (hclock ⟨0, h00⟩).symm.trans hg.zero
    · exact (hclock ⟨1, h11⟩).symm.trans hg.one
    · intro t ht u hu
      dsimp only
      rw [run_rep A ⟨t, ht⟩, run_rep A ⟨u, hu⟩, ← hclock ⟨t, ht⟩, ← hclock ⟨u, hu⟩]
      exact hquot _ _
    · obtain ⟨t, ht, hr, hc⟩ := hg.med
      refine ⟨t, ht, ?_, ?_⟩
      · rw [run_rep A t]; exact hr
      · rw [← hclock t]; exact hc

/-! ### Welds are members -/

lemma le_of_ranges {a b c d : ℝ} (h1 : a < b) (h2 : c < d)
    (h : ∀ x ∈ Ioo a b, ∀ x' ∈ Ioo c d, x < x') : b ≤ c := by
  by_contra hc
  push_neg at hc
  have had : a < d := by
    obtain ⟨x, hx⟩ := exists_between h1
    obtain ⟨y, hy⟩ := exists_between h2
    exact hx.1.trans ((h x hx y hy).trans hy.2)
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt (lt_min h1 had) (lt_min hc h2))
  rw [max_lt_iff] at hx1
  rw [lt_min_iff] at hx2
  exact lt_irrefl x (h x ⟨hx1.1, hx2.1⟩ x ⟨hx1.2, hx2.2⟩)

/-- A weld has positive side lengths. -/
theorem pos_of_weld (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (h : diagonalWeld γ ℓ D T A) :
    ∀ n, (D n).1 ∈ Ioo 0 T → ∀ s, (D n).2.length γ s univ ≠ 0 := by
  obtain ⟨hA, E, hE, hord, hLR, huniv, hc⟩ := h
  obtain ⟨-, hsm, -, -, -, -⟩ := hc
  have h0 : A.start = pt 0 := hA.1
  have h1 : A.finish = pole := hA.2.1
  intro n hn s
  have hw : ∀ k, (D k).1 ∈ Ioo 0 T → ∃ w : Wit, Geom' false A.rep w ∧ ∀ s y,
      (E k).bank s y = bk w s (if s = .left then -y else y) := by
    intro k hk
    obtain ⟨w, hg, -, hb⟩ := geom_of_geometry (hE k hk).2
    exact ⟨w, (geom_iff w h0 h1).1 hg, hb⟩
  have hbs : ∀ s', bridgeShore γ D E T s' = bridgeShore γ D E T .left := by
    intro s'
    cases s'
    exacts [rfl, hLR.symm]
  obtain ⟨w, hg, hb⟩ := hw n hn
  have horder := hg.order s
  have m1 : lo w s ∈ unitInterval := ⟨horder.1.le, (horder.2.1.trans horder.2.2).le⟩
  have m2 : hi w s ∈ unitInterval := ⟨(horder.1.trans horder.2.1).le, horder.2.2.le⟩
  have hlt := hsm m1 m2 horder.2.1
  have hfin : IsFiniteMeasure (bridgeShore γ D E T .left) :=
    ⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩
  have hpos : bridgeShore γ D E T s (Ioc (lo w s) (hi w s)) ≠ 0 := by
    rw [hbs]
    intro hz
    have : bridgeShore γ D E T .left (Icc 0 (hi w s))
        ≤ bridgeShore γ D E T .left (Icc 0 (lo w s)) := by
      calc bridgeShore γ D E T .left (Icc 0 (hi w s))
          ≤ bridgeShore γ D E T .left (Icc 0 (lo w s) ∪ Ioc (lo w s) (hi w s)) := by
            refine measure_mono fun x hx => ?_
            rcases le_or_gt x (lo w s) with h | h
            exacts [Or.inl ⟨hx.1, h⟩, Or.inr ⟨h, hx.2⟩]
        _ ≤ _ + _ := measure_union_le _ _
        _ = _ := by rw [hz, add_zero]
    exact absurd hlt (not_lt.2 (ENNReal.toReal_mono (measure_ne_top _ _) this))
  intro hlen
  apply hpos
  rw [bridgeShore, Measure.sum_apply _ measurableSet_Ioc, ENNReal.tsum_eq_zero]
  intro k
  by_cases hk : (D k).1 ∈ Ioo 0 T
  swap
  · rw [if_neg hk, Measure.coe_zero, Pi.zero_apply]
  rw [if_pos hk]
  obtain ⟨v, hv, hb'⟩ := hw k hk
  have hlen_eq : (E k).length γ s = (D k).2.length γ s := by
    unfold QuantumBead.length QuantumBead.shoreField
    rw [(hE k hk).1]
  have hbank : (E k).bank s = fun y => bk v s (if s = .left then -y else y) :=
    funext (hb' s)
  rw [hlen_eq, hbank, Measure.map_apply (bank_meas _ _) measurableSet_Ioc]
  by_cases hkn : (D k).1 = (D n).1
  · obtain rfl : k = n := hinj hk hn hkn
    exact measure_mono_null (subset_univ _) hlen
  · refine measure_mono_null (t := ∅) (fun y hy => ?_) (by simp)
    have hy' : bk v s (if s = .left then -y else y) ∈ Ioc (lo w s) (hi w s) := hy
    have hvy := bk_mem hv s (if s = .left then -y else y)
    rcases lt_or_gt_of_ne hkn with hlt' | hlt'
    · have : ∀ x ∈ Ioo (lo v s) (hi v s), ∀ x' ∈ Ioo (lo w s) (hi w s), x < x' := by
        intro x hx x' hx'
        rw [← hv.range_eq] at hx
        rw [← hg.range_eq] at hx'
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hx'
        have := hord.2 k n hk hn hlt' s (if s = .left then -a else a) (if s = .left then -b else b)
        rw [hb', hb] at this
        split_ifs at this with hs <;> simpa [hs] using this
      have hle : hi v s ≤ lo w s := le_of_ranges (hv.order s).2.1 horder.2.1 this
      exact absurd ((hvy.2.trans_le hle).trans hy'.1) (lt_irrefl _)
    · have : ∀ x ∈ Ioo (lo w s) (hi w s), ∀ x' ∈ Ioo (lo v s) (hi v s), x < x' := by
        intro x hx x' hx'
        rw [← hg.range_eq] at hx
        rw [← hv.range_eq] at hx'
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hx'
        have := hord.2 n k hn hk hlt' s (if s = .left then -a else a) (if s = .left then -b else b)
        rw [hb, hb'] at this
        split_ifs at this with hs <;> simpa [hs] using this
      have hle : hi w s ≤ lo v s := le_of_ranges horder.2.1 (hv.order s).2.1 this
      exact absurd (hy'.2.trans_lt (hle.trans_lt hvy.1)) (lt_irrefl _)

/-- Every weld with curve in `S` is a member of the relation. -/
theorem mem_of_weld {S : Set Curve} (hD : Nice γ T D) (h : diagonalWeld γ ℓ D T A)
    (hS : A ∈ S) : ((ℓ, kappa γ (bridgeConfiguration T D)), A) ∈ Gset T S := by
  obtain ⟨hA, E, hE, hord, hLR, huniv, hc⟩ := h
  obtain ⟨hcont, hsm, hc0, hc1, hquot, tm, htm, htm1, htm2⟩ := hc
  have h0 : A.start = pt 0 := hA.1
  have h1 : A.finish = pole := hA.2.1
  have hbp : beadProjection A = proj false := proj_eq h0
  have hex : ∀ n, ∃ w : Wit, (D n).1 ∈ Ioo 0 T →
      Geom' false A.rep w ∧ (E n).openDisk = disk A w ∧
        ∀ s y, (E n).bank s y = bk w s (if s = .left then -y else y) := by
    intro n
    by_cases hn : (D n).1 ∈ Ioo 0 T
    swap
    · exact ⟨default, fun h => absurd h hn⟩
    obtain ⟨w, hg, hd, hb⟩ := geom_of_geometry (hE n hn).2
    exact ⟨w, fun _ => ⟨(geom_iff w h0 h1).1 hg, hd, hb⟩⟩
  choose w hw using hex
  have hwg : ∀ n, act T (zD γ D) n → Geom' false A.rep (w n) := fun n hn => (hw n hn).1
  have hdisk : ∀ n, (D n).1 ∈ Ioo 0 T → (E n).openDisk = disk' (w n) := fun n hn => by
    rw [(hw n hn).2.1]; unfold disk disk'; rw [hbp]
  have hbs : ∀ s, bridgeShore γ D E T s = shore γ T D w s := by
    intro s
    unfold bridgeShore shore
    congr 1
    funext n
    by_cases hn : (D n).1 ∈ Ioo 0 T
    swap
    · rw [if_neg hn, if_neg hn]
    have hlen : (E n).length γ s = (D n).2.length γ s := by
      unfold QuantumBead.length QuantumBead.shoreField
      rw [(hE n hn).1]
    have hbank : (E n).bank s = fun y => bk (w n) s (if s = .left then -y else y) :=
      funext ((hw n hn).2.2 s)
    rw [if_pos hn, if_pos hn, hlen, hbank]
  have hLR' : ∀ s, shore γ T D w s = shore γ T D w .left := by
    intro s
    cases s
    exacts [rfl, by rw [← hbs, ← hbs]; exact hLR.symm]
  have htot : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ := fun s => by
    rw [← shore_univ w s, hLR' s, ← hbs]; exact huniv
  haveI : IsFiniteMeasure (shore γ T D w .left) :=
    ⟨by rw [shore_univ, htot]; exact ENNReal.ofReal_lt_top⟩
  simp only [hbs] at hcont hsm hc0 hc1 hquot htm2
  set μ := shore γ T D w .left with hμ
  set c : C(unitInterval, ℝ) := ⟨fun t => (μ (Icc 0 (t:ℝ))).toReal, hcont.domRestrict⟩ with hcdef
  have hc : ∀ t : unitInterval, c t = (μ (Icc 0 (t:ℝ))).toReal := fun t => rfl
  have hmono : Monotone c := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Icc_subset_Icc_right hab))
  have hstrict : StrictMono c := fun a b hab => hsm a.2 b.2 hab
  have hz0 : c 0 = 0 := hc0
  have hz1 : c 1 = ℓ := hc1
  have hℓ : 0 ≤ ℓ := hz1 ▸ ENNReal.toReal_nonneg
  have hIic : ∀ q : ℝ, μ (Iic q) = μ (Icc 0 q) := fun q =>
    (measure_Icc_of_null (shore_outside hD hwg .left).1 q).symm
  have hmu : ∀ s q, mu T (zD γ D) w s q = μ (Iic q) := fun s q => by
    rw [mu_eq_shore hD hwg, hLR' s]
  have hrun : ∀ t : unitInterval, A.run t = A.rep t := run_rep A
  have hgens : ∀ n, act T (zD γ D) n → ∀ i, ∃ t u : unitInterval,
      c t = (gen (zD γ D) n i).1 ∧ c u = (gen (zD γ D) n i).2 ∧ A.rep t = A.rep u := by
    intro n hn i
    have hg : gen (zD γ D) n i ∈ gens γ T D := gen_mem_gens hn i
    have hI := gens_Icc hℓ htot hg
    have ivt : ∀ x ∈ Icc (0:ℝ) ℓ, ∃ t : unitInterval, c t = x := by
      intro x hx
      have := intermediate_value_univ (0 : unitInterval) 1 c.continuous
      rw [hz0, hz1] at this
      exact this hx
    obtain ⟨t, ht⟩ := ivt _ hI.1
    obtain ⟨u, hu⟩ := ivt _ hI.2
    refine ⟨t, u, ht, hu, ?_⟩
    rw [← hrun, ← hrun]
    refine (hquot t t.2 u u.2).2 (.rel _ _ ?_)
    have e1 : (μ (Icc 0 (t:ℝ))).toReal = (gen (zD γ D) n i).1 := ht
    have e2 : (μ (Icc 0 (u:ℝ))).toReal = (gen (zD γ D) n i).2 := hu
    dsimp only
    rw [e1, e2]
    exact subset_closure hg
  refine ⟨zD γ D, w, c, ?_, by rw [kappa, map_config], hS⟩
  dsimp only
  refine
    { start := (run_zero A).symm.trans h0, finish := (run_one A).symm.trans h1
      proper := fun t ht => ?_, geom := hwg, dist_times := fun n k hn hk h => hD.inj hn hk h
      pos := fun n hn => hD.pos n hn .left, apart := fun n k hn hk hne hmem => ?_
      cover := fun j hj => ?_, ord := fun n k hn hk hlt s => ?_
      total := fun s => by rw [zD_tot_eq]; exact htot s
      same := fun q => by rw [hmu, hmu]
      clock := fun q hq => by rw [hmu, hIic]; rfl
      zero := hz0, one := hz1, mono := hmono
      smono := fun q q' hq hq' hlt => hstrict (show (q:ℝ) < q' by exact_mod_cast hlt)
      gens := hgens, chain := fun m => ?_
      med := ⟨⟨tm, Ioo_subset_Icc_self htm⟩, htm,
        (hrun ⟨tm, Ioo_subset_Icc_self htm⟩).symm.trans htm1, htm2⟩ }
  · have hmem : A.rep t ∈ A.openTrace := ⟨t, ht, hrun t⟩
    have := Set.disjoint_left.1 hA.2.2 hmem
    exact ⟨fun e => this (Or.inl e), fun e => this (Or.inr e)⟩
  · have hn' : (D n).1 ∈ Ioo 0 T := hn
    have hk' : (D k).1 ∈ Ioo 0 T := hk
    have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
    have hmemn : proj false (chart (w n) Complex.I) ∈ (E n).openDisk := by
      rw [hdisk n hn']; exact ⟨_, ⟨Complex.I, hI, rfl⟩, rfl⟩
    have hmemk : proj false (chart (w n) Complex.I) ∈ (E k).openDisk := by
      rw [hdisk k hk']; exact hmem
    have : (E n).openDisk = (E k).openDisk :=
      component_eq (hord.1.mapsTo hn') (hord.1.mapsTo hk') hmemn hmemk
    exact hne (hord.1.injOn hn' hk' this)
  · have hnt : pt (TopologicalSpace.denseSeq ℂ j) ∈ A.traceᶜ := by
      rw [trace_eq]
      rintro ⟨t, e⟩
      exact hj t e
    obtain ⟨n, hn, hEn⟩ := hord.1.surjOn
      (show connectedComponentIn A.traceᶜ (pt (TopologicalSpace.denseSeq ℂ j))
        ∈ componentsOf A.traceᶜ from ⟨_, hnt, rfl⟩)
    have hn' : (D n).1 ∈ Ioo 0 T := hn
    refine ⟨n, hn', ?_⟩
    rw [← hdisk n hn']
    dsimp only at hEn
    rw [hEn]
    exact mem_connectedComponentIn hnt
  · have hn' : (D n).1 ∈ Ioo 0 T := hn
    have hk' : (D k).1 ∈ Ioo 0 T := hk
    refine le_of_ranges ((hwg n hn).order s).2.1 ((hwg k hk).order s).2.1 fun x hx x' hx' => ?_
    rw [← (hwg n hn).range_eq] at hx
    rw [← (hwg k hk).range_eq] at hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hx'
    have := hord.2 n k hn' hk' hlt s (if s = .left then -a else a) (if s = .left then -b else b)
    rw [(hw n hn').2.2, (hw k hk').2.2] at this
    split_ifs at this with hs <;> simpa [hs] using this
  · obtain ⟨hcpt, hmon⟩ := seam_compact_mono γ T D hD.fin hD.pos
    set c' : ℝ → ℝ := fun t => (μ (Icc 0 t)).toReal with hc'
    obtain ⟨N, hN⟩ := identification_bound hcpt hmon (A := A.run) (c := c')
      (I := unitInterval) isCompact_Icc (by
        refine ContinuousOn.congr (f := fun t => A.rep (Set.projIcc 0 1 zero_le_one t))
          (A.rep.continuous.comp continuous_projIcc).continuousOn fun t ht => ?_
        dsimp only
        rw [Set.projIcc_of_mem zero_le_one ht]
        exact run_rep A ⟨t, ht⟩) hcont (fun t ht u hu h => (hquot t ht u hu).1 h)
    refine ⟨N m, fun k t u htu hd => ?_⟩
    have hmem : (c t, c u) ∈ chain (closure (gens γ T D)) (N m) :=
      hN m t t.2 u u.2 (by rw [hrun, hrun]; exact htu) hd
    have htI : c t ∈ Icc 0 ℓ := by
      refine ⟨hz0 ▸ hmono (show (0:unitInterval) ≤ t from t.2.1), ?_⟩
      rw [← hz1]; exact hmono (show t ≤ (1:unitInterval) from t.2.2)
    obtain ⟨-, happ⟩ := chain_approx hℓ htot (N m) _ hmem htI
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨p, hl, hf, hlast⟩ := happ (min (ε/2) (1/((k:ℝ)+1)))
      (lt_min (by positivity) (by positivity))
    refine ⟨_, ⟨p, fun j => (hl j).trans (min_le_right _ _), rfl⟩, ?_⟩
    rw [dist_comm, Prod.dist_eq]
    exact (max_le (hf.trans (min_le_left _ _)) (hlast.trans (min_le_left _ _))).trans_lt
      (half_lt_self hε)

/-! ### The interface -/

theorem mem_Gset_iff {S : Set Curve} (hD : Nice γ T D) :
    ((ℓ, kappa γ (bridgeConfiguration T D)), A) ∈ Gset T S ↔
      diagonalWeld γ ℓ D T A ∧ A ∈ S :=
  ⟨weld_of_mem hD, fun h => mem_of_weld hD h.1 h.2⟩

/-- The relation over one bead law: a Borel set of curves with removable traces and of full
measure, and the analytic set it defines. -/
theorem exists_relation (P : Measure Curve) (h : ∀ᵐ A ∂P, SeamRemovable A.trace) :
    ∃ S : Set Curve, MeasurableSet S ∧ (∀ᵐ A ∂P, A ∈ S) ∧ AnalyticSet (Gset T S) ∧
      (∀ A ∈ S, SeamRemovable A.trace) ∧
      ∀ (ℓ : ℝ) (D : BeadSequence) (A : Curve), Nice γ T D →
        (((ℓ, kappa γ (bridgeConfiguration T D)), A) ∈ Gset T S ↔
          diagonalWeld γ ℓ D T A ∧ A ∈ S) := by
  obtain ⟨S, hS, hae, hrem⟩ := IGBlueprint.Lib.N76_4.removable_set P h
  exact ⟨S, hS, hae, analytic_Gset T hS, hrem, fun ℓ D A hD => mem_Gset_iff hD⟩

/-! ### The selection -/

theorem weld_select (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (hex : ∀ R, bridgeBeads γ T ℓ P q R →
      ∀ᵐ D ∂ R, ∃ A, diagonalWeld γ ℓ D T A ∧ SeamRemovable A.trace) :
    ∃ f : Measure (ℝ × Fld quantumStrip) → Curve, Measurable f ∧
      ∀ R, bridgeBeads γ T ℓ P q R →
        ∀ᵐ D ∂ R, diagonalWeld γ ℓ D T (f (bridgeConfiguration T D)) := by
  set G : Set (Code × Curve) := (fun p => ((ℓ, p.1), p.2)) ⁻¹' Gset T univ with hG
  have hGa : AnalyticSet G := by
    haveI : PolishSpace Curve := (curve_polish).1
    haveI : PolishSpace Code := inferInstance
    exact (analytic_Gset T MeasurableSet.univ).preimage
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  refine weld_select_of_analytic γ T ℓ P q (kappa γ) (measurable_kappa γ) G hGa fun R hR => ?_
  filter_upwards [hex R hR, hR.2.1] with D hA hD
  obtain ⟨A, hA, _⟩ := hA
  have hnice : Nice γ T D :=
    ⟨hD.2, fun s => by rw [hD.1 s]; exact ENNReal.ofReal_lt_top, pos_of_weld hD.2 hA⟩
  exact ⟨⟨A, mem_of_weld hnice hA (mem_univ A)⟩, fun B hB => (weld_of_mem hnice hB).1⟩

end IGBlueprint.Lib.N76_4Weld
