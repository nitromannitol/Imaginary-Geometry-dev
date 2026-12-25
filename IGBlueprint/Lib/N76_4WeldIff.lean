import IGBlueprint.Lib.N76_4Weld

/-!
# The analytic relation and length welding

On bead sequences with distinct times, finite side totals and positive side lengths, the members of
`Gset T S` over the code of the configuration are exactly the solutions of `diagonalWeld` which lie
in `S`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Weld

open IGBlueprint.Lib.N76_4Geom IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N76_4Code
  IGBlueprint.Lib.N76_4Select

attribute [local instance] sphMetric sph_secondCountable IGBlueprint.Lib.N76_4Geom.countable_side
  borel_sph

/-- Bead sequences with distinct times, finite side totals and positive side lengths. -/
structure Nice (γ T : ℝ) (D : BeadSequence) : Prop where
  inj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}
  fin : ∀ s, sideMass γ D s (Ioo 0 T) < ⊤
  pos : ∀ n, (D n).1 ∈ Ioo 0 T → ∀ s, (D n).2.length γ s univ ≠ 0

def zD (γ : ℝ) (D : BeadSequence) : ℕ → Z := fun n => phi γ ((D n).1, (D n).2.field)

variable {γ T ℓ : ℝ} {D : BeadSequence}

lemma zD_time (n : ℕ) : (zD γ D n).1 = (D n).1 := rfl

lemma zD_tot_eq (J : Set ℝ) (s : Side) : tot (zD γ D) J s = sideMass γ D s J := by
  unfold tot sideMass
  refine tsum_congr fun n => ?_
  cases s <;> rfl

lemma zD_gen (n : ℕ) (i : Bool) :
    gen (zD γ D) n i = beadTotals γ D (if i then Ioc 0 (D n).1 else Ioo 0 (D n).1) := by
  unfold gen beadTotals times
  rw [zD_tot_eq, zD_tot_eq]
  cases i <;> rfl

lemma map_config : (bridgeConfiguration T D).map (phi γ) = counting' T (zD γ D) := by
  unfold bridgeConfiguration counting'
  rw [Measure.map_sum (measurable_phi γ).aemeasurable]
  congr 1
  funext n
  have e : act T (zD γ D) n ↔ (D n).1 ∈ Ioo 0 T := Iff.rfl
  by_cases h : (D n).1 ∈ Ioo 0 T
  · rw [if_pos h, if_pos (e.2 h), Measure.map_dirac' (measurable_phi γ)]; rfl
  · rw [if_neg h, if_neg (mt e.1 h), Measure.map_zero]

/-! ### The code determines the beads -/

lemma counting'_eq (z : ℕ → Z) : counting' T z = counting z {n | act T z n} := by
  unfold counting' counting
  rfl

lemma counting_W (z : ℕ → Z) (hfin : tot z (Ioo 0 T) .left < ⊤) (k : ℕ) :
    counting' T z (Wset k) < ⊤ := by
  have h : counting' T z (Wset k) ≤ ((k:ℝ≥0∞)+1) * tot z (Ioo 0 T) .left := by
    rw [counting', Measure.sum_apply _ (measurableSet_W k), tot, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    by_cases hn : act T z n
    · rw [if_pos hn, if_pos (show (z n).1 ∈ Ioo 0 T from hn),
        Measure.dirac_apply' _ (measurableSet_W k)]
      by_cases hw : z n ∈ Wset k
      · rw [indicator_of_mem hw]
        have h1 : ((k:ℝ≥0∞)+1)⁻¹ < (z n).2.1.1 := hw
        calc (1 : Z → ℝ≥0∞) (z n) = ((k:ℝ≥0∞)+1) * ((k:ℝ≥0∞)+1)⁻¹ :=
              (ENNReal.mul_inv_cancel (by simp) (by finiteness)).symm
          _ ≤ _ := mul_le_mul_right h1.le _
      · rw [indicator_of_notMem hw]; exact zero_le
    · rw [if_neg hn]; simp
  exact h.trans_lt (ENNReal.mul_lt_top (by finiteness) hfin)

lemma counting_supp (z : ℕ → Z) (hpos : ∀ n, act T z n → (z n).2.1.1 ≠ 0) :
    counting' T z (⋃ k, Wset k)ᶜ = 0 := by
  have hm : MeasurableSet (⋃ k, Wset k)ᶜ := (MeasurableSet.iUnion measurableSet_W).compl
  rw [counting', Measure.sum_apply _ hm, ENNReal.tsum_eq_zero]
  intro n
  by_cases hn : act T z n
  · rw [if_pos hn, Measure.dirac_apply' _ hm, indicator_of_notMem]
    rw [mem_compl_iff, not_not, mem_iUnion]
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hpos n hn)
    refine ⟨k, lt_of_le_of_lt (ENNReal.inv_le_inv.2 (by simp)) hk⟩
  · rw [if_neg hn]; rfl

lemma code_inj {z z' : ℕ → Z} (hfin : tot z (Ioo 0 T) .left < ⊤)
    (hpos : ∀ n, act T z n → (z n).2.1.1 ≠ 0) (hpos' : ∀ n, act T z' n → (z' n).2.1.1 ≠ 0)
    (h : k0 (counting' T z) = k0 (counting' T z')) : counting' T z = counting' T z' :=
  (exists_code Wset measurableSet_W).choose_spec.2 _ _ (counting_W z hfin)
    (counting_supp z hpos) (counting_supp z' hpos') h

/-! ### Reindexing -/

lemma tot_reindex {z z' : ℕ → Z} (e : {n | act T z n} ≃ {n | act T z' n})
    (he : ∀ n, z' (e n) = z n) {J : Set ℝ} (hJ : J ⊆ Ioo 0 T) (s : Side) :
    tot z J s = tot z' J s := by
  have h : ∀ y : ℕ → Z, tot y J s
      = ∑' n : {n | act T y n}, if (y n).1 ∈ J then (sel (y n).2 s).1 else 0 := by
    intro y
    refine (tsum_subtype_eq_of_support_subset fun n hn => ?_).symm
    rw [Function.mem_support] at hn
    split_ifs at hn with hc
    · exact hJ hc
    · exact absurd rfl hn
  rw [h, h, ← e.tsum_eq (fun n : {n | act T z' n} =>
    if (z' n).1 ∈ J then (sel (z' n).2 s).1 else 0)]
  exact tsum_congr fun n => by rw [he]

lemma Good.reindex {r : RC} {z z' : ℕ → Z} {w : ℕ → Wit} {c : C(unitInterval, ℝ)}
    (h : Good T ℓ r z w c) (e : {n | act T z n} ≃ {n | act T z' n}) (he : ∀ n, z' (e n) = z n) :
    ∃ w', Good T ℓ r z' w' c := by
  set w' : ℕ → Wit := fun m => if hm : act T z' m then w (e.symm ⟨m, hm⟩) else w 0 with hw'
  have back : ∀ m (hm : act T z' m), ∃ n, act T z n ∧ w' m = w n ∧ z' m = z n ∧
      (e.symm ⟨m, hm⟩ : ℕ) = n := by
    intro m hm
    refine ⟨e.symm ⟨m, hm⟩, (e.symm ⟨m, hm⟩).2, by rw [hw']; exact dif_pos hm, ?_, rfl⟩
    rw [← he, e.apply_symm_apply]
  have fwd : ∀ n (hn : act T z n), ∃ m, act T z' m ∧ w' m = w n ∧ z' m = z n := by
    intro n hn
    refine ⟨e ⟨n, hn⟩, (e ⟨n, hn⟩).2, ?_, he ⟨n, hn⟩⟩
    have h2 : act T z' (e ⟨n, hn⟩ : ℕ) := (e ⟨n, hn⟩).2
    simp only [hw', dif_pos h2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have inj : ∀ m k (hm : act T z' m) (hk : act T z' k),
      (e.symm ⟨m, hm⟩ : ℕ) = e.symm ⟨k, hk⟩ → m = k := by
    intro m k hm hk h1
    have := e.symm.injective (Subtype.ext h1)
    exact congrArg Subtype.val this
  have htot : ∀ J ⊆ Ioo 0 T, ∀ s, tot z' J s = tot z J s := fun J hJ s =>
    (tot_reindex e he hJ s).symm
  have hgen : ∀ m n, act T z n → z' m = z n → ∀ i, gen z' m i = gen z n i := by
    intro m n hn h1 i
    have hJ : times z n i ⊆ Ioo 0 T := by
      unfold times
      cases i
      · exact fun x hx => ⟨hx.1, hx.2.trans hn.2⟩
      · exact fun x hx => ⟨hx.1, hx.2.trans_lt hn.2⟩
    have h2 : times z' m i = times z n i := by unfold times; rw [h1]
    unfold gen
    rw [h2, htot _ hJ, htot _ hJ]
  have hmu : ∀ s q, mu T z' w' s q = mu T z w s q := by
    intro s q
    have h : ∀ (y : ℕ → Z) (v : ℕ → Wit), mu T y v s q
        = ∑' n : {n | act T y n}, mass s (sel (y n).2 s) (bk (v n) s) q := by
      intro y v
      have : ∑' n : {n | act T y n}, mass s (sel (y n).2 s) (bk (v n) s) q
          = ∑' n, {n | act T y n}.indicator
              (fun n => mass s (sel (y n).2 s) (bk (v n) s) q) n :=
        tsum_subtype _ (fun n => mass s (sel (y n).2 s) (bk (v n) s) q)
      rw [this]
      refine tsum_congr fun n => ?_
      rw [indicator_apply]; rfl
    rw [h, h, ← e.tsum_eq (fun n : {n | act T z' n} => mass s (sel (z' n).2 s) (bk (w' n) s) q)]
    refine tsum_congr fun n => ?_
    have h2 : act T z' (e n : ℕ) := (e n).2
    have h3 : w' (e n) = w n := by
      simp only [hw', dif_pos h2, Subtype.coe_eta, Equiv.symm_apply_apply]
    rw [h3, he]
  have hQ : ∀ j, ∃ j', Q T ℓ z' j' = Q T ℓ z j := by
    rintro (⟨n, i, sw⟩ | q)
    swap
    · exact ⟨.inr q, rfl⟩
    by_cases hn : act T z n
    · obtain ⟨m, hm, -, h1⟩ := fwd n hn
      refine ⟨.inl (m, i, sw), ?_⟩
      simp only [Q, if_pos hn, if_pos hm, hgen m n hn h1]
    · refine ⟨.inr 0, ?_⟩
      have h0 : clamp ℓ 0 = 0 := by
        unfold clamp
        rw [Rat.cast_zero]
        exact max_eq_left (min_le_left _ _)
      simp only [Q, if_neg hn, h0, Prod.mk_zero_zero]
  refine ⟨w', ?_⟩
  refine
    { start := h.start, finish := h.finish, proper := h.proper, zero := h.zero, one := h.one
      mono := h.mono, smono := h.smono, med := h.med
      geom := ?_, dist_times := ?_, pos := ?_, apart := ?_, cover := ?_, ord := ?_, total := ?_
      same := ?_, clock := ?_, gens := ?_, chain := ?_ }
  · intro m hm
    obtain ⟨n, hn, hw, -, -⟩ := back m hm
    rw [hw]; exact h.geom n hn
  · intro m k hm hk h1
    obtain ⟨n, hn, -, hz, e1⟩ := back m hm
    obtain ⟨n', hn', -, hz', e2⟩ := back k hk
    rw [hz, hz'] at h1
    exact inj m k hm hk (e1.trans ((h.dist_times n n' hn hn' h1).trans e2.symm))
  · intro m hm
    obtain ⟨n, hn, -, hz, -⟩ := back m hm
    rw [hz]; exact h.pos n hn
  · intro m k hm hk hne
    obtain ⟨n, hn, hw, -, e1⟩ := back m hm
    obtain ⟨n', hn', hw', -, e2⟩ := back k hk
    rw [hw, hw']
    exact h.apart n n' hn hn' fun hc => hne (inj m k hm hk (e1.trans (hc.trans e2.symm)))
  · intro j hj
    obtain ⟨n, hn, h1⟩ := h.cover j hj
    obtain ⟨m, hm, hw, -⟩ := fwd n hn
    exact ⟨m, hm, by rw [hw]; exact h1⟩
  · intro m k hm hk hlt s
    obtain ⟨n, hn, hw, hz, -⟩ := back m hm
    obtain ⟨n', hn', hw', hz', -⟩ := back k hk
    rw [hz, hz'] at hlt
    rw [hw, hw']
    exact h.ord n n' hn hn' hlt s
  · intro s
    rw [htot _ Subset.rfl]; exact h.total s
  · intro q
    rw [hmu, hmu]; exact h.same q
  · intro q hq
    rw [hmu]; exact h.clock q hq
  · intro m hm i
    obtain ⟨n, hn, -, hz, -⟩ := back m hm
    rw [hgen m n hn hz]; exact h.gens n hn i
  · intro m
    obtain ⟨N, hN⟩ := h.chain m
    refine ⟨N, fun k t u htu hd => closure_mono ?_ (hN k t u htu hd)⟩
    rintro _ ⟨p, hp, rfl⟩
    choose f hf using hQ
    have hf' : ∀ a, Q T ℓ z' (f (p a)) = Q T ℓ z (p a) := fun a => hf _
    refine ⟨fun a => f (p a), fun j => ?_, ?_⟩
    · simp only [hf']; exact hp j
    · simp only [ends, hf']

/-! ### Banks and their masses -/

lemma mass_eq (s : Side) (ν : Measure ℝ) [IsFiniteMeasure ν] (u : C(ℝ, ℝ)) (hu : StrictMono u)
    (r : ℝ) : mass s (scode ν) u r
      = ν.map (fun y => u (if s = .left then -y else y)) (Iic r) := by
  have hm : Measurable fun y : ℝ => u (if s = .left then -y else y) := by
    refine u.continuous.measurable.comp ?_
    split_ifs
    exacts [measurable_neg, measurable_id]
  rw [Measure.map_apply hm measurableSet_Iic]
  unfold mass scode
  dsimp only
  by_cases hs : s = .left
  · rw [if_pos hs]
    simp only [hs, if_true]
    have hset : (fun y => u (-y)) ⁻¹' Iic r
        = (⋃ q : ℚ, if r < u (-(q:ℝ)) then Iic (q:ℝ) else ∅)ᶜ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro hy q
        split_ifs with hq
        · intro hyq
          have : u (-(q:ℝ)) ≤ u (-y) := hu.monotone (neg_le_neg (show y ≤ (q:ℝ) from hyq))
          exact absurd (hq.trans_le (this.trans hy)) (lt_irrefl _)
        · exact notMem_empty _
      · intro h
        by_contra hc
        push_neg at hc
        have ho : IsOpen {x : ℝ | r < u (-x)} :=
          isOpen_lt continuous_const (u.continuous.comp continuous_neg)
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho y hc
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y < y + ε by linarith)
        have hq : r < u (-(q:ℝ)) := hb (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        have := h q
        rw [if_pos hq] at this
        exact this hq1.le
    have hdir : Directed (· ⊆ ·) fun q : ℚ => if r < u (-(q:ℝ)) then Iic (q:ℝ) else ∅ := by
      intro a b
      by_cases ha : r < u (-(a:ℝ))
      swap
      · exact ⟨b, by simp only [if_neg ha]; exact empty_subset _, Subset.rfl⟩
      by_cases hb : r < u (-(b:ℝ))
      swap
      · exact ⟨a, Subset.rfl, by simp only [if_neg hb]; exact empty_subset _⟩
      rcases le_total a b with hab | hab
      · refine ⟨b, ?_, Subset.rfl⟩
        simp only [if_pos ha, if_pos hb]
        exact Iic_subset_Iic.2 (by exact_mod_cast hab)
      · refine ⟨a, Subset.rfl, ?_⟩
        simp only [if_pos ha, if_pos hb]
        exact Iic_subset_Iic.2 (by exact_mod_cast hab)
    have hmeas : MeasurableSet (⋃ q : ℚ, if r < u (-(q:ℝ)) then Iic (q:ℝ) else ∅) := by
      refine .iUnion fun q => ?_
      split_ifs
      exacts [measurableSet_Iic, MeasurableSet.empty]
    rw [hset, measure_compl hmeas (measure_ne_top _ _), hdir.measure_iUnion]
    congr 1
    refine iSup_congr fun q => ?_
    split_ifs <;> simp
  · rw [if_neg hs]
    simp only [hs, if_false]
    have hset : (fun y => u y) ⁻¹' Iic r
        = ⋂ q : ℚ, if r < u q then Iic (q:ℝ) else univ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_iInter]
      constructor
      · intro hy q
        split_ifs with hq
        · exact (hu.lt_iff_lt.1 (hy.trans_lt hq)).le
        · exact mem_univ _
      · intro h
        by_contra hc
        push_neg at hc
        have ho : IsOpen {x : ℝ | r < u x} := isOpen_lt continuous_const u.continuous
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho y hc
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y - ε < y by linarith)
        have hq : r < u q := hb (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
        have := h q
        rw [if_pos hq] at this
        exact absurd (show y ≤ (q:ℝ) from this) (not_le.2 hq2)
    have hdir : Directed (· ⊇ ·) fun q : ℚ => if r < u q then Iic (q:ℝ) else univ := by
      intro a b
      by_cases ha : r < u a
      swap
      · exact ⟨b, by simp only [if_neg ha]; exact subset_univ _, Subset.rfl⟩
      by_cases hb : r < u b
      swap
      · exact ⟨a, Subset.rfl, by simp only [if_neg hb]; exact subset_univ _⟩
      rcases le_total a b with hab | hab
      · refine ⟨a, Subset.rfl, ?_⟩
        simp only [if_pos ha, if_pos hb]
        exact Iic_subset_Iic.2 (by exact_mod_cast hab)
      · refine ⟨b, ?_, Subset.rfl⟩
        simp only [if_pos ha, if_pos hb]
        exact Iic_subset_Iic.2 (by exact_mod_cast hab)
    have hmeas : ∀ q : ℚ, MeasurableSet (if r < u q then Iic (q:ℝ) else univ) := by
      intro q
      split_ifs
      exacts [measurableSet_Iic, MeasurableSet.univ]
    rw [show (fun y => u y) ⁻¹' Iic r = u ⁻¹' Iic r from rfl] at hset
    rw [hset, hdir.measure_iInter (fun q => (hmeas q).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine iInf_congr fun q => ?_
    split_ifs <;> rfl

end IGBlueprint.Lib.N76_4Weld
