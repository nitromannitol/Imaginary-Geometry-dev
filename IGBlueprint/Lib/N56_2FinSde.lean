import IGBlueprint.Lib.N56_2FinOrd
import IGBlueprint.Lib.N56_2FinDsk
import IGBlueprint.Lib.N29_13FinStr
import IGBlueprint.Lib.ArcNonconstancy

/-!
# Node 56.2: step 5, first part: the plane near the contact

`near_sheets`: the sheets at a near point are sheets at the point. `off_time`: a point not visited in a closed time interval has a neighborhood which is
not visited. `exists_flat`: straightening of the wall at the contact. `Late w sd i t`: one wall `w` of the sheet `i`, its outer side `sd` and the later
sheets. `Late.old`: the wall near the contact is traced. `Late.free`: the outer half is off the past. `Late.often`: each later visit is approached from
the outer half.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N56_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine SidePair)
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono continuousOn_lt exp_eq_deck deck_ne)
open IGBlueprint.Lib.N48_4Fin (sig_mem sig_lt)
open IGBlueprint.Lib.N46_3Fin (lin)
open IGBlueprint.Lib.N55_1Fin (Bd packed_inj deck_deck deck0 low_mono upp_anti)

variable {a c w : Passage} {X : Curve} {z : ℂ}

theorem deck_cont (n : ℤ) : Continuous (deck n) := by unfold deck; fun_prop

theorem deck_back (n : ℤ) (z : ℂ) : deck n (deck (-n) z) = z := by rw [deck_deck, neg_add_cancel, deck0]

theorem deck_back' (n : ℤ) (z : ℂ) : deck (-n) (deck n z) = z := by rw [deck_deck, add_neg_cancel, deck0]

/-- The sheets at a near point are sheets at the point. -/
theorem near_sheets (S : N48_4Fin.Str a c) (h0 : (Sh a c z).Nonempty) : ∀ᶠ v in 𝓝 z, Sh a c v ⊆ Sh a c z := by
  obtain ⟨n₀, n₁, hn⟩ := N55_1Fin.exists_sheets S z
  have hne : n₀ ≤ n₁ := by
    obtain ⟨i, hi⟩ := h0
    have := Finset.mem_Icc.1 ((hn (-i)).1 hi)
    omega
  have m0 : deck (n₀ - 1) z ∈ downSet a.pos := by
    by_contra h
    have h1 := (hn n₀).2 (Finset.mem_Icc.2 ⟨le_rfl, hne⟩)
    have := Finset.mem_Icc.1 ((hn (n₀ - 1)).1 ⟨h, upp_anti S z (by omega) h1.2⟩)
    omega
  have m1 : deck (n₁ + 1) z ∈ upSet c.pos := by
    by_contra h
    have h1 := (hn n₁).2 (Finset.mem_Icc.2 ⟨hne, le_rfl⟩)
    have := Finset.mem_Icc.1 ((hn (n₁ + 1)).1 ⟨low_mono S z (by omega) h1.1, h⟩)
    omega
  filter_upwards [(deck_cont _).continuousAt.eventually_mem (S.la.sides'.2.1.mem_nhds m0),
    (deck_cont _).continuousAt.eventually_mem (S.lc.sides'.1.mem_nhds m1)] with v h0 h1 i hi
  refine (hn (-i)).2 (Finset.mem_Icc.2 ⟨?_, ?_⟩)
  · by_contra h; exact low_mono S v (by omega) hi.1 h0
  · by_contra h; exact upp_anti S v (by omega) hi.2 h1

theorem packed_cont : Continuous packed := OnePoint.continuous_coe.comp N29_5Fin.continuous_pk

/-- **A point which is not visited in a closed time interval.** -/
theorem off_time (X : Curve) {s₁ s₂ : ℝ} (h : Icc s₁ s₂ ⊆ Icc (0:ℝ) 1) (k : ℤ) (hz : packed (deck k z) ∉ X.run '' Icc s₁ s₂) :
    ∀ᶠ v in 𝓝 z, packed (deck k v) ∉ X.run '' Icc s₁ s₂ := by
  have hK : IsClosed (X.run '' Icc s₁ s₂) := (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run X).mono h)).isClosed
  exact (packed_cont.comp (deck_cont k)).continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds hz)

/-- **Straightening of a wall at one of its points.** -/
theorem exists_flat {f : ℝ → ℂ} (hf : ProperLine f) {S S' : Set ℂ} (hS : SidePair f S S') (hz : z ∈ range f) :
    ∃ F : ℂ ≃ₜ ℂ, F z = 0 ∧ F '' range f = range (fun x : ℝ => (x : ℂ)) ∧ ∀ v, v ∈ S ↔ F v ∈ H := by
  obtain ⟨G, hG⟩ := N29_13Fin.exists_str hf hS
  have hL : ∀ v, v ∈ range f ↔ (G v).im = 0 := fun v => by
    obtain ⟨-, -, -, hcov⟩ := hS.props hf
    have h1 : v ∈ S ∪ S' ↔ v ∉ range f := by rw [hcov]; rfl
    rw [mem_union, (hG v).1, (hG v).2] at h1
    constructor
    · intro h
      by_contra h2
      exact h1.1 ((lt_or_gt_of_ne h2).symm) h
    · intro h
      by_contra h2
      rcases h1.2 h2 with h3 | h3 <;> rw [h] at h3 <;> exact lt_irrefl _ h3
  have h0 := (hL z).1 hz
  have him : ∀ v, (G v + -G z).im = (G v).im := fun v => by rw [Complex.add_im, Complex.neg_im, h0]; ring
  refine ⟨G.trans (Homeomorph.addRight (-G z)), add_neg_cancel _, ?_, fun v => ?_⟩
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(G v + -G z).re, Complex.ext rfl (((him v).trans ((hL v).1 hv)).symm)⟩
    · rintro ⟨x, rfl⟩
      have e : G (G.symm ((x : ℂ) + G z)) + -G z = x := by rw [G.apply_symm_apply]; ring
      refine ⟨G.symm ((x : ℂ) + G z), (hL _).2 ?_, e⟩
      rw [G.apply_symm_apply, Complex.add_im, h0]; simp
  · rw [(hG v).1]
    show _ ↔ 0 < (G v + -G z).im
    rw [him]

/-- **One wall and the later sheets.** -/
structure Late (a c : Passage) (X : Curve) (z : ℂ) (w : Passage) (sd : Set ℂ) (i : ℤ) (t : ℝ) (later : ℤ → Prop) : Prop where
  line : ProperLine w.pos
  side : ∃ sd', SidePair w.pos sd sd'
  mem : deck (-i) z ∈ range w.pos
  vis : BackwardsOn X w.packedLine
  sheet : i ∈ Sh a c z
  time : t ∈ Ioo (0:ℝ) 1
  old : Tm X z i < t
  out : ∀ k v, deck (-i) v ∈ sd → deck (-k) v ∈ Bd a c → later k
  inn : ∀ k v, later k → deck (-k) v ∈ upSet a.pos ∩ downSet c.pos → deck (-i) v ∈ sd
  aft : ∀ k ∈ Sh a c z, later k → t < Tm X z k
  bef : ∀ k ∈ Sh a c z, t < Tm X z k → later k

namespace Late

variable {sd : Set ℂ} {i : ℤ} {t : ℝ} {later : ℤ → Prop} (Q : Late a c X z w sd i t later) (D : Dat a c X) (O : Ord a c X z)
include Q D O

omit Q D in
theorem only {k : ℤ} (hk : k ∈ Sh a c z) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (e : X.run q = packed (deck (-k) z)) : q = Tm X z k := by
  have : q ∈ X.times (packed (deck (-k) z)) := ⟨hq, e⟩
  rw [O.one k hk] at this; exact this

omit D in
/-- **The wall near the contact is traced.** -/
theorem trc : ∀ᶠ v in 𝓝 z, v ∈ deck i '' range w.pos → v ∈ deck i '' (X.part 0 t).onLog := by
  have h1 := off_time (z := z) X (s₁ := t) (s₂ := 1) (Icc_subset_Icc_left Q.time.1.le) (-i) (by
    rintro ⟨q, hq, e⟩
    have := only O Q.sheet ⟨Q.time.1.le.trans hq.1, hq.2⟩ e
    exact absurd (this ▸ hq.1) (not_le.2 Q.old))
  filter_upwards [h1] with v hv h
  rw [deck_neg_iff] at h ⊢
  obtain ⟨q, hq, e⟩ := Q.vis.1 (N55_1Fin.line_on Q.line h)
  show packed _ ∈ (X.part 0 t).trace
  rw [N49_3Fin.trace_part X (Ioo_subset_Icc_self Q.time)]
  refine ⟨q, ⟨hq.1, not_lt.1 fun h2 => hv ⟨q, ⟨h2.le, hq.2⟩, e⟩⟩, e⟩

/-- **The outer half is off the past.** -/
theorem free : ∀ᶠ v in 𝓝 z, deck (-i) v ∈ sd → pt (Complex.exp v) ∉ Yp X '' Icc 0 t := by
  have h1 : ∀ᶠ v in 𝓝 z, ∀ k ∈ Sh a c z, later k → packed (deck (-k) v) ∉ X.run '' Icc 0 t :=
    (eventually_all_finite O.fin).2 fun k hk => by
      by_cases hl : later k
      · filter_upwards [off_time (z := z) X (s₁ := 0) (s₂ := t) (Icc_subset_Icc_right Q.time.2.le) (-k) (by
          rintro ⟨q, hq, e⟩
          have := only O hk ⟨hq.1, hq.2.trans Q.time.2.le⟩ e
          exact absurd (this ▸ hq.2) (not_le.2 (Q.aft k hk hl)))] with v hv _ using hv
      · exact Eventually.of_forall fun v h => absurd h hl
  filter_upwards [h1, near_sheets D.str ⟨i, Q.sheet⟩] with v h2 h3 hv
  rintro ⟨q, hq, e⟩
  have hq0 : 0 < q := lt_of_le_of_ne hq.1 fun h => by
    rw [← h, yp_zero D.ends] at e; exact OnePoint.coe_ne_infty _ e.symm
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hq0, hq.2.trans_lt Q.time.2⟩
  obtain ⟨u, hu⟩ := D.ends.inner q hq'
  have e : expPacked (X.run q) = _ := e
  rw [hu] at e
  obtain ⟨k, hk⟩ := exp_eq_deck (OnePoint.coe_injective ((N34_5FinPrj.expPacked_pk _).symm.trans e)).symm
  have hu' : deck (-k) v = u := by rw [hk, deck_back']
  have hb : deck (-k) v ∈ Bd a c := hu' ▸ D.band q hq' u hu
  exact h2 k (h3 hb) (Q.out k v hv hb) ⟨q, hq, by rw [hu', hu]⟩

/-- **Each later visit is approached from the outer half.** -/
theorem often {N : Set ℂ} (hN : N ∈ 𝓝 z) {s : ℝ} (hs : s ∈ Ioc t 1) (e : Yp X s = pt (Complex.exp z)) :
    s ∈ closure {q ∈ Ioc t 1 | Yp X q ∈ (pt ∘ Complex.exp) '' (deck i '' sd ∩ N)} := by
  have h0 : 0 < s := Q.time.1.trans hs.1
  have h1 : s < 1 := lt_of_le_of_ne hs.2 fun h => by
    rw [h, yp_one D.ends] at e; exact Complex.exp_ne_zero _ (OnePoint.coe_injective e).symm
  obtain ⟨k, hk, rfl⟩ : s ∈ Tm X z '' Sh a c z := by rw [O.img]; exact ⟨⟨h0.le, h1.le⟩, e⟩
  have hl := Q.bef k hk hs.1
  have hrun : ∀ q ∈ Ioo (0:ℝ) 1, X.run q = packed ((lin X).L (lt q)) := fun q hq => by rw [← run_sig D.ends, sig_lt hq]
  have hz : deck k ((lin X).L (lt (Tm X z k))) = z := by
    have h2 : Tm X z k ∈ X.times (packed (deck (-k) z)) := by rw [O.one k hk]; rfl
    rw [packed_inj ((hrun _ ⟨h0, h1⟩).symm.trans h2.2), deck_back]
  have hc : ContinuousAt (fun q => deck k ((lin X).L (lt q))) (Tm X z k) :=
    ((deck_cont k).comp D.val.2.2.2.1).continuousAt.comp (continuousOn_lt.continuousAt (Ioo_mem_nhds h0 h1))
  have hev : ∀ᶠ q in 𝓝 (Tm X z k), deck k ((lin X).L (lt q)) ∈ N ∧ q ∈ Ioo t 1 :=
    (hc.eventually_mem (by rw [hz]; exact hN)).and (Ioo_mem_nhds hs.1 h1)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨m, m1, m2⟩ := exists_between (show Tm X z k < min (Tm X z k + min δ ε) 1 from lt_min (by linarith [lt_min hδ hε]) h1)
  obtain ⟨q, hq, u, hu, hu'⟩ := D.off _ m h0.le m1 (m2.le.trans (min_le_right _ _))
  have m3 := m2.trans_le (min_le_left _ _)
  have hd : dist q (Tm X z k) < min δ ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, lt_min hδ hε]
  obtain ⟨h4, h5⟩ := h3 (hd.trans_le (min_le_left _ _))
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨Q.time.1.trans h5.1, h5.2⟩
  have hu2 : (lin X).L (lt q) = u := packed_inj ((hrun q hq').symm.trans hu)
  rw [hu2] at h4
  refine ⟨q, ⟨⟨h5.1, h5.2.le⟩, deck k u, ⟨deck_neg_iff.2 (Q.inn k _ hl (by rw [deck_back']; exact hu')), h4⟩, ?_⟩, ?_⟩
  · show pt (Complex.exp (deck k u)) = expPacked (X.run q)
    rw [hu, N29_5Fin.exp_deck]; exact (N34_5FinPrj.expPacked_pk _).symm
  · rw [dist_comm]; exact hd.trans_le (min_le_right _ _)

end Late

end IGBlueprint.Lib.N56_2Fin
