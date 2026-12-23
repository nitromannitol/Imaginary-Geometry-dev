import IGBlueprint.Lib.N77_3FinMul

/-!
# Node 77.3: the word read before an embedding with gaps

`gap_word`: for an embedding `h` which is real off a bounded interval on each side, there is a word whose partial sums off
the intervals are those of a given word, read through `h`, and whose partial sums on the intervals are a given number.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj)
open IGBlueprint.Lib.N17_2Chart (pole_mem pt_zero_mem)
open IGBlueprint.Lib.N6_4Fin (rl fl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {h q : SphereMap} {I : Set ℝ} {v : Word}

/-- An embedding which is real on an interval is increasing there. -/
theorem Emb.strictOn (hh : Emb h) (hI : I.OrdConnected) (hr : ∀ y ∈ I, ∃ t, h (realPt y) = realPt t) :
    StrictMonoOn (rl h) I := by
  intro x hx y hy hxy
  have h1 : ∀ s ∈ Ioo x y, ∀ t ∈ Ioo x y, s < t → rl h s < rl h t := fun s hs t ht hst =>
    Emb.incr hh (fun u hu => hr u (hI.out hx hy (Ioo_subset_Icc_self hu))) hs ht hst
  obtain ⟨m, m1, m2⟩ := exists_between hxy
  obtain ⟨m', m3, m4⟩ := exists_between m2
  have c1 : rl h x ≤ rl h m := by
    refine le_of_tendsto (show Tendsto (rl h) (𝓝[>] x) (𝓝 (rl h x)) from
      (Emb.rl_cont hh).continuousAt.continuousWithinAt) ?_
    filter_upwards [Ioo_mem_nhdsGT m1] with t ht
    exact (h1 t ⟨ht.1, ht.2.trans m2⟩ m ⟨m1, m2⟩ ht.2).le
  have c2 : rl h m' ≤ rl h y := by
    refine ge_of_tendsto (show Tendsto (rl h) (𝓝[<] y) (𝓝 (rl h y)) from
      (Emb.rl_cont hh).continuousAt.continuousWithinAt) ?_
    filter_upwards [Ioo_mem_nhdsLT m4] with t ht
    exact (h1 m' ⟨m1.trans m3, m4⟩ t ⟨(m1.trans m3).trans ht.1, ht.2⟩ ht.1).le
  exact c1.trans_lt ((h1 m ⟨m1, m2⟩ m' ⟨m1.trans m3, m4⟩ m3).trans_le c2)

/-- A limit of real values is real. -/
theorem Emb.real_lim (hh : Emb h) {b : ℝ} (hr : ∃ᶠ x in 𝓝 b, ∃ t, h (realPt x) = realPt t) :
    ∃ t, h (realPt b) = realPt t := by
  have hc : Continuous fun x : ℝ => h (realPt x) := hh.cont.comp_continuous
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem
  have h1 : IsClosed (closure half \ half) := by
    rw [sdiff_eq]; exact isClosed_closure.inter N1_2.isRegion_half.1.isClosed_compl
  have h2 : h (realPt b) ∈ closure half \ half := by
    by_contra h3
    refine hr ?_
    filter_upwards [hc.continuousAt.eventually (h1.isOpen_compl.mem_nhds h3)] with x hx ⟨t, ht⟩
    exact hx (by rw [ht]; exact ⟨realPt_mem t, N7_3Fin.realPt_not_half t⟩)
  rcases N7_3Fin.closed_cases h2.1 with h3 | h3 | h3
  · exact absurd h3 h2.2
  · exact absurd (hh.inj (realPt_mem b) pole_mem (h3.trans hh.inf.symm)) (OnePoint.coe_ne_infty _)
  · exact h3

theorem fs_right (hh : Emb h) (h0 : h (pt 0) = pt 0) (hv : v.ordered) (e : Side) (hI : I.OrdConnected) (hI0 : I ⊆ Ici 0)
    (hr : ∀ r ∈ I, ∃ t, h (realPt r) = realPt t) : FS I fun r => v.cum e |rl h r| := by
  have hs := Emb.strictOn hh hI hr
  have hn : ∀ r ∈ I, 0 ≤ rl h r := fun r hr' => by
    rcases (show 0 ≤ r from hI0 hr').eq_or_lt with h1 | h1
    · rw [← h1, rl_of (y := 0) (by rw [N7_3Fin.realPt_zero]; exact h0)]
    · exact (Emb.pos hh h0 h1 (real_rl (hr r hr'))).le
  refine FS.congr ((fs_cum hv e).pull (D' := I) (σ := rl h) hn hs fun r h1 r' h2 m hm => ?_) fun r hr' => by
    rw [abs_of_nonneg (hn r hr')]
  have hle : r ≤ r' := (hs.le_iff_le h1 h2).1 (hm.1.le.trans hm.2)
  obtain ⟨p, hp, e⟩ := intermediate_value_Icc hle (Emb.rl_cont hh).continuousOn ⟨hm.1.le, hm.2⟩
  exact ⟨p, hI.out h1 h2 hp, e⟩

/-- The partial sums read through an embedding on a real interval of one side. -/
theorem fs_side (hh : Emb h) (h0 : h (pt 0) = pt 0) (hv : v.ordered) (e : Side) (hI : I.OrdConnected) (hI0 : I ⊆ Ici 0)
    (hr : ∀ r ∈ I, ∃ t, h (realPt (e.sign * r)) = realPt t) : FS I fun r => v.cum e |rl h (e.sign * r)| := by
  cases e
  · have fr : ∀ x : ℝ, fl .right (realPt x) = realPt (-x) := fun x => by rw [N6_4Fin.fl_real]; simp [Side.sign]
    have h1 := fs_right (v := v) (Emb.flip hh .right) (by simp only [Function.comp_apply, N6_4Fin.fl_zero, h0]) hv .left hI hI0
      (fun r hr' => by
        obtain ⟨t, ht⟩ := hr r hr'
        simp only [Side.sign, neg_one_mul] at ht
        exact ⟨-t, by simp only [Function.comp_apply, fr, ht]⟩)
    refine h1.congr fun r hr' => ?_
    obtain ⟨t, ht⟩ := hr r hr'
    rw [rl_of ht]
    simp only [Side.sign, neg_one_mul] at ht
    rw [rl_of (h := fl .right ∘ h ∘ fl .right) (y := -t) (by simp only [Function.comp_apply, fr, ht]), abs_neg]
  · refine (fs_right (v := v) hh h0 hv .right hI hI0 fun r hr' => ?_).congr fun r _ => ?_
    · simpa [Side.sign] using hr r hr'
    · simp only [Side.sign, one_mul]

/-- **The word read before an embedding with one gap on each side.** The gap on the side `e` is empty if `α e = β e`. -/
theorem gap_word (hh : Emb h) (h0 : h (pt 0) = pt 0) (hv : v.ready) (α β : Side → ℝ) (hα : ∀ e, 0 ≤ α e)
    (hαβ : ∀ e, 0 < α e ∨ α e = β e) (Λ : ℝ)
    (hr : ∀ (e : Side) (r : ℝ), 0 ≤ r → r ∉ Ico (α e) (β e) → ∃ t, h (realPt (e.sign * r)) = realPt t) :
    ∃ u : Word, u.ready ∧
      (∀ (e : Side) (r : ℝ), 0 ≤ r → r ∉ Ico (α e) (β e) → u.cum e r = v.cum e |rl h (e.sign * r)|) ∧
      ∀ (e : Side) (r : ℝ), r ∈ Ico (α e) (β e) → u.cum e r = Λ := by
  obtain ⟨v1, v2⟩ := N42_1Fin.ready_iff.1 hv
  obtain ⟨u, u1, u2⟩ := exists_word' (fun e r => if r < α e then v.cum e |rl h (e.sign * r)| else
      if r < β e then Λ else v.cum e |rl h (e.sign * r)|) fun e => by
    refine FS.glue _ ?_ ?_
    · refine fs_side hh h0 v1 e (ordConnected_Ici.inter ordConnected_Iio) inter_subset_left fun r hr' => ?_
      exact hr e r hr'.1 fun h => absurd h.1 (not_le.2 hr'.2)
    · refine FS.glue _ (FS.const Λ) ?_
      refine fs_side hh h0 v1 e ((ordConnected_Ici.inter ordConnected_Ici).inter ordConnected_Ici)
        (inter_subset_left.trans inter_subset_left) fun r hr' => ?_
      exact hr e r hr'.1.1 fun h => absurd h.2 (not_lt.2 hr'.2)
  have a1 : ∀ (e : Side) (r : ℝ), 0 ≤ r → r ∉ Ico (α e) (β e) → u.cum e r = v.cum e |rl h (e.sign * r)| := by
    intro e r h1 h2
    rw [u2 e r h1]
    show (if r < α e then _ else _) = _
    by_cases h3 : r < α e
    · rw [ite_eq_left h3]
    · rw [ite_eq_right h3, ite_eq_right fun h4 => h2 ⟨not_lt.1 h3, h4⟩]
  refine ⟨u, N42_1Fin.ready_iff.2 ⟨u1, fun e => ?_⟩, a1, fun e r h1 => ?_⟩
  · rw [a1 e 0 le_rfl, mul_zero, rl_of (y := 0) (by rw [N7_3Fin.realPt_zero]; exact h0), abs_zero]
    · exact v2 e
    · rintro ⟨h1, h2⟩
      rcases hαβ e with h3 | h3
      · exact absurd h1 (not_le.2 h3)
      · rw [← h3] at h2; exact absurd h1 (not_le.2 h2)
  · rw [u2 e r ((hα e).trans h1.1)]
    show (if r < α e then _ else _) = _
    rw [ite_eq_right (not_lt.2 h1.1), ite_eq_left h1.2]

/-- The word read before an inclusion with one gap. -/
theorem pull_word {F : SphereMap} {a b : ℝ} (I : N6_4Fin.Incl F a b) (hv : v.ready) : ∃ u : Word, u.ready ∧ Fit F a b u v := by
  have hF : Emb F := ⟨I.cont, I.inj, I.top, I.maps, I.diff⟩
  have hb : ∃ t, F (realPt b) = realPt t := Emb.real_lim hF (by
    refine Filter.Eventually.frequently (f := 𝓝[>] b) ?_ |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact I.real x fun h => absurd h.2 (not_le.2 hx))
  have hsign : ∀ r : ℝ, 0 ≤ r → Side.left.sign * r ∉ Icc a b := fun r hr h => by
    have := h.1; simp only [Side.sign] at this; linarith [I.apos]
  obtain ⟨u, u1, u2, -⟩ := gap_word hF I.zero hv (fun e => e.select 0 a) (fun e => e.select 0 b)
    (fun e => by cases e; exacts [le_rfl, I.apos.le]) (fun e => by cases e; exacts [.inr rfl, .inl I.apos]) 0
    (fun e r hr hn => by
      cases e
      · exact I.real _ (hsign r hr)
      · simp only [Side.sign, one_mul]
        by_cases h1 : r = b
        · rw [h1]; exact hb
        · exact I.real r fun h => hn ⟨h.1, lt_of_le_of_ne h.2 h1⟩)
  refine ⟨u, u1, fun e r hr hn => (u2 e r hr fun h => ?_).symm⟩
  cases e
  · exact absurd (lt_of_le_of_lt h.1 h.2) (lt_irrefl _)
  · exact hn (by simp only [Side.sign, one_mul]; exact ⟨h.1, h.2.le⟩)

end IGBlueprint.Lib.N77_3Fin.Sup
