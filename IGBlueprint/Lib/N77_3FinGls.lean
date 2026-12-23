import IGBlueprint.Lib.N77_3FinPel

/-!
# Node 77.3: words from step functions

`FS D c`: the function `c` has finitely many jumps on `D` and is continuous from the right. `exists_word'`: a word with
prescribed partial sums. `mid_word`: the word on the intermediate half-plane of the cut `h = q ∘ g`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj)
open IGBlueprint.Lib.N17_2Chart (pole_mem pt_zero_mem)
open IGBlueprint.Lib.N6_4Fin (rl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {h q g : SphereMap} {x₀ y₀ : ℝ} {D D' G : Set ℝ} {c c₁ c₂ σ : ℝ → ℝ} {w v : Word}

theorem Emb.rl_cont (hh : Emb h) : Continuous (rl h) := by
  rw [continuous_iff_continuousAt]
  intro y
  have h1 : Continuous fun y : ℝ => h (realPt y) := hh.cont.comp_continuous
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem
  have hne : h (realPt y) ≠ pole := fun e =>
    OnePoint.coe_ne_infty _ (hh.inj (realPt_mem y) pole_mem (e.trans hh.inf.symm))
  exact (Complex.continuous_re.tendsto _).comp ((N4_5.continuousAt_value hne).tendsto.comp h1.continuousAt)

/-- An embedding which is real on a half-line is increasing there. -/
theorem Emb.strict (hh : Emb h) (hr : ∀ y, y₀ ≤ y → ∃ t, h (realPt y) = realPt t) : StrictMonoOn (rl h) (Ici y₀) := by
  have h1 : ∀ {x y : ℝ}, y₀ < x → x < y → rl h x < rl h y := fun {x y} hx hxy =>
    Emb.incr hh (l := y₀) (r := y + 1) (fun t ht => hr t ht.1.le) ⟨hx, by linarith⟩ ⟨hx.trans hxy, by linarith⟩ hxy
  intro x hx y hy hxy
  rcases (show y₀ ≤ x from hx).lt_or_eq with h2 | h2
  · exact h1 h2 hxy
  subst h2
  obtain ⟨m, m1, m2⟩ := exists_between hxy
  refine lt_of_le_of_lt ?_ (h1 m1 m2)
  have h3 : Tendsto (rl h) (𝓝[>] y₀) (𝓝 (rl h y₀)) := (Emb.rl_cont hh).continuousAt.continuousWithinAt
  refine le_of_tendsto h3 ?_
  filter_upwards [Ioo_mem_nhdsGT m1] with t ht
  exact (h1 ht.1 ht.2).le

/-- The function has finitely many jumps on `D` and is continuous from the right. -/
def FS (D : Set ℝ) (c : ℝ → ℝ) : Prop :=
  ∃ P : Set ℝ, P.Finite ∧ ∀ r ∈ D, ∀ r' ∈ D, r ≤ r' → (∀ p ∈ P, p ∉ Ioc r r') → c r = c r'

theorem fs_cum (hw : w.ordered) (e : Side) : FS (Ici 0) (w.cum e) :=
  ⟨onSide w.marks e, onSide_finite (marks_finite w) e, fun r hr r' _ h1 h2 => stp_cum hw e r r' hr h1 h2⟩

theorem FS.mono (h : FS D c) (hD : D' ⊆ D) : FS D' c := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨P, h1, fun r hr r' hr' => h2 r (hD hr) r' (hD hr')⟩

theorem FS.const (a : ℝ) : FS D fun _ => a := ⟨∅, finite_empty, fun _ _ _ _ _ _ => rfl⟩

theorem FS.congr (h : FS D c) (e : ∀ r ∈ D, c₁ r = c r) : FS D c₁ := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨P, h1, fun r hr r' hr' h3 h4 => by rw [e r hr, e r' hr']; exact h2 r hr r' hr' h3 h4⟩

theorem FS.glue (y : ℝ) (h1 : FS (D ∩ Iio y) c₁) (h2 : FS (D ∩ Ici y) c₂) :
    FS D fun r => if r < y then c₁ r else c₂ r := by
  obtain ⟨P, p1, p2⟩ := h1
  obtain ⟨Q, q1, q2⟩ := h2
  refine ⟨insert y (P ∪ Q), (p1.union q1).insert y, fun r hr r' hr' h3 h4 => ?_⟩
  show (if r < y then _ else _) = if r' < y then _ else _
  by_cases h5 : r' < y
  · rw [ite_eq_left h5, ite_eq_left (h3.trans_lt h5)]
    exact p2 r ⟨hr, h3.trans_lt h5⟩ r' ⟨hr', h5⟩ h3 fun p hp => h4 p (.inr (.inl hp))
  · by_cases h6 : r < y
    · exact absurd ⟨h6, not_lt.1 h5⟩ (h4 y (.inl rfl))
    · rw [ite_eq_right h5, ite_eq_right h6]
      exact q2 r ⟨hr, not_lt.1 h6⟩ r' ⟨hr', not_lt.1 h5⟩ h3 fun p hp => h4 p (.inr (.inr hp))

theorem FS.pull (h : FS D c) (hσ : ∀ r ∈ D', σ r ∈ D) (hm : StrictMonoOn σ D')
    (ho : ∀ r ∈ D', ∀ r' ∈ D', ∀ m ∈ Ioc (σ r) (σ r'), ∃ p ∈ D', σ p = m) : FS D' fun r => c (σ r) := by
  obtain ⟨P, p1, p2⟩ := h
  refine ⟨{p ∈ D' | σ p ∈ P}, Set.Finite.of_injOn (f := σ) (t := P) (fun p hp => hp.2)
    (hm.injOn.mono fun p hp => hp.1) p1, fun r hr r' hr' h3 h4 => ?_⟩
  · refine p2 _ (hσ r hr) _ (hσ r' hr') (hm.monotoneOn hr hr' h3) fun m hm1 hm2 => ?_
    obtain ⟨p, hp, e⟩ := ho r hr r' hr' m hm2
    exact h4 p ⟨hp, by rw [e]; exact hm1⟩ ⟨(hm.lt_iff_lt hr hp).1 (by rw [e]; exact hm2.1),
      (hm.le_iff_le hp hr').1 (by rw [e]; exact hm2.2)⟩

/-- **A word with prescribed partial sums.** -/
theorem exists_word' (c : Side → ℝ → ℝ) (hc : ∀ e, FS (Ici 0) (c e)) :
    ∃ w : Word, w.ordered ∧ ∀ e r, 0 ≤ r → w.cum e r = c e r := by
  choose P p1 p2 using hc
  have hfin : (⋃ e : Side, (fun r => e.sign * r) '' P e).Finite := by
    have : Finite Side := by
      refine Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => ?_
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    exact finite_iUnion fun e => (p1 e).image _
  obtain ⟨w, w1, w2, -⟩ := exists_word hfin c fun e r r' h0 h1 h2 => p2 e r h0 r' (h0.trans h1) h1 fun p hp hp' =>
    h2 p ⟨h0.trans_lt hp'.1, mem_iUnion.2 ⟨e, p, hp, rfl⟩⟩ hp'
  exact ⟨w, w1, w2⟩

/-- The partial sums read through an increasing real map on a half-line. -/
theorem fs_real (hq : Emb q) (hr : ∀ y, y₀ ≤ y → ∃ t, q (realPt y) = realPt t) (h0 : 0 ≤ rl q y₀)
    (hv : v.ordered) (e : Side) : FS (Ici y₀) fun r => v.cum e (rl q r) := by
  have hs := Emb.strict hq hr
  refine (fs_cum hv e).pull (fun r hr' => h0.trans (hs.monotoneOn (mem_Ici.2 le_rfl) hr' hr')) hs fun r h1 r' h2 m hm => ?_
  have hle : r ≤ r' := (hs.le_iff_le h1 h2).1 (hm.1.le.trans hm.2)
  obtain ⟨p, hp, e⟩ := intermediate_value_Icc hle (Emb.rl_cont hq).continuousOn ⟨hm.1.le, hm.2⟩
  exact ⟨p, (show y₀ ≤ r from h1).trans hp.1, e⟩

/-- The reflected embedding. -/
theorem Emb.flip (hh : Emb h) (s : Side) : Emb (N6_4Fin.fl s ∘ h ∘ N6_4Fin.fl s) where
  cont := (N6_4Fin.fl_cont s).comp_continuousOn (hh.cont.comp (N6_4Fin.fl_cont s).continuousOn (N6_4Fin.fl_closed s))
  inj := (N6_4Fin.fl_inj s).comp_injOn (hh.inj.comp (N6_4Fin.fl_inj s).injOn (N6_4Fin.fl_closed s))
  inf := by simp only [Function.comp_apply, N6_4Fin.fl_pole, hh.inf]
  up := (N6_4Fin.fl_half s).comp (hh.up.comp (N6_4Fin.fl_half s))
  diff := N6_4Fin.fl_diff s hh.diff

/-- **An embedding preserves the sides.** -/
theorem Emb.pos (hh : Emb h) (h0 : h (pt 0) = pt 0) {x t : ℝ} (hx : 0 < x) (e : h (realPt x) = realPt t) : 0 < t := by
  obtain ⟨q, g, hq, hg, q0, g0, hqg, qr, gl, surj⟩ := N13_2Fin.split hh h0
  have e1 := hqg _ (realPt_mem x)
  rw [e] at e1
  obtain ⟨y, hy⟩ := Emb.real_back hq (hg.maps (realPt_mem x)) e1
  have hy0 : 0 < y := by
    rcases lt_trichotomy y 0 with h1 | h1 | h1
    · obtain ⟨z, hz, e2⟩ := surj y h1
      have := realPt_inj (hg.inj (realPt_mem z) (realPt_mem x) (e2.trans hy.symm))
      linarith
    · rw [h1, N7_3Fin.realPt_zero, ← g0] at hy
      have := hg.inj (realPt_mem x) pt_zero_mem hy
      rw [← N7_3Fin.realPt_zero] at this
      exact absurd (realPt_inj this) hx.ne'
    · exact h1
  have h2 := Emb.strict hq (y₀ := 0) fun y hy => by
    rcases hy.eq_or_lt with h2 | h2
    · exact ⟨0, by rw [← h2, N7_3Fin.realPt_zero]; exact q0⟩
    · exact qr y h2
  have h3 := h2 (mem_Ici.2 le_rfl) (mem_Ici.2 hy0.le) hy0
  rw [rl_of (y := 0) (by rw [N7_3Fin.realPt_zero]; exact q0), rl_of (y := t) (by rw [← hy, e1])] at h3
  exact h3

theorem Emb.neg (hh : Emb h) (h0 : h (pt 0) = pt 0) {x t : ℝ} (hx : x < 0) (e : h (realPt x) = realPt t) : t < 0 := by
  have h1 := Emb.pos (Emb.flip hh .right) (by simp only [Function.comp_apply, N6_4Fin.fl_zero, h0]) (x := -x) (t := -t)
    (by linarith) (by
      simp only [Function.comp_apply, N6_4Fin.fl_real, Side.sign, neg_mul, one_mul, neg_neg, e])
  linarith

/-- An embedding preserves the sides, for a sign. -/
theorem Emb.side (hh : Emb h) (h0 : h (pt 0) = pt 0) {e : Side} {r t : ℝ} (hr : 0 ≤ r)
    (he : h (realPt (e.sign * r)) = realPt t) : t = e.sign * |t| := by
  rcases hr.eq_or_lt with h1 | h1
  · rw [← h1, mul_zero, N7_3Fin.realPt_zero, h0, ← N7_3Fin.realPt_zero] at he
    rw [← realPt_inj he]; simp
  · cases e
    · have := Emb.neg hh h0 (by simp only [Side.sign]; linarith) he
      rw [abs_of_neg this]; simp [Side.sign]
    · have := Emb.pos hh h0 (by simp only [Side.sign]; linarith) he
      rw [abs_of_pos this]; simp [Side.sign]

/-- **The word on the intermediate half-plane of a cut.** -/
theorem mid_word (hw : w.ready) (hv : v.ready) {T : ℝ → ℝ} (hT : StrictMono T) (T0 : T 0 = 0) (hx₀ : 0 ≤ x₀)
    (hon : ∀ y ≤ T x₀, ∃ x ≤ x₀, T x = y) (hq : Emb q) (q0 : q (pt 0) = pt 0)
    (hr : ∀ y, T x₀ ≤ y → ∃ t, q (realPt y) = realPt t) : ∃ u : Word, u.ready ∧
      (∀ x ≤ 0, u.cum .left |T x| = w.cum .left |x|) ∧ (∀ x, 0 ≤ x → x < x₀ → u.cum .right |T x| = w.cum .right |x|) ∧
      ∀ y, T x₀ ≤ y → u.cum .right |y| = v.cum .right |rl q y| := by
  obtain ⟨w1, w2⟩ := N42_1Fin.ready_iff.1 hw
  obtain ⟨v1, v2⟩ := N42_1Fin.ready_iff.1 hv
  choose! σ s1 s2 using hon
  have hy₀ : 0 ≤ T x₀ := by rw [← T0]; exact hT.monotone hx₀
  have sT : ∀ x ≤ x₀, σ (T x) = x := fun x hx => hT.injective (s2 _ (hT.monotone hx))
  have sm : ∀ {y y' : ℝ}, y ≤ T x₀ → y' ≤ T x₀ → y < y' → σ y < σ y' := fun h1 h2 h3 => by
    rw [← hT.lt_iff_lt, s2 _ h1, s2 _ h2]; exact h3
  have sm' : ∀ {y y' : ℝ}, y ≤ T x₀ → y' ≤ T x₀ → y ≤ y' → σ y ≤ σ y' := fun h1 h2 h3 => by
    rw [← hT.le_iff_le, s2 _ h1, s2 _ h2]; exact h3
  have s0 : σ 0 = 0 := by have := sT 0 hx₀; rwa [T0] at this
  have hq0 : 0 ≤ rl q (T x₀) := by
    rcases hy₀.eq_or_lt with h1 | h1
    · rw [← h1, rl_of (y := 0) (by rw [N7_3Fin.realPt_zero]; exact q0)]
    · obtain ⟨t, ht⟩ := hr _ le_rfl
      rw [rl_of ht]; exact (Emb.pos hq q0 h1 ht).le
  have hqs := Emb.strict hq hr
  have f1 : FS (Ici 0) fun r => w.cum .left (-σ (-r)) := by
    refine (fs_cum w1 .left).pull (σ := fun r => -σ (-r)) (fun r hr' => ?_) (fun r h1 r' h2 h3 => ?_) fun r h1 r' h2 m hm => ?_
    · have : σ (-r) ≤ σ 0 := sm' (by linarith [show (0 : ℝ) ≤ r from hr']) hy₀ (by linarith [show (0 : ℝ) ≤ r from hr'])
      rw [s0] at this; exact mem_Ici.2 (by linarith)
    · have := sm (y := -r') (y' := -r) (by linarith [show (0 : ℝ) ≤ r' from h2]) (by linarith [show (0 : ℝ) ≤ r from h1])
        (by linarith)
      show -σ (-r) < -σ (-r'); linarith
    · have h3 : σ (-r) ≤ 0 := by
        rw [← s0]; exact sm' (by linarith [show (0 : ℝ) ≤ r from h1]) hy₀ (by linarith [show (0 : ℝ) ≤ r from h1])
      have hm0 : 0 < m := lt_of_le_of_lt (by linarith) hm.1
      have h4 : T (-m) ≤ 0 := by rw [← T0]; exact hT.monotone (by linarith)
      refine ⟨-T (-m), mem_Ici.2 (by linarith), ?_⟩
      show -σ (- -T (-m)) = m
      rw [neg_neg, sT _ (by linarith), neg_neg]
  have f2 : FS (Ici 0) fun r => if r < T x₀ then w.cum .right (σ r) else v.cum .right (rl q r) := by
    refine FS.glue _ ?_ ((fs_real hq hr hq0 v1 .right).mono inter_subset_right)
    refine (fs_cum w1 .right).pull (fun r h1 => ?_) (fun r h1 r' h2 h3 => sm h1.2.le h2.2.le h3) fun r h1 r' h2 m hm => ?_
    · rw [mem_Ici, ← s0]; exact sm' hy₀ h1.2.le h1.1
    · have h3 : 0 ≤ σ r := by rw [← s0]; exact sm' hy₀ h1.2.le h1.1
      have h4 : m ≤ x₀ := hm.2.trans (s1 _ h2.2.le)
      refine ⟨T m, ⟨?_, ?_⟩, sT m h4⟩
      · rw [mem_Ici, ← T0]; exact hT.monotone (h3.trans hm.1.le)
      · have : T m ≤ T (σ r') := hT.monotone hm.2
        rw [s2 _ h2.2.le] at this
        exact this.trans_lt h2.2
  obtain ⟨u, u1, u2⟩ := exists_word' (fun e => match e with
    | .left => fun r => w.cum .left (-σ (-r))
    | .right => fun r => if r < T x₀ then w.cum .right (σ r) else v.cum .right (rl q r)) (fun e => by
      cases e
      · exact f1
      · exact f2)
  have uR : ∀ r, 0 ≤ r → u.cum .right r = if r < T x₀ then w.cum .right (σ r) else v.cum .right (rl q r) :=
    fun r hr => u2 .right r hr
  have uL : ∀ r, 0 ≤ r → u.cum .left r = w.cum .left (-σ (-r)) := fun r hr => u2 .left r hr
  refine ⟨u, N42_1Fin.ready_iff.2 ⟨u1, fun s => ?_⟩, fun x hx => ?_, fun x hx hx' => ?_, fun y hy => ?_⟩
  · cases s
    · rw [uL 0 le_rfl, neg_zero, s0, neg_zero]; exact w2 _
    · rw [uR 0 le_rfl]
      split_ifs with h1
      · rw [s0]; exact w2 _
      · rw [rl_of (y := 0) (by rw [N7_3Fin.realPt_zero]; exact q0)]; exact v2 _
  · have h1 : T x ≤ 0 := by rw [← T0]; exact hT.monotone hx
    rw [abs_of_nonpos h1, uL _ (by linarith), neg_neg, sT _ (hx.trans hx₀), abs_of_nonpos hx]
  · have h1 : 0 ≤ T x := by rw [← T0]; exact hT.monotone hx
    rw [abs_of_nonneg h1, uR _ h1, ite_eq_left (hT hx'), sT _ hx'.le, abs_of_nonneg hx]
  · have h1 : 0 ≤ y := hy₀.trans hy
    rw [abs_of_nonneg h1, uR _ h1, ite_eq_right (not_lt.2 hy), abs_of_nonneg
      (hq0.trans (hqs.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy))]

end IGBlueprint.Lib.N77_3Fin.Sup
