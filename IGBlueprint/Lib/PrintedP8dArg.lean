import IGBlueprint.RegularStarts
import IGBlueprint.Lib.N28_2FinRuleB
import IGBlueprint.Lib.N28_4FinGerm

/-!
# One integer for the heights of a line off the singularity

The secant arguments of a line started away from the singular point are chosen only up to a global turn.
Here: charts of the line by traversals whose offsets are correct modulo the period, any two of which match where
they share the incoming arc, force one integer for the height of the whole line (`off_align`). The local rule
passes through such height identifications (`meet_near`), also after a common shift of height (`meet_raised`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.PrintedP8d.Arg

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2Fin

variable {a b c d : Passage} {k h0 s t u v x y : ℝ} {σ τ : ℝ → ℝ}

/-! ## A whole turn, compensated by the offset -/

/-- The same traversal described `n` turns further. -/
def turn (a : Passage) (k : ℝ) (n : ℤ) : Passage :=
  ⟨a.I, a.pos, fun p q => a.arg p q - n * fullTurn, a.offset + n * period k⟩

theorem turn_turn (a : Passage) (k : ℝ) (n : ℤ) : turn (turn a k n) k (-n) = a := by
  obtain ⟨I, pos, arg, off⟩ := a
  simp only [turn, Passage.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · funext p q; push_cast; ring
  · push_cast; ring

theorem hgt_turn (a : Passage) (k : ℝ) (n : ℤ) (p q : ℝ) : hgt (turn a k n) k p q = hgt a k p q := by
  simp only [hgt, turn, period, fullTurn]; ring

theorem argOf_turn {x : ℝ} {z : ℂ} (h : ArgOf x z) (n : ℤ) : ArgOf (x + n * fullTurn) z := by
  refine ⟨h.1, ?_⟩
  have e : cis (x + n * fullTurn) = cis x := by
    unfold cis fullTurn
    rw [← Complex.exp_periodic.int_mul n ((x : ℂ) * Complex.I)]
    congr 1
    push_cast
    ring
  rw [e]; exact h.2

theorem localArc_turn (h : a.localArc s) (k : ℝ) (n : ℤ) : (turn a k n).localArc s := by
  obtain ⟨d, hd, hI, hc, hi, ha, hA⟩ := h
  refine ⟨d, hd, hI, hc, hi, ha.sub continuousOn_const, fun p hp => ?_⟩
  have := argOf_turn (hA p hp) (-n)
  have e : a.arg p.1 p.2 + ((-n : ℤ) : ℝ) * fullTurn = a.arg p.1 p.2 - n * fullTurn := by
    push_cast; ring
  rw [e] at this
  exact this

theorem isPath_turn (h : IsPath a) (k : ℝ) (n : ℤ) : IsPath (turn a k n) :=
  ⟨h.ord, fun s hs => localArc_turn (h.arc s hs) k n⟩

theorem agrees_turn (h : a.agreesOn b k s u t v) (m n : ℤ) :
    (turn a k m).agreesOn (turn b k n) k s u t v := by
  refine ⟨h.1, fun x hx y hy hp => (h.2 x hx y hy hp).mono fun z hz => ?_⟩
  intro p q h1 h2 h3 h4 h5 h6 h7 h8
  change hgt (turn a k m) k p.1 q.1 = hgt (turn b k n) k p.2 q.2
  rw [hgt_turn, hgt_turn]
  exact hz h1 h2 h3 h4 h5 h6 h7 h8

theorem out_turn (h : a.matchedOut b k s t) (m n : ℤ) : (turn a k m).matchedOut (turn b k n) k s t := by
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h
  exact ⟨u, hu, v, hv, h1, h2, agrees_turn h3 m n⟩

theorem in_turn (h : a.matchedIn b k s t) (m n : ℤ) : (turn a k m).matchedIn (turn b k n) k s t := by
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h
  exact ⟨u, hu, v, hv, h1, h2, agrees_turn h3 m n⟩

theorem paired_turn (h : a.pairedAt b s t) (m n : ℤ) : (turn a k m).pairedAt (turn b k n) s t :=
  ⟨localArc_turn h.1 k m, localArc_turn h.2.1 k n, h.2.2⟩

theorem crosses_turn {e : Side} (h : a.crossesAt b s t e) (m n : ℤ) :
    (turn a k m).crossesAt (turn b k n) s t e := by
  obtain ⟨h1, f, h2, h3⟩ := h
  exact ⟨paired_turn h1 m n, f, h2, h3⟩

theorem onSide_turn {e : Side} (h : a.onSide b s t e) (m n : ℤ) :
    (turn a k m).onSide (turn b k n) s t e := by
  obtain ⟨h1, f, h2, h3⟩ := h
  exact ⟨paired_turn h1 m n, f, h2, h3⟩

theorem raises_turn {D : ℝ} (h : a.raises b k D) (m n : ℤ) : (turn a k m).raises (turn b k n) k D := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j + m - n, ?_⟩
  simp only [turn]; rw [hj]; push_cast; ring

theorem signed_turn {e : Side} {D : ℝ} (h : a.signed b k s t e D) (m n : ℤ) :
    (turn a k m).signed (turn b k n) k s t e D := by
  obtain ⟨h1, f, h2, h3, p, q, ⟨h4, h5⟩, h6⟩ := h
  refine ⟨paired_turn h1 m n, f, h2, h3, p - m, q - n, ⟨?_, ?_⟩, ?_⟩
  · refine h4.mono fun w hw => ?_
    simp only [Flattening.angle, turn] at hw ⊢
    push_cast
    linear_combination hw
  · refine h5.mono fun w hw => ?_
    simp only [Flattening.angle, turn] at hw ⊢
    push_cast
    linear_combination hw
  · simp only [turn]; rw [h6]; push_cast; ring

theorem rule_turn (h : a.rule b k s t) (m n : ℤ) : (turn a k m).rule (turn b k n) k s t := by
  have ea : turn (turn a k m) k (-m) = a := turn_turn a k m
  have eb : turn (turn b k n) k (-n) = b := turn_turn b k n
  obtain ⟨⟨e, D, h1⟩, h2, h3⟩ := h
  refine ⟨⟨e, D, signed_turn h1 m n⟩, fun e D h4 => ?_, fun e h4 => ?_⟩
  · have h4' := signed_turn h4 (-m) (-n)
    rw [ea, eb] at h4'
    obtain ⟨h5, h6, h7, h8, h9⟩ := h2 e D h4'
    refine ⟨h5, raises_turn h6 m n, h7.trans ⟨fun q => crosses_turn q m n, fun q => ?_⟩,
      h8.trans ⟨fun q => out_turn q m n, fun q => ?_⟩, h9.trans ⟨fun q => ?_, fun q => ?_⟩⟩
    · have := crosses_turn (k := k) q (-m) (-n)
      rwa [ea, eb] at this
    · have := out_turn q (-m) (-n)
      rwa [ea, eb] at this
    · exact ⟨onSide_turn q.1 m n, q.2⟩
    · have := onSide_turn (k := k) q.1 (-m) (-n)
      rw [ea, eb] at this
      exact ⟨this, q.2⟩
  · have h4' := crosses_turn (k := k) h4 (-m) (-n)
    rw [ea, eb] at h4'
    obtain ⟨D, h5, h6⟩ := h3 e h4'
    exact ⟨D, signed_turn h5 m n, h6⟩

/-! ## Traversals which agree near two visits, heights included -/

/-- `a` near `s` is `b` near `u`: an order preserving change of time keeping positions and heights. -/
def Near (a b : Passage) (k s u : ℝ) : Prop :=
  ∃ x y : ℝ, ∃ σ : ℝ → ℝ, x < s ∧ s < y ∧ σ s = u ∧ Track a b k x y σ

theorem near_refl (h : IsPath a) (hs : s ∈ a.I) (k : ℝ) : Near a a k s s := by
  obtain ⟨d, hd, -⟩ := h.arc s hs
  exact ⟨s - d, s + d, id, by linarith, by linarith, rfl, continuousOn_id, strictMono_id.strictMonoOn _,
    fun _ _ => rfl, fun _ _ => Eventually.of_forall fun _ _ _ _ => rfl⟩

/-- Near visits are twins after whole turns of one side. -/
theorem twin_of_near (hk : chi k ≠ 0) (pa : IsPath a) (pb : IsPath b) (hs : s ∈ a.I) (hu : u ∈ b.I)
    (h : Near a b k s u) : ∃ n : ℤ, Twin a (turn b k n) s u := by
  obtain ⟨x, y, σ, hxs, hsy, rfl, hT⟩ := h
  have hsc : s ∈ Icc x y := ⟨hxs.le, hsy.le⟩
  have hcσ : ContinuousAt σ s := hT.cont.continuousAt (Icc_mem_nhds hxs hsy)
  obtain ⟨d, hd, hdI, -, -, haA⟩ := pa.arc s hs
  obtain ⟨d', hd', -, -, -, hbA⟩ := pb.arc _ hu
  have hev : ∀ᶠ r in 𝓝 s, r ∈ Ioo x y ∧ r ∈ Ioo (s - d) (s + d) ∧
      σ r ∈ Ioo (σ s - d') (σ s + d') := by
    refine (Filter.Eventually.and (Ioo_mem_nhds hxs hsy) (Filter.Eventually.and
      (Ioo_mem_nhds (by linarith) (by linarith)) ?_))
    exact hcσ.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨l, m, ⟨hls, hsm⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  have hev2 : ∀ᶠ z in 𝓝 (s, s), z.1 ∈ Ioo l m ∧ z.2 ∈ Ioo l m :=
    prod_mem_nhds (Ioo_mem_nhds hls hsm) (Ioo_mem_nhds hls hsm)
  have hfr : ∃ᶠ z in 𝓝 (s, s), z.1 < z.2 := by
    have h2 : Tendsto (fun r : ℝ => (s, r)) (𝓝[>] s) (𝓝 (s, s)) :=
      (Continuous.prodMk_right s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h2.frequently (Eventually.frequently (self_mem_nhdsWithin : Ioi s ∈ 𝓝[>] s))
  obtain ⟨z, hz, hz1, hz2⟩ := (hfr.and_eventually ((hT.hgt s hsc).and hev2)).exists
  have m1 := hsub hz2.1
  have m2 := hsub hz2.2
  have hh := hz1 ⟨m1.1.1.le, m1.1.2.le⟩ ⟨m2.1.1.le, m2.1.2.le⟩ hz
  have e1 := haA.2 (z.1, z.2) ⟨⟨m1.2.1.1.le, m1.2.1.2.le⟩, ⟨m2.2.1.1.le, m2.2.1.2.le⟩, hz⟩
  have e2 := hbA.2 (σ z.1, σ z.2) ⟨⟨m1.2.2.1.le, m1.2.2.2.le⟩, ⟨m2.2.2.1.le, m2.2.2.2.le⟩,
    hT.mono ⟨m1.1.1.le, m1.1.2.le⟩ ⟨m2.1.1.le, m2.1.2.le⟩ hz⟩
  rw [hT.pos _ ⟨m1.1.1.le, m1.1.2.le⟩, hT.pos _ ⟨m2.1.1.le, m2.1.2.le⟩] at e2
  obtain ⟨n, hn⟩ := IGBlueprint.Lib.N27_3Fin.argOf_diff e1 e2
  have ho : a.offset = (turn b k (-n)).offset := by
    have : b.offset = a.offset + n * period k := by
      unfold hgt at hh
      have e3 : b.arg (σ z.1) (σ z.2) = a.arg z.1 z.2 - n * fullTurn := by linarith
      rw [e3] at hh
      unfold period fullTurn at *
      linear_combination -hh
    simp only [turn]; rw [this]; push_cast; ring
  refine ⟨-n, ?_⟩
  -- shrink to an interval inside both time intervals
  have hbI : ∀ᶠ r in 𝓝 s, r ∈ a.I ∧ σ r ∈ b.I ∧ r ∈ Ioo x y := by
    have h1 : b.I ∈ 𝓝 (σ s) := nhds_I (pb.arc _ hu)
    exact Filter.Eventually.and (nhds_I (pa.arc s hs)) (Filter.Eventually.and (hcσ.eventually h1)
      (Ioo_mem_nhds hxs hsy))
  obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hbI
  have hin : ∀ r ∈ Icc (s - e / 2) (s + e / 2), r ∈ a.I ∧ σ r ∈ b.I ∧ r ∈ Ioo x y := fun r hr =>
    heb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hl := (hin (s - e / 2) ⟨le_rfl, by linarith⟩).2.2
  have hr := (hin (s + e / 2) ⟨by linarith, le_rfl⟩).2.2
  have hT' : Track a (turn b k (-n)) k (s - e / 2) (s + e / 2) σ := by
    have hm := hT.mono' (s' := s - e / 2) (u' := s + e / 2) hl.1.le hr.2.le
    exact ⟨hm.cont, hm.mono, hm.pos, fun w hw => (hm.hgt w hw).mono fun z hz h1 h2 h3 => by
      rw [hgt_turn]; exact hz h1 h2 h3⟩
  exact Twin.ofInterior hk hT' ho ⟨by linarith, by linarith⟩ pa (isPath_turn pb k (-n))
    (fun r hr => (hin r hr).1) (fun r hr => (hin r hr).2.1)

/-! ## The two clauses of the meeting rule -/

/-- What the statements ask at a contact: a common incoming arc is matched on both sides, and otherwise
the rule holds. -/
def Meet (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧ (¬ a.sameIn b s t → a.rule b k s t)

theorem meet_of_localRule {T : GatePair → Set HField} {O : Window} {f : Fld O}
    (h : LocalRule k T f a b s t) : Meet k a b s t := ⟨h.1, fun q => (h.2.1 q).2⟩

theorem meet_turn (h : Meet k a c s t) (m n : ℤ) : Meet k (turn a k m) (turn c k n) s t :=
  ⟨fun q => ⟨in_turn (h.1 q).1 m n, out_turn (h.1 q).2 m n⟩, fun q => rule_turn (h.2 q) m n⟩

/-- Both traversals moved to heights higher by `e`. -/
def raised (a : Passage) (e : ℝ) : Passage := { a with offset := a.offset + e }

theorem hgt_raised (a : Passage) (k e p q : ℝ) : hgt (raised a e) k p q = hgt a k p q + e := by
  simp only [hgt, raised]; ring

theorem agrees_raised {e : ℝ} (h : a.agreesOn b k s u t v) :
    (raised a e).agreesOn (raised b e) k s u t v := by
  refine ⟨h.1, fun x hx y hy hp => (h.2 x hx y hy hp).mono fun z hz => ?_⟩
  intro p q h1 h2 h3 h4 h5 h6 h7 h8
  change hgt (raised a e) k p.1 q.1 = hgt (raised b e) k p.2 q.2
  rw [hgt_raised, hgt_raised]
  exact congrArg (· + e) (hz h1 h2 h3 h4 h5 h6 h7 h8)

theorem out_raised {e : ℝ} (h : a.matchedOut b k s t) : (raised a e).matchedOut (raised b e) k s t := by
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h
  exact ⟨u, hu, v, hv, h1, h2, agrees_raised h3⟩

theorem in_raised {e : ℝ} (h : a.matchedIn b k s t) : (raised a e).matchedIn (raised b e) k s t := by
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h
  exact ⟨u, hu, v, hv, h1, h2, agrees_raised h3⟩

theorem signed_raised {side : Side} {D e : ℝ} (h : a.signed b k s t side D) :
    (raised a e).signed (raised b e) k s t side D := by
  obtain ⟨h1, f, h2, h3, m, n, h4, h5⟩ := h
  refine ⟨h1, f, h2, h3, m, n, h4, ?_⟩
  simp only [raised]; rw [h5]; ring

theorem rule_raised (h : a.rule b k s t) (e : ℝ) : (raised a e).rule (raised b e) k s t := by
  have back : ∀ a : Passage, raised (raised a e) (-e) = a := fun a => by
    obtain ⟨I, pos, arg, off⟩ := a
    simp only [raised, add_neg_cancel_right]
  obtain ⟨⟨side, D, h1⟩, h2, h3⟩ := h
  refine ⟨⟨side, D, signed_raised h1⟩, fun side D h4 => ?_, fun side h4 => ?_⟩
  · have h4' := signed_raised (e := -e) h4
    rw [back, back] at h4'
    obtain ⟨h5, ⟨j, h6⟩, h7, h8, h9⟩ := h2 side D h4'
    refine ⟨h5, ⟨j, ?_⟩, h7, h8.trans ⟨out_raised, fun q => ?_⟩, h9⟩
    · simp only [raised]; rw [h6]; ring
    · have := out_raised (e := -e) q
      rwa [back, back] at this
  · obtain ⟨D, h5, h6⟩ := h3 side h4
    exact ⟨D, signed_raised h5, h6⟩

theorem meet_raised (h : Meet k a b s t) (e : ℝ) : Meet k (raised a e) (raised b e) s t :=
  ⟨fun q => ⟨in_raised (h.1 q).1, out_raised (h.1 q).2⟩, fun q => rule_raised (h.2 q) e⟩

theorem near_raised (h : Near a b k s u) (e : ℝ) : Near (raised a e) (raised b e) k s u := by
  obtain ⟨x, y, σ, h1, h2, h3, h4⟩ := h
  refine ⟨x, y, σ, h1, h2, h3, h4.cont, h4.mono, h4.pos, fun w hw => (h4.hgt w hw).mono
    fun z hz z1 z2 z3 => ?_⟩
  rw [hgt_raised, hgt_raised, hz z1 z2 z3]

/-- **The two clauses pass through height identifications of both traversals.** -/
theorem meet_near (hk : chi k ≠ 0) (pa : IsPath a) (pb : IsPath b) (pc : IsPath c) (pd : IsPath d)
    (hu : u ∈ a.I) (hs : s ∈ b.I) (hv : v ∈ c.I) (ht : t ∈ d.I)
    (h : Near b a k s u) (h' : Near d c k t v) (hr : Meet k a c u v) : Meet k b d s t := by
  obtain ⟨m, hm⟩ := twin_of_near hk pb pa hs hu h
  obtain ⟨n, hn⟩ := twin_of_near hk pd pc ht hv h'
  have hr' := meet_turn hr m n
  refine ⟨fun q => ?_, fun q => ?_⟩
  · obtain ⟨h1, h2⟩ := hr'.1 (sameIn_tr hm hn q)
    exact ⟨in_tr hm.symm hn.symm h1, out_tr hm.symm hn.symm h2⟩
  · exact rule_tr hm.symm hn.symm (hr'.2 fun w => q (sameIn_tr hm.symm hn.symm w))

/-- A traversal is matched with itself, on the incoming side. -/
theorem in_self (pa : IsPath a) (hs : s ∈ a.I) (k : ℝ) : a.matchedIn a k s s := by
  obtain ⟨d, hd, -⟩ := pa.arc s hs
  exact (matchedIn_iff pa pa hs hs).2 ⟨s - d, by linarith, id, rfl, continuousOn_id,
    strictMono_id.strictMonoOn _, fun _ _ => rfl,
    fun _ _ => Eventually.of_forall fun _ _ _ _ => rfl⟩

/-! ## One integer along the whole line -/

/-- A chart of the line `F` on the time window `(x, y)` by a traversal `c`, with the offset of the
chart correct modulo the period. -/
structure Chart (F : Passage) (k h0 : ℝ) (c : Passage) (x y : ℝ) (σ : ℝ → ℝ) : Prop where
  start : 0 ≤ x
  path : IsPath c
  cont : ContinuousOn σ (Ioo x y)
  mono : StrictMonoOn σ (Ioo x y)
  maps : MapsTo σ (Ioo x y) c.I
  pos : ∀ r ∈ Ioo x y, c.pos (σ r) = F.pos r
  whole : ∃ m : ℤ, c.offset = h0 + m * period k

/-- A germ of positions between the line and a traversal with a correct offset is a chart. -/
theorem chart_of_germ {F c : Passage} {t t' : ℝ} (ht : 0 < t) (pc : IsPath c) (ht' : t' ∈ c.I)
    (hg : IGBlueprint.Lib.N28_4Fin.Germ F.pos c.pos t t') {m : ℤ} (ho : c.offset = h0 + m * period k) :
    ∃ x y : ℝ, ∃ σ : ℝ → ℝ, Chart F k h0 c x y σ ∧ t ∈ Ioo x y ∧ σ t = t' := by
  obtain ⟨e, he, σ, rfl, hc, hm, hp⟩ := hg
  have hsc : t ∈ Icc (t - e) (t + e) := ⟨by linarith, by linarith⟩
  have hcσ : ContinuousAt σ t := hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hev : ∀ᶠ r in 𝓝 t, r ∈ Ioo (t - e) (t + e) ∧ σ r ∈ c.I ∧ 0 < r :=
    Filter.Eventually.and (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.and (hcσ.eventually (nhds_I (pc.arc _ ht'))) (Ioi_mem_nhds ht))
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hin : ∀ r ∈ Ioo (t - min (d / 2) (t / 2)) (t + min (d / 2) (t / 2)),
      r ∈ Ioo (t - e) (t + e) ∧ σ r ∈ c.I ∧ 0 < r := fun r hr => by
    have := min_le_left (d / 2) (t / 2)
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have h0m : 0 < min (d / 2) (t / 2) := lt_min (half_pos hd) (half_pos ht)
  have hsub : Ioo (t - min (d / 2) (t / 2)) (t + min (d / 2) (t / 2)) ⊆ Icc (t - e) (t + e) :=
    fun r hr => Ioo_subset_Icc_self (hin r hr).1
  refine ⟨t - min (d / 2) (t / 2), t + min (d / 2) (t / 2), σ,
    ⟨?_, pc, hc.mono hsub, hm.mono hsub, fun r hr => (hin r hr).2.1, fun r hr => hp r (hsub hr),
      m, ho⟩, ⟨by linarith, by linarith⟩, rfl⟩
  have := min_le_right (d / 2) (t / 2)
  linarith

/-- The height of the chart on a secant of the line. -/
def ch (c : Passage) (k : ℝ) (σ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := hgt c k (σ z.1) (σ z.2)

/-- A window on which the chart height is a continuous lift for the line. -/
structure Good (F : Passage) (k h0 : ℝ) (c : Passage) (σ : ℝ → ℝ) (x y : ℝ) : Prop where
  cont : ContinuousOn (ch c k σ) (secantDomain (Ioo x y))
  arg : ∀ z ∈ secantDomain (Ioo x y), ArgOf ((ch c k σ z - h0) / chi k) (F.pos z.2 - F.pos z.1)

variable {F : Passage} {c' : Passage} {x' y' : ℝ} {σ' : ℝ → ℝ}

theorem Good.mono {l m : ℝ} (h : Good F k h0 c σ x y) (hl : x ≤ l) (hm : m ≤ y) :
    Good F k h0 c σ l m := by
  have hs : secantDomain (Ioo l m) ⊆ secantDomain (Ioo x y) := fun z hz =>
    ⟨⟨hl.trans_lt hz.1.1, hz.1.2.trans_le hm⟩, ⟨hl.trans_lt hz.2.1.1, hz.2.1.2.trans_le hm⟩, hz.2.2⟩
  exact ⟨h.cont.mono hs, fun z hz => h.arg z (hs hz)⟩

theorem lift_eq (hk : chi k ≠ 0) (h : Chart F k h0 c x y σ) (p q : ℝ) {m : ℤ}
    (hm : c.offset = h0 + m * period k) :
    (ch c k σ (p, q) - h0) / chi k = c.arg (σ p) (σ q) + m * fullTurn := by
  rw [div_eq_iff hk]
  simp only [ch, hgt, hm, period, fullTurn]
  ring

/-- Every time of a chart has a good window inside it. -/
theorem good_window (hk : chi k ≠ 0) (h : Chart F k h0 c x y σ) {r : ℝ} (hr : r ∈ Ioo x y) :
    ∃ l m : ℝ, x ≤ l ∧ m ≤ y ∧ r ∈ Ioo l m ∧ Good F k h0 c σ l m ∧ InjOn F.pos (Ioo l m) ∧
      ContinuousOn F.pos (Ioo l m) := by
  obtain ⟨d, hd, -, hcp, hinj, hA⟩ := h.path.arc _ (h.maps hr)
  have hcσ : ContinuousAt σ r := h.cont.continuousAt (Ioo_mem_nhds hr.1 hr.2)
  have hev : ∀ᶠ q in 𝓝 r, q ∈ Ioo x y ∧ σ q ∈ Ioo (σ r - d) (σ r + d) :=
    Filter.Eventually.and (Ioo_mem_nhds hr.1 hr.2)
      (hcσ.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨l, m, hrm, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  have hsub' : Ioo (max l x) (min m y) ⊆ Ioo l m :=
    Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hxy : Ioo (max l x) (min m y) ⊆ Ioo x y :=
    Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hI : ∀ q ∈ Ioo (max l x) (min m y), σ q ∈ Icc (σ r - d) (σ r + d) := fun q hq =>
    Ioo_subset_Icc_self (hsub (hsub' hq)).2
  have hsec : MapsTo (fun z : ℝ × ℝ => (σ z.1, σ z.2)) (secantDomain (Ioo (max l x) (min m y)))
      (secantDomain (Icc (σ r - d) (σ r + d))) := fun z hz =>
    ⟨hI _ hz.1, hI _ hz.2.1, h.mono (hxy hz.1) (hxy hz.2.1) hz.2.2⟩
  obtain ⟨n, hn⟩ := h.whole
  have hσc : ContinuousOn σ (Ioo (max l x) (min m y)) := h.cont.mono hxy
  have hpair : ContinuousOn (fun z : ℝ × ℝ => (σ z.1, σ z.2))
      (secantDomain (Ioo (max l x) (min m y))) :=
    (hσc.comp continuousOn_fst fun z hz => hz.1).prodMk
      (hσc.comp continuousOn_snd fun z hz => hz.2.1)
  refine ⟨max l x, min m y, le_max_right _ _, min_le_right _ _,
    ⟨max_lt hrm.1 hr.1, lt_min hrm.2 hr.2⟩, ⟨?_, fun z hz => ?_⟩, ?_, ?_⟩
  · exact continuousOn_const.add (continuousOn_const.mul (hA.1.comp hpair hsec))
  · rw [show z = (z.1, z.2) from rfl, lift_eq hk h z.1 z.2 hn]
    have := argOf_turn (hA.2 _ (hsec hz)) n
    rwa [h.pos _ (hxy hz.2.1), h.pos _ (hxy hz.1)] at this
  · intro p hp q hq hpq
    rw [← h.pos p (hxy hp), ← h.pos q (hxy hq)] at hpq
    exact h.mono.injOn (hxy hp) (hxy hq) (hinj (hI p hp) (hI q hq) hpq)
  · exact ((hcp.comp hσc hI).congr fun q hq => (h.pos q (hxy hq)).symm)

/-- The line runs into the chart: a common incoming germ of positions. -/
theorem co_chart (h : Chart F k h0 c x y σ) {r : ℝ} (hr : r ∈ Ioo x y) :
    Co (neg F.pos) (neg c.pos) (-r) (-(σ r)) := by
  have hm : MapsTo (fun q : ℝ => -q) (Icc (-r) (-r + (r - x) / 2)) (Ioo x y) := fun q hq =>
    ⟨by linarith [hq.2, hr.1], by linarith [hq.1, hr.2]⟩
  refine ⟨-r + (r - x) / 2, by linarith [hr.1], fun q => -σ (-q), by simp,
    (h.cont.comp continuousOn_neg hm).neg,
    fun p hp q hq hpq => neg_lt_neg (h.mono (hm hq) (hm hp) (neg_lt_neg hpq)), fun q hq => ?_⟩
  simp only [neg, neg_neg]
  exact h.pos _ (hm hq)

/-- At a time covered by two charts which match where they share the incoming arc, their heights
agree on a whole neighbourhood of the diagonal. -/
theorem agree_at (h : Chart F k h0 c x y σ) (h' : Chart F k h0 c' x' y' σ')
    (hag : ∀ r, r ∈ Ioo x y → r ∈ Ioo x' y' → c.sameIn c' (σ r) (σ' r) →
      c.matchedIn c' k (σ r) (σ' r))
    (hk : chi k ≠ 0) {r : ℝ} (hr : r ∈ Ioo x y) (hr' : r ∈ Ioo x' y') :
    ∀ᶠ z in 𝓝 (r, r), z.1 < z.2 → ch c k σ z = ch c' k σ' z := by
  have hsame : c.sameIn c' (σ r) (σ' r) :=
    (sameIn_iff h.path h'.path (h.maps hr) (h'.maps hr')).2
      ((co_chart h hr).symm.trans (co_chart h' hr'))
  obtain ⟨u, hu, τ, hτ, hT⟩ :=
    (matchedIn_iff h.path h'.path (h.maps hr) (h'.maps hr')).1 (hag r hr hr' hsame)
  -- the change of time of the match is `σ' ∘ σ⁻¹` just before `r`
  obtain ⟨d, hd, -, -, hinj, -⟩ := h'.path.arc _ (h'.maps hr')
  have hcσ : ContinuousAt σ r := h.cont.continuousAt (Ioo_mem_nhds hr.1 hr.2)
  have hcσ' : ContinuousAt σ' r := h'.cont.continuousAt (Ioo_mem_nhds hr'.1 hr'.2)
  have hτc : ContinuousWithinAt τ (Icc u (σ r)) (σ r) := hT.cont _ ⟨hu.le, le_rfl⟩
  have hev : ∀ᶠ p in 𝓝[<] r, p ∈ Ioo x y ∧ p ∈ Ioo x' y' ∧ σ p ∈ Ioo u (σ r) ∧
      τ (σ p) = σ' p := by
    have hIoo : ∀ᶠ p in 𝓝[<] r, p ∈ Ioo x y ∧ p ∈ Ioo x' y' := nhdsWithin_le_nhds
      (Filter.Eventually.and (Ioo_mem_nhds hr.1 hr.2) (Ioo_mem_nhds hr'.1 hr'.2))
    have hlt : ∀ᶠ p in 𝓝[<] r, σ p < σ r := by
      filter_upwards [self_mem_nhdsWithin, hIoo] with p hp hp' using h.mono hp'.1 hr hp
    have hgu : ∀ᶠ p in 𝓝[<] r, u < σ p :=
      (hcσ.eventually (Ioi_mem_nhds hu)).filter_mono nhdsWithin_le_nhds
    have hin : ∀ᶠ p in 𝓝[<] r, σ p ∈ Ioo u (σ r) := by
      filter_upwards [hlt, hgu] with p h1 h2 using ⟨h2, h1⟩
    have ht1 : Tendsto σ (𝓝[<] r) (𝓝[Icc u (σ r)] (σ r)) :=
      tendsto_nhdsWithin_iff.2 ⟨hcσ.tendsto.mono_left nhdsWithin_le_nhds,
        hin.mono fun p hp => Ioo_subset_Icc_self hp⟩
    have ht2 : Tendsto (fun p => τ (σ p)) (𝓝[<] r) (𝓝 (σ' r)) := by
      rw [← hτ]; exact hτc.tendsto.comp ht1
    have hw1 : ∀ᶠ p in 𝓝[<] r, τ (σ p) ∈ Icc (σ' r - d) (σ' r + d) :=
      ht2.eventually (Icc_mem_nhds (by linarith) (by linarith))
    have hw2 : ∀ᶠ p in 𝓝[<] r, σ' p ∈ Icc (σ' r - d) (σ' r + d) :=
      (hcσ'.eventually (Icc_mem_nhds (by linarith) (by linarith))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hIoo, hin, hw1, hw2] with p h1 h2 h3 h4
    refine ⟨h1.1, h1.2, h2, hinj h3 h4 ?_⟩
    rw [hT.pos _ (Ioo_subset_Icc_self h2), h.pos _ h1.1, h'.pos _ h1.2]
  -- the two heights differ by a constant near `(r, r)`, and they agree just before `r`
  obtain ⟨l, m, -, -, hrm, hG, -, -⟩ := good_window hk h hr
  obtain ⟨l', m', -, -, hrm', hG', -, -⟩ := good_window hk h' hr'
  set J := Ioo (max l l') (min m m') with hJ
  have hrJ : r ∈ J := ⟨max_lt hrm.1 hrm'.1, lt_min hrm.2 hrm'.2⟩
  have hGJ : Good F k h0 c σ (max l l') (min m m') := hG.mono (le_max_left _ _) (min_le_left _ _)
  have hGJ' : Good F k h0 c' σ' (max l l') (min m m') := hG'.mono (le_max_right _ _) (min_le_right _ _)
  have hconst : ∀ z ∈ secantDomain J, ∀ w ∈ secantDomain J,
      (ch c k σ z - h0) / chi k - (ch c' k σ' z - h0) / chi k =
        (ch c k σ w - h0) / chi k - (ch c' k σ' w - h0) / chi k := fun z hz w hw =>
    IGBlueprint.Lib.N29_1.connected_turn_constant (convex_secant (convex_Ioo _ _)).isPreconnected
      (((hGJ.cont.sub continuousOn_const).div_const _).sub
        ((hGJ'.cont.sub continuousOn_const).div_const _))
      (fun q hq => IGBlueprint.Lib.N27_3Fin.argOf_diff (hGJ.arg q hq) (hGJ'.arg q hq)) hz hw
  -- one secant just before `r` where the heights agree
  have hone : ∃ w ∈ secantDomain J, ch c k σ w = ch c' k σ' w := by
    have hJl : ∀ᶠ p in 𝓝[<] r, p ∈ J := nhdsWithin_le_nhds (Ioo_mem_nhds hrJ.1 hrJ.2)
    obtain ⟨l0, hl0, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hev.and hJl)
    have hl0r : l0 < r := hl0
    set p0 := (l0 + r) / 2 with hp0
    have hp0m : p0 ∈ Ioo l0 r := ⟨by rw [hp0]; linarith, by rw [hp0]; linarith⟩
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hsub hp0m
    have h6 := hT.hgt (σ p0) (Ioo_subset_Icc_self h3)
    have hc0 : ContinuousAt σ p0 := h.cont.continuousAt (Ioo_mem_nhds h1.1 h1.2)
    have hmap : Tendsto (fun z : ℝ × ℝ => (σ z.1, σ z.2)) (𝓝 (p0, p0)) (𝓝 (σ p0, σ p0)) := by
      have h7 : ContinuousAt (fun z : ℝ × ℝ => (σ z.1, σ z.2)) (p0, p0) :=
        (hc0.comp_of_eq continuousAt_fst rfl).prodMk (hc0.comp_of_eq continuousAt_snd rfl)
      exact h7.tendsto
    have hev3 : ∀ᶠ p in 𝓝 p0, p ∈ J ∧ p ∈ Ioo x y ∧ p ∈ Ioo x' y' ∧ σ p ∈ Ioo u (σ r) ∧
        τ (σ p) = σ' p := by
      filter_upwards [Ioo_mem_nhds hp0m.1 hp0m.2] with p hp
      exact ⟨(hsub hp).2, (hsub hp).1⟩
    have hev4 : ∀ᶠ z in 𝓝 (p0, p0), _ ∧ _ := (continuousAt_fst.eventually hev3).and
      (continuousAt_snd.eventually hev3)
    have hfr : ∃ᶠ z in 𝓝 (p0, p0), z.1 < z.2 := by
      have h9 : Tendsto (fun q : ℝ => (p0, q)) (𝓝[>] p0) (𝓝 (p0, p0)) :=
        (Continuous.prodMk_right p0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact h9.frequently (Eventually.frequently (self_mem_nhdsWithin : Ioi p0 ∈ 𝓝[>] p0))
    obtain ⟨z, hz, hz1, hz2⟩ := (hfr.and_eventually ((hmap.eventually h6).and hev4)).exists
    refine ⟨z, ⟨hz2.1.1, hz2.2.1, hz⟩, ?_⟩
    have := hz1 (Ioo_subset_Icc_self hz2.1.2.2.2.1) (Ioo_subset_Icc_self hz2.2.2.2.2.1)
      (h.mono hz2.1.2.1 hz2.2.2.1 hz)
    rw [hz2.1.2.2.2.2, hz2.2.2.2.2.2] at this
    exact this
  obtain ⟨w, hw, hwe⟩ := hone
  have hn : J ×ˢ J ∈ 𝓝 (r, r) :=
    prod_mem_nhds (Ioo_mem_nhds hrJ.1 hrJ.2) (Ioo_mem_nhds hrJ.1 hrJ.2)
  filter_upwards [hn] with z hz hlt
  have := hconst z ⟨hz.1, hz.2, hlt⟩ w hw
  rw [hwe, sub_self, sub_eq_zero] at this
  field_simp at this
  linarith

/-- **One integer for the whole line.** Charts which cover all times and match where they share the
incoming arc fix the height of the line off the singularity: there is one `j` such that with the offset
`h0 + j · period` the line has the heights of every chart. -/
theorem off_align (a : OffRay) (hk : chi k ≠ 0) {ι : Type} (c : ι → Passage) (x y : ι → ℝ)
    (σ : ι → ℝ → ℝ) (hC : ∀ i, Chart a.passage k h0 (c i) (x i) (y i) (σ i))
    (hcov : ∀ t, 0 < t → ∃ i, t ∈ Ioo (x i) (y i))
    (hag : ∀ i j r, r ∈ Ioo (x i) (y i) → r ∈ Ioo (x j) (y j) →
      (c i).sameIn (c j) (σ i r) (σ j r) → (c i).matchedIn (c j) k (σ i r) (σ j r)) :
    IsPath a.passage ∧ ∃ j : ℤ, ∀ i, ∀ r ∈ Ioo (x i) (y i),
      Near { a.passage with offset := h0 + j * period k } (c i) k r (σ i r) := by
  have hft : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  -- a good window around every positive time
  have hw : ∀ t : Ioi (0 : ℝ), ∃ i, ∃ l m : ℝ, 0 ≤ l ∧ x i ≤ l ∧ m ≤ y i ∧ (t : ℝ) ∈ Ioo l m ∧
      Good a.passage k h0 (c i) (σ i) l m ∧ InjOn a.passage.pos (Ioo l m) ∧
      ContinuousOn a.passage.pos (Ioo l m) := by
    intro t
    obtain ⟨i, hi⟩ := hcov t t.2
    obtain ⟨l, m, h1, h2, h3, h4, h5, h6⟩ := good_window hk (hC i) hi
    exact ⟨i, l, m, (hC i).start.trans h1, h1, h2, h3, h4, h5, h6⟩
  choose I L M hL0 hxL hMy hmem hG hinj hcont using hw
  -- the windows give one function near the diagonal
  have hsame : ∀ t t' : Ioi (0 : ℝ), ∀ z ∈ secantDomain (Ioo (L t) (M t) ∩ Ioo (L t') (M t')),
      ch (c (I t)) k (σ (I t)) z = ch (c (I t')) k (σ (I t')) z := by
    intro t t' z hz
    set J := Ioo (L t) (M t) ∩ Ioo (L t') (M t') with hJ
    have hJI : J = Ioo (max (L t) (L t')) (min (M t) (M t')) := Ioo_inter_Ioo
    have hg : Good a.passage k h0 (c (I t)) (σ (I t)) (max (L t) (L t')) (min (M t) (M t')) :=
      (hG t).mono (le_max_left _ _) (min_le_left _ _)
    have hg' : Good a.passage k h0 (c (I t')) (σ (I t')) (max (L t) (L t')) (min (M t) (M t')) :=
      (hG t').mono (le_max_right _ _) (min_le_right _ _)
    have hz1 : max (L t) (L t') < z.1 ∧ z.1 < min (M t) (M t') := by
      have := hz.1; rwa [hJI] at this
    set r := z.1 with hr
    have hrJ : r ∈ J := hz.1
    have hr1 : r ∈ Ioo (x (I t)) (y (I t)) := Ioo_subset_Ioo (hxL t) (hMy t) hrJ.1
    have hr2 : r ∈ Ioo (x (I t')) (y (I t')) := Ioo_subset_Ioo (hxL t') (hMy t') hrJ.2
    have hev := agree_at (hC (I t)) (hC (I t')) (hag (I t) (I t')) hk hr1 hr2
    have hfr : ∃ᶠ w in 𝓝 (r, r), w.1 < w.2 := by
      have h9 : Tendsto (fun q : ℝ => (r, q)) (𝓝[>] r) (𝓝 (r, r)) :=
        (Continuous.prodMk_right r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact h9.frequently (Eventually.frequently (self_mem_nhdsWithin : Ioi r ∈ 𝓝[>] r))
    have hn : J ×ˢ J ∈ 𝓝 (r, r) := by
      have : J ∈ 𝓝 r := by rw [hJI]; exact Ioo_mem_nhds hz1.1 hz1.2
      exact prod_mem_nhds this this
    obtain ⟨w, hw, hw1, hw2⟩ := (hfr.and_eventually (hev.and hn)).exists
    have hwJ : w ∈ secantDomain J := ⟨hw2.1, hw2.2, hw⟩
    have hzJ : z ∈ secantDomain J := hz
    have := IGBlueprint.Lib.N29_1.connected_turn_constant
      (U := secantDomain J) (d := fun q => (ch (c (I t)) k (σ (I t)) q - h0) / chi k -
        (ch (c (I t')) k (σ (I t')) q - h0) / chi k)
      (by rw [hJI]; exact (convex_secant (convex_Ioo _ _)).isPreconnected)
      (by
        rw [hJI]
        exact ((hg.cont.sub continuousOn_const).div_const _).sub
          ((hg'.cont.sub continuousOn_const).div_const _))
      (fun q hq => by
        rw [hJI] at hq
        exact IGBlueprint.Lib.N27_3Fin.argOf_diff (hg.arg q hq) (hg'.arg q hq)) hzJ hwJ
    simp only [hw1 hw, sub_self, sub_eq_zero] at this
    field_simp at this
    linarith
  -- the lift `g`
  let g : ℝ → ℝ → ℝ := fun p q =>
    if h : ∃ t : Ioi (0 : ℝ), p ∈ Ioo (L t) (M t) ∧ q ∈ Ioo (L t) (M t) then
      (ch (c (I h.choose)) k (σ (I h.choose)) (p, q) - h0) / chi k else 0
  have hg : ∀ t : Ioi (0 : ℝ), ∀ z ∈ secantDomain (Ioo (L t) (M t)),
      g z.1 z.2 = (ch (c (I t)) k (σ (I t)) z - h0) / chi k := by
    intro t z hz
    have h : ∃ t : Ioi (0 : ℝ), z.1 ∈ Ioo (L t) (M t) ∧ z.2 ∈ Ioo (L t) (M t) := ⟨t, hz.1, hz.2.1⟩
    have := hsame h.choose t z ⟨⟨h.choose_spec.1, hz.1⟩, ⟨h.choose_spec.2, hz.2.1⟩, hz.2.2⟩
    simp only [g, dif_pos h]
    rw [this]
  -- radii
  have hrad : ∀ t : Ioi (0 : ℝ), ∃ e, 0 < e ∧ e < (t : ℝ) ∧
      Icc ((t : ℝ) - e) (t + e) ⊆ Ioo (L t) (M t) := by
    intro t
    have h1 := (hmem t).1
    have h2 := (hmem t).2
    have h3 := hL0 t
    refine ⟨min ((t : ℝ) - L t) (M t - t) / 2, ?_, ?_, fun q hq => ?_⟩
    · exact half_pos (lt_min (by linarith) (by linarith))
    · have := min_le_left ((t : ℝ) - L t) (M t - t)
      have : (0 : ℝ) < t := t.2
      linarith
    · have m1 := min_le_left ((t : ℝ) - L t) (M t - t)
      have m2 := min_le_right ((t : ℝ) - L t) (M t - t)
      have m3 : 0 < min ((t : ℝ) - L t) (M t - t) := lt_min (by linarith) (by linarith)
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hsec : ∀ t : Ioi (0 : ℝ), ∀ e, Icc ((t : ℝ) - e) (t + e) ⊆ Ioo (L t) (M t) →
      liftedSecants (Icc ((t : ℝ) - e) (t + e)) a.passage.pos g := by
    intro t e he
    have hs : secantDomain (Icc ((t : ℝ) - e) (t + e)) ⊆ secantDomain (Ioo (L t) (M t)) :=
      fun z hz => ⟨he hz.1, he hz.2.1, hz.2.2⟩
    refine ⟨?_, fun z hz => ?_⟩
    · exact ((((hG t).cont.sub continuousOn_const).div_const _).mono hs).congr
        fun z hz => hg t z (hs hz)
    · rw [hg t z (hs hz)]
      exact (hG t).arg z (hs hz)
  have hspec : ∀ s : ℝ, 0 < s → ∃ r, 0 < r ∧ r < s ∧
      liftedSecants (Icc (s - r) (s + r)) a.passage.pos a.passage.arg := by
    refine Classical.epsilon_spec (p := fun f : ℝ → ℝ → ℝ => ∀ s : ℝ, 0 < s → ∃ r, 0 < r ∧ r < s ∧
      liftedSecants (Icc (s - r) (s + r)) a.pos f) ⟨g, fun s hs => ?_⟩
    obtain ⟨e, h1, h2, h3⟩ := hrad ⟨s, hs⟩
    exact ⟨e, h1, h2, hsec ⟨s, hs⟩ e h3⟩
  have hpath : IsPath a.passage := by
    refine ⟨ordConnected_Ioi, fun s hs => ?_⟩
    have hs0 : (0 : ℝ) < s := hs
    obtain ⟨r, h1, h2, h3⟩ := hspec s hs0
    obtain ⟨e, e1, e2, e3⟩ := hrad ⟨s, hs0⟩
    set d := min r e with hd
    have hdr : d ≤ r := min_le_left _ _
    have hde : d ≤ e := min_le_right _ _
    have hsub : Icc (s - d) (s + d) ⊆ Ioo (L ⟨s, hs0⟩) (M ⟨s, hs0⟩) :=
      (Icc_subset_Icc (by linarith) (by linarith)).trans e3
    have hsub2 : secantDomain (Icc (s - d) (s + d)) ⊆ secantDomain (Icc (s - r) (s + r)) := by
      intro z hz
      have := Icc_subset_Icc (show s - r ≤ s - d by linarith) (show s + d ≤ s + r by linarith)
      exact ⟨this hz.1, this hz.2.1, hz.2.2⟩
    refine ⟨d, lt_min h1 e1, fun q hq => ?_, (hcont _).mono hsub, (hinj _).mono hsub,
      h3.1.mono hsub2, fun z hz => h3.2 z (hsub2 hz)⟩
    show (0 : ℝ) < q
    linarith [hq.1]
  -- the difference of `arg` and `g` near the diagonal is one whole number of turns
  let N : ℝ → ℤ → Prop := fun s n =>
    ∀ᶠ z in 𝓝 (s, s), z.1 < z.2 → a.passage.arg z.1 z.2 - g z.1 z.2 = n * fullTurn
  have hfr : ∀ s : ℝ, ∃ᶠ w in 𝓝 (s, s), w.1 < w.2 := by
    intro s
    have h9 : Tendsto (fun q : ℝ => (s, q)) (𝓝[>] s) (𝓝 (s, s)) :=
      (Continuous.prodMk_right s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h9.frequently (Eventually.frequently (self_mem_nhdsWithin : Ioi s ∈ 𝓝[>] s))
  have huniq : ∀ s n n', N s n → N s n' → n = n' := by
    intro s n n' h h'
    obtain ⟨w, hw, h1, h2⟩ := ((hfr s).and_eventually (h.and h')).exists
    have := (h1 hw).symm.trans (h2 hw)
    exact_mod_cast mul_right_cancel₀ hft.ne' this
  have hex : ∀ s : ℝ, 0 < s → ∃ n, N s n := by
    intro s hs
    obtain ⟨r, h1, h2, h3⟩ := hspec s hs
    obtain ⟨e, e1, e2, e3⟩ := hrad ⟨s, hs⟩
    set d := min r e with hd
    have hd0 : 0 < d := lt_min h1 e1
    have hdr : d ≤ r := min_le_left _ _
    have hde : d ≤ e := min_le_right _ _
    set J := Icc (s - d) (s + d) with hJ
    have hJe : J ⊆ Icc (s - e) (s + e) := Icc_subset_Icc (by linarith) (by linarith)
    have hJr : J ⊆ Icc (s - r) (s + r) := Icc_subset_Icc (by linarith) (by linarith)
    have a1 : ∀ z ∈ secantDomain J, z ∈ secantDomain (Icc (s - e) (s + e)) := fun z hz =>
      ⟨hJe hz.1, hJe hz.2.1, hz.2.2⟩
    have a2 : ∀ z ∈ secantDomain J, z ∈ secantDomain (Icc (s - r) (s + r)) := fun z hz =>
      ⟨hJr hz.1, hJr hz.2.1, hz.2.2⟩
    have hge := hsec ⟨s, hs⟩ e e3
    have hcd : ContinuousOn (fun z : ℝ × ℝ => a.passage.arg z.1 z.2 - g z.1 z.2) (secantDomain J) :=
      (h3.1.mono a2).sub (hge.1.mono a1)
    have hint : ∀ z ∈ secantDomain J, ∃ n : ℤ, a.passage.arg z.1 z.2 - g z.1 z.2 = n * fullTurn :=
      fun z hz => IGBlueprint.Lib.N27_3Fin.argOf_diff (h3.2 z (a2 z hz)) (hge.2 z (a1 z hz))
    have h0J : (s - d, s) ∈ secantDomain J :=
      ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩, by change s - d < s; linarith⟩
    obtain ⟨n, hn⟩ := hint _ h0J
    refine ⟨n, ?_⟩
    have hN : J ×ˢ J ∈ 𝓝 (s, s) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [hN] with z hz hlt
    exact (IGBlueprint.Lib.N29_1.connected_turn_constant
      (convex_secant (convex_Icc _ _)).isPreconnected hcd hint ⟨hz.1, hz.2, hlt⟩ h0J).trans hn
  have hloc : ∀ s n, N s n → ∀ᶠ s' in 𝓝 s, N s' n := by
    intro s n h
    have h1 : ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (s', s'),
        z.1 < z.2 → a.passage.arg z.1 z.2 - g z.1 z.2 = n * fullTurn := by
      have h2 : Tendsto (fun s' : ℝ => (s', s')) (𝓝 s) (𝓝 (s, s)) :=
        (continuous_id.prodMk continuous_id).continuousAt.tendsto
      exact h2.eventually h.eventually_nhds
    exact h1
  choose n hn using hex
  have hone : (1 : ℝ) ∈ Ioi (0 : ℝ) := show (0 : ℝ) < 1 from zero_lt_one
  set n0 := n 1 zero_lt_one with hn0
  have hall : ∀ s : ℝ, 0 < s → N s n0 := by
    let f : ℝ → ℤ := fun s => if h : 0 < s then n s h else 0
    have hfN : ∀ s, 0 < s → N s (f s) := fun s hs => by simp only [f, dif_pos hs]; exact hn s hs
    have hfc : ContinuousOn f (Ioi 0) := by
      intro s hs
      have : ∀ᶠ s' in 𝓝 s, f s' = f s := by
        filter_upwards [hloc s _ (hfN s hs), Ioi_mem_nhds (show (0 : ℝ) < s from hs)] with s' h1 h2
        exact huniq s' _ _ (hfN s' h2) h1
      exact (continuousAt_const.congr (this.mono fun _ h => h.symm)).continuousWithinAt
    intro s hs
    have : f s = f 1 :=
      isPreconnected_Ioi.constant hfc hs hone
    have h1 : f 1 = n0 := by simp only [f, dif_pos (zero_lt_one' ℝ), hn0]
    rw [← h1, ← this]
    exact hfN s hs
  refine ⟨hpath, -n0, fun i r hr => ?_⟩
  have hr0 : 0 < r := (hC i).start.trans_lt hr.1
  obtain ⟨e, e1, e2, e3⟩ := hrad ⟨r, hr0⟩
  set t : Ioi (0 : ℝ) := ⟨r, hr0⟩ with ht
  have hrt : r ∈ Ioo (L t) (M t) := hmem t
  have hr1 : r ∈ Ioo (x (I t)) (y (I t)) := Ioo_subset_Ioo (hxL t) (hMy t) hrt
  have hag1 := agree_at (hC i) (hC (I t)) (hag i (I t)) hk hr hr1
  have hsq : Ioo (L t) (M t) ×ˢ Ioo (L t) (M t) ∈ 𝓝 (r, r) :=
    prod_mem_nhds (Ioo_mem_nhds hrt.1 hrt.2) (Ioo_mem_nhds hrt.1 hrt.2)
  have hall2 : ∀ᶠ z in 𝓝 (r, r), z.1 < z.2 →
      hgt { a.passage with offset := h0 + ((-n0 : ℤ) : ℝ) * period k } k z.1 z.2 =
        hgt (c i) k (σ i z.1) (σ i z.2) := by
    filter_upwards [hall r hr0, hag1, hsq] with z h1 h2 h3 hlt
    have h4 := h1 hlt
    have h5 := hg t z ⟨h3.1, h3.2, hlt⟩
    have h6 := h2 hlt
    change _ = ch (c i) k (σ i) z
    rw [h6]
    have h7 : a.passage.arg z.1 z.2 = (ch (c (I t)) k (σ (I t)) z - h0) / chi k + n0 * fullTurn := by
      rw [← h5]; linarith
    change h0 + ((-n0 : ℤ) : ℝ) * period k + chi k * a.passage.arg z.1 z.2 = _
    rw [h7]
    unfold period fullTurn
    push_cast
    field_simp
    ring
  -- a window carrying the track
  obtain ⟨W, hW, hWo, hrW⟩ := _root_.mem_nhds_iff.1 hall2
  obtain ⟨U, V, hU, hV, hrU, hrV, hUV⟩ := isOpen_prod_iff.1 hWo r r hrW
  have hnear : U ∩ V ∩ Ioo (x i) (y i) ∈ 𝓝 r :=
    inter_mem (inter_mem (hU.mem_nhds hrU) (hV.mem_nhds hrV)) (Ioo_mem_nhds hr.1 hr.2)
  obtain ⟨e', he', hball⟩ := Metric.mem_nhds_iff.1 hnear
  have hin : ∀ w ∈ Icc (r - e' / 2) (r + e' / 2), w ∈ U ∧ w ∈ V ∧ w ∈ Ioo (x i) (y i) := by
    intro w hw
    have : w ∈ Metric.ball r e' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2]
    exact ⟨(hball this).1.1, (hball this).1.2, (hball this).2⟩
  refine ⟨r - e' / 2, r + e' / 2, σ i, by linarith, by linarith, rfl,
    (hC i).cont.mono fun w hw => (hin w hw).2.2, (hC i).mono.mono fun w hw => (hin w hw).2.2,
    fun w hw => (hC i).pos w (hin w hw).2.2, fun w hw => ?_⟩
  have : ∀ᶠ z in 𝓝 (w, w), z ∈ U ×ˢ V :=
    (hU.prod hV).mem_nhds ⟨(hin w hw).1, (hin w hw).2.1⟩
  filter_upwards [this] with z hz _ _ hlt
  exact hW (hUV hz) hlt

end IGBlueprint.PrintedP8d.Arg
