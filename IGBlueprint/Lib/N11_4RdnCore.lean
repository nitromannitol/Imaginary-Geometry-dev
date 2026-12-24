import IGBlueprint.Lib.N11_4RdnSeg
import IGBlueprint.Lib.N11_4SideMatch
import IGBlueprint.Labels

/-!
# Node 11.4, `ReadingsDown`: a label test carried over from a chord with the same middle

`uses_splice`: the chord `cF` leaves the box along the longer tube, the chord `cG` uses the label with the broad tube,
and both have the same arc between the last `v` and a time after which both are far from the end.  Then `cF` uses the
label with the longer tube.  The proof compares `cF` with the chord which runs along `cF` up to `v` and along `cG`
after it, by the locality of the test.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rdn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4

local notation "I" => unitInterval

variable {F G : ℝ → Sph} {a b c : ℝ}

/-- The times of a passing path: the last `v` and the first `w`. -/
structure BoxAt (E : EndBox) (F : ℝ → Sph) (s T : ℝ) : Prop where
  s_mem : s ∈ Icc 0 T
  T_mem : T ∈ I
  at_v : F s ∈ E.v
  at_w : F T ∈ E.w
  w_off : ∀ u ∈ I, u < T → F u ∉ E.w
  v_off : ∀ u ∈ I, s < u → F u ∉ E.v

theorem simple_seg' (hF : ContinuousOn F I) (hi : InjOn F I) : (seg F 0 1).Simple := by
  obtain ⟨φ, -, -, -, -, -, h5, h6⟩ := N11_1FinFin.clock_exists (seg_cont hF I0 I1)
  have hrun : ∀ s ∈ I, (seg F 0 1).run (φ s) = F s := fun s hs =>
    (h6 s hs).trans (by rw [sub_zero, one_mul, zero_add])
  intro u hu v hv e
  obtain ⟨s, hs, rfl⟩ := h5 u hu
  obtain ⟨t, ht, rfl⟩ := h5 v hv
  rw [hrun s hs, hrun t ht] at e
  rw [hi hs ht e]

theorem seg_join' (hF : ContinuousOn F I) (ha : a ∈ I) (hc : c ∈ I) (hb : b ∈ Icc a c) :
    (seg F a b).join (seg F b c) = seg F a c := by
  obtain ⟨x, hx, e, -⟩ := lin_mem' hb
  exact seg_join hF ha hc hx e

theorem seg_prefix (hF : ContinuousOn F I) (hb : b ∈ I) : (seg F 0 b).Prefix (seg F 0 1) := by
  rw [seg_all]
  exact (N11_1FinFin.prefix_iff hF).2 ⟨b, hb, seg_upTo F b⟩

theorem seg_mem (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) {q : Sph} :
    q ∈ (seg F a b).trace ↔ ∃ u ∈ Icc a b, F u = q := by
  rw [seg_trace hF ha hb, uIcc_of_le hab]; rfl

theorem trace_rev' (z : Curve) : z.rev.trace = z.trace := by
  have hz := N11_3Fin.run_cont z
  rw [show z.rev = seg z.run 1 0 from rfl, seg_trace hz I1 I0, uIcc_of_ge zero_le_one]
  rfl

theorem trace_outward (e : End) (z : Curve) : (e.outward z).trace = z.trace := by
  cases e
  · rfl
  · exact trace_rev' z

theorem outward_outward (e : End) (z : Curve) : e.outward (e.outward z) = z := by
  cases e
  · rfl
  · exact N14_1.rev_rev_curve z

theorem simple_outward (e : End) {z : Curve} (hz : z.Simple) : (e.outward z).Simple := by
  cases e
  · exact hz
  · exact N14_1.simple_rev hz

/-- The ends of the outward curve of a half chord. -/
theorem outward_ends {e : End} {z : Curve} (hz : halfChord z) :
    (e.outward z).start = e.turn (pt 0) ∧ (e.outward z).finish = e.turn pole := by
  cases e
  · exact ⟨hz.1, hz.2.1⟩
  · refine ⟨(rev_ends z).1.trans (hz.2.1.trans ?_), (rev_ends z).2.trans (hz.1.trans ?_)⟩
    · exact N17_2Ends.exchange_pt_zero.symm
    · exact N6_3.exchange_pole.symm

theorem halfChord_outward {e : End} {y : Curve} (h0 : y.start = e.turn (pt 0)) (h1 : y.finish = e.turn pole)
    (ht : y.trace ⊆ closure half) : halfChord (e.outward y) := by
  cases e
  · exact ⟨h0, h1, ht⟩
  · refine ⟨(rev_ends y).1.trans (h1.trans N6_3.exchange_pole), (rev_ends y).2.trans (h0.trans ?_), ?_⟩
    · exact N17_2Ends.exchange_pt_zero
    · exact (trace_rev' y).subset.trans ht

/-- **The label test of a chord with the middle of another one.** -/
theorem uses_splice {A : ArcLabel} {e : End} {L : ℝ} (hE : A.B.valid) (hloc : A.localTest e L true)
    (hF : ContinuousOn F I) (hiF : InjOn F I) (hG : ContinuousOn G I) (hiG : InjOn G I)
    {cF cG : Curve} (hcF : halfChord cF) (sF : cF.Simple) (hcG : halfChord cG)
    (eF : e.outward cF = seg F 0 1) (eG : e.outward cG = seg G 0 1) (hu : A.uses e false cG)
    {s t s' t' T' : ℝ} (h0 : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) (hB : BoxAt A.B G s' T') (hst' : s' ≤ t')
    (ht' : t' ≤ 1) (hmid : seg F s t = seg G s' t')
    (hlong : A.longer.follows (seg F s 0)) (hoff : ∀ u ∈ Icc 0 s, F u ∉ A.B.w)
    (hext : A.B.exterior (seg F 0 s)) (hnear : ∀ u ∈ Icc 0 s, F u ∈ e.near (-40 * L))
    (farF : ∀ u ∈ Icc t 1, F u ∉ e.near (-40 * L)) (farG : ∀ u ∈ Icc t' 1, G u ∉ e.near (-40 * L)) :
    A.uses e true cF := by
  have hsI : s ∈ I := ⟨h0.le, hst.trans ht⟩
  have htI : t ∈ I := ⟨h0.le.trans hst, ht⟩
  have hs0 : 0 ≤ s' := hB.s_mem.1
  have hsI' : s' ∈ I := ⟨hs0, hst'.trans ht'⟩
  have htI' : t' ∈ I := ⟨hs0.trans hst', ht'⟩
  have h1 : s' < 1 := by
    refine lt_of_le_of_ne hsI'.2 fun h => ?_
    have h2 : T' = 1 := le_antisymm hB.T_mem.2 (h ▸ hB.s_mem.2)
    exact disjoint_left.1 (vw_disjoint hE) (h ▸ hB.at_v) (h2 ▸ hB.at_w)
  have h : F s = G s' := by
    rw [← (seg_ends hF hsI htI).1, hmid, (seg_ends hG hsI' htI').1]
  -- the two parts of the spliced chord meet at `v` only
  have hx : ∀ u ∈ Icc 0 s, ∀ v ∈ Icc s' 1, F u = G v → v = s' := by
    intro u hu v hv e1
    have huI : u ∈ I := ⟨hu.1, hu.2.trans hsI.2⟩
    have hvI : v ∈ I := ⟨hs0.trans hv.1, hv.2⟩
    rcases le_or_gt v t' with h2 | h2
    · have h3 : G v ∈ (seg F s t).trace := by
        rw [hmid]; exact (seg_mem hG hsI' htI' hst').2 ⟨v, ⟨hv.1, h2⟩, rfl⟩
      obtain ⟨r, hr, e2⟩ := (seg_mem hF hsI htI hst).1 h3
      have e3 : u = r := hiF huI ⟨h0.le.trans hr.1, hr.2.trans ht⟩ (e1.trans e2.symm)
      have e4 : u = s := le_antisymm hu.2 (e3 ▸ hr.1)
      exact hiG hvI hsI' (by rw [← e1, e4, h])
    · exact absurd (e1 ▸ hnear u hu) (farG v ⟨h2.le, hv.2⟩)
  set Y := splice F G s s' with hY
  have hYc : ContinuousOn Y I := splice_cont hF hG hsI hsI' h
  have hYi : InjOn Y I := splice_inj hiF hiG hsI hsI' h h0 h1 hx
  have hss : s' ∈ Icc s' 1 := ⟨le_rfl, h1.le⟩
  have h11 : (1 : ℝ) ∈ Icc s' 1 := ⟨h1.le, le_rfl⟩
  have htt : t' ∈ Icc s' 1 := ⟨hst', ht'⟩
  have Y0 : Y 0 = F 0 := by rw [hY, splice_low (by norm_num)]; simp
  have Y1 : Y 1 = G 1 := by
    have := splice_late h h1 h11
    rwa [late_end h1] at this
  set y := seg Y 0 1 with hy
  have ys : y.Simple := simple_seg' hYc hYi
  have trF : ∀ u ∈ I, F u ∈ closure half := fun u hu => hcF.2.2 (by
    rw [← trace_outward e, eF]; exact (seg_mem hF I0 I1 zero_le_one).2 ⟨u, hu, rfl⟩)
  have trG : ∀ u ∈ I, G u ∈ closure half := fun u hu => hcG.2.2 (by
    rw [← trace_outward e, eG]; exact (seg_mem hG I0 I1 zero_le_one).2 ⟨u, hu, rfl⟩)
  have ht : y.trace ⊆ closure half := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem hYc I0 I1 zero_le_one).1 hq
    rcases le_or_gt u (1 / 2) with h2 | h2
    · rw [hY, splice_low h2]
      exact trF _ ⟨mul_nonneg h0.le (by linarith [hu.1]), mul_le_one' hsI.2 (by linarith [hu.1]) (by linarith)⟩
    · obtain ⟨u', hu', rfl⟩ := exists_late h1 ⟨h2.le, hu.2⟩
      rw [hY, splice_late h h1 hu']
      exact trG _ ⟨hs0.trans hu'.1, hu'.2⟩
  have oF := outward_ends (e := e) hcF
  have oG := outward_ends (e := e) hcG
  rw [eF, (seg_ends hF I0 I1).1, (seg_ends hF I0 I1).2] at oF
  rw [eG, (seg_ends hG I0 I1).1, (seg_ends hG I0 I1).2] at oG
  have yst : y.start = F 0 := (seg_ends hYc I0 I1).1.trans Y0
  have yfi : y.finish = G 1 := (seg_ends hYc I0 I1).2.trans Y1
  have hyc : halfChord (e.outward y) := halfChord_outward (yst.trans oF.1) (yfi.trans oG.2) ht
  -- the spliced chord uses the label with the longer tube
  obtain ⟨u1, u2, -⟩ := hu
  rw [eG] at u1 u2
  obtain ⟨p1, p2, p3⟩ := splice_passes hE hF hG hsI h h1 u1 hsI' ⟨hB.s_mem.2, hB.T_mem.2⟩ hB.at_v hB.at_w
    hB.w_off hB.v_off hoff hext
  have uy : A.uses e true (e.outward y) := by
    show A.B.passes (e.outward (e.outward y)) ∧ A.B.fromV (e.outward (e.outward y)) ∈ A.checkArc ∧
      A.longer.follows (A.B.toV (e.outward (e.outward y))).rev
    rw [outward_outward]
    refine ⟨p1, p3 ▸ u2, ?_⟩
    rw [p2, seg_rev hF I0 hsI]
    exact hlong
  -- it has the visits of `cF` near the end
  have hZ : IsOpen (e.near (-40 * L)) := N10_9Fin.isOpen_near _ _
  have hl := late_mem h1 htt
  have hlI : late s' t' ∈ I := ⟨by linarith [hl.1], hl.2⟩
  have pre : seg Y 0 (late s' t') = seg F 0 t := by
    have e4 := splice_seg_late h h1 hss htt
    rw [late_start] at e4
    rw [← seg_join' hYc I0 hlI (b := 1 / 2) ⟨by norm_num, hl.1⟩, hY, e4, splice_seg_low, ← hmid,
      seg_join' hF I0 htI ⟨h0.le, hst⟩]
  have sev : SameEndVisits (e.near (-40 * L)) y (seg F 0 1) := by
    refine ⟨seg F 0 t, pre ▸ seg_prefix hYc hlI, seg_prefix hF htI, ?_, ?_⟩
    · have e5 := splice_seg_late h h1 htt h11
      rw [late_end h1] at e5
      rw [← pre, hy, rest_up hYc I0 I1 hlI, hY, e5, disjoint_left]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem hG htI' I1 ht').1 hq
      exact farG u hu
    · rw [rest_up hF I0 I1 htI, disjoint_left]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem hF htI I1 htI.2).1 hq
      exact farF u hu
  have om : OrderedMatch (e.near (-40 * L)) y (seg F 0 1) := by
    refine orderedMatch_of_sameEndVisits hZ ys (simple_seg' hF hiF) ?_ ?_ sev
    · show y.start ∈ _
      rw [yst]
      exact hnear 0 ⟨le_rfl, h0.le⟩
    · show y.finish = (seg F 0 1).finish
      rw [yfi, (seg_ends hF I0 I1).2, oG.2, oF.2]
  have om' : OrderedMatch (e.near (-40 * L)) (e.outward y) cF := by
    rw [← outward_outward e cF, eF]
    cases e
    · exact om
    · exact orderedMatch_rev ys (simple_seg' hF hiF) om
  exact (hloc.2 _ _ hyc hcF (simple_outward e ys) sF om').1 uy

/-! ### Heights -/

theorem near_mono {e : End} {r r' : ℝ} (h : r' ≤ r) : e.near r ⊆ e.near r' := by
  rintro z (h0 | ⟨h0, h1⟩)
  · exact Or.inl h0
  · exact Or.inr ⟨h0, h1.trans_le (neg_le_neg h)⟩

/-- A point which both ends see near is at a height between. -/
theorem not_both {q : Sph} {r r' : ℝ} (h : 0 ≤ r + r') (h0 : q ∈ End.bottom.near r) (h1 : q ∈ End.top.near r') :
    False := by
  have a : low (-r) q := h0
  have b : high r' q := by
    have b' : low (-r') (exchange q) := h1
    rwa [N10_8Fin.low_exch, neg_neg] at b'
  rcases a with a | ⟨a, a'⟩ <;> rcases b with b | ⟨b, b'⟩
  · exact OnePoint.coe_ne_infty _ (a.symm.trans b)
  · exact b a
  · exact a b
  · linarith

theorem band_near {e : End} {L : ℝ} (hL : 0 < L) {q : Sph} (h : q ∈ band 0 (L / 2)) : q ∈ e.near (-40 * L) := by
  obtain ⟨h1, h2⟩ := h
  rw [zero_add] at h1
  rw [zero_sub] at h2
  unfold high at h1
  unfold low at h2
  push Not at h1 h2
  cases e
  · show low (- (-40 * L)) q
    by_cases h0 : q = pt 0
    · exact Or.inl h0
    · exact Or.inr ⟨h1.1, by have := h1.2 h0; linarith⟩
  · show low (- (-40 * L)) (exchange q)
    rw [N10_8Fin.low_exch]
    by_cases h0 : q = pole
    · exact Or.inl h0
    · exact Or.inr ⟨h2.1, by have := h2.2 h0; linarith⟩

/-- What follows a tube of a label stays near the end. -/
theorem follows_near {T : Tube} {e : End} {L : ℝ} (hb : ∀ i, i < T.n → T.patch i ∩ closure half ⊆ e.near (-(4 * L)))
    {z : Curve} (h : T.follows z) (hz : z.trace ⊆ closure half) : z.trace ⊆ e.near (-(4 * L)) := by
  obtain ⟨a, ⟨a0, a1, am⟩, hc⟩ := h
  have low : ∀ i, i ≤ T.n → 0 ≤ a i := by
    intro i
    induction i with
    | zero => exact fun _ => a0.ge
    | succ i ih => exact fun h => (ih (by omega)).trans (am i (by omega))
  have upp : ∀ j i, i + j = T.n → a i ≤ 1 := by
    intro j
    induction j with
    | zero => intro i h; rw [Nat.add_zero] at h; rw [h, a1]
    | succ j ih => exact fun i h => (am i (by omega)).trans (ih (i + 1) (by omega))
  have key : ∀ i, i ≤ T.n → ∀ u ∈ Icc 0 (a i), z.run u ∈ e.near (-(4 * L)) ∨ i = 0 := by
    intro i
    induction i with
    | zero => exact fun _ u _ => Or.inr rfl
    | succ i ih =>
      intro hi u hu
      have hu1 : u ∈ I := ⟨hu.1, hu.2.trans (upp (T.n - (i + 1)) (i + 1) (by omega))⟩
      rcases le_or_gt (a i) u with h2 | h2
      · refine Or.inl (hb i (by omega) ⟨hc i (by omega) ?_, hz ⟨u, hu1, rfl⟩⟩)
        rw [N15_1.trace_part z (low i (by omega)) (am i (by omega)) (upp (T.n - (i + 1)) (i + 1) (by omega))]
        exact ⟨u, ⟨h2, hu.2⟩, rfl⟩
      · rcases ih (by omega) u ⟨hu.1, h2.le⟩ with h3 | h3
        · exact Or.inl h3
        · rw [h3, a0] at h2
          exact absurd hu.1 (not_le.2 h2)
  rintro _ ⟨u, hu, rfl⟩
  rcases key T.n le_rfl u (by rw [a1]; exact hu) with h | h
  · exact h
  · rw [h] at a1
    rw [a0] at a1
    norm_num at a1

end IGBlueprint.Lib.N11_4Rdn
