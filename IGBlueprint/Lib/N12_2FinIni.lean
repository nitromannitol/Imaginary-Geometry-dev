import IGBlueprint.Lib.N12_2FinArc
import IGBlueprint.Lib.N15_8FinArc

/-!
# Node 12.2: initial parts of simple curves near an end

* `initial`: a closed connected part of the trace which contains the start is an initial part;
* `Clauses`: the conditions of `Walks.uninterrupted` for one side;
* `cl_zero`, `cl_neg`, `cl_pos`: these conditions from facts on the traces near the end, by the sign of the wall value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {e : End} {d : ℝ} {σ : Side} {a b : Curve} {Q W : Set Sph}

theorem near_eq (e : End) (d : ℝ) : e.near d = {z | if e = .bottom then low (-d) z else high d z} := by
  ext z; rw [near_iff]
  cases e
  · show z = pt 0 ∨ _ ↔ (z = pt 0 ∨ (z ≠ pole ∧ level z < -d))
    by_cases hz : z = pt 0
    · simp [hz]
    · simp only [hz, false_or, ne_eq, not_false_eq_true, true_and, End.sign]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  · show z = pole ∨ _ ↔ (z = pole ∨ (z ≠ pt 0 ∧ d < level z))
    by_cases hz : z = pole
    · simp [hz]
    · simp only [hz, false_or, ne_eq, not_false_eq_true, true_and, End.sign, one_mul]

theorem near_open (e : End) (d : ℝ) : IsOpen (e.near d) := by
  rw [near_eq]
  cases e
  · exact N14_1.isOpen_low _
  · exact N14_1.isOpen_high _

theorem zeroI : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem oneI : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

/-- **A closed connected part of the trace which contains the start is an initial part.** -/
theorem initial (ha : a.Simple) (hQ : IsClosed Q) (hc : IsPreconnected Q) (hs : Q ⊆ a.trace) (h0 : a.start ∈ Q) :
    ∃ t ∈ I, ∀ u ∈ I, a.run u ∈ Q ↔ u ≤ t := by
  set P : Set ℝ := {u | u ∈ I ∧ a.run u ∈ Q}
  have hP : IsClosed P := isClosed_Icc.inter (hQ.preimage (N17_2Window.continuous_run a))
  have hb : BddAbove P := ⟨1, fun u hu => hu.1.2⟩
  have hn : P.Nonempty := ⟨0, zeroI, h0⟩
  have ht : sSup P ∈ P := hP.csSup_mem hn hb
  refine ⟨sSup P, ht.1, fun u hu => ⟨fun h => le_csSup hb ⟨hu, h⟩, fun h => ?_⟩⟩
  exact N6_4Fin.arc_sub ha hc hs zeroI ht.1 h0 ht.2 ⟨u, ⟨hu.1, h⟩, rfl⟩

theorem part_of_initial {t : ℝ} (ht : t ∈ I) (hs : Q ⊆ a.trace) (h : ∀ u ∈ I, a.run u ∈ Q ↔ u ≤ t) :
    (a.part 0 t).trace = Q := by
  rw [N15_1.trace_part a le_rfl ht.1 ht.2]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (h u ⟨hu.1, hu.2.trans ht.2⟩).2 hu.2
  · intro hz
    obtain ⟨u, hu, rfl⟩ := hs hz
    exact ⟨u, ⟨hu.1, (h u hu).1 hz⟩, rfl⟩

/-- Outside of an open set after a time, also at this time. -/
theorem edge {R : Set Sph} (hR : IsOpen R) {t : ℝ} (ht : t ∈ I) (h : ∀ u ∈ I, t < u → a.run u ∉ R) (h1 : a.finish ∉ R) :
    ∀ u ∈ Icc t 1, a.run u ∉ R := by
  intro u hu
  rcases hu.1.lt_or_eq with h2 | rfl
  · exact h u ⟨ht.1.trans hu.1, hu.2⟩ h2
  rcases ht.2.lt_or_eq with h2 | h2
  · intro h3
    have h4 := (N17_2Window.continuous_run a).continuousAt.eventually (hR.mem_nhds h3)
    obtain ⟨r, hr, h5⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h2).1 (nhdsWithin_le_nhds h4)
    obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hr h2)
    exact h v ⟨ht.1.trans hv.le, (hv'.trans_le (min_le_right _ _)).le⟩ hv (h5 ⟨hv, hv'.trans_le (min_le_left _ _)⟩)
  · rw [h2]; exact h1

theorem after_disj {R : Set Sph} (ha : a.Simple) {t : ℝ} (ht : t ∈ I) (h : ∀ u ∈ Icc t 1, a.run u ∉ R) :
    Disjoint (a.after (a.part 0 t)).trace R := by
  rw [after_part ha ht, N15_1.trace_part a ht.1 ht.2 le_rfl, disjoint_left]
  rintro _ ⟨u, hu, rfl⟩; exact h u hu

/-- A common initial part. -/
theorem common (ha : a.Simple) (hb : b.Simple) (h : a.start = b.start) (hQ : IsClosed W) (hc : IsPreconnected W)
    (hs : W ⊆ a.trace) (hs' : W ⊆ b.trace) (h0 : a.start ∈ W) (h1 : ∃ w ∈ W, w ≠ a.start) :
    ∃ t ∈ I, ∃ s ∈ I, a.part 0 t = b.part 0 s ∧ (∀ u ∈ I, a.run u ∈ W ↔ u ≤ t) ∧ ∀ u ∈ I, b.run u ∈ W ↔ u ≤ s := by
  obtain ⟨t, ht, e1⟩ := initial ha hQ hc hs h0
  obtain ⟨s, hs1, e2⟩ := initial hb hQ hc hs' (h ▸ h0)
  have pos : ∀ {c : Curve} {t : ℝ}, t ∈ I → c.start = a.start → W ⊆ c.trace → (∀ u ∈ I, c.run u ∈ W ↔ u ≤ t) → 0 < t := by
    intro c t ht hc hs e
    obtain ⟨w, hw, hw'⟩ := h1
    obtain ⟨u, hu, rfl⟩ := hs hw
    refine lt_of_le_of_ne ht.1 fun h2 => hw' ?_
    have h3 := (e u hu).1 hw
    rw [show u = 0 from le_antisymm (h2 ▸ h3) hu.1]; exact hc
  have p1 := pos ht rfl hs e1
  have p2 := pos hs1 h.symm hs' e2
  refine ⟨t, ht, s, hs1, ?_, e1, e2⟩
  refine N15_8Fin.ext_trace (N4_5B.simple_part ha le_rfl p1 ht.2) (N4_5B.simple_part hb le_rfl p2 hs1.2) ?_ ?_
  · rw [N1_1J.part_start, N1_1J.part_start]; exact h
  · rw [part_of_initial ht hs e1, part_of_initial hs1 hs' e2]

/-! ### Along a wall -/

/-- A curve which is on the wall near an end runs along the wall and does not come back. -/
theorem on_wall (ha : a.Simple) (h0 : a.start = tip e) (hf : a.finish ∉ e.near d)
    (hr : a.trace ∩ e.near d ⊆ closure σ.physicalRay) : ∃ t ∈ I, 0 < t ∧ (∀ u ∈ Ico 0 t, a.run u ∈ e.near d) ∧
      (∀ u ∈ Icc 0 t, a.run u ∈ closure σ.physicalRay) ∧ ∀ u ∈ Icc t 1, a.run u ∉ e.near d := by
  have hcont := N17_2Window.continuous_run a
  set P : Set ℝ := {u | u ∈ I ∧ a.run u ∉ e.near d}
  have hP : IsClosed P := isClosed_Icc.inter ((near_open e d).isClosed_compl.preimage hcont)
  have hb : BddBelow P := ⟨0, fun u hu => hu.1.1⟩
  have ht : sInf P ∈ P := hP.csInf_mem ⟨1, oneI, hf⟩ hb
  set t := sInf P
  have h1 : ∀ u ∈ Ico 0 t, a.run u ∈ e.near d := fun u hu => by
    by_contra h
    exact absurd (csInf_le hb ⟨⟨hu.1, hu.2.le.trans ht.1.2⟩, h⟩) (not_le.2 hu.2)
  have h2 : 0 < t := lt_of_le_of_ne ht.1.1 fun h => ht.2 (by rw [← h]; exact (show a.run 0 = tip e from h0).symm ▸ tip_near e d)
  have h3 : ∀ u ∈ Icc 0 t, a.run u ∈ closure σ.physicalRay := by
    have : Icc 0 t ⊆ a.run ⁻¹' closure σ.physicalRay := by
      rw [← closure_Ico h2.ne]
      refine closure_minimal (fun u hu => hr ⟨⟨u, ⟨hu.1, hu.2.le.trans ht.1.2⟩, rfl⟩, h1 u hu⟩) (isClosed_closure.preimage hcont)
    exact this
  refine ⟨t, ht.1, h2, h1, h3, fun u hu hn => ?_⟩
  have huI : u ∈ I := ⟨h2.le.trans hu.1, hu.2⟩
  have hlt : t < u := lt_of_le_of_ne hu.1 fun h => ht.2 (h ▸ hn)
  rcases near_iff.1 hn with h4 | ⟨h4, h5, h6⟩
  · have := ha huI zeroI (h4.trans h0.symm); linarith
  have h7 : a.run t ∉ e.near (e.sign * level (a.run u)) := fun h => ht.2 (near_anti h6.le h)
  obtain ⟨v, hv, h8⟩ := meets h0 ht.1 h7
  have h9 : a.run v = a.run u := ray_unique (h3 v hv) (hr ⟨⟨u, huI, rfl⟩, hn⟩) h8 (level_iff.2 ⟨h4, h5, rfl⟩)
  have := ha ⟨hv.1, hv.2.trans ht.1.2⟩ huI h9
  linarith [hv.2]

/-! ### The clauses -/

/-- The conditions of `Walks.uninterrupted` on one side, for the outward paths. -/
def Clauses (Z : Region) (s : Side) (u : ℝ) (a b : Curve) : Prop :=
  (0 < u → SameEndVisits Z a b) ∧
  (u ≤ 0 → a.trace ∩ Z ⊆ closure s.physicalRay ∧ ∃ d, d.Prefix a ∧ d.trace ⊆ closure s.physicalRay ∧ Disjoint (a.after d).trace Z) ∧
  (u = 0 → SameEndVisits Z a b) ∧
  (u ≠ 0 → ∃ d, d.Prefix b ∧ noRealInterval d s ∧ Disjoint (b.after d).trace Z)

theorem Clauses.mono {Z Z' : Region} {s : Side} {u : ℝ} (h : Z' ⊆ Z) (H : Clauses Z s u a b) : Clauses Z' s u a b := by
  have k : SameEndVisits Z a b → SameEndVisits Z' a b := fun ⟨c, h1, h2, h3, h4⟩ => ⟨c, h1, h2, h3.mono_right h, h4.mono_right h⟩
  refine ⟨fun hu => k (H.1 hu), fun hu => ?_, fun hu => k (H.2.2.1 hu), fun hu => ?_⟩
  · obtain ⟨h1, c, h2, h3, h4⟩ := H.2.1 hu
    exact ⟨(inter_subset_inter_right _ h).trans h1, c, h2, h3, h4.mono_right h⟩
  · obtain ⟨c, h2, h3, h4⟩ := H.2.2.2 hu
    exact ⟨c, h2, h3, h4.mono_right h⟩

/-- A set without a real interval. -/
def Thn (Q : Set Sph) : Prop := ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ Q

theorem thn_no {c : Curve} (hQ : Thn Q) (h : c.trace ⊆ Q) (s : Side) : noRealInterval c s := by
  unfold noRealInterval
  by_contra hn
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hn
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  obtain ⟨z, hz, h2⟩ := hQ x (x + ε / 2) (by linarith)
  refine h2 (h (interior_subset (h1 ?_)).1)
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
  linarith [hz.2]

variable (ha : a.Simple) (hb : b.Simple) (h0 : a.start = tip e) (h0' : b.start = tip e) (hf : a.finish ∉ e.near d) (hf' : b.finish ∉ e.near d)
include ha hb h0 h0' hf hf'

omit hb h0' hf' in
theorem cl_wall {u : ℝ} (hr : a.trace ∩ e.near d ⊆ closure σ.physicalRay) (hu : u ≤ 0)
    (hz : u = 0 → SameEndVisits (e.near d) a b)
    (hn : u ≠ 0 → ∃ c, Curve.Prefix c b ∧ noRealInterval c σ ∧ Disjoint (b.after c).trace (e.near d)) : Clauses (e.near d) σ u a b := by
  obtain ⟨t, ht, h1, -, h2, h3⟩ := on_wall ha h0 hf hr
  refine ⟨fun h => absurd h (not_lt.2 hu), fun _ => ⟨hr, a.part 0 t, ⟨t, ht, rfl⟩, ?_, after_disj ha ht h3⟩, hz, hn⟩
  rw [N15_1.trace_part a le_rfl ht.1 ht.2]
  rintro _ ⟨v, hv, rfl⟩; exact h2 v hv

/-- **A neutral end.** -/
theorem cl_zero (hr : a.trace ∩ e.near d = closure σ.physicalRay ∩ e.near d) (hr' : b.trace ∩ e.near d = closure σ.physicalRay ∩ e.near d) :
    Clauses (e.near d) σ 0 a b := by
  refine cl_wall ha h0 hf (hr.subset.trans inter_subset_left) le_rfl (fun _ => ?_) fun h => absurd rfl h
  obtain ⟨t, ht, p1, q1, -, q3⟩ := on_wall ha h0 hf (hr.subset.trans inter_subset_left)
  obtain ⟨s, hs, p2, r1, -, r3⟩ := on_wall hb h0' hf' (hr'.subset.trans inter_subset_left)
  have key : ∀ {c : Curve} {t : ℝ}, t ∈ I → 0 < t → (∀ u ∈ Ico 0 t, c.run u ∈ e.near d) → (∀ u ∈ Icc t 1, c.run u ∉ e.near d) →
      (c.part 0 t).trace = closure (c.trace ∩ e.near d) := by
    intro c t ht h1 h2 h3
    have hcont := N17_2Window.continuous_run c
    have e1 : c.trace ∩ e.near d = c.run '' Ico 0 t := by
      ext z; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hz⟩
        exact ⟨u, ⟨hu.1, by by_contra h; exact h3 u ⟨not_lt.1 h, hu.2⟩ hz⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, ⟨hu.1, hu.2.le.trans ht.2⟩, rfl⟩, h2 u hu⟩
    rw [e1, N15_1.trace_part c le_rfl ht.1 ht.2, ← closure_Ico h1.ne]
    refine Subset.antisymm (image_closure_subset_closure_image hcont) (closure_minimal (image_mono subset_closure) ?_)
    rw [closure_Ico h1.ne]
    exact (isCompact_Icc.image hcont).isClosed
  have e1 : a.part 0 t = b.part 0 s := by
    refine N15_8Fin.ext_trace (N4_5B.simple_part ha le_rfl p1 ht.2) (N4_5B.simple_part hb le_rfl p2 hs.2) ?_ ?_
    · rw [N1_1J.part_start, N1_1J.part_start]; exact h0.trans h0'.symm
    · rw [key ht p1 q1 q3, key hs p2 r1 r3, hr, hr']
  exact ⟨a.part 0 t, ⟨t, ht, rfl⟩, ⟨s, hs, e1.symm⟩, after_disj ha ht q3, e1 ▸ after_disj hb hs r3⟩

omit ha h0 hf in
/-- A prefix without a real interval. -/
theorem thin_prefix (hQ : IsClosed Q) (hc : IsPreconnected Q) (hs : Q ⊆ b.trace) (ht : tip e ∈ Q) (hT : Thn Q)
    (hn : b.trace ∩ e.near d ⊆ Q) : ∃ c, Curve.Prefix c b ∧ noRealInterval c σ ∧ Disjoint (b.after c).trace (e.near d) := by
  obtain ⟨t, htI, h1⟩ := initial hb hQ hc hs (h0' ▸ ht)
  refine ⟨b.part 0 t, ⟨t, htI, rfl⟩, thn_no hT (part_of_initial htI hs h1).subset σ, after_disj hb htI ?_⟩
  exact edge (near_open e d) htI (fun u hu h2 h3 => absurd ((h1 u hu).1 (hn ⟨⟨u, hu, rfl⟩, h3⟩)) (not_le.2 h2)) hf'

/-- **An end with the active piece in the second pass.** -/
theorem cl_neg {u : ℝ} (hu : u < 0) (hr : a.trace ∩ e.near d ⊆ closure σ.physicalRay) (hQ : IsClosed Q) (hc : IsPreconnected Q)
    (hs : Q ⊆ b.trace) (ht : tip e ∈ Q) (hT : Thn Q) (hn : b.trace ∩ e.near d ⊆ Q) : Clauses (e.near d) σ u a b :=
  cl_wall ha h0 hf hr hu.le (fun h => absurd h hu.ne) fun _ => thin_prefix hb h0' hf' hQ hc hs ht hT hn

/-- **An end with the active piece in the first pass.** -/
theorem cl_pos {u : ℝ} (hu : 0 < u) (hQ : IsClosed Q) (hc : IsPreconnected Q) (hs : Q ⊆ a.trace) (ht : tip e ∈ Q) (hT : Thn Q)
    (hW : IsClosed W) (hcW : IsPreconnected W) (hsW : W ⊆ a.trace) (hsW' : W ⊆ b.trace) (htW : tip e ∈ W) (hneW : ∃ w ∈ W, w ≠ tip e)
    (hna : a.trace ∩ e.near d ⊆ W ∩ Q) (hnb : b.trace ∩ e.near d ⊆ W) : Clauses (e.near d) σ u a b := by
  obtain ⟨t, htI, s, hsI, e1, e2, e3⟩ := common ha hb (h0.trans h0'.symm) hW hcW hsW hsW' (h0 ▸ htW) (h0 ▸ hneW)
  have hO := near_open e d
  have d1 : ∀ u ∈ Icc t 1, a.run u ∉ e.near d :=
    edge hO htI (fun u hu h2 h3 => absurd ((e2 u hu).1 (hna ⟨⟨u, hu, rfl⟩, h3⟩).1) (not_le.2 h2)) hf
  have d2 : ∀ u ∈ Icc s 1, b.run u ∉ e.near d :=
    edge hO hsI (fun u hu h2 h3 => absurd ((e3 u hu).1 (hnb ⟨⟨u, hu, rfl⟩, h3⟩)) (not_le.2 h2)) hf'
  refine ⟨fun _ => ⟨a.part 0 t, ⟨t, htI, rfl⟩, ⟨s, hsI, e1.symm⟩, after_disj ha htI d1, e1 ▸ after_disj hb hsI d2⟩,
    fun h => absurd h (not_le.2 hu), fun h => absurd h hu.ne', fun _ => ?_⟩
  obtain ⟨q, hqI, e4⟩ := initial ha hQ hc hs (h0 ▸ ht)
  rcases le_total t q with h | h
  · refine ⟨b.part 0 s, ⟨s, hsI, rfl⟩, thn_no hT ?_ σ, after_disj hb hsI d2⟩
    rw [← e1, N15_1.trace_part a le_rfl htI.1 htI.2]
    rintro _ ⟨v, hv, rfl⟩
    exact (e4 v ⟨hv.1, hv.2.trans htI.2⟩).2 (hv.2.trans h)
  · refine thin_prefix hb h0' hf' hQ hc (fun z hz => hsW' ?_) ht hT fun z hz => (hna ⟨hsW (hnb hz), hz.2⟩).2
    obtain ⟨v, hv, rfl⟩ := hs hz
    exact (e2 v hv).2 (((e4 v hv).1 hz).trans h)

end IGBlueprint.Lib.N12_2Fin
