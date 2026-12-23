import IGBlueprint.Lib.N11_4RdgDefs
import IGBlueprint.Lib.N11_4RdnTimes
import IGBlueprint.Lib.S2_N11_4ProtectedArrCurve

/-!
# Node 11.4, `FlankStep`: one flank with a shield, as a path from the end

In the coordinates of the shields the flank is a path `F` on `[0,1]`: up to a time `s` it follows the broad tube of the
shield label, from `s` to `t` it is a member of the compact family `K`, and after `t` it stays beyond `15L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rfl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

/-! ### The traces of a compact family -/

attribute [local instance] CurveBorel.sphMetric in
/-- The traces of a compact family of curves fill a closed set. -/
theorem isClosed_traces {K : Set Curve} (hK : compactCurves K) : IsClosed {q : Sph | ∃ c ∈ K, q ∈ c.trace} := by
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  choose c hc u hu e using hp
  obtain ⟨d, hd, φ, hφ, hl⟩ := hK.2 c hc
  refine ⟨d, hd, (N37_3.isCompact_trace d).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)⟩
  have h1 : ∀ᶠ n in atTop, (c (φ n)).fd d < ε / 2 := (hl : Tendsto _ _ _).eventually (gt_mem_nhds (half_pos hε))
  have h2 : ∀ᶠ n in atTop, dist (p (φ n)) q < ε / 2 :=
    (hq.comp hφ.tendsto_atTop).eventually (Metric.ball_mem_nhds q (half_pos hε))
  obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
  have h3 : matchCost (c (φ n)).rep d.rep < ε / 2 := by
    rwa [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
  obtain ⟨g, hg⟩ := CurveBorel.exists_mc_lt h3
  set v : I := ⟨u (φ n), hu (φ n)⟩ with hv
  refine ⟨d.rep (g v), N17_2Chart.rep_mem_trace d _, ?_⟩
  have h4 : dist (p (φ n)) (d.rep (g v)) < ε / 2 := by
    rw [← e (φ n), show (c (φ n)).run (u (φ n)) = (c (φ n)).rep v from N17_2Chart.run_coe _ v]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc _ _ g v).trans_lt hg)
  calc dist q (d.rep (g v)) ≤ dist q (p (φ n)) + dist (p (φ n)) (d.rep (g v)) := dist_triangle _ _ _
    _ < ε := by rw [dist_comm q]; linarith

/-! ### Levels, seen from an end -/

theorem not_near_mono {e : End} {r r' : ℝ} (h : r' ≤ r) {q : Sph} (hq : q ∉ e.near r') : q ∉ e.near r :=
  fun k => hq (near_mono h k)

/-- The points beyond the level `r`, towards the other end. -/
def bey (e : End) (r : ℝ) : Set Sph := {q | high (-r) (e.turn q)}

theorem turn_cont (e : End) : Continuous e.turn := by
  cases e
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

theorem isOpen_bey (e : End) (r : ℝ) : IsOpen (bey e r) := (N14_1.isOpen_high _).preimage (turn_cont e)

theorem near_bey {e : End} {r : ℝ} {q : Sph} (h : q ∈ e.near r) : q ∉ bey e r := by
  intro k
  have h' : low (-r) (e.turn q) := h
  have k' : high (-r) (e.turn q) := k
  rcases h' with a | ⟨a, a'⟩ <;> rcases k' with b | ⟨b, b'⟩
  · exact OnePoint.coe_ne_infty _ (a.symm.trans b)
  · exact b a
  · exact a b
  · linarith

theorem closure_near {e : End} {r : ℝ} : closure (e.near r) ⊆ (bey e r)ᶜ :=
  closure_minimal (fun _ h => near_bey h) (isOpen_bey e r).isClosed_compl

/-- What lies on the level is not near. -/
theorem level_not_near {e : End} {d : ℝ} {q : Sph} (h : q ∈ extendedLevel e (-d)) : q ∉ e.near (-d) := by
  intro k
  have k' : low (- -d) (e.turn q) := k
  rw [neg_neg] at k'
  cases e
  · have h' : ¬ low (End.bottom.sign * -d) q := h.2
    rw [show End.bottom.sign * -d = d by simp [End.sign]] at h'
    exact h' k'
  · have h' : ¬ high (End.top.sign * -d) q := h.1
    rw [show End.top.sign * -d = -d by simp [End.sign]] at h'
    exact h' (N10_8Fin.low_exch.1 k')

/-- The box is beyond every positive level. -/
theorem band_bey {e : End} {L r : ℝ} (hr : L / 2 < r) {q : Sph} (h : q ∈ band 0 (L / 2)) : q ∈ bey e r := by
  obtain ⟨h1, h2⟩ := h
  rw [zero_add] at h1
  rw [zero_sub] at h2
  unfold high at h1
  unfold low at h2
  push Not at h1 h2
  cases e
  · show high (-r) q
    by_cases h0 : q = pole
    · exact Or.inl h0
    · exact Or.inr ⟨h2.1, by have := h2.2 h0; linarith⟩
  · show high (-r) (exchange q)
    rw [N10_8Fin.high_exch, neg_neg]
    by_cases h0 : q = pt 0
    · exact Or.inl h0
    · exact Or.inr ⟨h1.1, by have := h1.2 h0; linarith⟩

theorem other_not_near (e : End) (r : ℝ) : e.turn pole ∉ e.near r := by
  intro h
  have h' : low (-r) (e.turn (e.turn pole)) := h
  have e1 : e.turn (e.turn pole) = pole := by
    cases e
    · rfl
    · exact N3_2.exchange_exchange pole
  rw [e1] at h'
  rcases h' with h | ⟨h, -⟩
  · exact OnePoint.coe_ne_infty _ h.symm
  · exact h rfl

theorem end_near (e : End) (r : ℝ) : e.turn (pt 0) ∈ e.near r := by
  show low (-r) (e.turn (e.turn (pt 0)))
  have e1 : e.turn (e.turn (pt 0)) = pt 0 := by
    cases e
    · rfl
    · exact N3_2.exchange_exchange _
  rw [e1]
  exact Or.inl rfl

/-! ### Tubes -/

/-- Every point of a curve which follows a tube lies in a patch. -/
theorem follows_mem {T : Tube} {z : Curve} (h : T.follows z) {q : Sph} (hq : q ∈ z.trace) :
    ∃ i < T.n, q ∈ T.patch i := by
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
  have key : ∀ i, i ≤ T.n → ∀ u ∈ Icc 0 (a i), (∃ j < T.n, z.run u ∈ T.patch j) ∨ i = 0 := by
    intro i
    induction i with
    | zero => exact fun _ u _ => Or.inr rfl
    | succ i ih =>
      intro hi u hu
      rcases le_or_gt (a i) u with h2 | h2
      · refine Or.inl ⟨i, by omega, hc i (by omega) ?_⟩
        rw [N15_1.trace_part z (low i (by omega)) (am i (by omega)) (upp (T.n - (i + 1)) (i + 1) (by omega))]
        exact ⟨u, ⟨h2, hu.2⟩, rfl⟩
      · rcases ih (by omega) u ⟨hu.1, h2.le⟩ with h3 | h3
        · exact Or.inl h3
        · rw [h3, a0] at h2
          exact absurd hu.1 (not_le.2 h2)
  obtain ⟨u, hu, rfl⟩ := hq
  rcases key T.n le_rfl u (by rw [a1]; exact hu) with h | h
  · exact h
  · rw [h, a0] at a1
    norm_num at a1

/-! ### The flank -/

/-- The flank as a path from the end, in the coordinates of its label. -/
structure FlankPath (A : ArcLabel) (e : End) (L : ℝ) (K : Set Curve) (F : ℝ → Sph) (s t : ℝ) : Prop where
  cont : ContinuousOn F I
  inj : InjOn F I
  half : ∀ u ∈ I, F u ∈ closure half
  start : F 0 = e.turn (pt 0)
  fin : F 1 = e.turn pole
  s_mem : s ∈ Icc 0 t
  t_mem : t ∈ I
  near : ∀ u ∈ Icc 0 s, F u ∈ e.near (-(4 * L))
  tube : ∀ u ∈ Icc 0 s, ∃ i < A.broad.n, F u ∈ A.broad.patch i
  arc : seg F s t ∈ K
  far : ∀ u ∈ Icc t 1, F u ∉ e.near (-(15 * L))
  late : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → F u ∉ e.near (-(8 * L)) → F v ∉ e.near (-(6 * L))

/-- `Staged` of a piece, on the clock of the path. -/
theorem staged_seg {F : ℝ → Sph} (hF : ContinuousOn F I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) {e : End}
    {L : ℝ} (h : Staged e L (seg F s t)) :
    ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v → F u ∉ e.near (-(8 * L)) → F v ∉ e.near (-(6 * L)) := by
  obtain ⟨φ, h1, -, h3, -, -, -, h6⟩ := N11_1FinFin.clock_exists (seg_cont hF hs ht)
  intro u hu v hv huv
  rcases hst.eq_or_lt with h0 | h0
  · have e1 : u = v := le_antisymm huv (by linarith [hu.1, hv.2])
    rw [← e1]
    intro k k'
    have hL : e.near (-(6 * L)) ⊆ e.near (-(8 * L)) ∨ L < 0 := by
      rcases le_or_gt 0 L with hL | hL
      · exact Or.inl (near_mono (by linarith))
      · exact Or.inr hL
    have e2 : ∀ w ∈ I, F (s + (t - s) * w) = F u := fun w _ => by
      congr 1; rw [h0, sub_self, zero_mul, add_zero]; linarith [hu.1, hu.2]
    have h7 := h.2 (φ 0) (h3 I0) (φ 0) (h3 I0) le_rfl
    have h8 : (seg F s t).run (φ 0) = F u := (h6 0 I0).trans (e2 0 I0)
    rw [h8] at h7
    exact h7 k k'
  · have h2 : 0 < t - s := sub_pos.2 h0
    have key : ∀ w ∈ Icc s t, (w - s) / (t - s) ∈ I ∧ s + (t - s) * ((w - s) / (t - s)) = w := fun w hw =>
      ⟨⟨div_nonneg (by linarith [hw.1]) h2.le, (div_le_one h2).2 (by linarith [hw.2])⟩, by
        rw [mul_div_cancel₀ _ h2.ne']; ring⟩
    obtain ⟨u1, u2⟩ := key u hu
    obtain ⟨v1, v2⟩ := key v hv
    have h7 := h.2 _ (h3 u1) _ (h3 v1) (h1 u1 v1 (div_le_div_of_nonneg_right (by linarith) h2.le))
    have a1 : (seg F s t).run (φ ((u - s) / (t - s))) = F u := (h6 _ u1).trans (congrArg F u2)
    have a2 : (seg F s t).run (φ ((v - s) / (t - s))) = F v := (h6 _ v1).trans (congrArg F v2)
    rwa [a1, a2] at h7

/-- **The flank which uses a shield label is such a path.** -/
theorem flankPath_of {A : ArcLabel} {e : End} {L : ℝ} (hL : 0 < L) (hE : A.B.valid) (hT : Through A.broad e L 12)
    {K : Set Curve} (hK : ∀ y ∈ K, Staged e L y) {c : Curve} {h : ℝ} (hc : halfChord c) (sc : c.Simple)
    (hu : A.uses e false (zoomEnd e h c))
    (hs : startIn K e (20 * L) (15 * L) (centralPart A e (zoomEnd e h c))) :
    ∃ s t, FlankPath A e L K (pth e h c.run) s t := by
  have hcc := N11_3Fin.run_cont c
  have hF := pth_cont e h hcc
  have hh := pth_half e h hc
  obtain ⟨u1, -, u3⟩ := hu
  rw [outward_zoom] at u1 u3
  obtain ⟨s, T, a1, a2, a3, a4, a5, a6, a7⟩ := passes_times hE hF u1
  have hsI : s ∈ I := ⟨a1.1, a1.2.trans a2.2⟩
  have hV : centralPart A e (zoomEnd e h c) = seg (pth e h c.run) s 1 := by
    unfold centralPart
    rw [outward_zoom]
    exact (box_times hE hF a1 a2 a3 a4 a5 a6).2.2.2
  rw [hV] at hs
  obtain ⟨r, hr, k1, -, k3⟩ := (N11_4Arr.seg_startIn hF hsI I1 K e _ _).1 hs
  set t := s + (1 - s) * r with ht
  have hst : s ≤ t := by nlinarith [hsI.2, hr.1]
  have htI : t ∈ I := mid_mem hsI I1 hr
  have tr : (seg (pth e h c.run) s 0).trace = pth e h c.run '' Icc 0 s := by
    rw [seg_trace hF hsI I0, uIcc_of_ge hsI.1]
  have fol : (A.broad).follows (seg (pth e h c.run) s 0) := by
    rw [a7, seg_rev hF I0 hsI] at u3
    exact u3
  have hnear : ∀ u ∈ Icc 0 s, pth e h c.run u ∈ e.near (-(4 * L)) := fun u hu => by
    refine follows_near hT.banks fol ?_ (tr ▸ ⟨u, hu, rfl⟩)
    rw [tr]
    rintro _ ⟨v, hv, rfl⟩
    exact hh v ⟨hv.1, hv.2.trans hsI.2⟩
  have hfar : ∀ u ∈ Icc t 1, pth e h c.run u ∉ e.near (-(15 * L)) := fun u hu => by
    rcases hsI.2.eq_or_lt with h1 | h1
    · have : u = t := le_antisymm (hu.2.trans (h1 ▸ hst)) hu.1
      rw [this]
      exact k3 r ⟨le_rfl, hr.2⟩
    · have h2 : 0 < 1 - s := by linarith
      have e1 : s + (1 - s) * ((u - s) / (1 - s)) = u := by rw [mul_div_cancel₀ _ h2.ne']; ring
      rw [← e1]
      refine k3 _ ⟨?_, (div_le_one h2).2 (by linarith [hu.2])⟩
      rw [le_div_iff₀ h2]
      have := hu.1
      rw [ht] at this
      linarith
  have hst' := staged_seg hF hsI htI hst (hK _ k1)
  have oc := outward_ends (e := e) (z := zoomEnd e h c) (N6_5.halfChord_map_dilation hc (Real.exp_pos _))
  rw [outward_zoom, (seg_ends hF I0 I1).1, (seg_ends hF I0 I1).2] at oc
  refine ⟨s, t, hF, pth_inj e h sc, hh, oc.1, oc.2, ⟨a1.1, hst⟩, htI, hnear,
    fun u hu => follows_mem fol (tr ▸ ⟨u, hu, rfl⟩), k1, hfar, fun u hu v hv huv k => ?_⟩
  have h1 : s ≤ u := by
    by_contra h1
    exact k (near_mono (by linarith) (hnear u ⟨hu.1, (not_le.1 h1).le⟩))
  rcases le_or_gt v t with h2 | h2
  · exact hst' u ⟨h1, huv.trans h2⟩ v ⟨h1.trans huv, h2⟩ huv k
  · exact not_near_mono (by linarith) (hfar v ⟨h2.le, hv.2⟩)

end IGBlueprint.Lib.N11_4Rfl
