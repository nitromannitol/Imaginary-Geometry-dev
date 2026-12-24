import IGBlueprint.Lib.N11_4SsbCut

/-! # Node 11.4: `AfterStep`

After a stroke there is again a posed chord. `Cut.readings`: its readings. A free point of the line reads as the old point it comes from, a point of the stroke
reads nothing, and an interval which lies on the path and on the flank comes from an old one, since the stroke does not run along the line. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N11_3Fin (I0 I1)

variable {A : Scheme} {Φ : Strand A} {z : Pt} {σ : Curve} {a : Stage} {t : ℝ≥0}

theorem ray_open (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem ray_abs {s : Side} {r : ℝ} (hr : 0 < r) : s.sign * r ∈ s.ray ∧ |s.sign * r| = r := by
  cases s <;> simp [Side.sign, Side.ray, hr, abs_of_pos hr]

namespace Cut
variable (C : Cut Φ z σ a t)
include C

/-- A point of the line whose place is off the stroke. -/
theorem free {s : Side} {v : ℝ} (hv : v ∈ s.ray) (h : a.zipChart t (realPt v) ∉ (a.segment t).trace) :
    ∃ y ∈ s.ray, (nxt z a t).f (realPt v) = z.d.f (realPt y) ∧ (nxt z a t).w.cum s |v| = z.d.w.cum s |y| ∧
      (v ∉ (nxt z a t).w.marks → y ∉ z.d.w.marks) ∧
      ∀ Q : Sph → Prop, (∀ᶠ u : ℝ in 𝓝 v, Q ((nxt z a t).f (realPt u))) → ∀ᶠ x : ℝ in 𝓝 y, Q (z.d.f (realPt x)) := by
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := N11_4Ssn.free C.posed.ordered C.reg C.pos C.le hv h
  exact ⟨y, h1, congrArg z.d.f h2, h3, fun k k' => k (h4 k'), fun Q hQ => h5 (fun q => Q (z.d.f q)) hQ⟩

theorem off_seg {v : ℝ} (h : (nxt z a t).f (realPt v) ∉ σ.trace) : a.zipChart t (realPt v) ∉ (a.segment t).trace := fun k => h (C.seg_img k)

/-- Off the flank, the middle and the point of launch the line reads nothing. -/
theorem read0 {s : Side} {v : ℝ} (hv : v ∈ s.ray) (h1 : (nxt z a t).f (realPt v) ∉ wal Φ z.y) (h2 : (nxt z a t).f (realPt v) ∉ z.x.openTrace)
    (h3 : (nxt z a t).f (realPt v) ≠ σ.start) : (nxt z a t).w.cum s |v| = 0 := by
  by_cases hh : a.zipChart t (realPt v) ∈ half
  · exact (reads2 C.posed.ordered C.reg C.pos C.le s hv).2 hh
  · have hP : (nxt z a t).f (realPt v) ∈ z.P.trace := C.posed.bdry (C.zcl (realPt_mem v)) hh h1 h2
    obtain ⟨y, hy, e1, e2, -, -⟩ := C.free hv (C.off_seg fun k => h3 (C.stroke.meet ⟨k, hP⟩))
    rw [e2]
    rw [e1] at h1 hP
    exact C.posed.readings.path s y hy (mem_univ _) hP h1

/-- If the points of an interval of the line lie on the flank and on the whole path, they lie on the old path. -/
theorem run_old {x y : ℝ} (h : ∀ v ∈ Ioo x y, (nxt z a t).f (realPt v) ∈ (z.P.trace ∪ σ.trace) ∩ wal Φ z.y) :
    ∀ v ∈ Ioo x y, (nxt z a t).f (realPt v) ∈ z.P.trace := by
  intro v hv
  by_contra hP
  have ho : IsOpen (Ioo x y ∩ {u | (nxt z a t).f (realPt u) ∉ z.P.trace}) := isOpen_Ioo.inter ((once_tr_closed _).isOpen_compl.preimage C.cont)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho v ⟨hv, hP⟩
  rw [Real.ball_eq_Ioo] at hb
  -- there the places are points of the stroke
  have h1 : ∀ u ∈ Ioo (v - ε) (v + ε), a.zipChart t (realPt u) ∈ (a.segment t).trace := fun u hu => by
    obtain ⟨u1, u2⟩ := hb hu
    obtain ⟨h3, h4⟩ := h u u1
    have h5 := h3.resolve_left u2
    rw [C.tr] at h5
    obtain ⟨q, hq, e⟩ := h5
    have := C.posed.once h4 u2 (C.geo.sub hq) (C.zcl (realPt_mem u)) e rfl
    exact this ▸ hq
  have h2 : Disjoint ((fun u : ℝ => a.zipChart t (realPt u)) '' Ioo (v - ε) (v + ε)) half := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hh
    exact (C.posed.off_cut (mem_image_of_mem z.d.f hh)).2 (Or.inl (Or.inl (h u (hb hu).1).2))
  have h3 := no_run C.nice (isPreconnected_Ioo.image _ (zip_cont C.reg C.pos C.le).continuousOn) (by rintro _ ⟨u, hu, rfl⟩; exact h1 u hu) h2
  obtain ⟨u, hu, hne⟩ := C.moves ((nxt z a t).f (realPt v)) (show v - ε < v + ε by linarith)
  exact hne (congrArg z.d.f (h3 (mem_image_of_mem _ hu) (mem_image_of_mem _ ⟨by linarith, by linarith⟩)))

/-- Inside an interval which lies on the old path no point has its place on the stroke. -/
theorem run_free {s : Side} {x y : ℝ} (hs : Ioo x y ⊆ s.ray) (h : ∀ v ∈ Ioo x y, (nxt z a t).f (realPt v) ∈ z.P.trace) {v : ℝ} (hv : v ∈ Ioo x y) :
    a.zipChart t (realPt v) ∉ (a.segment t).trace := by
  intro k
  -- nearer to the tip all places are on the stroke, so they are the point of launch
  have key : ∀ u ∈ Ioo x y, s.sign * u < s.sign * v → (nxt z a t).f (realPt u) = σ.start := fun u hu hlt => by
    refine C.stroke.meet ⟨C.seg_img ?_, h u hu⟩
    by_contra k'
    rcases C.geo.bd s u (hs hu) with k1 | ⟨m, -, e⟩
    · exact k' k1
    · obtain ⟨m', e', h1, -⟩ := C.geo.mono s u (hs hu) v hlt m e (e ▸ k')
      exact h1 (e' ▸ k)
  cases s
  · obtain ⟨u, hu, hne⟩ := C.moves σ.start hv.2
    exact hne (key u ⟨hv.1.trans hu.1, hu.2⟩ (by simp [Side.sign]; exact hu.1))
  · obtain ⟨u, hu, hne⟩ := C.moves σ.start hv.1
    exact hne (key u ⟨hu.1, hu.2.trans hv.2⟩ (by simp [Side.sign]; exact hu.2))

theorem read_path {s : Side} {v : ℝ} (hv : v ∈ s.ray) (hP : (nxt z a t).f (realPt v) ∈ (z.P.join σ).trace) (h1 : (nxt z a t).f (realPt v) ∉ wal Φ z.y) :
    (nxt z a t).w.cum s |v| = 0 := by
  have hx : ∀ {p : Sph}, p ∈ (z.P.join σ).trace → p ∉ z.x.openTrace := fun hp k => by
    rw [C.ptrace] at hp
    exact hp.elim (fun k' => disjoint_left.1 C.posed.off k' k) fun k' => disjoint_left.1 C.stroke.mid k' k
  by_cases h3 : (nxt z a t).f (realPt v) = σ.start
  swap
  · exact C.read0 hv h1 (hx hP) h3
  -- the point of launch: take the value from the right
  obtain ⟨φ, V, L, -, -⟩ := C.posed.lane
  have hxt : (nxt z a t).f (realPt v) ∉ wal Φ z.y ∪ z.x.trace := by
    rintro (k | ⟨r, hr, e⟩)
    · exact h1 k
    · rcases hr.1.eq_or_lt with r0 | r0
      · refine h1 ?_
        rw [← e, ← r0, wal_eq z.x, show z.x.run 0 = pt 0 from L.mid.1.1, ← L.chord.1]; exact ⟨0, I0, rfl⟩
      · rcases hr.2.eq_or_lt with r1 | r1
        · refine h1 ?_
          rw [← e, r1, wal_eq z.x, show z.x.run 1 = pole from L.mid.1.2.1, ← L.chord.2.1]; exact ⟨1, I1, rfl⟩
        · exact hx hP ⟨r, ⟨r0, r1⟩, e⟩
  have hv0 : 0 < |v| := abs_pos.2 (by rintro rfl; exact absurd (show 0 < s.sign * 0 from hv) (by simp))
  have ev : s.sign * |v| = v := by
    have hv' : 0 < s.sign * v := hv
    cases s
    · have : v < 0 := by simpa [Side.sign] using hv'
      simp [Side.sign, abs_of_neg this]
    · have : 0 < v := by simpa [Side.sign] using hv'
      simp [Side.sign, abs_of_pos this]
  have h4 : ∀ᶠ r : ℝ in 𝓝 |v|, (nxt z a t).f (realPt (s.sign * r)) ∉ wal Φ z.y ∪ z.x.trace :=
    ((C.cont.comp (continuous_const.mul continuous_id : Continuous fun r : ℝ => s.sign * r)).continuousAt).eventually
      (((once_tr_closed _).union (once_tr_closed _)).isOpen_compl.mem_nhds (by show (nxt z a t).f (realPt (s.sign * |v|)) ∉ _; rw [ev]; exact hxt))
  obtain ⟨m, hm, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((h4.filter_mono nhdsWithin_le_nhds).and (N11_4Rok.cum_right (nxt z a t).w s |v|))
  have hm : |v| < m := hm
  have hex : ∃ r ∈ Ioo |v| m, (nxt z a t).f (realPt (s.sign * r)) ≠ σ.start := by
    cases s
    · obtain ⟨u, hu, hne⟩ := C.moves σ.start (neg_lt_neg hm)
      exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simpa [Side.sign] using hne⟩
    · obtain ⟨u, hu, hne⟩ := C.moves σ.start hm
      exact ⟨u, hu, by simpa [Side.sign] using hne⟩
  obtain ⟨r, hr, hne⟩ := hex
  obtain ⟨k1, k2⟩ := hI hr
  obtain ⟨r1, r2⟩ := ray_abs (s := s) (hv0.trans hr.1)
  have := C.read0 r1 (fun k => k1 (Or.inl k)) (fun k => k1 (Or.inr (open_sub _ k))) hne
  rw [r2] at this
  rw [← k2]; exact this

theorem readings : Readings Φ univ (tot z σ (nxt z a t)) where
  mid s v hv _ h := by
    have h : (nxt z a t).f (realPt v) ∈ z.x.openTrace := h
    obtain ⟨y, hy, e1, e2, -, -⟩ := C.free hv (C.off_seg fun k => disjoint_left.1 C.stroke.mid k h)
    show (nxt z a t).w.cum s |v| = _
    rw [e2]
    exact C.posed.readings.mid s y hy (mem_univ _) (e1 ▸ h)
  flank s v hv hm _ h hP := by
    rw [C.path, C.ptrace] at hP
    have h : (nxt z a t).f (realPt v) ∈ wal Φ z.y := h
    have hP : (nxt z a t).f (realPt v) ∉ z.P.trace ∪ σ.trace := hP
    obtain ⟨y, hy, e1, e2, e3, -⟩ := C.free hv (C.off_seg fun k => hP (Or.inr k))
    show (nxt z a t).w.cum s |v| = rdg Φ ((nxt z a t).f (realPt v))
    rw [e2, e1]
    exact C.posed.readings.flank s y hy (e3 hm) (mem_univ _) (e1 ▸ h) (e1 ▸ fun k => hP (Or.inl k))
  path s v hv _ hP h := by
    rw [C.path] at hP
    exact C.read_path hv hP h
  both s x y hs h v hv hm := by
    have h1 : ∀ u ∈ Ioo x y, (nxt z a t).f (realPt u) ∈ (z.P.trace ∪ σ.trace) ∩ wal Φ z.y := fun u hu => by
      obtain ⟨⟨-, k1⟩, k2⟩ := h u hu
      rw [C.path, C.ptrace] at k1
      exact ⟨k1, k2⟩
    have h2 := C.run_old h1
    obtain ⟨m, hy, e1, e2, e3, e4⟩ := C.free (hs hv) (C.run_free hs h2 hv)
    have h3 := e4 (fun q => q ∈ z.P.trace ∩ wal Φ z.y) (by filter_upwards [isOpen_Ioo.mem_nhds hv] with u hu using ⟨h2 u hu, (h1 u hu).2⟩)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and ((ray_open s).mem_nhds hy))
    rw [Real.ball_eq_Ioo] at hb
    show (nxt z a t).w.cum s |v| = -2 - rdg Φ ((nxt z a t).f (realPt v))
    rw [e2, e1]
    exact C.posed.readings.both s (m - ε) (m + ε) (fun u hu => (hb u hu).2) (fun u hu => ⟨⟨mem_univ _, (hb u hu).1.1⟩, (hb u hu).1.2⟩) m
      ⟨by linarith, by linarith⟩ (e3 hm)

theorem next : Posed Φ univ (tot z σ (nxt z a t)) where
  chart := C.chart
  sub := C.sub_half
  ordered := by
    obtain ⟨W, -, -, -, -, -, -, h⟩ := C.reg.alive C.pos C.le
    exact h C.posed.ordered
  lane := by
    obtain ⟨φ, V, L, h1, h2⟩ := C.posed.lane
    refine ⟨φ, V, L, ?_, C.reg_sub.trans h2⟩
    rw [C.path, C.ptrace]
    refine union_subset h1 ?_
    rw [C.tr]
    rintro _ ⟨q, hq, rfl⟩
    exact closure_mono h2 ((C.posed.chart.1.2.2.1.mapsTo.closure_of_continuousOn C.posed.chart.2) (C.geo.sub hq))
  simple := by rw [C.path]; exact C.psimple
  start := by rw [C.path]; exact (N62_5Fin.start_join C.start.symm).trans C.posed.start
  tip := by rw [C.path]; exact C.finish.trans (N1_1.join_finish _ _ C.start.symm).symm
  off := by
    rw [C.path, C.ptrace]
    exact disjoint_union_left.2 ⟨C.posed.off, C.stroke.mid⟩
  goal := by
    show z.d.f (a.zipChart t pole) = _
    rw [C.geo.inf]; exact C.posed.goal
  aim := by rw [C.path]; exact C.aim
  region := by rw [C.path]; exact C.comp
  banks s := by
    rw [C.path, C.ptrace, ← union_assoc]
    refine (gate_banks C.geo s).trans ?_
    rw [← C.tr]
    exact union_subset_union_left _ (C.posed.banks s)
  readings := C.readings

end Cut

/-- **After a stroke there is a posed chord.** -/
theorem afterStep : AfterStep := by
  intro A Φ z σ h l S
  obtain ⟨a, t, C⟩ := cut_of h l S
  refine ⟨nxt z a t, Or.inr ⟨a, t, C.fine, C.pos, C.le, ?_, rfl⟩, C.next, C.path, C.reg_sub⟩
  rw [C.img]; exact prefix_refl σ

end IGBlueprint.Lib.N11_4Ssn
