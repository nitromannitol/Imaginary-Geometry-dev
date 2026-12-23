import IGBlueprint.Lib.N63_5FinRel

/-!
# Node 63.5: the relation gives the occupied cover

`c_weak`, `c_closed`: a pair with the relation has all its disks, and its closed band is the filling of the path. `occ_of`: the pair occupies the cover.
`rel_of`: the other direction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Khf cvD Edg mapG mapG_eq mapG_inj rlK ifK ChtG OkE RelB Ot rgs mem_rgs dskE reg_eq rgs_closed trace_rep)
open IGBlueprint.Lib.N47_2Fin (first_run run_mem front_cases contact_on contact_of edge_free edge_times prec_iff disk_closed front_rim)
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem)
open IGBlueprint.Lib.N64_5Fin (Weak)
open IGBlueprint.Lib.N66_3Fin (Once)

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

variable {X : Curve} {Z : BankPair}

section
variable (h : RelC X.rep (fun s => (Z s).rep))
include h

/-- Each point of a walk off the contacts is on the arc of a disk with data. -/
theorem c_edge (s : Side) {t : ℝ} (ht : t ∈ I) (hn : (Z s).run t ∉ Z.contacts) :
    ∃ e, OkE X.rep (fun s => (Z s).rep) e ∧ (Z s).run t ∈ (Z.across (chm e) s).openTrace := by
  have hs := c_simple h s
  have hcl : IsClosed {u : I | (Z s).rep u ∈ (Z s.opp).trace} := (N9_8.isClosed_trace _).preimage (Z s).rep.continuous
  have off : ∀ u : I, (Z s).rep u ∈ (Z s.opp).trace ↔ (Z s).run u ∈ Z.contacts := fun u => by
    rw [rr]
    exact ⟨fun h1 => contact_of (run_mem (Z s) u.2) h1 (by cases s <;> decide), fun h1 => contact_on _ h1⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl ⟨t, ht⟩ (fun h1 => hn ((off _).1 h1))
  obtain ⟨n, hd⟩ := (denseRange_denseSeq I).exists_dist_lt (⟨t, ht⟩ : I) hε
  set d := denseSeq I n with hdd
  have bet : ∀ m : I, ((t ≤ m ∧ m ≤ (d : ℝ)) ∨ ((d : ℝ) ≤ m ∧ m ≤ t)) → (Z s).run m ∉ Z.contacts := fun m hm h1 => by
    refine hb ?_ ((off m).2 h1)
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hd
    rw [abs_lt]
    have hd1 := hd.1; have hd2 := hd.2
    dsimp only at hd1 hd2 ⊢
    rcases hm with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  have hdT := bet d (by rcases le_total t (d : ℝ) with a | a; exacts [Or.inl ⟨a, le_rfl⟩, Or.inr ⟨le_rfl, a⟩])
  rcases h.rel.edge s n with ⟨t', ht'⟩ | ⟨e, ok, lo, hi⟩
  · exact absurd ((off d).1 (by rw [ht']; exact of_rep t')) hdT
  refine ⟨e, ok, ?_⟩
  rw [c_across h ok]
  have c0 : (Z s).run (e.2.2 s).1 ∈ Z.contacts := by
    rw [← rr, ← ok.e0 s]; exact (c_disk h ok).2.1
  have c1 : (Z s).run (e.2.2 s).2 ∈ Z.contacts := by
    rw [← rr, ← ok.e1 s]; exact (c_disk h ok).1
  have lo' : ((e.2.2 s).1 : ℝ) < d := lo
  have hi' : (d : ℝ) < (e.2.2 s).2 := hi
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · by_contra hc
    exact bet _ (Or.inl ⟨not_lt.1 hc, lo'.le⟩) c0
  · by_contra hc
    exact bet _ (Or.inr ⟨hi'.le, not_lt.1 hc⟩) c1

theorem c_start (s : Side) : (Z s).start = X.finish ∧ (Z s).finish = X.start := by
  have h1 := h.st s
  have h2 := h.fi s
  rw [rr, rr] at h1 h2
  exact ⟨h1, h2⟩

omit h in
theorem dsk_half {e : Edg} (ok : OkE X.rep (fun s => (Z s).rep) e) : (chm e).U ⊆ half := ok.region.2.2.2.2.1

theorem c_free (s : Side) (l : ℝ) (hl : l ∈ I) (r : ℝ) (hr : r ∈ I) (hlr : l < r) : ∃ t ∈ Ioo l r, (Z s).run t ∉ Z.contacts := by
  have dn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ n, (denseSeq I n : ℝ) ∈ Ioo a b := fun a b ha hab hb => by
    have ho : IsOpen {u : I | (u : ℝ) ∈ Ioo a b} := isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨n, hn⟩ := (denseRange_denseSeq I).exists_mem_open ho ⟨⟨(a + b) / 2, by constructor <;> linarith⟩, by constructor <;> dsimp only <;> linarith⟩
    exact ⟨n, hn⟩
  obtain ⟨n, hn⟩ := dn l ((l + r) / 2) hl.1 (by linarith) (by linarith [hr.2])
  obtain ⟨m, hm⟩ := dn ((l + r) / 2) r (by linarith [hl.1]) (by linarith) hr.2
  obtain ⟨t, ⟨t1, t2⟩, h1⟩ := h.free s n m (hn.2.trans hm.1)
  refine ⟨t, ⟨hn.1.trans t1, lt_trans t2 hm.2⟩, fun hc => ?_⟩
  obtain ⟨t', e⟩ := get (contact_on s.opp hc)
  exact h1 t' (by rw [e, rr])

/-- **The pair has its disks.** -/
theorem c_weak : Weak Z := by
  refine ⟨c_simple h, fun s => (c_start h s).1.trans (c_start h .left).1.symm, fun s => (c_start h s).2.trans (c_start h .left).2.symm, (c_bk h).order,
    c_free h, fun s t ht hn => ?_, fun C hC => ?_⟩
  · obtain ⟨e, ok, h1⟩ := c_edge h s ht hn
    exact ⟨chm e, c_disk h ok, h1⟩
  · -- the disk is one of the data
    have hs := c_simple h
    obtain ⟨l, hl, r, hr, hlr, -, -, e3⟩ := edge_times (hs .left) hC
    have hz : (Z .left).run ((l + r) / 2) ∈ (Z.across C .left).openTrace := by rw [e3]; exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
    have hzc := edge_free hs (c_bk h).order hC hz
    obtain ⟨e, ok, h1⟩ := c_edge h .left (t := (l + r) / 2) ⟨by linarith [hl.1, hr.1], by linarith [hl.2, hr.2]⟩ hzc
    have : C = chm e := N47_2Fin.edge_unique hs (c_bk h).order hC (c_disk h ok) hz h1
    subst this
    have hd := ok.region.2.2.2.1
    rw [rgs_rim] at hd
    exact ⟨fun h2 => disjoint_left.1 hd h2 (.inl (run_mem _ N47_2Fin.mem0)), fun h2 => disjoint_left.1 hd h2 (.inl (run_mem _ N47_2Fin.mem1))⟩

/-- Each disk of the pair has data. -/
theorem c_data {C : Chamber} (hC : C ∈ Z.disks) : ∃ e, OkE X.rep (fun s => (Z s).rep) e ∧ C = chm e := by
  have hs := c_simple h
  obtain ⟨l, hl, r, hr, hlr, -, -, e3⟩ := edge_times (hs .left) hC
  have hz : (Z .left).run ((l + r) / 2) ∈ (Z.across C .left).openTrace := by rw [e3]; exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  have hzc := edge_free hs (c_bk h).order hC hz
  obtain ⟨e, ok, h1⟩ := c_edge h .left (t := (l + r) / 2) ⟨by linarith [hl.1, hr.1], by linarith [hl.2, hr.2]⟩ hzc
  exact ⟨e, ok, N47_2Fin.edge_unique hs (c_bk h).order hC (c_disk h ok) hz h1⟩

theorem c_half {C : Chamber} (hC : C ∈ Z.disks) : C.U ⊆ half := by
  obtain ⟨e, ok, rfl⟩ := c_data h hC
  exact dsk_half ok

/-- **The closed band is the filling of the path.** -/
theorem c_closed : Z.closed = (Ot X.trace)ᶜ := by
  have hr := h.rel.rim
  rw [rgs_rim, ← trace_rep] at hr
  obtain ⟨r1, r2, r3⟩ := hr
  have hOr : Disjoint (Ot X.trace) Z.rim := by rw [r1, r3.frontier_eq]; exact disjoint_left.2 fun w hw hw' => hw'.2 hw
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro z (hz | hz)
    · obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hz
      obtain ⟨e, ok, rfl⟩ := c_data h hC
      intro h2
      obtain ⟨o, c, f, d, -, -⟩ := ok.region
      rw [rgs_rim] at f d
      have h3 := reg_eq o c f d r3 isPreconnected_connectedComponentIn r1.ge hOr ⟨z, h1, h2⟩
      exact N57_2Fin.south_out (subset_closure (dsk_half ok (by show _ ∈ dskE e; rw [h3]; exact r2)))
    · exact fun h2 => disjoint_left.1 hOr h2 hz
  · by_cases hzr : z ∈ Z.rim
    · exact .inr hzr
    have hcr : IsClosed Z.rim := by have := rgs_closed (fun s => (Z s).rep); rwa [rgs_rim] at this
    set O := connectedComponentIn Z.rimᶜ z with hO
    have oO : IsOpen O := hcr.isOpen_compl.connectedComponentIn
    have hzO : z ∈ O := mem_connectedComponentIn hzr
    have dO : Disjoint O Z.rim := disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw
    have fO : frontier O ⊆ Z.rim := by
      have := SphereTopology.frontier_subset_compl_of_isComp hcr.isOpen_compl ⟨z, hzr, rfl⟩
      rwa [compl_compl] at this
    obtain ⟨n, hn⟩ := (denseRange_denseSeq Sph).exists_mem_open oO ⟨z, hzO⟩
    rcases h.rel.fill n with ⟨s, t, ht⟩ | h1 | ⟨e, ok, y, hy, ey⟩
    · refine absurd ?_ (disjoint_left.1 dO hn)
      rw [← rgs_rim, ← ht]; exact mem_rgs (fun s => (Z s).rep) s t
    · rw [← trace_rep] at h1
      have h3 := reg_eq oO isPreconnected_connectedComponentIn fO dO r3 isPreconnected_connectedComponentIn r1.ge hOr ⟨_, hn, h1⟩
      exact absurd (h3 ▸ hzO) hz
    · obtain ⟨o, c, f, d, -, -⟩ := ok.region
      rw [rgs_rim] at f d
      have h3 := reg_eq oO isPreconnected_connectedComponentIn fO dO o c f d ⟨_, hn, y.1, hy, (mapG_eq e.1 y).trans ey⟩
      exact .inl (mem_iUnion₂.2 ⟨chm e, c_disk h ok, by show z ∈ dskE e; rw [← h3]; exact hzO⟩)

theorem c_once : Once Z X := by
  have hr := h.rel.rim
  rw [← trace_rep] at hr
  refine ⟨c_weak h, c_bk h, fun s => (c_start h s).1, fun s => (c_start h s).2, ?_, fun z hz t ht e => ?_, ?_⟩
  · rw [c_closed h]
    intro w hw h1
    exact connectedComponentIn_subset _ _ h1 hw
  · have hzX := (c_bk h).sub hz.1
    obtain ⟨a, ha⟩ := get hz.1
    obtain ⟨b, hb⟩ := get hz.2
    have h1 := h.once a b ⟨t, ht⟩ ⟨ft X z, ft_mem _ _⟩ (ha.trans hb.symm) (by rw [rr]; exact e.trans ha.symm) (by rw [rr]; exact (first_run hzX).trans ha.symm)
    exact congrArg Subtype.val h1
  · rw [c_closed h, compl_compl]
    exact ⟨⟨_, hr.2.1⟩, isPreconnected_connectedComponentIn⟩

theorem c_enc : Z.encloses X := by
  refine ⟨(c_once h).ordered, c_closed h, ?_, fun C hC => c_half h hC⟩
  rintro w (hw | hw)
  · obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hw
    exact subset_closure (c_half h hC h1)
  · obtain ⟨s, h1⟩ := N57_2Fin.of_rim hw
    obtain ⟨a, rfl⟩ := get h1
    exact h.clo s a

theorem c_cont : ContinuousOn (coverDisk Complex.I) Z.closed := by
  intro x hx
  by_cases hx0 : x = pt 0
  swap
  · exact (N57_2Fin.cov_cont _ hx0).continuousWithinAt
  subst hx0
  intro N hN
  rw [N57_2Fin.cov_zero] at hN
  have hN' : (OnePoint.some : ℂ → Sph) ⁻¹' N ∈ 𝓝 (0 : ℂ) := by
    have h1 : N ∈ 𝓝 ((0 : ℂ) : OnePoint ℂ) := hN
    rw [OnePoint.nhds_coe_eq] at h1; exact h1
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN'
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := h.con n
  have hV : IsOpen (pt '' Metric.ball (0 : ℂ) (1 / ((m : ℝ) + 1))) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  refine mem_nhdsWithin.2 ⟨_, hV, ⟨0, Metric.mem_ball_self (by positivity), rfl⟩, ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hzc⟩
  by_cases h0 : z = 0
  · subst h0
    show coverDisk Complex.I (pt 0) ∈ N
    rw [N57_2Fin.cov_zero]; exact mem_of_mem_nhds hN
  · rw [c_closed h, trace_rep] at hzc
    have h2 := hm z h0 hzc (mem_ball_zero_iff.1 hz)
    have h3 : coverDisk Complex.I (pt z) = pt (value (coverDisk Complex.I (pt z))) := by
      unfold coverDisk
      split_ifs <;> rfl
    show coverDisk Complex.I (pt z) ∈ N
    rw [h3]
    exact hb (mem_ball_zero_iff.2 (h2.trans_lt hn))

/-- The points of the disks. -/
theorem c_occ {w : Sph} (hw : w ∈ Z.occupied) : w ∉ Ot (range X.rep) ∧ w ∉ rgs (fun s => (Z s).rep) := by
  have h1 : w ∈ Z.closed := .inl hw
  rw [c_closed h, trace_rep] at h1
  refine ⟨h1, ?_⟩
  rw [rgs_rim]
  obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 hw
  exact disjoint_left.1 ((c_weak h).clean hC) h2

/-- **The pair occupies the cover.** -/
theorem occ_of : Z.occupiedAt Complex.I X := by
  have hE := c_enc h
  have hcont := c_cont h
  have hs := c_simple h
  have st : ∀ s, (Z s).start = pt 0 := fun s => (c_start h s).1.trans ((rr X 1).symm.trans h.fin)
  have hoff : ∀ x ∈ Z.occupied, coverDisk Complex.I x ∉ coverDisk Complex.I '' Z.rim := fun x hx ⟨y, hy, e⟩ => by
    obtain ⟨s, hy⟩ := N57_2Fin.of_rim hy
    obtain ⟨t, rfl⟩ := get hy
    exact h.offF x s t (c_occ h hx).1 (c_occ h hx).2 e.symm
  refine ⟨hE, hcont, fun x hx y hy e => h.injF x y (c_occ h hx).1 (c_occ h hy).1 (c_occ h hx).2 (c_occ h hy).2 e, fun C hC => ?_, fun z hz _ _ => ?_, fun s => ?_, ?_⟩
  · have hU := N57_2Fin.disk_open hC
    have hUh := hE.2.2.2 C hC
    have hoc : ∀ x ∈ C.U, x ∈ Z.occupied := fun x hx => mem_iUnion₂.2 ⟨C, hC, hx⟩
    refine N57_2Fin.comp_of ((N57_2Fin.disk_conn hC).image _ (hcont.mono fun x hx => Or.inl (hoc x hx))) (N57_2Fin.cov_open _ hU hUh) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨N57_2Fin.cov_disc _ (hUh hx), hoff x (hoc x hx)⟩
    · have hcl := disk_closed hC
      have h1 : closure (coverDisk Complex.I '' C.U) ⊆ coverDisk Complex.I '' closure C.U :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hcl)).isClosed
      refine h1.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ C.U
      · exact Or.inl ⟨x, hxU, rfl⟩
      · exact Or.inr ⟨x, front_rim hC (by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩), rfl⟩
  · refine Subset.antisymm (fun t ht => (c_once h).once z hz t ht.1 ht.2) (singleton_subset_iff.2 ⟨ft_mem _ _, first_run ((c_bk h).sub hz.1)⟩)
  · obtain ⟨n, hn⟩ := h.int s
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hl : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨1 / ((n : ℝ) + 2), ⟨hp, hl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hn ⟨t, ht.1.le, ht.2.trans hl.le⟩ ht.1 ht.2
    rwa [rr] at h1
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht.1
    obtain ⟨a, b, ⟨ha0, ha⟩, e⟩ := h.acc n
    refine ⟨(Z .left).run a, ⟨a, ⟨ha0, ha.trans hn⟩, rfl⟩, run_mem _ a.2, ?_⟩
    rw [← rr, e]; exact of_rep b

end

end IGBlueprint.Lib.N63_5Fin
