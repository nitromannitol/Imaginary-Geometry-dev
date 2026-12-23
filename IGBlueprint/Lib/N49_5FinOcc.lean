import IGBlueprint.Lib.N49_5FinSeq
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 49.5: the limit band occupies the cover

`late_c`: a contact of `Z` is carried by all late bands. `occ`: the clauses of `occupiedAt` for the limit band. Each clause is about two points of the
band or about the target; the first kind is read off a late band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (band_closed disk_open disk_conn of_rim rim_of prec_trans comp_of cov_open cov_disc cov_zero cov_ne cov_cont)

local notation "I" => unitInterval

namespace Seq

variable {u : ℂ} {v : ℕ → ℂ} {Z : BankPair} {X : Curve} {B : ℕ → BankPair} {X' : ℕ → Curve} (h : Seq u v Z X B X')
include h

theorem time_pos {c : Sph} {s : Side} (hc : c ∈ (Z s).trace) (h0 : c ≠ pt 0) : 0 < (Z s).firstTime {c} := by
  refine lt_of_le_of_ne (first_mem _ _).1 fun e => h0 ?_
  rw [← first_run hc, ← e]; exact h.start s

theorem time_lt {c : Sph} {s : Side} (hc : c ∈ (Z s).trace) (h1 : c ≠ pole) : (Z s).firstTime {c} < 1 := by
  refine lt_of_le_of_ne (first_mem _ _).2 fun e => h1 ?_
  rw [← first_run hc, e]; exact h.finish s

/-- What one late band says of a contact. -/
structure _root_.IGBlueprint.Lib.N49_5Fin.Lc (u v : ℂ) (μ : ℝ) (Z : BankPair) (X : Curve) (B : BankPair) (X' : Curve) (c : Sph) : Prop where
  n1 : Near u v (μ / 8)
  n2 : Near v u (μ / 8)
  car : Carried u v μ Z X B X' (mv u v c)
  back : mv v u (mv u v c) = c
  mem : mv u v c ∈ B.contacts
  ne : mv u v c ≠ pole
  reg : c ∈ Reg (2 * μ)
  walk : ∀ s, ∃ r : ℝ → ℝ, Fol (mv u v) (Z s) (B s) r ((Z s).firstTime {c}) 1 ∧ r 1 = 1 ∧ r ((Z s).firstTime {c}) = (B s).firstTime {mv u v c}

/-- **Each contact is carried by the late bands.** -/
theorem late_c {c : Sph} (hc : c ∈ Z.contacts) (h0 : c ≠ pt 0) (h1 : c ≠ pole) : ∃ μ, 0 < μ ∧ μ ≤ 1 ∧
    ∀ᶠ n in atTop, Lc u (v n) μ Z X (B n) (X' n) c := by
  have p := fun s => h.time_pos (contact_on s hc) h0
  have q := fun s => h.time_lt (contact_on s hc) h1
  set a := min ((Z .left).firstTime {c}) ((Z .right).firstTime {c}) with ha
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (p _) (p _), (min_le_left _ _).trans_lt (q _)⟩
  have hle : ∀ s, a ≤ (Z s).firstTime {c} := by rintro (_ | _); exacts [min_le_left _ _, min_le_right _ _]
  have hm : ∀ s, (Z s).firstTime {c} ∈ Icc a 1 := fun s => ⟨hle s, (q s).le⟩
  obtain ⟨μ, hμ, hμ1, hr, hev⟩ := h.carried haI
  refine ⟨μ, hμ, hμ1, hev.mono fun n ⟨n1, n2, hw, hcar⟩ => ?_⟩
  have hcr : c ∈ Reg (2 * μ) := by
    have := hr .left _ (hm .left); rwa [first_run hc.1] at this
  have hcr' : c ∈ Reg μ := reg_mono (by linarith) hcr
  have n3 := n1.mono h.hu (show μ / 8 ≤ μ by linarith) hμ1
  have hrun : ∀ s, ∃ r : ℝ → ℝ, Fol (mv u (v n)) (Z s) (B n s) r ((Z s).firstTime {c}) 1 ∧ r 1 = 1 ∧
      r ((Z s).firstTime {c}) = (B n s).firstTime {mv u (v n) c} ∧ mv u (v n) c ∈ (B n s).trace := fun s => by
    obtain ⟨r, hr, hr1, -⟩ := hw s
    have h2 := hr.run _ (hm s)
    rw [first_run (contact_on s hc)] at h2
    refine ⟨r, hr.mono' (hle s) le_rfl, hr1, ?_, ⟨_, hr.maps _ (hm s), h2⟩⟩
    rw [← h2]; exact (N15_1.firstTime_run ((h.bd n).ord.1 s).1 (hr.maps _ (hm s))).symm
  have hback := mv_inv h.hu (h.hv n) n3 hcr'
  have hne : mv u (v n) c ≠ pole := fun e => h1 (by
    rw [← hback, e]; exact mv_pole (h.hv n) h.hu (n2.mono (h.hv n) (show μ / 8 ≤ μ by linarith) hμ1))
  have hmem : mv u (v n) c ∈ (B n).contacts := by
    obtain ⟨-, -, -, -, m1⟩ := hrun .left
    obtain ⟨-, -, -, -, m2⟩ := hrun .right
    exact ⟨m1, m2⟩
  exact ⟨n1, n2, hcar _ hmem hne fun s => ⟨_, hm s, by rw [first_run (contact_on s hc)]⟩, hback, hmem, hne, hcr, fun s =>
    (hrun s).imp fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩⟩

/-- One contact in front of finitely many points and disks. -/
theorem front (hF : Fof Z X) {ε : ℝ} (hε : 0 < ε) : ∃ c ∈ Z.contacts, c ≠ pt 0 ∧ c ≠ pole ∧ (∀ s, (Z s).firstTime {c} < ε) ∧ 1 - ε < X.firstTime {c} ∧
    c ∈ X.trace := by
  obtain ⟨c, hc, h1, h2⟩ := hF.cof ε hε
  exact ⟨c, hc.good.mem, by rw [← hF.end']; exact hc.good.ne0, by rw [← h.up.start]; exact hc.good.ne1, h1, h2, hc.good.vis⟩

theorem fine_c {c : Sph} (hc : c ∈ Z.contacts) (h0 : c ≠ pt 0) (h1 : c ≠ pole) : Fine Z X c := by
  obtain ⟨μ, -, -, hev⟩ := h.late_c hc h0 h1
  obtain ⟨n, hn⟩ := hev.exists
  have := hn.car.fine
  rwa [hn.back] at this

/-- Near the target the band is small. -/
theorem small_near (hF : Fof Z X) {κ : ℝ} (hκ : 0 < κ) : ∃ O, IsOpen O ∧ pt 0 ∈ O ∧ ∀ x ∈ Z.closed, x ∈ O → siz x ≤ κ := by
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by norm_num)
  obtain ⟨a, ha, hs1, -⟩ := h.near .left _ hκ'
  obtain ⟨b, hb, hs2, -⟩ := h.near .right _ hκ'
  obtain ⟨c, hc, c0, c1, hct, -, -⟩ := h.front hF (lt_min ha.1 hb.1)
  have f := h.fine_c hc c0 c1
  have T := hF.toCof.two
  have hfin := (hF.toCof.hd f.good).fin
  have hsm : ∀ s w, (Z s).precedes w c → siz w ≤ min κ (1 / 2) := fun s w hw => by
    have h2 : (Z s).firstTime {w} < min a b := hw.2.2.trans_lt (hct s)
    rw [← first_run hw.1]
    cases s
    · exact hs1 _ ⟨(first_mem _ _).1, (h2.trans_le (min_le_left _ _)).le⟩
    · exact hs2 _ ⟨(first_mem _ _).1, (h2.trans_le (min_le_right _ _)).le⟩
  have h0 : pt 0 ∉ (Zo Z c).closed := by
    obtain ⟨μ, hμ, hμ1, hev⟩ := h.late_c hc c0 c1
    obtain ⟨n, hn⟩ := hev.exists
    have h3 := hn.car.closed
    rw [hn.back] at h3
    rw [h3]; rintro ⟨x, hx, e⟩
    exact mv_ne (hn.car.reg hx).2.1 e
  refine ⟨(Zo Z c).closedᶜ, (band_closed _).isOpen_compl, h0, fun x hx hxO => ?_⟩
  refine le_trans ?_ (min_le_left κ (1 / 2))
  rcases hx with hx | hx
  · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    rcases T.dich hc hC with h2 | h2
    · exact absurd (Or.inl (mem_iUnion₂.2 ⟨C, (T.disk_out hc hfin).2 ⟨hC, h2⟩, hxC⟩)) hxO
    · refine dom_le (disk_open hC) (hF.disk_half hC) hκ' ((min_le_right _ _).trans_lt (by norm_num)) (fun w hw => ?_) x (subset_closure hxC)
      rcases front_cases hC hw with rfl | rfl | ⟨s, h3⟩
      · exact hsm .left _ (prec_trans (hC.2.2.1 _) (h2 _))
      · exact hsm .left _ (h2 _)
      · exact hsm s _ (prec_trans ((mem_arc (h.simple s) (hC.2.2.1 s)).1 (open_sub _ h3)).2 (h2 s))
  · obtain ⟨s, h2⟩ := of_rim hx
    rcases prec_total (contact_on s hc) h2 with h3 | h3
    · exact absurd (Or.inr ((out_rim T hc hfin).2 ⟨s, h3⟩)) hxO
    · exact hsm s _ h3

omit h in
theorem _root_.IGBlueprint.Lib.N49_5Fin.disk_siz {u : ℂ} {x : Sph} (h0 : x ≠ pt 0) : ‖value (coverDisk u x)‖ = siz x := by
  rw [N59_2Fin.coverDisk_ex u h0, N59_2Fin.value_pt, norm_mul, siz_eq h0]
  have : ‖cis (2 * u.arg)‖ = 1 := by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * u.arg)
  rw [this, one_mul]

/-- The cover is continuous on the band. -/
theorem cov_on (hF : Fof Z X) : ContinuousOn (coverDisk u) Z.closed := by
  intro x hx
  by_cases h0 : x = pt 0
  · subst h0
    intro N hN
    rw [cov_zero] at hN
    obtain ⟨κ, hκ, h1⟩ := Metric.mem_nhds_iff.1 (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.preimage_mem_nhds hN)
    obtain ⟨O, hO, hO0, h2⟩ := h.small_near hF (half_pos hκ)
    refine mem_map.2 (mem_of_superset (inter_mem_nhdsWithin _ (hO.mem_nhds hO0)) fun y hy => ?_)
    by_cases h3 : y = pt 0
    · rw [mem_preimage, h3, cov_zero]; exact mem_of_mem_nhds hN
    · have h4 := h2 y hy.1 hy.2
      have h5 := disk_siz (u := u) h3
      rw [mem_preimage, N59_2Fin.coverDisk_ex u h3]
      rw [N59_2Fin.coverDisk_ex u h3, N59_2Fin.value_pt] at h5
      exact h1 (by rw [mem_ball_zero_iff, h5]; linarith)
  · exact (cov_cont u h0).continuousWithinAt

omit h in
theorem disk_time (hF : Fof Z X) {C : Chamber} (hC : C ∈ Z.disks) {c : Sph} (hc : c ∈ Z.contacts) (h1 : (Z .left).firstTime {c} < (Z .left).firstTime {C.enter}) :
    ∀ s, (Z s).precedes c C.leave :=
  (hF.toCof.two.dich hc hC).resolve_right fun h2 => absurd h1 (not_lt.2 (h2 .left).2.2)

omit h in
/-- A disk seen by a late band. -/
theorem _root_.IGBlueprint.Lib.N49_5Fin.Lc.disk {u v : ℂ} {μ : ℝ} {Z : BankPair} {X : Curve} {B : BankPair} {X' : Curve} {c : Sph} (L : Lc u v μ Z X B X' c)
    {C : Chamber} (hC : C ∈ (Zo Z c).disks) : ∃ C' ∈ (Zo B (mv u v c)).disks, C'.image (mv v u) = C := by
  have h1 := L.car.disks
  rw [L.back] at h1; rw [h1] at hC; exact hC

/-- **The limit band occupies the cover.** -/
theorem occ (hF : Fof Z X) (ho : ∀ n, (B n).occupiedAt (v n) (X' n)) (hi : ∀ s, (Z s).interiorStart) : Z.occupiedAt u X := by
  have hO := hF.band
  have hP := pre_of_ordered hO
  have T := hF.toCof.two
  have hcont := h.cov_on hF
  have ent : ∀ {C}, C ∈ Z.disks → 0 < (Z .left).firstTime {C.enter} := fun {C} hC =>
    hF.toCof.time_pos (s := .left) hC.1.1 (hF.toCof.leave_ne hC)
  -- the covers match
  have hcov : ∀ {n μ c}, 0 < μ → μ ≤ 1 → Lc u (v n) μ Z X (B n) (X' n) c → ∀ x' ∈ (Zo (B n) (mv u (v n) c)).closed, ∀ y' ∈ (Zo (B n) (mv u (v n) c)).closed,
      coverDisk u (mv (v n) u x') = coverDisk u (mv (v n) u y') → coverDisk (v n) x' = coverDisk (v n) y' := fun {n μ c} hμ hμ1 L x' hx' y' hy' e => by
    have n3 := L.n2.mono (h.hv n) (show μ / 8 ≤ μ by linarith) hμ1
    have h1 : coverOut u (mv (v n) u x') = coverOut u (mv (v n) u y') := congrArg (toOut u) e
    rw [cover_mv (h.hv n) h.hu n3 (L.car.reg hx'), cover_mv (h.hv n) h.hu n3 (L.car.reg hy')] at h1
    have hx0 := (L.car.reg hx').2.1
    have hy0 := (L.car.reg hy').2.1
    rw [N59_2Fin.coverDisk_ex _ hx0, N59_2Fin.coverDisk_ex _ hy0, (N59_2Fin.coverOut_eq_iff (h.hv n) hx0 hy0).1 h1]
  have hfin := fun {c} (f : Fine Z X c) => (hF.toCof.hd f.good).fin
  refine ⟨⟨hO, N57_2Fin.Is.fill ⟨hO, hF.sub, fun C hC => hF.disk_half hC⟩, hF.sub, fun C hC => hF.disk_half hC⟩, hcont, ?_, fun C hC => ?_, fun z hz _ _ => ?_, hi, fun t ht => ?_⟩
  · intro x hx y hy e
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 hy
    obtain ⟨c, hc, c0, c1, hct, -, -⟩ := h.front hF (lt_min (ent hC) (ent hD))
    have f := h.fine_c hc c0 c1
    obtain ⟨μ, hμ, hμ1, hev⟩ := h.late_c hc c0 c1
    obtain ⟨n, L⟩ := hev.exists
    obtain ⟨C', hC', rfl⟩ := L.disk ((T.disk_out hc (hfin f)).2 ⟨hC, disk_time hF hC hc ((hct _).trans_le (min_le_left _ _))⟩)
    obtain ⟨D', hD', rfl⟩ := L.disk ((T.disk_out hc (hfin f)).2 ⟨hD, disk_time hF hD hc ((hct _).trans_le (min_le_right _ _))⟩)
    obtain ⟨x', hx', rfl⟩ := hxC
    obtain ⟨y', hy', rfl⟩ := hyD
    have T' := two_of (pre_of_ordered (h.bd n).ord)
    have m : ∀ {C'}, C' ∈ (Zo (B n) (mv u (v n) c)).disks → C' ∈ (B n).disks := fun hC' => ((T'.disk_out L.mem ((h.bd n).hf L.ne)).1 hC').1
    have h2 := hcov hμ hμ1 L x' (Or.inl (mem_iUnion₂.2 ⟨C', hC', hx'⟩)) y' (Or.inl (mem_iUnion₂.2 ⟨D', hD', hy'⟩)) e
    rw [(ho n).2.2.1 (mem_iUnion₂.2 ⟨_, m hC', hx'⟩) (mem_iUnion₂.2 ⟨_, m hD', hy'⟩) h2]
  · have hU := disk_open hC
    have hUh := hF.disk_half hC
    refine comp_of ((disk_conn hC).image _ (hcont.mono fun x hx => Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩))) (cov_open u hU hUh) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨cov_disc u (hUh hx), ?_⟩
      rintro ⟨q, hq, e⟩
      by_cases hq0 : q = pt 0
      · rw [hq0, cov_zero] at e; exact cov_ne u (N57_2Fin.half_ne (hUh hx)) e.symm
      obtain ⟨s, hs⟩ := of_rim hq
      obtain ⟨c, hc, c0, c1, hct, -, -⟩ := h.front hF (lt_min (ent hC) (h.time_pos hs hq0))
      have f := h.fine_c hc c0 c1
      obtain ⟨μ, hμ, hμ1, hev⟩ := h.late_c hc c0 c1
      obtain ⟨n, L⟩ := hev.exists
      obtain ⟨C', hC', rfl⟩ := L.disk ((T.disk_out hc (hfin f)).2 ⟨hC, disk_time hF hC hc ((hct _).trans_le (min_le_left _ _))⟩)
      have hqs : q ∈ (Zo Z c s).trace := by
        rw [(T.tail hc (hfin f) s).2.2.2.1]; exact ⟨contact_on s hc, hs, ((hct s).trans_le (min_le_right _ _)).le⟩
      have hb := L.car.bank s
      rw [L.back] at hb
      have n3 := L.n2.mono (h.hv n) (show μ / 8 ≤ μ by linarith) hμ1
      rw [← hb, N54_1Fin.trace_map_on ((mv_cont (h.hv n) n3).mono ((walk_closed s).trans L.car.reg))] at hqs
      obtain ⟨q', hq', rfl⟩ := hqs
      obtain ⟨x', hx', rfl⟩ := hx
      have T' := two_of (pre_of_ordered (h.bd n).ord)
      have h2 := hcov hμ hμ1 L x' (Or.inl (mem_iUnion₂.2 ⟨C', hC', hx'⟩)) q' (walk_closed s hq') e.symm
      obtain ⟨z, hz, hz2⟩ := (ho n).2.2.2.1 C' ((T'.disk_out L.mem ((h.bd n).hf L.ne)).1 hC').1
      have h3 : coverDisk (v n) x' ∈ connectedComponentIn (disc \ coverDisk (v n) '' (B n).rim) z := by rw [← hz2]; exact ⟨x', hx', rfl⟩
      obtain ⟨r, h4⟩ := (out_rim T' L.mem ((h.bd n).hf L.ne)).1 (rim_of hq')
      exact (connectedComponentIn_subset _ _ h3).2 ⟨q', rim_of h4.2.1, h2.symm⟩
    · have hcl := disk_closed hC
      have h1 : closure (coverDisk u '' C.U) ⊆ coverDisk u '' closure C.U :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hcl)).isClosed
      refine h1.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ C.U
      · exact Or.inl ⟨x, hxU, rfl⟩
      · exact Or.inr ⟨x, front_rim hC (by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩), rfl⟩
  · obtain ⟨a, ha⟩ := encard_eq_one.1 (hP.once z hz)
    have h1 : X.firstTime {z} ∈ X.times z := ⟨first_mem _ _, first_run (rim_trace hP (Or.inl hz.1))⟩
    rw [ha] at h1 ⊢; rw [mem_singleton_iff.1 h1]
  · obtain ⟨c, hc, c0, -, hct, -, -⟩ := h.front hF ht.1
    exact ⟨c, ⟨_, ⟨h.time_pos hc.1 c0, hct .left⟩, first_run hc.1⟩, hc⟩

end Seq

end IGBlueprint.Lib.N49_5Fin
