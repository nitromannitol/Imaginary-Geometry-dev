import IGBlueprint.Lib.N60_4FinLim

/-!
# Node 60.4: the last disk of the limit

`last_disk`: let `e` be the last contact of the limit walks before the end `p`. For late cuts there is one disk of the band with the entrance
`e`. These disks increase, and off a neighbourhood of `p` they do not change. Their union is the region between the two limit walks from `p` to
`e`, and it is a disk of the pair `Z`. The sides are right because a piece of an edge next to `e` is common to the disk and the union.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_mono first_run prec_iff contact_on contact_of disk_ne open_sub part_arc between_arc edge_free frontier_eq_rim front_cases across_open frontier_local same_side real_cl isClosed_fill)

local notation "I" => unitInterval

variable {X : Curve} {Z : BankPair} {W : ℕ → BankPair} {σ : ℕ → ℝ} {K t : ℝ} {s : Side} {x y z e : Sph} {C D : Chamber} {n m : ℕ}
  {V : BankPair} {Y : Curve}

/-- A connected set in the interior of the filled path which meets a disk lies in it. -/
theorem into_disk (hZ : V.bandLaw K Y) (hC : C ∈ V.disks) {A : Set Sph} (hA : IsPreconnected A) (h : A ⊆ interior (planarFill Y.trace))
    (hm : (A ∩ C.U).Nonempty) : A ⊆ C.U := by
  have hop : ∀ D ∈ V.disks, IsOpen D.U := fun D hD => by obtain ⟨m, hm, -⟩ := hD.2.2.2; exact hm.1.1.1.2.1.1
  have hFo : interior (planarFill Y.trace) ⊆ V.occupied := fun w hw => by
    have h1 : w ∈ V.closed := hZ.2.1 ▸ interior_subset hw
    refine h1.resolve_right fun h2 => ?_
    rw [← frontier_eq_rim hZ] at h2
    exact h2.2 hw
  refine hA.subset_left_of_subset_union (hop C hC) (v := ⋃ D ∈ V.disks \ {C}, D.U) (isOpen_biUnion fun D hD => hop D hD.1) ?_
    (fun v hv => ?_) hm
  · exact disjoint_iUnion₂_right.2 fun D hD => hZ.1.2.2.2.2.1 C hC D hD.1 fun e => hD.2 e.symm
  · obtain ⟨D, hD, hvD⟩ := mem_iUnion₂.1 (hFo (h hv))
    by_cases e : D = C
    · exact Or.inl (e ▸ hvD)
    · exact Or.inr (mem_biUnion ⟨hD, e⟩ hvD)

theorem disk_open (hC : C ∈ V.disks) : IsOpen C.U := by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.1
theorem disk_conn (hC : C ∈ V.disks) : IsConnected C.U := by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.2

/-- An open set whose frontier is in a disk around `c`, without infinity, is in the disk. -/
theorem in_ball {A : Set Sph} (hA : IsOpen A) (hp : pole ∉ A) {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hf : frontier A ⊆ disk c r) : A ⊆ disk c r := by
  intro z hz
  by_contra h
  exact hp (N14_1.subset_of_frontier (disk_out c hr) hA (fun x hx hx' => hx (hf hx')) ⟨z, h, hz⟩ (disk_pole c r))

/-- Small disks around the end. -/
theorem small_disk (hX : Fresh K X) {O : Set Sph} (hO : IsOpen O) (h : X.finish ∈ O) :
    ∃ c r, 0 < r ∧ disk c r ⊆ O ∧ X.finish ∈ interior (disk c r) := by
  obtain ⟨r, hr, hO⟩ := disk_in (finite_disc hX.fin) hO h
  refine ⟨_, r, hr, hO, ?_⟩
  have := disk_nhds (value X.finish) hr
  rwa [N47_2Fin.pt_value (finite_disc hX.fin)] at this

/-- The data of the last disk: the index `N`, the disks `C` and what holds from `N` on. -/
structure Tail (X : Curve) (Z : BankPair) (W : ℕ → BankPair) (e : Sph) (t₁ : ℝ) (N : ℕ) (C : ℕ → Chamber) : Prop where
  lt : ft X e < t₁
  lt1 : t₁ < 1
  mem : ∀ n, N ≤ n → C n ∈ (W n).disks
  enter : ∀ n, N ≤ n → (C n).enter = e
  leave : ∀ n, N ≤ n → t₁ < ft X (C n).leave
  same : ∀ n, N ≤ n → ∀ s, ∀ z ∈ X.trace, ft X z ≤ t₁ → (z ∈ (W n s).trace ↔ z ∈ (Z s).trace)
  stable : ∀ n, N ≤ n → ∀ C, ft X C.leave ≤ t₁ → (C ∈ (W n).disks ↔ C ∈ Z.disks)
  nest : ∀ n m, N ≤ n → n ≤ m → (C n).U ⊆ (C m).U
  mid : ∀ s, ∃ z ∈ (Z s).trace, ft X e < ft X z ∧ ft X z ≤ t₁

namespace Lim

variable (L : Lim K X Z σ W)
include L

/-- The disks of the late bands are inside the later fills. -/
theorem d_int (hC : C ∈ (W n).disks) (h : n ≤ m) : C.U ⊆ interior (planarFill (X.part 0 (σ m)).trace) :=
  (disk_interior (L.band n) hC).trans (interior_mono (fill_mono (cut_mono (L.pos n).le (L.mono h) (L.lt m).le)))

/-- No point of the limit walks is in a disk of a band. -/
theorem d_off (hC : C ∈ (W n).disks) (hz : z ∈ (Z s).trace) : z ∉ C.U := fun h => by
  by_cases hp : z = X.finish
  · subst hp
    exact not_inside L.fresh (L.pos n).le (L.lt n) ⟨(L.lt n).le, le_rfl⟩ (L.d_int hC le_rfl h)
  · have h1 := (L.back s).1 hz
    obtain ⟨m, hm, hnm⟩ := ((L.same _ (L.ft_lt h1 hp)).and (eventually_ge_atTop n)).exists
    have h2 : z ∈ frontier (planarFill (X.part 0 (σ m)).trace) := by
      rw [frontier_eq_rim (L.band m)]
      have := (hm.2 s z h1 le_rfl).2 hz
      cases s; exacts [Or.inl this, Or.inr this]
    exact h2.2 (L.d_int hC hnm h)

theorem mid_point (he : e ∈ Z.contacts) (hep : e ≠ X.finish) (s : Side) : ∃ z ∈ (Z s).trace, ft X e < ft X z ∧ z ≠ X.finish := by
  obtain ⟨r, hr, rfl⟩ := contact_on s he
  have hr0 : 0 < r := hr.1.lt_of_ne fun h => hep (by rw [← h]; exact (L.walk s).2.1)
  have hr2 : r / 2 ∈ I := ⟨by linarith, by linarith [hr.2]⟩
  refine ⟨_, run_mem _ hr2, lt_of_le_of_ne ((L.bk.prec (run_mem _ hr2) (run_mem _ hr)).1 ((prec_iff (L.walk s).1 hr2 hr).2 (by linarith)))
    fun h => ?_, fun h => ?_⟩
  · have := (L.walk s).1 hr hr2 (ft_inj (L.bk.sub (run_mem _ hr)) (L.bk.sub (run_mem _ hr2)) h)
    linarith
  · have := (L.walk s).1 hr2 mem0 (h.trans (L.walk s).2.1.symm)
    linarith

/-- The exits of the disks with the entrance `e` are late. -/
theorem leave_late (hlast : ∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ ft X e) (ht : t < 1) :
    ∀ᶠ n in atTop, ∀ D ∈ (W n).disks, D.enter = e → t < ft X D.leave := by
  filter_upwards [L.contact_same ht] with n hn D hD hDe
  by_contra h
  have h1 := L.bkn n
  have h2 := (hn _ (h1.sub hD.2.1.1) (not_lt.1 h)).1 hD.2.1
  have h3 := h1.lt hD
  rw [hDe] at h3
  refine (hlast _ h2 fun e' => ?_).not_gt h3
  have h4 := not_lt.1 h
  rw [e', L.fin1] at h4; linarith

theorem exists_tail (he : e ∈ Z.contacts) (hep : e ≠ X.finish) (hlast : ∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ ft X e) :
    ∃ t₁ N C, Tail X Z W e t₁ N C := by
  obtain ⟨zl, hl, hl1, hl2⟩ := L.mid_point he hep .left
  obtain ⟨zr, hr, hr1, hr2⟩ := L.mid_point he hep .right
  have heX : e ∈ X.trace := L.bk.sub he.1
  set t₁ := max (ft X zl) (ft X zr) with ht₁
  have h1 : t₁ < 1 := max_lt (L.ft_lt (L.bk.sub hl) hl2) (L.ft_lt (L.bk.sub hr) hr2)
  obtain ⟨c, r, hr0, hO, hin⟩ := small_disk L.fresh (isOpen_compl_singleton (x := zl)) (fun h => hl2 h.symm)
  have hex := ((L.same _ h1).and ((L.stable h1).and ((L.leave_late hlast h1).and (L.late _ hin)))).and (L.contact_same h1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hex
  have hD : ∀ n, N ≤ n → ∃ D ∈ (W n).disks, D.enter = e := fun n hn => by
    obtain ⟨⟨⟨-, k1⟩, k2, k3, k4⟩, k5⟩ := hN n hn
    have zW : zl ∈ (W n .left).trace := (k1 _ _ (L.bk.sub hl) (le_max_left _ _)).2 hl
    have zc : zl ∉ (W n).contacts := fun h => (hlast _ ((k5 _ (L.bk.sub hl) (le_max_left _ _)).1 h) hl2).not_gt hl1
    obtain ⟨D, ⟨hD, hzD⟩, -⟩ := (L.band n).1.2.2.2.1 .left zl ⟨zW, zc⟩
    obtain ⟨-, a1, a2⟩ := ((L.bkn n).mem_edge hD).1 hzD
    refine ⟨D, hD, ?_⟩
    have hDX := (L.bkn n).sub hD.1.1
    have a3 : D.enter ∈ Z.contacts := (k5 _ hDX (a1.le.trans (le_max_left _ _))).1 hD.1
    have a4 : e ∈ (W n).contacts := (k5 _ heX (hl1.le.trans (le_max_left _ _))).2 he
    refine ft_inj hDX heX (le_antisymm (hlast _ a3 fun e' => ?_) ?_)
    · rw [e', L.fin1] at a1; exact ((ft_mem X zl).2.not_gt a1)
    · by_contra h
      exact ((L.bkn n).free hD a4 (not_le.1 h)).not_gt (hl1.trans a2)
  choose! C hC hCe using hD
  refine ⟨t₁, N, C, hl1.trans_le (le_max_left _ _), h1, hC, hCe, fun n hn => (hN n hn).1.2.2.1 _ (hC n hn) (hCe n hn),
    fun n hn => (hN n hn).1.1.2, fun n hn => (hN n hn).1.2.1, fun n m hn hm => ?_, fun s => ?_⟩
  · -- the disks are nested
    have hm' := hn.trans hm
    refine into_disk (L.band m) (hC m hm') (disk_conn (hC n hn)).isPreconnected (L.d_int (hC n hn) hm) ?_
    have hedge : ∀ k, N ≤ k → zl ∈ ((W k).across (C k) .left).openTrace := fun k hk =>
      ((L.bkn k).mem_edge (hC k hk)).2 ⟨((hN k hk).1.1.2 _ _ (L.bk.sub hl) (le_max_left _ _)).2 hl, (hCe k hk).symm ▸ hl1,
        (le_max_left _ _).trans_lt ((hN k hk).1.2.2.1 _ (hC k hk) (hCe k hk))⟩
    obtain ⟨B₁, o1, b1, f1⟩ := edge_near (L.band n).1 (hC n hn) .left
    obtain ⟨B₂, o2, b2, f2⟩ := edge_near (L.band m).1 (hC m hm') .left
    have hzl : zl ∉ disk c r := fun h => hO h rfl
    have hOo : IsOpen (B₁ ∩ B₂ ∩ (disk c r)ᶜ) := (o1.inter o2).inter (disk_isClosed c r).isOpen_compl
    have hcl : zl ∈ closure (C n).U := frontier_subset_closure (across_open (hC n hn) (hedge n hn))
    obtain ⟨q, hq, hqC⟩ := mem_closure_iff.1 hcl _ hOo ⟨⟨b1 (hedge n hn), b2 (hedge m hm')⟩, hzl⟩
    have h2 : q ∈ planarFill (X.part 0 (σ m)).trace \ disk c r := by
      rw [(hN n hn).1.2.2.2.fill _ ⟨L.mono hm, (L.lt m).le⟩]
      exact ⟨interior_subset (L.d_int (hC n hn) le_rfl hqC), hq.2⟩
    have h3 : q ∈ closure (C m).U := by
      have : q ∈ (W m).closed ∩ B₂ := ⟨L.fill_closed m ▸ h2.1, hq.1.2⟩
      rw [f2] at this; exact this.1
    exact mem_closure_iff.1 h3 _ (disk_open (hC n hn)) hqC
  · cases s
    exacts [⟨zl, hl, hl1, le_max_left _ _⟩, ⟨zr, hr, hr1, le_max_right _ _⟩]

variable {t₁ : ℝ} {N : ℕ} {G : ℕ → Chamber} (T : Tail X Z W e t₁ N G)
include T

/-- **The union does not change off a neighbourhood of the end.** -/
theorem tail_off {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hin : X.finish ∈ interior (disk c r)) (hlate : ∀ t < 1, ∀ᶠ n in atTop, ∀ D ∈ (W n).disks, D.enter = e → t < ft X D.leave) :
    ∀ᶠ n in atTop, N ≤ n ∧ (G n).leave ∈ disk c r ∧ ∀ m, N ≤ m → (G m).U \ disk c r ⊆ (G n).U := by
  obtain ⟨ρ, hρ, hρB⟩ := late_time X isOpen_interior hin
  have ht : max t₁ ρ < 1 := max_lt T.lt1 hρ.2
  filter_upwards [eventually_ge_atTop N, L.late _ hin, hlate _ ht] with n hn hL hlv
  have hC := T.mem n hn
  have hlv' := hlv _ hC (T.enter n hn)
  have hB : ∀ u, ρ ≤ u → u ≤ 1 → X.run u ∈ disk c r := fun u h1 h2 => interior_subset (hρB ⟨u, ⟨h1, h2⟩, rfl⟩)
  refine ⟨hn, ?_, fun m hm y hy => ?_⟩
  · rw [← first_run ((L.bkn n).sub hC.2.1.1)]
    exact hB _ ((le_max_right _ _).trans hlv'.le) (ft_mem _ _).2
  rcases le_total m n with h | h
  · exact T.nest m n hm h hy.1
  have hyF : y ∈ interior (planarFill (X.part 0 (σ n)).trace) := by
    refine interior_maximal ?_ ((disk_open (T.mem m hm)).sdiff (disk_isClosed c r)) hy
    rintro w ⟨hw, hwB⟩
    have : w ∈ planarFill (X.part 0 (σ m)).trace \ disk c r := ⟨interior_subset (L.d_int (T.mem m hm) le_rfl hw), hwB⟩
    rw [hL.fill _ ⟨L.mono h, (L.lt m).le⟩] at this
    exact this.1
  have hyo : y ∈ (W n).occupied := by
    have h1 : y ∈ (W n).closed := L.fill_closed n ▸ interior_subset hyF
    refine h1.resolve_right fun h2 => ?_
    rw [← frontier_eq_rim (L.band n)] at h2
    exact h2.2 hyF
  obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 hyo
  by_contra hn'
  have hne : G n ≠ D := fun e' => hn' (e' ▸ hyD)
  rcases L.d_prior hC hD hne with h1 | h1
  · refine hy.2 (in_ball (disk_open hD) (fun h2 => ?_) hr ((L.d_front hD).trans ?_) hyD)
    · exact band_pole (L.band n) (interior_subset (L.d_int hD le_rfl h2))
    · rintro _ ⟨u, hu, rfl⟩
      exact hB u (((le_max_right _ _).trans hlv'.le).trans (h1.trans hu.1)) (hu.2.trans (ft_mem _ _).2)
  · rw [T.enter n hn] at h1
    have h2 : D ∈ (W m).disks := (T.stable m hm D (h1.trans T.lt.le)).2 ((T.stable n hn D (h1.trans T.lt.le)).1 hD)
    refine disjoint_left.1 ((L.band m).1.2.2.2.2.1 _ (T.mem m hm) D h2 fun e' => ?_) hy.1 hyD
    have h3 := T.leave m hm
    rw [e'] at h3
    exact (h1.trans_lt T.lt).not_gt h3

omit L in
/-- The union of the disks. -/
theorem tail_region : IsRegion (⋃ k, (G (N + k)).U) := by
  have hm := fun k => T.mem (N + k) (Nat.le_add_right _ _)
  obtain ⟨q, hq⟩ := (disk_conn (hm 0)).nonempty
  have hq' : ∀ k, q ∈ (G (N + k)).U := fun k => T.nest (N + 0) (N + k) (Nat.le_add_right _ _) (by omega) hq
  exact ⟨isOpen_iUnion fun k => disk_open (hm k), ⟨q, mem_iUnion.2 ⟨0, hq⟩⟩,
    isPreconnected_iUnion ⟨q, mem_iInter.2 hq'⟩ fun k => (disk_conn (hm k)).isPreconnected⟩

end Lim

end IGBlueprint.Lib.N60_4Fin
