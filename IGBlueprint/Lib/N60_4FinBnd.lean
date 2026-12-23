import IGBlueprint.Lib.N60_4FinDsk
import IGBlueprint.Lib.N47_2FinCovCls

/-!
# Node 60.4: `LimitStep`

`cover_disk`: every disk of a late band with an early entrance is in a disk of the pair `Z` with the same entrance: it is that disk, or `Z` has a
last disk at the end. From this the clauses of a band follow for `Z` (`pre`), and the closed band is the filled path (`closed_fill`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_mono first_run prec_iff contact_on contact_of disk_ne open_sub part_arc edge_free edge_unique frontier_eq_rim isClosed_fill subset_fill Pre ordered_of trace_between compl_fill fill_eq disk_closed)

local notation "I" => unitInterval

variable {X : Curve} {Z : BankPair} {W : ℕ → BankPair} {σ : ℕ → ℝ} {K t : ℝ} {s : Side} {x y z e : Sph} {C D : Chamber} {n m : ℕ}

namespace Lim

variable (L : Lim K X Z σ W)
include L

theorem start_on : X.start ∈ Z.contacts := ⟨(L.walk .left).2.2 ▸ run_mem _ mem1, (L.walk .right).2.2 ▸ run_mem _ mem1⟩
theorem end_con : X.finish ∈ Z.contacts := ⟨L.end_on _, L.end_on _⟩
theorem start_ne : X.start ≠ X.finish := fun e => L.fresh.ne le_rfl one_pos e
theorem con_trace (hz : z ∈ Z.contacts) : z ∈ X.trace := L.bk.sub hz.1

/-- Either a contact is visited after `t`, before the end, or there is a last contact. -/
theorem last_or (ht : 0 ≤ t) (ht1 : t < 1) : (∃ q ∈ Z.contacts, t < ft X q ∧ q ≠ X.finish) ∨
    ∃ e ∈ Z.contacts, e ≠ X.finish ∧ ft X e ≤ t ∧ ∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ ft X e := by
  by_cases h : ∃ q ∈ Z.contacts, t < ft X q ∧ q ≠ X.finish
  · exact Or.inl h
  push Not at h
  right
  have hall : ∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ t := fun w hw hn => by
    by_contra h1; exact hn (h w hw (not_le.1 h1))
  have hK : IsCompact {r ∈ Icc 0 t | X.run r ∈ Z.contacts} := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (((N9_8.isClosed_trace _).inter (N9_8.isClosed_trace _)).preimage (N17_2Window.continuous_run X))) fun r h => h.1
  have hne : ∀ r ∈ Icc 0 t, X.run r ≠ X.finish := fun r hr => L.fresh.ne hr.1 (hr.2.trans_lt ht1)
  obtain ⟨r, ⟨hr, hrc⟩, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨le_rfl, ht⟩, L.start_on⟩
  have hft : ∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ r := fun w hw hn =>
    hmax ⟨⟨(ft_mem X w).1, hall w hw hn⟩, by rw [first_run (L.con_trace hw)]; exact hw⟩
  have h2 : ft X (X.run r) = r := by
    refine le_antisymm (hft _ hrc (hne r hr)) ?_
    have h3 := (once_time L hrc (hne r hr)) r ⟨⟨hr.1, hr.2.trans ht1.le⟩, rfl⟩
    exact h3.le
  exact ⟨_, hrc, hne r hr, h2.le.trans hr.2, fun w hw hn => h2.symm ▸ hft w hw hn⟩
where
  /-- A contact is visited once. -/
  once_time {X : Curve} {Z : BankPair} {W : ℕ → BankPair} {σ : ℕ → ℝ} {K : ℝ} (L : Lim K X Z σ W) {z : Sph} (hz : z ∈ Z.contacts)
      (hn : z ≠ X.finish) : ∀ r ∈ X.times z, r = ft X z := by
    rintro r ⟨hr, e⟩
    have hzX := L.con_trace hz
    have hr1 : r < 1 := hr.2.lt_of_ne fun h => hn (by rw [← e, h]; rfl)
    have hle : ft X z ≤ r := N4_1.firstTime_le hr (by rw [e]; exact mem_singleton _)
    obtain ⟨n, h1, h2⟩ := ((L.same r hr1).and (L.contact_same hr1)).exists
    have hc := (h2 z hzX hle).2 hz
    have hv := (L.band n).1.2.2.2.2.2.2.2.2.1 z hc
    obtain ⟨a, ha⟩ := Set.encard_eq_one.1 hv
    have key : ∀ q ∈ I, q ≤ σ n → X.run q = z → q / σ n = a := fun q hq hqs hqz => by
      have hm : q / σ n ∈ I := ⟨div_nonneg hq.1 (L.pos n).le, (div_le_one (L.pos n)).2 hqs⟩
      have : q / σ n ∈ (X.part 0 (σ n)).times z := ⟨hm, by
        rw [N17_1Fin.part_run X (L.mem n) hm, mul_div_cancel₀ _ (L.pos n).ne', hqz]⟩
      rw [ha] at this; exact this
    have k1 := key r hr h1.1.le e
    have k2 := key _ (ft_mem X z) (hle.trans h1.1.le) (first_run hzX)
    exact (div_left_inj' (L.pos n).ne').1 (k1.trans k2.symm)

/-- **Every disk of a late band with an early entrance is in a disk of `Z`.** -/
theorem cover_disk (ht : 0 ≤ t) (ht1 : t < 1) : ∀ᶠ n in atTop, ∀ C ∈ (W n).disks, ft X C.enter ≤ t →
    ∃ D ∈ Z.disks, D.enter = C.enter ∧ C.U ⊆ D.U ∧ ft X C.leave ≤ ft X D.leave := by
  rcases L.last_or ht ht1 with ⟨q, hq, h1, h2⟩ | ⟨e, he, hep, het, hlast⟩
  · have hq1 := L.ft_lt (L.con_trace hq) h2
    filter_upwards [L.stable hq1, L.contact_same hq1] with n h3 h4 C hC hCt
    have h5 := (L.bkn n).free hC ((h4 q (L.con_trace hq) le_rfl).2 hq) (hCt.trans_lt h1)
    exact ⟨C, (h3 C h5).1 hC, rfl, Subset.rfl, le_rfl⟩
  · obtain ⟨D, hD, hDe, hDl, -, -, -, hD2⟩ := L.last_disk he hep hlast
    filter_upwards [L.stable ht1, L.contact_same ht1, hD2] with n h3 h4 h5 C hC hCt
    rcases le_or_gt (ft X C.leave) t with h6 | h6
    · exact ⟨C, (h3 C h6).1 hC, rfl, Subset.rfl, le_rfl⟩
    have hCX := (L.bkn n).sub hC.1.1
    have hCe : C.enter = e := by
      refine ft_inj hCX (L.con_trace he) (le_antisymm (hlast _ ((h4 _ hCX hCt).1 hC.1) fun e' => ?_) ?_)
      · rw [e', L.fin1] at hCt; linarith
      · by_contra h
        exact ((L.bkn n).free hC ((h4 e (L.con_trace he) het).2 he) (not_le.1 h)).not_gt (het.trans_lt h6)
    exact ⟨D, hD, by rw [hDe, hCe], h5 C hC hCe, by rw [hDl, L.fin1]; exact (ft_mem X _).2⟩

/-- A disk of `Z` is a disk of the late bands, or it is the last disk. -/
theorem disk_or (hD : D ∈ Z.disks) : (ft X D.leave < 1 ∧ ∀ᶠ n in atTop, D ∈ (W n).disks) ∨
    (D.leave = X.finish ∧ D.enter ≠ X.finish ∧ (∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ ft X D.enter) ∧ D.covered X ∧
      D.U ⊆ planarFill X.trace ∧ ∀ y ∈ D.U, ∀ᶠ n in atTop, ∃ C ∈ (W n).disks, C.enter = D.enter ∧ y ∈ C.U) := by
  by_cases h : D.leave = X.finish
  · right
    have hne : D.enter ≠ X.finish := fun e => disk_ne hD (h.trans e.symm)
    have hlast : ∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ ft X D.enter := fun w hw hn => by
      by_contra h1
      have h2 := L.bk.free hD hw (not_le.1 h1)
      rw [h, L.fin1] at h2
      exact h2.not_gt (L.ft_lt (L.con_trace hw) hn)
    obtain ⟨E, hE, hEe, hEl, h3, h4, h5, -⟩ := L.last_disk hD.1 hne hlast
    obtain ⟨z, hz, hz1, hz2⟩ := L.mid_point hD.1 hne .left
    have hz3 := L.ft_lt (L.bk.sub hz) hz2
    have : D = E := edge_unique (s := .left) L.bk.simple L.bk.order hD hE
      ((L.bk.mem_edge hD).2 ⟨hz, hz1, by rw [h, L.fin1]; exact hz3⟩)
      ((L.bk.mem_edge hE).2 ⟨hz, by rw [hEe]; exact hz1, by rw [hEl, L.fin1]; exact hz3⟩)
    subst this
    exact ⟨h, hne, hlast, h3, h4, h5⟩
  · have h1 := L.ft_lt (L.con_trace hD.2.1) h
    exact Or.inl ⟨h1, by filter_upwards [L.stable h1] with n hn using (hn D le_rfl).2 hD⟩

theorem z_prior (hC : C ∈ Z.disks) (hD : D ∈ Z.disks) (h : C ≠ D) : ft X C.leave ≤ ft X D.enter ∨ ft X D.leave ≤ ft X C.enter := by
  rcases le_or_gt (ft X C.leave) (ft X D.enter) with h1 | h1
  · exact Or.inl h1
  rcases le_or_gt (ft X D.leave) (ft X C.enter) with h2 | h2
  · exact Or.inr h2
  -- no contact is inside a disk: the entrances agree
  exfalso
  have he : C.enter = D.enter := by
    refine ft_inj (L.con_trace hC.1) (L.con_trace hD.1) (le_antisymm ?_ ?_)
    · by_contra h3; exact (L.bk.free hD hC.1 (not_le.1 h3)).not_gt h2
    · by_contra h3; exact (L.bk.free hC hD.1 (not_le.1 h3)).not_gt h1
  have hl : C.leave = D.leave := by
    refine ft_inj (L.con_trace hC.2.1) (L.con_trace hD.2.1) (le_antisymm ?_ ?_)
    · exact L.bk.free hC hD.2.1 (he ▸ L.bk.lt hD)
    · exact L.bk.free hD hC.2.1 (he ▸ L.bk.lt hC)
  obtain ⟨t, ht, -⟩ : ∃ t ∈ (Z.across C .left).openTrace, True := ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, trivial⟩
  refine h (edge_unique (s := .left) L.bk.simple L.bk.order hC hD ht ((L.bk.mem_edge hD).2 ?_))
  have := (L.bk.mem_edge hC).1 ht
  rwa [he, hl] at this

/-- **The clauses of a band.** -/
theorem pre : Pre Z Z.disks X := by
  have hfin : ∀ {z}, z ∈ X.trace → z ∉ Z.contacts → ft X z < 1 := fun hz hn => L.ft_lt hz fun e => hn (e ▸ L.end_con)
  refine ⟨L.walk, L.bk.order, fun c hc hsub => ?_, fun s z ⟨hz, hzc⟩ => ?_, fun C hC B hB hCB => ?_, ⟨fun C hC => ?_, fun C hC D hD h => ?_, ?_⟩,
    L.back, fun C hC B hB _ => ?_, fun z hz => ?_, fun z ⟨hz, hzc⟩ => ?_, Subset.rfl⟩
  · -- no arc in the contacts
    obtain ⟨a, b, ha, hab, hb, hout⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ r ∈ Icc a b, c.run r ≠ X.finish := by
      by_cases h : ∃ r ∈ Icc (0 : ℝ) (1 / 2), c.run r = X.finish
      · obtain ⟨r, hr, e⟩ := h
        exact ⟨3 / 4, 1, by norm_num, by norm_num, le_rfl, fun r' hr' e' => by
          have := hc ⟨by linarith [hr'.1], hr'.2⟩ ⟨hr.1, hr.2.trans (by norm_num)⟩ (e'.trans e.symm)
          linarith [hr'.1, hr.2]⟩
      · push Not at h
        exact ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, h⟩
    have hd := part_arc hc (l := a) (e := b) ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
    have htr : (c.part a b).trace = c.run '' Icc a b := N15_1.trace_part c ha hab.le hb
    have hK : IsClosed (c.run '' Icc a b) := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
    obtain ⟨ρ, hρ, h1⟩ := late_time X hK.isOpen_compl (by rintro ⟨r, hr, e⟩; exact hout r hr e)
    obtain ⟨n, hn⟩ := (L.contact_same hρ.2).exists
    refine (L.band n).1.2.2.1 _ hd.simple fun z hz => ?_
    rw [htr] at hz
    have hzc : z ∈ Z.contacts := hsub (image_mono (Icc_subset_Icc ha hb) hz)
    refine (hn z (L.con_trace hzc) ?_).2 hzc
    by_contra h2
    exact h1 ⟨_, ⟨(not_le.1 h2).le, (ft_mem X z).2⟩, first_run (L.con_trace hzc)⟩ hz
  · -- the edges
    have hzX := L.bk.sub hz
    have ht := hfin hzX hzc
    have hex : ∃ D ∈ Z.disks, z ∈ (Z.across D s).openTrace := by
      obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((L.cover_disk (ft_mem X z).1 ht).and (L.same _ ht)).and (L.contact_same ht)).exists
      obtain ⟨C, ⟨hC, hzC⟩, -⟩ := (L.band n).1.2.2.2.1 s z ⟨(h2.2 s z hzX le_rfl).2 hz, fun h => hzc ((h3 z hzX le_rfl).1 h)⟩
      obtain ⟨-, a1, a2⟩ := ((L.bkn n).mem_edge hC).1 hzC
      obtain ⟨D, hD, h4, -, h5⟩ := h1 C hC a1.le
      exact ⟨D, hD, (L.bk.mem_edge hD).2 ⟨hz, by rw [h4]; exact a1, a2.trans_le h5⟩⟩
    obtain ⟨D, hD, h⟩ := hex
    exact ⟨D, ⟨hD, h⟩, fun B hB => edge_unique L.bk.simple L.bk.order hB.1 hD hB.2 h⟩
  · -- disjoint disks
    have hlast2 : ∀ {A B : Chamber}, A ∈ Z.disks → B ∈ Z.disks → A.leave = X.finish → B.leave = X.finish →
        (∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ ft X A.enter) → A = B := fun {A B} hA hB h1 h2 h3 => by
      by_contra hne
      have hBe : B.enter ≠ X.finish := fun e => disk_ne hB (h2.trans e.symm)
      have hAe : A.enter ≠ X.finish := fun e => disk_ne hA (h1.trans e.symm)
      rcases L.z_prior hA hB hne with h | h
      · rw [h1, L.fin1] at h; exact h.not_gt (L.ft_lt (L.con_trace hB.1) hBe)
      · rw [h2, L.fin1] at h; exact h.not_gt (L.ft_lt (L.con_trace hA.1) hAe)
    have hmix : ∀ {A B : Chamber}, A ∈ Z.disks → B ∈ Z.disks → ft X A.leave < 1 → (∀ᶠ n in atTop, A ∈ (W n).disks) → B.leave = X.finish →
        (∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ ft X B.enter) →
        (∀ y ∈ B.U, ∀ᶠ n in atTop, ∃ C ∈ (W n).disks, C.enter = B.enter ∧ y ∈ C.U) → Disjoint A.U B.U := fun {A B} hA hB h1 h2 h3 h4 h5 =>
      disjoint_left.2 fun y hyA hyB => by
        obtain ⟨n, k1, D, hD, k2, k3⟩ := (h2.and (h5 y hyB)).exists
        refine disjoint_left.1 ((L.band n).1.2.2.2.2.1 A k1 D hD fun e => ?_) hyA k3
        have k4 := h4 _ hA.2.1 fun e' => by rw [e', L.fin1] at h1; exact lt_irrefl _ h1
        rw [e, ← k2] at k4
        exact k4.not_gt ((L.bkn n).lt hD)
    rcases L.disk_or hC with ⟨a1, a2⟩ | ⟨a1, a2, a3, -, -, a4⟩ <;> rcases L.disk_or hB with ⟨b1, b2⟩ | ⟨b1, b2, b3, -, -, b4⟩
    · obtain ⟨n, h1, h2⟩ := (a2.and b2).exists
      exact (L.band n).1.2.2.2.2.1 C h1 B h2 hCB
    · exact hmix hC hB a1 a2 b1 b3 b4
    · exact (hmix hB hC b1 b2 a1 a3 a4).symm
    · exact absurd (hlast2 hC hB a1 b1 a3) hCB
  · -- the path in a disk
    obtain ⟨f, hf, -⟩ := hC.2.2.2
    refine ⟨⟨f ∘ exchange, N15_7Fin.chart_exchange hf⟩, ?_⟩
    rcases L.disk_or hC with ⟨a1, a2⟩ | ⟨-, -, -, a4, -⟩
    · obtain ⟨n, h1⟩ := a2.exists
      have hlt := L.bk.lt hC
      have hp : (C.piece X).trace = X.run '' Icc (ft X C.enter) (ft X C.leave) :=
        trace_between ⟨L.con_trace hC.1, L.con_trace hC.2.1, hlt.le⟩
      exact ⟨L.con_trace hC.1, L.con_trace hC.2.1, hlt, by rw [hp]; exact L.d_close h1, by rw [hp]; exact L.d_front h1⟩
    · exact a4
  · exact L.z_prior hC hD h
  · intro u v hu huv hv
    obtain ⟨m, hm1, hm2⟩ := exists_between huv
    have hm : m < 1 := hm2.trans_le hv
    obtain ⟨n, h1, h2⟩ := ((L.cover_disk (hu.trans hm1.le) hm).and (L.same m hm)).exists
    obtain ⟨C, hC, r, hr, hr'⟩ := (L.band n).1.2.2.2.2.2.1.2.2 (u / σ n) (m / σ n) (div_nonneg hu (L.pos n).le)
      (div_lt_div_of_pos_right hm1 (L.pos n)) ((div_le_one (L.pos n)).2 h2.1.le)
    have k1 : ft X C.enter < σ n * r := by
      rw [L.ft_cut (L.d_in hC).1]; exact mul_lt_mul_of_pos_left hr'.1 (L.pos n)
    have k2 : σ n * r < ft X C.leave := by
      rw [L.ft_cut (L.d_in hC).2]; exact mul_lt_mul_of_pos_left hr'.2 (L.pos n)
    have k3 : u < σ n * r := by have := hr.1; rw [div_lt_iff₀ (L.pos n)] at this; linarith
    have k4 : σ n * r < m := by have := hr.2; rw [lt_div_iff₀ (L.pos n)] at this; linarith
    obtain ⟨D, hD, h4, -, h5⟩ := h1 C hC (k1.trans k4).le
    exact ⟨D, hD, σ n * r, ⟨k3, k4.trans hm2⟩, by show X.firstTime {D.enter} < _; rw [h4]; exact k1, k2.trans_le h5⟩
  · show ft X C.leave ≤ ft X B.enter ↔ _
    exact (L.bk.prec hB.1.1 hC.2.1.1).symm
  · by_cases h : z = X.finish
    · subst h
      show (X.times X.finish).encard = 1
      rw [L.fresh.once]; exact Set.encard_singleton _
    · refine Set.encard_eq_one.2 ⟨ft X z, Subset.antisymm (fun r hr => last_or.once_time L hz h r hr) ?_⟩
      rintro _ rfl
      exact ⟨ft_mem X z, first_run (L.con_trace hz)⟩
  · -- the times of the other points
    have hcl : IsCompact (X.times z) := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_singleton.preimage (N17_2Window.continuous_run X))) fun r hr => hr.1
    have hft : ft X z ∈ X.times z := ⟨ft_mem X z, first_run hz⟩
    obtain ⟨T, hT, hmax⟩ := hcl.exists_isGreatest ⟨_, hft⟩
    have hT1 : T < 1 := hT.1.2.lt_of_ne fun h => hzc (by rw [← hT.2, h]; exact L.end_con)
    have hex : ∃ D ∈ Z.disks, z ∈ closure D.U ∧ X.times z ⊆ D.interval X := by
      obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((L.cover_disk hT.1.1 hT1).and (L.same _ hT1)).and (L.contact_same hT1)).exists
      have hin : ∀ r ∈ X.times z, r / σ n ∈ (X.part 0 (σ n)).times z := fun r hr => by
        have hm : r / σ n ∈ I := ⟨div_nonneg hr.1.1 (L.pos n).le, (div_le_one (L.pos n)).2 ((hmax hr).trans h2.1.le)⟩
        exact ⟨hm, by rw [N17_1Fin.part_run X (L.mem n) hm, mul_div_cancel₀ _ (L.pos n).ne', hr.2]⟩
      obtain ⟨C, ⟨hC, a1, a2⟩, -⟩ := (L.band n).1.2.2.2.2.2.2.2.2.2.1 z
        ⟨⟨_, (hin _ hft).1, (hin _ hft).2⟩, fun h => hzc ((h3 z hz (hmax hft)).1 h)⟩
      have a3 : ∀ r ∈ X.times z, ft X C.enter ≤ r ∧ r ≤ ft X C.leave := fun r hr => by
        obtain ⟨b1, b2⟩ := a2 (hin r hr)
        rw [L.ft_cut (L.d_in hC).1, L.ft_cut (L.d_in hC).2]
        exact ⟨by rwa [le_div_iff₀ (L.pos n), mul_comm] at b1, by rwa [div_le_iff₀ (L.pos n), mul_comm] at b2⟩
      obtain ⟨D, hD, h4, h5, h6⟩ := h1 C hC (a3 T hT).1
      refine ⟨D, hD, closure_mono h5 a1, fun r hr => ⟨?_, (a3 r hr).2.trans h6⟩⟩
      show X.firstTime {D.enter} ≤ r
      rw [h4]; exact (a3 r hr).1
    obtain ⟨D, hD, h1, h2⟩ := hex
    refine ⟨D, ⟨hD, h1, h2⟩, fun B ⟨hB, _, b2⟩ => ?_⟩
    by_contra hne
    have k1 := h2 hft
    have k2 := b2 hft
    have k3 := L.con_trace hB.2.1
    have k4 := L.con_trace hD.2.1
    rcases L.z_prior hB hD hne with h | h
    · exact hzc (ft_inj hz k3 (le_antisymm k2.2 (h.trans k1.1)) ▸ hB.2.1)
    · exact hzc (ft_inj hz k4 (le_antisymm k1.2 (h.trans k2.1)) ▸ hD.2.1)

end Lim

end IGBlueprint.Lib.N60_4Fin
