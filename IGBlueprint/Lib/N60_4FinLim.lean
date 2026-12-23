import IGBlueprint.Lib.N60_4FinWlk
import IGBlueprint.Lib.N60_4FinJor
import IGBlueprint.Lib.N47_2FinBanGap

/-!
# Node 60.4: the two limit walks and the disks of the late bands

* `Lim K X Z σ W`: the walks `Z` are the limits of the walks of the bands `W n` at the cuts `σ n`.
* Everything on a band is read in the first times `X.firstTime` of the whole path: `Bk`, `mem_edge`, `disk_same`, and the facts `d_lt`,
  `d_prior`, `d_front`, `d_piece`, `d_free` on a disk of a late band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_mono prefix_first first_run prec_iff contact_on contact_of disk_ne open_sub mem_arc arc_split edge_free frontier_eq_rim trace_between)

local notation "I" => unitInterval

variable {X c : Curve} {Z P Q : BankPair} {W : ℕ → BankPair} {σ : ℕ → ℝ} {K t : ℝ} {s : Side} {x y z l e : Sph} {C D : Chamber} {n : ℕ}

/-- The first visit of a point. -/
abbrev ft (X : Curve) (z : Sph) : ℝ := X.firstTime {z}

theorem ft_mem (X : Curve) (z : Sph) : ft X z ∈ I := N4_1.firstTime_mem _ _

theorem ft_inj (hx : x ∈ X.trace) (hy : y ∈ X.trace) (h : ft X x = ft X y) : x = y := by
  rw [← first_run hx, ← first_run hy]; exact congrArg X.run h

/-- Two walks which run backwards on `X`. -/
structure Bk (X : Curve) (P : BankPair) : Prop where
  simple : ∀ s, (P s).Simple
  back : ∀ s, BackwardsOn X (P s)

theorem Bk.sub (h : Bk X P) (hx : x ∈ (P s).trace) : x ∈ X.trace := (h.back s).1 hx

theorem Bk.prec (h : Bk X P) (hx : x ∈ (P s).trace) (hy : y ∈ (P s).trace) : (P s).precedes x y ↔ ft X y ≤ ft X x := by
  rw [(h.back s).2 x hx y hy]; exact ⟨fun h => h.2.2, fun h' => ⟨h.sub hy, h.sub hx, h'⟩⟩

theorem Bk.order (h : Bk X P) : ∀ x ∈ P.contacts, ∀ y ∈ P.contacts, (P .left).precedes x y ↔ (P .right).precedes x y :=
  fun _ hx _ hy => (h.prec hx.1 hy.1).trans (h.prec hx.2 hy.2).symm

/-- The open arc of a walk, read in the first times. -/
theorem Bk.mem_open (h : Bk X P) (hp : (P s).precedes l e) (hne : l ≠ e) :
    z ∈ ((P s).between l e).openTrace ↔ z ∈ (P s).trace ∧ ft X e < ft X z ∧ ft X z < ft X l := by
  rw [arc_split (h.simple s) hp hne, mem_arc (h.simple s) hp]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1.2.1, lt_of_le_of_ne ((h.prec h2.1 h2.2.1).1 h2) fun e' => h4 (ft_inj (h.sub h2.1) (h.sub h2.2.1) e'.symm),
      lt_of_le_of_ne ((h.prec h1.1 h1.2.1).1 h1) fun e' => h3 (ft_inj (h.sub h2.1) (h.sub h1.1) e')⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨(h.prec hp.1 h1).2 h3.le, (h.prec h1 hp.2.1).2 h2.le⟩, fun e' => h3.ne (by rw [e']), fun e' => h2.ne' (by rw [e'])⟩

/-- The closed arc of a walk, read in the first times. -/
theorem Bk.mem_arc (h : Bk X P) (hp : (P s).precedes l e) :
    z ∈ ((P s).between l e).trace ↔ z ∈ (P s).trace ∧ ft X e ≤ ft X z ∧ ft X z ≤ ft X l := by
  rw [N47_2Fin.mem_arc (h.simple s) hp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.2.1, (h.prec h2.1 h2.2.1).1 h2, (h.prec h1.1 h1.2.1).1 h1⟩,
    fun ⟨h1, h2, h3⟩ => ⟨(h.prec hp.1 h1).2 h3, (h.prec h1 hp.2.1).2 h2⟩⟩

theorem Bk.mem_edge (h : Bk X P) (hC : C ∈ P.disks) :
    z ∈ (P.across C s).openTrace ↔ z ∈ (P s).trace ∧ ft X C.enter < ft X z ∧ ft X z < ft X C.leave := h.mem_open (hC.2.2.1 s) (disk_ne hC)

theorem Bk.lt (h : Bk X P) (hC : C ∈ P.disks) : ft X C.enter < ft X C.leave :=
  lt_of_le_of_ne ((h.prec hC.2.1.1 hC.1.1).1 (hC.2.2.1 .left)) fun e => disk_ne hC (ft_inj (h.sub hC.2.1.1) (h.sub hC.1.1) e.symm)

/-- No contact is strictly inside a disk. -/
theorem Bk.free (h : Bk X P) (hC : C ∈ P.disks) (hz : z ∈ P.contacts) (h1 : ft X C.enter < ft X z) : ft X C.leave ≤ ft X z := by
  by_contra h2
  exact edge_free h.simple h.order hC ((h.mem_edge (s := .left) hC).2 ⟨hz.1, h1, not_le.1 h2⟩) hz

/-- **A disk with an early exit is a disk of every pair with the same early walks.** -/
theorem disk_same (hP : Bk X P) (hQ : Bk X Q) (h : ∀ s, ∀ z ∈ X.trace, ft X z ≤ t → (z ∈ (P s).trace → z ∈ (Q s).trace))
    (h' : ∀ s, ∀ z ∈ X.trace, ft X z ≤ t → (z ∈ (Q s).trace → z ∈ (P s).trace)) (hC : C ∈ P.disks) (ht : ft X C.leave ≤ t) : C ∈ Q.disks := by
  have hlt := hP.lt hC
  have he : ∀ s, C.enter ∈ (Q s).trace := fun s =>
    h s _ (hP.sub hC.1.1) (hlt.le.trans ht) (contact_on s hC.1)
  have hl : ∀ s, C.leave ∈ (Q s).trace := fun s => h s _ (hP.sub hC.2.1.1) ht (contact_on s hC.2.1)
  have hpr : ∀ s, (Q s).precedes C.leave C.enter := fun s => (hQ.prec (hl s) (he s)).2 hlt.le
  obtain ⟨f, hf, hfb⟩ := hC.2.2.2
  refine ⟨⟨he _, he _⟩, ⟨hl _, hl _⟩, hpr, f, hf, fun s => ?_⟩
  rw [hfb s]
  ext z
  rw [hP.mem_edge hC, show Q.across C s = (Q s).between C.leave C.enter from rfl, hQ.mem_open (hpr s) (disk_ne hC)]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h s z (hP.sub h1) (h3.le.trans ht) h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h' s z (hQ.sub h1) (h3.le.trans ht) h1, h2, h3⟩⟩

/-! ### The limit -/

/-- `Z` is the limit of the walks of the bands `W n` at the cuts `σ n`. -/
structure Lim (K : ℝ) (X : Curve) (Z : BankPair) (σ : ℕ → ℝ) (W : ℕ → BankPair) : Prop where
  fresh : Fresh K X
  walk : ∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start
  back : ∀ s, BackwardsOn X (Z s)
  pos : ∀ n, 0 < σ n
  lt : ∀ n, σ n < 1
  mono : Monotone σ
  band : ∀ n, (W n).bandLaw K (X.part 0 (σ n))
  same : ∀ t < 1, ∀ᶠ n in atTop, t < σ n ∧ ∀ s, ∀ z ∈ X.trace, ft X z ≤ t → (z ∈ (W n s).trace ↔ z ∈ (Z s).trace)
  late : ∀ B : Set Sph, X.finish ∈ interior B → ∀ᶠ n in atTop, LateAt X B (σ n)

theorem in_run (hz : z ∈ X.trace) : ft X z ≤ t ↔ z ∈ X.run '' Icc 0 t := by
  constructor
  · exact fun h => ⟨_, ⟨(ft_mem X z).1, h⟩, first_run hz⟩
  · rintro ⟨r, hr, rfl⟩
    rcases le_or_gt r 1 with h | h
    · exact (N4_1.firstTime_le ⟨hr.1, h⟩ (mem_singleton _)).trans hr.2
    · exact (ft_mem X _).2.trans (h.le.trans hr.2)

theorem exists_lim (hX : Fresh K X) : ∃ Z σ W, Lim K X Z σ W := by
  choose Z h1 h2 h3 h4 h5 h6 using walk_limit hX
  have hu : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 1) < 1 - 1 / ((n + 1 : ℕ) + 1) := fun n => by
    have : (1 : ℝ) / ((n + 1 : ℕ) + 1) < 1 / (n + 1) := one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    linarith
  have hu0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 - 1 / (n + 1) := fun n => by
    have : (1 : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    linarith
  have hu1 : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 1) < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hex : ∀ n : ℕ, ∃ σ ∈ Ioo (1 - 1 / ((n : ℝ) + 1)) (1 - 1 / ((n + 1 : ℕ) + 1)), Cut K X σ := fun n =>
    hX.dense _ _ (hu0 n) (hu n) (hu1 _).le
  choose σ hσ W hW using hex
  have hlt : ∀ n, σ n < 1 := fun n => (hσ n).2.trans (hu1 _)
  have hev : ∀ t < (1 : ℝ), ∀ᶠ n in atTop, t < σ n := fun t ht => by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 - t by linarith))] with n hn
    linarith [(hσ n).1]
  refine ⟨Z, σ, W, hX, fun s => ⟨h1 s, h2 s, h3 s⟩, h4, fun n => (hu0 n).trans_lt (hσ n).1, hlt,
    monotone_nat_of_le_succ fun n => ((hσ n).2.trans (hσ (n + 1)).1).le, hW, fun t ht => ?_, fun B hB => ?_⟩
  · have key : ∀ s, ∀ᶠ n in atTop, ∀ z ∈ X.trace, ft X z ≤ t → (z ∈ (W n s).trace ↔ z ∈ (Z s).trace) := fun s => by
      have hcl : IsClosed (X.run '' Icc 0 t) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
      have h0 : (Z s).run 0 ∈ (X.run '' Icc 0 t)ᶜ := by
        rintro ⟨r, hr, e⟩; exact hX.ne hr.1 (hr.2.trans_lt ht) (e.trans (h2 s))
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hcl.isOpen_compl.preimage (N17_2Window.continuous_run (Z s))) 0 h0
      obtain ⟨σ₁, k1, k2⟩ := h5 s (min (ε / 2) (1 / 2)) ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
      obtain ⟨σ₂, k3, k4⟩ := h6 s t ht
      filter_upwards [hev _ k1.2, hev _ k3.2] with n hn hn' z hz hzt
      refine ⟨fun h => k4 _ ⟨hn', hlt n⟩ _ (hW n) z h hzt, ?_⟩
      rintro ⟨r, hr, rfl⟩
      refine k2 _ ⟨hn, hlt n⟩ _ (hW n) r ⟨?_, hr.2⟩
      by_contra h
      refine hb (show r ∈ ball (0 : ℝ) ε from ?_) ((in_run hz).1 hzt)
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [(not_le.1 h).trans_le (min_le_left (ε / 2) (1 / 2))]
    filter_upwards [hev t ht, key .left, key .right] with n h k1 k2
    exact ⟨h, fun s => by cases s; exacts [k1, k2]⟩
  · obtain ⟨σ₀, k1, k2⟩ := exists_late hX hB
    filter_upwards [hev _ k1.2] with n hn using k2 _ ⟨hn, hlt n⟩ ⟨W n, hW n⟩

namespace Lim

variable (L : Lim K X Z σ W)
include L

theorem mem (n : ℕ) : σ n ∈ I := ⟨(L.pos n).le, (L.lt n).le⟩

theorem bk : Bk X Z := ⟨fun s => (L.walk s).1, L.back⟩

theorem fin1 : ft X X.finish = 1 := first_end L.fresh

theorem bkn (n : ℕ) : Bk X (W n) := by
  have hb := (L.band n).1.2.2.2.2.2.2.1
  refine ⟨fun s => ((L.band n).1.1 s).1, fun s => ⟨fun z hz => (prefix_first (L.mem n) ((hb s).1 hz)).1, fun x hx y hy => ?_⟩⟩
  rw [walk_prec (L.pos n) (L.lt n).le (L.band n) hx hy]
  exact ⟨fun h => ⟨(prefix_first (L.mem n) ((hb s).1 hy)).1, (prefix_first (L.mem n) ((hb s).1 hx)).1, h⟩, fun h => h.2.2⟩

/-- Points of a late walk are visited before the cut. -/
theorem ft_le (hz : z ∈ (W n s).trace) : ft X z ≤ σ n :=
  (in_run ((L.bkn n).sub hz)).2 (walk_sub (L.mem n) (L.band n) s hz)

theorem ft_lt (hz : z ∈ X.trace) (h : z ≠ X.finish) : ft X z < 1 := first_lt L.fresh hz h

theorem end_on (s : Side) : X.finish ∈ (Z s).trace := (L.walk s).2.1 ▸ run_mem _ mem0

/-- First times in the cut path. -/
theorem ft_cut (hz : z ∈ (X.part 0 (σ n)).trace) : ft X z = σ n * (X.part 0 (σ n)).firstTime {z} := (prefix_first (L.mem n) hz).2

theorem contact_same (ht : t < 1) : ∀ᶠ n in atTop, ∀ z ∈ X.trace, ft X z ≤ t → (z ∈ (W n).contacts ↔ z ∈ Z.contacts) := by
  filter_upwards [L.same t ht] with n hn z hz h
  exact and_congr (hn.2 .left z hz h) (hn.2 .right z hz h)

/-- **Disks with an early exit.** -/
theorem stable (ht : t < 1) : ∀ᶠ n in atTop, ∀ C, ft X C.leave ≤ t → (C ∈ (W n).disks ↔ C ∈ Z.disks) := by
  filter_upwards [L.same t ht] with n hn C hC
  exact ⟨fun h => disk_same (L.bkn n) L.bk (fun s z hz h => (hn.2 s z hz h).1) (fun s z hz h => (hn.2 s z hz h).2) h hC,
    fun h => disk_same L.bk (L.bkn n) (fun s z hz h => (hn.2 s z hz h).2) (fun s z hz h => (hn.2 s z hz h).1) h hC⟩

/-! ### The disks of a late band -/

theorem d_in (hC : C ∈ (W n).disks) : C.enter ∈ (X.part 0 (σ n)).trace ∧ C.leave ∈ (X.part 0 (σ n)).trace :=
  ⟨((L.band n).1.2.2.2.2.2.2.1 .left).1 hC.1.1, ((L.band n).1.2.2.2.2.2.2.1 .left).1 hC.2.1.1⟩

theorem d_prior (hC : C ∈ (W n).disks) (hD : D ∈ (W n).disks) (h : C ≠ D) :
    ft X C.leave ≤ ft X D.enter ∨ ft X D.leave ≤ ft X C.enter := by
  rw [L.ft_cut (L.d_in hC).2, L.ft_cut (L.d_in hC).1, L.ft_cut (L.d_in hD).2, L.ft_cut (L.d_in hD).1]
  exact ((L.band n).1.2.2.2.2.2.1.2.1 C hC D hD h).imp (fun h => mul_le_mul_of_nonneg_left h (L.pos n).le)
    fun h => mul_le_mul_of_nonneg_left h (L.pos n).le

theorem d_piece (hC : C ∈ (W n).disks) : (C.piece (X.part 0 (σ n))).trace = X.run '' Icc (ft X C.enter) (ft X C.leave) := by
  have h := (L.band n).1.2.2.2.2.2.1.1 C hC
  have h1 := h.2.2.2.1
  show ((X.part 0 (σ n)).between C.enter C.leave).trace = _
  rw [trace_between ⟨h.2.1, h.2.2.1, h1.le⟩, L.ft_cut (L.d_in hC).2, L.ft_cut (L.d_in hC).1]
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ∈ I := ⟨(N4_1.firstTime_mem _ _).1.trans hr.1, hr.2.trans (N4_1.firstTime_mem _ _).2⟩
    exact ⟨σ n * r, ⟨mul_le_mul_of_nonneg_left hr.1 (L.pos n).le, mul_le_mul_of_nonneg_left hr.2 (L.pos n).le⟩,
      (N17_1Fin.part_run X (L.mem n) hr').symm⟩
  · rintro ⟨r, hr, rfl⟩
    have h2 : σ n * (r / σ n) = r := mul_div_cancel₀ _ (L.pos n).ne'
    have hr2 : r / σ n ∈ Icc ((X.part 0 (σ n)).firstTime {C.enter}) ((X.part 0 (σ n)).firstTime {C.leave}) :=
      ⟨by rw [le_div_iff₀ (L.pos n), mul_comm]; exact hr.1, by rw [div_le_iff₀ (L.pos n), mul_comm]; exact hr.2⟩
    exact ⟨r / σ n, hr2, by
      rw [N17_1Fin.part_run X (L.mem n) ⟨(N4_1.firstTime_mem _ _).1.trans hr2.1, hr2.2.trans (N4_1.firstTime_mem _ _).2⟩, h2]⟩

theorem d_front (hC : C ∈ (W n).disks) : frontier C.U ⊆ X.run '' Icc (ft X C.enter) (ft X C.leave) := by
  rw [← L.d_piece hC]; exact ((L.band n).1.2.2.2.2.2.1.1 C hC).2.2.2.2.2

theorem d_close (hC : C ∈ (W n).disks) : X.run '' Icc (ft X C.enter) (ft X C.leave) ⊆ closure C.U := by
  rw [← L.d_piece hC]; exact ((L.band n).1.2.2.2.2.2.1.1 C hC).2.2.2.2.1

theorem fill_closed (n : ℕ) : (W n).closed = planarFill (X.part 0 (σ n)).trace := (L.band n).2.1

end Lim

end IGBlueprint.Lib.N60_4Fin
