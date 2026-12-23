import IGBlueprint.Lib.N47_4FinQLmc
import IGBlueprint.Lib.N47_2FinEdgCut
import IGBlueprint.Lib.N47_2FinCovCls
import IGBlueprint.Lib.N15_7FinGap

/-!
# Node 47.4: the limit of late bands, part 4

The clauses of the band of the whole path which speak of the clock. The clock of a beginning `X.part 0 τ` is the clock of `X` times `τ`
(`ft`), so each clause passes from the late bands. `pre`: all clauses of `Z.ordered X` but the closing ones.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (contact_on disk_ne mem0 mem1 run_mem prefix_first first_run trace_between Pre)

local notation "I" => unitInterval

variable {K τ : ℝ} {X : Curve} {Z Y : BankPair} {V : Region} {s : Side} {w p q e x z : Sph} {C B T : Chamber}

namespace Lm

variable (h : Lm K X Z)
include h

section late

variable (y : Lt K X Z Y τ V)
include y

theorem tI : τ ∈ I := ⟨y.time.1.le, y.time.2.le⟩

theorem ft (hx : x ∈ (X.part 0 τ).trace) : X.firstTime {x} = τ * (X.part 0 τ).firstTime {x} := (prefix_first (h.tI y) hx).2

theorem up (hx : x ∈ (X.part 0 τ).trace) : x ∈ X.trace := (prefix_first (h.tI y) hx).1

theorem on_walk (hx : x ∈ (Y s).trace) : x ∈ (X.part 0 τ).trace := (y.bnd.band.1.2.2.2.2.2.2.1 s).1 hx

theorem prec_up (hx : x ∈ (X.part 0 τ).trace) (hz : z ∈ (X.part 0 τ).trace) : (X.part 0 τ).precedes x z ↔ X.precedes x z := by
  unfold Curve.precedes
  rw [h.ft y hx, h.ft y hz, mul_le_mul_iff_right₀ y.time.1]
  simp only [hx, hz, h.up y hx, h.up y hz, true_and]

/-- The times of a point which is visited only before `τ`. -/
theorem times_up (hz : ∀ t ∈ X.times z, t ≤ τ) : ∀ t ∈ X.times z, t / τ ∈ (X.part 0 τ).times z ∧ τ * (t / τ) = t := fun t ht => by
  have h0 := y.time.1
  have h1 : t / τ ∈ I := ⟨div_nonneg ht.1.1 h0.le, (div_le_one h0).2 (hz t ht)⟩
  have h2 : τ * (t / τ) = t := mul_div_cancel₀ _ h0.ne'
  exact ⟨⟨h1, by rw [N17_1Fin.part_run X (h.tI y) h1, h2]; exact ht.2⟩, h2⟩

/-- The interval of a cell of the late band. -/
theorem int_up (hC : C ∈ Y.disks) : C.first X = τ * C.first (X.part 0 τ) ∧ C.last X = τ * C.last (X.part 0 τ) :=
  ⟨h.ft y (h.on_walk y hC.1.1), h.ft y (h.on_walk y hC.2.1.1)⟩

/-- A cell which is covered by the beginning is covered by the path. -/
theorem cov_up (hC : C ∈ Y.disks) : C.covered X := by
  have h0 := y.time.1
  obtain ⟨c1, c2, c3, c4, c5⟩ := (y.bnd.band.1.2.2.2.2.2.1.1 C hC).2
  obtain ⟨e1, e2⟩ := h.int_up y hC
  have h3 : C.first X < C.last X := by rw [e1, e2]; exact mul_lt_mul_of_pos_left c3 h0
  have h4 : (C.piece X).trace = (C.piece (X.part 0 τ)).trace := by
    have k1 : (C.piece X).trace = X.run '' Icc (C.first X) (C.last X) := trace_between ⟨h.up y c1, h.up y c2, h3.le⟩
    have k2 : (C.piece (X.part 0 τ)).trace = (X.part 0 τ).run '' Icc (C.first (X.part 0 τ)) (C.last (X.part 0 τ)) := trace_between ⟨c1, c2, c3.le⟩
    have m1 := N4_1.firstTime_mem (X.part 0 τ) {C.enter}
    have m2 := N4_1.firstTime_mem (X.part 0 τ) {C.leave}
    rw [k1, k2, e1, e2]
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h5 : t / τ ∈ Icc (C.first (X.part 0 τ)) (C.last (X.part 0 τ)) :=
        ⟨(le_div_iff₀' h0).2 ht.1, (div_le_iff₀' h0).2 ht.2⟩
      exact ⟨_, h5, by rw [N17_1Fin.part_run X (h.tI y) ⟨m1.1.trans h5.1, h5.2.trans m2.2⟩, mul_div_cancel₀ _ h0.ne']⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨τ * t, ⟨mul_le_mul_of_nonneg_left ht.1 h0.le, mul_le_mul_of_nonneg_left ht.2 h0.le⟩,
        (N17_1Fin.part_run X (h.tI y) ⟨m1.1.trans ht.1, ht.2.trans m2.2⟩).symm⟩
  exact ⟨h.up y c1, h.up y c2, h3, by rw [h4]; exact c4, by rw [h4]; exact c5⟩

end late

/-- The target is reached at the end. -/
theorem first_zero : X.firstTime {pt 0} = 1 := by
  have h1 := N4_1.firstTime_mem X {pt 0}
  refine h1.2.eq_or_lt.resolve_right fun h2 => h.zero _ ⟨h1.1, h2⟩ (first_run ⟨1, mem1, h.stop⟩)

theorem first_lt (hx : x ∈ X.trace) (h0 : x ≠ pt 0) : X.firstTime {x} < 1 :=
  (N4_1.firstTime_mem X {x}).2.lt_of_ne fun h1 => h0 (by rw [← first_run hx, h1, h.stop])

variable (he : Frs K X Z e)
include he

theorem walk_path : (Z s).trace ⊆ X.trace := fun x hx => by
  rw [← h.closed_eq he]; exact Or.inr (by cases s; exacts [Or.inl hx, Or.inr hx])

/-- **The walks run backwards.** -/
theorem back (s : Side) : BackwardsOn X (Z s) := by
  refine ⟨h.walk_path he, fun x hx z hz => ?_⟩
  have hxX := h.walk_path he hx
  have hzX := h.walk_path he hz
  by_cases hx0 : x = pt 0
  · subst hx0
    exact iff_of_true (h.zero_prec.2 hz) ⟨hzX, hxX, by rw [h.first_zero]; exact (N4_1.firstTime_mem X _).2⟩
  by_cases hz0 : z = pt 0
  · subst hz0
    rw [h.prec_zero]
    refine iff_of_false hx0 fun h1 => (h.first_lt hxX hx0).not_ge ?_
    rw [← h.first_zero]; exact h1.2.2
  obtain ⟨τ, Y, V, -, h2, y⟩ := h.late ({x}ᶜ ∩ {z}ᶜ) (inter_mem (isOpen_compl_singleton.mem_nhds (Ne.symm hx0))
    (isOpen_compl_singleton.mem_nhds (Ne.symm hz0))) 0 one_pos
  have hxV : x ∉ V := fun hh => (h2 hh).1 rfl
  have hzV : z ∉ V := fun hh => (h2 hh).2 rfl
  have hxY := (h.trace_iff y hxV).1 hx
  have hzY := (h.trace_iff y hzV).1 hz
  rw [h.prec_iff' y hxV, (y.bnd.band.1.2.2.2.2.2.2.1 s).2 x hxY z hzY, h.prec_up y (h.on_walk y hzY) (h.on_walk y hxY)]

theorem prior_iff (hC : C.leave ∈ Z.contacts) (hB : B.enter ∈ Z.contacts) (s : Side) : C.prior B X ↔ (Z s).precedes B.enter C.leave := by
  rw [(h.back he s).2 _ (contact_on s hB) _ (contact_on s hC)]
  exact ⟨fun h1 => ⟨h.walk_path he (contact_on s hC), h.walk_path he (contact_on s hB), h1⟩, fun h1 => h1.2.2⟩

/-- The last cell of a late band in the clock of the path. -/
theorem last_int (y : Lst K X Z Y τ V T) : X.firstTime {e} = τ * T.first (X.part 0 τ) := by
  rw [← he.last y]; exact h.ft y.lt (h.on_walk y.lt y.mem.1.1)

theorem T_sub (y : Lst K X Z Y τ V T) : closure T.U ⊆ closure (Wd K X Z) := closure_mono fun _ hw => ⟨_, _, _, _, y, hw⟩

/-- **The last cell is covered.** -/
theorem W_cov : (⟨Wd K X Z, e, pt 0⟩ : Chamber).covered X := by
  have heX : e ∈ X.trace := h.walk_path he (s := .left) (contact_on _ he.con)
  have h0X : pt 0 ∈ X.trace := ⟨1, mem1, h.stop⟩
  have h1 := h.first_lt heX he.ne
  have h1' := N4_1.firstTime_mem X {e}
  have htr : ((⟨Wd K X Z, e, pt 0⟩ : Chamber).piece X).trace = X.run '' Icc (X.firstTime {e}) 1 := by
    have := trace_between (c := X) (a := e) (b := pt 0) ⟨heX, h0X, by rw [h.first_zero]; exact h1.le⟩
    rwa [h.first_zero] at this
  refine ⟨heX, h0X, by show X.firstTime {e} < X.firstTime {pt 0}; rw [h.first_zero]; exact h1, ?_, ?_⟩
  · rw [htr]
    have hin : ∀ t ∈ Ico (X.firstTime {e}) 1, X.run t ∈ closure (Wd K X Z) := fun t ht => by
      obtain ⟨Y, τ, V, T, h3, -, y⟩ := h.lst univ_mem ht.2
      have hp := y.lt.time.1
      have h4 := h.last_int he y
      obtain ⟨c1, c2, c3, c4, -⟩ := (y.lt.bnd.band.1.2.2.2.2.2.1.1 T y.mem).2
      have h5 : T.last (X.part 0 τ) = 1 := by
        refine N47_2Fin.once_first (y.lt.bnd.band.1.2.2.2.2.2.2.2.2.1 _ y.mem.2.1) mem1 ?_
        rw [N17_1Fin.part_run X (h.tI y.lt) mem1, mul_one, y.leave]
      have h6 : t / τ ∈ Icc (T.first (X.part 0 τ)) (T.last (X.part 0 τ)) :=
        ⟨(le_div_iff₀' hp).2 (h4 ▸ ht.1), by rw [h5]; exact (div_le_one hp).2 h3.le⟩
      have h7 : (X.part 0 τ).run (t / τ) ∈ (T.piece (X.part 0 τ)).trace := by
        rw [show (T.piece (X.part 0 τ)).trace = _ from trace_between ⟨c1, c2, c3.le⟩]; exact mem_image_of_mem _ h6
      have h8 := h.T_sub he y (c4 h7)
      rwa [N17_1Fin.part_run X (h.tI y.lt) ⟨div_nonneg (h1'.1.trans ht.1) hp.le, h5 ▸ h6.2⟩, mul_div_cancel₀ _ hp.ne'] at h8
    rw [← closure_Ico h1.ne]
    refine (image_closure_subset_closure_image (N17_2Window.continuous_run X)).trans ?_
    exact closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hin t ht) isClosed_closure
  · intro p hp
    rw [htr]
    have key : ∀ s, p ∈ (beg Z e s).trace → p ∈ X.run '' Icc (X.firstTime {e}) 1 := fun s hs => by
      have h2 := (h.beg_mem he).1 hs
      have h3 := ((h.back he s).2 p h2.1 e h2.2.1).1 h2
      exact ⟨_, ⟨h3.2.2, (N4_1.firstTime_mem X _).2⟩, first_run h3.2.1⟩
    exact (h.W_front he hp).elim (key _) (key _)

theorem W_prior (hC : C ∈ Z.disks) (hl : C.leave ∉ disc) : C.prior ⟨Wd K X Z, e, pt 0⟩ X :=
  (h.prior_iff he hC.2.1 he.con .left).2 (he.least _ hC.2.1 (fun e' => hl (e' ▸ zero_disc)) .left)

/-- **The cells follow each other.** -/
theorem two (hC : C ∈ Z.disks) (hB : B ∈ Z.disks) (hne : C ≠ B) : C.prior B X ∨ B.prior C X := by
  rcases h.cases he hC with rfl | hl
  · rcases h.cases he hB with rfl | hl'
    · exact absurd rfl hne
    · exact Or.inr (h.W_prior he hB hl')
  rcases h.cases he hB with rfl | hl'
  · exact Or.inl (h.W_prior he hC hl)
  obtain ⟨τ, Y, V, -, -, y⟩ := h.late univ univ_mem 0 one_pos
  have hC' := (h.new y hC hl (h.enter_out hC)).1
  have hB' := (h.new y hB hl' (h.enter_out hB)).1
  have hp : ∀ {C B : Chamber}, C ∈ Y.disks → B ∈ Y.disks → C.prior B (X.part 0 τ) → C.prior B X := fun {C B} hC hB h1 => by
    unfold Chamber.prior
    rw [(h.int_up y hC).2, (h.int_up y hB).1]
    exact mul_le_mul_of_nonneg_left h1 y.time.1.le
  exact (y.bnd.band.1.2.2.2.2.2.1.2.1 C hC' B hB' hne).imp (hp hC' hB') (hp hB' hC')

theorem tiled : Tiled X Z.disks := by
  refine ⟨fun C hC => ⟨?_, ?_⟩, fun C hC B hB => h.two he hC hB, fun a t ha hat ht => ?_⟩
  · obtain ⟨f, hf, -⟩ := hC.2.2.2; exact ⟨_, N15_7Fin.chart_exchange hf⟩
  · rcases h.cases he hC with rfl | hl
    · exact h.W_cov he
    · obtain ⟨τ, Y, V, -, -, y⟩ := h.late univ univ_mem 0 one_pos
      exact h.cov_up y (h.new y hC hl (h.enter_out hC)).1
  · obtain ⟨τ, Y, V, h3, -, y⟩ := h.late univ univ_mem ((a + t) / 2) (by linarith)
    have hp := y.time.1
    obtain ⟨C, hC, u, hu, hu'⟩ := y.bnd.band.1.2.2.2.2.2.1.2.2 (a / τ) ((a + t) / 2 / τ) (div_nonneg ha hp.le)
      ((div_lt_div_iff_of_pos_right hp).2 (by linarith)) ((div_le_one hp).2 h3.le)
    have h4 : τ * u ∈ Ioo a t := ⟨(div_lt_iff₀' hp).1 hu.1, ((lt_div_iff₀' hp).1 hu.2).trans (by linarith)⟩
    obtain ⟨e1, e2⟩ := h.int_up y hC
    have h5 : C.first X < τ * u ∧ τ * u < C.last X := by
      rw [e1, e2]; exact ⟨mul_lt_mul_of_pos_left hu'.1 hp, mul_lt_mul_of_pos_left hu'.2 hp⟩
    by_cases hl : C.leave ∈ disc
    · have yl : Lst K X Z Y τ V C := ⟨y, hC, y.bnd.inner hC.2.1 hl⟩
      refine ⟨_, h.W_cell he, τ * u, h4, ?_, ?_⟩
      · show X.firstTime {e} < _
        rw [← he.last yl]; exact h5.1
      · show _ < X.firstTime {pt 0}
        rw [h.first_zero]; exact h4.2.trans_le ht
    · exact ⟨C, (h.old y hC hl).1, τ * u, h4, h5⟩

omit he in
theorem times_zero : X.times (pt 0) = {1} := by
  ext t
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.2.eq_or_lt.resolve_right fun h3 => h.zero t ⟨h1.1, h3⟩ h2
  · rintro rfl; exact ⟨mem1, h.stop⟩

theorem once (hz : z ∈ Z.contacts) : X.visits z = 1 := by
  by_cases h0 : z = pt 0
  · subst h0; unfold Curve.visits; rw [h.times_zero, encard_singleton]
  have hzX := h.walk_path he (contact_on .left hz)
  have hlt : ∀ t ∈ X.times z, t < 1 := fun t ht => ht.1.2.lt_of_ne fun e' => h0 (by rw [← ht.2, e', h.stop])
  unfold Curve.visits
  rw [encard_eq_one]
  refine ⟨X.firstTime {z}, ?_⟩
  have hf : X.firstTime {z} ∈ X.times z := ⟨N4_1.firstTime_mem X _, first_run hzX⟩
  refine Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2 hf)
  obtain ⟨τ, Y, V, h3, h2, y⟩ := h.off h0 (max_lt (hlt t ht) (hlt _ hf))
  have hv := y.bnd.band.1.2.2.2.2.2.2.2.2.1 z ((h.con_iff y h2).1 hz)
  have hp := y.time.1
  have k : ∀ {t}, t ∈ X.times z → t < τ → t / τ ∈ (X.part 0 τ).times z := fun {t} ht hl => by
    have h1 : t / τ ∈ I := ⟨div_nonneg ht.1.1 hp.le, (div_le_one hp).2 hl.le⟩
    exact ⟨h1, by rw [N17_1Fin.part_run X (h.tI y) h1, mul_div_cancel₀ _ hp.ne']; exact ht.2⟩
  have k1 := k ht ((le_max_left _ _).trans_lt h3)
  have k2 := k hf ((le_max_right _ _).trans_lt h3)
  exact (div_left_inj' hp.ne').1 (N47_2Fin.once hv k2.1 k2.2 _ k1.1 k1.2)

theorem inside (hz : z ∈ X.trace \ Z.contacts) : ∃! C, C ∈ Z.disks ∧ z ∈ closure C.U ∧ X.times z ⊆ C.interval X := by
  obtain ⟨hzX, hzc⟩ := hz
  have h0 : z ≠ pt 0 := fun e' => hzc (e' ▸ h.zero_mem)
  have hlt : ∀ t ∈ X.times z, t < 1 := fun t ht => ht.1.2.lt_of_ne fun e' => h0 (by rw [← ht.2, e', h.stop])
  have hne : (X.times z).Nonempty := ⟨_, N4_1.firstTime_mem X _, first_run hzX⟩
  have hcp : IsCompact (X.times z) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage (N17_2Window.continuous_run X) : IsClosed (X.run ⁻¹' {z}))
  obtain ⟨m, hm, hmax⟩ := hcp.exists_isGreatest hne
  obtain ⟨τ, Y, V, h3, h2, y⟩ := h.off h0 (hlt m hm)
  have hp := y.time.1
  have htu := h.times_up y (z := z) fun t ht => (hmax ht).trans h3.le
  obtain ⟨t₀, ht₀⟩ := hne
  have hzP : z ∈ (X.part 0 τ).trace := ⟨_, (htu t₀ ht₀).1.1, (htu t₀ ht₀).1.2⟩
  obtain ⟨C, ⟨hC, c1, c2⟩, -⟩ := y.bnd.band.1.2.2.2.2.2.2.2.2.2.1 z ⟨hzP, fun hh => hzc ((h.con_iff y h2).2 hh)⟩
  obtain ⟨e1, e2⟩ := h.int_up y hC
  have h5 : X.times z ⊆ C.interval X := fun t ht => by
    obtain ⟨k1, k2⟩ := htu t ht
    have k3 := c2 k1
    show t ∈ Icc _ _
    rw [e1, e2, ← k2]
    exact ⟨mul_le_mul_of_nonneg_left k3.1 hp.le, mul_le_mul_of_nonneg_left k3.2 hp.le⟩
  have hex : ∃ C, C ∈ Z.disks ∧ z ∈ closure C.U ∧ X.times z ⊆ C.interval X := by
    by_cases hl : C.leave ∈ disc
    · have yl : Lst K X Z Y τ V C := ⟨y, hC, y.bnd.inner hC.2.1 hl⟩
      refine ⟨_, h.W_cell he, h.T_sub he yl c1, fun t ht => ⟨?_, ?_⟩⟩
      · show X.firstTime {e} ≤ t
        rw [← he.last yl]; exact (h5 ht).1
      · show t ≤ X.firstTime {pt 0}
        rw [h.first_zero]; exact ht.1.2
    · exact ⟨C, (h.old y hC hl).1, c1, h5⟩
  obtain ⟨C, hC, d1, d2⟩ := hex
  refine ⟨C, ⟨hC, d1, d2⟩, fun B ⟨hB, b1, b2⟩ => ?_⟩
  by_contra hBC
  have key : ∀ {C B : Chamber}, C ∈ Z.disks → t₀ ∈ C.interval X → t₀ ∈ B.interval X → C.prior B X → False := fun {C B} hC k1 k2 k3 => by
    have k4 : t₀ = X.firstTime {C.leave} := le_antisymm k1.2 (le_trans k3 k2.1)
    refine hzc ?_
    rw [← ht₀.2, k4, first_run (h.walk_path he (contact_on .left hC.2.1))]
    exact hC.2.1
  rcases h.two he hB hC hBC with h6 | h6
  · exact key hB (b2 ht₀) (d2 ht₀) h6
  · exact key hC (d2 ht₀) (b2 ht₀) h6

/-- **The clauses of the band of the whole path.** -/
theorem pre : Pre Z Z.disks X := by
  have hw := h.weak he
  refine ⟨fun s => ⟨h.simple s, (h.start s).trans h.stop.symm, h.finish s⟩, h.order, hw.thin, fun s z hz => hw.tiled s z hz,
    fun C hC B hB hne => hw.apart hC hB hne, h.tiled he, h.back he, fun C hC B hB _ => h.prior_iff he hC.2.1 hB.1 .left,
    fun z hz => h.once he hz, fun z hz => h.inside he hz, Subset.rfl⟩

end Lm

end IGBlueprint.Lib.N47_4Fin
