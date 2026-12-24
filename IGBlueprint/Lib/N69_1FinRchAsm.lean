import IGBlueprint.Lib.N69_1FinRchRea
import IGBlueprint.Lib.N69_1FinRchTst
import IGBlueprint.Lib.N69_1FinRchRun
import IGBlueprint.Lib.N69_1FinAsm

/-!
# Node 69.1 for any alphabet: the statement at one field

`Site.exhaust`: the programs that reach their tests before a common interior contact are dense in the lift after it, so in all programs before it.
**`Site.all`**: all clauses of `StrongA` at one field, for one family `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run disk_ne contact_on)
open IGBlueprint.Lib.N69_1Fin (Fr om_free pendF_no tr_map Gaps gaps_disk ord_bk ord_once before_iff gLo gHi back ioo_iff free_contact after_contact near_time arcF arcF_map arcF_trace arc_whole)
open IGBlueprint.Lib.N69_4Use (RchF rch_le rch_from)

local notation "I" => unitInterval

namespace Site

variable {A : Set ℝ} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {Q : HField → Prop} {g : HField} {d : Chamber → RoundCell} (H : Site A D K w u Q g d)
  {C : Chamber} {p : HitProgram} {x : Sph} {a : Chamber → HitProgram}
include H

/-- A program whose first test is inside the image of a gap is still whole when it comes to this gap. -/
theorem fresh_eq (hs : H.Sol p a) (hC : C ∈ Gaps (geometricBanks K w u g)) (hp : p ∈ Fresh A D (coverDisk u ∘ (d C).f)) : a C = p := by
  rw [hs.eqn C hC]
  rcases h : p.tests with _ | ⟨i, l⟩
  · show (⟨[], p.last⟩ : HitProgram) = p
    rw [← h]
  · rw [pendF_no (G := coverDisk u ∘ H.pth a) fun t ht h2 => H.fresh_off hs.pool hC ht (hp.2 i l h h2), ← h]

/-- **A program which reaches its tests in a gap before `x` reaches them before `x`.** -/
theorem reach_gap (hs : H.Sol p a) (hC : C ∈ Gaps (geometricBanks K w u g)) (hp : p ∈ Fresh A D (coverDisk u ∘ (d C).f))
    (hr : reached D ((wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g)).map (coverDisk u ∘ (d C).f)) p.tests)
    (hx : x ∈ commonInterior (geometricBanks K w u g)) (hCx : Before (geometricBanks K w u g) C x) :
    reached D (((Curve.ofFun (H.pth a)).through {x}).map (coverDisk u)) p.tests := by
  have hT := H.time_pos hx
  have hT1 : 1 - ft (fullLift K w u g) x ≤ 1 := sub_le_self _ (ft_mem _ _).1
  obtain ⟨l1, l2⟩ := H.gap_le hx.1.1 hCx
  have l0 := H.spl.lo C hC
  have hc := H.pth_cont hs.pool
  have hcc := H.cov_cont hs.pool
  have h1 : ContinuousOn (coverDisk u ∘ H.pth a) (Icc 0 (1 - ft (fullLift K w u g) x)) := hcc.mono (Icc_subset_Icc_right hT1)
  have h2 : ContinuousOn (coverDisk u ∘ H.pth a) (Icc (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C)) := h1.mono (Icc_subset_Icc l0 l2)
  have e1 : (wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g)).map (coverDisk u ∘ (d C).f) =
      arcF (coverDisk u ∘ H.pth a) (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C) := by
    rw [← arcF_map l1.le hc.continuousOn h2]
    have h3 := H.pth_gap hs.pool hC
    rw [H.fresh_eq hs hC hp] at h3
    rw [show arcF (H.pth a) (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C) = _ from h3]
    have hh := H.way_half hC (dict_pool hp.1)
    have hcf := (H.strip hC).1.1.2.mono hh
    refine (N60_4Fin.map_comp hcf (H.shape.2.2.2.2.2.1.mono ((image_mono ((H.cell C hC).good.chord p (dict_pool hp.1))).trans ?_))).symm
    rw [H.chord_piece hC]
    rintro _ ⟨r, hr, rfl⟩
    exact H.lift_closed (run_mem _ ⟨(ft_mem _ _).1.trans hr.1, hr.2.trans (ft_mem _ _).2⟩)
  rw [e1, rch_arc l1.le h2] at hr
  rw [H.through_x hs.pool hx, arcF_map hT.le hc.continuousOn h1, rch_arc hT.le h1]
  refine rch_from l0 (rch_le l2 _ hr) fun i r h t ht h3 => ?_
  exact H.fresh_off hs.pool hC ⟨ht.1, ht.2.le⟩ (hp.2 i r h h3)

/-- **The programs which reach their tests before a common interior contact fill the lift after it.** -/
theorem dense [Alph A] (W : HitProgram → Curve) (hW : ∀ p ∈ dicA A D, ∃ a, H.Sol p a ∧ W p = Curve.ofFun (H.pth a))
    (hx : x ∈ commonInterior (geometricBanks K w u g)) :
    (fullLift K w u g).run '' Icc (ft (fullLift K w u g) x) 1 ⊆ closure (⋃ p ∈ dicA A D,
      ⋃ (_ : reached D (((W p).through {x}).map (coverDisk u)) p.tests), ((W p).through {x}).trace) := by
  have hT := H.time_pos hx
  have hb := ord_bk H.ord
  have htr : ∀ p ∈ dicA A D, ∃ a, H.Sol p a ∧ W p = Curve.ofFun (H.pth a) ∧
      ((W p).through {x}).trace = H.pth a '' Icc 0 (1 - ft (fullLift K w u g) x) := fun p hp => by
    obtain ⟨a, hs, e⟩ := hW p hp
    exact ⟨a, hs, e, by rw [e, H.through_x hs.pool hx, arcF_trace hT.le (H.pth_cont hs.pool).continuousOn]⟩
  rintro _ ⟨r, hr, rfl⟩
  have hrI : r ∈ I := ⟨(ft_mem _ _).1.trans hr.1, hr.2⟩
  have ht : 1 - r ∈ Icc 0 (1 - ft (fullLift K w u g) x) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hbr : back (fullLift K w u g) (1 - r) = (fullLift K w u g).run r := by unfold back; rw [sub_sub_cancel]
  by_cases hf : 1 - r ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g))
  · obtain ⟨θ, hθ⟩ := Alph.exists_mem A
    have hd : held θ ∈ dicA A D := ⟨(held_in hθ).1, (held_in hθ).2, fun _ _ h => by cases h⟩
    obtain ⟨a, hs, -, e⟩ := htr _ hd
    refine subset_closure (mem_iUnion₂.2 ⟨_, hd, mem_iUnion.2 ⟨trivial, ?_⟩⟩)
    rw [e]
    exact ⟨1 - r, ht, (om_free hf).trans hbr⟩
  · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
    obtain ⟨C, hC, h1⟩ := hf
    have hr' := ioo_iff.1 h1
    rw [sub_sub_cancel] at hr'
    have hCx : Before (geometricBanks K w u g) C x := (before_iff H.ord hx.1.1).2 ⟨gaps_disk hC, not_lt.1 fun h3 =>
        absurd (hb.free (gaps_disk hC) hx.1.1 h3) (not_le.2 (by linarith [hr.1, hr'.2]))⟩
    have h2 : (fullLift K w u g).run r ∈ (d C).f '' (chordG K ((d C).coverField K u g)).trace := by
      rw [H.chord_piece hC]; exact ⟨r, ⟨hr'.1.le, hr'.2.le⟩, rfl⟩
    obtain ⟨y, hy, ey⟩ := h2
    have h3 := (H.cell C hC).good.dense hy
    set V := ⋃ q ∈ Fresh A D (coverDisk u ∘ (d C).f),
      ⋃ (_ : reached D ((wayG D K (coverDisk u ∘ (d C).f) q ((d C).coverField K u g)).map (coverDisk u ∘ (d C).f)) q.tests),
        (wayG D K (coverDisk u ∘ (d C).f) q ((d C).coverField K u g)).trace with eV
    have hVh : V ⊆ closure half := iUnion₂_subset fun q hq => iUnion_subset fun _ => H.way_half hC (dict_pool hq.1)
    have h4 : (d C).f y ∈ closure ((d C).f '' V) :=
      ((H.strip hC).1.1.2 y ((H.cell C hC).good.half hy)).mono hVh |>.mem_closure_image h3
    rw [← ey]
    refine closure_mono ?_ h4
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨hqr, hz⟩ := mem_iUnion.1 hz
    obtain ⟨a, hs, eW, e⟩ := htr q hq.1
    refine mem_iUnion₂.2 ⟨q, hq.1, mem_iUnion.2 ⟨by rw [eW]; exact H.reach_gap hs hC hq hqr hx hCx, ?_⟩⟩
    have h5 := H.pth_gap hs.pool hC
    rw [H.fresh_eq hs hC hq] at h5
    have h6 : (d C).f z ∈ ((wayG D K (coverDisk u ∘ (d C).f) q ((d C).coverField K u g)).map (d C).f).trace := by
      rw [tr_map ((H.strip hC).1.1.2.mono (H.way_half hC (dict_pool hq.1)))]; exact mem_image_of_mem _ hz
    rw [← h5, arcF_trace (H.spl.lt C hC).le (H.pth_cont hs.pool).continuousOn] at h6
    rw [e]
    exact image_mono (Icc_subset_Icc (H.spl.lo C hC) (H.gap_le hx.1.1 hCx).2) h6

/-- Before `x` a program is on the lift after `x`. -/
theorem below (W : HitProgram → Curve) (hW : ∀ p ∈ dicA A D, ∃ a, H.Sol p a ∧ W p = Curve.ofFun (H.pth a))
    (hx : x ∈ commonInterior (geometricBanks K w u g)) (hp : p ∈ dicA A D) :
    ((W p).through {x}).trace ⊆ (fullLift K w u g).run '' Icc (ft (fullLift K w u g) x) 1 := by
  obtain ⟨a, hs, e⟩ := hW p hp
  rw [e, H.through_x hs.pool hx, arcF_trace (H.time_pos hx).le (H.pth_cont hs.pool).continuousOn]
  rintro _ ⟨t, ht, rfl⟩
  have := H.on_lift hs.pool H.free0 (free_contact H.ord hx.1.1) ht
  rwa [sub_sub_cancel, sub_zero] at this

theorem exhaust [Alph A] (W : HitProgram → Curve) (hW : ∀ p ∈ dicA A D, ∃ a, H.Sol p a ∧ W p = Curve.ofFun (H.pth a))
    (hx : x ∈ commonInterior (geometricBanks K w u g)) : exhausts A D u W x :=
  fun _ hp => (H.below W hW hx hp).trans (H.dense W hW hx)

/-- All programs before `x` fill the lift after `x`. -/
theorem dense_all [Alph A] (W : HitProgram → Curve) (hW : ∀ p ∈ dicA A D, ∃ a, H.Sol p a ∧ W p = Curve.ofFun (H.pth a))
    (hx : x ∈ commonInterior (geometricBanks K w u g)) :
    closure (⋃ p ∈ dicA A D, ((W p).through {x}).trace) = (fullLift K w u g).run '' Icc (ft (fullLift K w u g) x) 1 :=
  Subset.antisymm (closure_minimal (iUnion₂_subset fun _ hp => H.below W hW hx hp) (isCompact_Icc.image (run_cont _)).isClosed)
    ((H.dense W hW hx).trans (closure_mono (iUnion₂_mono fun _ _ => iUnion_subset fun _ => subset_rfl)))

/-- Contacts of open banks. -/
theorem common_of {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hz : (geometricBanks K w u g .left).run r ∈ (geometricBanks K w u g).contacts)
    (hd : ∀ s, Disjoint (geometricBanks K w u g s).openTrace (frontier half)) :
    (geometricBanks K w u g .left).run r ∈ commonInterior (geometricBanks K w u g) := by
  have hb := ord_bk H.ord
  have h1 : (geometricBanks K w u g .left).run r ∉ frontier half := disjoint_left.1 (hd .left) ⟨r, hr, rfl⟩
  have h2 : (geometricBanks K w u g .left).run r ∈ closure half := H.encl.2.2.1 (Or.inr (Or.inl hz.1))
  have h3 : (geometricBanks K w u g .left).run r ∈ half := by
    by_contra h; exact h1 (by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨h2, h⟩)
  refine ⟨⟨hz, h3⟩, fun s => ⟨contact_on s hz, (hd s).mono_left ?_⟩⟩
  have hf := N17_2Step.firstTime_spec (contact_on s hz)
  unfold Curve.through
  rcases hf.1.1.eq_or_lt with h | h
  · exfalso
    have h4 := hf.2
    rw [← h] at h4
    refine x_ne h3 (h4.symm.trans ?_)
    exact (H.ord.1 s).2.1.trans H.finish0
  · rw [N15_1.openTrace_part' (hb.simple s) le_rfl h hf.1.2]
    exact image_mono (Ioo_subset_Ioo_right hf.1.2)

/-- **The lift is filled** if no bank visits the boundary. -/
theorem fills (ho : ∀ t < (1 : ℝ), ∃ r ∈ Ioo t 1, (geometricBanks K w u g .left).run r ∈ (geometricBanks K w u g).contacts)
    (hd : ∀ s, Disjoint (geometricBanks K w u g s).openTrace (frontier half)) :
    closure (⋃ x ∈ commonInterior (geometricBanks K w u g), (fullLift K w u g).run '' Icc (ft (fullLift K w u g) x) 1) = (fullLift K w u g).trace := by
  have hb := ord_bk H.ord
  refine Subset.antisymm (closure_minimal (iUnion₂_subset fun x _ => ?_) (N4_1.isCompact_trace _).isClosed) ?_
  · exact image_mono (Icc_subset_Icc_left (ft_mem _ _).1)
  have hfin : ∀ s, (geometricBanks K w u g s).run 1 = (fullLift K w u g).run 0 := fun s => (H.ord.1 s).2.2
  have hc0 : (fullLift K w u g).run 0 ∈ (geometricBanks K w u g).contacts :=
    ⟨by rw [← hfin .left]; exact run_mem _ ⟨zero_le_one, le_rfl⟩, by rw [← hfin .right]; exact run_mem _ ⟨zero_le_one, le_rfl⟩⟩
  have hon : ∀ t ∈ I, (fullLift K w u g).run t = (fullLift K w u g).run 0 → t = 0 := fun t ht e =>
    (ord_once H.ord hc0 ht e).trans (ord_once H.ord hc0 ⟨le_rfl, zero_le_one⟩ rfl).symm
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, (fullLift K w u g).run t ∈
      ⋃ x ∈ commonInterior (geometricBanks K w u g), (fullLift K w u g).run '' Icc (ft (fullLift K w u g) x) 1 := fun t ht => by
    obtain ⟨U, hU, h2⟩ := near_time hon ht.1
    have h3 : ∀ᶠ r in 𝓝 (1 : ℝ), (geometricBanks K w u g .left).run r ∈ U := (run_cont _).continuousAt (by rw [hfin]; exact hU)
    obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
    obtain ⟨r, hr, hz⟩ := ho (max (1 - η) 0) (max_lt (by linarith) zero_lt_one)
    have hr0 : 0 < r := (le_max_right _ _).trans_lt hr.1
    have hr1 : 1 - η < r := (le_max_left _ _).trans_lt hr.1
    have h5 := h4 (y := r) (by rw [Real.dist_eq, abs_of_neg (by linarith [hr.2])]; linarith)
    have h6 := h2 _ (ft_mem _ _) (by rw [first_run (hb.sub hz.1)]; exact h5)
    rw [sub_zero] at h6
    exact mem_iUnion₂.2 ⟨_, H.common_of ⟨hr0, hr.2⟩ hz hd, ⟨t, ⟨((le_abs_self _).trans h6.le), ht.2⟩, rfl⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have hc : ContinuousOn (fullLift K w u g).run (closure (Ioc 0 1)) := (run_cont _).continuousOn
  have h1 := hc.image_closure ⟨t, by rw [closure_Ioc zero_ne_one]; exact ht, rfl⟩
  refine closure_mono ?_ h1
  rintro _ ⟨s, hs, rfl⟩
  exact key s hs

/-- **69.1 at one field.** -/
theorem all [Alph A] (hth : ∀ θ ∈ A, ∃ x ∈ commonInterior (geometricBanks K w u g), ∃ B, Threads A D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (rayD K w u θ g).part 0 t)
    (ho : (∀ s, Disjoint (geometricBanks K w u g s).openTrace (frontier half)) →
      ∀ t < (1 : ℝ), ∃ r ∈ Ioo t 1, (geometricBanks K w u g .left).run r ∈ (geometricBanks K w u g).contacts) :
    ∃ W, reachA A D K w u g W ∧ ∀ x ∈ commonInterior (geometricBanks K w u g), precedingA A D K w u g W x ∧ exhausts A D u W x := by
  have h0 : ∀ p : HitProgram, ∃ c : Curve, p ∈ dicA A D → ∃ a, H.Sol p a ∧ c = Curve.ofFun (H.pth a) := fun p => by
    by_cases hp : p ∈ dicA A D
    · obtain ⟨a, ha⟩ := H.exists_sol (dict_pool hp); exact ⟨_, fun _ => ⟨a, ha, rfl⟩⟩
    · exact ⟨default, fun h => absurd h hp⟩
  choose W hW using h0
  refine ⟨W, ⟨fun x hx => ⟨fun p hp => ?_, ?_⟩, fun hd => ?_⟩, fun x hx => ⟨⟨fun p hp => ?_, fun C hC hCx => ?_⟩, H.exhaust W hW hx⟩⟩
  · obtain ⟨a, hs, e⟩ := hW p hp
    rw [e]; exact (H.reads hx hs).1.1
  · exact (H.dense_all W hW hx).trans (after_contact H.ord hx.1.1).symm
  · exact (congrArg closure (iUnion₂_congr fun x hx => after_contact H.ord hx.1.1)).trans (H.fills (ho hd) hd)
  · obtain ⟨a, hs, e⟩ := hW p hp
    rw [e]
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := H.reads hx hs
    exact ⟨h1, h2, h3, fun _ => ⟨h4, h5, h6, H.initial hx hp hs hth⟩⟩
  · have hB : Before (geometricBanks K w u g) C x := (before_iff H.ord hx.1.1).2 ⟨hC, hCx⟩
    have hG : C ∈ Gaps (geometricBanks K w u g) := ⟨x, hx, hB⟩
    refine ⟨d C, (H.cell C hG).valid, (H.cell C hG).draws, fun p hp => ?_⟩
    obtain ⟨a, hs, e⟩ := hW p hp
    rw [e]
    exact (H.reads hx hs).2 C hB

end Site

end IGBlueprint.Lib.N69_1Rch
