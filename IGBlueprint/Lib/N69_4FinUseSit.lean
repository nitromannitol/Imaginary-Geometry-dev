import IGBlueprint.Lib.N69_4FinUseAll
import IGBlueprint.Lib.N69_4FinUseOrd
import IGBlueprint.Lib.N69_4FinOrg

/-!
# Gap by gap: the paths of all programs from the target to the pole

`Sit`: every gap of the banks has a good cell. `pth`: the lift from the target with a program in each gap. `Sol`: the programs in the gaps are what is left of one
program `p`. **`reads`**, `whole`: the path of `p` is simple, stays on the lift, goes from the target to the pole and reads the program of each gap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (ft ft_mem run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N69_1Fin (Pool Spl om Fr om_free pendF tr_map ord_bk ord_once ord_gap ord_disj back back_ft flip_mem gLo gHi back_image ioo_iff sep_gap off_gap arcF arcF_map arcF_trace arcF_ends arcF_simple arcF_congr arc_through arc_between arc_whole arc_clock pend_arc)
open IGBlueprint.HitProgram (pending)
open IGBlueprint.HitBook (reached)

local notation "I" => unitInterval

/-- What is used at one field. -/
structure Sit (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (d : Chamber → RoundCell) : Prop where
  shape : properShape K w u g (geometricBanks K w u g)
  cell : ∀ C ∈ (geometricBanks K w u g).disks, Cel D K w u g C (d C)

/-- The path of a program in the half-plane of a gap. -/
def wy (D : HitBook) (K : ℝ) (u : ℂ) (g : HField) (d : Chamber → RoundCell) (C : Chamber) (p : HitProgram) : Curve :=
  wayB D K (coverDisk u ∘ (d C).f) (d C).b p (centeredOut (dual K) ((d C).coverField K u g))

/-- The chord of the half-plane of a gap. -/
def cd (K : ℝ) (u : ℂ) (g : HField) (d : Chamber → RoundCell) (C : Chamber) : Curve := chdB K (d C).b (centeredOut (dual K) ((d C).coverField K u g))

/-- Its path in the gap. -/
def gamB (D : HitBook) (K : ℝ) (u : ℂ) (g : HField) (d : Chamber → RoundCell) (C : Chamber) (p : HitProgram) : ℝ → Sph := ((wy D K u g d C p).map (d C).f).run

/-- The contacts are free times. -/
theorem freeB {Z : BankPair} {X : Curve} {z : Sph} (h : Z.ordered X) (hz : z ∈ Z.contacts) : 1 - ft X z ∈ Fr Z.disks (gLo X) (gHi X) := fun C hC h1 => by
  rw [ioo_iff, sub_sub_cancel] at h1
  exact absurd h1.2 (not_lt.2 ((ord_bk h).free hC hz h1.1))

/-- The free times are times of contacts. -/
theorem contactB {Z : BankPair} {X : Curve} {t : ℝ} (h : Z.ordered X) (ht : t ∈ I) (hf : t ∈ Fr Z.disks (gLo X) (gHi X)) : back X t ∈ Z.contacts := by
  by_contra hn
  obtain ⟨C, hC, h1⟩ := ord_gap h (flip_mem ht) hn
  exact hf C hC (ioo_iff.2 (h1 _ (flip_mem ht) rfl))

namespace Sit

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {d : Chamber → RoundCell} (H : Sit D K w u g d)
  {C : Chamber} {p : HitProgram} {x : Sph} {a : Chamber → HitProgram}
include H

theorem encl : (geometricBanks K w u g).encloses (fullLift K w u g) := H.shape.2.2.2.2.1

theorem ord : (geometricBanks K w u g).ordered (fullLift K w u g) := H.encl.1

theorem strip (hC : C ∈ (geometricBanks K w u g).disks) : StripChart (d C).f C.U C.leave C.enter := (H.cell C hC).valid.1.1

theorem way_half (hC : C ∈ (geometricBanks K w u g).disks) (hp : p ∈ Pool) : (wy D K u g d C p).trace ⊆ closure half :=
  ((H.cell C hC).good.chord p hp).trans (H.cell C hC).good.half

/-- The chord of the gap is the piece of the lift. -/
theorem chord_piece (hC : C ∈ (geometricBanks K w u g).disks) : (d C).f '' (cd K u g d C).trace = (fullLift K w u g).run '' Icc (ft (fullLift K w u g) C.enter) (ft (fullLift K w u g) C.leave) := by
  have hb := ord_bk H.ord
  have h1 := (H.cell C hC).draws
  have h2 := (H.cell C hC).good.half
  have hlt := (hb.lt hC).le
  rw [← N47_2Fin.trace_between ⟨hb.sub hC.1.1, hb.sub hC.2.1.1, hlt⟩]
  have h3 : (fullLift K w u g).between C.enter C.leave = (jointGraph ((K,(d C).b.innerWord K),(d C).coverField K u g)).map ((d C).f ∘ exchange) := h1
  have e : cd K u g d C = (jointGraph ((K,(d C).b.innerWord K),(d C).coverField K u g)).map exchange := by
    show (jointGraph ((K, (d C).b.innerWord K), signedIn (dual K) (centeredOut (dual K) ((d C).coverField K u g)))).map exchange = _
    rw [N66_1Fin.in_out]
  have h2' : (cd K u g d C).trace ⊆ closure half := h2
  have hx : ∀ Y : Curve, (Y.map exchange).trace = exchange '' Y.trace := fun Y => tr_map N17_2Rev.continuous_exchange.continuousOn
  rw [e, hx] at h2'
  rw [h3, e, hx, tr_map ((H.strip hC).1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun y hy => h2' (mem_image_of_mem _ hy)), image_comp]

theorem spl : Spl (back (fullLift K w u g)) (geometricBanks K w u g).disks (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) Pool (gamB D K u g d) := by
  have hb := ord_bk H.ord
  refine ⟨(N60_4Fin.run_cont _).comp (by fun_prop), fun C _ => sub_nonneg.2 (ft_mem _ _).2, fun C hC => ?_, fun C _ => sub_le_self _ (ft_mem _ _).1,
    fun C hC D hD hne => ?_, fun C _ p _ => (N60_4Fin.run_cont _).continuousOn, fun C hC p hp => ?_, fun C hC p hp => ?_, fun C hC p hp => ?_⟩
  · exact sub_lt_sub_left (hb.lt hC) _
  · rcases ord_disj H.ord hC hD hne with h | h
    · exact Or.inr (sub_le_sub_left h _)
    · exact Or.inl (sub_le_sub_left h _)
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).1
    unfold gLo; rw [back_ft (hb.sub hC.2.1.1)]
    refine h1.trans ?_
    rw [show (wy D K u g d C p).start = _ from (H.cell C hC).good.start p hp]; exact (H.strip hC).1.2.1
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).2.1
    unfold gHi; rw [back_ft (hb.sub hC.1.1)]
    refine h1.trans ?_
    rw [show (wy D K u g d C p).finish = _ from (H.cell C hC).good.finish p hp]; exact (H.strip hC).1.2.2
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).2.2
    unfold gLo gHi; rw [back_image, ← H.chord_piece hC]
    show ((wy D K u g d C p).map (d C).f).trace ⊆ _
    rw [h1]; exact image_mono ((H.cell C hC).good.chord p hp)

/-- The path with the assignment `a`. -/
abbrev pth (_ : Sit D K w u g d) (a : Chamber → HitProgram) : ℝ → Sph := om (back (fullLift K w u g)) (geometricBanks K w u g).disks (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gamB D K u g d) a

theorem free0 : (0 : ℝ) ∈ Fr (geometricBanks K w u g).disks (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) := fun C hC h => absurd h.1 (not_lt.2 (H.spl.lo C hC))

theorem free1 : (1 : ℝ) ∈ Fr (geometricBanks K w u g).disks (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) := fun C hC h => absurd h.2 (not_lt.2 (H.spl.hi C hC))

/-- **The new path is simple.** -/
theorem inj (ha : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool) : InjOn (H.pth a) (Icc 0 1) := by
  refine H.spl.om_inj ha le_rfl H.free1 (fun s hs hf r hr e => ?_) (fun C hC p hp => ?_) fun C hC B hB hne _ _ r hr he => ?_
  · have h1 := contactB H.ord hs hf
    have h2 := ord_once H.ord h1 (flip_mem hs) rfl
    have h3 := ord_once H.ord h1 (flip_mem hr) e
    linarith
  · exact N59_2Fin.simple_map' isClosed_closure.isCompact ((H.cell C hC).good.simple p hp) (H.way_half hC hp) (H.strip hC).1.1.2 (H.strip hC).2
  · unfold gLo gHi at hr he ⊢
    rw [back_image] at he
    rcases sep_gap H.ord hC hB hne (t := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ he with h | h
    · right; congr 1; linarith
    · left; congr 1; linarith

/-- The new path stays on the lift. -/
theorem on_lift (ha : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool) {s r t : ℝ} (hs' : s ∈ Fr (geometricBanks K w u g).disks (gLo (fullLift K w u g)) (gHi (fullLift K w u g))) (hr' : r ∈ Fr (geometricBanks K w u g).disks (gLo (fullLift K w u g)) (gHi (fullLift K w u g)))
    (ht : t ∈ Icc s r) : H.pth a t ∈ (fullLift K w u g).run '' Icc (1 - r) (1 - s) := by
  have h := H.spl.om_between ha hs' hr' ht
  rwa [← back_image, sub_sub_cancel, sub_sub_cancel]

theorem lift_closed : (fullLift K w u g).trace ⊆ (geometricBanks K w u g).closed := by rw [H.encl.2.1]; exact fun _ hz h => connectedComponentIn_subset _ _ h hz

theorem in_lift (ha : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool) {t : ℝ} (ht : t ∈ I) : H.pth a t ∈ (fullLift K w u g).trace := by
  have h := H.on_lift ha H.free0 H.free1 ht
  rwa [sub_self, sub_zero] at h

theorem cov_lift : ContinuousOn (coverDisk u) (fullLift K w u g).trace := H.shape.2.2.2.2.2.1.mono H.lift_closed

theorem pth_cont (ha : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool) : Continuous (H.pth a) := H.spl.om_cont ha

theorem cov_cont (ha : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool) : ContinuousOn (coverDisk u ∘ H.pth a) (Icc 0 1) :=
  H.cov_lift.comp (H.pth_cont ha).continuousOn fun _ ht => H.in_lift ha ht

theorem pth_contact {z : Sph} (hz : z ∈ (geometricBanks K w u g).contacts) : H.pth a (1 - ft (fullLift K w u g) z) = z := by
  show om _ _ _ _ _ _ _ = _
  rw [om_free (freeB H.ord hz)]; exact back_ft ((ord_bk H.ord).sub hz.1)

theorem pth_zero : H.pth a 0 = pt 0 := by
  show om _ _ _ _ _ _ _ = _
  rw [om_free H.free0]; unfold back; rw [sub_zero]; exact H.shape.2.1

theorem pth_one : H.pth a 1 = pole := by
  show om _ _ _ _ _ _ _ = _
  rw [om_free H.free1]; unfold back; rw [sub_self]; exact H.shape.1.2.1

/-- In a gap the path is the path of the program of the gap. -/
theorem pth_gap (ha : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool) (hC : C ∈ (geometricBanks K w u g).disks) : arcF (H.pth a) (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C) = (wy D K u g d C (a C)).map (d C).f := by
  rw [← N60_4Fin.part_all ((wy D K u g d C (a C)).map (d C).f)]
  refine N5_2.ofFun_congr fun s hs => ?_
  have hlt := H.spl.lt C hC
  have h := H.spl.om_cl ha hC (N47_2Fin.aff_mem hlt.le hs)
  refine h.trans ?_
  have hd : gHi (fullLift K w u g) C - gLo (fullLift K w u g) C ≠ 0 := by linarith
  show gamB D K u g d C (a C) _ = gamB D K u g d C (a C) (0 + (1 - 0) * s)
  congr 1
  field_simp; ring

/-- **Before the start of a gap the path avoids its image in the disk.** -/
theorem fresh_off (ha : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool) (hC : C ∈ (geometricBanks K w u g).disks) {t : ℝ} (ht : t ∈ Icc 0 (gLo (fullLift K w u g) C)) :
    coverDisk u (H.pth a t) ∉ (coverDisk u ∘ (d C).f) '' half := by
  obtain ⟨r, hr, e⟩ := H.on_lift ha H.free0 (H.spl.free_l hC) ht
  have hr1 : ft (fullLift K w u g) C.leave ≤ r := by have := hr.1; unfold gLo at this; linarith
  have hrI : r ∈ I := ⟨(ft_mem _ _).1.trans hr1, by linarith [hr.2]⟩
  have hU := off_gap H.ord hC hrI hr1
  have hU' : (d C).f '' half = C.U := (H.strip hC).1.1.1.2.2.1.image_eq
  rw [image_comp, hU']
  have e : (fullLift K w u g).run r = H.pth a t := e
  rw [show H.pth a t = _ from e.symm]
  rintro ⟨y, hy, he⟩
  obtain ⟨-, -, h3, h4, -⟩ := H.shape.2.2.2.2
  have hyo : y ∈ (geometricBanks K w u g).occupied := mem_iUnion₂.2 ⟨C, hC, hy⟩
  rcases H.lift_closed (run_mem _ hrI) with h1 | h1
  · exact hU (h3 hyo h1 he ▸ hy)
  · obtain ⟨z, -, hz⟩ := h4 C hC
    have h5 : coverDisk u y ∈ coverDisk u '' C.U := mem_image_of_mem _ hy
    rw [hz] at h5
    exact (connectedComponentIn_subset _ _ h5).2 ⟨_, h1, he.symm⟩

/-- The assignment `a` solves the equation for `p`. -/
structure Sol (p : HitProgram) (a : Chamber → HitProgram) : Prop where
  pool : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool
  eqn : ∀ C ∈ (geometricBanks K w u g).disks, a C = ⟨pendF D (coverDisk u ∘ H.pth a) (gLo (fullLift K w u g) C) 0 p.tests,p.last⟩

theorem exists_sol (hp : p ∈ Pool) : ∃ a, H.Sol p a := by
  obtain ⟨a, h1, h2⟩ := N69_1Rch.spl_solve (A := rationalAngles) H.spl (D := D) (Φ := coverDisk u) (fun a ha => H.cov_cont ha) p.last p.tests.length p.tests
    le_rfl hp 0 ⟨le_rfl, zero_le_one⟩ H.free0
  exact ⟨a, h1, fun C hC => h2 C hC (H.spl.lo C hC)⟩

/-- **The path of a solution, as a whole.** -/
theorem whole (ha : ∀ C ∈ (geometricBanks K w u g).disks, a C ∈ Pool) : let B := Curve.ofFun (H.pth a)
    B.Simple ∧ B.start = pt 0 ∧ B.finish = pole ∧ B.trace = H.pth a '' Icc 0 1 ∧ B.trace ⊆ (fullLift K w u g).trace ∧
      B.map (coverDisk u) = arcF (coverDisk u ∘ H.pth a) 0 1 := by
  intro B
  have hB : B = arcF (H.pth a) 0 1 := arc_whole _
  have hc := (H.pth_cont ha).continuousOn (s := Icc 0 1)
  have hen := arcF_ends (G := H.pth a) zero_le_one hc
  have htr := arcF_trace (G := H.pth a) zero_le_one hc
  rw [hB]
  refine ⟨arcF_simple zero_lt_one hc (H.inj ha), hen.1.trans H.pth_zero, hen.2.trans H.pth_one, htr, ?_, arcF_map zero_le_one hc (H.cov_cont ha)⟩
  rw [htr]; rintro _ ⟨t, ht, rfl⟩; exact H.in_lift ha ht

/-- **The path of a solution in the gaps.** -/
theorem reads (hs : H.Sol p a) (hC : C ∈ (geometricBanks K w u g).disks) : let B := Curve.ofFun (H.pth a)
    let q := pending p D u (B.through {C.leave})
    let v := q.result D (coverDisk u ∘ (d C).f) (dual K) (Outward.initial (dual K) (d C).b (centeredOut (dual K) ((d C).coverField K u g)))
    v.state.done = true ∧ B.between C.leave C.enter = v.state.past.map (d C).f := by
  intro B
  have hB : B = arcF (H.pth a) 0 1 := arc_whole _
  have hc := (H.pth_cont hs.pool).continuousOn (s := Icc 0 1)
  have hi := H.inj hs.pool
  rw [hB]
  have l0 := H.spl.lo C hC
  have l1 := H.spl.lt C hC
  have l2 := H.spl.hi C hC
  have e1 : H.pth a (gLo (fullLift K w u g) C) = C.leave := H.pth_contact hC.2.1
  have e2 : H.pth a (gHi (fullLift K w u g) C) = C.enter := H.pth_contact hC.1
  have b := arc_between (G := H.pth a) zero_lt_one hc hi l0 l1.le l2
  rw [e1, e2] at b
  have t1 := arc_through (G := H.pth a) (p := gLo (fullLift K w u g) C) zero_lt_one hc ⟨l0, l1.le.trans l2⟩
    fun t ht e => ht.2.ne (hi ⟨ht.1, ht.2.le.trans (l1.le.trans l2)⟩ ⟨l0, l1.le.trans l2⟩ e)
  rw [e1] at t1
  have hcc : ContinuousOn (coverDisk u ∘ H.pth a) (Icc 0 (gLo (fullLift K w u g) C)) := (H.cov_cont hs.pool).mono (Icc_subset_Icc_right (l1.le.trans l2))
  have hq : pending p D u ((arcF (H.pth a) 0 1).through {C.leave}) = a C := by
    rw [t1, hs.eqn C hC]
    unfold pending
    rw [arcF_map l0 (hc.mono (Icc_subset_Icc_right (l1.le.trans l2))) hcc, pend_arc p.tests l0 hcc]
  intro q v
  have hv : v = runB D K (coverDisk u ∘ (d C).f) (d C).b (a C) (centeredOut (dual K) ((d C).coverField K u g)) := by
    show HitProgram.result (pending p D u _) _ _ _ (Outward.initial _ (d C).b _) = _
    rw [hq]; rfl
  refine ⟨?_, ?_⟩
  · rw [hv]; exact (H.cell C hC).good.done _ (hs.pool C hC)
  · rw [b.2, hv]; exact H.pth_gap hs.pool hC

end Sit

end IGBlueprint.Lib.N69_4Use
