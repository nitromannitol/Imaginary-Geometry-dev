import IGBlueprint.Lib.N69_4FinUseSit

/-!
# Gap by gap: the programs which reach their tests fill the lift, and the start of each path

**`dense`**: the programs that reach all their tests are dense in the whole lift. **`initial`**: the path of a program starts like the path of its first angle; this is
taken from the paths of node 69.1, which are the same up to a common interior contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (ft ft_mem run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)
open IGBlueprint.Lib.N69_1Fin (Pool Spl om Fr om_free pendF pendF_no pendF_congr tr_map Gaps gaps_disk ord_bk before_iff back gLo gHi ioo_iff gam arcF arcF_map arcF_trace arcF_congr arc_whole arc_clock Before held rayD wayG)
open IGBlueprint (commonInterior)
open IGBlueprint.HitBook (reached)
open IGBlueprint.HitProgram (origin)
open IGBlueprint.Lib.N69_1Rch (rch_arc Threads)

local notation "I" => unitInterval

theorem dict_pool {D : HitBook} {p : HitProgram} (h : p ∈ HitProgram.dictionary D) : p ∈ Pool := ⟨h.1, h.2.1⟩

theorem held_dict (D : HitBook) : ∃ p ∈ HitProgram.dictionary D, p.tests = [] := by
  obtain ⟨θ, hθ⟩ := N69_1Rch.Alph.exists_mem rationalAngles
  exact ⟨held θ, ⟨(N69_1Rch.held_in hθ).1, (N69_1Rch.held_in hθ).2, fun _ _ h => by cases h⟩, rfl⟩

namespace Sit

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {d : Chamber → RoundCell} (H : Sit D K w u g d)
  {C : Chamber} {p : HitProgram} {x : Sph} {a : Chamber → HitProgram}
include H

/-- A program whose first test is inside the image of a gap is still whole when it comes to this gap. -/
theorem fresh_eq (hs : H.Sol p a) (hC : C ∈ (geometricBanks K w u g).disks) (hp : p ∈ Frs D (coverDisk u ∘ (d C).f)) : a C = p := by
  rw [hs.eqn C hC]
  rcases h : p.tests with _ | ⟨i, l⟩
  · show (⟨[], p.last⟩ : HitProgram) = p
    rw [← h]
  · rw [pendF_no (G := coverDisk u ∘ H.pth a) fun t ht h2 => H.fresh_off hs.pool hC ht (hp.2 i l h h2), ← h]

/-- **A program which reaches its tests in a gap reaches them.** -/
theorem reach_gap (hs : H.Sol p a) (hC : C ∈ (geometricBanks K w u g).disks) (hp : p ∈ Frs D (coverDisk u ∘ (d C).f))
    (hr : reached D ((wy D K u g d C p).map (coverDisk u ∘ (d C).f)) p.tests) : reached D ((Curve.ofFun (H.pth a)).map (coverDisk u)) p.tests := by
  have l0 := H.spl.lo C hC
  have l1 := H.spl.lt C hC
  have l2 := H.spl.hi C hC
  have hc := H.pth_cont hs.pool
  have h1 := H.cov_cont hs.pool
  have h2 : ContinuousOn (coverDisk u ∘ H.pth a) (Icc (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C)) := h1.mono (Icc_subset_Icc l0 l2)
  have e1 : (wy D K u g d C p).map (coverDisk u ∘ (d C).f) = arcF (coverDisk u ∘ H.pth a) (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C) := by
    rw [← arcF_map l1.le hc.continuousOn h2]
    have h3 := H.pth_gap hs.pool hC
    rw [H.fresh_eq hs hC hp] at h3
    rw [show arcF (H.pth a) (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C) = _ from h3]
    have hh := H.way_half hC (dict_pool hp.1)
    have hcf := (H.strip hC).1.1.2.mono hh
    refine (N60_4Fin.map_comp hcf (H.cov_lift.mono ((image_mono ((H.cell C hC).good.chord p (dict_pool hp.1))).trans ?_))).symm
    change (d C).f '' (cd K u g d C).trace ⊆ _
    rw [H.chord_piece hC]
    rintro _ ⟨r, hr, rfl⟩
    exact run_mem _ ⟨(ft_mem _ _).1.trans hr.1, hr.2.trans (ft_mem _ _).2⟩
  rw [e1, rch_arc l1.le h2] at hr
  rw [(H.whole hs.pool).2.2.2.2.2, rch_arc zero_le_one h1]
  exact rch_from l0 (rch_le l2 _ hr) fun i r h t ht h3 => H.fresh_off hs.pool hC ⟨ht.1, ht.2.le⟩ (hp.2 i r h h3)

/-- **The programs which reach their tests fill the lift.** -/
theorem dense (W : HitProgram → Curve) (hW : ∀ p ∈ HitProgram.dictionary D, ∃ a, H.Sol p a ∧ W p = Curve.ofFun (H.pth a)) :
    (fullLift K w u g).trace = closure (⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : reached D ((W p).map (coverDisk u)) p.tests), (W p).trace) := by
  refine Subset.antisymm ?_ (closure_minimal (iUnion₂_subset fun p hp => iUnion_subset fun _ => ?_) (N4_1.isCompact_trace _).isClosed)
  swap
  · obtain ⟨a, hs, e⟩ := hW p hp
    rw [e]; exact (H.whole hs.pool).2.2.2.2.1
  rintro _ ⟨r, hr, rfl⟩
  have ht : 1 - r ∈ I := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hbr : back (fullLift K w u g) (1 - r) = (fullLift K w u g).run r := by unfold back; rw [sub_sub_cancel]
  by_cases hf : 1 - r ∈ Fr (geometricBanks K w u g).disks (gLo (fullLift K w u g)) (gHi (fullLift K w u g))
  · obtain ⟨p, hp, ht0⟩ := held_dict D
    obtain ⟨a, hs, e⟩ := hW p hp
    refine subset_closure (mem_iUnion₂.2 ⟨_, hp, mem_iUnion.2 ⟨by rw [ht0]; trivial, ?_⟩⟩)
    rw [e, (H.whole hs.pool).2.2.2.1]
    exact ⟨1 - r, ht, (om_free hf).trans hbr⟩
  · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
    obtain ⟨C, hC, h1⟩ := hf
    have hr' := ioo_iff.1 h1
    rw [sub_sub_cancel] at hr'
    have h2 : (fullLift K w u g).run r ∈ (d C).f '' (cd K u g d C).trace := by
      rw [H.chord_piece hC]; exact ⟨r, ⟨hr'.1.le, hr'.2.le⟩, rfl⟩
    obtain ⟨y, hy, ey⟩ := h2
    have h3 := (H.cell C hC).good.dense hy
    set V := ⋃ q ∈ Frs D (coverDisk u ∘ (d C).f), ⋃ (_ : reached D ((wayB D K (coverDisk u ∘ (d C).f) (d C).b q
      (centeredOut (dual K) ((d C).coverField K u g))).map (coverDisk u ∘ (d C).f)) q.tests),
        (wayB D K (coverDisk u ∘ (d C).f) (d C).b q (centeredOut (dual K) ((d C).coverField K u g))).trace with eV
    have hVh : V ⊆ closure half := iUnion₂_subset fun q hq => iUnion_subset fun _ => H.way_half hC (dict_pool hq.1)
    have h4 : (d C).f y ∈ closure ((d C).f '' V) := ((H.strip hC).1.1.2 y ((H.cell C hC).good.half hy)).mono hVh |>.mem_closure_image h3
    rw [← ey]
    refine closure_mono ?_ h4
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨hqr, hz⟩ := mem_iUnion.1 hz
    obtain ⟨a, hs, eW⟩ := hW q hq.1
    refine mem_iUnion₂.2 ⟨q, hq.1, mem_iUnion.2 ⟨by rw [eW]; exact H.reach_gap hs hC hq hqr, ?_⟩⟩
    have h5 := H.pth_gap hs.pool hC
    rw [H.fresh_eq hs hC hq] at h5
    have h6 : (d C).f z ∈ ((wy D K u g d C q).map (d C).f).trace := by
      rw [tr_map ((H.strip hC).1.1.2.mono (H.way_half hC (dict_pool hq.1)))]; exact mem_image_of_mem _ hz
    rw [← h5, arcF_trace (H.spl.lt C hC).le (H.pth_cont hs.pool).continuousOn] at h6
    rw [eW, (H.whole hs.pool).2.2.2.1]
    exact image_mono (Icc_subset_Icc (H.spl.lo C hC) (H.spl.hi C hC)) h6

/-- **Up to a common interior contact the path is the one of node 69.1.** -/
theorem same_old {Q : HField → Prop} (H0 : N69_1Rch.Site rationalAngles D K w u Q g d) (hx : x ∈ commonInterior (geometricBanks K w u g)) {t : ℝ}
    (ht : t ∈ Icc 0 (1 - ft (fullLift K w u g) x)) : H0.pth a t = H.pth a t := by
  by_cases hf : t ∈ Fr (geometricBanks K w u g).disks (gLo (fullLift K w u g)) (gHi (fullLift K w u g))
  · exact (om_free fun C hC => hf C (gaps_disk hC)).trans (om_free hf).symm
  · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
    obtain ⟨C, hC, h1⟩ := hf
    have hr' := ioo_iff.1 h1
    have hCx : Before (geometricBanks K w u g) C x := (before_iff H.ord hx.1.1).2 ⟨hC, not_lt.1 fun h3 =>
        absurd ((ord_bk H.ord).free hC hx.1.1 h3) (not_le.2 (by linarith [ht.2, hr'.2]))⟩
    have hG : C ∈ Gaps (geometricBanks K w u g) := ⟨x, hx, hCx⟩
    refine (H0.spl.om_in hG h1).trans (Eq.trans ?_ (H.spl.om_in hC h1).symm)
    unfold gam gamB wy
    rw [(H0.cell C hG).data]; rfl

/-- **The path of a program starts like the path of its first angle.** -/
theorem initial {Q : HField → Prop} (H0 : N69_1Rch.Site rationalAngles D K w u Q g d) (hp : p ∈ HitProgram.dictionary D) (hs : H.Sol p a)
    (hth : ∀ θ ∈ rationalAngles, ∃ x ∈ commonInterior (geometricBanks K w u g), ∃ B, Threads rationalAngles D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (rayD K w u θ g).part 0 t) :
    ((Curve.ofFun (H.pth a)).map (coverDisk u)).initialAgreement (origin p K w u g) := by
  obtain ⟨θ, hθ⟩ := N69_1Rch.Alph.exists_mem rationalAngles
  obtain ⟨x, hx, -⟩ := hth θ hθ
  have hs0 : H0.Sol p a := ⟨fun C hC => hs.pool C (gaps_disk hC), fun C hC => by
    rw [hs.eqn C (gaps_disk hC)]
    obtain ⟨z, hz, hB⟩ := id hC
    have hD := gaps_disk hC
    have l1 := (H0.gap_le hz.1.1 hB)
    congr 1
    refine pendF_congr ((H.cov_cont hs.pool).mono (Icc_subset_Icc_right ((H.spl.lt C hD).le.trans (H.spl.hi C hD)))) (fun t ht => ?_) _
    exact congrArg (coverDisk u) (H.same_old H0 hz ⟨ht.1, ht.2.trans (l1.1.le.trans l1.2)⟩).symm⟩
  have hT := H0.time_pos hx
  have hT1 : 1 - ft (fullLift K w u g) x ≤ 1 := sub_le_self _ (ft_mem _ _).1
  obtain ⟨b, b1, b2, b3⟩ := H0.initial hx hp hs0 hth
  refine ⟨b, b1, StrongMarkov.prefix_trans b2 ?_, b3⟩
  have hc := H.cov_cont hs.pool
  rw [H0.through_x hs0.pool hx, arcF_congr hT.le fun t ht => H.same_old H0 hx ht,
    arcF_map hT.le (H.pth_cont hs.pool).continuousOn (hc.mono (Icc_subset_Icc_right hT1)), (H.whole hs.pool).2.2.2.2.2]
  obtain ⟨κ, h0, h1, h2, -⟩ := arc_clock zero_lt_one hc
  have h3 := h2 0 _ le_rfl hT.le hT1
  have h4 := h2 _ 1 hT.le hT1 le_rfl
  exact ⟨κ _, ⟨h0 ▸ h3.1, by have h5 := h4.1; rwa [h1] at h5⟩, by have h5 := h3.2; rwa [h0] at h5⟩

end Sit

end IGBlueprint.Lib.N69_4Use
