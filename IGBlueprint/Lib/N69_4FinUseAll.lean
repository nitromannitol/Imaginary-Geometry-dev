import IGBlueprint.Lib.N69_4FinUseCel
import IGBlueprint.Lib.N69_4FinUsePhi
import IGBlueprint.Lib.N69_1FinRch

/-!
# Gap by gap: every gap of the banks has a good cell

`Cel`: a cell of a gap in which the programs have the properties `GapB`. **`cel_ae`**: for almost every field each gap has such a cell; the gaps before a common
interior contact may take the cell of node 69.1 (`cel_old`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (dual_flowing Open42_2 run_mem first_run)
open IGBlueprint.Lib.N47_3Fin (planOf)
open IGBlueprint.Lib.N60_4Fin (ft ft_mem run_cont)
export IGBlueprint.Lib.N56_9Fin (properShape geometricBanks fullLift radialPath)
open IGBlueprint.Lib.N69_1Fin (Chart Pool wallB Gp plan_congr chart_congr isComp_sub ord_bk near_time)

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {F F' : SphereMap} {b : Steps} {G : HField} {C : Chamber} {d : RoundCell}

/-- **The programs in a gap depend on the map of the closed half-plane only.** -/
theorem gapB_congr (hK : 4 < K) (hF : Chart F) (e : EqOn F F' (closure half)) (h : GapB D K F b G) : GapB D K F' b G := by
  have hF' := chart_congr hF e
  have e' := e.mono subset_closure
  have hP : ∀ q ∈ Pool, N42_1Fin.Path (dual K) (tip K b) (planOf q D F') G := fun q hq => plan_congr (D := D) e' q ▸ h.pth q hq
  have hr : ∀ q ∈ Pool, runB D K F' b q G = runB D K F b q G := fun q hq => by
    rw [(run_facts hK hF' hq (hP q hq)).1, (run_facts hK hF hq (h.pth q hq)).1, plan_congr (D := D) e' q]
  have hw : ∀ q ∈ Pool, wayB D K F' b q G = wayB D K F b q G := fun q hq => by unfold wayB; rw [hr q hq]
  refine ⟨fun q hq => hr q hq ▸ h.done q hq, fun q hq => hw q hq ▸ h.simple q hq, fun q hq => hw q hq ▸ h.start q hq, fun q hq => hw q hq ▸ h.finish q hq,
    fun q hq => hw q hq ▸ h.chord q hq, h.half, h.dense.trans (closure_mono ?_), hP⟩
  refine iUnion₂_subset fun q hq => iUnion_subset fun hr' => ?_
  have h1 : q ∈ Frs D F' := by unfold Frs at hq ⊢; rw [← e'.image_eq]; exact hq
  have h2 : q ∈ Pool := ⟨hq.1.1, hq.1.2.1⟩
  have h3 := rch_aff (D := D) (G := F ∘ (wayB D K F b q G).run) (G' := F' ∘ (wayB D K F' b q G).run) (lo := 0) (hi := 1) zero_lt_one (fun s hs => by
    rw [zero_add, sub_zero, one_mul, hw q h2]
    exact (e (h.half (h.chord q h2 ⟨s, hs, rfl⟩))).symm) _ le_rfl hr'
  rw [mul_zero, zero_add] at h3
  rw [← hw q h2]
  exact subset_iUnion₂_of_subset q h1 (subset_iUnion_of_subset h3 subset_rfl)

/-- What is used about the programs in one gap, with the word `reached`. -/
structure GapG (D : HitBook) (K : ℝ) (F : SphereMap) (b : Steps) (G : HField) : Prop where
  done : ∀ q ∈ Pool, (runB D K F b q G).state.done = true
  simple : ∀ q ∈ Pool, (wayB D K F b q G).Simple
  start : ∀ q ∈ Pool, (wayB D K F b q G).start = pt 0
  finish : ∀ q ∈ Pool, (wayB D K F b q G).finish = pole
  chord : ∀ q ∈ Pool, (wayB D K F b q G).trace ⊆ (chdB K b G).trace
  half : (chdB K b G).trace ⊆ closure half
  dense : (chdB K b G).trace ⊆ closure (⋃ q ∈ Frs D F, ⋃ (_ : N47_4Fin.reached D ((wayB D K F b q G).map F) q.tests), (wayB D K F b q G).trace)

theorem GapB.toG (h : GapB D K F b G) (hF : Chart F) : GapG D K F b G := by
  refine ⟨h.done, h.simple, h.start, h.finish, h.chord, h.half, h.dense.trans (closure_mono ?_)⟩
  refine iUnion₂_subset fun q hq => iUnion_subset fun hr => ?_
  have h2 : q ∈ Pool := ⟨hq.1.1, hq.1.2.1⟩
  refine subset_iUnion₂_of_subset q hq (subset_iUnion_of_subset ?_ subset_rfl)
  rw [show (wayB D K F b q G).map F = N69_1Fin.arcF (F ∘ (wayB D K F b q G).run) 0 1 from N69_1Fin.arc_whole _]
  exact reached_arc _ zero_le_one (hF.cont.comp (run_cont _).continuousOn fun t ht => h.half (h.chord q h2 ⟨t, ht, rfl⟩)) hr

/-- The good gaps of node 69.1. -/
theorem good_old {h : HField} (H : N69_1Rch.GapGood rationalAngles D K F h) : GapG D K F (wallB K) (centeredOut (dual K) h) := by
  have e : chdB K (wallB K) (centeredOut (dual K) h) = N69_1Fin.chordG K h := by
    show (N47_2Fin.jointGraph ((K, (wallB K).innerWord K), signedIn (dual K) (centeredOut (dual K) h))).map exchange = _
    rw [N66_1Fin.in_out]; rfl
  exact ⟨H.done, H.simple, H.start, H.finish, e ▸ H.chord, e ▸ H.half, e ▸ H.dense⟩

/-- The cell of a gap which has all properties of `GapG`. -/
structure Cel (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (C : Chamber) (d : RoundCell) : Prop where
  valid : d.coverValid K w u (geometricBanks K w u g) C
  draws : N57_2Fin.tracesGap d K u C (fullLift K w u g) g
  good : GapG D K (coverDisk u ∘ d.f) d.b (centeredOut (dual K) (d.coverField K u g))

/-- The cells of node 69.1. -/
theorem cel_old {Q : HField → Prop} (h : N69_1Rch.Cell rationalAngles D K w u Q g C d) : Cel D K w u g C d :=
  ⟨h.valid, h.draws, by rw [h.data]; exact good_old h.good⟩

/-- **There are contacts arbitrarily near the target.** -/
theorem near_target (h : properShape K w u g (geometricBanks K w u g)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ (geometricBanks K w u g).contacts, 0 < 1 - ft (fullLift K w u g) z ∧ 1 - ft (fullLift K w u g) z < δ := by
  have ho : (geometricBanks K w u g).ordered (fullLift K w u g) := h.2.2.2.2.1.1
  have hb := ord_bk ho
  have h1 : ∀ t ∈ unitInterval, (fullLift K w u g).run t = pt 0 → t = 1 := fun t ht e => by
    have : t ∈ (fullLift K w u g).times (pt 0) := ⟨ht, e⟩
    rwa [h.2.2.1] at this
  obtain ⟨U, hU, h2⟩ := near_time h1 hδ
  have h0 : (geometricBanks K w u g .left).run 0 = pt 0 := (ho.1 .left).2.1.trans h.2.1
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), (geometricBanks K w u g .left).run t ∈ U := (run_cont _).continuousAt (by rw [h0]; exact hU)
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨z, ⟨v, hv, rfl⟩, hz⟩ := h.2.2.2.2.2.2.2.2.2.2 (min (η / 2) (1 / 2)) ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hv1 : v < η / 2 := hv.2.trans_le (min_le_left _ _)
  have hv2 : v < 1 / 2 := hv.2.trans_le (min_le_right _ _)
  have h5 := h4 (y := v) (by rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]; linarith)
  have hzt := hb.sub hz.1
  have h6 := h2 _ (ft_mem _ _) (by rw [first_run hzt]; exact h5)
  have h7 : ft (fullLift K w u g) ((geometricBanks K w u g .left).run v) < 1 := (ft_mem _ _).2.lt_of_ne fun e => by
    have h8 := first_run hzt
    rw [show (fullLift K w u g).firstTime {(geometricBanks K w u g .left).run v} = 1 from e] at h8
    have h9 : (geometricBanks K w u g .left).run v = (geometricBanks K w u g .left).run 0 := by rw [h0, ← h8]; exact h.2.1
    exact hv.1.ne' (hb.simple .left ⟨hv.1.le, by linarith⟩ ⟨le_rfl, zero_le_one⟩ h9)
  refine ⟨_, hz, by linarith, ?_⟩
  rw [abs_sub_comm] at h6
  exact (le_abs_self _).trans_lt h6

/-- No gap ends at the target. -/
theorem leave_ne (h : properShape K w u g (geometricBanks K w u g)) (hC : C ∈ (geometricBanks K w u g).disks) : C.leave ≠ (geometricBanks K w u g .left).start := by
  intro e
  have ho : (geometricBanks K w u g).ordered (fullLift K w u g) := h.2.2.2.2.1.1
  have hb := ord_bk ho
  have hl := hb.lt hC
  have h0 : C.leave = pt 0 := e.trans ((ho.1 .left).2.1.trans h.2.1)
  have h1 : ft (fullLift K w u g) C.leave = 1 := by
    have : ft (fullLift K w u g) C.leave ∈ (fullLift K w u g).times (pt 0) := ⟨ft_mem _ _, by rw [← h0]; exact first_run (hb.sub hC.2.1.1)⟩
    rwa [h.2.2.1] at this
  obtain ⟨z, hz, a1, a2⟩ := near_target h (δ := 1 - ft (fullLift K w u g) C.enter) (by linarith)
  have := hb.free hC hz (by linarith)
  linarith

/-- **Every gap of the banks has a good cell.** -/
theorem cel_ae (h66 : N50_1Fin.Open66_3) (h42 : Open42_2) (D : HitBook) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ C ∈ (geometricBanks K w u g).disks, ∃ d, Cel D K w u g C d := by
  have hprob : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  obtain ⟨⟨l1, l2, l3⟩, ⟨κ, hG, hκ⟩, -⟩ := h66 K w u hK hw hu
  have T := ae_all_iff.2 fun n => typB_step (D := D) h42 hK hu l1 l2 hG n
  filter_upwards [T, l3, ae_of_ae_map l1 hκ] with g t ⟨sh, _⟩ ⟨e, he⟩ C hC
  obtain ⟨hv, hl⟩ := he.1.1 C hC
  have ho := sh.2.2.2.2
  have hup : C.U ⊆ half := ho.1.2.2.2 C hC
  have gp : Gp u (geometricBanks K w u g) (fullLift K w u g) C (sInf {i | pt (planeList i) ∈ C.U}) (e C) :=
    ⟨ho.1.1, sh.1.2.1, hup, hC, ho.2.1.mono (N47_2Fin.disk_closed hC), ho.2.2.1.mono (subset_biUnion_of_mem (u := fun C : Chamber => C.U) hC),
      fun x hx hn => (isComp_sub (ho.2.2.2.1 C hC) hn).2 ⟨x, N47_2Fin.front_rim hC hx, rfl⟩, rfl, hv.1, hv.2.1, hv.2.2.1.1⟩
  have hf : Fst K ((e C).b.innerWord K) := fst_of hK.1 hu gp (leave_ne sh hC) (closure_mono hup)
    (fun z hz => ho.1.2.2.1 (Or.inr (Or.inl hz))) hv.2.2.2.1
  obtain ⟨y, hy, h1, h2⟩ := t _ C (e C) ⟨gp, hv.2.2.2.2.1, hv.2.2.2.1.1, hv.2.2.2.1.2.1, hv.2.2.2.1.2.2.1, hf, hl, he.2.2.1.mono fun g h => h C hC⟩
  exact ⟨e C, hv, h2, (gapB_congr hK.1 hy.chart (gp.same_cov hy) h1).toG (chart_congr hy.chart (gp.same_cov hy))⟩

end IGBlueprint.Lib.N69_4Use
