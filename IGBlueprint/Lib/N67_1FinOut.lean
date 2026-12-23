import IGBlueprint.Lib.N67_1FinLap
import IGBlueprint.Lib.N51_3FinSwa
import IGBlueprint.Lib.N51_3FinBrb
import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N49_5FinGeo
import IGBlueprint.Lib.N49_5FinPth
import IGBlueprint.Lib.N60_2Fin
import IGBlueprint.Lib.N51_1FinTreGeo
import IGBlueprint.Lib.N47_4FinTls

/-!
# Node 67.1: the banks of a two-ended word miss the outward point `0`

The outward `0` is the inward infinity. The chord separates `u` from infinity before its end (`N51_3Fin.BTree.swallow`), the radial path to `u` agrees with the chord up
to this separation (35.3) and stays in the closure of the component of `u`. So it misses infinity (`miss_pole`), and its lift, which contains the banks, misses the
outward `0` (`lift_miss`). This is the last paragraph of the proof of 67.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv exists_cell isClosed_past past_mono Open35_3)
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_anti trace_past split_ae)
open IGBlueprint.Lib.N49_1Fin (Ur Cr sv_cr)
open IGBlueprint.Lib.N49_2Fin (tipH branch_clock Ur_anti)
open IGBlueprint.Lib.N51_3Fin (BTree Chordlike)

local notation "I" => unitInterval
local notation "tB" => IGBlueprint.Lib.N36_2Fin.targetBranch
local notation "rT" => IGBlueprint.Lib.N33_1Rep.radialTarget
local notation "iT" => IGBlueprint.Lib.N33_1Rep.interiorTarget

variable {K : ℝ} {w : Word} {u : ℂ} {r : Radial}

/-- The last time at which two points are available together. -/
def lastAv (c : Curve) (v x : Sph) : ℝ := sSup (insert 0 {t ∈ I | availableTogether half v x c t})

theorem lastAv_bdd (c : Curve) (v x : Sph) : BddAbove (insert (0:ℝ) {t ∈ I | availableTogether half v x c t}) :=
  ⟨1, by rintro t (rfl | ht); exacts [zero_le_one, ht.1.2]⟩

theorem lastAv_mem (c : Curve) (v x : Sph) : lastAv c v x ∈ I :=
  ⟨le_csSup (lastAv_bdd c v x) (mem_insert _ _), csSup_le (insert_nonempty _ _) (by rintro t (rfl | ht); exacts [zero_le_one, ht.1.2])⟩

/-- **The radial path at infinity**: then infinity is available up to this time, and the path up to the separation is at infinity. -/
theorem radial_reach (h : N47_2Fin.Whole r) (hu : u ∈ H) (hp : pole ∈ (r.path.map (diskToHalf u)).trace) :
    pole ∈ ((r.path.map (diskToHalf u)).toSplit half pole (pt u)).trace := by
  obtain ⟨Φ, hm, hI, hrun, hpast, hsur, hone⟩ := branch_clock h hu
  set b := r.path.map (diskToHalf u) with hb
  obtain ⟨ρ, hρ, hρp⟩ := hp
  obtain ⟨f1, f2, f3, f4⟩ := N47_4Fin.run_firstTime_mem (Y := b) (A := {pole}) isClosed_singleton hρ hρp
  set τ := b.firstTime {pole} with hτ
  have hτ1 : τ < 1 := lt_of_le_of_ne f2.2 fun e => by
    rw [e, hone] at f1; exact OnePoint.coe_ne_infty _ f1
  obtain ⟨t₀, ht₀⟩ := hsur τ ⟨f2.1, hτ1⟩
  have hle : τ ≤ lastAv b pole (pt u) := by
    refine le_of_forall_lt fun ρ' hρ' => ?_
    rcases lt_or_ge ρ' 0 with h0 | h0
    · exact h0.trans_le (lastAv_mem b pole (pt u)).1
    set ρ₁ := (ρ' + τ) / 2 with hρ₁
    have a1 : ρ' < ρ₁ := by rw [hρ₁]; linarith
    have a2 : ρ₁ < τ := by rw [hρ₁]; linarith
    have a3 : ρ₁ ∈ I := ⟨by linarith, by linarith⟩
    refine a1.trans_le (le_csSup (lastAv_bdd _ _ _) (mem_insert_of_mem _ ⟨a3, ?_⟩))
    obtain ⟨t, ht⟩ := hsur ρ₁ ⟨a3.1, a2.trans hτ1⟩
    have htt : t < t₀ := hm.lt_iff_lt.1 (by rw [ht, ht₀]; exact a2)
    show Av pole (pt u) (b.part 0 ρ₁)
    have e1 : (b.part 0 ρ₁).trace = Cr u r t := by rw [trace_past b a3, ← ht, hpast]
    obtain ⟨c1, -, c3⟩ := sv_cr h hu t
    refine ⟨?_, by rw [e1]; exact c1.off, Ur u r t, ?_, ?_, c1.mem_closure⟩
    · rw [trace_past b a3]
      rintro ⟨q, hq, e⟩
      exact absurd (f4 q ⟨hq.1, hq.2.trans a3.2⟩ e) (not_le.2 (hq.2.trans_lt a2))
    · rw [e1]
      exact ⟨pt u, (⟨⟨u, hu, rfl⟩, c1.off⟩ : pt u ∈ half \ Cr u r t), c3⟩
    · have e2 : tipH u r t₀ = pole := by rw [← hrun, ht₀]; exact f1
      have e3 : r.tip t₀ ∈ closure (r.dom t₀) :=
        closure_mono (h.gen t₀).2.2.1.image_eq.subset ((((h.gen t₀).1 _ (RadSew.mem_closure_D_cis (r.W t₀))).mono subset_closure).mem_closure_image
          (RadSew.mem_closure_D_cis _))
      have e4 : tipH u r t₀ ∈ closure (Ur u r t₀) := by
        unfold Ur; rw [image_image]
        exact map_mem_closure (f := fun z : ℂ => diskToHalf u (pt z)) ((N59_2Fin.continuous_diskToHalf u hu).comp OnePoint.continuous_coe) e3 (mapsTo_image _ _)
      rw [e2] at e4
      exact closure_mono (Ur_anti htt.le) e4
  show pole ∈ (b.part 0 (lastAv b pole (pt u))).trace
  rw [trace_past b (lastAv_mem _ _ _)]
  exact ⟨τ, ⟨f2.1, hle⟩, f1⟩

/-- **The chord up to the separation misses infinity.** -/
theorem chord_free {c : Curve} (hE : N36_2Fin.Ends c pole) (hu : u ∈ H) (hs : ∃ ρ ∈ Ico (0:ℝ) 1, pt u ∉ Sv (Past c ρ) pole) :
    pole ∉ (c.toSplit half pole (pt u)).trace := by
  obtain ⟨ρ, hρ, h1⟩ := hs
  have hρI : ρ ∈ I := ⟨hρ.1, hρ.2.le⟩
  have hpm : pole ∈ closure half := N17_2Chart.pole_mem
  have hn : ¬ Av pole (pt u) (c.part 0 ρ) := by
    rintro ⟨h2, h3, A, ⟨p, hp, rfl⟩, h5, h6⟩
    rw [trace_past c hρI] at h2 h3 hp h5 h6
    have hC := isClosed_past c ρ
    have g1 := exists_cell hC hpm h2
    obtain ⟨N, n1, n2, n3⟩ := g1.near
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 h5 N n1 n2
    have hx2 := connectedComponentIn_subset _ _ hx'
    have e1 : Sv (Past c ρ) pole = connectedComponentIn (half \ Past c ρ) p := by
      rw [g1.comp_eq (n3 ⟨hx, hx2.1⟩), connectedComponentIn_eq hx']
    have g2 := exists_cell hC (subset_closure ⟨u, hu, rfl⟩) h3
    obtain ⟨M, m1, m2, m3⟩ := g2.near
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h6 M m1 m2
    have hy2 := connectedComponentIn_subset _ _ hy'
    have e2 : Sv (Past c ρ) (pt u) = connectedComponentIn (half \ Past c ρ) p := by
      rw [g2.comp_eq (m3 ⟨hy, hy2.1⟩), connectedComponentIn_eq hy']
    exact h1 (by rw [e1, ← e2]; exact m3 ⟨m2, ⟨u, hu, rfl⟩⟩)
  have hle : lastAv c pole (pt u) ≤ ρ := by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨ht, hav⟩)
    · exact hρ.1
    by_contra hlt
    refine hn (av_anti hu ?_ hav)
    rw [trace_past c hρI, trace_past c ht]
    exact past_mono c (not_le.1 hlt).le
  show pole ∉ (c.part 0 (lastAv c pole (pt u))).trace
  rw [trace_past c (lastAv_mem _ _ _)]
  rintro ⟨t, ht, e⟩
  have := hE.2 t ⟨ht.1, ht.2.trans (lastAv_mem _ _ _).2⟩ e
  linarith [ht.2, hρ.2]

/-- The boundary branches of a two-ended word (as `N51_3Fin.branchStep`, which only uses 35.3). -/
theorem tree_ae (h35 : Open35_3) (hK : narrow K) (hw : w.twoEnded K) {e : BoundaryList} (he : e.good) :
    ∀ᵐ g ∂w.field K, BTree (range e) fun v => tB K w v g := by
  have hS : (range e).Countable := countable_range e
  have hsub : range e ⊆ frontier half := he.1
  have hb := N51_3Fin.two_branching hK.1 hw
  have h1 : ∀ᵐ g ∂w.field K, ∀ v ∈ range e, v ≠ pt 0 → Chordlike (tB K w v g) v :=
    (ae_ball_iff hS).2 fun v hv => by
      by_cases h : v = pt 0
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [N51_3Fin.branch_like hK hw (hsub hv) h] with g hg _ using hg
  have h2 : ∀ᵐ g ∂w.field K, ∀ u ∈ range e, ∀ v ∈ range e, u ≠ v →
      (tB K w u g).toSplit half u v = (tB K w v g).toSplit half u v :=
    (ae_ball_iff hS).2 fun u hu => (ae_ball_iff hS).2 fun v hv => by
      by_cases h : u = v
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [split_ae h35 hK hb (frontier_subset_closure (hsub hu)) (frontier_subset_closure (hsub hv)) h] with g hg _ using hg
  have h3 : ∀ᵐ g ∂w.field K, ∀ u ∈ range e, ∀ v ∈ range e, u ≠ pt 0 → v ≠ pt 0 → u ≠ v → u ∈ (tB K w v g).trace →
      (N51_3Fin.sg v < 0 → N51_3Fin.sg u < N51_3Fin.sg v ∨ 0 < N51_3Fin.sg u) ∧ (0 < N51_3Fin.sg v → N51_3Fin.sg v < N51_3Fin.sg u ∨ N51_3Fin.sg u < 0) :=
    (ae_ball_iff hS).2 fun u hu => (ae_ball_iff hS).2 fun v hv => by
      by_cases h : u ≠ pt 0 ∧ v ≠ pt 0 ∧ u ≠ v
      · filter_upwards [N51_3Fin.branch_clause hK hw (hsub hu) (hsub hv) h.1 h.2.1 h.2.2] with g hg _ _ _ using hg
      · exact ae_of_all _ fun _ a b c => absurd ⟨a, b, c⟩ h
  filter_upwards [h1, h2, h3] with g g1 g2 g3
  exact ⟨hsub, fun v hv h0 => (g1 v hv h0).start, fun v hv h0 => (g1 v hv h0).trace, fun v hv h0 => (g1 v hv h0).runs,
    fun v hv h0 => (g1 v hv h0).fresh, fun u hu v hv _ _ h => g2 u hu v hv h, g3⟩

/-- **The radial path of a two-ended word misses infinity.** -/
theorem miss_pole (h35 : Open35_3) (hK : narrow K) (hw : w.twoEnded K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    N49_3Fin.Run (w.circular K u) (rT K w u g) ∧ (rT K w u g).W 0 = 2 * u.arg ∧ pole ∉ (iT K w u g).trace := by
  obtain ⟨e, he⟩ := N51_3Fin.exists_good
  have hb := N51_3Fin.two_branching hK.1 hw
  have hpu : pole ≠ pt u := (OnePoint.coe_ne_infty u).symm
  filter_upwards [tree_ae h35 hK hw he, N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K w hK hb u hu,
    split_ae h35 hK hb (frontier_subset_closure N17_2Far.pole_mem_frontier) (subset_closure ⟨u, hu, rfl⟩) hpu] with g g1 ⟨g2, g3⟩ g4
  refine ⟨g2, g3, fun hp => ?_⟩
  have h1 := chord_free (g1.runs pole he.2.1 (OnePoint.infty_ne_coe _)).1 hu (g1.swallow he.2.1 he.2.2 hu)
  rw [g4, N49_5Fin.target_int hu g] at h1
  exact h1 (radial_reach g2.whole hu hp)

/-- **The lift misses the outward `0`.** -/
theorem lift_miss (h35 : Open35_3) (hK : narrow K) (hw : w.twoEnded K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    ∀ x ∈ (N56_9Fin.fullLift K w u g).trace, coverOut u x ≠ pt 0 := by
  filter_upwards [miss_pole h35 hK hw hu] with g ⟨g1, g2, g3⟩ x hx e
  obtain ⟨h1, h2, -⟩ := N49_5Fin.up_of_path hu g1.whole g1.gen g2
  refine g3 ?_
  have h3 : coverIn u x = pole := by
    have h4 : exchange (coverIn u x) = pt 0 := e
    have h5 : exchange pole = pt 0 := N17_2Ends.exchange_pole
    exact ex_inj (h4.trans h5.symm)
  rw [← h2, ← h3]
  exact (N59_2Fin.map_facts' (N19_2.isCompact_trace _) subset_rfl h1.cont).2.2 ▸ mem_image_of_mem _ hx

end IGBlueprint.Lib.N67_1Fin
