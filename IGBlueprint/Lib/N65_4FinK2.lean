import IGBlueprint.Lib.N51_3FinSwa
import IGBlueprint.Lib.N51_3FinBrb
import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N49_5FinGeo
import IGBlueprint.Lib.N49_5FinPth
import IGBlueprint.Lib.N60_2Fin
import IGBlueprint.Lib.N60_1FinScrMap
import IGBlueprint.Lib.N51_1FinTreGeo
import IGBlueprint.Lib.N47_4FinTls
import IGBlueprint.Lib.N49_2FinEnd
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 65.4, `LeaveStep`: a fixed point of the line is not on the radial path

The argument of `N67_1FinOut` (there for infinity) for every point `v` of the line. The branch to `v` separates `u` from `v` before its end, the path to `u` agrees with
the branch up to the separation (35.3) and stays in the closure of the component of `u`. `pole_cut`: the separation for the chord. `real_cut`: for the branch to a real
point, by the change of the target (the root words stay two-ended).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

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

variable {K : ℝ} {w : Word} {u : ℂ} {r : Radial} {v : Sph}

/-! ### Two points on a path -/

/-- The last time at which two points are available together. -/
def lastTog (c : Curve) (v x : Sph) : ℝ := sSup (insert 0 {t ∈ I | availableTogether half v x c t})

theorem lastTog_bdd (c : Curve) (v x : Sph) : BddAbove (insert (0:ℝ) {t ∈ I | availableTogether half v x c t}) :=
  ⟨1, by rintro t (rfl | ht); exacts [zero_le_one, ht.1.2]⟩

theorem lastTog_mem (c : Curve) (v x : Sph) : lastTog c v x ∈ I :=
  ⟨le_csSup (lastTog_bdd c v x) (mem_insert _ _), csSup_le (insert_nonempty _ _) (by rintro t (rfl | ht); exacts [zero_le_one, ht.1.2])⟩

/-- **The radial path at `v`**: the path up to the separation is at `v`. -/
theorem reach_at (h : N47_2Fin.Whole r) (hu : u ∈ H) (hv : v ≠ pt u) (hp : v ∈ (r.path.map (diskToHalf u)).trace) :
    v ∈ ((r.path.map (diskToHalf u)).toSplit half v (pt u)).trace := by
  obtain ⟨Φ, hm, hI, hrun, hpast, hsur, hone⟩ := branch_clock h hu
  set b := r.path.map (diskToHalf u) with hb
  obtain ⟨ρ, hρ, hρp⟩ := hp
  obtain ⟨f1, f2, f3, f4⟩ := N47_4Fin.run_firstTime_mem (Y := b) (A := {v}) isClosed_singleton hρ hρp
  set τ := b.firstTime {v} with hτ
  have hτ1 : τ < 1 := lt_of_le_of_ne f2.2 fun e => by
    rw [e, hone] at f1; exact hv (id f1 : pt u = v).symm
  obtain ⟨t₀, ht₀⟩ := hsur τ ⟨f2.1, hτ1⟩
  have hle : τ ≤ lastTog b v (pt u) := by
    refine le_of_forall_lt fun ρ' hρ' => ?_
    rcases lt_or_ge ρ' 0 with h0 | h0
    · exact h0.trans_le (lastTog_mem b v (pt u)).1
    set ρ₁ := (ρ' + τ) / 2 with hρ₁
    have a1 : ρ' < ρ₁ := by rw [hρ₁]; linarith
    have a2 : ρ₁ < τ := by rw [hρ₁]; linarith
    have a3 : ρ₁ ∈ I := ⟨by linarith, by linarith⟩
    refine a1.trans_le (le_csSup (lastTog_bdd _ _ _) (mem_insert_of_mem _ ⟨a3, ?_⟩))
    obtain ⟨t, ht⟩ := hsur ρ₁ ⟨a3.1, a2.trans hτ1⟩
    have htt : t < t₀ := hm.lt_iff_lt.1 (by rw [ht, ht₀]; exact a2)
    show Av v (pt u) (b.part 0 ρ₁)
    have e1 : (b.part 0 ρ₁).trace = Cr u r t := by rw [trace_past b a3, ← ht, hpast]
    obtain ⟨c1, -, c3⟩ := sv_cr h hu t
    refine ⟨?_, by rw [e1]; exact c1.off, Ur u r t, ?_, ?_, c1.mem_closure⟩
    · rw [trace_past b a3]
      rintro ⟨q, hq, e⟩
      exact absurd (f4 q ⟨hq.1, hq.2.trans a3.2⟩ e) (not_le.2 (hq.2.trans_lt a2))
    · rw [e1]
      exact ⟨pt u, (⟨⟨u, hu, rfl⟩, c1.off⟩ : pt u ∈ half \ Cr u r t), c3⟩
    · have e2 : tipH u r t₀ = v := by rw [← hrun, ht₀]; exact f1
      have e3 : r.tip t₀ ∈ closure (r.dom t₀) :=
        closure_mono (h.gen t₀).2.2.1.image_eq.subset ((((h.gen t₀).1 _ (RadSew.mem_closure_D_cis (r.W t₀))).mono subset_closure).mem_closure_image
          (RadSew.mem_closure_D_cis _))
      have e4 : tipH u r t₀ ∈ closure (Ur u r t₀) := by
        unfold Ur; rw [image_image]
        exact map_mem_closure (f := fun z : ℂ => diskToHalf u (pt z)) ((N59_2Fin.continuous_diskToHalf u hu).comp OnePoint.continuous_coe) e3 (mapsTo_image _ _)
      rw [e2] at e4
      exact closure_mono (Ur_anti htt.le) e4
  show v ∈ (b.part 0 (lastTog b v (pt u))).trace
  rw [trace_past b (lastTog_mem _ _ _)]
  exact ⟨τ, ⟨f2.1, hle⟩, f1⟩

/-- **A branch to `v` up to the separation misses `v`.** -/
theorem free_at {c : Curve} (hE : N36_2Fin.Ends c v) (hu : u ∈ H) (hs : ∃ ρ ∈ Ico (0:ℝ) 1, ¬ Av v (pt u) (c.part 0 ρ)) :
    v ∉ (c.toSplit half v (pt u)).trace := by
  obtain ⟨ρ, hρ, hn⟩ := hs
  have hρI : ρ ∈ I := ⟨hρ.1, hρ.2.le⟩
  have hle : lastTog c v (pt u) ≤ ρ := by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨ht, hav⟩)
    · exact hρ.1
    by_contra hlt
    refine hn (av_anti hu ?_ hav)
    rw [trace_past c hρI, trace_past c ht]
    exact past_mono c (not_le.1 hlt).le
  show v ∉ (c.part 0 (lastTog c v (pt u))).trace
  rw [trace_past c (lastTog_mem _ _ _)]
  rintro ⟨t, ht, e⟩
  have := hE.2 t ⟨ht.1, ht.2.trans (lastTog_mem _ _ _).2⟩ e
  linarith [ht.2, hρ.2]

/-! ### The chord of a two-ended word -/

/-- **The chord separates each interior point from infinity** before its end. -/
theorem pole_cut (h35 : Open35_3) (hK : narrow K) (hw : w.twoEnded K) : ∀ᵐ g ∂w.field K, N36_2Fin.Ends (graphPath K w g) pole ∧
    ∀ y ∈ H, ∃ ρ ∈ Ico (0:ℝ) 1, ¬ Av pole (pt y) ((graphPath K w g).part 0 ρ) := by
  obtain ⟨e, he⟩ := N51_3Fin.exists_good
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
  have hp0 : pole ≠ pt 0 := OnePoint.infty_ne_coe _
  filter_upwards [h1, h2, h3] with g g1 g2 g3
  have hT : BTree (range e) fun v => tB K w v g := ⟨hsub, fun v hv h0 => (g1 v hv h0).start, fun v hv h0 => (g1 v hv h0).trace,
    fun v hv h0 => (g1 v hv h0).runs, fun v hv h0 => (g1 v hv h0).fresh, fun u hu v hv _ _ h => g2 u hu v hv h, g3⟩
  have ep : tB K w pole g = graphPath K w g := by
    unfold N36_2Fin.targetBranch; rw [ite_eq_right hp0, ite_eq_left rfl]
  have hE := (hT.runs pole he.2.1 hp0).1
  simp only [ep] at hE
  refine ⟨hE, fun y hy => ?_⟩
  obtain ⟨ρ, hρ, h1⟩ := hT.swallow he.2.1 he.2.2 hy
  simp only [ep] at h1
  refine ⟨ρ, hρ, ?_⟩
  set c := graphPath K w g
  have hρI : ρ ∈ I := ⟨hρ.1, hρ.2.le⟩
  have hpm : pole ∈ closure half := N17_2Chart.pole_mem
  rintro ⟨h2, h3, A, ⟨p, hp, rfl⟩, h5, h6⟩
  rw [trace_past c hρI] at h2 h3 hp h5 h6
  have hC := isClosed_past c ρ
  have g1 := exists_cell hC hpm h2
  obtain ⟨N, n1, n2, n3⟩ := g1.near
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 h5 N n1 n2
  have hx2 := connectedComponentIn_subset _ _ hx'
  have e1 : Sv (Past c ρ) pole = connectedComponentIn (half \ Past c ρ) p := by
    rw [g1.comp_eq (n3 ⟨hx, hx2.1⟩), connectedComponentIn_eq hx']
  have g2 := exists_cell hC (subset_closure ⟨y, hy, rfl⟩) h3
  obtain ⟨M, m1, m2, m3⟩ := g2.near
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h6 M m1 m2
  have hz2 := connectedComponentIn_subset _ _ hz'
  have e2 : Sv (Past c ρ) (pt y) = connectedComponentIn (half \ Past c ρ) p := by
    rw [g2.comp_eq (m3 ⟨hz, hz2.1⟩), connectedComponentIn_eq hz']
  exact h1 (by rw [e1, ← e2]; exact m3 ⟨m2, ⟨y, hy, rfl⟩⟩)

/-- **The separation in other coordinates.** -/
theorem cut_map {c : Curve} (T : Sph ≃ₜ Sph) (hT : T '' half = half) (hE : N36_2Fin.Ends c v) {p : Sph} {ρ : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1)
    (h : ¬ Av v p (c.part 0 ρ)) : ∃ ρ' ∈ Ico (0:ℝ) 1, ¬ Av (T v) (T p) ((c.map T).part 0 ρ') := by
  have hF : ContinuousOn (T ∘ c.run) I := (T.continuous.comp (N17_2Window.continuous_run c)).continuousOn
  have hρI : ρ ∈ I := ⟨hρ.1, hρ.2.le⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, N62_7Fin.Clocked (T ∘ c.run) φ := N62_7Fin.exists_clocked hF
  have e0 : c.map T = Curve.ofFun (T ∘ c.run) := rfl
  have hφI := hφ.maps hρI
  refine ⟨φ ρ, ⟨hφI.1, lt_of_le_of_ne hφI.2 fun e => ?_⟩, ?_⟩
  · have h1 := hφ.run ρ hρI
    have h2 := hφ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [e] at h1; rw [hφ.one] at h2
    exact absurd (hE.2 ρ hρI ((T.injective (h1.symm.trans h2)).trans hE.1)) hρ.2.ne
  · have htr : ((c.map T).part 0 (φ ρ)).trace = T '' (c.part 0 ρ).trace := by
      rw [trace_past _ hφI, trace_past c hρI]
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨s, hs, rfl⟩ := hφ.surj ⟨ht.1, ht.2.trans hφI.2⟩
        rcases le_total s ρ with h1 | h1
        · exact ⟨_, ⟨s, ⟨hs.1, h1⟩, rfl⟩, (hφ.run s hs).symm⟩
        · have h2 : φ s = φ ρ := le_antisymm ht.2 (hφ.mono hρI hs h1)
          exact ⟨_, ⟨ρ, ⟨hρ.1, le_rfl⟩, rfl⟩, by
            show T (c.run ρ) = (c.map T).run (φ s)
            rw [h2]; exact (hφ.run ρ hρI).symm⟩
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        have hsI : s ∈ I := ⟨hs.1, hs.2.trans hρ.2.le⟩
        exact ⟨φ s, ⟨(hφ.maps hsI).1, hφ.mono hsI hρI hs.2⟩, hφ.run s hsI⟩
    rintro ⟨h1, h2, A, h3, h4, h5⟩
    rw [htr] at h1 h2 h3
    rw [← hT, ← image_sdiff T.injective] at h3
    have h6 := N60_1Fin.isComp_homeo T.symm h3
    rw [← image_comp, show (T.symm ∘ T : Sph → Sph) = id from funext T.symm_apply_apply, image_id] at h6
    have hcl : ∀ q, T q ∈ closure A → q ∈ closure (T.symm '' A) := fun q hq => by
      rw [← T.symm.image_closure]
      exact ⟨T q, hq, T.symm_apply_apply q⟩
    exact h ⟨fun hm => h1 ⟨_, hm, rfl⟩, fun hm => h2 ⟨_, hm, rfl⟩, _, h6, hcl _ h4, hcl _ h5⟩

end IGBlueprint.Lib.N65_4Fin
