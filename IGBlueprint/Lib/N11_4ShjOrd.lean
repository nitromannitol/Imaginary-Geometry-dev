import IGBlueprint.Lib.N11_4ShbTip
import IGBlueprint.Lib.N11_4ShdTop
import IGBlueprint.Lib.N11_4SdmPce
import IGBlueprint.Lib.N11_4SsnPth

/-! # Node 11.4, the walk stroke by stroke: a stroke ends further along the flank than it starts, and the wall near an end without a box

`stroke_ord`: the clause `ord` of `Follows`. `dead_start`: up to the gate of an end without a box the wall of the pass is not positive (the argument is that of
`N11_4Shd.firstStep`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Pt Stroke)
open IGBlueprint.Lib.N11_4Sdg (BedOf sd runs_st)
open IGBlueprint.Lib.N11_4Sdj (Before)
open IGBlueprint.Lib.N7_3Fin (map_facts realPt_mem realPt_inj)
open IGBlueprint.Lib.N11_4Shb (way_fin live_tip stroke_cut' start_ne)
open IGBlueprint.Lib.N11_4Shd (line_eval tip_eq line_inj leg_dep leg_path leg_simple free_rdg)
open IGBlueprint.Lib.N11_4Sha (near_a fp_ends val_read win_cst)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B Dm : ℝ} {u : Curve × Curve} {m σ : Curve}

/-- **A stroke ends further along the flank than it starts.** -/
theorem stroke_ord (T : N11_4Sch.Site Φ Dm) (hx : Middle x) (b : BedOf Φ x y w φ) {z : Pt} (h : Live Φ w φ x y u m z) (hμ : z.μ = .launch) (hs : Stroke Φ z σ)
    {r r₀ : ℝ} (hr : fp (sd Φ) φ r = m.finish) (h0 : 0 ≤ r₀) (hr₀ : fp (sd Φ) φ r₀ = σ.finish) : r < r₀ := by
  have hcut := stroke_cut' T b h hs
  have e := way_fin T.geo h.way h.link
  have cφ : ContinuousOn φ (closure half) := (lane_of hx b).chart.2
  have iφ := (lane_of hx b).inj
  obtain ⟨c, h1, -, h3, h4⟩ : ∃ c, N11_4Sdg.Runs Φ.k (sd Φ) w c ∧ c.w.ready ∧ strokePath φ c = N11_4Sda.way u m ∧ z.d = tidyData φ c := by
    rcases h.mode with ⟨h1, -⟩ | ⟨-, -, -, h2⟩
    · rw [hμ] at h1; exact absurd h1 (by decide)
    · exact h2
  obtain ⟨hh, S⟩ := runs_st T.hk b.valid h1
  obtain ⟨G, hG⟩ := line_eval T.hk S
  have hpast : φ c.past.finish = m.finish := by
    rw [← e, ← h3]; exact (map_facts S.trav.walk.sub cφ).2.1.symm
  have tip : c.past.finish = realPt ((sd Φ).sign * r) :=
    iφ (S.trav.walk.sub (N7_3Fin.finish_mem _)) (realPt_mem _) (hpast.trans hr.symm)
  have e0 := tip_eq S hG tip
  -- the end of the stroke in the chart of the cursor
  obtain ⟨a, T₀, hF, hT, hle, eσ⟩ := hs.stage
  obtain ⟨q, hq, eq⟩ : ∃ q ∈ closure half, φ (c.chart q) = σ.finish := by
    have cl : (a.segment T₀).trace ⊆ closure half := by
      obtain ⟨S, Ω, h, e1, -⟩ := N11_4Sdm.cut_data hF hT hle
      rw [e1]; rintro _ ⟨z, hz, rfl⟩; exact N4_5.pt_mem_closure_half (h.im z hz)
    have cd : ContinuousOn z.d.f (closure half) := by
      rw [h4]
      exact cφ.comp S.trav.emb.cont S.trav.emb.maps
    refine ⟨(a.segment T₀).finish, cl (N7_3Fin.finish_mem _), ?_⟩
    rw [← eσ, (map_facts cl cd).2.1, h4]; rfl
  have eq' : c.chart q = realPt ((sd Φ).sign * r₀) := iφ (S.trav.emb.maps hq) (realPt_mem _) (eq.trans hr₀.symm)
  have hne : σ.finish ≠ m.finish := by rw [← hcut.start]; exact start_ne hs.simple
  have hpt : c.chart (pt 0) = c.past.finish := S.trav.tip.symm
  rcases N7_3.closure_half_cases (sd Φ) hq with h5 | h5 | ⟨v, hv, h5⟩ | ⟨v, hv, h5⟩ | h5
  · rw [h5, S.trav.emb.inf] at eq'
    exact absurd eq'.symm (OnePoint.coe_ne_infty _)
  · rw [h5, hpt] at eq
    exact absurd (eq.symm.trans hpast) hne
  · exact absurd (eq' ▸ S.trav.emb.up ⟨v, hv, h5.symm⟩) (N7_3Fin.realPt_not_half _)
  · have hv : 0 < (sd Φ).sign * v := hv
    have h6 : c.chart (realPt ((sd Φ).sign * ((sd Φ).sign * v))) = realPt ((sd Φ).sign * r₀) := by
      rw [N8_4Fin.ss]; exact (congrArg c.chart h5).trans eq'
    rw [hG.eq _ hv.le] at h6
    rw [← e0, ← line_inj _ h6]
    exact hG.mono self_mem_Ici hv.le hv
  · have h6 : c.chart q ∈ c.chart '' N7_3Fin.shut (sd Φ) := by
      rw [N7_3Fin.shut_eq]; exact mem_image_of_mem _ (Or.inr h5)
    rw [S.trav.left] at h6
    rcases h6 with ⟨v, hv, h6⟩ | h6
    · have hv : 0 < (sd Φ).opp.sign * v := hv
      rw [eq'] at h6
      rw [realPt_inj h6, N7_3Fin.sign_opp, neg_mul, N8_4Fin.ss] at hv
      linarith
    · exfalso
      refine hne ((hcut.meet ⟨N7_3Fin.finish_mem _, ?_⟩).trans hcut.start)
      have h7 : σ.finish ∈ (way u m).trace := by
        rw [← h3, ← eq]
        exact (map_facts S.trav.walk.sub cφ).2.2 ▸ mem_image_of_mem φ h6
      rwa [← e, N11_4Ssn.thr_finish h.way.simple]

/-- **Up to the gate of an end without a box the wall is not positive.** -/
theorem dead_start (T : N11_4Sch.Site Φ Dm) (hy : Before Φ y) (hx : Middle x) (b : Bd Φ w φ n B x y) (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) {r₀ : ℝ} (h0 : 0 < r₀)
    (hW : fp (sd Φ) φ r₀ ∈ Φ.W Φ.a) (hf : ∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) : ∀ q, 0 ≤ q → q < r₀ → w.val q ≤ 0 := by
  have L := lane_of hx b.bed
  have cφ := L.chart.2
  obtain ⟨l1, l2, l3⟩ := leg_facts (sd Φ) cφ 0 r₀
  have dep := leg_dep T hy hx b.bed hb h0 hW hf
  have e := leg_path T.geo b.bed cφ h0 hW hf
  have sP := leg_simple b.bed cφ h0
  have hh : (leg (sd Φ) φ 0 r₀).trace ⊆ closure half := by
    have up : MapsTo φ half half := fun p hp => L.sub (mem_image_of_mem φ hp)
    rw [l3 h0.le]
    rintro _ ⟨q, -, rfl⟩
    exact closure_mono up.image_subset (cφ.image_closure ⟨_, realPt_mem _, rfl⟩)
  have near := near_a T.geo T.base₀ hy sP (l1.trans (N11_4Shd.fp_zero b.bed)) hh dep
  rw [e, l3 h0.le] at near
  have dead : ∀ q, 0 < q → q < r₀ → w.val q ≤ 0 := fun q hq hq' => by
    have hn := near (mem_image_of_mem _ ⟨hq.le, hq'.le⟩)
    obtain ⟨c1, c2⟩ := fp_ends hx b.bed hq
    have h2 := val_read T.hp hx b hq (win_cst T.hp T.geo T.ok hy hx b hq hn)
    linarith [free_rdg T hb hn (wal_mem hx b.bed hq.le) c1 c2]
  intro q hq hq'
  rcases hq.eq_or_lt with rfl | h3
  · obtain ⟨z, h4, h5, h6⟩ := ((N7_3Fin.val_right w 0).and (((gt_mem_nhds h0).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    rw [← h4]; exact dead z h6 h5
  · exact dead q h3 hq'

end IGBlueprint.Lib.N11_4Shj
