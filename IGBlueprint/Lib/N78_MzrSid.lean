import IGBlueprint.Lib.N78_MzrTxt
import IGBlueprint.Lib.N78_MscSde
import IGBlueprint.Lib.N78_MxvPlc
import IGBlueprint.Lib.N78_MxvLnk
import IGBlueprint.Lib.N78_MofCrv
import IGBlueprint.Lib.N78_MypTop
import IGBlueprint.Lib.N9_8D

/-!
# Node 78.1, `JoinBackStep`, 6: the sides

`wit_side`: on `Base` a seed is on its side of the chord of the moving path. `wall_side`: a point which is joined to the wall point `y` off `X` is on the right of `X` exactly for `0 < y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.E3.Msc

attribute [-instance] IGBlueprint.curveTopology

/-- **The side of a seed of a trial.** -/
theorem wit_side {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) {j : Bool} {a b : Passage} (ho : orderedLifts a b (pr x j, pr x (!j))) {l : Lens}
    (hl : l.incident a (a.translate 1)) {z : ℂ} (hz : z ∈ H) (i : Bool) (hzs : Complex.exp (l.liftMap z) = e.seed i) {X : Curve} (hX : l.traversal b.packedLine = X) :
    onRight X z ↔ N78_Mxv.near e j i = true := by
  obtain ⟨l₀, h0⟩ := (hB.2.2.2.2.2.2.1 i).1
  obtain ⟨m, hok, hm⟩ := N78_Mxv.place_lens hB.2.2.1 ho h0
  obtain ⟨g1, -⟩ := N78_Mxv.gap_hel ho ⟨_, hm⟩
  have hc := N77_2Fin.core_of_ordered ho
  have hs : l.liftMap z ∈ a.gapRegion (a.translate 1) := by
    have h2 := N77_1Fin.Lin.dom_sub hl ((N77_1Fin.Lin.lift_ok hc hl).maps hz)
    exact h2
  have h1 : l.liftMap z = deck (-m) (e.logSeed i) := N78_Mlp.exp_inj ho hs g1 (by
    rw [hzs, N29_5Fin.exp_deck, N78_Mxv.exp_logSeed (N78_Mxv.seed_ne hB i)])
  obtain ⟨χ, T⟩ := Msc.exists_tra hc hl
  rw [hX] at T
  exact ((side_chart hc hl T hz h1 (N78_Mxv.near e j i)).1.1 ⟨_, hm⟩).2

open IGBlueprint.Lib.N9_8 in
/-- The closure of a pocket misses the wall off the curve on the other side. (`N9_8.not_mem_closure` for both sides.) -/
theorem far_wall {c : Curve} {p : Pocket} (hp : p.ofChord c) {y : ℝ} (hy : p.side.sign * y < 0) (hyt : realPt y ∉ c.trace) : realPt y ∉ closure (onSphere p.dom) := by
  have hchart := hp.2.2.2.2.1
  have hbase := hp.2.2.2.2.2.1
  have hbank := hp.2.2.2.2.2.2.2.1
  have hK : IsCompact (p.chart '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hchart.1.1.2
  have hsub : closure (onSphere p.dom) ⊆ p.chart '' closure half := by
    rw [← image_half hp]
    exact closure_minimal (image_mono subset_closure) hK.isClosed
  intro hmem
  obtain ⟨w, hw, hwy⟩ := hsub hmem
  rcases N78_Myp.cl_cases hw with h1 | rfl | ⟨r, rfl⟩
  · have h2 : p.chart w ∈ onSphere p.dom := by rw [← image_half hp]; exact mem_image_of_mem _ h1
    obtain ⟨u, hu, hu'⟩ := h2
    have hu2 := (dom_subset hp hu).1
    rw [OnePoint.coe_injective (hu'.trans hwy)] at hu2
    have : (0 : ℝ) < (y : ℂ).im := hu2
    simp at this
  · exact hyt (hwy ▸ hchart.1.2.2 ▸ N9_8.run_mem_trace c _)
  · rcases lt_trichotomy (p.side.sign * r) 0 with hr | hr | hr
    · have h1 : p.chart (realPt r) ∈ bank p.chart p.side.opp := by
        refine mem_image_of_mem _ (mem_physicalRay.2 ?_)
        rw [N6_6.opp_sign]; linarith
      rw [hbank] at h1
      exact hyt (hwy ▸ openTrace_part_subset c _ _ h1)
    · have hr0 : r = 0 := by
        rcases mul_eq_zero.1 hr with h | h
        · exact absurd h (by cases p.side <;> norm_num [Side.sign])
        · exact h
      have h2 : p.chart (pt 0) = c.run p.first := hchart.1.2.1
      refine hyt ?_
      rw [← hwy, hr0]
      show p.chart (pt ((0 : ℝ) : ℂ)) ∈ c.trace
      rw [Complex.ofReal_zero, h2]
      exact run_mem_trace c _
    · have h1 : p.chart (realPt r) ∈ p.base := by
        show p.chart (realPt r) ∈ p.chart '' p.side.physicalRay
        exact mem_image_of_mem _ (mem_physicalRay.2 hr)
      rw [hwy] at h1
      have h2 := mem_physicalRay.1 (hbase h1)
      linarith

/-- **The side read at the wall.** -/
theorem wall_side {X : Curve} (hX : N5_3Fin.Good X) {z : ℂ} (hz : z ∈ H) {c : Curve} (h0 : c.run 0 = pt z) (hin : ∀ v ∈ Ico (0:ℝ) 1, c.run v ∈ half) {y : ℝ} (hy : y ≠ 0)
    (h1 : c.run 1 = realPt y) (hoff : ∀ v ∈ Icc (0:ℝ) 1, c.run v ∉ X.trace) : onRight X z ↔ 0 < y := by
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc := N1_2.continuousOn_run c
  -- the preimage in the plane
  have hval : ∀ v ∈ Icc (0:ℝ) 1, pt (value (c.run v)) = c.run v := fun v hv => by
    rcases hv.2.eq_or_lt with h | h
    · rw [h, h1]; rfl
    · obtain ⟨w, -, e⟩ := hin v ⟨hv.1, h⟩; rw [← e]; rfl
  have hcv : ContinuousOn (fun v => value (c.run v)) (Icc 0 1) := fun v hv => by
    have h2 : ContinuousAt value (c.run v) := by rw [← hval v hv]; exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact h2.comp_continuousWithinAt (hc v hv)
  have hS : (fun v => value (c.run v)) '' Ico 0 1 ⊆ connectedComponentIn (H \ X.finiteTrace) z := by
    refine (isPreconnected_Ico.image _ (hcv.mono Ico_subset_Icc_self)).subset_connectedComponentIn ⟨0, ⟨le_rfl, one_pos⟩, by show value (c.run 0) = z; rw [h0]; rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, fun h => hoff v (Ico_subset_Icc_self hv) (hval v (Ico_subset_Icc_self hv) ▸ h)⟩
    obtain ⟨w, hw, e⟩ := hin v hv
    show value (c.run v) ∈ H
    rw [← e]; exact hw
  have hcl : (y : ℂ) ∈ closure (connectedComponentIn (H \ X.finiteTrace) z) := by
    have h2 : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact m1
    have h3 := ((hcv 1 m1).mono Ico_subset_Icc_self).mem_closure_image h2
    have h4 : value (c.run 1) = (y : ℂ) := by rw [h1]; rfl
    rw [h4] at h3
    exact closure_mono hS h3
  have hyX : (y : ℂ) ∉ X.finiteTrace := fun h => hoff 1 m1 (by rw [h1]; exact h)
  constructor
  · intro hr
    by_contra hn
    have hneg : y < 0 := lt_of_le_of_ne (not_lt.1 hn) hy
    obtain ⟨𝔭, hp⟩ := exists_at hX hz (h0 ▸ hoff 0 m0)
    have hs := (onRight_iff hp).1 hr
    have hd : connectedComponentIn (H \ X.finiteTrace) z = points 𝔭.dom := by
      have h2 := at_dom hp
      obtain ⟨w, -, hw⟩ := hp.1.2.2.2.1
      rw [hw] at h2 ⊢
      exact (connectedComponentIn_eq h2).symm
    rw [hd] at hcl
    exact far_wall hp.1 (by rw [hs]; show 1 * y < 0; linarith) hyX (mem_closure_image OnePoint.continuous_coe.continuousAt hcl)
  · exact fun h => ⟨y, h, hyX, hcl⟩

end IGBlueprint.Lib.N78_Mzr
