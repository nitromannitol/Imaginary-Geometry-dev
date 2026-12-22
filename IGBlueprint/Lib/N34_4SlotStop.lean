import IGBlueprint.Lib.N34_4SlotCap
import IGBlueprint.Lib.N27_4HeldExit
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 34.4: the chart of a slot stops at its exit and reads the restarted segment
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_4 InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12
open N27_4CapBoundary

theorem closedHalf_sub_cl {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    closedHalf r ⊆ closure (halfDisk s) := fun z hz =>
  closure_mono (inter_subset_inter_right _ (ball_subset_ball hrs))
    (closedHalf_subset_closure hr hz)

theorem SlotCap.extH_eq {F : ℂ → ℂ} {K : Set ℂ} {c₁ c₂ : Curve} {s₀ t₁ : ℝ}
    (hF : SlotCap F K c₁ c₂ s₀ t₁) {z : ℂ} (hz : z ∈ shoreDisk 4) : extH F z = F z := by
  unfold extH
  split_ifs with h
  · rfl
  have h1 : closure (halfDisk 4) ∈ 𝓝[H] z := by
    have h2 : Metric.ball (0 : ℂ) 4 ∈ 𝓝[H] z :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz.2))
    filter_upwards [h2, self_mem_nhdsWithin] with w hw hwH
    exact subset_closure ⟨hwH, hw⟩
  have hzcl : z ∈ closure (halfDisk 4) :=
    closedHalf_sub_cl (s := 4) (r := ‖z‖ + (4 - ‖z‖) / 2)
      (by linarith [hz.2, norm_nonneg z]) (by linarith [hz.2])
      ⟨hz.1, by linarith [hz.2]⟩
  haveI := neBot_nhdsWithin_H hz.1
  exact ((hF.cont z hzcl).tendsto.mono_left (nhdsWithin_le_of_mem h1)).limUnder_eq

theorem slot_cap_stop {e : Side} {c₁ c₂ : Curve} {F : ℂ → ℂ} {K : Set ℂ} {s₀ t₁ : ℝ}
    (hF : SlotCap F K c₁ c₂ s₀ t₁) {a b : Passage} (hb : ∀ u, b.pos u = value (c₂.run u))
    {R : RecordCap} (hR : R.valid e a b) (hRt : R.incoming = t₁)
    (hE : EqOn F R.chart.f (closure (halfDisk 2)))
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {t₀ : ℝ} {S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f K S (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s₀ t₀ t₁)
    {G : ℂ → ℂ} (c : N27_4HeldCut.CapChart h K F G) (W : Word) (α : ℂ → ℝ) :
    (⟨W, pt ∘ G ∘ value, α⟩ : Launch).segment (N6_3Nest.semiNest 1)
      (Q.liftedFuture (φ t₁)) = R.segment b := by
  obtain ⟨hr2, -, -, hfin, hinc, -, -, -, -, hin, hout⟩ := hR
  rw [hRt] at hinc hin
  have htfin : R.finish < 1 := hfin.2.1
  obtain ⟨R', hR'g, hR'c, hlift, hR'0, hR'H, hR'e⟩ :=
    N27_4StageRestart.exists_restart h.gen h.cont h.zero h.life h.τ_pos
  have h14 : closedHalf 1 ⊆ closure (halfDisk 4) := closedHalf_sub_cl one_pos (by norm_num)
  have h12 : closedHalf 1 ⊆ closure (halfDisk 2) := closedHalf_sub_cl one_pos one_le_two
  have h1s : closedHalf 1 ⊆ shoreDisk 4 := fun z hz => ⟨hz.1, hz.2.trans_lt (by norm_num)⟩
  set inv : ℂ → ℂ := Function.invFunOn F (closedHalf 1) with hinvdef
  have hinj1 : InjOn F (closedHalf 1) := hF.inj.mono h14
  have hinv : ∀ z ∈ closedHalf 1, inv (extH F z) = z := fun z hz => by
    rw [hF.extH_eq (h1s hz)]; exact hinj1.leftInvOn_invFunOn hz
  obtain ⟨rad, hrad⟩ := hF.cpt.isBounded.subset_ball (0 : ℂ)
  have hK' : ∀ y ∈ K, dist y 0 < rad := fun y hy => hrad hy
  have hcl : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  -- the point of the unit arc that the incoming curve reaches at the finish time
  obtain ⟨w, ⟨hwH, hwc⟩, hwe⟩ := hout
  rw [hcl] at hwH
  have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hwc
  have hw1 : w ∈ closedHalf 1 := ⟨hwH, hwn.le⟩
  have hFw : F w = value (c₂.run R.finish) := by
    rw [hE (h12 hw1), hwe, hb]
  -- the values before the finish time
  have hbefore : ∀ u ∈ Ico t₁ R.finish, ∃ v, v ∈ closedHalf 1 ∧ ‖v‖ < 1 ∧
      F v = value (c₂.run u) := by
    intro u hu
    obtain ⟨v, ⟨hvH, hvb⟩, hve⟩ := hin u hu
    rw [hcl] at hvH
    have hvn : ‖v‖ < 1 := mem_ball_zero_iff.1 hvb
    have hv1 : v ∈ closedHalf 1 := ⟨hvH, hvn.le⟩
    exact ⟨v, hv1, hvn, by rw [hE (h12 hv1), hve, hb]⟩
  have ht0 : 0 ≤ t₁ := hinc.1.le
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn htfin
  have hmem : (β : ℝ) ∈ N27_4HeldCut.CapChart.ExitSet t₁ (fun u => value (c₂.run u)) inv 0 rad := by
    refine ⟨β, hinc.2.trans hβ1, rfl, hβ2, fun m => ?_⟩
    by_contra hcon
    push_neg at hcon
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hcpt : IsCompact (F '' closedHalf (1 - δ)) := by
      have hsub : closedHalf (1 - δ) ⊆ closedHalf 1 := fun z hz =>
        ⟨hz.1, hz.2.trans (by linarith)⟩
      exact (isCompact_closedHalf _).image_of_continuousOn (hF.cont.mono (hsub.trans h14))
    have hsubI : Ioo t₁ R.finish ∩ range ((↑) : ℚ → ℝ) ⊆
        (fun u => value (c₂.run u)) ⁻¹' (F '' closedHalf (1 - δ)) := by
      rintro u ⟨hu, q, rfl⟩
      obtain ⟨h1, -⟩ := hcon q hu.1.le (hu.2.trans hβ1).le
      obtain ⟨v, hv1, -, hve⟩ := hbefore q ⟨hu.1.le, hu.2⟩
      have hiv : inv (value (c₂.run q)) = v := by
        rw [← hve]; exact hinj1.leftInvOn_invFunOn hv1
      rw [hiv] at h1
      exact ⟨v, ⟨hv1.1, h1⟩, hve⟩
    have hcl1 : R.finish ∈ closure (Ioo t₁ R.finish ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 : closure (Ioo t₁ R.finish) ⊆
          closure (Ioo t₁ R.finish ∩ range ((↑) : ℚ → ℝ)) :=
        closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
          isClosed_closure
      apply h1
      rw [closure_Ioo hinc.2.ne]
      exact right_mem_Icc.2 hinc.2.le
    have hbc : ContinuousAt (fun u => value (c₂.run u)) R.finish :=
      h.b_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨ht0.trans_lt hinc.2, htfin⟩)
    have h2 : value (c₂.run R.finish) ∈ F '' closedHalf (1 - δ) := by
      have h3 := hbc.continuousWithinAt.mem_closure_image hcl1
      exact closure_minimal (image_subset_iff.2 hsubI) hcpt.isClosed h3
    obtain ⟨y, hy, hye⟩ := h2
    have hy1 : y ∈ closedHalf 1 := ⟨hy.1, hy.2.trans (by linarith)⟩
    have hyw : y = w := hinj1 hy1 hw1 (hye.trans hFw.symm)
    have := hy.2
    rw [hyw, hwn] at this
    linarith
  have hbdd : BddBelow (insert 1 (N27_4HeldCut.CapChart.ExitSet t₁ (fun u => value (c₂.run u)) inv 0 rad)) := by
    refine ⟨min 1 t₁, ?_⟩
    rintro x (rfl | ⟨q, hq, rfl, -, -⟩)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans hq.le
  have hlt : sInf (insert 1 (N27_4HeldCut.CapChart.ExitSet t₁ (fun u => value (c₂.run u)) inv 0 rad)) < 1 :=
    (csInf_le hbdd (mem_insert_of_mem _ hmem)).trans_lt hβ2
  obtain ⟨h1, z, hzc, -, hzin, hzf, hzn, hz⟩ := c.exit hR'c hR'0 hR'H hR'e hinv hK' hlt
  set tf := sInf (insert 1 (N27_4HeldCut.CapChart.ExitSet t₁ (fun u => value (c₂.run u)) inv 0 rad))
    with htfdef
  have hzs : ∀ u ∈ Icc t₁ tf, z u ∈ closedHalf 1 := fun u hu => by
    rcases hu.2.lt_or_eq with hlt' | heq
    · have h2 := hzin u ⟨hu.1, hlt'⟩
      exact ⟨h2.1, h2.2.le⟩
    · rw [heq]; exact hzf
  have hzE : ∀ u ∈ Icc t₁ tf, F (z u) = value (c₂.run u) := fun u hu => by
    rw [← hF.extH_eq (h1s (hzs u hu))]; exact (hz u hu).1
  have htfeq : tf = R.finish := by
    rcases lt_trichotomy tf R.finish with hlt' | heq | hgt
    · exfalso
      obtain ⟨v, hv1, hvn, hve⟩ := hbefore tf ⟨h1.le, hlt'⟩
      have h2 : z tf = v := hinj1 (hzs tf ⟨h1.le, le_rfl⟩) hv1
        ((hzE tf ⟨h1.le, le_rfl⟩).trans hve.symm)
      rw [h2] at hzn
      exact hvn.ne hzn
    · exact heq
    · exfalso
      have h2 := hzin R.finish ⟨hinc.2.le, hgt⟩
      have h3 : z R.finish = w := hinj1 (hzs _ ⟨hinc.2.le, hgt.le⟩) hw1
        ((hzE _ ⟨hinc.2.le, hgt.le⟩).trans hFw.symm)
      have h4 := h2.2
      rw [h3, hwn] at h4
      exact lt_irrefl _ h4
  have hL : (⟨W, pt ∘ G ∘ value, α⟩ : Launch).segment (N6_3Nest.semiNest 1)
        (Q.liftedFuture (φ t₁)) =
      (R'.path.through ((pt ∘ G ∘ value) '' (N6_3Nest.arc 1).trace)).map
        (InverseOn (pt ∘ G ∘ value)
          (closure (onSphere (N6_3Nest.semiCap 3).inside))) := by
    have h3 : (N6_3Nest.semiNest 1).outer = N6_3Nest.semiCap 3 := by
      change N6_3Nest.semiCap (3 * 1) = N6_3Nest.semiCap 3
      rw [mul_one]
    rw [hlift]
    unfold Launch.segment
    rw [h3]
    rfl
  rw [hL, c.segment_eq hR'g hR'c h1 hlt hzc hzin hzf hzn (fun u hu => (hz u hu).2)]
  refine N17_2Chart.ofFun_congr fun s => ?_
  change pt (z (t₁ + (s : ℝ) * (tf - t₁))) =
    pt (R.chart.inv (b.pos (R.incoming + (s : ℝ) * (R.finish - R.incoming))))
  rw [hRt, ← htfeq]
  set u : ℝ := t₁ + (s : ℝ) * (tf - t₁) with hudef
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hu : u ∈ Icc t₁ tf := by
    constructor
    · have := mul_nonneg hs0 (sub_nonneg.2 h1.le)
      linarith
    · have := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.2 h1.le)
      linarith
  have hz2 : z u ∈ closure (halfDisk R.chart.r) := by rw [hr2]; exact h12 (hzs u hu)
  have hinvu : R.chart.inv (b.pos u) = z u := by
    have hex : ∃ x, x ∈ closure (halfDisk R.chart.r) ∧ R.chart.f x = b.pos u :=
      ⟨z u, hz2, by rw [← hE (h12 (hzs u hu)), hzE u hu, hb]⟩
    have hsp := Classical.epsilon_spec hex
    change Classical.epsilon (fun x => x ∈ closure (halfDisk R.chart.r) ∧ R.chart.f x = b.pos u)
      = z u
    set y := Classical.epsilon
      (fun x => x ∈ closure (halfDisk R.chart.r) ∧ R.chart.f x = b.pos u)
    have hy2 : y ∈ closure (halfDisk 2) := by rw [← hr2]; exact hsp.1
    have h24 : closure (halfDisk 2) ⊆ closure (halfDisk 4) :=
      closure_mono (inter_subset_inter_right _ (ball_subset_ball (by norm_num)))
    refine hF.inj (h24 hy2) (h14 (hzs u hu)) ?_
    rw [hE hy2, hsp.2, hb, hzE u hu]
  rw [hinvu]

end IGBlueprint.Lib.N34_4
