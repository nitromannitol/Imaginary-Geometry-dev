import IGBlueprint.Lib.PrintedP18Double
import IGBlueprint.Lib.PrintedP18Whole
import IGBlueprint.Lib.N27_5FinHRDet

/-!
# IG IV, Theorem 1.8, last sentence, at a tip on another line: every background

`interiorDoubleFrom` proves `InteriorDoubleFrom`, the part (a) in the plane and in every proper
domain with harmonic data: after its last stop, as long as it stays off `∂D_N ∖ ηᵢ([0,tᵢ))`, the
line itself is a flow line of the conditional field from its tip in the sense of `FlowFromDouble`.

As in the half plane, a point which the line visits for the first time after its last stop lies in
the domain which is left (`fresh_complement`). At a time off the other lines the line is read in a
small travel disk by `free_tip_whole`, started at a rational time shortly before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_1Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- The line `i` of a run, as a passage. -/
def runRay (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) : Passage :=
  Passage.fromRay d.b.U (d.z i) (r.γ x i) d.p (d.θ i) 0

omit [MeasurableSpace Ω] in
theorem runRay_pos {r : SurveyRun d m Ω} {x : Ω} {i : Fin n}
    (hF : Fine (around d.b.U (d.z i)) (r.γ x i)) {v : ℝ}
    (hv : Ray.live (around d.b.U (d.z i)) (r.γ x i) v) :
    (runRay r x i).pos v = r.position x i v := hF.pos_eq hv

omit [MeasurableSpace Ω] in
theorem position_mem {r : SurveyRun d m Ω} {x : Ω} (H : N30_5Fin.Rel r x) {i : Fin n} {v : ℝ}
    (hv : Ray.live (around d.b.U (d.z i)) (r.γ x i) v) : r.position x i v ∈ points d.b.U :=
  mem_around.1 ((walks_of_rg (H.rg i)).inside_at hv le_rfl)

omit [MeasurableSpace Ω] in
/-- **A new point lies in the domain which is left.** -/
theorem fresh_complement {r : SurveyRun d m Ω} {x : Ω} (H : N30_5Fin.Rel r x) {i : Fin n}
    (hF : Fine (around d.b.U (d.z i)) (r.γ x i)) {s v : ℝ} (hadv : r.advancing x i s) (hsv : s < v)
    (hv : Ray.live (around d.b.U (d.z i)) (r.γ x i) v) (hoff : r.position x i v ∉ pastOff r x i s)
    (hfr : (runRay r x i).fresh v) : r.position x i v ∈ points (r.complement x) := by
  have hnew : r.position x i v ∉ (runRay r x i).earlier s := by
    rw [← runRay_pos hF hv]
    exact N27_5FinHR.fresh_off hfr hsv
  have hlive : ∀ u ≤ v, Ray.live (around d.b.U (d.z i)) (r.γ x i) u := fun u hu => low_alive hv hu
  have hpast : ∀ u ≤ s, r.position x i u ∈ (runRay r x i).earlier s := fun u hu => by
    have h1 := hlive u (hu.trans hsv.le)
    rw [← runRay_pos hF h1]
    exact subset_closure ⟨u, ⟨h1, hu⟩, rfl⟩
  rw [H.compl]
  refine ⟨position_mem H hv, fun hall => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hall
  by_cases hl : (r.s x j).label = i
  · obtain ⟨y, hy, hyv⟩ := H.own (hlive s hsv.le) hadv hl hj
    rcases hy with rfl | ⟨u, hu, rfl⟩
    · exact hF.ne_zero hv (add_right_cancel hyv).symm
    · refine hnew ?_
      rw [← hyv]
      have h1 := N30_4Fin.past_eq (H.rg i) (show u ≤ s from hu) (hlive s hsv.le)
      have h2 : (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) s).η u + d.z i = r.position x i u :=
        congrArg (· + d.z i) h1
      change (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) s).η u + d.z i ∈ _
      rw [h2]
      exact hpast u hu
  · refine hoff ⟨mem_iUnion₂.2 ⟨j, hl, hj⟩, ?_⟩
    rintro ⟨u, ⟨-, hu⟩, huv⟩
    exact hnew (huv ▸ hpast u (le_of_lt hu))

omit [MeasurableSpace Ω] in
/-- The line has points in the domain which is left in every time interval after its last stop. -/
theorem dense_complement {r : SurveyRun d m Ω} {x : Ω} (H : N30_5Fin.Rel r x) {i : Fin n}
    (hF : Fine (around d.b.U (d.z i)) (r.γ x i)) {s t : ℝ} (hadv : r.advancing x i s)
    (hfree : ∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
      r.position x i v ∉ pastOff r x i s)
    {a b : ℝ} (ha : s ≤ a) (hab : a < b) (hb : b ≤ t) :
    ∃ v ∈ Ioo a b, r.position x i v ∈ points (r.complement x) := by
  obtain ⟨u, w, h1, h2, h3, h4⟩ := hF.exists_fresh (p := d.p) (θ := d.θ i) (j := 0)
    (hfree b ⟨ha.trans hab.le, hb⟩).1 hab
  have hv := hfree ((u + w) / 2) ⟨by linarith, by linarith⟩
  exact ⟨(u + w) / 2, ⟨by linarith, by linarith⟩, fresh_complement H hF hadv (by linarith) hv.1 hv.2
    (h4.2.2 _ ⟨by linarith, by linarith⟩)⟩

omit [MeasurableSpace Ω] in
theorem followsNear_earlier {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s s' v : ℝ} (hs : s ≤ s')
    (h : followsNear r x i s' v) : followsNear r x i s v := by
  obtain ⟨D, w, a, b, c, c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨D, w, a, b, c, c', h1, h2, h3, h4, h5, h6, h7, hs.trans_lt h8, h9⟩

/-- **The line itself is a flow line of the conditional field from its tip**, wherever the tip
lies. -/
theorem ae_flowFromDouble (P : Measure Ω) (r : SurveyRun d m Ω) (hl : r.legal P)
    (ho : d.ordinary) :
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s : ℝ), r.current x i s → ∀ t, s < t →
      (∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
        r.position x i v ∉ pastOff r x i s) →
      FlowFromDouble r x i s t (r.γ x i) := by
  have hf := hl.1.2.2.2
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around d.b.U (d.z i)) (r.γ x i) := ae_all_iff.2 fun i =>
    ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hl.1.1 hl.1.2.1 hf.1 (hf.2.2.2.1 i)
  filter_upwards [ae_rel_of_legal P r hl, hfine, free_tip_whole P r hl ho] with x H hF hgo
  intro i s hcur t hst hfree
  have hpos : (withRay r i (r.γ x i)).position x i = r.position x i :=
    congrArg (Ray.atPoint d.b.U (d.z i)) (withRay_line r x i (r.γ x i))
  have hcont : ∀ v ∈ Icc s t, ContinuousAt (runRay r x i).pos v := fun v hv =>
    localArc_cont ((hF i).isPath.arc v (hfree v hv).1)
  refine
    { lt := hst
      regular := H.rg i
      past := fun _ _ => rfl
      domain := complement_self r x i
      field := field_self r x i
      free := by rw [hpos]; exact hfree
      dense := by
        rw [hpos]
        exact fun a b ha hab hb => dense_complement H (hF i) hcur.1 hfree ha hab hb
      side := ?_
      goes := ?_ }
  · rw [hpos]
    intro c hc _ ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hcont c ⟨hc.1, hc.2.le⟩) ε hε
    obtain ⟨v, hv, hvr⟩ := dense_complement H (hF i) hcur.1 hfree hc.1
      (show c < min t (c + min ε δ) from lt_min hc.2 (by linarith [lt_min hε hδ])) (min_le_left _ _)
    have h4 : v < t := hv.2.trans_le (min_le_left _ _)
    have h5 : v < c + min ε δ := hv.2.trans_le (min_le_right _ _)
    have h6 : v < c + ε := by linarith [min_le_left ε δ]
    have hvl := (hfree v ⟨hc.1.trans hv.1.le, h4.le⟩).1
    refine ⟨v, ⟨hv.1, lt_min h4 h6⟩, v, ⟨hv.1, h6⟩, hvl, JoinedIn.refl ⟨hvr, ?_⟩⟩
    rw [← runRay_pos (hF i) hvl, ← runRay_pos (hF i) (hfree c ⟨hc.1, hc.2.le⟩).1]
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, min_le_right ε δ]
  · intro v hsv hvt hoff
    rw [hpos] at hoff
    have hoff' : r.position x i v ∉ r.others x i := hoff
    have hvl := (hfree v ⟨hsv.le, hvt.le⟩).1
    have hopen : ∀ᶠ u in 𝓝 v, (runRay r x i).pos u ∈ (r.others x i)ᶜ := by
      refine (hcont v ⟨hsv.le, hvt.le⟩).eventually ?_
      rw [runRay_pos (hF i) hvl]
      exact H.others_nhds (position_mem H hvl) hoff'
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 hopen
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hsv (show v - δ < v by linarith))
    have hsq : s < q := (le_max_left _ _).trans_lt hq1
    have hdq : v - δ < q := (le_max_right _ _).trans_lt hq1
    have htip : ∀ u ∈ Icc (q : ℝ) v, tipFree r x i u := fun u hu => by
      have hul := (hfree u ⟨hsq.le.trans hu.1, hu.2.trans hvt.le⟩).1
      refine ⟨hul, fun j hj => (hcur.1 j hj).imp id fun ⟨t', h8, h9⟩ =>
        ⟨t', h8.trans (hsq.le.trans hu.1), h9⟩, ?_⟩
      rw [← runRay_pos (hF i) hul]
      refine hnear ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have key := followsNear_earlier hsq.le
      ((hgo i q (htip q ⟨le_rfl, hq2.le⟩) (Or.inr ⟨q, rfl⟩)).2 v hq2 htip)
    have e := withRay_self_at r x i
    simp only [followsNear, SurveyRun.position, SurveyRun.others, field_self, tipFree_self,
      e] at key ⊢
    exact key

/-- **Part (a) in every background**: this holds for a tip on another line. -/
theorem interiorDoubleFrom : InteriorDoubleFrom := by
  intro n m Ω _ d P r hl ho
  filter_upwards [ae_flowFromDouble P r hl ho] with x h
  exact fun i s hs _ t => h i s hs t

end IGBlueprint.PrintedIV.P18
