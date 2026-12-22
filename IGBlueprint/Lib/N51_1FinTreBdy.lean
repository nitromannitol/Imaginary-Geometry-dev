import IGBlueprint.Lib.N51_1FinTreFwd
import IGBlueprint.Lib.N33_1FinArDet
import IGBlueprint.Lib.N49_1FinSur
import IGBlueprint.Lib.N49_3FinStr
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N47_2FinOff
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N51_1FinAsm

/-!
# Node 51.1, the branches: the branches to boundary points

`branch_fwd`: almost surely the branch to a boundary point `v` ends at `v`, is not there before, and stays after each time in the closure of the
component at `v`. This is a property of each chord (`nice_fwd`), moved by the change of the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N33_1FinHo (gm from_lt from_one from_image clock_zero clock_one gm_zero)
open IGBlueprint.Lib.N33_1Fin (real_cont real_zero visited_mem)
open IGBlueprint.Lib.N36_2Fin (Past)
open IGBlueprint.Lib.N22_1Fin (StdAe)

local notation "I" => unitInterval

/-- The property `Fwd` in any clock. -/
theorem fwd_clock {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ) {v : Sph}
    (hq : ∀ s ∈ Ico (0:ℝ) 1, ∃ W ⊆ half \ q '' Icc 0 s, IsPreconnected W ∧ v ∈ closure W ∧ ∀ t ∈ Icc s 1, q t ∈ closure W) : Fwd c v := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := h.surj ⟨hs.1, hs.2.le⟩
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun e => by
    rw [e, clock_one h] at hs; exact lt_irrefl _ hs.2
  obtain ⟨W, w1, w2, w3, w4⟩ := hq u ⟨hu.1, hu1⟩
  refine ⟨W, by rw [N49_1Fin.past_clk h hu]; exact w1, w2, w3, fun t ht => ?_⟩
  obtain ⟨u', hu', rfl⟩ := h.surj ⟨hs.1.trans ht.1, ht.2⟩
  rcases le_total u u' with h1 | h1
  · rw [h.run u' hu']; exact w4 u' ⟨h1, hu'.2⟩
  · have e : φ u' = φ u := le_antisymm (h.mono hu' hu h1) ht.1
    rw [e, h.run u hu]; exact w4 u ⟨le_rfl, hu1.le⟩

/-- **A chord stays in the closure of its domain.** -/
theorem nice_fwd {a : Stage} (ha : Nice a) : Fwd a.path pole := by
  obtain ⟨φ, hφ⟩ := N33_1FinHo.clocked ha
  refine fwd_clock hφ fun s hs => ?_
  set T := s / (1 - s) with hT
  have hT0 : 0 ≤ T := div_nonneg hs.1 (by linarith [hs.2])
  set E : Set ℂ := QuantumZipper.H \ fwdHull a.realDriver T with hE
  have hgm : Continuous (gm a) := N33_1Fin.real_eta ha
  have h1 : ∀ t, T ≤ t → gm a t ∈ closure E := by
    intro t ht
    have h2 : MapsTo (gm a) (Ioi T) (closure E) := fun r hr => N33_1FinAr.late ha hT0 hr
    have h3 := map_mem_closure hgm (show t ∈ closure (Ioi T) by rw [closure_Ioi]; exact ht) h2
    rwa [closure_closure] at h3
  have h2 : ∀ z ∈ closure E, pt z ∈ closure (pt '' E) := fun z hz => map_mem_closure OnePoint.continuous_coe hz (mapsTo_image _ _)
  have hpole : pole ∈ closure (pt '' E) := by
    have h3 : Tendsto (fun t : ℝ => pt (gm a t)) atTop (𝓝 pole) := (ha.1.2.2.2 ha.2.1).comp tendsto_real_toNNReal_atTop
    refine isClosed_closure.mem_of_tendsto h3 ?_
    filter_upwards [eventually_ge_atTop T] with t ht using h2 _ (h1 t ht)
  refine ⟨pt '' E, ?_, ?_, hpole, fun t ht => ?_⟩
  · rw [from_image le_rfl hs.1 hs.2, zero_div]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    rintro ⟨_, ⟨r, hr, rfl⟩, e⟩
    refine hz.2 (InteractingSLE.fwdHull_mono' hr.2 (visited_mem ha hz.1 hr.1 ?_))
    exact OnePoint.coe_injective e
  · refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    rw [hE, ← QuantumZipper.RS.image_fwdMapInv_H (real_cont ha) (real_zero ha) hT0]
    have hc : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
    exact hc.isPreconnected.image _ (QuantumZipper.RS.differentiableOn_fwdMapInv (real_cont ha) (real_zero ha) hT0).continuousOn
  · rcases ht.2.lt_or_eq with h3 | h3
    · rw [from_lt h3]
      refine h2 _ (h1 _ ?_)
      rcases ht.1.eq_or_lt with h4 | h4
      · rw [hT, h4]
      · exact (N33_1FinHo.tm_lt h4 h3).le
    · rw [h3, from_one ha]; exact hpole

/-- The property is kept by a homeomorphism which keeps the half-plane. -/
theorem fwd_map {c : Curve} {v : Sph} (h : Fwd c v) {F : SphereMap} (hF : Continuous F) (hi : Function.Injective F) (hm : MapsTo F half half) :
    Fwd (c.map F) (F v) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, Clocked (c.map F) (F ∘ c.run) φ := clocked_fun (hF.comp (N17_2Window.continuous_run _)).continuousOn
  refine fwd_clock hφ fun s hs => ?_
  obtain ⟨W, w1, w2, w3, w4⟩ := h s hs
  have h2 : ∀ x ∈ closure W, F x ∈ closure (F '' W) := fun x hx => map_mem_closure hF hx (mapsTo_image _ _)
  refine ⟨F '' W, ?_, w2.image _ hF.continuousOn, h2 _ w3, fun t ht => h2 _ (w4 t ht)⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨hm (w1 hx).1, ?_⟩
  rintro ⟨r, hr, e⟩
  exact (w1 hx).2 ⟨r, hr, hi e⟩

/-- The branch ends at `v` and stays in the closure of the component at `v`. -/
def Runs (c : Curve) (v : Sph) : Prop := N36_2Fin.Ends c v ∧ Fwd c v

/-- **The path read from the field of a legal word.** -/
theorem graph_runs {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) : ∀ᵐ g ∂w.field K, Runs (graphPath K w g) pole := by
  have h := N15_6.fieldGraph_graphPath hK hw.1
  have h1 : ∀ᵐ c ∂chordal K w, Runs c pole := by
    filter_upwards [N36_2Fin.chord_end hK hw, N6_3.ae_finish_legal hK hw, N16_1Fin.ae_nice hK hw.1] with c h0 h1 h2
    obtain ⟨a, ha, rfl⟩ := h2 h1
    exact ⟨h0, nice_fwd ha⟩
  rw [← N15_6.paired_fst hK hw.1] at h1
  have h2 : ∀ᵐ p ∂paired K w, Runs (graphPath K w p.2) pole := by
    filter_upwards [h.2, ae_of_ae_map measurable_fst.aemeasurable h1] with p h2 h3
    rw [h2]; exact h3
  have hs : (paired K w).map Prod.snd = w.field K := N37_3.paired_snd hK hw.1
  have hP := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hfin : IsFiniteMeasure (paired K w) := by
    refine ⟨?_⟩
    have h3 : (paired K w) univ = (w.field K) univ := by rw [← hs, Measure.map_apply measurable_snd MeasurableSet.univ]; rfl
    rw [h3]; exact measure_lt_top _ _
  rw [← hs]
  refine N22_1Fin.ae_map_of_ae' measurable_snd ⟨Curve × HField, inferInstance, inferInstance, id, id, measurable_id, measurable_id,
    ae_of_all _ fun _ => rfl⟩ ⟨HField, inferInstance, hsb, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ h2

theorem targetMap_inj {x : ℝ} (hx : x ≠ 0) : Function.Injective (targetMap x) := (N33_1FinBd.mob_target hx).bij.injective

/-- **The branches to boundary points.** -/
theorem branch_runs {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) {v : Sph} (hv : v ∈ frontier half) (h0 : v ≠ pt 0) :
    ∀ᵐ g ∂w.field K, Runs (targetBranch K w v g) v := by
  have hK0 : 0 < K := by linarith [hK.1]
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
  · filter_upwards [graph_runs hK0 hw.1] with g hg
    unfold targetBranch
    rwa [ite_eq_right h0, ite_eq_left rfl]
  · have hx : x ≠ 0 := fun h => h0 (by rw [h]; simp)
    have hh : pt (x : ℂ) ∉ half := (N4_5B.realPt_mem_frontier x).2
    have hp : pt (x : ℂ) ≠ pole := OnePoint.coe_ne_infty _
    have h1 := graph_runs hK0 (N35_3.sums35 K w hK.1 hw x hx)
    rw [← N49_3Fin.target_law hK0 hw.1.1 hx] at h1
    have hm := N33_1FinBd.mob_target hx
    filter_upwards [ae_of_ae_map (N33_1FinBd.measurable_targetField hx).aemeasurable h1] with g hg
    unfold targetBranch
    rw [ite_eq_right h0, ite_eq_right hp, ite_eq_right hh]
    exact ⟨hg.1.map hm.cont (targetMap_inj hx), fwd_map hg.2 hm.cont (targetMap_inj hx) hm.half.mapsTo⟩

/-- A map of a beginning is a beginning of the map. -/
theorem prefix_map {A c : Curve} (h : A.Prefix c) {F : SphereMap} (hF : Continuous F) : (A.map F).Prefix (c.map F) := by
  obtain ⟨τ, hτ, rfl⟩ := h
  have hc : ContinuousOn (F ∘ c.run) I := (hF.comp (N17_2Window.continuous_run c)).continuousOn
  have e : (c.part 0 τ).map F = Curve.ofFun fun x => (F ∘ c.run) (τ * x) :=
    N5_2.ofFun_congr fun x hx => congrArg F (N1_1.part_run c hτ hx)
  by_cases hne : ∃ s ∈ I, ∃ t ∈ I, (F ∘ c.run) s ≠ (F ∘ c.run) t
  · obtain ⟨s, hs, t, ht, h⟩ := hne
    have hL := N16_1Fin.clock_of_ne hc hs ht h
    exact ⟨_, (N4_3Rep.Phi (N5_2.rawOf (F ∘ c.run)) ⟨τ, hτ⟩).2, (N47_2Fin.part_Phi0 hc hL ⟨τ, hτ⟩).trans e.symm⟩
  · push Not at hne
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, (N1_1.part_zero_one _).trans (Eq.trans ?_ e.symm)⟩
    exact N5_2.ofFun_congr fun x hx => hne x hx _ (unitInterval.mul_mem hτ hx)

/-- **The cut of an interior target.** -/
theorem cut_ae (h35 : Open35_3) {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) {q : ℂ} (hq : q ∈ H) :
    ∀ᵐ g ∂w.field K, N49_3Fin.Run (w.circular K q) (radialTarget K w q g) ∧ Fusion.valid (fusedAt K w g q) ∧
      Cut (targetBranch K w (pt q) g) (Fusion.past (fusedAt K w g q)) q := by
  filter_upwards [N49_3Fin.runStep (diskLaw h35) K w hK hw q hq] with g hg
  obtain ⟨h1, h2, -⟩ := N49_3Fin.halfStep (fusedAt K w g q) hq hg
  refine ⟨hg, h1, hq, ?_, h2, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  have h0 : pt q ≠ pt 0 := fun e => by
    rw [OnePoint.coe_injective e] at hq; exact lt_irrefl (0:ℝ) hq
  unfold targetBranch
  rw [ite_eq_right h0, ite_eq_right (show pt q ≠ pole from OnePoint.coe_ne_infty _), ite_eq_left (show pt q ∈ half from ⟨q, hq, rfl⟩)]
  obtain ⟨τ, hτ, e⟩ := hg.whole.arc_path (Fusion.time (fusedAt K w g q))
  exact prefix_map (A := (Fusion.r (fusedAt K w g q)).arc (Fusion.time (fusedAt K w g q))) ⟨τ, hτ, e.symm⟩ (N59_2Fin.continuous_diskToHalf q hq)

/-- **The branches agree up to the split.** -/
theorem split_ae (h35 : Open35_3) {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) {v u : Sph} (hv : v ∈ closure half)
    (hu : u ∈ closure half) (hvu : v ≠ u) :
    ∀ᵐ g ∂w.field K, (targetBranch K w v g).toSplit half v u = (targetBranch K w u g).toSplit half v u := by
  filter_upwards [(h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id).2.2.2 v hv u hu hvu.symm] with g hg
  have h1 : agreeToSplit half (id v) (id u) ((targetBranch K w v g).map id) ((targetBranch K w u g).map id) := hg
  rw [N1_1.map_id, N1_1.map_id] at h1
  exact h1

end IGBlueprint.Lib.N51_1Fin.Tre
