import IGBlueprint.Lib.N47_4FinVRtw
import IGBlueprint.Lib.N47_4FinWst

/-!
# Node 47.4: the chord after the first letter, for fixed data

`chord_cont`: for fixed outward data and a fixed log, the chord from the inner end of the first letter is in the closure of the runs of the programs
with this letter in front, up to their last test, all tests being met at interior tips.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N59_1Fin (LaunchE ae_launchE null_launchE)

section Gen

variable {k : ℝ} {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u v : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C} {E : Set (Word × (Stage × HField))}

/-- **All strands of a plan at a random tip lie in `E`.** -/
theorem inv_launchE (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → ∀ n, LaunchE k E (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) n) := by
  refine inv_transferL (G := fun b' => b'.permits k v) (q := fun l b' g => ∀ n, LaunchE k E (after v l) (Outward.atStage k b' (after v l) g n)) hk.1 h hG
    (fun l b' hb' hp => ae_launchE hk hb' (after_valid hv l) (after_permits hp l) hE hf) ?_
  have hL := inv_live h
  have h0 : ∀ m, NullMeasurableSet {ω | ω ∈ {ω | (c ω).state.done = false} → LaunchE k E (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m)} P := fun m =>
    null_live hL (null_launchE (k := k) (u := v) hE (inv_runL hk hv h hG m).1) (Eventually.of_forall fun ω _ => launchE_pre)
  refine (NullMeasurableSet.iInter h0).congr (Eventually.of_forall fun ω => propext ?_)
  show ω ∈ ⋂ m, _ ↔ _
  rw [mem_iInter]
  exact ⟨fun h hd n => h n hd, fun h n hd => h hd n⟩

end Gen

variable {K k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {l : WordLog} {g : HField} {θ : ℝ} {i : HitName}

/-- The runs of the programs with the first letter `(θ, i)`, which ends after `N` stages, up to the last test. -/
def goodC (k : ℝ) (b : Steps) (θ : ℝ) (i : HitName) (D : HitBook) (F : SphereMap) (l : WordLog) (g : HField) (N : ℕ) : Set Sph :=
  {z | ∃ j : List (angs × ℕ) × angs, (∀ m < j.1.length, (Outward.atStage k b (PC θ i j.1 j.2 D F l) g (N + m + 1)).insideTip) ∧
    z ∈ (Outward.atStage k b (PC θ i j.1 j.2 D F l) g (N + j.1.length)).state.past.trace}

theorem fst_valid (hF : ContinuousOn F half) : (fst₁ θ i D F l).valid := shiftT_valid (hitTurn_valid hF _ _) l

theorem fst_angle (hθ : θ ∈ rationalAngles) : |(fst₁ θ i D F l).θ| ≤ π / 2 := by
  have h1 : θ ∈ Ioo (π / 2) (3 * π / 2) := hθ.1
  change |θ - π| ≤ π / 2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

/-- The plan of the first letter with further turns is valid. -/
theorem cons_valid (hF : ContinuousOn F half) (hθ : θ ∈ rationalAngles) {v : BoundaryPlan} (hv : ∀ j ∈ v, j.valid) (ha : ∀ j ∈ v, |j.θ| ≤ π / 2) :
    BoundaryPlan.valid (fst₁ θ i D F l :: v) ∧ ∀ j ∈ fst₁ θ i D F l :: v, |j.θ| ≤ π / 2 := by
  have h1 : ∀ j ∈ fst₁ θ i D F l :: v, |j.θ| ≤ π / 2 := fun j hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact fst_angle hθ
    · exact ha j hj
  refine ⟨N47_2Fin.plan_valid (List.cons_ne_nil _ _) (fun j hj => ?_) h1, h1⟩
  rcases List.mem_cons.1 hj with rfl | hj
  · exact fst_valid hF
  · exact hv j hj

theorem pc_valid (hF : ContinuousOn F half) (hθ : θ ∈ rationalAngles) (l' : List (angs × ℕ)) (ψ : angs) :
    (PC θ i l' ψ D F l).valid ∧ ∀ j ∈ PC θ i l' ψ D F l, |j.θ| ≤ π / 2 :=
  cons_valid hF hθ (after_valid (pl_valid hF l' ψ).1 l).2.1 fun j hj => by
    obtain ⟨j', h1, rfl⟩ := mem_after hj; exact (pl_valid hF l' ψ).2 j' h1

/-- The runs which start anew at the random tip after `N` stages. -/
theorem new_runs (hk : flowing k) (hb : b.valid) {u : BoundaryPlan} (hu : (u ++ tipPlan).valid) (hup : b.permits k (u ++ tipPlan)) (hF : ContinuousOn F half) (N : ℕ) :
    ∀ᵐ g ∂b.law, (Outward.atStage k b (u ++ tipPlan) g N).state.done = false → ∀ j : List (angs × ℕ) × angs,
      Path k ((Outward.atStage k b (u ++ tipPlan) g N).stepMean k) (PL j.1 j.2 D F (l ++ (Outward.atStage k b (u ++ tipPlan) g N).log))
          (Outward.atStage k b (u ++ tipPlan) g N).state.h ∧
        ∀ n, LaunchE k (Can k) (PL j.1 j.2 D F (l ++ (Outward.atStage k b (u ++ tipPlan) g N).log))
          (runOf k (PL j.1 j.2 D F (l ++ (Outward.atStage k b (u ++ tipPlan) g N).log)) (Outward.atStage k b (u ++ tipPlan) g N) n) := by
  have : Countable angs := angs_countable.to_subtype
  have : IsProbabilityMeasure b.law := prob_law hk hb
  obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all hk hb hu hup N
  have hG : ∀ᵐ g ∂b.law, (Outward.atStage k b (u ++ tipPlan) g N).state.done = false →
      ((Outward.atStage k b (u ++ tipPlan) g N).stepMean k).permits k tipPlan := by
    filter_upwards [N42_1Fin.ae_path hk hb hu hup] with g hg hl i hi
    exact tip_permits hk.1 ((hg.st N).live hl).1 hup i (List.mem_append_right _ hi)
  have key : ∀ j : List (angs × ℕ) × angs, ∀ᵐ g ∂b.law, (Outward.atStage k b (u ++ tipPlan) g N).state.done = false →
      Path k ((Outward.atStage k b (u ++ tipPlan) g N).stepMean k) (PL j.1 j.2 D F (l ++ (Outward.atStage k b (u ++ tipPlan) g N).log))
          (Outward.atStage k b (u ++ tipPlan) g N).state.h ∧
        ∀ n, LaunchE k (Can k) (PL j.1 j.2 D F (l ++ (Outward.atStage k b (u ++ tipPlan) g N).log))
          (runOf k (PL j.1 j.2 D F (l ++ (Outward.atStage k b (u ++ tipPlan) g N).log)) (Outward.atStage k b (u ++ tipPlan) g N) n) := fun j => by
    have h1 := after_valid (pl_valid (D := D) hF j.1 j.2).1 l
    have h2 : ∀ᵐ g ∂b.law, (Outward.atStage k b (u ++ tipPlan) g N).state.done = false →
        ((Outward.atStage k b (u ++ tipPlan) g N).stepMean k).permits k (after (planOf (prg j.1 j.2) D F) l) := by
      filter_upwards [hG] with g hg hl
      exact after_permits (permits_between hk (hg hl) (pl_valid hF j.1 j.2).2) l
    filter_upwards [inv_pathL hk h1 hI h2, inv_launchE hk h1 hI h2 measurableSet_can fun w hw => can_ae ⟨hk.1, hk.2.le⟩ hw] with g c1 c2 hl
    have c1' := c1 hl
    have c2' := c2 hl
    rw [after_after] at c1' c2'
    exact ⟨c1', c2'⟩
  filter_upwards [ae_all_iff.2 key] with g hg hl j using hg j hl

/-- The log of the tip and its first angle. -/
theorem tip_data (hk : flowing k) {u : BoundaryPlan} (hF : ContinuousOn F half) (hL : US (logG F l)) {e : Outward} (hst : St k b u e) (hin : e.insideTip)
    (hidx : e.index = 1) (hu : fst₁ θ i D F l ∈ u) (hmv : ∀ z : HP, pt (mv e.log z) = e.state.chart (pt z)) :
    US (logG F (l ++ e.log)) ∧ (turnW k ((e.stepMean k).word k 0 0) (θ - π)).ready := by
  have hl : e.state.done = false := live_of_inside hst hin
  have hfit := (hst.live hl).1
  obtain ⟨Γ, hΓ, hΓe⟩ := hL.ext (continuous_logG hF l)
  refine ⟨US.of_ext (Γ := Γ ∘ e.state.chart) (hΓ.comp hfit.geo.cont hfit.geo.maps) fun z => ?_, ?_⟩
  · have : logG F (l ++ e.log) z = logG F l (mv e.log z) := by unfold logG; rw [mv_append]
    rw [this, hΓe]
    exact congrArg Γ (hmv z)
  · have h5 := flow_end_ready hk hfit hin.1 hu
    have hT := Tw.start hk.1 hl hfit.ord hidx hfit.geo.tip.symm
    have h6 : (((Outward.initial k (e.stepMean k) e.state.h).state).turn k (θ - π)).ready :=
      ((hT.runs (θ - π)).2 ⟨hl, h5⟩).2
    have h7 : ((Outward.initial k (e.stepMean k) e.state.h).state).turn k (θ - π) = turnW k ((e.stepMean k).word k 0 0) (θ - π - 0) := rfl
    rwa [h7, sub_zero] at h6

/-- **From the new runs to the runs which go on.** -/
theorem cont_det {u : BoundaryPlan} {N : ℕ} {e : Outward} (hk : 0 < dual K) (hst : St (dual K) b u e) (hin : e.insideTip) (hidx : e.index = 1)
    (hN : ∀ j : List (angs × ℕ) × angs, Outward.atStage (dual K) b (PC θ i j.1 j.2 D F l) g N = e)
    (h1 : ∀ j : List (angs × ℕ) × angs, Path (dual K) b (PC θ i j.1 j.2 D F l) g ∧
      ∀ n, LaunchE (dual K) (Can (dual K)) (PC θ i j.1 j.2 D F l) (Outward.atStage (dual K) b (PC θ i j.1 j.2 D F l) g n))
    (h2 : ∀ j : List (angs × ℕ) × angs, Path (dual K) (e.stepMean (dual K)) (PL j.1 j.2 D F (l ++ e.log)) e.state.h ∧
      ∀ n, LaunchE (dual K) (Can (dual K)) (PL j.1 j.2 D F (l ++ e.log)) (runOf (dual K) (PL j.1 j.2 D F (l ++ e.log)) e n))
    (hcov : ((crd K (e.stepMean (dual K)) e.state.h).map exchange).trace ⊆ closure (good₂ (dual K) (e.stepMean (dual K)) D F (l ++ e.log) e.state.h)) :
    (N47_2Fin.tipChord e K).trace ⊆ closure half ∧
      ((N47_2Fin.tipChord e K).map (e.state.chart ∘ exchange)).trace ⊆ closure (goodC (dual K) b θ i D F l g N) := by
  have hl : e.state.done = false := live_of_inside hst hin
  have hfit := (hst.live hl).1
  have hsub : good₂ (dual K) (e.stepMean (dual K)) D F (l ++ e.log) e.state.h ⊆ closure half := by
    rintro z ⟨j, -, hz⟩
    exact ((h2 j).1.st j.1.length).tame.sub hz
  have hhalf : ((crd K (e.stepMean (dual K)) e.state.h).map exchange).trace ⊆ closure half := hcov.trans (closure_minimal hsub isClosed_closure)
  have hmap : (N47_2Fin.tipChord e K).map (e.state.chart ∘ exchange) = ((crd K (e.stepMean (dual K)) e.state.h).map exchange).map e.state.chart := by
    have hex := N17_2Rev.continuous_exchange.continuousOn (s := (crd K (e.stepMean (dual K)) e.state.h).trace)
    refine (N17_2Chart.map_map (N4_1.isCompact_trace _) isClosed_closure.isCompact subset_rfl hex (fun z hz => hhalf ?_) hfit.geo.cont).symm
    rw [N6_4Fin.trace_map_on (N4_1.isCompact_trace _) subset_rfl hex]
    exact ⟨z, hz, rfl⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · have hex := N17_2Rev.continuous_exchange.continuousOn (s := (crd K (e.stepMean (dual K)) e.state.h).trace)
    have h3 : exchange z ∈ closure half := hhalf (by
      rw [N6_4Fin.trace_map_on (N4_1.isCompact_trace _) subset_rfl hex]; exact ⟨z, hz, rfl⟩)
    have h4 := N17_2Raw.mapsTo_exchange h3
    rwa [N3_2.exchange_exchange] at h4
  rw [hmap, N19_2.trace_map_eq hhalf hfit.geo.cont]
  refine (image_mono hcov).trans (((hfit.geo.cont.mono (closure_minimal hsub isClosed_closure)).image_closure).trans (closure_mono ?_))
  rintro _ ⟨z, ⟨j, hj, hz⟩, rfl⟩
  have ht := run_twin hk (hN j) hl hidx (h1 j).1 (h2 j).1 (h1 j).2 (h2 j).2 hj le_rfl
  exact ⟨j, ht.2.2, ht.1.past ⟨z, hz, rfl⟩⟩

/-- **The chord after the first letter, for fixed data.** -/
theorem chord_cont (hK : 4 < K) (hb : b.valid) (hp : b.permits (dual K) tipPlan) (hθ : θ ∈ rationalAngles)
    (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hm : MapsTo F half disc) (hL : US (logG F l)) :
    ∀ᵐ g ∂b.law, ∀ N, (∀ m < N, ¬ (Outward.atStage (dual K) b [fst₁ θ i D F l] g m).ended [fst₁ θ i D F l]) →
      (Outward.atStage (dual K) b [fst₁ θ i D F l] g N).insideTip → (Outward.atStage (dual K) b [fst₁ θ i D F l] g N).index = 1 →
        (N47_2Fin.tipChord (Outward.atStage (dual K) b [fst₁ θ i D F l] g N) K).trace ⊆ closure half ∧
        ((N47_2Fin.tipChord (Outward.atStage (dual K) b [fst₁ θ i D F l] g N) K).map
          ((Outward.atStage (dual K) b [fst₁ θ i D F l] g N).state.chart ∘ exchange)).trace ⊆ closure (goodC (dual K) b θ i D F l g N) := by
  have hk := dual_flowing hK
  have hF' := hF.mono subset_closure
  have : Countable angs := angs_countable.to_subtype
  have hφ : θ - π ∈ angs := by show θ - π + π ∈ rationalAngles; rwa [sub_add_cancel]
  have huv : BoundaryPlan.valid ([fst₁ θ i D F l] ++ tipPlan) ∧ ∀ j ∈ [fst₁ θ i D F l] ++ tipPlan, |j.θ| ≤ π / 2 :=
    cons_valid hF' hθ tipPlan_valid.2.1 fun j hj => by obtain ⟨s, rfl⟩ := mem_tipPlan hj; exact abs_θ s
  have hup : b.permits (dual K) ([fst₁ θ i D F l] ++ tipPlan) := permits_between hk hp huv.2
  have a1 : ∀ᵐ g ∂b.law, ∀ (j : List (angs × ℕ) × angs), Path (dual K) b (PC θ i j.1 j.2 D F l) g ∧
      ∀ n, LaunchE (dual K) (Can (dual K)) (PC θ i j.1 j.2 D F l) (Outward.atStage (dual K) b (PC θ i j.1 j.2 D F l) g n) := ae_all_iff.2 fun j => by
    have h1 := pc_valid (i := i) (D := D) (l := l) hF' hθ j.1 j.2
    exact (N42_1Fin.ae_path hk hb h1.1 (permits_between hk hp h1.2)).and
      (ae_launchE hk hb h1.1 (permits_between hk hp h1.2) measurableSet_can fun w hw => can_ae ⟨hk.1, hk.2.le⟩ hw)
  filter_upwards [a1, ae_all_iff.2 fun N => new_runs (D := D) (l := l) hk hb huv.1 hup hF' N,
    ae_all_iff.2 fun N => chord_tip (D := D) (l := l) hK hb huv.1 hup hφ hF hi hm N, N42_1Fin.ae_path hk hb huv.1 hup] with g h1 h2 h3 h4 N hN hin hidx
  have e1 : Outward.atStage (dual K) b ([fst₁ θ i D F l] ++ tipPlan) g N = Outward.atStage (dual K) b [fst₁ θ i D F l] g N := atStage_append g N hN
  have hstp := h4.st N
  have hmv := mv_run h4 N
  have h2' := h2 N
  have h3' := h3 N
  simp only at h3'
  rw [e1] at hstp hmv h2' h3'
  have hl := live_of_inside hstp hin
  obtain ⟨d1, d2⟩ := tip_data (D := D) (i := i) (θ := θ) hk hF' hL hstp hin hidx (List.mem_append_left _ (List.mem_singleton.2 rfl)) (hmv hl)
  exact cont_det hk.1 hstp hin hidx (fun j => atStage_append (v := PL j.1 j.2 D F l) g N hN) h1 (h2' hl) (h3' hl d1 d2)

end IGBlueprint.Lib.N47_4Fin
