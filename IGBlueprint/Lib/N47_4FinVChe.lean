import IGBlueprint.Lib.N47_4FinVChd

/-!
# Node 47.4: the chord of fixed data and the stopped hit programs

`good₂`: the runs of the hit programs up to their last test, all tests being met at interior tips. `chord_fixed₂`: the chord of fixed data is in the
closure of these runs. (The version `chord_fixed` of the file before allows the last angle to go on.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N40_1Fin (Al ds tm step_cut run_snoc run_append al_append al_single al_iff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {L : WordLog} {h : HField}

/-- The runs of the hit programs up to the last test, all tests being met at interior tips. -/
def good₂ (k : ℝ) (b : Steps) (D : HitBook) (F : SphereMap) (L : WordLog) (g : HField) : Set Sph :=
  {z | ∃ j : List (angs × ℕ) × angs, (∀ i < j.1.length, (Outward.atStage k b (PL j.1 j.2 D F L) g (i + 1)).insideTip) ∧
    z ∈ (Outward.atStage k b (PL j.1 j.2 D F L) g j.1.length).state.past.trace}

/-- **The held strand is in the closure of its cuts.** -/
theorem hold_sub (hP : ∀ (l : List (angs × ℕ)) (ψ : angs), Path k b (PL l ψ D F L) h) (hd : (dic L F D).dense (s0 k b h) k angs)
    {l : List (angs × ℕ)} {ψ : angs} (ha : Al k (s0 k b h) (ds (dic L F D) l)) :
    ((s0 k b h).run k (ds (dic L F D) l ++ [IGBlueprint.hold ψ])).past.trace ⊆ closure (good₂ k b D F L h) := by
  have key : ∀ l : List (angs × ℕ), Al k (s0 k b h) (ds (dic L F D) l) → ((s0 k b h).run k (ds (dic L F D) l)).past.trace ⊆ good₂ k b D F L h := by
    intro l ha z hz
    refine ⟨⟨l, ψ⟩, fun i hi => tips_inside (hP l ψ) ha hi, ?_⟩
    have h1 := (sim_run (ψ := ψ) ha le_rfl).1
    rw [List.take_length] at h1
    show z ∈ (Outward.atStage k b (PL l ψ D F L) h l.length).state.past.trace
    rw [h1]; exact hz
  obtain ⟨h1, h2⟩ := sim_run (ψ := ψ) ha le_rfl
  rw [List.take_length] at h1 h2
  rw [run_snoc]
  set c := (s0 k b h).run k (ds (dic L F D) l) with hc
  by_cases hr : c.runs k (ψ : ℝ)
  · have hst := (hP l ψ).st l.length
    have hla := (hP l ψ).launch l.length _ (by rw [h1]; exact pl_last) (by rw [h1]; exact hr)
    rw [h1] at hst hla
    have hgeo : Geo c.chart c.past := (hst.live h2).1.geo
    have hreg : Reg (c.turn k ψ) (c.strand k ψ) := hla.ok.reg
    have hinc : N40_1Fin.Inc c := N42_4Fin.Geo.inc hgeo
    obtain ⟨p, hp1, hp2, -⟩ := N40_1Fin.step_past (i := IGBlueprint.hold ψ) hr hreg hla.ok.pos
    rw [hp2, (N40_1Fin.inc_join hinc hp1).1]
    refine union_subset ((key l ha).trans subset_closure) ((hp1.image hreg hgeo.cont).trans (closure_minimal ?_ isClosed_closure))
    rintro _ ⟨_, ⟨m, -, ht, -, rfl⟩, rfl⟩
    set t := TopologicalSpace.denseSeq ℝ≥0 m with htd
    have hX : Continuous fun s : ℝ≥0 => c.chart (pt ((c.strand k ψ).η s)) :=
      hgeo.cont.comp_continuous (OnePoint.continuous_coe.comp hreg.cont) fun s => mem_cl (eta_im hreg s)
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hX.continuousAt (x := t)) ε hε
    have hv : (t : ℝ≥0∞) < min ((t + δ.toNNReal : ℝ≥0) : ℝ≥0∞) (c.strand k ψ).life :=
      lt_min (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ))) ht
    obtain ⟨n, hn, hav⟩ := hd _ (fun i hi => N40_1Fin.mem_ds i hi) (al_iff.1 ha) ψ ψ.2 hr _ _ hv (min_le_right _ _)
    have hd' : ds (dic L F D) (l ++ [(ψ, n)]) = ds (dic L F D) l ++ [((ψ : ℝ), dic L F D ψ n)] := by unfold ds; rw [List.map_append]; rfl
    have hal : Al k (s0 k b h) (ds (dic L F D) (l ++ [(ψ, n)])) := by rw [hd', al_append, al_single]; exact ⟨ha, hav⟩
    have hz := key _ hal
    rw [hd', run_snoc, step_cut hav] at hz
    set s := tm c k ((ψ : ℝ), dic L F D ψ n) with hs
    have hsc : ((s : ℝ≥0) : ℝ≥0∞) = dic L F D ψ n c.record (c.strand k ψ) := N40_1Fin.tm_coe hav
    refine ⟨c.chart (pt ((c.strand k ψ).η s)), hz ?_, ?_⟩
    · have h5 := (N40_1Fin.Inc.cut hinc hav hreg).fin
      have h6 : (N40_1Fin.cut c k ((ψ : ℝ), dic L F D ψ n)).chart (pt 0) = c.chart (pt ((c.strand k ψ).η s)) := by
        show c.chart ((c.strand k ψ).zipChart s (pt 0)) = _
        rw [(N4_6PostPhys.zipChart_geom hreg.gen hreg.fr.1 hreg.zero (N40_1Fin.tm_pos hav) (N40_1Fin.tm_lt hav)).2.2.2]
      rw [← h6, ← h5]
      exact ⟨1, by simp, rfl⟩
    · rw [dist_comm]
      refine hball ?_
      have h7 : t < s := ENNReal.coe_lt_coe.1 (hsc ▸ hn.1)
      have h8 : s < t + δ.toNNReal := ENNReal.coe_lt_coe.1 (hsc ▸ hn.2.trans_le (min_le_left _ _))
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 h7))]
      have h9 := NNReal.coe_lt_coe.2 h8
      rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at h9
      linarith
  · rw [(step_stuck (i := IGBlueprint.hold ψ) hr).2]
    exact (key l ha).trans subset_closure

/-- **The chord of the field for fixed data.** -/
theorem chord_fixed₂ (hK : 4 < K) (hb : b.valid) (hp : b.permits (dual K) tipPlan) {φ : ℝ} (hφ : φ ∈ angs)
    (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hm : MapsTo F half disc) (hL : US (logG F L))
    (hr : (turnW (dual K) (b.word (dual K) 0 0) φ).ready) :
    ∀ᵐ g ∂b.law, ((crd K b g).map exchange).trace ⊆ closure (good₂ (dual K) b D F L g) := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flowing hK
  set k := dual K with hkd
  set w := b.innerWord K with hw
  have hPw := N7_1F.isProb_word K w
  have hl : w.legal := Wal.inner_legal hK hb hp
  have hv' : (w.outerSteps K).valid := outerSteps_valid K w
  obtain ⟨S, hS, hval⟩ := outer_inner hK0 hb
  have hlaw : (w.outerSteps K).law = b.law := law_congr hv' hb hS hval
  have hword : (w.outerSteps K).word k 0 0 = b.word k 0 0 := N63_6Fin.word_congr_ae hv' hb hS hval _
  have hs : ∀ g, SwitchState.start k (w.outerSteps K) 0 g = s0 k b g := fun g => by
    show SwitchState.start k (w.outerSteps K) 0 g = SwitchState.start k b 0 g
    unfold SwitchState.start; rw [hword]
  have hF' := hF.mono subset_closure
  have : Countable angs := angs_countable.to_subtype
  have hP : ∀ᵐ g ∂b.law, ∀ (l : List (angs × ℕ)) (ψ : angs), Path k b (PL l ψ D F L) g :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun ψ => ae_path hk hb (after_valid (pl_valid hF' l ψ).1 L)
      (after_permits (permits_between hk hp (pl_valid hF' l ψ).2) L)
  have h42 := (N42_3Fin.n42_3 K w angs φ (dic L F D) hK hl angs_countable (fun ψ h => angs_mem h) angs_dense hφ
    (ready_word hk.1 hv' (by rw [hword]; exact hr)) (fun θ _ n => dic_valid hF' L D θ n) (by
      rw [hlaw]
      filter_upwards [hP] with g hg
      rw [hs]
      exact dic_dense hF hi hm hL hg)).1
  have hj : ∀ᵐ g ∂b.law, crd K b g = graphPath K w (signedIn k g) := by
    obtain ⟨m1, m2⟩ := N47_2Fin.Pie.out_law K w
    rw [← hlaw, ← m2]
    have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    refine N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std _) m1 (N24_2Fin.stdAe_std _) ?_
    filter_upwards [graph_joint hK0 hl.1] with h a2
    have e : signedIn k (centeredOut (dual K) h) = h := by
      rw [N42_3Fin.signedIn_eq]; exact ret_out (dual K) h
    unfold crd
    rw [show signedIn (dual K) (centeredOut (dual K) h) = h from e, a2]
  rw [hlaw] at h42
  filter_upwards [h42, hP, hj] with g h1 h2 h3
  rw [h3, ← h1.2]
  refine closure_minimal ?_ isClosed_closure
  rintro z ⟨p, ⟨u, hu, θ, hθ, rfl⟩, hi', hz⟩
  rw [hs] at hi' hz
  obtain ⟨v, rfl⟩ := list_ds hu
  obtain ⟨l, ψ, h4, h5⟩ := reduce_prog v [] ⟨θ, hθ⟩ trivial hi' hz
  exact hold_sub h2 (dic_dense hF hi hm hL h2) h4 h5

end IGBlueprint.Lib.N47_4Fin
