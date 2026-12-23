import IGBlueprint.Lib.N47_3FinThr
import IGBlueprint.Lib.N42_4FinCtp
import IGBlueprint.Lib.N63_6FinRoom

/-!
# Node 47.3: the first visit of a stopped tip, for fixed data

`first_fixed`: node 42.2 for the target `∞` and the word `b.innerWord K` gives, for the outward data `b`: the chord of the field visits an interior
stopped tip of a strict plan, up to this visit it runs along the chord of the tip, and it does not meet the word before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Wal

variable {K : ℝ} {b : Steps} {v : BoundaryPlan}

/-- The outward data of the inner word of `b` are `b`, off finitely many points. -/
theorem outer_inner (hK : 0 < K) (hb : b.valid) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, ((b.innerWord K).outerSteps K).value y = b.value y := by
  have hr : (N19_1Cor.retS K b).valid := N19_1Cor.retS_valid hb
  obtain ⟨S, hS, h⟩ := N33_1FinBd.word_heights hK hr
  refine ⟨insert 0 ((fun x : ℝ => -x⁻¹) '' S), (hS.image _).insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, not_or] at hy
  have h1 : -y⁻¹ ∉ S := fun h1 => hy.2 ⟨_, h1, by simp⟩
  have h2 : (b.innerWord K).heights K (-y⁻¹) = (b.exchangeBanks (π * chi (dual K))).value (-y⁻¹) := by
    rw [ret_eq, inner_eq]; exact h _ h1
  show -(b.innerWord K).heights K (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) = _
  rw [h2]
  show -(-b.value (-(-y⁻¹)⁻¹) + if -y⁻¹ < 0 then -(π * chi (dual K)) else π * chi (dual K)) + _ = _
  have e : -(-y⁻¹)⁻¹ = y := by rw [inv_neg, inv_inv, neg_neg]
  rw [e]
  rcases lt_or_gt_of_ne hy.1 with h3 | h3
  · rw [ite_eq_left h3, ite_eq_right (not_lt.2 (by have := inv_lt_zero.2 h3; linarith))]; ring
  · rw [ite_eq_right h3.not_gt, ite_eq_left (by have := inv_pos.2 h3; linarith)]; ring

/-- The run of a plan depends on the word of the data only. -/
theorem result_word {k : ℝ} {b b' : Steps} (h : b.word k 0 0 = b'.word k 0 0) (v : BoundaryPlan) (g : HField) :
    Outward.result k b v g = Outward.result k b' v g := by
  have h1 : Outward.initial k b g = Outward.initial k b' g := by
    unfold Outward.initial SwitchState.start; rw [h]
  have h2 : Outward.atStage k b v g = Outward.atStage k b' v g := by
    funext n; unfold Outward.atStage; rw [h1]
  unfold Outward.result Outward.count
  rw [h2]

theorem graph_spec (hK : 0 < K) {w : Word} (hw : w.ordered) : FieldGraph K w (graphPath K w) :=
  Classical.epsilon_spec (p := FieldGraph K w) ⟨_, jointGraph_spec.2 K w hK hw⟩

/-- The two choices of the graph agree. -/
theorem graph_joint (hK : 0 < K) {w : Word} (hw : w.ordered) : ∀ᵐ h ∂w.field K, graphPath K w h = jointGraph ((K, w), h) := by
  have h1 := graph_spec hK hw
  have h2 := jointGraph_spec.2 K w hK hw
  rw [← N4_1.paired_snd' hK hw]
  refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun h1.1 h2.1)).2 ?_
  filter_upwards [h1.2, h2.2] with p e1 e2
  exact e1.trans e2.symm

/-- The chord of the field in the data `b`. -/
def crd (K : ℝ) (b : Steps) (g : HField) : Curve := jointGraph ((K, b.innerWord K), signedIn (dual K) g)

/-- The chord of a tip lies in the closed half-plane. -/
theorem half_of_given {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {Q : Measure Ω} [IsFiniteMeasure Q] {A : Set Ω} (hK : 0 < K) {I : Ω → Y}
    {W : Ω → Word} {T : Ω → Curve} {G : Ω → HField} (h : Given (Q.restrict A) (fun ω => (I ω, W ω)) (fun ω => (T ω, G ω))
    (fun z => paired K z.2)) (hW : ∀ᵐ ω ∂Q.restrict A, (W ω).ordered) : ∀ᵐ ω ∂Q.restrict A, (T ω).trace ⊆ closure half := by
  refine N8_1Fin.ae_of_given h (E := {z | z.2.1.trace ⊆ closure half})
    (N12_1Fin.measurableSet_sub.preimage (measurable_fst.comp measurable_snd)) ?_
  filter_upwards [hW] with g h3
  have h4 := N3_2.ae_trace (q := K) hK h3
  rw [← N15_6.paired_fst hK h3] at h4
  exact ae_of_ae_map measurable_fst.aemeasurable h4

/-- The chord from the tip of a slit lies in the closed half-plane. -/
theorem slit_chord (h42 : Open42_2) (hK : 4 < K) {w : Word} (hw : w.branching K) {d : Candidate} (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → (N47_2Fin.tipChord (d.slit K w g) K).trace ⊆ closure half := by
  have hK0 : 0 < K := by linarith
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hu : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  obtain ⟨-, h1, h2⟩ := h42 K w disc _ _ d.e (roundIn Complex.I) d.x d.plan hK hw.1 (strip_roundIn hu) hd.1 hd.2.1
    (fun _ => hw) hd.2.2.1 hd.2.2.2
  exact ae_imp_of_ae_restrict (half_of_given hK0 h2 (h1.mono fun g h => h.1.1))

/-- **The first visit of a stopped tip, for fixed data.** -/
theorem first_fixed (h42 : Open42_2) (hK : 4 < K) (hb : b.valid) (hl : (b.innerWord K).legal) (hv : v.strict) :
    ∀ᵐ g ∂b.law, let R := Outward.result (dual K) b v g
      R.insideTip → (N47_2Fin.tipChord R K).finish = pole ∧ (N47_2Fin.tipChord R K).trace ⊆ closure half ∧
        First (crd K b g) (R.state.past.map exchange) ((N47_2Fin.tipChord R K).map (exchange ∘ R.state.chart ∘ exchange)) := by
  have hK0 : 0 < K := by linarith
  set w := b.innerWord K with hw
  have hv' : (w.outerSteps K).valid := outerSteps_valid K w
  obtain ⟨S, hS, hval⟩ := outer_inner hK0 hb
  have hlaw : (w.outerSteps K).law = b.law := law_congr hv' hb hS hval
  have hword : (w.outerSteps K).word (dual K) 0 0 = b.word (dual K) 0 0 := N63_6Fin.word_congr_ae hv' hb hS hval _
  have hP := N7_1F.isProb_word K w
  have hpole : pole ∈ frontier half := N17_2Far.pole_mem_frontier
  have h2 := h42 K w half _ _ pole id 0 v hK hl N17_2Close.stripChart_id hpole (OnePoint.infty_ne_coe _) (fun h => absurd h (by simp)) hv
  have e1 : ∀ g : HField, moveField hWin ((0 : ℝ) : ℂ) 0 g = g := fun g => N47_2FinTip.pull_zero g
  have e2 : id ∘ id ∘ exchange ∘ translate ((0 : ℝ) : ℂ) = exchange := by
    funext z; show exchange (translate ((0 : ℝ) : ℂ) z) = _
    rw [N42_3Fin.translate_zero]; rfl
  have e3 : ∀ h, N47_2Fin.targetBranch K w pole h = graphPath K w h := fun h => by
    show (if pole = pt 0 then _ else if pole = pole then _ else _) = _
    rw [ite_eq_right (show ¬ pole = pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]
  unfold N47_2Fin.tipComparison at h2
  simp only [ite_true, e1, e2, e3, N47_2FinTip.moved_zero, N7_4Fin.map_ident] at h2
  obtain ⟨-, c1, c2⟩ := h2 (Or.inl rfl)
  have h3 := ae_imp_of_ae_restrict c1
  have h3' := ae_imp_of_ae_restrict (half_of_given hK0 c2 (c1.mono fun g h => h.1.1))
  obtain ⟨m1, m2⟩ := N47_2Fin.Pie.out_law K w
  rw [← hlaw, ← m2]
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std _) m1 (N24_2Fin.stdAe_std _) ?_
  filter_upwards [h3, h3', graph_joint hK0 hl.1] with h a1 a3 a2 R hR
  have e4 : Outward.result (dual K) (w.outerSteps K) v (centeredOut (dual K) h) = R := result_word hword v _
  rw [e4] at a1 a3
  obtain ⟨-, b2, b3, b4, b5⟩ := a1 hR
  have e5 : crd K b (centeredOut (dual K) h) = graphPath K w h := by
    unfold crd
    rw [N42_3Fin.signedIn_eq, a2]
    exact congrArg (fun x => jointGraph ((K, w), x)) (ret_out (dual K) h)
  rw [e5]
  exact ⟨b2, a3 hR, b3, b4, b5⟩

end IGBlueprint.Lib.N47_3Fin
