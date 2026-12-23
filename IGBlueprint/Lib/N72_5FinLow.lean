import IGBlueprint.Lib.N72_5FinCmp
import IGBlueprint.Lib.N42_4FinRlc

/-!
# Node 72.5, one program and its restart: the sampled strands

`ae_low`: along the run of a valid plan the strand is, almost surely, the strand sampled for the word which is read again from the heights at the tip.
This word depends on the heights only, so two states with the same heights and the same field have the same strand (`strands_eq`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_4Fin (Aeq)
open IGBlueprint.Lib.N47_2Fin (tipSteps tipSteps_valid tipSteps_value tipSteps_changes measurable_tipWord runOf inv_run inv_live inv_transfer)
open IGBlueprint.Lib.N42_4Fin (Near near_same near_set)

variable {k : ℝ} {b : Steps} {u v : BoundaryPlan}

/-- The word of a turn, read again from the heights at the tip. -/
def Rw (k : ℝ) (w : Word) (l θ : ℝ) : Word := turnW k ((tipSteps k w l).word k 0 0) θ

theorem rw_ordered (w : Word) (l θ : ℝ) : (Rw k w l θ).ordered := turnW_ordered (N5_2.word_ordered _ _ _ _) _

theorem rw_aeq (hk : 0 < k) (w : Word) (l θ : ℝ) : Aeq ((Rw k w l θ).heights k) ((turnW k w (θ - l)).heights k) := by
  refine ⟨insert 0 (w.marks), (N5_2Fin.finite_marks w).insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, not_or] at hy
  unfold Rw
  rw [turnW_heights hk _ _ hy.1, turnW_heights hk _ _ hy.1, N5_2Fin.heights_value hk (tipSteps_valid _ _) 0 0 hy.1 (by
    rw [add_zero, ← Finset.mem_coe, tipSteps_changes]; exact hy.2), add_zero, tipSteps_value]
  ring

theorem rw_cum (hk : 0 < k) {w : Word} (hw : w.ordered) (l θ : ℝ) (σ : Side) {r : ℝ} (hr : 0 ≤ r) :
    (Rw k w l θ).cum σ r = (turnW k w (θ - l)).cum σ r := cum_aeq hk (rw_ordered _ _ _) (turnW_ordered hw _) (rw_aeq hk w l θ) σ hr

theorem rw_ready (hk : 0 < k) {w : Word} (l θ : ℝ) (h : (turnW k w (θ - l)).ready) (hw : w.ordered) : (Rw k w l θ).ready :=
  N42_1Fin.ready_iff.2 ⟨rw_ordered _ _ _, fun σ => by rw [rw_cum hk hw l θ σ le_rfl]; exact (N42_1Fin.ready_iff.1 h).2 σ⟩

/-- The word depends on the heights only. -/
theorem rw_congr (hk : 0 < k) {w w' : Word} {l l' θ : ℝ} (h : Aeq ((turnW k w (θ - l)).heights k) ((turnW k w' (θ - l')).heights k)) :
    Rw k w l θ = Rw k w' l' θ := by
  obtain ⟨S, hS, h⟩ := h
  unfold Rw
  rw [N63_6Fin.word_congr_ae (tipSteps_valid (k := k) w l) (tipSteps_valid (k := k) w' l') (hS.insert 0) (fun y hy => ?_) k]
  rw [mem_insert_iff, not_or] at hy
  have h1 := h y hy.2
  rw [turnW_heights hk _ _ hy.1, turnW_heights hk _ _ hy.1] at h1
  rw [tipSteps_value, tipSteps_value]
  linarith

theorem measurable_rw (hk : 0 < k) (θ : ℝ) : Measurable fun p : Word × ℝ => Rw k p.1 p.2 θ :=
  measurable_turnW (Ω := Word × ℝ) (measurable_tipWord hk) k measurable_const

/-- The strand sampled for this word. -/
def lowS (k : ℝ) (c : Outward) (θ : ℝ) : Stage := sampleStage (k, Rw k c.state.w c.state.last θ, shift c.state.h (θ * chi k))

/-- Every launched strand is, at countably many times, the strand of the word read again, which is good. -/
def Low (k : ℝ) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∀ i, u[c.index]? = some i → c.state.runs k i.θ → ((Rw k c.state.w c.state.last i.θ).ordered ∧ Good k (Rw k c.state.w c.state.last i.θ) (lowS k c i.θ)) ∧
      Near (lowS k c i.θ) (c.state.strand k i.θ)

theorem Low.same {c : Outward} {i : BoundaryTurn} (h : Low k u c) (hi : u[c.index]? = some i) (hr : c.state.runs k i.θ)
    (hg : Good k (c.state.turn k i.θ) (c.state.strand k i.θ)) : N8_3Fin.Same (lowS k c i.θ) (c.state.strand k i.θ) := by
  obtain ⟨⟨-, h1⟩, h2⟩ := h i hi hr
  exact near_same h2 h1.ok.reg.cont hg.ok.reg.cont h1.ok.reg.fr.1 hg.ok.reg.fr.1

attribute [local irreducible] Rw

section Null

variable {c : HField → Outward} {P : Measure HField} [IsFiniteMeasure P]

theorem null_low (hk : 0 < k) (h : MO c P) : NullMeasurableSet {ω | Low k u (c ω)} P := by
  have key : AEMeasurable (fun ω => decide (Low k u (c ω))) P := by
    refine aem_turns (k := k) (u := u) (x := true) h (Eventually.of_forall fun ω h1 => ?_) fun i hi Q' hQ h1 => ?_
    · refine decide_eq_true fun i hidx hr => ?_
      rcases h1 with h1 | h1
      · rcases h1 with h1 | h1
        · rw [hr.1] at h1
          exact absurd h1 Bool.false_ne_true
        · rw [List.getElem?_eq_none h1] at hidx
          exact absurd hidx (by simp)
      · exact absurd hr.2 (h1 i hidx)
    · have h2 := h.mono hQ.absolutelyContinuous
      have hd := h1.mono fun ω h => h.1
      have ha := aem_strand (k := k) h2 hd i
      have hv : AEMeasurable (fun ω => Rw k (c ω).state.w (c ω).state.last i.θ) Q' :=
        (measurable_rw hk i.θ).comp_aemeasurable (h2.w.prodMk h2.last)
      have hb : AEMeasurable (fun ω => lowS k (c ω) i.θ) Q' :=
        sampler.1.comp_aemeasurable (aemeasurable_const.prodMk (hv.prodMk
          ((measurable_shift (i.θ * chi k)).comp_aemeasurable (aem_field h2 hd))))
      have : IsFiniteMeasure Q' := isFiniteMeasure_of_le P hQ
      refine (aem_decide ((nullMeasurableSet_good Q' k hv.measurable_mk hb.measurable_mk).inter
        (near_set hb.measurable_mk ha.measurable_mk).nullMeasurableSet)).congr ?_
      filter_upwards [h1, hv.ae_eq_mk, hb.ae_eq_mk, ha.ae_eq_mk] with ω h3 h4 h5 h6
      refine decide_eq_decide.2 ?_
      show ((hv.mk _ ω).ordered ∧ Good k (hv.mk _ ω) (hb.mk _ ω)) ∧ Near (hb.mk _ ω) (ha.mk _ ω) ↔ _
      rw [← h4, ← h5, ← h6]
      refine ⟨fun h7 j hj hr => ?_, fun h7 => h7 i h3.2.2.1 ⟨h3.1, h3.2.2.2⟩⟩
      rw [h3.2.2.1] at hj
      obtain rfl := Option.some_injective _ hj
      exact h7
  have h1 := key.nullMeasurableSet_preimage (measurableSet_singleton true)
  have h2 : (fun ω => decide (Low k u (c ω))) ⁻¹' {true} = {ω | Low k u (c ω)} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
  rwa [h2] at h1

end Null

theorem Low.of_same {c c' : Outward} (e : N42_1Fin.Same c c') (h : Low k u c') : Low k u c := fun i hi hr => by
  have hr' : c'.state.runs k i.θ := ⟨by rw [← e.done]; exact hr.1, by rw [← e.turn]; exact hr.2⟩
  have h1 := h i (by rw [← e.idx]; exact hi) hr'
  have h2 : lowS k c i.θ = lowS k c' i.θ := by unfold lowS; rw [e.w, e.l, e.h hr.1]
  rw [e.strand hr.1, h2, e.w, e.l]
  exact h1

variable {c : HField → Outward} {P : Measure HField} [IsProbabilityMeasure P]
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- **The strands are the strands of the words read again.** -/
theorem ae_low (hk : flowing k) (ha : b.permits k u) (h : Inv P k b u c n d Φ γ) : ∀ᵐ ω ∂P, Low k u (c ω) := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_low hk.1 h.mo).compl ?_
  filter_upwards [h.fibers] with ω₀ a1
  set S := Φ (d ω₀)
  suffices hS : ∀ᵐ ω ∂fib P d ω₀, Low k u (S.out ω) by
    filter_upwards [a1.2.1, hS] with ω e1 e2
    exact Low.of_same e1 e2
  by_cases hex : ∃ i, u[S.idx]? = some i ∧ S.done = false ∧ (S.turn k i).ready
  swap
  · exact Eventually.of_forall fun ω i hi hr => absurd ⟨i, hi, hr.1, hr.2⟩ hex
  obtain ⟨i, hi, hd, hr⟩ := hex
  have hmem : i ∈ u := List.mem_of_getElem? hi
  have hwo : S.w.ordered := (a1.2.2.sst.conf hd).1.ord
  set V := Rw k S.w S.l i.θ with hV
  have hr' : V.ready := rw_ready hk.1 S.l i.θ hr hwo
  have hcV : ∀ σ r, 0 ≤ r → V.cum σ r = (S.turn k i).cum σ r := fun σ r h0 => rw_cum hk.1 hwo S.l i.θ σ h0
  have hhe : V.heights k = (S.turn k i).heights k := N14_1.heights_eq_of_cum hr'.1 hr.1 hcV
  have hcr : ∀ s : Side, ∀ x ∈ s.ray, crit k < (S.turn k i).cum s |x| := fun s x hx =>
    (a1.2.2.sst.conf hd).1.crit hk.1 ha hmem hx
  have hg := ae_good_strand hk ha a1.2.2 hd hmem hr
  have hsrc : (fib P d ω₀).map (S.src k i) = (S.turn k i).field k := by
    have h1 := congrArg (Measure.map Prod.snd) (strand_law hk a1.2.2 hd hr)
    rwa [Measure.map_map measurable_snd ((a1.2.2.sst.meas_strand hd i).prodMk (a1.2.2.sst.meas_src hd i)),
      N37_3.coupled_snd hk.1 hr.1] at h1
  have hF : V.field k = (S.turn k i).field k := by
    rw [← N37_3.paired_snd hk.1 hr'.1, ← N37_3.paired_snd hk.1 hr.1,
      N33_1FinBd.paired_eq_of_heights hk.1 hr'.1 hr.1 (S := ∅) finite_empty fun y _ => by rw [hhe]]
  have hm : AEMeasurable (S.src k i) (fib P d ω₀) := (a1.2.2.sst.meas_src hd i).aemeasurable
  have h4 : ∀ᵐ ω ∂fib P d ω₀, N8_3Fin.Same (sampleStage (k, S.turn k i, S.src k i ω)) (sampleStage (k, V, S.src k i ω)) := by
    have h5 := N47_2FinTip.sample_congr hk hr hr' hhe.symm
    rw [← hsrc] at h5
    exact ae_of_ae_map hm h5
  have hG : Measurable fun g : HField => sampleStage (k, V, g) :=
    sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h6 : ∀ᵐ ω ∂fib P d ω₀, Good k V (sampleStage (k, V, S.src k i ω)) := by
    have h5 := ae_good hk hr' fun s x hx => by rw [hcV _ _ (abs_nonneg _)]; exact hcr s x hx
    have h7 : (fib P d ω₀).map (fun ω => sampleStage (k, V, S.src k i ω)) = stageLaw k V := by
      rw [show (fun ω => sampleStage (k, V, S.src k i ω)) = (fun g : HField =>
        sampleStage (k, V, g)) ∘ S.src k i from rfl, ← Measure.map_map hG (a1.2.2.sst.meas_src hd i), hsrc,
        ← hF, ← N37_3.coupled_snd hk.1 hr'.1, Measure.map_map hG measurable_snd, ← N15_6.coupled_fst hk.1 hr'.1]
      exact Measure.map_congr (sampler.2 k ⟨hk.1, hk.2.le⟩ _ hr')
    rw [← h7] at h5
    exact ae_of_ae_map (hG.comp (a1.2.2.sst.meas_src hd i)).aemeasurable h5
  filter_upwards [hg, h4, h6] with ω e1 e2 e3 j hj hjr
  have hj' : u[S.idx]? = some j := hj
  rw [hi] at hj'
  obtain rfl := Option.some_injective _ hj'
  exact ⟨⟨hr'.1, e3⟩, e2.1.symm, fun q => ⟨(congrFun e2.2.1 _).symm, (congrFun e2.2.2 _).symm⟩⟩

/-- **Two states with the same heights and the same field launch the same strand.** -/
theorem strands_eq (hk : 0 < k) {x y : Outward} {i j : BoundaryTurn} (hij : i.θ = j.θ) (hx : Low k u x) (hy : Low k v y)
    (h1 : u[x.index]? = some i) (h2 : v[y.index]? = some j) (r1 : x.state.runs k i.θ) (r2 : y.state.runs k j.θ)
    (g1 : N42_1Fin.Launch k u x) (g2 : N42_1Fin.Launch k v y) (hf : x.state.h = y.state.h)
    (hw : Aeq ((x.state.turn k i.θ).heights k) ((y.state.turn k i.θ).heights k)) : N8_3Fin.Same (x.state.strand k i.θ) (y.state.strand k i.θ) := by
  have e1 := hx.same h1 r1 (g1 i h1 r1)
  have e2 := hy.same h2 r2 (g2 j h2 r2)
  have e3 : lowS k x i.θ = lowS k y i.θ := by unfold lowS; rw [rw_congr hk hw, hf]
  rw [← hij] at e2
  rw [e3] at e1
  exact ⟨e1.1.symm.trans e2.1, e1.2.1.symm.trans e2.2.1, e1.2.2.symm.trans e2.2.2⟩

end IGBlueprint.Lib.N72_5Fin
