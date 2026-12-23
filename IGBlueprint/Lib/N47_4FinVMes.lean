import IGBlueprint.Lib.N47_4FinVChe

/-!
# Node 47.4: the chord of a random tip and the hit programs

`null_cover`: the condition that a random curve is in the closure of countably many random curves is measurable. `chord_tip`: `chord_fixed₂` at the
tip after any number of stages of a plan.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin IGBlueprint.Lib.N47_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### Measurability -/

theorem trace_range (c : Curve) : c.trace = range c.run := by
  refine subset_antisymm (image_subset_range _ _) ?_
  rintro _ ⟨t, rfl⟩
  by_cases h : t ∈ unitInterval
  · exact ⟨t, h, rfl⟩
  · unfold Curve.run Curve.trace
    rw [dif_neg h]
    split_ifs
    · exact ⟨0, by simp, by unfold Curve.run; rw [dif_pos (by simp : (0 : ℝ) ∈ unitInterval)]; rfl⟩
    · exact ⟨1, by simp, by unfold Curve.run; rw [dif_pos (by simp : (1 : ℝ) ∈ unitInterval)]; rfl⟩

theorem cover_iff {ι : Type} {X : Curve} {S : ι → Prop} {Y : ι → Curve} : X.trace ⊆ closure {z | ∃ j, S j ∧ z ∈ (Y j).trace} ↔
    ∀ (q : ℚ) (n : ℕ), ∃ (j : ι) (r : ℚ), S j ∧ dist (X.run q) ((Y j).run r) < 1 / ((n : ℝ) + 1) := by
  constructor
  · intro h q n
    have h1 := h (by rw [trace_range]; exact ⟨(q : ℝ), rfl⟩ : X.run q ∈ X.trace)
    obtain ⟨z, ⟨j, hj, hz⟩, hd⟩ := Metric.mem_closure_iff.1 h1 _ (Nat.one_div_pos_of_nat (n := n))
    rw [trace_range] at hz
    obtain ⟨t, rfl⟩ := hz
    have ho : IsOpen {t : ℝ | dist (X.run q) ((Y j).run t) < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt (continuous_const.dist (N17_2Window.continuous_run (Y j))) continuous_const
    obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨t, hd⟩
    exact ⟨j, r, hj, hr⟩
  · intro h
    rw [trace_range]
    have h1 : closure (range fun q : ℚ => X.run q) ⊆ closure {z | ∃ j, S j ∧ z ∈ (Y j).trace} := by
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨q, rfl⟩
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_one_div hε
      obtain ⟨j, r, hj, hd⟩ := h q n
      exact ⟨_, ⟨j, hj, by rw [trace_range]; exact ⟨_, rfl⟩⟩, hd.trans hn⟩
    refine subset_trans ?_ h1
    have h2 : DenseRange fun q : ℚ => (q : ℝ) := Rat.denseRange_cast
    rintro _ ⟨t, rfl⟩
    have h3 := image_closure_subset_closure_image (N17_2Window.continuous_run X) (mem_image_of_mem _ (h2 t))
    rwa [← range_comp] at h3

section Meas

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {ι : Type} [Countable ι]

theorem null_cover {X : Ω → Curve} {S : ι → Set Ω} {Y : ι → Ω → Curve} (hX : AEMeasurable X Q) (hS : ∀ j, NullMeasurableSet (S j) Q)
    (hY : ∀ j, AEMeasurable (Y j) Q) : NullMeasurableSet {ω | (X ω).trace ⊆ closure {z | ∃ j, ω ∈ S j ∧ z ∈ (Y j ω).trace}} Q := by
  have h1 : {ω | (X ω).trace ⊆ closure {z | ∃ j, ω ∈ S j ∧ z ∈ (Y j ω).trace}} =
      ⋂ (q : ℚ) (n : ℕ), ⋃ (j : ι) (r : ℚ), S j ∩ {ω | dist ((X ω).run q) ((Y j ω).run r) < 1 / ((n : ℝ) + 1)} := by
    ext ω
    rw [mem_ofPred_eq, cover_iff (S := fun j => ω ∈ S j) (Y := fun j => Y j ω)]
    simp only [mem_iInter, mem_iUnion]
    rfl
  rw [h1]
  refine NullMeasurableSet.iInter fun q => NullMeasurableSet.iInter fun n => NullMeasurableSet.iUnion fun j => NullMeasurableSet.iUnion fun r => (hS j).inter ?_
  exact nullMeasurableSet_lt (((N1_1.measurable_run q).comp_aemeasurable hX).dist ((N1_1.measurable_run r).comp_aemeasurable (hY j))) aemeasurable_const

end Meas

theorem after_after (u : BoundaryPlan) (l l' : WordLog) : after (after u l) l' = after u (l ++ l') := by
  unfold after
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  unfold shiftT
  simp only [Function.comp_apply, List.append_assoc]

section Gen

variable {k : ℝ} {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u v : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- An interior tip of the run at a tip is a measurable condition. -/
theorem null_insideL (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (m : ℕ) :
    NullMeasurableSet {ω | (runOf k (after v (c ω).log) (c ω) m).insideTip} (P.restrict {ω | (c ω).state.done = false}) := by
  have hr := (inv_runL hk hv h hG m).1
  have hac : P.restrict {ω | (c ω).state.done = false} ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hlen : NullMeasurableSet {ω | (c ω).log.length < (runL k v (c ω) m).log.length} (P.restrict {ω | (c ω).state.done = false}) :=
    nullMeasurableSet_lt (measurable_length.comp_aemeasurable (h.mo.mono hac).log) (measurable_length.comp_aemeasurable hr.log)
  refine ((null_tip hr).inter hlen).congr (Eventually.of_forall fun ω => propext ?_)
  exact inside_pre

end Gen

/-! ### The chord of a tip -/

variable {K : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {l : WordLog} {u : BoundaryPlan}

/-- **The chord of the tip after `n` stages.** -/
theorem chord_tip (hK : 4 < K) (hb : b.valid) (hu : (u ++ tipPlan).valid) (hp : b.permits (dual K) (u ++ tipPlan)) {φ : ℝ} (hφ : φ ∈ angs)
    (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hm : MapsTo F half disc) (n : ℕ) :
    ∀ᵐ g ∂b.law, let e := Outward.atStage (dual K) b (u ++ tipPlan) g n
      e.state.done = false → US (logG F (l ++ e.log)) → (turnW (dual K) ((e.stepMean (dual K)).word (dual K) 0 0) φ).ready →
        ((crd K (e.stepMean (dual K)) e.state.h).map exchange).trace ⊆ closure (good₂ (dual K) (e.stepMean (dual K)) D F (l ++ e.log) e.state.h) := by
  have hk := dual_flowing hK
  have hF' := hF.mono subset_closure
  have : Countable angs := angs_countable.to_subtype
  have : IsProbabilityMeasure b.law := prob_law hk hb
  obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all hk hb hu hp n
  set e : HField → Outward := fun g => Outward.atStage (dual K) b (u ++ tipPlan) g n with he
  have hG : ∀ᵐ g ∂b.law, (e g).state.done = false → ((e g).stepMean (dual K)).permits (dual K) tipPlan := by
    filter_upwards [ae_path hk hb hu hp] with g hg hl i hi
    exact tip_permits hk.1 ((hg.st n).live hl).1 hp i (List.mem_append_right _ hi)
  refine inv_transferL (c := e) (G := fun b' => b'.permits (dual K) tipPlan)
    (q := fun L b' g => US (logG F (l ++ L)) → (turnW (dual K) (b'.word (dual K) 0 0) φ).ready →
      ((crd K b' g).map exchange).trace ⊆ closure (good₂ (dual K) b' D F (l ++ L) g)) hk.1 hI hG (fun L b' hb' hp' => ?_) ?_
  · by_cases h1 : US (logG F (l ++ L)) ∧ (turnW (dual K) (b'.word (dual K) 0 0) φ).ready
    · filter_upwards [chord_fixed₂ (D := D) hK hb' hp' hφ hF hi hm h1.1 h1.2] with g hg _ _ using hg
    · exact Eventually.of_forall fun g h2 h3 => absurd ⟨h2, h3⟩ h1
  · have hE := inv_live hI
    set Q := b.law.restrict {g | (e g).state.done = false} with hQ
    have hac : Q ≪ b.law := Measure.restrict_le_self.absolutelyContinuous
    have hlive : ∀ᵐ ω ∂Q, (e ω).state.done = false := ae_restrict_mem₀ hE
    have heQ : MO e Q := hI.mo.mono hac
    have hV : ∀ (l' : List (angs × ℕ)) (ψ : angs), (after (planOf (prg l' ψ) D F) l).valid := fun l' ψ => after_valid (pl_valid hF' l' ψ).1 l
    have hGV : ∀ (l' : List (angs × ℕ)) (ψ : angs), ∀ᵐ g ∂b.law, (e g).state.done = false →
        ((e g).stepMean (dual K)).permits (dual K) (after (planOf (prg l' ψ) D F) l) := fun l' ψ => by
      filter_upwards [hG] with g hg hl
      exact after_permits (permits_between hk (hg hl) (pl_valid hF' l' ψ).2) l
    have e1 : ∀ (l' : List (angs × ℕ)) (ψ : angs) (g : HField) (m : ℕ),
        runOf (dual K) (after (after (planOf (prg l' ψ) D F) l) (e g).log) (e g) m =
          Outward.atStage (dual K) ((e g).stepMean (dual K)) (PL l' ψ D F (l ++ (e g).log)) (e g).state.h m := fun l' ψ g m => by
      rw [after_after]; rfl
    -- the chord and the programs
    have h1 : NullMeasurableSet {g | ((tcg K (e g)).map exchange).trace ⊆ closure {z | ∃ j : List (angs × ℕ) × angs,
        g ∈ {g | ∀ i < j.1.length, (runOf (dual K) (after (after (planOf (prg j.1 j.2) D F) l) (e g).log) (e g) (i + 1)).insideTip} ∧
          z ∈ (runL (dual K) (after (planOf (prg j.1 j.2) D F) l) (e g) j.1.length).state.past.trace}} Q := by
      refine null_cover ((N26_3Fin.measurable_mapCurve N17_2Rev.continuous_exchange).comp_aemeasurable (aem_tcg hK heQ)) (fun j => ?_) fun j => (inv_runL hk (hV _ _) hI (hGV _ _) j.1.length).1.past
      simp only [ofPred_forall]
      exact NullMeasurableSet.iInter fun i => NullMeasurableSet.iInter fun _ => null_insideL hk (hV _ _) hI (hGV _ _) _
    have h2 : NullMeasurableSet {g | US (logG F (l ++ (e g).log))} Q :=
      ((measurable_append measurable_const measurable_id).comp_aemeasurable heQ.log).nullMeasurableSet_preimage (measurable_US hF')
    have h3 : NullMeasurableSet {g | (turnW (dual K) (((e g).stepMean (dual K)).word (dual K) 0 0) φ).ready} Q := by
      have h4 := (runOf_mo_zero hk.1 (after tipPlan []) heQ hlive).w
      have h5 : Measurable fun w : Word => turnW (dual K) w φ := measurable_turnW measurable_id (dual K) measurable_const
      exact (h5.comp_aemeasurable h4).nullMeasurableSet_preimage (measurableSet_ready measurable_id)
    refine null_live hE ((h2.inter h3).compl.union h1) ?_
    refine Eventually.of_forall fun g hl => ?_
    replace hl : (e g).state.done = false := hl
    have e2 : tcg K (e g) = crd K ((e g).stepMean (dual K)) (e g).state.h := tcg_live hl
    have e3 : {z | ∃ j : List (angs × ℕ) × angs,
        g ∈ {g | ∀ i < j.1.length, (runOf (dual K) (after (after (planOf (prg j.1 j.2) D F) l) (e g).log) (e g) (i + 1)).insideTip} ∧
          z ∈ (runL (dual K) (after (planOf (prg j.1 j.2) D F) l) (e g) j.1.length).state.past.trace} =
        good₂ (dual K) ((e g).stepMean (dual K)) D F (l ++ (e g).log) (e g).state.h := by
      unfold good₂
      simp only [mem_ofPred_eq, e1]
      ext z
      refine exists_congr fun j => and_congr_right fun _ => ?_
      show z ∈ (runOf (dual K) (after (after (planOf (prg j.1 j.2) D F) l) (e g).log) (e g) j.1.length).state.past.trace ↔ _
      rw [e1]
    constructor
    · rintro (h4 | h4) h5 h6
      · exact absurd ⟨h5, h6⟩ h4
      · have h7 : ((tcg K (e g)).map exchange).trace ⊆ closure _ := h4
        rw [e3, e2] at h7; exact h7
    · intro h4
      by_cases h5 : US (logG F (l ++ (e g).log)) ∧ (turnW (dual K) (((e g).stepMean (dual K)).word (dual K) 0 0) φ).ready
      · refine Or.inr ?_
        show ((tcg K (e g)).map exchange).trace ⊆ closure _
        rw [e3, e2]; exact h4 h5.1 h5.2
      · exact Or.inl h5

end IGBlueprint.Lib.N47_4Fin
