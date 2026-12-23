import IGBlueprint.Lib.N15_3Meet

/-!
# Node 60.1: the restart at a first meeting, on an event of the past

`N15_3Meet.ae_rpath_meet` with one more event: some given marks are still right of the driver at the meeting time. (A mark may be swallowed
without a visit; then other marks are swallowed with it.) The proof is that of `ae_rpath_meet`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.StageMarkovStop
  IGBlueprint.Lib.N15_1M IGBlueprint.Lib.N15_3Strong IGBlueprint.Lib.N2_1 IGBlueprint.Lib.N15_3Meet

variable {K : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}

/-- The marks of `J` are right of the driver at `t`. -/
def Free (w : Word) (J : Set (Fin w.right.length)) (a : Stage) (t : ℝ≥0) : Prop := ∀ j ∈ J, a.W t < a.toDrive.right w j t

/-- **The restart at the first meeting time, on the event that the marks of `J` are still free.** -/
theorem ae_rpath_meet_free (hK : 0 < K) (hR : Runs K w e.law X) (j0 : Fin w.right.length) (J : Set (Fin w.right.length))
    (Q : Word → Prop) {P : Set Curve} (hP : MeasurableSet P)
    (hall : ∀ w' : Word, w'.ready → Q w' → ∀ᵐ c ∂chordal K w', c ∈ P)
    (hQ : ∀ᵐ ω ∂e.law, ∀ t0 : ℝ≥0, meetT w j0 X ω = t0 → 0 < t0 →
      (t0 : ℝ≥0∞) < (X ω).life → Free w J (X ω) t0 → Q ((X ω).reword w t0)) :
    ∀ᵐ ω ∂e.law, ∀ t0 : ℝ≥0, meetT w j0 X ω = t0 → 0 < t0 →
      (t0 : ℝ≥0∞) < (X ω).life → Free w J (X ω) t0 → rpath w t0 (X ω) ∈ P := by
  obtain ⟨-, ⟨F, Bm, hEv⟩, hfg⟩ := hR
  have := hEv.1
  set 𝓖 := InteractingSLE.usualAugmentation F e.law with h𝓖
  have hE𝓖 : Evolves K w e.law 𝓖 (Stage.toDrive ∘ X) Bm :=
    ⟨hEv.1, InteractingSLE.Ito.isIntegratedSLEEvolution_usualAugmentation hEv.2⟩
  -- the gap is continuous off a null set of the augmentation
  set N₀ : Set e.space := {ω | ¬ ContinuousOn (fun t => (X ω).toDrive.right w j0 t - (X ω).W t)
    {t | (t : ℝ≥0∞) < (X ω).life}} with hN₀def
  have hN₀ : e.law N₀ = 0 := by
    rw [← ae_iff]
    filter_upwards [hfg] with ω h
    exact ((h.1.2.1 .right j0).sub h.1.1).continuousOn
  set N := toMeasurable e.law N₀ with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : e.law N = 0 := by rw [hNdef, measure_toMeasurable]; exact hN₀
  have hNt : ∀ t, MeasurableSet[𝓖 t] N := fun t =>
    InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hNm hN0 t
  have hc : ∀ ω ∉ N, ContinuousOn (fun t => (X ω).toDrive.right w j0 t - (X ω).W t)
      {t | (t : ℝ≥0∞) < (X ω).life} := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hτ := InteractingSLE.Sec7.isStoppingTime_firstMeet_off hE𝓖.2.2.1 (hE𝓖.2.2.2.2.1 j0) hNt hc
  set τ : e.space → ℝ≥0∞ := InteractingSLE.Sec7.zeroOn N (meetT w j0 X) with hτdef
  -- the truncations
  set T : ℕ → e.space → ℝ≥0 := fun M ω => (min (τ ω) (M : ℝ≥0∞)).toNNReal with hTdef
  have hTc : ∀ M ω, ((T M ω : ℝ≥0) : ℝ≥0∞) = min (τ ω) (M : ℝ≥0∞) := fun M ω =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hTs : ∀ M : ℕ, IsStoppingTime 𝓖 fun ω => ((T M ω : ℝ≥0) : WithTop ℝ≥0) := by
    intro M
    have h := hτ.min_const (M : ℝ≥0)
    convert h using 2 with ω
    exact hTc M ω
  set pW := InteractingSLE.Sec2.Restart.progVersion (fun ω => (X ω).life) (fun s ω => (X ω).W s) with hpW
  set pV := fun j : Fin w.right.length =>
    InteractingSLE.Sec2.Restart.progVersion (fun ω => (X ω).life) (fun s ω => (X ω).toDrive.right w j s) with hpV
  have hfree : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (Free w J (X ω) t ↔ ∀ j ∈ J, pW t ω < pV j t ω) := by
    filter_upwards [hEv.2.2.2.2.2] with ω hp t ht
    obtain ⟨a1, -, a3⟩ := InteractingSLE.Sec2.Restart.restart_values (W := fun s ω => (X ω).W s)
      (VL := fun j s ω => (X ω).toDrive.left w j s) (VR := fun j s ω => (X ω).toDrive.right w j s) (B := Bm) (ζ := fun ω => (X ω).life) (ω := ω) hp ht
    unfold Free
    rw [hpW, hpV]
    simp only [a1, a3]
  have hAJ : ∀ M : ℕ, MeasurableSet[(hTs M).measurableSpace] (⋂ j ∈ J, {ω | pW (T M ω) ω < pV j (T M ω) ω}) := fun M => by
    refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
    exact measurableSet_lt (mδ := (hTs M).measurableSpace) (InteractingSLE.Sec2.Restart.measurable_eval_stop (InteractingSLE.Sec2.Restart.isStronglyProgressive_progVersion hE𝓖.2.2.1) (hTs M))
      (InteractingSLE.Sec2.Restart.measurable_eval_stop (InteractingSLE.Sec2.Restart.isStronglyProgressive_progVersion (hE𝓖.2.2.2.2.1 j)) (hTs M))
  set A : ℕ → Set e.space := fun M => {ω | T M ω < M} ∩ {ω | 0 < T M ω} ∩
    {ω | ((T M ω : ℝ≥0) : ℝ≥0∞) < (X ω).life} ∩ ⋂ j ∈ J, {ω | pW (T M ω) ω < pV j (T M ω) ω} with hAdef
  have hA : ∀ M, MeasurableSet[(hTs M).measurableSpace] (A M) := by
    intro M
    refine MeasurableSet.inter ?_ (hAJ M)
    refine (((hTs M).measurableSet_lt' (M : ℝ≥0)).congr ?_ |>.inter
      (((hTs M).measurableSet_gt' 0).congr ?_)).inter
      (InteractingSLE.AuditFix.Markov.measurableSet_lt_lifetime hE𝓖.2 (hTs M))
    · ext ω
      simp only [mem_ofPred_eq, WithTop.coe_lt_coe]
    · ext ω
      simp only [mem_ofPred_eq, WithTop.coe_lt_coe]
  have hnot : ∀ᵐ ω ∂e.law, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  -- on `A M` off `N`, the truncation is the first meeting time
  have hTeq : ∀ M ω, ω ∉ N → ω ∈ A M → meetT w j0 X ω = T M ω := by
    intro M ω hωN hω
    have h1 := hTc M ω
    have hlt : ((T M ω : ℝ≥0) : ℝ≥0∞) < (M : ℝ≥0∞) := by exact_mod_cast hω.1.1.1
    rw [h1] at hlt ⊢
    have hle : τ ω ≤ (M : ℝ≥0∞) := by
      by_contra hn
      push Not at hn
      rw [min_eq_right hn.le] at hlt
      exact lt_irrefl _ hlt
    rw [min_eq_left hle, hτdef, InteractingSLE.Sec7.zeroOn_of_notMem hωN]
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂e.law, ω ∈ A M → rpath w (T M ω) (X ω) ∈ P := by
    intro M
    refine ae_rpath_at hK hE𝓖 (hTs M) (hA M) (fun ω h => h.1.2) (fun ω h => h.1.1.2) Q ?_ hP hall
    filter_upwards [hQ, hnot, hfree] with ω hq hωN hf hω
    exact hq _ (hTeq M ω hωN hω) hω.1.1.2 hω.1.2 ((hf _ hω.1.2).2 (mem_iInter₂.1 hω.2))
  filter_upwards [ae_all_iff.2 hM, hnot, hfree] with ω h hωN hf t0 ht0 hpos hlife hJ
  obtain ⟨M, hMt⟩ := exists_nat_gt (t0 : ℝ≥0)
  have hτω : τ ω = t0 := by rw [hτdef, InteractingSLE.Sec7.zeroOn_of_notMem hωN, ht0]
  have hTω : T M ω = t0 := by
    show (min (τ ω) (M : ℝ≥0∞)).toNNReal = t0
    rw [hτω, min_eq_left (by exact_mod_cast hMt.le), ENNReal.toNNReal_coe]
  have hmem : ω ∈ A M := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, mem_iInter₂.2 fun j hj => ?_⟩
    · show T M ω < M
      rw [hTω]
      exact_mod_cast hMt
    · show 0 < T M ω
      rw [hTω]
      exact hpos
    · show ((T M ω : ℝ≥0) : ℝ≥0∞) < (X ω).life
      rw [hTω]
      exact hlife
    · show pW (T M ω) ω < pV j (T M ω) ω
      rw [hTω]
      exact (hf _ hlife).1 hJ j hj
  have := h M hmem
  rwa [hTω] at this

end IGBlueprint.Lib.N60_1Fin
