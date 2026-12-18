import IGBlueprint.Lib.N21_1PairChainUpper
import IGBlueprint.Lib.N21_1PairEventRestart

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair.BoundedRadialSegment

open InteractingSLE.Sec2.Restart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}
  {z : Ω → RawState a} {H : ℝ≥0}

local notation "Seg" => BoundedRadialSegment P F q μ a B z H

def liveBeforeH (X : Seg) : Set Ω :=
  {ω | X.τ ω<H ∧ ¬((X.X ω).atCut a (X.τ ω)).killed}

theorem measurable_liveBeforeH (X : Seg) :
    MeasurableSet[restartFiltration F X.τ X.stop 0] (liveBeforeH X) := by
  let G := restartFiltration F X.τ X.stop
  have hm : Measurable[G 0] X.τ := measurable_clock_at_stop X.stop
  have hv : Measurable[G 0] (fun ω => radialRawState a (X.X ω) (X.τ ω)) :=
    rawState_at_stop_measurable X.stop X.adapted_X X.frozen_X
  have he : liveBeforeH X={ω | X.τ ω<H} ∩
      (fun ω => radialRawState a (X.X ω) (X.τ ω))⁻¹' {v : RawState a | (rawStateWord a v).killed}ᶜ := by
    ext ω
    simp [liveBeforeH,rawStateWord_radialRawState]
  rw [he]
  exact (measurableSet_lt hm measurable_const).inter (hv (measurable_rawStateWord_killed a).compl)

/-- If the terminal cut is live before the deterministic cap with
positive probability, an adapted further extension strictly increases
the expected clock. -/
theorem exists_extension_of_live_event [F.IsRightContinuous] (hq : 0 < q)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    (X : Seg) (hE : P (liveBeforeH X)≠0) :
    ∃ Y : Seg, X ≤ Y ∧ X.score<Y.score := by
  let E := liveBeforeH X
  let G := restartFiltration F X.τ X.stop
  have hEm : MeasurableSet[G 0] E := measurable_liveBeforeH X
  have hELive (ω : Ω) (hω : ω∈E) : ¬((X.X ω).atCut a (X.τ ω)).killed := hω.2
  obtain ⟨Z,hZm,hZa,hZf,τ,hτ,hAgree,hZ⟩ := exists_radial_restart_on_event hq a hB hBc hnull
    X.stop X.adapted_X X.frozen_X X.through hEm hE hELive
  let η (ω : Ω) := if ω∈E then min (τ ω) (H-X.τ ω) else 0
  let S (ω : Ω) := X.τ ω+η ω
  have hm : Measurable[G 0] X.τ := measurable_clock_at_stop X.stop
  have hη : IsStoppingTime G (fun ω => (η ω : WithTop ℝ≥0)) := by
    intro t
    have hE' : MeasurableSet[G t] E := (G.mono (show 0 ≤ t from bot_le)) _ hEm
    have hm' : Measurable[G t] (fun ω => H-X.τ ω) :=
      measurable_const.sub (hm.mono (G.mono (show 0 ≤ t from bot_le)) le_rfl)
    have he : {ω | (η ω : WithTop ℝ≥0) ≤ t}=
        Eᶜ ∪ (E ∩ ({ω | (τ ω : WithTop ℝ≥0) ≤ t} ∪ {ω | H-X.τ ω ≤ t})) := by
      ext ω
      by_cases hh : ω∈E
      · simp only [η,hh,ite_true,mem_setOf_eq,WithTop.coe_le_coe,mem_union,mem_inter_iff,mem_compl_iff,not_true_eq_false,false_or,true_and,min_le_iff]
      · simp only [η,hh,ite_false,mem_setOf_eq,WithTop.coe_le_coe,mem_union,mem_inter_iff,mem_compl_iff,not_false_eq_true,true_or,zero_le]
    rw [he]
    exact hE'.compl.union (hE'.inter ((hτ t).union (measurableSet_le hm' measurable_const)))
  have hS : IsStoppingTime F (fun ω => (S ω : WithTop ℝ≥0)) :=
    Sec5.Markov.isStoppingTime_restartTime X.stop
      (fun A hA hA0 t => (F.mono (show 0 ≤ t from bot_le)) _ (hnull A hA hA0)) hη
      (ae_of_all _ fun _ => WithTop.coe_ne_top)
  have hcap (ω : Ω) : S ω ≤ H := by
    by_cases hω : ω∈E
    · calc
        S ω ≤ X.τ ω+(H-X.τ ω) := by
          exact add_le_add le_rfl (by simp [η,hω,min_le_right])
        _ = H := add_tsub_cancel_of_le (X.cap ω)
    · simpa [S,η,hω] using X.cap ω
  have hthrough : ∀ᵐ ω ∂P, 0 < S ω ∧ RawThrough q μ a (B · ω) (z ω) (Z ω) (S ω) := by
    filter_upwards [X.through,hZ] with ω hX hz
    refine ⟨hX.1.trans_le le_self_add,?_⟩
    by_cases hω : ω∈E
    · have hh := (hz hω).2.2.through
      have hSle : S ω ≤ X.τ ω+τ ω := by
        exact add_le_add le_rfl (by simp [η,hω,min_le_left])
      exact fun t ht => let hp := hh t (ht.trans hSle)
        ⟨hp.1,fun hlt => hp.2.1 (hlt.trans_le hSle),hp.2.2⟩
    · have hEq : S ω=X.τ ω := by simp [S,η,hω]
      rw [hEq]
      exact hX.2.congr_on fun t ht => ⟨(hAgree ω t ht).1.symm,fun i => ((hAgree ω t ht).2 i).symm⟩
  let Y : Seg := ⟨Z,S,hZm,hZa,fun ω => (hZf ω).1,hS,hcap,hthrough⟩
  have hXY : X ≤ Y := ae_of_all _ fun ω =>
    ⟨le_self_add,fun t ht => ⟨(hAgree ω t ht).1.symm,fun i => ((hAgree ω t ht).2 i).symm⟩⟩
  have hStrict : ∀ᵐ ω ∂P, ω∈E → X.τ ω<Y.τ ω := by
    filter_upwards [hZ] with ω hz hω
    have hHt : X.τ ω<H := hω.1
    have hpos : 0 < η ω := by
      simp only [η,hω,if_true]
      exact lt_min (hz hω).1 (tsub_pos_of_lt hHt)
    exact lt_add_of_pos_right _ hpos
  refine ⟨Y,hXY,lt_of_le_of_ne (score_mono hXY) ?_⟩
  intro hscore
  have hle : ∀ᵐ ω ∂P, (X.τ ω:ℝ) ≤ (Y.τ ω:ℝ) := hXY.mono fun _ hh => NNReal.coe_le_coe.2 hh.1
  have hEq := (integral_eq_iff_of_ae_le (integrable_clock X) (integrable_clock Y) hle).1 hscore
  have hEae : ∀ᵐ ω ∂P, ω∉E := by
    filter_upwards [hEq,hStrict] with ω he hs hω
    exact (ne_of_lt (hs hω)) (NNReal.coe_inj.1 he)
  exact hE (by simpa using ae_iff.1 hEae)

theorem score_chainClock_limit (f : ℕ → Seg) (hf : Monotone f) (Y : Seg)
    (hY : Y.τ=chainClock f) :
    Tendsto (fun n => (f n).score) atTop (𝓝 Y.score) := by
  have hcoh := ae_chain_coherent hf
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ((f n).τ ω:ℝ)) atTop (𝓝 (Y.τ ω:ℝ)) := by
    filter_upwards [hcoh] with ω hw
    have hh := tendsto_atTop_ciSup (fun n m h => (hw n m h).1) (chainClock_bdd f ω)
    change Tendsto (fun n => (f n).τ ω) atTop (𝓝 (chainClock f ω)) at hh
    rw [← hY] at hh
    exact NNReal.continuous_coe.continuousAt.tendsto.comp hh
  exact tendsto_integral_filter_of_dominated_convergence (μ := P)
    (F := fun n ω => ((f n).τ ω:ℝ)) (f := fun ω => (Y.τ ω:ℝ)) (fun _ => (H:ℝ))
    (Eventually.of_forall fun n => (integrable_clock (f n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun ω => by
      change ‖((f n).τ ω:ℝ)‖ ≤ (H:ℝ)
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [((f n).τ ω).2,H.2],NNReal.coe_le_coe.2 ((f n).cap ω)⟩)
    (integrable_const _) hlim

/-- Maximal expected bounded clock forces terminal threshold killing
unless the clock reaches the deterministic horizon. -/
theorem exists_maximal_segment [F.IsRightContinuous] (hq : 0 < q)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB₀ : ∀ ω,B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    (X₀ : Seg) :
    ∃ Y : Seg, X₀ ≤ Y ∧ (∀ᵐ ω ∂P, Y.τ ω=H ∨ ((Y.X ω).atCut a (Y.τ ω)).killed) := by
  obtain ⟨f,hf₀,hf,hmax⟩ := exists_maximal_chain X₀
  obtain ⟨Y,hY,hτ⟩ := exists_chain_upper hq hB hBc hB₀ hnull f hf
  have hb : BddAbove (Set.range (score ∘ f)) := by
    refine ⟨(H:ℝ),fun r hr => ?_⟩
    obtain ⟨n,hn⟩ := hr
    rw [← hn]
    exact score_le (f n)
  have hm : Monotone (score ∘ f) := fun n m h => score_mono (hf h)
  have hYscore : Y.score=sSup (Set.range (score ∘ f)) :=
    tendsto_nhds_unique (score_chainClock_limit f hf Y hτ) (tendsto_atTop_ciSup hm hb)
  have hNoLive : P (liveBeforeH Y)=0 := by
    by_contra h
    obtain ⟨Z,hYZ,hstrict⟩ := exists_extension_of_live_event hq hB hBc hnull Y h
    have hh := hmax Z (fun n => (hY n).trans hYZ)
    rw [← hYscore] at hh
    exact hstrict.not_ge hh
  have hNoLiveAe : ∀ᵐ ω ∂P, ω∉liveBeforeH Y := ae_iff.2 (by simpa using hNoLive)
  refine ⟨Y,hf₀ ▸ hY 0,?_⟩
  filter_upwards [hNoLiveAe] with ω hw
  by_cases ht : Y.τ ω=H
  · exact Or.inl ht
  · exact Or.inr (by by_contra hk; exact hw ⟨lt_of_le_of_ne (Y.cap ω) ht,hk⟩)

end IGBlueprint.Lib.N21_1Pair.BoundedRadialSegment
