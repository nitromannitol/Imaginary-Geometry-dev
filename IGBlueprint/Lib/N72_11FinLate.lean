import IGBlueprint.Lib.N72_11FinDefs
import IGBlueprint.Lib.N43_4FinJcm
import IGBlueprint.Lib.N11_1RepConvDom
import IGBlueprint.Lib.N57_2FinWrd
import IGBlueprint.Lib.N37_3Stage
import IGBlueprint.Lib.N72_2FinLegJun
import IGBlueprint.Lib.N7_4FinA
import IGBlueprint.Lib.N15_3Access

/-!
# Node 72.11, LateStep

`late_stage` (deterministic): a point of a stage after the time `τ` is a limit of the half-plane off the hull at `τ`; this set is connected,
reaches to `∞` and is off the past. `ae_stage`: the stage of the chord is a function of the field. `lateStep`: **`LateStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (fwdHull)

namespace IGBlueprint.Lib.N72_11Fin

open IGBlueprint IGBlueprint.Lib

/-- **Later points of a stage.** -/
theorem late_stage {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hl : a.life = ⊤)
    (hh : a.path.trace ⊆ closure half) (hf : a.path.run 1 = pole) : Late a.path := by
  refine ⟨hh, fun τ hτ σ hσ => ?_⟩
  have hl0 : 0 < a.life := by rw [hl]; exact ENNReal.zero_lt_top
  have hlt : ∀ T : ℝ≥0, (T : ℝ≥0∞) < a.life := fun T => by rw [hl]; exact ENNReal.coe_lt_top
  set U := a.toDrive.realDriver with hU
  have hd : Continuous U := hW.comp continuous_real_toNNReal
  have hd0 : U 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  obtain ⟨T, -, hT, hrT⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW hW0 hl0 hτ
  have hη : InteractingSLE.IsLoewnerTrace U (fun v : ℝ => a.η v.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace (hl ▸ hg.1)
  set S : Set ℂ := QuantumZipper.H \ fwdHull U T with hS
  have hSc : IsPreconnected S := by
    rw [hS, ← QuantumZipper.RS.image_fwdMapInv_H hd hd0 T.coe_nonneg]
    exact ((convex_halfSpace_im_gt (0 : ℝ)).isPreconnected : IsPreconnected QuantumZipper.H).image _
      (QuantumZipper.RS.differentiableOn_fwdMapInv hd hd0 T.coe_nonneg).continuousOn
  have hSp : pole ∈ closure (pt '' S) := by
    refine N15_3Acc.pole_mem_closure fun R => ?_
    obtain ⟨M, hM⟩ := (InteractingSLE.isBounded_fwdHull hd (T : ℝ)).subset_closedBall 0
    have h0 : (0 : ℝ) < |M| + |R| + 1 := by positivity
    have hn : ‖((|M| + |R| + 1 : ℝ) : ℂ) * Complex.I‖ = |M| + |R| + 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    refine ⟨((|M| + |R| + 1 : ℝ) : ℂ) * Complex.I, ⟨?_, fun h => ?_⟩, ?_⟩
    · show 0 < (((|M| + |R| + 1 : ℝ) : ℂ) * Complex.I).im
      simpa using h0
    · have := hM h
      rw [mem_closedBall_zero_iff, hn] at this
      linarith [le_abs_self M, abs_nonneg R]
    · rw [hn]; linarith [abs_nonneg M, le_abs_self R]
  have hlater : ∀ T' : ℝ≥0, T ≤ T' → a.η T' ∈ closure S := fun T' hT' => by
    have h1 := (N11_1Rep.toLT hη (T' + 1)).tendsto_fwdMapInv_mul_I hd hd0 T'.coe_nonneg (lt_add_one _)
    rw [Real.toNNReal_coe] at h1
    refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun y hy => ?_)
    have h2 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hd hd0 T'.coe_nonneg
      (show (y : ℂ) * Complex.I ∈ QuantumZipper.H from by
        show 0 < ((y : ℂ) * Complex.I).im
        simpa using hy)
    exact ⟨h2.1, fun h3 => h2.2 ⟨h3.1, h3.2.trans (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 hT'))⟩⟩
  refine ⟨pt '' S, hSc.image _ OnePoint.continuous_coe.continuousOn, ?_, ?_, hSp⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
    rintro ⟨s, hs, e⟩
    have hoff := N43_4Fin.cut_off hg (hlt T) hv
    rcases hs.2.eq_or_lt with h | h
    · rw [h, hrT] at e
      exact hoff ⟨T, ⟨zero_le, le_rfl⟩, OnePoint.coe_injective e⟩
    · obtain ⟨T', -, h1, h2⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW hW0 hl0 ⟨hs.1, h.trans hτ.2⟩
      have h3 : T' ≤ T := by
        by_contra hc
        have := StrongMarkov.cl_mono a (not_le.1 hc).le
        rw [hT, h1] at this
        linarith
      rw [h2] at e
      exact hoff ⟨T', ⟨zero_le, h3⟩, OnePoint.coe_injective e⟩
  · have hin : ∀ T' : ℝ≥0, T ≤ T' → pt (a.η T') ∈ closure (pt '' S) := fun T' h =>
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hlater T' h, rfl⟩
    rcases hσ.2.eq_or_lt with h | h
    · rw [h, hf]; exact hSp
    · rcases hσ.1.eq_or_lt with h' | h'
      · rw [← h', hrT]; exact hin T le_rfl
      · obtain ⟨T', -, h1, h2⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW hW0 hl0 ⟨hτ.1.trans hσ.1, h⟩
        rw [h2]
        refine hin T' ?_
        by_contra hc
        have := StrongMarkov.cl_mono a (not_le.1 hc).le
        rw [hT, h1] at this
        linarith

/-- **The stage of the chord, read off the field.** -/
theorem ae_stage {K : ℝ} (hk : 0 < K) {w : Word} (hw : w.ordered) {R : Stage × HField → Prop} (h : ∀ᵐ p ∂coupled K w, R p) :
    ∃ f : HField → Stage, ∀ᵐ g ∂w.field K, R (f g, g) := by
  obtain ⟨-, f, hf, he⟩ := N37_3Stage.recovers_stage hk hw
  refine ⟨f, ?_⟩
  have hm : Measurable fun g : HField => (f g, g) := hf.prodMk measurable_id
  have h1 : (w.field K).map (fun g => (f g, g)) = coupled K w := by
    rw [← N37_3.coupled_snd hk hw, Measure.map_map hm measurable_snd]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [he] with p hp
    exact Prod.ext hp rfl
  rw [← h1] at h
  exact ae_of_ae_map hm.aemeasurable h

/-- **`LateStep`.** -/
theorem lateStep : LateStep := by
  intro K w hK hw
  have hk : 0 < K := by linarith
  have h1 : ∀ᵐ p ∂coupled K w, p.1.generated ∧ Continuous p.1.W ∧ p.1.W 0 = 0 ∧ p.1.life = ⊤ := by
    have h := N72_2Fin.Leg.stage_right hK hw
    rw [← N15_6.coupled_fst hk hw.1] at h
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have h2 : ∀ᵐ p ∂coupled K w, jointGraph ((K,w),p.2) = p.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hk hw.1) (N57_2Fin.graph_ae hk hw.1)
  have h3 : ∀ᵐ p ∂coupled K w, N72_2Fin.Leg.Guard K w p.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hk hw.1) (N72_2Fin.Leg.junction K hK w hw)
  obtain ⟨f, hf⟩ := ae_stage hk hw.1 (h1.and (h2.and h3))
  filter_upwards [hf] with g ⟨⟨h4, h5, h6, h7⟩, h8, h9⟩
  rw [h8]
  exact late_stage h4 h5 h6 h7 h9.1 h9.2.1

end IGBlueprint.Lib.N72_11Fin
