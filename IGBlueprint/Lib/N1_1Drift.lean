import IGBlueprint.Lib.N1_1Time
import IGBlueprint.Lib.N1_1Runs
import BrownianMotion.Auxiliary.StoppedProcess

/-! Positivity of the Bessel drift from a nontrivial adjacent start. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

theorem local_nonneg_zero (hM : IsLocalMartingale M 𝓕 P)
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ M t ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, M t ω = 0 := by
  obtain ⟨τ,hτ,hm⟩ := hM
  let Z := fun n => stoppedProcess (fun s => {ω | ⊥ < τ n ω}.indicator (M s)) (τ n)
  have hz (n : ℕ) : ∀ᵐ ω ∂P, Z n t ω = 0 := by
    have hmar : Martingale (Z n) 𝓕 P := (hm n).1
    have hz0 : Z n 0 =ᵐ[P] 0 := by
      filter_upwards [h0] with ω h
      change {ω | ⊥ < τ n ω}.indicator (M (min (↑(0 : ℝ≥0)) (τ n ω)).untopA) ω = 0
      rw [min_eq_left (show (↑(0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω from bot_le),
        WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
      simp [h]
    have hnn : 0 ≤ᵐ[P] Z n t := by
      filter_upwards [hn] with ω h
      change 0 ≤ {ω | ⊥ < τ n ω}.indicator (M (min (↑t) (τ n ω)).untopA) ω
      rw [indicator_apply]
      split
      · exact h _
      · exact le_rfl
    have hi : (∫ ω, Z n t ω ∂P) = 0 := by
      rw [← integral_condExp (𝓕.le 0),
        integral_congr_ae (hmar.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ t)),
        integral_congr_ae hz0]
      simp
    exact (integral_eq_zero_iff_of_nonneg_ae hnn (hmar.integrable t)).mp hi
  filter_upwards [ae_all_iff.mpr hz,hτ.tendsto_top] with ω h ht
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have hn' : ⊥ < τ n ω := lt_of_le_of_lt bot_le hn
  have he := h n
  change {ω | ⊥ < τ n ω}.indicator (M (min (↑t) (τ n ω)).untopA) ω = 0 at he
  rwa [min_eq_left hn.le,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe,
    indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hn')] at he

theorem positive_drift_of_adjacent {X A : ℝ≥0 → Ω → ℝ} {b : ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (he : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω ∧ 0 ≤ A t ω ∧ X t ω = M t ω + b * A t ω)
    (hx : ∀ᵐ ω ∂P, ∃ t, 0 < X t ω) : 0 < b := by
  by_contra! hb
  have hle : ∀ᵐ ω ∂P, ∀ t, X t ω ≤ M t ω := by
    filter_upwards [he] with ω h t
    rw [(h t).2.2]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hb (h t).2.1)
  have hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ M t ω := by
    filter_upwards [he,hle] with ω h hh t
    exact (h t).1.trans (hh t)
  have hz : ∀ᵐ ω ∂P, ∀ q : ℚ, M (q : ℝ).toNNReal ω = 0 :=
    ae_all_iff.mpr fun _ => local_nonneg_zero hM h0 hn _
  obtain ⟨ω,h,hc',⟨t,ht⟩,hl,hz'⟩ := (he.and (hc.and (hx.and (hle.and hz)))).exists
  have hall : (fun r : ℝ => X r.toNNReal ω) = fun _ => 0 :=
    Continuous.ext_on Rat.denseRange_cast (hc'.comp continuous_real_toNNReal) continuous_const
      (by rintro _ ⟨q,rfl⟩; exact le_antisymm ((hl _).trans_eq (hz' q)) (h _).1)
  exact ht.ne' (by simpa only [Real.toNNReal_coe] using congrFun hall (t : ℝ))

omit [IsProbabilityMeasure P] in
theorem local_const_mul (hM : IsLocalMartingale M 𝓕 P) (hc : ∀ ω, Continuous (M · ω))
    (b : ℝ) : IsLocalMartingale (fun t ω => b * M t ω) 𝓕 P := by
  obtain ⟨τ,hτ,hm⟩ := hM
  refine ⟨τ,hτ,fun n => ?_⟩
  let Z := fun t => {ω | ⊥ < τ n ω}.indicator (M t)
  have he : (fun t => {ω | ⊥ < τ n ω}.indicator (fun ω => b * M t ω)) =
      fun t ω => b * Z t ω := by
    funext t ω
    simp only [Z,indicator_apply]
    split <;> simp
  rw [he]
  refine ⟨(hm n).1.smul b,fun ω => ?_⟩
  have hZ : Continuous (Z · ω) := by
    simp only [Z,indicator_apply]
    split
    · exact hc ω
    · exact continuous_const
  exact (continuous_const.mul (hZ.stoppedProcess (τ n))).isCadlag

open InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal in
theorem weight_of_adjacent_gap {μ : Measure Curve} {E : Set Curve} {σ ρ : ℝ}
    (hg : ∀ᵐ c ∂μ, c ∈ E ∧ Good c ∧ IsDrivenCurve (cf c) ∧ capLife (cf c) = ⊤)
    (hd : GapData μ E 0 σ ρ) : -2 < ρ := by
  obtain ⟨Ω,mΩ,P,hP,F,Y,B,hY,hmap,_,_,_,hc,h0,hM,_,hgap⟩ := hd
  let X := fun t ω => VE E 0 (Y ω) t - WE E (Y ω) t
  let A := fun t : ℝ≥0 => fun ω => ∫ u in (0 : ℝ)..t, (X u.toNNReal ω)⁻¹
  have hg' : ∀ᵐ ω ∂P, Y ω ∈ E ∧ Good (Y ω) ∧ IsDrivenCurve (cf (Y ω)) ∧
      capLife (cf (Y ω)) = ⊤ := ae_of_ae_map hY.aemeasurable (hmap.symm ▸ hg)
  suffices 0 < ρ + 2 by linarith
  refine positive_drift_of_adjacent (X := X) (A := A) (local_const_mul hM hc (-σ))
    (Eventually.of_forall fun ω => by simp [h0]) ?_ ?_ ?_
  · filter_upwards [hg'] with ω h
    exact (mark_fields_stageE h.1 h.2.1 h.2.2.1 h.2.2.2 (le_refl 0)).1.sub (continuous_WE _ _)
  · filter_upwards [hg',hgap] with ω h eqn t
    obtain ⟨_,_,hle,_⟩ := mark_fields_stageE h.1 h.2.1 h.2.2.1 h.2.2.2 (le_refl 0)
    refine ⟨sub_nonneg.mpr (hle t), intervalIntegral.integral_nonneg t.2
      (fun s _ => inv_nonneg.mpr (sub_nonneg.mpr (hle _))),?_⟩
    simp only [X,A,eqn t,zero_sub,neg_mul,div_eq_mul_inv,intervalIntegral.integral_const_mul]
  · filter_upwards [hg'] with ω h
    obtain ⟨_,_,hle,_,_,hnull⟩ := mark_fields_stageE h.1 h.2.1 h.2.2.1 h.2.2.2 (le_refl 0)
    by_contra! hneg
    have hsub : Icc (0 : ℝ) 1 ⊆ {s : ℝ | 0 ≤ s ∧ WE E (Y ω) s.toNNReal =
        VE E 0 (Y ω) s.toNNReal} := by
      intro s hs
      exact ⟨hs.1,(hle _).antisymm (sub_nonpos.mp (hneg _))⟩
    have := measure_mono_null hsub hnull
    simp [Real.volume_Icc] at this

end IGBlueprint.Lib.N1_1
