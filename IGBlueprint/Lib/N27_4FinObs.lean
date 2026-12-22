import IGBlueprint.Lib.N27_4FinPiece
import IGBlueprint.Lib.N27_4FinMeas
import IGBlueprint.Lib.N27_4FinRecover

/-!
# Node 27.4: the reading of one family of caps

`obs_piece`: a reading whose field is measurable and which avoids the null sets of the local law is
measurable and has a law dominated by it, on a measurable subset of the same measure. `Spot`: the
conditions on one sample for a cap of given size at a given place; `null_spot` says that they are
measurable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE
open QuantumZipper (Hbar)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_dil_field {c : ℝ} (hc : 0 < c) :
    Measurable (pullAdd hWin (fun z : ℂ => (c : ℂ) * z) (fun _ => 0) : HField → HField) := by
  have e : (pullAdd hWin (fun z : ℂ => (c : ℂ) * z) (fun _ => 0) : HField → HField) =
      Sec7.Lemma725RefFull.dilField (inv_pos.2 hc) :=
    funext fun h => (N5_3Fin.dilField_pull hc (inv_pos.2 hc) h).symm
  rw [e]
  exact Sec7.Lemma725RefFull.measurable_dilField _

theorem obs_piece {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {c : ℝ} (hc : 0 < c) {X : Ω → Curve × HField}
    {obs : Ω → Curve × Fld (hCap 2)} {G : Set Ω} (hG : NullMeasurableSet G μ)
    (h2 : AEMeasurable (fun ω => (X ω).2) μ)
    (h3 : ∀ S : Set (Curve × Fld (hCap 2)), localReference k w S = 0 → ∀ᵐ ω ∂μ, ω ∈ G → capRead c (X ω) ∉ S)
    (h4 : ∀ᵐ ω ∂μ, ω ∈ G → obs ω = capRead c (X ω)) :
    ∃ B ⊆ G, MeasurableSet B ∧ B =ᵐ[μ] G ∧ AEMeasurable obs (μ.restrict B) ∧
      (μ.restrict B).map obs ≪ localReference k w := by
  obtain ⟨B, hBG, hB, hBe⟩ := hG.exists_measurable_subset_ae_eq
  obtain ⟨-, F, hF, hFe⟩ := recovers_reference hk hw
  have hres : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂μ, ω ∈ G → p ω) → ∀ᵐ ω ∂μ.restrict B, p ω := fun {p} hp =>
    (ae_restrict_iff' hB).2 (hp.mono fun ω h hω => h (hBG hω))
  let Y : Ω → Fld (hCap 2) := fun ω => (capRead c (X ω)).2
  have hY : AEMeasurable Y μ :=
    ((N2_3R.measurable_restrictField cap_le).comp (measurable_dil_field hc)).comp_aemeasurable h2
  have h5 : ∀ᵐ ω ∂μ.restrict B, obs ω = (F (Y ω), Y ω) := by
    filter_upwards [hres h4, hres (h3 _ (ae_iff.1 hFe))] with ω h6 h7
    rw [h6]
    exact Prod.ext (not_not.1 h7).symm rfl
  have h6 : AEMeasurable obs (μ.restrict B) :=
    (((hF.comp measurable_id).prodMk measurable_id).comp_aemeasurable hY.restrict).congr
      (h5.mono fun _ h => h.symm)
  refine ⟨B, hBG, hB, hBe, h6, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [Measure.map_apply_of_aemeasurable h6 hS]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hres h4, hres (h3 S h0)] with ω h7 h8
  show obs ω ∉ S
  rw [h7]
  exact h8

/-- **The conditions for a cap at a given place.** -/
structure Spot (V : Set ℂ) (S T : ℝ≥0) (c ε : ℝ) (p : ℂ) (Γ Δ : ℝ≥0 → ℂ) (s₀ t₀ : ℝ≥0) (W : ℂ → ℂ) :
    Prop where
  hs : s₀ < S
  ht : t₀ < T
  inΓ : ∀ s ∈ Icc 0 S, Γ s ∈ V
  inΔ : ∀ t ∈ Icc 0 T, Δ t ∈ V
  upΓ : ∀ s ∈ Ioc 0 S, Γ s ∈ {z : ℂ | 0 < z.im}
  upΔ : ∀ t ∈ Ioc 0 T, Δ t ∈ {z : ℂ | 0 < z.im}
  offΓ : ∀ s ≥ S, Γ s ∈ {z : ℂ | 2 * ε ≤ dist z p}
  offΔ : ∀ t ≥ T, Δ t ∈ {z : ℂ | 2 * ε ≤ dist z p}
  near : ∀ z ∈ QuantumZipper.H, ‖z‖ < 2 * c → W z ∈ Metric.closedBall p ε

/-- The points of the open half-disc approach the closed one. -/
theorem Spot.closed {V : Set ℂ} {S T : ℝ≥0} {c ε : ℝ} {p : ℂ} {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} {W : ℂ → ℂ}
    (h : Spot V S T c ε p Γ Δ s₀ t₀ W) (hc : 0 < c) (hW : ContinuousOn W Hbar) :
    ∀ z ∈ Hbar, ‖z‖ ≤ 2 * c → dist (W z) p ≤ ε := by
  intro z hz hn
  have hz0 : (0 : ℝ) ≤ z.im := hz
  let f : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z + ((t * c : ℝ) : ℂ) * Complex.I
  have him : ∀ t, (f t).im = (1 - t) * z.im + t * c := fun t => by simp [f]
  have hf0 : f 0 = z := by simp [f]
  have hfc : Continuous f := by unfold f; fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ QuantumZipper.H ∧ ‖f t‖ < 2 * c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
    constructor
    · show 0 < (f t).im
      rw [him]
      have := mul_nonneg (sub_nonneg.2 ht.2.le) hz0
      have := mul_pos ht.1 hc
      linarith
    · calc ‖f t‖ ≤ ‖((1 - t : ℝ) : ℂ) * z‖ + ‖((t * c : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = (1 - t) * ‖z‖ + t * c := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (by linarith [ht.2]), abs_of_pos (mul_pos ht.1 hc)]
        _ < 2 * c := by
          have h2 := mul_le_mul_of_nonneg_left hn (sub_nonneg.2 ht.2.le)
          have h3 := mul_pos ht.1 hc
          linarith
  have h2 : Tendsto f (𝓝[>] 0) (𝓝[Hbar] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h1.mono fun t ht => ?_⟩
    · have := (hfc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [hf0] at this
    · exact le_of_lt (show 0 < (f t).im from ht.1)
  have h3 : Tendsto (fun t => W (f t)) (𝓝[>] 0) (𝓝 (W z)) := (hW z hz).tendsto.comp h2
  exact Metric.isClosed_closedBall.mem_of_tendsto h3 (h1.mono fun t ht => h.near _ ht.1 ht.2)

theorem null_spot {V : Set ℂ} (hV : IsOpen V) {Γ Δ : Ω → ℝ≥0 → ℂ} {s₀ t₀ : Ω → ℝ≥0} {W : Ω → ℂ → ℂ}
    (mΓ : ∀ t, AEMeasurable (fun ω => Γ ω t) μ) (mΔ : ∀ t, AEMeasurable (fun ω => Δ ω t) μ)
    (cΓ : ∀ᵐ ω ∂μ, Continuous (Γ ω)) (cΔ : ∀ᵐ ω ∂μ, Continuous (Δ ω)) (ms : AEMeasurable s₀ μ)
    (mt : AEMeasurable t₀ μ) (mW : ∀ z ∈ QuantumZipper.H, AEMeasurable (fun ω => W ω z) μ)
    {G : Set Ω} (hG : NullMeasurableSet G μ)
    (cW : ∀ᵐ ω ∂μ, ω ∈ G → ContinuousOn (W ω) QuantumZipper.H) (S T : ℝ≥0) (c ε : ℝ) (p : ℂ) :
    NullMeasurableSet (G ∩ {ω | Spot V S T c ε p (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) (W ω)}) μ := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  let O : Set ℂ := {z | 0 < z.im ∧ ‖z‖ < 2 * c}
  have hO : IsOpen O := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_norm continuous_const)
  have hup : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hoff : IsClosed {z : ℂ | 2 * ε ≤ dist z p} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  let A : Set Ω := {ω | s₀ ω < S} ∩ ({ω | t₀ ω < T} ∩ ({ω | ∀ s ∈ Icc 0 S, Γ ω s ∈ V} ∩
    ({ω | ∀ s ∈ Icc 0 T, Δ ω s ∈ V} ∩ ({ω | ∀ s ∈ Ioc 0 S, Γ ω s ∈ {z : ℂ | 0 < z.im}} ∩
    ({ω | ∀ s ∈ Ioc 0 T, Δ ω s ∈ {z : ℂ | 0 < z.im}} ∩ ({ω | ∀ s ≥ S, Γ ω s ∈ {z : ℂ | 2 * ε ≤ dist z p}} ∩
    ({ω | ∀ s ≥ T, Δ ω s ∈ {z : ℂ | 2 * ε ≤ dist z p}} ∩
      ⋂ z ∈ O ∩ D, {ω | W ω z ∈ Metric.closedBall p ε})))))))
  have hA : NullMeasurableSet A μ := by
    refine (ms.nullMeasurableSet_preimage measurableSet_Iio).inter
      ((mt.nullMeasurableSet_preimage measurableSet_Iio).inter ((null_all mΓ cΓ hV _ _).inter
      ((null_all mΔ cΔ hV _ _).inter ((null_all_pos mΓ cΓ hup _).inter ((null_all_pos mΔ cΔ hup _).inter
      ((null_after mΓ cΓ hoff _).inter ((null_after mΔ cΔ hoff _).inter
        (.biInter (hD.mono inter_subset_right) fun z hz => ?_))))))))
    exact (mW z hz.1.1).nullMeasurableSet_preimage measurableSet_closedBall
  refine (hG.inter hA).congr ?_
  filter_upwards [cW] with ω h1
  refine propext ⟨fun ⟨hg, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ => ⟨hg, a1, a2, a3, a4, a5, a6, a7, a8,
    fun z hz hn => ?_⟩, fun ⟨hg, h⟩ => ⟨hg, h.hs, h.ht, h.inΓ, h.inΔ, h.upΓ, h.upΔ, h.offΓ, h.offΔ,
    mem_iInter₂.2 fun z hz => h.near z hz.1.1 hz.1.2⟩⟩
  have h2 : z ∈ closure (O ∩ D) := hDd.open_subset_closure_inter hO ⟨hz, hn⟩
  have h3 : ContinuousWithinAt (W ω) (O ∩ D) z :=
    ((h1 hg) z hz).mono fun y hy => hy.1.1
  exact Metric.isClosed_closedBall.closure_subset_iff.2
    (by rintro _ ⟨y, hy, rfl⟩; exact mem_iInter₂.1 a9 y hy) (h3.mem_closure_image h2)

end IGBlueprint.Lib.N27_4Fin
