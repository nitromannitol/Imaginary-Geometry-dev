import IGBlueprint.Lib.N8_2FinGerm2
import LQGMetric.Papers.CONF.S3D112M2
import MoT.S11TA
import MoT.Sk11Avg
import MoT.S11U
import MoT.S11S1A
import MoT.S11GB

/-!
# 11.T, part B: the random constant is absorbed by the height; the distance of the chord from its root after the time `T`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open scoped NNReal ENNReal Real Classical

namespace MoT.S11T

open Anc Sk11

/-! ## The random constant and the height -/

section Height

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}

theorem map_fst_height {N : ℝ} (hN : 0 < N) : (P.prod (heightLaw N)).map Prod.fst = P := by
  have := heightLaw_prob hN
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem map_snd_height [IsProbabilityMeasure P] {N : ℝ} (hN : 0 < N) : (P.prod (heightLaw N)).map Prod.snd = heightLaw N := by
  have := heightLaw_prob hN
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- An almost sure event of the sample is almost sure for the sample with its height. -/
theorem ae_height {N : ℝ} (hN : 0 < N) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂P.prod (heightLaw N), p q.1 := by
  have := heightLaw_prob hN
  exact Measure.quasiMeasurePreserving_fst.ae h

variable [IsProbabilityMeasure P]

/-- **11.U for a function of the data and the height**: a random constant `δ` added to the height costs `E min(1, |δ|/N)`. -/
theorem shift_tv {D : Ω → X} {δ : Ω → ℝ} (hD : AEMeasurable D P) (hδ : AEMeasurable δ P) {Φ : X × ℝ → Y} (hΦ : Measurable Φ)
    {N : ℝ} (hN : 0 < N) :
    tvDist ((P.prod (heightLaw N)).map fun q => Φ (D q.1, q.2 + δ q.1)) (((P.map D).prod (heightLaw N)).map Φ) ≤
      ∫⁻ ω, min 1 (ENNReal.ofReal (|δ ω| / N)) ∂P := by
  have := heightLaw_prob hN
  have hf := map_fst_height (P := P) hN
  have hs := map_snd_height (P := P) hN
  have hD' : AEMeasurable (fun q : Ω × ℝ => D q.1) (P.prod (heightLaw N)) :=
    hD.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hδ' : AEMeasurable (fun q : Ω × ℝ => δ q.1) (P.prod (heightLaw N)) :=
    hδ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hi0 : IndepFun (Prod.fst : Ω × ℝ → Ω) Prod.snd (P.prod (heightLaw N)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable, hf, hs]
    exact Measure.map_id
  have hi : IndepFun (fun q : Ω × ℝ => (D q.1, δ q.1)) Prod.snd (P.prod (heightLaw N)) :=
    hi0.comp₀ (φ := fun ω => (D ω, δ ω)) (ψ := id) measurable_fst.aemeasurable measurable_snd.aemeasurable
      (by rw [hf]; exact hD.prodMk hδ) aemeasurable_id
  have hiD : IndepFun (fun q : Ω × ℝ => D q.1) Prod.snd (P.prod (heightLaw N)) := hi.comp measurable_fst measurable_id
  have h1 := S11U.uniform_shift (P := P.prod (heightLaw N)) (Z := fun q => D q.1) (C := fun q => δ q.1) (U := Prod.snd) hN hD' hδ'
    ⟨measurable_snd.aemeasurable, hs⟩ hi
  have h2 : (P.prod (heightLaw N)).map (fun q => (D q.1, q.2)) = (P.map D).prod (heightLaw N) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hD' measurable_snd.aemeasurable).1 hiD, hs]
    congr 1
    conv_rhs => rw [← hf]
    exact (AEMeasurable.map_map_of_aemeasurable (by rwa [hf]) measurable_fst.aemeasurable).symm
  have h3 : ∫⁻ q, min 1 (ENNReal.ofReal (|δ q.1| / N)) ∂P.prod (heightLaw N) = ∫⁻ ω, min 1 (ENNReal.ofReal (|δ ω| / N)) ∂P := by
    have hm : AEMeasurable (fun ω => min 1 (ENNReal.ofReal (|δ ω| / N))) P :=
      aemeasurable_const.min ((continuous_abs.measurable.comp_aemeasurable hδ).div_const N).ennreal_ofReal
    conv_rhs => rw [← hf]
    exact (lintegral_map' (by rwa [hf]) measurable_fst.aemeasurable).symm
  rw [tvDist_comm, h3, h2] at h1
  refine le_trans ?_ h1
  have h4 : AEMeasurable (fun q : Ω × ℝ => (D q.1, q.2 + δ q.1)) (P.prod (heightLaw N)) :=
    hD'.prodMk (measurable_snd.aemeasurable.add hδ')
  rw [show (fun q : Ω × ℝ => Φ (D q.1, q.2 + δ q.1)) = Φ ∘ fun q => (D q.1, q.2 + δ q.1) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable h4]
  exact tvDist_map_le hΦ

/-- An event of small probability at each large fixed height has small probability at the random height. -/
theorem avg_set {μ : Measure X} [IsProbabilityMeasure μ] {A : Set (X × ℝ)} (hA : MeasurableSet A)
    (h : Tendsto (fun b => μ {x | (x, b) ∈ A}) atTop (𝓝 0)) :
    Tendsto (fun N : ℝ => (μ.prod (heightLaw N)) A) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h e he)
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0] with N h1 h2
  have := heightLaw_prob h2
  rw [Measure.prod_apply_symm hA]
  calc ∫⁻ b, μ ((fun x => (x, b)) ⁻¹' A) ∂heightLaw N ≤ ∫⁻ _, e ∂heightLaw N :=
        lintegral_mono_ae ((heightLaw_ge N).mono fun b hb => hN₀ b (h1.trans hb))
    _ = e := by simp

end Height

/-! ## The chord after its last visit -/

section After

variable {γ w : ℝ}

theorem ord (hγ : γ ∈ Ioo 0 2) : ordinary (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩

theorem left_ok (hw : γ ^ 2 / 2 < w) : -2 < w - 2 := by nlinarith [sq_nonneg γ]

/-- The last visit is a random variable. -/
theorem aem_lastVisit (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) :
    AEMeasurable lastVisit (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) := by
  have hword := Lib.N7_1.legal_adj (left_ok hw) (show (-2 : ℝ) < 0 by norm_num)
  have h1 := Lib.N7_2Fin.ae_facts (ord hγ) (Lib.N5_2.ready_of_legal hword)
  have h2 := S11S1.stage_facts hγ hw
  have h3 := measurable_fst.comp_aemeasurable (S07N4.aemeasurable_stage .left 1 (h1.mono fun a ha => ⟨ha.1.1, ha.1.2.1 _ _⟩))
  exact h3.congr (h2.mono fun a ha => (S11S1.lastVisit_eq ha.2.2).symm)

/-- The distance of the chord from its root after the last visit. -/
def away (a : Stage) : ℝ≥0∞ := ⨅ n : ℕ, ‖trace (lastVisit a + TopologicalSpace.denseSeq ℝ≥0 n, a)‖ₑ

theorem aem_away (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : AEMeasurable away (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) :=
  AEMeasurable.iInf fun _ => (measurable_trace.comp_aemeasurable
    (((aem_lastVisit hγ hw).add_const _).prodMk aemeasurable_id)).enorm

theorem away_le {a : Stage} (hc : Continuous a.η) {u : ℝ≥0} (hu : lastVisit a ≤ u) : away a ≤ ‖a.η u‖ₑ := by
  have hcl : IsClosed {v : ℝ≥0 | away a ≤ ‖a.η (lastVisit a + v)‖ₑ} :=
    isClosed_le continuous_const (hc.comp (continuous_const.add continuous_id)).enorm
  have hr : range (TopologicalSpace.denseSeq ℝ≥0) ⊆ {v : ℝ≥0 | away a ≤ ‖a.η (lastVisit a + v)‖ₑ} := by
    rintro _ ⟨n, rfl⟩
    refine (iInf_le (fun n : ℕ => ‖trace (lastVisit a + TopologicalSpace.denseSeq ℝ≥0 n, a)‖ₑ) n).trans_eq ?_
    simp only [trace, hc, ite_true]
  have h := hcl.closure_subset_iff.2 hr (TopologicalSpace.denseRange_denseSeq ℝ≥0 (u - lastVisit a))
  simpa only [mem_ofPred_eq, add_tsub_cancel_of_le hu] using h

theorem away_pos {a : Stage} (hc : Continuous a.η) (hi : Function.Injective a.η) (h0 : a.η 0 = 0)
    (hinf : Tendsto (pt ∘ a.η) atTop (𝓝 pole)) (hT : 0 < lastVisit a) : 0 < away a := by
  obtain ⟨d, hd, h⟩ := S11G.exists_away hc hi h0 hinf hT
  refine (ENNReal.ofReal_pos.2 hd).trans_le (le_iInf fun n => ?_)
  simp only [trace, hc, ite_true]
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h _ le_self_add)

/-- The slit and the whole chord in the zoom, when the chord stays at distance `m` and the scale is small. -/
theorem cut_small {a : Stage} (hc : Continuous a.η) {m ε δ : ℝ} (hm : 0 < m) (hε : 0 < ε) (h : ENNReal.ofReal m ≤ away a)
    (hs : ε < δ * m / (2 * π)) : S11G.cutError a (lastVisit a) ε < δ := by
  have hπ := Real.pi_pos
  refine (S11G.cutError_le hm hε fun u hu => ?_).trans_lt ?_
  · have h1 := h.trans (away_le hc hu)
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h1
  · rw [lt_div_iff₀ (by positivity)] at hs
    rw [div_div_eq_mul_div, div_lt_iff₀ hm]; linarith

end After

end MoT.S11T
