import MoT.S09B2BM
import MoT.S05M4

/-!
# Piece 9b2b: convergence to the wedge (`12-inward.tex` lines 44 to 86)

The other piece of this prefix, 9g2, is `S09B2B.beads_good` in `S09B2BG`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc Anc6 Sk09

variable {γ : ℝ}

theorem measurable_cis' : Measurable cis := by unfold cis; fun_prop

/-- The character of a test of the field `h - c` in its area-one chart, a Borel function of `h`. -/
def chr (γ c : ℝ) (φ : Test hWin) (h : HField) : ℂ := cis (uc γ (shift h c) φ)

theorem measurable_chr (γ c : ℝ) (φ : Test hWin) : Measurable (chr γ c φ) :=
  measurable_cis'.comp ((Lib.N25_2.measurable_eval φ).comp ((measurable_uc γ).comp (Sk04.measurable_shift c)))

/-- **9b2b.** -/
theorem to_wedge : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) {Ω : Type} {𝒪 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → Fld quantumStrip} (C : CutFuture γ (wedgeDrift γ w) 𝒪 P H) (φ : Test hWin),
    Tendsto (fun b : ℝ => ∫ ω, cis (unitChart γ .area (ofStrip γ (shift (H ω) (-b))) φ) ∂P) atTop
      (𝓝 (∫ k, cis (k φ) ∂unitWedge γ w .area)) := by
  intro γ w hγ hw Ω 𝒪 mΩ P H C φ
  refine tendsto_of_seq_tendsto fun b₀ hb₀ => tendsto_of_subseq_tendsto fun ms hms => ?_
  set b : ℕ → ℝ := fun j => b₀ (ms j) with hbdef
  obtain ⟨μ, pμ, f, k, ns, lf, lk, hgood, hclose⟩ := coupling hγ hw C (b := b) (hb₀.comp hms)
  refine ⟨ns, ?_⟩
  have mk : AEMeasurable (fun ω => ofStrip γ (H ω)) P := (measurable_chg γ Sk08.conf_log).comp_aemeasurable C.meas
  -- the chart on the side of `H`
  have hgrow : ∀ᵐ ω ∂P, GrowK γ (ofStrip γ (H ω)) := by
    have h1 : ∀ᵐ h ∂(μ.map (k 0)), GrowK γ h := (ae_map_iff (lk 0).1.aemeasurable (measurableSet_growK γ)).2 (hgood.mono fun p h => (h 0).2)
    rw [(lk 0).2] at h1
    exact ae_of_ae_map mk h1
  have e1 : ∀ i, ∫ ω, cis (unitChart γ .area (ofStrip γ (shift (H ω) (-b (ns i)))) φ) ∂P = ∫ p, chr γ (-b (ns i)) φ (k (ns i) p) ∂μ := fun i => by
    have h1 : ∀ᵐ ω ∂P, cis (unitChart γ .area (ofStrip γ (shift (H ω) (-b (ns i)))) φ) = chr γ (-b (ns i)) φ (ofStrip γ (H ω)) := by
      filter_upwards [hgrow, C.area, C.sect, C.left] with ω h1 h2 h3 h4
      obtain ⟨g1, g2⟩ := goodK h2 h3 h4
      obtain ⟨x, hx⟩ := exists_root g1 h1 g2 (-b (ns i))
      have h5 : ofStrip γ (shift (H ω) (-b (ns i))) = shift (ofStrip γ (H ω)) (-b (ns i)) := S03S2.chg_add γ Sk08.conf_log (H ω) continuousOn_const
      unfold chr
      rw [h5, uc_eq hx]
    have mc := measurable_chr γ (-b (ns i)) φ
    rw [integral_congr_ae h1, ← integral_map mk mc.aestronglyMeasurable, ← (lk (ns i)).2, integral_map (lk (ns i)).1.aemeasurable mc.aestronglyMeasurable]
  -- the limit
  have e2 : ∫ h, cis (h φ) ∂unitWedge γ w .area = ∫ p, cis (unitChart γ .area (f p) φ) ∂μ := by
    have m1 := (S05M4.thick_gauge hγ w .area hw).1
    have mc : Measurable fun h : HField => cis (h φ) := measurable_cis'.comp (Lib.N25_2.measurable_eval φ)
    unfold unitWedge
    rw [integral_map m1 mc.aestronglyMeasurable]
    have m2 : AEStronglyMeasurable (fun h : HField => cis (unitChart γ .area h φ)) (thickField γ w) := (mc.comp_aemeasurable m1).aestronglyMeasurable
    have m3 := m2
    rw [← lf.2] at m3
    rw [← lf.2, integral_map lf.1 m3]
  show Tendsto (fun i => ∫ ω, cis (unitChart γ .area (ofStrip γ (shift (H ω) (-b (ns i)))) φ) ∂P) atTop _
  simp only [e1]
  rw [e2]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun i => ((measurable_chr γ _ φ).comp (lk (ns i)).1).aestronglyMeasurable) (integrable_const _)
    (fun i => ae_of_all _ fun p => (Complex.norm_exp_ofReal_mul_I _).le) ?_
  filter_upwards [hgood, hclose] with p h1 ⟨D, B, w', N⟩
  have h2 := N.test_lim hγ φ
  have hc : Continuous cis := by unfold cis; fun_prop
  refine ((hc.tendsto _).comp h2).congr' ?_
  filter_upwards [N.eventually_uc (k := fun i => k (ns i) p) (b := fun i => b (ns i)) hγ (fun i => (h1 (ns i)).1) fun i => (h1 (ns i)).2] with i hi
  show cis (unitChart γ .area (shift (k (ns i) p) (-b (ns i))) φ) = chr γ (-b (ns i)) φ (k (ns i) p)
  unfold chr
  rw [hi]

end MoT.S09B2B
