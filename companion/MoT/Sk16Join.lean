import MoT.Sk16U
import MoT.Sk16K
import MoT.GENK
import MoT.S12NJ
import MoT.S16C6
import MoT.S16C6B

/-!
# Join of Section 16: all numbered statements and DMS 1.5 from the pieces

Used: 16.C1 (`Sk16C1`, from 9.1), 16.C3a, 16.C3b, 16.C3c, 16.C4, 16.C5a, 16.C6a, 16.C6b, 16.C7, 16.J1, 16.Ra, 16.Rb;
from other sections: `GEN.ae_cone_area` (4.S1), `GEN.coneCut_eq` (8.S1), 15.O3 (`s15_O3`); proved: 5.M7, 12.R4, 15.O1, 13.C0.
16.C2, 16.C2l, 16.C2c are used by 16.C3a only (`Sk16Cut`), 16.C5b by 16.C7 only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk16

variable {γ W : ℝ}

/-- An almost sure fact on the ray holds almost surely for the slit cone. -/
theorem ae_slit {p : Curve → Prop} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (h : ∀ᵐ c ∂outLaw γ W, p c) : ∀ᵐ q ∂coneSlit γ W, p (q.2 0) := by
  have := outLaw_prob hγ hW
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ c ∂outLaw γ W, c ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
  have : IsProbabilityMeasure (oneCurve (outLaw γ W)) := by unfold oneCurve; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (S15O1.ae_oneCurve hNm.compl h1)] with q hq
  by_contra h'
  exact hq (hN h')

/-- Lemma 16.1 for the outward ray. -/
theorem ae_good (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∀ᵐ q ∂coneSlit γ W, SlitGood γ q := by
  filter_upwards [MoT.GEN.coneCut_eq hγ hW, MoT.S16C3A.shores hγ hW, MoT.S16C3B.clock hγ hW, MoT.S16C4.incidences hγ hW] with q h0 h1 h2 h3
  exact ⟨h0.1, fun d hd => ⟨(h1 d hd).1, (h1 d hd).2, (h2 d hd).clock, (h2 d hd).pinch, (h3 d hd).lift, (h3 d hd).contacts⟩⟩

theorem j16_1 : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (μ : Measure Curve)
    (hμ : μ = (wpTrace (γ ^ 2) (W - 2) 0).map invertedReverse ∨ μ = wpTrace (γ ^ 2) (W - 2) 0),
    let P := (coneField γ W).prod (oneCurve μ)
    HasLawOn P (coneCut γ) (wedge γ W) ∧
    ∀ᵐ q ∂P, (∃ d, IsSlitCut γ q d) ∧ ∀ d, IsSlitCut γ q d → SlitMatches γ (q.2 0) d := by
  intro γ W hγ hW μ hμ
  have e : μ = outLaw γ W := by
    rcases hμ with rfl | rfl
    · exact outLaw_reverse hγ hW
    · rfl
  subst e
  exact ⟨n16_C1 hγ hW, ae_good hγ hW⟩

theorem ae_removable (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∀ᵐ q ∂coneSlit γ W, LocRem {0}ᶜ (q.2 0).finiteTrace :=
  ae_slit hγ hW ((S12R4.ray_removable (k := γ ^ 2) ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩ (ρ := W - 2)
    (by linarith)).mono fun _ h => h.2)

theorem j16_2 : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    HasLawOn (coneSlit γ W) (coneCut γ) (wedge γ W) ∧
    Recovers (coneSlit γ W) (coneCut γ) (DSphere.mk γ) ∧
    ∀ᵐ q ∂coneSlit γ W, (∃ d, IsSlitCut γ q d) ∧ ∀ d, IsSlitCut γ q d →
      ∃ (ℓ : ℝ → ℝ≥0∞) (p₀ : ℝ≥0∞ → Sph),
        StrictMonoOn ℓ unitInterval ∧ ContinuousOn ℓ unitInterval ∧ ℓ 0 = 0 ∧ ℓ 1 = ⊤ ∧
        (∀ s m x, (d.out m).isSome → 0 < x → ℓ ((d.piece m).u s x) = bankPos γ d.out s m x) ∧
        (∀ u ∈ unitInterval, p₀ (ℓ u) = (q.2 0).run u) ∧
        ConeRealization γ d.out p₀ (fun m => (d.piece m).F) ∧
        ∀ p G, ConeRealization γ d.out p G →
          ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p (ℓ u) = atInfinity (mulChart a) ((q.2 0).run u)) ∧
            ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half := by
  intro γ W hγ hW
  obtain ⟨E, hE, hi⟩ := MoT.S16C6.determines hγ hW
  refine ⟨n16_C1 hγ hW, MoT.S16C6.borel_map hγ hW hE hi, ?_⟩
  filter_upwards [MoT.GEN.coneCut_eq hγ hW, MoT.S16C3A.shores hγ hW, MoT.S16C3B.clock hγ hW, MoT.S16C4.incidences hγ hW, ae_removable hγ hW] with q h0 h1 h2 h3 h4
  exact ⟨h0.1, fun d hd => realization hd (h3 d hd) (h1 d hd).1 (h2 d hd) h4⟩

theorem j16_quotient : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d →
      (∀ U, IsComp ((q.2 0).trace)ᶜ U → ∃! m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
      (∀ ε > 0, {m | (d.out m).isSome ∧ ε < sDiam (d.piece m).U}.Finite) ∧
      (∀ L, IsLogLift (q.2 0) L → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, L t' = L t + n * (2 * π * Complex.I) →
        ∀ j ≤ n, ∃ v ∈ Ioo (0 : ℝ) 1, L v = L t + j * (2 * π * Complex.I)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, (q.2 0).run t = (q.2 0).run t' ↔
        Relation.EqvGen (fun x y => (x, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩ closure (pinchPairs d)) t t' := by
  intro γ W hγ hW
  filter_upwards [MoT.S16C4.incidences hγ hW] with q h d hd
  exact ⟨(h d hd).comps, fun ε hε => sample_small hd (h d hd) hε, (h d hd).chain, fun t ht t' ht' => fibres (h d hd) ht ht'⟩

theorem j16_kernel : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve)
    (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)))),
    let F := fun q : Dec ⊤ 1 => (DSphere.mk γ q, coneCut γ q)
    HasLawOn P (fun ω => F (h ω, c ω)) ((coneSlit γ W).map F) ∧
    ∀ᵐ ω ∂P, (∃ d, IsSlitCut γ (h ω, c ω) d) ∧ ∀ d, IsSlitCut γ (h ω, c ω) d → SlitMatches γ (c ω 0) d := by
  intro γ W hγ hW Ω _ P _ h c hh hc
  refine kernel_of γ W hγ hW (ae_good hγ hW) ?_ P h c hh hc
  filter_upwards [MoT.GEN.coneCut_eq hγ hW, MoT.S16C4.incidences hγ hW] with q h0 h3
  obtain ⟨d, hd⟩ := h0.1
  exact (h3 d hd).once

theorem j16_weyl : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ q ∂coneSlit γ W, ∀ u : ℂ → ℝ, ContinuousOn u {0}ᶜ → LocallyIntegrable u volume →
      (∃ d', IsSlitCut γ (q.1 + regular ⊤ u, q.2) d') ∧
      ∀ d d', IsSlitCut γ q d → IsSlitCut γ (q.1 + regular ⊤ u, q.2) d' → ∀ s,
        shoreLen γ d' s = (shoreLen γ d s).withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * u (value ((q.2 0).run t)))) := fun _ _ hγ hW => MoT.S16C3B.weyl hγ hW

theorem j16_field : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ q ∂coneSlit γ W,
      QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane q.1))
        (planeArea γ q.1) ∧
      planeArea γ q.1 (q.2 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) q.1 ∧
      ∀ h' : PlaneField, NegSobolev (1 / 8) h' →
        restrictField (win ((q.2 0).finiteTrace)ᶜ) h' = restrictField (win ((q.2 0).finiteTrace)ᶜ) q.1 → h' = q.1 := by
  intro γ W hγ hW
  have := outLaw_prob hγ hW
  have : IsProbabilityMeasure (oneCurve (outLaw γ W)) := by unfold oneCurve; infer_instance
  have h1 : ∀ᵐ q ∂coneSlit γ W, NegSobolev (1 / 8) q.1 ∧ AreaReadings γ (restrictField deletedPlane q.1) := by
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun h => NegSobolev (1 / 8) h ∧ AreaReadings γ (restrictField deletedPlane h)) ?_
    filter_upwards [(s15_O3 hγ hW).1, MoT.GEN.ae_cone_area hγ hW] with h a b using ⟨a, b.1⟩
  filter_upwards [h1, MoT.S12N.ray_no_area hγ hW, S15O1.coneSlit_field γ W hγ hW] with q a b c
  exact ⟨a.2.limit, b, a.1, c a.1⟩

theorem j16_extension : ∀ {S U V : Region} (hS : IsCompact S) (hl : LocallyConnectedSpace S) (hU : IsComp Sᶜ U)
    (hV : V = half ∨ V = disc) {f : SphereMap} (hf : IsUniformization f V U),
    ∃ g : SphereMap, EqOn g f V ∧ ContinuousOn g (closure V) := by
  intro S U V hS hl hU hV f hf
  exact S05M7.extension hS hl hU hV hf

end MoT.Sk16
