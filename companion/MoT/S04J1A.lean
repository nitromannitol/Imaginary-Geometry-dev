import MoT.S04L4C
import MoT.S04B2H
import MoT.S04L3C

/-!
# 4.B2f: the bead seen from the first hit of a level, with the lateral field (text 06-levels, lines 256 to 299)

The path alone is `S04B2.first_hit` (`S04B2.ae_first_hit`, `S04B2.map_ch`). The time of the first hit is a function of the path, the lateral field is
independent of the path and its law does not change under `z ↦ e^T z` (`S04L4.mp_dil`): a skew product.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04J1

open Anc S04B2

variable {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ}

/-- The time of the first hit of `r`, as a measurable function: minus the last visit of `q.2 - r` by the left half. -/
def hitT (v c r : ℝ) (q : TwoSided × ℝ) : ℝ := -(Lev.lastVisit (cp v c q.1.2.1) (q.2 - r) : ℝ)

theorem measurable_hitT (v c r : ℝ) : Measurable (hitT v c r) := by
  have h1 : Measurable fun q : TwoSided × ℝ => (cp v c q.1.2.1, q.2 - r) :=
    ((measurable_cp v c).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk (measurable_snd.sub_const r)
  exact (measurable_coe_nnreal_real.comp (S04L3.measurable_lv.comp h1)).neg

/-- Exchange of the coordinates: ((path, lateral field), maximum) to ((path, maximum), lateral field). -/
def sw (U : Window) (q : (TwoSided × Fld U) × ℝ) : (TwoSided × ℝ) × Fld U := ((q.1.1, q.2), q.1.2)

instance (v c : ℝ) : SFinite (excM v c) := by unfold excM; infer_instance

theorem mp_sw (U : Window) (G : ℂ → ℂ → ℝ) (v c r : ℝ) :
    MeasurePreserving (sw U) (((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2})
      (((excM v c).restrict {q | r ≤ q.2}).prod (gaussField U G)) := by
  have hm : Measurable (sw U) := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have h1 : MeasurePreserving (sw U) ((fieldSample U G).prod (maxInt v c)) ((excM v c).prod (gaussField U G)) := by
    refine ⟨hm, ?_⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hf1 : Measurable fun q : (TwoSided × Fld U) × ℝ => f (sw U q) := hf.comp hm
    have hf2 : Measurable fun p : TwoSided × ℝ => ∫⁻ y, f (p, y) ∂gaussField U G := hf.lintegral_prod_right'
    have hf3 : Measurable fun p : TwoSided × Fld U => ∫⁻ m, f ((p.1, m), p.2) ∂maxInt v c := hf1.lintegral_prod_right'
    rw [lintegral_map hf hm, lintegral_prod _ hf1.aemeasurable, lintegral_prod _ hf.aemeasurable, excM, lintegral_prod _ hf2.aemeasurable, fieldSample]
    refine (lintegral_prod _ hf3.aemeasurable).trans (lintegral_congr fun b => ?_)
    refine lintegral_lintegral_swap (f := fun (y : Fld U) (m : ℝ) => f ((b, m), y)) ?_
    exact (hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  have hs : MeasurableSet {q : TwoSided × ℝ | r ≤ q.2} := measurableSet_le measurable_const measurable_snd
  have h2 := h1.restrict_preimage (hs.prod (MeasurableSet.univ (α := Fld U)))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h2
  convert h2 using 2
  ext q; simp [sw]

/-- A map of the first coordinate, and the lateral field moved by a time read off the first coordinate: a skew product. -/
theorem mp_skew {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (hv : Lat U G v) {μ : Measure α} {ν : Measure β} [SFinite μ]
    {S : α → β} (hS : MeasurePreserving S μ ν) {τ : α → ℝ} (hτ : Measurable τ) :
    MeasurePreserving (fun q : α × Fld U => (S q.1, S04L4.dil U (τ q.1) q.2)) (μ.prod (gaussField U G)) (ν.prod (gaussField U G)) := by
  have h1 : Measurable fun q : α × Fld U => (τ q.1, q.2) := (hτ.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun q : α × Fld U => S04L4.dil U (τ q.1) q.2 := (S04L4.measurable_dil hv).comp h1
  have h3 : ∀ᵐ f ∂μ, (gaussField U G).map (S04L4.dil U (τ f)) = gaussField U G := ae_of_all _ fun f => (S04L4.mp_dil hv (τ f)).map_eq
  exact hS.skew_product (g := fun f => S04L4.dil U (τ f)) h2 h3

/-- Almost everywhere the bead seen from the first hit is the measurable version. -/
theorem ae_seen (U : Window) (G : ℂ → ℂ → ℝ) (hv0 : 0 < v) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    ∀ᵐ q ∂((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2},
      seenFrom (exc v c (q.1.1, q.2)) q.1.2 (firstTime (exc v c (q.1.1, q.2)) r) 0 =
        (ch v c r (q.1.1, q.2), S04L4.dil U (hitT v c r (q.1.1, q.2)) q.1.2) := by
  have h1 : ∀ᵐ q ∂(excM v c).restrict {q | r ≤ q.2}, toR (fun x => exc v c q (firstTime (exc v c q) r + x)) = ch v c r q ∧
      firstTime (exc v c q) r = hitT v c r q := (ae_first_hit hv0 hc r).mono fun q hq => ⟨hq.2.2.1, hq.2.2.2⟩
  have h2 : ∀ᵐ q ∂((excM v c).restrict {q | r ≤ q.2}).prod (gaussField U G),
      toR (fun x => exc v c q.1 (firstTime (exc v c q.1) r + x)) = ch v c r q.1 ∧ firstTime (exc v c q.1) r = hitT v c r q.1 :=
    Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [(mp_sw U G v c r).quasiMeasurePreserving.ae h2] with q hq
  obtain ⟨e1, e2⟩ := hq
  simp only [sw] at e1 e2
  unfold seenFrom
  simp only [sub_zero]
  rw [e1, e2]
  rfl

/-- The law of the target is a product. -/
theorem map_target (U : Window) (G : ℂ → ℂ → ℝ) (hv0 : 0 < v) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (twoSided.map fun b => toR (firstDown v c r b)).prod (gaussField U G) =
      (fieldSample U G).map fun p => (toR (firstDown v c r p.1), p.2) := by
  have hE : (fun b => toR (firstDown v c r b)) =ᵐ[twoSided] fun b => two r (fd v c b) :=
    (ae_twoSided hv0 hc).mono fun b hb => toR_firstDown r hb.1 hb.2.2.1
  have hE' : (fun p : TwoSided × Fld U => (toR (firstDown v c r p.1), p.2)) =ᵐ[fieldSample U G] fun p => (two r (fd v c p.1), p.2) := by
    have h : ∀ᵐ p ∂fieldSample U G, toR (firstDown v c r p.1) = two r (fd v c p.1) := S04L4.ae_sample (p := fun b => toR (firstDown v c r b) = two r (fd v c b)) hE
    exact h.mono fun p hp => Prod.ext hp rfl
  have hm : Measurable fun b => two r (fd v c b) := (S04B2.continuous_two r).measurable.comp (mp_fd v c).measurable
  have h := Measure.map_prod_map twoSided (gaussField U G) hm measurable_id
  rw [Measure.map_id] at h
  rw [Measure.map_congr hE, Measure.map_congr hE']
  exact h

/-- **4.B2f, the bead seen from the first hit of a level, with the lateral field** : under the excursion measure restricted to the
beads with maximum at least `r`, the path and the lateral field seen from the first hit of `r` have the law of the path `r - R^{v,c}` before and
`r + √v B - c t` after, with an independent lateral field; the total mass is `exp (-2cr/v)`. -/
theorem bead_first_hit {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Anc.Lat U G v) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    HasLawOn (((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2})
      (fun q => Anc.seenFrom (fun x => q.2 + hat v c q.1.1 x) q.1.2 (Anc.firstTime (fun x => q.2 + hat v c q.1.1 x) r) 0)
      (ENNReal.ofReal (Real.exp (-(2 * c * r / v))) •
        (fieldSample U G).map fun p => (Anc.toR (Anc.firstDown v c r p.1), p.2)) := by
  have hv0 := S04L4.pos_of_lat hv
  have hS : MeasurePreserving (ch v c r) ((excM v c).restrict {q | r ≤ q.2}) (((excM v c).restrict {q | r ≤ q.2}).map (ch v c r)) :=
    ⟨measurable_ch v c r, rfl⟩
  have hK := (mp_skew hv hS (measurable_hitT v c r)).comp (mp_sw U G v c r)
  have hE := ae_seen U G hv0 hc r
  refine ⟨hK.measurable.aemeasurable.congr (hE.mono fun q h => h.symm), ?_⟩
  refine (Measure.map_congr hE).trans (hK.map_eq.trans ?_)
  rw [map_ch hv0 hc, Measure.prod_smul_left, map_target U G hv0 hc]

end MoT.S04J1
