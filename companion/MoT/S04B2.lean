import MoT.S04B2H

/-!
# B2.

The measure `n_{v,c}` is defined by the maximum: `maxInt v c` is the law of the maximum `m`, density `(2c/v) e^{-2cm/v} dm`, and
`x ↦ m + hat v c b x` is the path, two independent copies of `m - R^{v,c}` on both sides of the time `0` of the maximum. A path modulo
translation is given by any chart; the chart in which it is seen from the first hit of `r` is `firstDown v c r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04B2

open MoT.Anc

/-- **B2 (a)**: `n(H ≥ r) = exp (-2cr/v)`. -/
theorem mass_ge {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (r : ℝ) :
    maxInt v c (Ici r) = ENNReal.ofReal (Real.exp (-(2 * c * r / v))) := by
  rw [maxInt_Ici hv hc]; congr 2; ring

/-- **B2 (b)**, for every real `r`: almost every excursion with `H ≥ r` has a first hit of `r`, and seen from it the path is `r - R^{v,c}`
before and `r + √v B - c t` after, independent; the total mass is `exp (-2cr/v)`. -/
theorem first_hit {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (r : ℝ) :
    (∀ᵐ q ∂(excM v c).restrict {q | r ≤ q.2}, Continuous (exc v c q) ∧ IsLeast {x | exc v c q x = r} (firstTime (exc v c q) r)) ∧
    HasLawOn ((excM v c).restrict {q | r ≤ q.2}) (fun q => toR fun x => exc v c q (firstTime (exc v c q) r + x))
      (ENNReal.ofReal (Real.exp (-(2 * c * r / v))) • twoSided.map fun b => toR (firstDown v c r b)) := by
  have h := ae_first_hit hv hc r
  have he : (fun q => toR fun x => exc v c q (firstTime (exc v c q) r + x)) =ᵐ[(excM v c).restrict {q | r ≤ q.2}] ch v c r :=
    h.mono fun q hq => hq.2.2.1
  exact ⟨h.mono fun q hq => ⟨hq.1, hq.2.1⟩, ⟨_, measurable_ch v c r, he⟩, by rw [Measure.map_congr he, map_ch hv hc]⟩

/-- **B2 (c)**: exchange of the two halves keeps the measure and reverses almost every path, `x ↦ -x`. Every clock which is an integral of the
value, as that of `eq:clockBES`, goes with it: the clock up to `x` becomes the clock after `-x`, and the lifetime is the same. -/
theorem reversal (v c : ℝ) :
    MeasurePreserving swapHalves (excM v c) (excM v c) ∧
    ∀ᵐ q ∂excM v c, (∀ x, exc v c (swapHalves q) x = exc v c q (-x)) ∧ ∀ φ : ℝ → ℝ≥0∞,
      (∀ x : ℝ, ∫⁻ y in Iic x, φ (exc v c (swapHalves q) y) = ∫⁻ y in Ici (-x), φ (exc v c q y)) ∧
      ∫⁻ y, φ (exc v c (swapHalves q) y) = ∫⁻ y, φ (exc v c q y) := by
  constructor
  · have h : MeasurePreserving (fun b : TwoSided => (b.1, b.2.2, b.2.1)) twoSided twoSided :=
      (MeasurePreserving.id MoT.wiener).prod Measure.measurePreserving_swap
    exact h.prod (MeasurePreserving.id (maxInt v c))
  · have h0 : ∀ᵐ w ∂MoT.wiener, (w : HalfPath) 0 = 0 := isWiener_wiener.eval_zero_ae_eq_zero
    have h1 : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 => MoT.wiener), cp v c b 0 = 0 := by
      have h2 : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 => MoT.wiener), ∀ i, (b i : HalfPath) 0 = 0 :=
        ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin 3 => MoT.wiener) i).quasiMeasurePreserving.ae h0
      filter_upwards [h2] with b hb
      show condPos v c b 0 = 0
      simp [condPos, hb]
    have h3 : ∀ᵐ b ∂twoSided, cp v c b.2.1 0 = 0 := (measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving.ae h1
    have h4 : ∀ᵐ b ∂twoSided, cp v c b.2.2 0 = 0 := (measurePreserving_snd.comp measurePreserving_snd).quasiMeasurePreserving.ae h1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h3.and h4)] with ⟨b, m⟩ ⟨h5, h6⟩
    have e : ∀ x, exc v c (swapHalves (b, m)) x = exc v c (b, m) (-x) := by
      intro x
      rw [exc_eq h5 h6, show exc v c (swapHalves (b, m)) = two m (cp v c b.2.1, cp v c b.2.2) from exc_eq (b := (b.1, b.2.2, b.2.1)) h6 h5]
      show m - cp v c b.2.1 x.toNNReal - cp v c b.2.2 (-x).toNNReal = m - cp v c b.2.2 (-x).toNNReal - cp v c b.2.1 (- -x).toNNReal
      rw [neg_neg]; ring
    refine ⟨e, fun φ => ⟨fun x => ?_, ?_⟩⟩
    · have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun y => φ (exc v c (b, m) y)) (Ici (-x))
      have hs : (fun y : ℝ => -y) ⁻¹' Ici (-x) = Iic x := by ext y; simp
      rw [← h, hs]
      simp only [e]
    · simp only [e]
      exact lintegral_neg_eq_self fun y => φ (exc v c (b, m) y)

/-- **B2 (d)**: adding `b` multiplies the measure by `exp (2cb/v)`; the path becomes `exc + b`. -/
theorem shift_level (v c b : ℝ) :
    (excM v c).map (fun q => (q.1, q.2 + b)) = ENNReal.ofReal (Real.exp (2 * c * b / v)) • excM v c ∧
      ∀ q x, exc v c (q.1, q.2 + b) x = exc v c q x + b := by
  refine ⟨?_, fun q x => by unfold exc; ring⟩
  have h := Measure.map_prod_map twoSided (maxInt v c) measurable_id (measurable_add_const b)
  rw [Measure.map_id, map_maxInt_add, Measure.prod_smul_right] at h
  exact h.symm

end MoT.S04B2
