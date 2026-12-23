import IGBlueprint.Lib.N79_1FoePat
import IGBlueprint.Lib.N79_1FomHar
import IGBlueprint.Lib.N79_1FomCon
import IGBlueprint.Lib.N24_1FinFib
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N36_3CutMarkov
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N21_1DiskBracketAt
import IGBlueprint.Lib.N21_1DiskSewResidual
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1PairPrefixCongr

/-!
# Node 79.1, `MeanMoveStep` from `KernelStep`

`meanMoveStep_of`: the innovations of the two paths differ by the integral of the drift, the Poisson kernels agree; so the difference of the
radial sums tends to the pairing of the kernel with the drift, and `green_lim` reads this as the Green potential of the layer in the residual domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Foe

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fom N21_1Pair

theorem flow_congr {W W' V : Angle} {x : ℝ} {T : ℝ≥0} (h : ∀ t ≤ T, W t = W' t) (hf : Flow W V x T) : Flow W' V x T := by
  refine ⟨hf.1, fun t ht => ?_⟩
  have he : ∀ u ≤ t, V u - W u = V u - W' u := fun u hu => by rw [h u (hu.trans ht)]
  obtain ⟨h1, h2, h3⟩ := hf.2 t ht
  refine ⟨he t le_rfl ▸ h1, noCollisionTime_congr_on (X := fun s => V s - W s) he h2, ?_⟩
  rw [h3, cotInt_congr_on (X := fun s => V s - W s) (Y := fun s => V s - W' s) he]

/-- The three force points of a solution, and its innovation. -/
theorem word_flow {q w v α β : ℝ} {r : Radial} {B : Angle} (h : r.solves q 0 (forceWord w v α β) B) (hl : r.life = ⊤) (T : ℝ≥0) :
    Flow r.W (r.V 0) v T ∧ Flow r.W (r.V 1) w T ∧ Flow r.W (fun t => r.V 2 t + 2 * π) (v + 2 * π) T ∧
      ∀ t, r.innovation (forceWord w v α β) q 0 t =
        (r.W t - v + (α * (r.V 0 t - v) + 2 * (r.V 1 t - w) + β * (r.V 2 t - v)) / 2) / Real.sqrt q := by
  have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life := fun t => hl ▸ le_top
  have hin : ∀ (i : (forceWord w v α β).Idx) (t : ℝ≥0), r.gap (forceWord w v α β) i t ∈ Icc 0 (2 * π) := fun i t => by
    have h1 := (h.2 t (hle t)).1.2 (i.cast (N36_3.atCut_length r _ t).symm)
    rwa [N36_3.atCut_gap] at h1
  have g0 : r.gap (forceWord w v α β) (0 : Fin 3) = fun t => r.V 0 t - r.W t := funext fun t => by
    show r.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _
    simp
  have g1 : r.gap (forceWord w v α β) (1 : Fin 3) = fun t => r.V 1 t - r.W t := funext fun t => by
    show r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _
    simp
  have g2 : r.gap (forceWord w v α β) (2 : Fin 3) = fun t => r.V 2 t + 2 * π - r.W t := funext fun t => by
    show r.V 2 t + 2 * π * ((1 : ℤ) : ℝ) - r.W t = _
    simp
  have c0 := fun t => (h.2 t (hle t)).2.2.1 (0 : Fin 3)
  have c1 := fun t => (h.2 t (hle t)).2.2.1 (1 : Fin 3)
  have c2 := fun t => (h.2 t (hle t)).2.2.1 (2 : Fin 3)
  have i0 := hin (0 : Fin 3)
  have i1 := hin (1 : Fin 3)
  have i2 := hin (2 : Fin 3)
  rw [g0] at c0 i0
  rw [g1] at c1 i1
  rw [g2] at c2 i2
  have d0 : ∀ t, r.V 0 t = v + cotInt (fun t => r.V 0 t - r.W t) t := fun t => (c0 t).2
  have d1 : ∀ t, r.V 1 t = w + cotInt (fun t => r.V 1 t - r.W t) t := fun t => (c1 t).2
  have d2 : ∀ t, r.V 2 t = v + cotInt (fun t => r.V 2 t + 2 * π - r.W t) t := fun t => (c2 t).2
  refine ⟨⟨h.1.2.1 0, fun t _ => ⟨i0 t, (c0 t).1, d0 t⟩⟩, ⟨h.1.2.1 1, fun t _ => ⟨i1 t, (c1 t).1, d1 t⟩⟩,
    ⟨(h.1.2.1 2).add continuous_const, fun t _ => ⟨i2 t, (c2 t).1, ?_⟩⟩, fun t => ?_⟩
  · show r.V 2 t + 2 * π = v + 2 * π + _
    linarith [d2 t]
  · have hs : (∑ i, (forceWord w v α β).ρ i * cotInt (r.gap (forceWord w v α β) i) t) =
        α * cotInt (r.gap (forceWord w v α β) (0 : Fin 3)) t + 2 * cotInt (r.gap (forceWord w v α β) (1 : Fin 3)) t +
          β * cotInt (r.gap (forceWord w v α β) (2 : Fin 3)) t :=
      Fin.sum_univ_three (fun i : Fin 3 => (forceWord w v α β).ρ i * cotInt (r.gap (forceWord w v α β) i) t)
    unfold Radial.innovation
    rw [hs, g0, g1, g2]
    have e0 : cotInt (fun t => r.V 0 t - r.W t) t = r.V 0 t - v := by linarith [d0 t]
    have e1 : cotInt (fun t => r.V 1 t - r.W t) t = r.V 1 t - w := by linarith [d1 t]
    have e2 : cotInt (fun t => r.V 2 t + 2 * π - r.W t) t = r.V 2 t - v := by linarith [d2 t]
    rw [e0, e1, e2, zero_mul, sub_zero]
    rfl

theorem flow_cot {W V : Angle} {w : ℝ} {T t : ℝ≥0} (hc : Continuous W) (f : Flow W V w T) (ht : t ≤ T) :
    IntervalIntegrable (fun u : ℝ => Real.cot ((V u.toNNReal - W u.toNNReal) / 2)) volume 0 t :=
  GapContraction.intervalIntegrable_cot (X := fun s => V s - W s) (f.1.sub hc) (f.2 t ht).2.1

theorem flow_cotInt {W V : Angle} {w : ℝ} {T t : ℝ≥0} (f : Flow W V w T) (ht : t ≤ T) :
    ∫ u in (0 : ℝ)..t, Real.cot ((V u.toNNReal - W u.toNNReal) / 2) = V t - w := by
  have h := (f.2 t ht).2.2
  have h2 : cotInt (fun s => V s - W s) t = V t - w := by linarith
  exact h2

/-- The integral of the drift, read from the two force points. -/
theorem drift_integral {q w w' : ℝ} {W V V' : Angle} {T t : ℝ≥0} (hc : Continuous W) (f : Flow W V w T) (f' : Flow W V' w' T) (ht : t ≤ T) :
    ∫ u in (0 : ℝ)..t, drift q W V V' u = ((V t - w) - (V' t - w')) / Real.sqrt q := by
  unfold drift
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (flow_cot hc f ht) (flow_cot hc f' ht), flow_cotInt f ht, flow_cotInt f' ht]

theorem innovation_alg (x v w w' α β a b b' c s : ℝ) :
    (x - v + (α * (a - v) + 2 * (b - w) + β * (c - v)) / 2) / s - (x - v + (α * (a - v) + 2 * (b' - w') + β * (c - v)) / 2) / s =
      ((b - w) - (b' - w')) / s := by
  rw [← sub_div]
  congr 1
  ring

/-- The innovations differ by the integral of the drift. -/
theorem innovation_sub {q w w' v α β : ℝ} {r r' : Radial} {B B' : Angle} (h : r.solves q 0 (forceWord w v α β) B) (hl : r.life = ⊤)
    (h' : r'.solves q 0 (forceWord w' v α β) B') (hl' : r'.life = ⊤) {T : ℝ≥0} (hW : ∀ t ≤ T, r.W t = r'.W t) {t : ℝ≥0} (ht : t ≤ T) :
    r.innovation (forceWord w v α β) q 0 t - r'.innovation (forceWord w' v α β) q 0 t = ∫ u in (0 : ℝ)..t, drift q r.W (r.V 1) (r'.V 1) u := by
  obtain ⟨f0, f1, f2, fi⟩ := word_flow h hl T
  obtain ⟨f0', f1', f2', fi'⟩ := word_flow h' hl' T
  have hW' : ∀ t ≤ T, r'.W t = r.W t := fun t ht => (hW t ht).symm
  have hc : Continuous r.W := h.1.1
  have e0 : r.V 0 t = r'.V 0 t := flow_uniq hc f0 (flow_congr hW' f0') t ht
  have e2 : r.V 2 t = r'.V 2 t := add_right_cancel (flow_uniq hc f2 (flow_congr hW' f2') t ht)
  have e3 := drift_integral (q := q) hc f1 (flow_congr hW' f1') ht
  rw [e3, fi t, fi' t, hW' t ht, ← e0, ← e2]
  exact innovation_alg _ _ _ _ _ _ _ _ _ _ _

/-- The difference of the radial sums is the sum against the difference of the innovations. -/
theorem radSum_sub {q : ℝ} {a a' : CircleWord} {r r' : Radial} {T : ℝ≥0} (hW : ∀ t ≤ T, r.W t = r'.W t) (χ : DiskTest) (n : ℕ) :
    N21_1Parts.radSum q 0 a (fun _ => T) χ n r - N21_1Parts.radSum q 0 a' (fun _ => T) χ n r' =
      ∑ i ∈ Finset.range ((n + 1) ^ 2), ((∫ u in (((i - 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹)..((i : ℝ) * ((n : ℝ) + 1)⁻¹), against (r.poisson u.toNNReal) χ) / ((n : ℝ) + 1)⁻¹) *
        ((r.innovation a q 0 (min T (((i + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) - r'.innovation a' q 0 (min T (((i + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal)) -
          (r.innovation a q 0 (min T ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) - r'.innovation a' q 0 (min T ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal))) := by
  unfold N21_1Parts.radSum
  rw [N21_1Sealed.predictableSum_const, N21_1Sealed.predictableSum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hδ : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  rcases le_total T ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal with hi | hi
  · have hi' : T ≤ (((i + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal := hi.trans (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hδ))
    rw [min_eq_left hi, min_eq_left hi']
    ring
  · have e : ∫ u in (((i - 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹)..((i : ℝ) * ((n : ℝ) + 1)⁻¹), against (r'.poisson u.toNNReal) χ =
        ∫ u in (((i - 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹)..((i : ℝ) * ((n : ℝ) + 1)⁻¹), against (r.poisson u.toNNReal) χ := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le i 1) hδ)] at hu
      have h1 : u.toNNReal ≤ T := (Real.toNNReal_mono hu.2).trans hi
      show against (r'.poisson u.toNNReal) χ = against (r.poisson u.toNNReal) χ
      rw [radial_poisson_congr_driver (r := r) (r' := r') fun s hs => hW s (le_trans hs h1)]
    rw [e]
    ring

theorem harmonic_against_sub (q C w w' v α β : ℝ) (χ : DiskTest) :
    against ((forceWord w v α β).harmonic q C) χ - against ((forceWord w' v α β).harmonic q C) χ = against (markDiff q w w') χ := by
  have hi : ∀ x, Integrable fun z => (forceWord x v α β).harmonic q C z * χ z := fun x => by
    refine N25_2.integrable_mul_test (W := dWin) ?_ χ
    have h := N21_1.harmonic_harmonic (forceWord x v α β) q C
    rw [← points_diskWin] at h
    exact N25_2.continuousOn_of_harmonic h
  unfold against
  rw [← integral_sub (hi w) (hi w')]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * χ z - _ * χ z = _
  rw [← sub_mul, harmonic_sub]

/-- **The difference of the means of the field, from the Poisson kernel near the mark.** -/
theorem meanMoveStep_of (hK : KernelStep) : MeanMoveStep := by
  intro q C α β hq hα hβ w w' v ε T hw hw' hε φ hφ J hJ N N' hN hN' χ hχ
  have ho := forceWord_ordered (α := α) (β := β) ⟨hw.1.le, hw.2.le⟩
  have ho' := forceWord_ordered (α := α) (β := β) ⟨hw'.1.le, hw'.2.le⟩
  have j1 : ∀ {P : Radial → Prop}, (∀ᵐ r ∂radial q 0 (forceWord w v α β), P r) → ∀ᵐ z ∂J, P z.1 := fun {P} hp => by
    rw [← hJ.fst] at hp; exact ae_of_ae_map measurable_fst.aemeasurable hp
  have j2 : ∀ {P : Radial → Prop}, (∀ᵐ r ∂radial q 0 (forceWord w' v α β), P r) → ∀ᵐ z ∂J, P z.2 := fun {P} hp =>
    ae_of_ae_map measurable_snd.aemeasurable (hJ.snd.ae_le hp)
  obtain ⟨n₁, hn₁, h1⟩ := hN χ id strictMono_id
  obtain ⟨n₂, hn₂, h2⟩ := hN' χ n₁ hn₁
  filter_upwards [j1 h1, j2 h2, j1 (ae_force hq hα hβ hw), j2 (ae_force hq hα hβ hw'),
    j1 (N24_1Fin.ae_solves (μ := 0) hq.1 ho (forceWord_live hα hβ)), j2 (N24_1Fin.ae_solves (μ := 0) hq.1 ho' (forceWord_live hα hβ)),
    j1 (ae_radial_tested_green (μ := 0) hq.1 ho), hJ.same] with z a1 a2 l1 l2 s1 s2 hg hs hoff
  obtain ⟨hc, h0, B, hB⟩ := s1
  obtain ⟨hc', h0', B', hB'⟩ := s2
  have h0 : z.1.W 0 = v := h0
  have hW := hs hoff
  have hT : ∀ t : ℝ≥0, (t : ℝ≥0∞) < z.1.life := fun t => l1.1 ▸ ENNReal.coe_lt_top
  have f1 := (word_flow hB l1.1 T).2.1
  have f1' := flow_congr (fun t ht => (hW t ht).symm) (word_flow hB' l2.1 T).2.1
  have hO := (radial_residual_open l1.2 (hT T)).1
  have hθ : ∀ u ∈ Ioc 0 (T : ℝ), Tendsto (fun n => against (z.1.poisson u.toNNReal) (φ n)) atTop (𝓝 (drift q z.1.W (z.1.V 1) (z.2.V 1) u)) := fun u hu =>
    kernel_lim hK hφ hc (h0.symm ▸ hw) (h0.symm ▸ hw') hε (fun t _ => l1.2.2 t (hT t)) hoff f1 f1' (Real.toNNReal_le_iff_le_coe.2 hu.2)
  obtain ⟨hθ2, hlim⟩ := green_lim hφ hc hO (hg T (hT T)) hθ hχ
  have hp := poisson_memLp hc χ (hg T (hT T) χ χ).1
  have h3 := (sum_drift hp hθ2 (E := fun t => z.1.innovation (forceWord w v α β) q 0 t - z.2.innovation (forceWord w' v α β) q 0 t)
    fun t ht => innovation_sub hB l1.1 hB' l2.1 hW ht).comp (hn₁.comp hn₂).tendsto_atTop
  have h4 := (a1.comp hn₂.tendsto_atTop).sub a2
  have h5 := tendsto_nhds_unique (h4.congr fun k => radSum_sub hW χ (n₁ (n₂ k))) h3
  have h6 := harmonic_against_sub q C w w' v α β χ
  have e : against (markDiff q w w') χ - ∫ u in (0 : ℝ)..T, against (z.1.poisson u.toNNReal) χ * drift q z.1.W (z.1.V 1) (z.2.V 1) u = N z.1 χ - N' z.2 χ := by
    rw [← h5, ← h6]
    ring
  rw [← e]
  exact hlim

end IGBlueprint.Lib.N79_1Foe
