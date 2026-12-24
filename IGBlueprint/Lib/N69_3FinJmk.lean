import IGBlueprint.Lib.N69_3FinJcw
import IGBlueprint.Lib.N69_3FinPth
import IGBlueprint.Lib.N47_4FinTog
import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 69.3, `JunctStep`: the marks

**`exists_mk`**: the places of fixed real points of a copy are a measurable function of the record of the lower arrival.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (cpyN Reg gap_ne)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The places of the points `v n` of the copy `i`. -/
def mk (v : ℕ → ℝ) (i : ℕ) (a : Arrival) (n : ℕ) : ℝ := (value (toO a (cpyN a i) (realPt (v n)))).re

/-- The points above a real point. -/
def abv (y : ℝ) (n : ℕ) : N47_3Fin.HP := ⟨(y : ℂ) + (1 / ((n:ℝ) + 1) : ℝ) * Complex.I, by
  show 0 < ((y : ℂ) + (1 / ((n:ℝ) + 1) : ℝ) * Complex.I).im
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re]
  have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  simpa using this⟩

theorem abv_lim (y : ℝ) : Tendsto (fun n => pt (abv y n : ℂ)) atTop (𝓝 (realPt y)) := by
  refine (OnePoint.continuous_coe.tendsto _).comp ?_
  have h1 : Tendsto (fun n : ℕ => ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0:ℝ):ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (tendsto_const_nhds (x := (y:ℂ))).add (h1.mul_const Complex.I)
  rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
  exact h2

theorem toO_same {a a' : Arrival} (h : SameRecord.sameSetting a a') (i : ℕ) : toO a (cpyN a i) = toO a' (cpyN a' i) := by
  unfold toO
  rw [show cpyN a i = cpyN a' i by unfold N69_2Fin.cpyN; rw [SameRecord.index_eq h], show a.stem = a'.stem from SameRecord.stem_eq h, N69_2Fin.Rm_same h]

/-- **The marks as a function of the record.** -/
theorem exists_mk (hK : narrow K) (hu : u ∈ H) (i : ℕ) (v : ℕ → ℝ) : ∃ f : Curve × ℤ × ℝ → ℕ → ℝ, Measurable f ∧
    ∀ᵐ g ∂w.field K, g ∈ Reg K w u → f (low K w u g).record = mk v i (low K w u g) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  obtain ⟨h1, h2, κ, h⟩ := low_rdmL (w := w) hK hu i
  have hrec := h.given.1
  have hcode : AEMeasurable (fun g => code (low K w u g)) ((w.field K).restrict (Reg K w u)) := code_meas hb hrec (h2.mono fun g e => e.slit)
  obtain ⟨F, hF, hFe⟩ := exists_charts hu i
  have hto : Measurable (toOut u) := (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hu)).measurable
  have hm : AEMeasurable (fun g => mk v i (low K w u g)) ((w.field K).restrict (Reg K w u)) := by
    refine aemeasurable_pi_iff.2 fun n => ?_
    have h3 : AEMeasurable (fun g => toD u (low K w u g) (cpyN (low K w u g) i) (realPt (v n))) ((w.field K).restrict (Reg K w u)) := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun (m : ℕ) g => F (code (low K w u g)) (pt (abv (v n) m)))
        (fun m => (hF.meas _).comp_aemeasurable hcode) ?_
      filter_upwards [h2] with g e
      have h4 : ∀ m, F (code (low K w u g)) (pt (abv (v n) m)) = toD u (low K w u g) (cpyN (low K w u g) i) (pt (abv (v n) m)) := fun m => hFe _ e.slit ⟨_, (abv (v n) m).2, rfl⟩
      simp only [h4]
      have h5 := toD_cont (i := cpyN (low K w u g) i) hu e.slit (gap_ne e.slit.mid) (realPt (v n)) (N7_3Fin.realPt_mem _)
      exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨abv_lim _, Eventually.of_forall fun m => subset_closure ⟨_, (abv (v n) m).2, rfl⟩⟩)
    refine (N43_3Fin.measurable_re.comp_aemeasurable (hto.comp_aemeasurable h3)).congr ?_
    filter_upwards [h2] with g e
    show (value (toOut u (roundOut u (toO _ _ _)))).re = _
    rw [N47_4Fin.back_out hu (toO_maps e.slit (gap_ne e.slit.mid) (N7_3Fin.realPt_mem _))]; rfl
  obtain ⟨-, f, hf, hfe⟩ := N32_3Fin.recovers_std (N26_1Fin.stdAe_std _) hrec hm (D := univ) (ae_of_all _ fun _ => mem_univ _) fun g _ g' _ e => by
    funext n
    have h6 : SameRecord.sameSetting (low K w u g) (low K w u g') := ⟨rfl, rfl, rfl, e⟩
    show (value (toO _ _ _)).re = (value (toO _ _ _)).re
    rw [toO_same h6]
  exact ⟨f, hf, (ae_restrict_iff'₀ h1).1 hfe⟩

end IGBlueprint.Lib.N69_3Fin
