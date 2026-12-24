import IGBlueprint.Lib.N78_MkvTxt
import IGBlueprint.Lib.N78_McoIdt
import IGBlueprint.Lib.N78_KmnVal
import IGBlueprint.Lib.N43_5FinInH
import IGBlueprint.Lib.N43_5FinAsm
import IGBlueprint.Lib.N43_5FinNea
import IGBlueprint.Lib.N30_2AmbientMean
import IGBlueprint.Lib.N26_2Hvalue

/-!
# Node 78.1, the Markov step: from a kernel to `LocalLines` and `WallValues`

`local_of_kernel`: a record `L` of the field of a word with a removed set `S (L h)`, a free kernel off it with a harmonic mean, and thin removed sets.
Then the mean is a function `g (L h)` for all tests (`LocalLines`), and `g` has the boundary values of the word off the set (`WallValues`, by 25.5).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mco

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

variable {q : ℝ} {w : Word} {Y : Type} [MeasurableSpace Y] {L : HField → Y} {S : Y → Set ℂ} {M : HField → HField}

theorem gff_word (q : ℝ) (w : Word) : GFF (w.field q) id (w.mean q) := N25_2.gff_gffLaw N4_1.hWin_adm' (N4_1.locInt_mean' q w)

/-- A distribution known from a measurable record is a measurable function of it. -/
theorem exists_factor {P : Measure HField} (hL : Measurable L) (hM : AEMeasurable M P)
    (hK : ∀ B : Set HField, MeasurableSet B → Known P (readSigma P L) (M ⁻¹' B)) :
    ∃ N : Y → HField, Measurable N ∧ ∀ᵐ h ∂P, M h = N (L h) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hK' : ∀ B : Set HField, MeasurableSet B → Known P (observed L) (M ⁻¹' B) := fun B hB => by
    obtain ⟨A, hA, hAe⟩ := hK B hB
    obtain ⟨-, C, hC, h⟩ := N42_1Fin.mem_readSigma.1 hA
    exact ⟨C, hC, by filter_upwards [hAe, h] with x a b using a.trans b⟩
  obtain ⟨M', hM', he⟩ := N30_2RecordedMean.exists_measurable_of_recorded (M := M) (G := observed L) (P := P) ⟨hM, hK'⟩
  obtain ⟨N, hN, hNe⟩ := hM'.exists_eq_measurable_comp
  exact ⟨N, hN, he.mono fun h hh => by rw [hh, hNe]; rfl⟩

/-- **Boundary values from oddness** on small half disks. -/
theorem wall_of_inherits {m g : ℂ → ℝ} {T : Set ℂ} {N : HField} (hm : N43_5Fin.Mean m) (hT : IsOpen (H \ T)) (hg : Harmonic (H \ T) g)
    (hr : Represents N (H \ T) g) (h : inheritsOn H (H \ T) (regular hWin m) N) (t : ℝ) (ht : (t : ℂ) ∉ closure T) :
    Tendsto (fun u => g u - m u) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ ht
  let f : ℂ → ℂ := fun z => t + ρ * z
  have hf : ∀ z ∈ halfDisk 1, f z ∈ H \ T := fun z ⟨hz, hz1⟩ => by
    refine ⟨?_, fun hT => hb ?_ (subset_closure hT)⟩
    · show 0 < ((t : ℂ) + ρ * z).im
      have : 0 < z.im := hz
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, zero_add]
      positivity
    · rw [mem_ball_zero_iff] at hz1
      rw [Metric.mem_ball, dist_eq_norm]
      show ‖(t : ℂ) + ρ * z - t‖ < ρ
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      nlinarith
  have hchart : bankChart H 1 f := by
    refine ⟨one_pos, by fun_prop, fun a _ b _ hab => ?_, fun z hz => (hf z hz).1, fun x _ K hK hKc => ?_⟩
    · have h1 : (ρ : ℂ) * a = ρ * b := add_left_cancel hab
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') h1
    · have h1 : ∀ᶠ y in 𝓝 (x : ℂ), f y ∉ K := by
        refine (by fun_prop : Continuous f).continuousAt.eventually (hKc.isClosed.isOpen_compl.mem_nhds fun hx => ?_)
        have h2 : 0 < (f x).im := hK hx
        simp [f] at h2
      exact h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨u, u1, u2, u3⟩ := h 1 f hchart hf (1 / 2) ⟨by norm_num, by norm_num⟩
  have h0 : u 0 = 0 := by
    have := u3 0 (Metric.mem_ball_self (by norm_num))
    rw [star_zero] at this
    linarith
  have hval : ∀ y ∈ H \ T, hvalue (N - regular hWin m) y = g y - m y := fun y hy => by
    have h1 : Harmonic (H \ T) m := fun y hy => hm.1 y hy.1
    have h2 : Represents (regular hWin m) (H \ T) m := fun φ _ => N25_2.regular_apply (N37_3Cy.locInt_harmH hm.1) φ
    rw [N27_3K1.hvalue_sub hT sdiff_subset hg h1 hr h2 hy]
  have hc : ContinuousAt u 0 := (u1 0 (Metric.mem_ball_self (by norm_num))).1.continuousAt
  have hinv : Tendsto (fun y : ℂ => (y - t) / ρ) (𝓝[H] (t : ℂ)) (𝓝[halfDisk (1 / 2)] 0) := by
    have h1 : Tendsto (fun y : ℂ => (y - t) / ρ) (𝓝 (t : ℂ)) (𝓝 0) := by
      have : ContinuousAt (fun y : ℂ => (y - t) / ρ) t := by fun_prop
      simpa using this.tendsto
    refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (h1.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))]
      with y hy hy2
    refine ⟨?_, hy2⟩
    show 0 < ((y - t) / (ρ : ℂ)).im
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos hy hρ
  have h2 := (hc.tendsto.mono_left nhdsWithin_le_nhds).comp hinv
  rw [h0] at h2
  refine h2.congr' ?_
  filter_upwards [hinv self_mem_nhdsWithin] with y hy
  have e : f ((y - t) / ρ) = y := by
    show (t : ℂ) + ρ * ((y - t) / ρ) = y
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), add_sub_cancel]
  show u ((y - t) / ρ) = _
  rw [u2 hy]
  show hvalue _ (f _) = _
  rw [hval _ (hf _ ⟨hy.1, Metric.ball_subset_ball (by norm_num) hy.2⟩), e]

/-- **A thin set with a free kernel is a local set**, in the words of the other group. -/
theorem local_of_kernel (hL : Measurable L) (hS : ∀ O : Set ℂ, IsOpen O → MeasurableSet {y | Disjoint (S y) O})
    (ho : ∀ y, IsOpen (H \ S y)) (hG : GreenGiven (w.field q) (readSigma (w.field q) L) id M (fun h => H \ S (L h)))
    (hH : ∀ᵐ h ∂w.field q, HarmonicDist (M h) (H \ S (L h))) (hth : ∀ᵐ h ∂w.field q, ThinIn (S (L h))) :
    ∃ g : Y → ℂ → ℝ, LocalLines (w.field q) id L S g ∧ ∀ᵐ h ∂w.field q, WallValues q w (S (L h)) (g (L h)) := by
  have hgff := gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  have hm := N43_5Fin.mean_word q w
  have k : N43_5Fin.Kern (w.field q) L S M := ⟨hL.aemeasurable, fun O hO _ => hS O hO, .of_forall fun h => ho _, hG, hH⟩
  obtain ⟨N, hN, hNe⟩ := exists_factor hL hG.1 hG.2.1
  obtain ⟨v, hv, hve⟩ := N78_Kmn.exists_value
  have hval : ∀ᵐ h ∂w.field q, Harmonic (H \ S (L h)) (fun z => v (N (L h), z)) ∧ Represents (N (L h)) (H \ S (L h)) fun z => v (N (L h), z) := by
    filter_upwards [hH, hNe] with h h1 h2
    exact hve _ _ (ho _) sdiff_subset (h2 ▸ h1)
  have mo : MeanOff (w.field q) q w (fun h => S (L h)) (fun h => N (L h)) fun h z => v (N (L h), z) := by
    refine ⟨hP, fun c r => hL (hS _ Metric.isOpen_ball), fun h => ho _, hN.comp hL,
      hv.comp (((hN.comp hL).comp measurable_fst).prodMk measurable_snd), hval.mono fun _ h => h.1, hval.mono fun _ h => h.2, fun φ hφ => ?_, hth⟩
    have h1 : (fun h => N (L h) φ) =ᵐ[w.field q] (w.field q)[fun h : HField => h φ | readSigma (w.field q) L] := by
      filter_upwards [k.condExp_apply hgff φ, hNe] with h a b
      rw [a, b]
    have h2 : eLpNorm (fun h => N (L h) φ) 2 (w.field q) ≤ eLpNorm (fun h : HField => h φ) 2 (w.field q) :=
      (eLpNorm_congr_ae h1).trans_le (eLpNorm_condExp_le_eLpNorm _ (by norm_num))
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := fun h => N (L h) φ) (μ := w.field q) (p := 2) (by norm_num)
    have h4 := eLpNorm_nnreal_pow_eq_lintegral (f := fun h : HField => h φ) (μ := w.field q) (p := 2) (by norm_num)
    simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h3 h4
    rw [← h3, ofReal_integral_eq_lintegral_ofReal hφ.integrable_sq (Eventually.of_forall fun T => sq_nonneg _)]
    refine (pow_le_pow_left' h2 2).trans (le_of_eq (h4.trans (lintegral_congr fun p => ?_)))
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  refine ⟨fun y z => v (N y, z), ⟨hval.mono fun _ h => h.1, L, hL, .rfl, ?_⟩, ?_⟩
  · have he : (fun h => regular hWin fun z => v (N (L h), z)) =ᵐ[w.field q] M := by
      refine N30_2AmbientMean.ae_eq_of_tests fun φ => ?_
      filter_upwards [mo.identity φ, mo.integrable, hNe] with h a b c
      rw [N25_2.regular_apply b, ← a, c]
    refine ⟨hG.1.congr he.symm, fun B hB => ⟨L ⁻¹' (N ⁻¹' B), ⟨_, hN hB, rfl⟩, ?_⟩, fun φ => ?_⟩
    · filter_upwards [he, hNe] with h a b
      show regular hWin (fun z => v (N (L h), z)) ∈ B ↔ N (L h) ∈ B
      rw [a, b]
    · refine (N42_1Fin.condExp_readSigma hL (N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).symm.trans ?_
      filter_upwards [hG.2.2 φ, he] with h a b
      show _ = charGaussian (regular hWin (fun z => v (N (L h), z)) φ) _
      rw [b]
      exact a
  · have hc : ∀ φ : Test hWin, ∫ h : HField, cis (h φ) ∂w.field q = charGaussian (∫ z, w.mean q z * φ z) (greenCov H φ φ) := fun φ => by
      have h1 := N42_1Fin.char_gff (N4_1.locInt_mean' q w) φ 1
      simp only [one_mul, one_pow] at h1
      exact h1
    have hodd := N43_5Fin.oddStep _ _ _ _ _ _ _ _ hm hgff (N43_5Fin.kern_triv hm hc) k
      (N30_2Ker.readSigma_mono (f := fun _ => ()) measurable_const (ae_of_all _ fun _ => rfl)) (ae_of_all _ fun h => ⟨empty_subset _, by
        rw [sdiff_empty]; show IsConnected halfᶜ; exact N15_3Acc.isConnected_compl_half⟩)
    filter_upwards [hodd, hval, hNe] with h a b c t ht
    rw [sdiff_empty, c] at a
    exact wall_of_inherits hm (ho _) b.1 b.2 a t ht

end IGBlueprint.Lib.N78_Mco
