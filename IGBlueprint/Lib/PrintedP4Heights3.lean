import IGBlueprint.Lib.PrintedP4NoiseVar
import IGBlueprint.Lib.PrintedP4LineBanked
import IGBlueprint.Lib.PrintedP4LineReal
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N40_1Fin
import IGBlueprint.Lib.N43_3FinRsmLin
import IGBlueprint.Lib.N43_4FinSlt
import IGBlueprint.Lib.N66_1FinRRay

/-!
# The three facts about the field and the given lines

The interior lines have their heights at all times, the boundary lines at all times of the piece drawn, and the mean
has the boundary data of the field on the real line away from the pieces.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE
open scoped Classical NNReal ENNReal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin
  IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin LQGMetric
open IGBlueprint.Lib.N29_8Fin (odd_of odd_lim)
open IGBlueprint.Lib.N29_8Fib (shift_chart)

namespace IGBlueprint.PrintedIV

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} {b : Steps}
  {h : Ω → HField}

/-- An interior line has the flow line heights at all its times. -/
theorem ae_ray_banked (hk : flowing k) (hb : b.valid) (hlaw : HasLawOn P h b.law) {q : ℕ} (z : Fin q → ℂ)
    (θ : Fin q → ℝ) (γ : Fin q → Ω → Ray)
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) :
    ∀ᵐ ω ∂P, ∀ i, ∀ r ∈ (Passage.ray hWin (z i) (γ i ω) k (θ i)).I,
      Banked k (h ω) (Passage.ray hWin (z i) (γ i ω) k (θ i)) r := by
  have e : (Background.proper hWin b.mean).law = b.law := ite_eq_right half_greenian.2.1
  have hf : SameField (.proper hWin b.mean) k P z θ h (fun ω i => γ i ω) :=
    ⟨hk, half_fits hb, inferInstance, ⟨hlaw.1, by rw [e]; exact hlaw.2⟩, hγ⟩
  filter_upwards [IGBlueprint.Lib.N66_1Fin.ray_seat hf] with ω hω i r hr
  exact ((hω i).2 r hr).self_of_nhds.1

private theorem capTime_param (t : ℝ≥0) : (((t : ℝ) / (1 + t)) / (1 - (t : ℝ) / (1 + t))).toNNReal = t := by
  have h : (0 : ℝ) < 1 + t := by positivity
  have e : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by
    rw [one_sub_div h.ne']
    field_simp
    ring
  rw [e, Real.toNNReal_coe]

private theorem capTime_mono {u v : ℝ} (huv : u ≤ v) (hv : v < 1) :
    (u / (1 - u)).toNNReal ≤ (v / (1 - v)).toNNReal := by
  refine Real.toNNReal_le_toNNReal ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Near a parameter at which the completed line is at a point drawn before `s`, it stays on the part drawn up
to `s`. -/
theorem trace_near {η : ℝ≥0 → ℂ} {ζ s : ℝ≥0∞} (hr : N5_2.Regular η ζ) (hi : InjOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ})
    (hs : s ≤ ζ) {r : ℝ} (hr0 : r ∈ Ioo (0 : ℝ) 1)
    (hp : value ((completedTrace η ζ).run r) ∈ η '' {t : ℝ≥0 | (t : ℝ≥0∞) < s}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u - r| < δ →
      value ((completedTrace η ζ).run u) ∈ η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} := by
  obtain ⟨t0, ht0, he0⟩ := hp
  obtain ⟨t2, h02, h2s⟩ : ∃ t2 : ℝ≥0, t0 < t2 ∧ (t2 : ℝ≥0∞) < s := by
    obtain ⟨w, h1, h2⟩ := exists_between (show (t0 : ℝ≥0∞) < s from ht0)
    lift w to ℝ≥0 using h2.ne_top
    exact ⟨w, ENNReal.coe_lt_coe.1 h1, h2⟩
  obtain ⟨φ, φm, φs, φr⟩ := N5_2Fin.exists_clock (N5_2.continuousOn_ctFun hr)
  rw [← N5_2.completedTrace_eq] at φr
  have hval : ∀ v : unitInterval, (v : ℝ) < 1 → ((((v : ℝ) / (1 - v)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ →
      value ((completedTrace η ζ).run (φ v)) = η ((v : ℝ) / (1 - v)).toNNReal := fun v hv hc => by
    rw [φr]
    unfold N5_2.ctFun
    rw [ite_eq_left hv, min_eq_right hc, ENNReal.toNNReal_coe]
    rfl
  have h1t : (0 : ℝ) < 1 + t2 := by positivity
  let v2 : unitInterval := ⟨(t2 : ℝ) / (1 + t2), ⟨by positivity, (div_le_one h1t).2 (by linarith [t2.coe_nonneg])⟩⟩
  have hv2 : (v2 : ℝ) < 1 := (div_lt_one h1t).2 (by linarith)
  have hcap2 : ((v2 : ℝ) / (1 - v2)).toNNReal = t2 := capTime_param t2
  have hφ1 : φ 1 = 1 := by
    obtain ⟨a, ha⟩ := φs 1
    exact le_antisymm (φ 1).2.2 (ha.symm.le.trans (φm (show a ≤ 1 from a.2.2)))
  have hrv : r < (φ v2 : ℝ) := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨w, hw, hw2⟩ : ∃ w : unitInterval, (φ w : ℝ) = r ∧ v2 ≤ w := by
      rcases hcon.eq_or_lt with heq | hlt
      · exact ⟨v2, heq, le_rfl⟩
      · obtain ⟨w, hw⟩ := φs ⟨r, hr0.1.le, hr0.2.le⟩
        have hw' : (φ w : ℝ) = r := congrArg Subtype.val hw
        refine ⟨w, hw', le_of_not_gt fun h => ?_⟩
        have : (φ w : ℝ) ≤ φ v2 := φm h.le
        linarith
    have hw1 : (w : ℝ) < 1 := by
      refine lt_of_le_of_ne w.2.2 fun h => ?_
      have : w = 1 := Subtype.ext h
      rw [this, hφ1] at hw
      exact hr0.2.ne hw.symm
    set m : ℝ≥0∞ := min ζ (((w : ℝ) / (1 - w)).toNNReal : ℝ≥0∞) with hm
    have hmt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have hrun : value ((completedTrace η ζ).run r) = η m.toNNReal := by
      rw [← hw, φr]
      unfold N5_2.ctFun
      rw [ite_eq_left hw1]
      rfl
    have h2m : (t2 : ℝ≥0∞) ≤ m := by
      refine le_min (h2s.le.trans hs) (ENNReal.coe_le_coe.2 ?_)
      rw [← hcap2]
      exact capTime_mono hw2 hw1
    have h2n : t2 ≤ m.toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hmt]
      exact h2m
    have heq : m.toNNReal = t0 := by
      refine hi ?_ ?_ (hrun.symm.trans he0.symm)
      · show ((m.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ
        rw [ENNReal.coe_toNNReal hmt]
        exact min_le_left _ _
      · exact (show (t0 : ℝ≥0∞) < s from ht0).le.trans hs
    rw [heq] at h2n
    exact (h02.trans_le h2n).false
  refine ⟨min r ((φ v2 : ℝ) - r), lt_min hr0.1 (sub_pos.2 hrv), fun u hu => ?_⟩
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  have hu0 : 0 ≤ u := by linarith [min_le_left r ((φ v2 : ℝ) - r)]
  have huv : u < φ v2 := by linarith [min_le_right r ((φ v2 : ℝ) - r)]
  obtain ⟨v, hv⟩ := φs ⟨u, hu0, huv.le.trans (φ v2).2.2⟩
  have hv' : (φ v : ℝ) = u := congrArg Subtype.val hv
  have hvv : v < v2 := by
    refine lt_of_not_ge fun h => ?_
    have : (φ v2 : ℝ) ≤ φ v := φm h
    linarith
  have hv1 : (v : ℝ) < 1 := (show (v : ℝ) < v2 from hvv).trans hv2
  have hcv : ((v : ℝ) / (1 - v)).toNNReal ≤ t2 := hcap2 ▸ capTime_mono (show (v : ℝ) ≤ v2 from hvv.le) hv2
  have hcs : ((((v : ℝ) / (1 - v)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ s := (ENNReal.coe_le_coe.2 hcv).trans h2s.le
  refine ⟨_, hcs, ?_⟩
  rw [← hv', hval v hv1 (hcs.trans hs)]

/-- **A boundary line.** At every point of its completed line drawn before a time `s` of the line, the field has
the flow line heights, and the completed line stays near there on the part drawn up to `s`. -/
theorem ae_line_clause (hk : flowing k) (hb : b.valid) (hlaw : HasLawOn P h b.law) {x θ : ℝ}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hF : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0∞, s ≤ ζ ω → ∀ r ∈ Ioo (0 : ℝ) 1,
      (boundaryPassage k θ (completedTrace (η ω) (ζ ω))).pos r ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < s} →
      Banked k (h ω) (boundaryPassage k θ (completedTrace (η ω) (ζ ω))) r ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u - r| < δ →
        (boundaryPassage k θ (completedTrace (η ω) (ζ ω))).pos u ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} := by
  have hord : (b.word k x θ).ordered := IGBlueprint.Lib.N5_2.word_ordered b k x θ
  obtain ⟨h', Xs, -, -, -, -, hlawX, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  by_cases hw : (b.word k x θ).ready
  · have := prob_law hk hb
    have a1 : ∀ᵐ g ∂b.law, ∀ r ∈ Ioo (0 : ℝ) 1,
        Banked k g (boundaryPassage k θ (b.line k x θ g)) r := by
      filter_upwards [line_banked_everywhere k hk b hb x θ hw, line_banked_real k hk b hb x θ hw] with g g1 g2 r hr
      by_cases hH : (boundaryPassage k θ (b.line k x θ g)).pos r ∈ H
      · exact g1 r hr hH
      · exact g2 r hr hH
    rw [← hlaw.2] at a1
    have a2 := IGBlueprint.Lib.N40_1Fin.ae_reg hk hw
    rw [← hlawX.2] at a2
    obtain ⟨h3, hT3, -, hP⟩ := IGBlueprint.Lib.N5_2Fin.flow_path hk.1 hF
      (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
    filter_upwards [ae_of_ae_map hlaw.1 a1, ae_of_ae_map hlawX.1 a2, hae,
      IGBlueprint.Lib.N6_3Fin.ae_graph hk.1 hord hP, IGBlueprint.Lib.N5_2.ae_continuousOn hF,
      IGBlueprint.Lib.N5_2.ae_transient hk.1 hord hF] with ω h1 h2 ⟨_, _, hlife, hη, _⟩ h4 h5 h6 s hs r hr hp
    have hX : completedTrace (η ω) (ζ ω) = b.line k x θ (h ω) := by
      show _ = (graphPath k (b.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h ω))).map
        (translate x)
      have e : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h ω) = h3 ω :=
        IGBlueprint.Lib.N27_4Fin.translate_eq (hT3 ω)
      rw [e, h4, IGBlueprint.Lib.N6_3Fin.map_translate_back]
    have hinj : InjOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} := by
      intro t ht u hu htu
      have hXr := h2.1
      refine hXr.inj (show (t : ℝ≥0∞) ≤ (Xs ω).life from hlife.symm ▸ ht)
        (show (u : ℝ≥0∞) ≤ (Xs ω).life from hlife.symm ▸ hu) ?_
      rw [hη t ht, hη u hu, htu]
    refine ⟨?_, trace_near ⟨h5, h6⟩ hinj hs hr hp⟩
    rw [hX]
    exact h1 r hr
  · filter_upwards [hae] with ω ⟨_, _, hlife, _, β, hpath⟩ s hs r _ hp
    exfalso
    have h0 : (Xs ω).life = 0 := by
      by_contra hne
      have ht : (((0 : ℝ≥0) : ℝ≥0∞)) < (Xs ω).life := by
        rw [ENNReal.coe_zero]; exact pos_iff_ne_zero.2 hne
      obtain ⟨hw0, hl, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn, -⟩ := id hpath
      refine hw ⟨hord, ?_⟩
      have h2 := hn 0 ht
      simp only [hw0, hl, hr] at h2
      exact h2
    obtain ⟨t, ht, -⟩ := hp
    have : s = 0 := le_antisymm (hs.trans_eq (hlife.symm.trans h0)) bot_le
    rw [this] at ht
    exact ENNReal.not_lt_zero ht

end

/-- **The real line.** Away from the closed sets, the mean has the boundary data of the field. -/
theorem ae_real_free {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Steps} {h : Ω → HField}
    (hGm : G ≤ mΩ) (hb : b.valid) (hlaw : HasLawOn P h b.law)
    {M : Ω → HField} {V : Ω → Set ℂ} (hVo : ∀ ω, IsOpen (V ω) ∧ V ω ⊆ H)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (V ω)) (hmean : GreenGiven P G h M V) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, y ∉ b.changes → (∃ ρ : ℝ, 0 < ρ ∧ H ∩ ball (y : ℂ) ρ ⊆ V ω) →
      Tendsto (hvalue (M ω)) (𝓝[V ω] (y : ℂ)) (𝓝 (b.value y)) := by
  set m := b.mean with hm
  have hmh : Harmonic H m := (IGBlueprint.Lib.N25_6Fin.mean_spec hb).1
  have hmloc := IGBlueprint.Lib.N43_3Fin.mean_loc hb
  set h' : Ω → HField := hlaw.1.mk h with hh'
  have hh'm : Measurable h' := hlaw.1.measurable_mk
  have hhh : h =ᵐ[P] h' := hlaw.1.ae_eq_mk
  have hmap : P.map h' = b.law := (Measure.map_congr hhh).symm.trans hlaw.2
  have hG0 : GFF P h' m := by
    refine IGBlueprint.Lib.N26_1Fin.gff_of_char IGBlueprint.Lib.N7_1F.hWin_adm hmloc hh'm fun φ => ?_
    have h0 := IGBlueprint.Lib.N43_3Fin.Rsm.gff hb
    have h1 := IGBlueprint.Lib.N26_1Fin.gff_green IGBlueprint.Lib.N7_1F.hWin_adm hmloc h0
    have := h0.1
    have hc : Continuous fun x : ℝ => cis x := by unfold cis; fun_prop
    have hcm : Measurable fun g : HField => cis (g φ) := hc.measurable.comp (LQGMetric.measurable_distOn_apply φ)
    rw [← integral_map (φ := h') (f := fun g : HField => cis (g φ)) hh'm.aemeasurable
      hcm.aestronglyMeasurable, hmap]
    have h2 := integral_congr_ae (h1.2.2 φ)
    rw [integral_condExp bot_le] at h2
    refine h2.trans ?_
    rw [integral_const, probReal_univ, one_smul, IGBlueprint.Lib.N25_2.regular_apply hmloc]
  have hcenter : GreenGiven P ⊥ (fun ω => h' ω - regular hWin m) (fun _ => 0) (points ∘ fun _ => hWin) := by
    have h1 : GFF P (fun ω => h' ω - regular hWin m) (fun _ => 0) := by
      refine ⟨hG0.1, IGBlueprint.Lib.N25_2.measurable_fld_iff.2 fun ψ =>
        ((LQGMetric.measurable_distOn_apply ψ).comp hG0.2.1).sub measurable_const, ?_⟩
      have h2 : (fun (φ : HTest) (ω : Ω) => (h' ω - regular hWin m) φ - ∫ z, (0 : ℝ) * φ z) =
          fun (φ : HTest) (ω : Ω) => h' ω φ - ∫ z, m z * φ z := by
        funext φ ω
        simp only [zero_mul, integral_zero, sub_zero]
        show h' ω φ - regular hWin _ φ = _
        rw [IGBlueprint.Lib.N25_2.regular_apply hmloc]
      rw [h2]; exact hG0.2.2
    have h3 := IGBlueprint.Lib.N26_1Fin.gff_green IGBlueprint.Lib.N7_1F.hWin_adm
      (locallyIntegrableOn_const (0 : ℝ)) h1
    rw [IGBlueprint.Lib.N25_2.regular_zero] at h3
    exact h3
  let B : Ω → Window := fun ω => ⟨V ω, (hVo ω).1⟩
  have hnoise : GreenGiven P G (fun ω => h' ω - M ω) (fun _ => 0) (points ∘ B) := by
    refine ⟨aemeasurable_const, fun A hA => ?_, fun φ => ?_⟩
    · exact ⟨_, (@measurable_const _ Ω _ G _) hA, ae_of_all _ fun _ => Iff.rfl⟩
    have hMk : AEStronglyMeasurable[G] (fun ω => M ω φ) P :=
      aesm_of_knownAll fun A hA => hmean.2.1 _ ((LQGMetric.measurable_distOn_apply φ) hA)
    have hMa : AEMeasurable (fun ω => M ω φ) P :=
      (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hmean.1
    have hha : AEMeasurable (fun ω => h ω φ) P :=
      (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hlaw.1
    have hc : Continuous fun x : ℝ => cis (-x) := by unfold cis; fun_prop
    have hf : AEStronglyMeasurable[G] (fun ω => cis (-(M ω φ))) P := hc.comp_aestronglyMeasurable hMk
    have hg : Integrable (fun ω => cis (h ω φ)) P := integrable_cis (P := P) hha.aestronglyMeasurable
    have hfg : (fun ω => cis ((h' ω - M ω) φ)) =ᵐ[P]
        (fun ω => cis (-(M ω φ))) * (fun ω => cis (h ω φ)) := by
      filter_upwards [hhh] with ω hω
      rw [← hω]
      simp only [Pi.mul_apply, cis, ← Complex.exp_add, sub_apply]
      congr 1
      push_cast
      ring
    have hfgi : Integrable ((fun ω => cis (-(M ω φ))) * (fun ω => cis (h ω φ))) P := by
      refine (integrable_cis (P := P) (X := fun ω => h ω φ - M ω φ) (hha.sub hMa).aestronglyMeasurable).congr
        (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply, cis, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hbil : P[(fun ω => cis (-(M ω φ))) * (fun ω => cis (h ω φ)) | G] =ᵐ[P]
        (fun ω => cis (-(M ω φ))) * P[fun ω => cis (h ω φ) | G] :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hf hfgi hg
    refine (condExp_congr_ae hfg).trans (hbil.trans ?_)
    filter_upwards [hmean.2.2 φ] with ω h2
    rw [Pi.mul_apply, h2]
    show cis (-(M ω φ)) * charGaussian (M ω φ) (greenCov (V ω) φ φ) = charGaussian 0 (greenCov (V ω) φ φ)
    simp only [charGaussian, cis, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hle : ∀ ω, ∀ v ∈ points (B ω), v ∈ H := fun ω v hv => (hVo ω).2 hv
  have hd : ∀ᵐ ω ∂P, HarmonicDist ((h' ω - regular hWin m) - (h' ω - M ω)) (points (B ω)) ∧
      ∀ v ∈ points (B ω), hvalue ((h' ω - regular hWin m) - (h' ω - M ω)) v = hvalue (M ω) v - m v := by
    filter_upwards [hharm] with ω hx
    have hv0 := IGBlueprint.Lib.N30_2Fin.HD.value (U := hWin) (B ω).isOpen (hle ω) hx
    have h1 : (h' ω - regular hWin m) - (h' ω - M ω) = M ω - regular hWin m := by abel
    have h2 : Harmonic (points (B ω)) m := fun z hz => hmh z (hle ω z hz)
    have h3 : Represents (regular hWin m) (points (B ω)) m := fun ψ _ =>
      IGBlueprint.Lib.N25_2.regular_apply hmloc ψ
    rw [h1]
    refine ⟨⟨fun z => hvalue (M ω) z - m z, fun z hz => (hv0.1 z hz).sub (h2 z hz), fun ψ hψ => ?_⟩,
      fun v hv => IGBlueprint.Lib.N27_3K1.hvalue_sub (U := hWin) (B ω).isOpen (hle ω) hv0.1 h2 hv0.2 h3 hv⟩
    show M ω ψ - regular hWin m ψ = _
    rw [hv0.2 ψ hψ, h3 ψ hψ, ← integral_sub]
    · exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; ring)
    · exact IGBlueprint.Lib.N26_1Fin.integrable_mul_test ψ fun z hz => (hv0.1 z (hψ hz)).1.continuousAt
    · exact IGBlueprint.Lib.N26_1Fin.integrable_mul_test ψ fun z hz => (h2 z (hψ hz)).1.continuousAt
  have hodd : ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → ∀ᵐ ω ∂P,
      MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B ω)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((h' ω - regular hWin m) - (h' ω - M ω)) ∘
        fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := fun q hq =>
    odd_of (G₁ := ⊥) (G := G) (P := P) (D₁ := fun ω => h' ω - regular hWin m) (D := fun ω => h' ω - M ω)
      (A := fun _ => hWin) (B := B) (f := fun _ w => ((q.1 : ℝ) : ℂ) + w) (r := (q.2 : ℝ))
      ⟨bot_le, hGm, ae_of_all _ fun ω => ⟨hle ω, le_rfl⟩, hcenter, hnoise, hd.mono fun ω hω => hω.1,
        ⟨aemeasurable_const, fun A hA => ⟨(fun _ => fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) ⁻¹' A,
          @measurable_const _ _ _ ⊥ _ A hA, ae_of_all _ fun x => Iff.rfl⟩⟩,
        ae_of_all _ fun _ => shift_chart _ hq⟩
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) →
      MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B ω)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((h' ω - regular hWin m) - (h' ω - M ω)) ∘
        fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q.2 : ℝ)
    · filter_upwards [hodd q hq] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hq
  filter_upwards [hall, hd] with ω h1 h2 u hu ⟨ρ, hρ, hsub⟩
  obtain ⟨x₀, hx₀⟩ := exists_rat_btwn (show u < u + ρ / 4 by linarith)
  obtain ⟨r, hr⟩ := exists_rat_btwn (show ρ / 4 < ρ / 2 by linarith)
  have hr0 : 0 < (r : ℝ) := by linarith [hr.1]
  have hux : |u - x₀| < ρ / 4 := by rw [abs_lt]; constructor <;> linarith [hx₀.1, hx₀.2]
  have hmaps : MapsTo (fun w : ℂ => (((x₀ : ℝ)) : ℂ) + w) (halfDisk (r : ℝ)) (points (B ω)) := fun w hw => by
    refine hsub ⟨(shift_chart (x₀ : ℝ) hr0).2.2.2.1 hw, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have h3 : ((x₀ : ℝ) : ℂ) + w - u = w - ((u - x₀ : ℝ) : ℂ) := by push_cast; ring
    rw [h3]
    have h4 : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    have h5 : ‖((u - x₀ : ℝ) : ℂ)‖ = |u - x₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_sub_le w ((u - x₀ : ℝ) : ℂ), hr.2]
  have h3 := odd_lim (h1 (x₀, r) hr0 hmaps ((|u - x₀| + r) / 2) ⟨by positivity, by simp only; linarith [hr.1]⟩)
    (x := u - x₀) (by linarith [hr.1])
  have h4 : Tendsto (fun y : ℂ => y - ((x₀ : ℝ) : ℂ)) (𝓝[H] (u : ℂ)) (𝓝[H] ((u - x₀ : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - ((x₀ : ℝ) : ℂ)) (𝓝 (u : ℂ)) (𝓝 ((u : ℂ) - ((x₀ : ℝ) : ℂ))) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [Complex.ofReal_sub]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < y.im := hy
      show 0 < (y - ((x₀ : ℝ) : ℂ)).im
      simpa using this
  have h5 : Tendsto (fun y => hvalue (M ω) y - m y) (𝓝[H] (u : ℂ)) (𝓝 0) := by
    refine (h3.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)] with y hy hy2
    simp only [Function.comp_apply, add_sub_cancel]
    exact h2.2 y (hsub ⟨hy, hy2⟩)
  have h6 := h5.add ((IGBlueprint.Lib.N25_6Fin.mean_spec hb).2.2 u (by simpa using hu))
  rw [zero_add] at h6
  exact (h6.congr fun w => by ring).mono_left (nhdsWithin_mono _ (hVo ω).2)

end IGBlueprint.PrintedIV
