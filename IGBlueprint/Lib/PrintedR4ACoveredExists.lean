import IGBlueprint.Lib.PrintedR4AGoInjLine
import IGBlueprint.PrintedR4ACoveredStmt
import IGBlueprint.Lib.PrintedR4AGoOn

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open QuantumZipper (H fwdHull)
open InteractingSLE LQGMetric

theorem germ_congr_left {x x' y : ℝ → ℂ} {s t : ℝ} (h : Germ x y s t) (e : x =ᶠ[𝓝 s] x') :
    Germ x' y s t := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.1 e
  have h1 : min ε (δ / 2) ≤ ε := min_le_left _ _
  have h2 : min ε (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hsub : Icc (s - min ε (δ / 2)) (s + min ε (δ / 2)) ⊆ Icc (s - ε) (s + ε) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨min ε (δ / 2), lt_min hε (by linarith), σ, h0, hσ.cont.mono hsub, hσ.mono.mono hsub,
    fun r hr => ?_⟩
  have hd : dist r s < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  rw [← he hd]
  exact hσ.pos r (hsub hr)

/-- Unless the line starts at its threshold, the space of the covered coupling can be taken
standard Borel. -/
theorem singular_line_exists_covered_standard (k α β x θ : ℝ) (z : ℂ) (b : Steps)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im) (hb : b.valid)
    (hseed : ¬ ForceWord.ThresholdCondition (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) 0 (flowLineXL b.value b.changes x)
      (flowLineXR b.value b.changes x)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      Measurable h ∧ HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularLine k α β b x θ z P h η ζ ∧ CoveredBeforeCut k α β b x θ z P h η ζ := by
  obtain ⟨eL, eR, exL, eρL, exR, eρR⟩ := word_ofFn (flowLineXL b.value b.changes x)
    (flowLineRhoL k b.value b.changes x θ) (flowLineXR b.value b.changes x)
    (flowLineRhoR k b.value b.changes x θ) (b.word k x θ) rfl
  have hr : (b.word k x θ).ready := by
    refine ⟨?_, ?_⟩
    · show IsOrderedForceWord (b.word k x θ).xL (b.word k x θ).xR
      rw [exL, exR]
      exact ordered_cast eL eR _ _ (InteractingSLE.Theorem15.isOrderedForceWord_flowLine _ _ _)
    · rw [eρL, eρR, exL, exR, threshold_cast eL eR]
      exact hseed
  have hzx : 0 < (z - (x : ℂ)).im := by simpa using hz
  obtain ⟨Ω, mΩ, μ, hμ, hsb, h', W, WL, WR, ζ, hm, hgff, hloc, hpath, hsample⟩ :=
    Before.exists_singular_sampled_simple (k := k) (α := α) (β := β) (w := b.word k x θ)
      (z := z - x) hk.1 hk.2.le hzx hr
  set h : Ω → HField := fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω)
    with hh_def
  set η : Ω → ℝ≥0 → ℂ := fun ω t => traceFn (fun r => W r ω) t + x with hη_def
  have hmh : Measurable h := (Exist.measurable_flowField _ _).comp hm
  have hlaw : HasLawOn μ h (gffLaw hWin (mirrorMean b α β z)) := law_of_word hk.1 hz hb hm hgff
  have hSL : SingularLine k α β b x θ z μ h η ζ := by
    have hp := hpath.mono fun ω hω => hω.1
    have hl := hloc
    rw [exL, exR, eρL, eρR] at hp
    rw [eρL, eρR] at hl
    obtain ⟨VL, VR, hS, hL⟩ := coupling_cast eL eR hp hl
    refine ⟨h', W, VL, VR, fun ω => translate_flowField_neg x _ (h' ω), hm, ?_, hL⟩
    filter_upwards [hS, hpath] with ω hω hω'
    obtain ⟨-, h0, hcont, hfill, -⟩ := hω'
    refine ⟨hω, ?_, hcont.add continuousOn_const, fun t ht => ?_⟩
    · show traceFn (fun r => W r ω) 0 + (x : ℂ) = x
      rw [h0, zero_add]
    · have e : (fun s => η ω s - (x : ℂ)) = traceFn (fun r => W r ω) := by
        funext s
        exact add_sub_cancel_right _ _
      rw [e]
      exact hfill t ht
  obtain ⟨hG, F, u, hu, hgerm⟩ := germs_line (k := k) (α := α) (β := β) (x := x) (θ := θ)
    (z := z) hk hα hz hb hr hm hgff (hpath.mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2⟩)
    (fun G hG O hO hOc => (hsample G hG O hO hOc).mono fun _ h q t hqt htz hd hne _ =>
      h q t hqt htz hd hne)
  refine ⟨Ω, mΩ, hsb, μ, hμ, h, η, ζ, hmh, hlaw, hSL, u, hu, ?_⟩
  filter_upwards [hpath, hgerm] with ω hω hg
  obtain ⟨hS, h0, hcont, hfill, -⟩ := hω
  obtain ⟨hcontin, hGh, hΛ⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hthr, hζ0, -⟩ := hS
  have hζ : 0 < ζ ω := by
    refine pos_iff_ne_zero.2 fun hzero => ?_
    exact hr.2 (hζ0 hzero)
  have hf0 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → traceFn (fun r => W r ω) t - (z - x) ≠ 0 := by
    intro t ht hc
    have hc' : traceFn (fun r => W r ω) t = z - x := sub_eq_zero.1 hc
    obtain ⟨⟨y, hy, hcc⟩, -⟩ := hfill t ht
    refine (hthr t ht).2 (by_contra fun hn => ?_)
    have h1 : z - x ∈ connectedComponentIn
        (QuantumZipper.H \ (traceFn (fun r => W r ω) '' Icc 0 t)) y := by
      rw [hcc]
      exact ⟨hzx, hn⟩
    exact (connectedComponentIn_subset _ _ h1).2 ⟨t, ⟨zero_le, le_rfl⟩, hc'⟩
  have hc₀ : exp (log (-(z - x))) = traceFn (fun r => W r ω) 0 - (z - x) := by
    rw [h0, zero_sub, exp_log]
    refine neg_ne_zero.2 fun hc => ?_
    rw [hc] at hzx
    exact lt_irrefl _ hzx
  have hfc : ContinuousOn (fun m : ℝ => traceFn (fun r => W r ω) m.toNNReal - (z - x))
      (before (ζ ω)) :=
    (hcont.sub continuousOn_const).comp continuous_real_toNNReal.continuousOn fun m hm => hm
  obtain ⟨L, hLc, hLe, hL0⟩ := exists_lift_log hζ hfc (fun m hm => hf0 _ hm)
    (c := log (-(z - x))) (by rw [Real.toNNReal_zero]; exact hc₀)
  refine ⟨L, hLc.mono fun q hq => hq.2, by rw [hL0, neg_sub], fun q _ hq => ?_,
    fun s t hs hst htζ him => ?_⟩
  · rw [hLe q hq]
    show _ = traceFn (fun r => W r ω) q.toNNReal + (x : ℂ) - z
    ring
  have hv : θ * chi k / (sd k).σ * (sd k).σ = θ * chi k :=
    div_mul_cancel₀ _ (σ_ne (good hk) hk.2)
  obtain ⟨c, htc, hcζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htζ
  have htcR : t < c := by
    have h1 : t.toNNReal < c := ENNReal.coe_lt_coe.1 htc
    exact (Real.le_coe_toNNReal t).trans_lt (NNReal.coe_lt_coe.2 h1)
  have hbef : ∀ m : ℝ, m ≤ c → m ∈ before (ζ ω) := fun m hm =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hm)) hcζ
  set Λ : ℝ → ℂ := fun m => L (min m c) with hΛdef
  have hΛc : Continuous Λ :=
    hLc.comp_continuous (continuous_id.min continuous_const) fun m => hbef _ (min_le_right _ _)
  have hΛL : ∀ m : ℝ, m ≤ c → Λ m = L m := fun m hm => by
    show L (min m c) = L m
    rw [min_eq_left hm]
  have htr : ∀ r ∈ Icc s t, exp (L r) = traceFn (fun r => W r ω) r.toNNReal - (z - x) ∧
      0 < (traceFn (fun r => W r ω) r.toNNReal).im := by
    intro r hr
    refine ⟨hLe r (hbef r (hr.2.trans htcR.le)), ?_⟩
    have h1 : 0 < (traceFn (fun r => W r ω) r.toNNReal + (x : ℂ)).im := him r hr
    simpa using h1
  have germ_at : ∀ r ∈ Icc s t, ∃ i, ∃ q : ℝ, 0 < q ∧
      Germ (fun m => exp (Λ m))
        (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
          (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))).pos r q ∧
      (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
          (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))).u q
        = Λ r := by
    intro r hr
    have hrc : r < c := hr.2.trans_lt htcR
    obtain ⟨i, q, hq, hg, hl⟩ := hΛ L hLc hLe hL0 r (hs.trans_le hr.1) (hbef r hrc.le) (htr r hr).2
    refine ⟨i, q, hq, germ_congr_left hg ?_, hl.trans (hΛL r hrc.le).symm⟩
    filter_upwards [Iio_mem_nhds hrc] with m hm
    rw [hΛL m (le_of_lt hm)]
  obtain ⟨i, q₀, hq₀, hgm, hlog⟩ := germ_at s ⟨le_rfl, hst.le⟩
  have hR := reg_of_cont (p := Seed.flow k α β) (hk := hk) (hG := hG) (F := F) (w := 0) hv hGh
    (hcontin i)
  obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := follow_on (p := Seed.flow k α β) hR hΛc hst hq₀ hgm hlog
    (fun r hr => by
      obtain ⟨j, q, hq, hg, hl⟩ := germ_at r ⟨hr.1.le, hr.2.le⟩
      exact ⟨_, q, (reg_of_cont (p := Seed.flow k α β) (hk := hk) (hG := hG) (F := F) (w := 0)
        hv hGh (hcontin j)).fl q hq, hg, hl⟩)
    (fun r hr => by
      rw [hΛL r (hr.2.trans htcR.le), (htr r hr).1]
      refine N25_1Fin.mem_around.2 (show 0 < (_ - (z - (x : ℂ)) + z).im from ?_)
      have e : ∀ a : ℂ, a - (z - x) + z = a + x := fun a => by ring
      rw [e]
      simpa using (htr r hr).2)
  exact ⟨i, σ, hσm, hσc, hσ0, fun q hq => (hσ q hq).trans (hΛL q (hq.2.trans htcR.le))⟩

/-- **Some singular line is covered before its cut.** -/
theorem singular_line_exists_covered : CoveredExists := by
  intro k α β x θ z b hk hα hz hb
  by_cases hseed : ForceWord.ThresholdCondition (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) 0 (flowLineXL b.value b.changes x)
      (flowLineXR b.value b.changes x)
  · obtain ⟨Ω, mΩ, P, hP, h, η, ζ, hm, hlaw, hSL⟩ :=
      singular_line_exists_proved k α β x θ z hk hz b hb
    have hζ : ∀ᵐ ω ∂P, ζ ω = 0 := by
      have hSL' := hSL
      obtain ⟨h', W, VL, VR, -, -, hpath, -⟩ := hSL'
      filter_upwards [hpath] with ω hω
      obtain ⟨hS, -⟩ := hω
      by_contra h0
      have h0' : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by simpa [pos_iff_ne_zero] using h0
      obtain ⟨hw0, hvL, hvR, -, -, -, -, -, -, -, hthr, -⟩ := hS
      have h1 := (hthr 0 h0').1
      simp only [hw0, hvL, hvR] at h1
      exact h1 hseed
    have hV : exp (log I) ∈ points (around hWin z) := by
      rw [exp_log I_ne_zero]
      refine N25_1Fin.mem_around.2 (show 0 < (I + z).im from ?_)
      rw [add_im, I_im]
      linarith
    refine ⟨Ω, mΩ, P, hP, h, η, ζ, hm, hlaw, hSL, fun _ => log I, fun _ => hV, ?_⟩
    filter_upwards [hζ] with ω hω
    refine ⟨fun _ => log ((x : ℂ) - z), continuousOn_const, rfl, fun q _ hq => ?_,
      fun s t _ _ ht => ?_⟩
    · rw [hω] at hq
      exact (not_lt_zero hq).elim
    · rw [hω] at ht
      exact (not_lt_zero ht).elim
  obtain ⟨Ω, mΩ, -, P, hP, h, η, ζ, H⟩ :=
    singular_line_exists_covered_standard k α β x θ z b hk hα hz hb hseed
  exact ⟨Ω, mΩ, P, hP, h, η, ζ, H⟩

end IGBlueprint.PrintedIV.R4A
