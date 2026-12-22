import IGBlueprint.Lib.N27_3K6Det

/-!
# K6, part B.2: the boundary values of the chart field, with the left side of the first prefix

In the retained chart of two disjoint prefixes the left side of the first prefix carries the constant height
`-λ - θ₁χ` (`leftHeights_word`). `chartBoundaryFree` is `Sec7.Lemma76G.lemma76ChartBoundaryStatement_of_lemma75` of
the IG I library, whose proof does not use the angle hypothesis, with this conclusion added.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Restart
open Bornology
open LQGMetric (DistOn TestOn)
open LocalSets Sec6 Supp7 Sec7 Sec7.Lemma76F Sec7.Lemma76G SideHeightBox
open QuantumZipper (H Hbar)

universe v

/-- The heights on the left side of the first prefix, read in the chart. -/
def LeftHeights (κ θ₁ : ℝ) (α : ℝ≥0 → ℂ) (a : ℝ≥0) (ψ : ℂ → ℂ) (c : BoundaryWord) : Prop :=
  ∀ y w : ℝ, ψ w = α a → y < w → ∀ u < a, ψ y = α u → 0 < (α u).im →
    ∃ L : ℝ, 0 ≤ L ∧ L < y ∧ ∀ v ∈ Ioo L w, v ∉ c.jumps ∧ c.fn v = -sleLambda κ - θ₁ * QuantumZipper.chiC κ

section Zone

variable {z : ZW} {c₀ : BoundaryWord} {g₁ g₂ g₃ g₄ : ℝ}

/-- No jump of the word lies strictly between `L₁` and `M₁`. -/
theorem notMem_jumps_side₃ (hz : z.Good) (hc₀ : StrictMonoOn c₀.2.1 (Iio c₀.1)) {w : ℝ} (h1 : z.L₁ < w)
    (h2 : w < z.M₁) : w ∉ (z.word c₀ g₁ g₂ g₃ g₄).jumps := by
  intro hw
  obtain ⟨i, hi, hiw⟩ := BoundaryWord.mem_jumps.1 hw
  rcases Nat.lt_or_ge i (z.m c₀ + 1) with hi1 | hi1
  · linarith [ZW.pos_le_L₁ hz hc₀ (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (g₄ := g₄) (show i ≤ z.m c₀ by omega)]
  rcases Nat.lt_or_ge i (z.m c₀ + 3) with h6 | h6
  · obtain rfl | rfl : i = z.m c₀ + 1 ∨ i = z.m c₀ + 2 := by omega
    · rw [ZW.pos_m1] at hiw; linarith
    · rw [ZW.pos_m2] at hiw; linarith [hz.M₁_le]
  · linarith [ZW.R₁_lt_pos hz hc₀ h6 hi, hz.M₁_le]

end Zone

section Pathwise

variable {α β : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {x₁ x₂ : ℝ} {a b : ℝ≥0} {φ ψ : ℂ → ℂ} {lift : ℂ → ℝ}

/-- The left end of the first zone is the chart point of a real point. -/
theorem inv_L₁_im (hs : IsSetting α ζ₁ x₁ a β ζ₂ x₂ b φ ψ lift) :
    (ψ (zoneData φ α a β b).L₁).im = 0 := by
  have hψc : Continuous fun w : ℝ => (ψ w).im :=
    Complex.continuous_im.comp (hs.ψc.comp_continuous Complex.continuous_ofReal InteractingSLE.ofReal_mem_Hbar)
  have h1 : Tendsto (fun w : ℝ => (ψ w).im) (𝓝[<] (zoneData φ α a β b).L₁)
      (𝓝 (ψ (zoneData φ α a β b).L₁).im) := (hψc.tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ w : ℝ in 𝓝[<] (zoneData φ α a β b).L₁, (ψ w).im = 0 := by
    filter_upwards [Ioo_mem_nhdsLT hs.R₂_lt_L₁] with w hw
    rw [(hs.zone₁_of_mem hw.1 hw.2).1, Complex.ofReal_im]
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun w hw => hw.symm))

/-- **The left side of the first prefix carries the height `-λ - θ₁χ`.** -/
theorem leftHeights_word (hs : IsSetting α ζ₁ x₁ a β ζ₂ x₂ b φ ψ lift) {c₀ : BoundaryWord}
    (hc₀ : StrictMonoOn c₀.2.1 (Iio c₀.1)) (κ θ₁ θ₂ : ℝ) :
    LeftHeights κ θ₁ α a ψ (((zoneData φ α a β b).word c₀ (-sleLambda κ - θ₂ * QuantumZipper.chiC κ)
      (sleLambda κ - θ₂ * QuantumZipper.chiC κ) (-sleLambda κ - θ₁ * QuantumZipper.chiC κ)
      (sleLambda κ - θ₁ * QuantumZipper.chiC κ)).trunc) := by
  set z := zoneData φ α a β b with hzdef
  have hz := hs.zoneData_good
  intro y w hw hyw u hu hy hyH
  have hwM : w = z.M₁ := Complex.ofReal_injective (hs.chartPt_tip₁.2.2 w (InteractingSLE.ofReal_mem_Hbar w) hw)
  have hyL : z.L₁ ≤ y := hs.L₁_le_of_mem₁ ⟨u, ⟨zero_le, hu.le⟩, hy.symm⟩
  have hyL' : z.L₁ < y := lt_of_le_of_ne hyL fun h => by
    have := inv_L₁_im hs
    rw [← hzdef, h, hy] at this
    exact hyH.ne' this
  refine ⟨z.L₁, ?_, hyL', fun v hv => ?_⟩
  · have h0 : z.M₂ = 0 := rfl
    have h1 : z.R₂ < z.L₁ := hs.R₂_lt_L₁
    linarith [hz.M₂_le]
  · rw [hwM] at hv
    rw [BoundaryWord.trunc_jumps, BoundaryWord.trunc_fn]
    exact ⟨notMem_jumps_side₃ hz hc₀ hv.1 hv.2, ZW.fn_side₃ hz hc₀ hv.1 hv.2⟩

end Pathwise

/-- The chart boundary values for all angles, with the setting and the left heights. -/
def ChartBoundaryFree : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 4 → ∀ (b : ℝ → ℝ) (jumps : Finset ℝ), IsPiecewiseConstantBoundaryData b jumps →
    ∀ x₁ x₂ θ₁ θ₂ : ℝ, x₂ < x₁ →
    ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistOn upperHalfPlaneOpens), IsGFFWithBoundaryData P h b jumps →
    ∀ (η₁ η₂ : Ω → ℝ≥0 → ℂ) (ζ₁ ζ₂ : Ω → ℝ≥0∞),
      IsFlowLine κ b jumps x₁ θ₁ P h η₁ ζ₁ → IsFlowLine κ b jumps x₂ θ₂ P h η₂ ζ₂ →
    ∀ (d : RetData Ω), d.IsMeasGood →
      (∀ᵐ ω ∂P, (d.u : ℝ≥0∞) < ζ₁ ω → (d.r : ℝ≥0∞) < ζ₂ ω → ω ∈ d.G ∧
        (∀ s ≤ d.u, d.η₁ ω s = η₁ ω s) ∧ ∀ t ≤ d.r, d.η₂ ω t = η₂ ω t) →
    ∀ u₀ : ℂ → ℝ, IsBoundedHarmonicExtension b jumps u₀ →
    ∃ β : Ω → BoundaryWord, Measurable[retSigma76 P η₁ η₂ ζ₁ ζ₂ d.u d.r] β ∧
      IsRetChartBoundaryLimit κ P h η₁ η₂ ζ₁ ζ₂ u₀ d β ∧
      ∀ᵐ ω ∂P, Lemma76Exit.IsDisjointPair (η₁ ω) (ζ₁ ω) d.u (η₂ ω) (ζ₂ ω) d.r →
        (β ω).IsSorted ∧
          IsSetting (η₁ ω) (ζ₁ ω) x₁ d.u (η₂ ω) (ζ₂ ω) x₂ d.r (d.fwd ω) (d.inv ω) (d.lift ω) ∧
          LeftHeights κ θ₁ (η₁ ω) d.u (d.inv ω) (β ω)
/-- The chart boundary values (the proof of the IG I library, which does not use the angles). -/
theorem chartBoundaryFree (hL75 : Theorem15.Lemma75Statement.{v}) : ChartBoundaryFree.{v} := by
  intro κ hκ hκ4 b jumps hb x₁ x₂ θ₁ θ₂ hx Ω mΩ P _ h hh η₁ η₂ ζ₁ ζ₂ hη₁ hη₂ d hd hag u₀ hu₀
  set χ := QuantumZipper.chiC κ with hχ
  set g₁ := -sleLambda κ - θ₂ * χ with hg₁
  set g₂ := sleLambda κ - θ₂ * χ with hg₂
  set g₃ := -sleLambda κ - θ₁ * χ with hg₃
  set g₄ := sleLambda κ - θ₁ * χ with hg₄
  obtain ⟨c₀, hc₀, hc₀J, hc₀b⟩ := Restart.BoundaryWord.exists_fn_eq_strictMonoOn hb
  set m := capR d.u d.r with hm
  have hum : d.u < m := lt_capR_left d.u d.r
  have hrm : d.r < m := lt_capR_right d.u d.r
  obtain ⟨ηs₁, hsc₁, hsm₁, hs0₁, -, hsag₁, -, -⟩ := exists_capped_version hL75 hκ hκ4 hb hh hη₁ u₀ m
  obtain ⟨ηs₂, hsc₂, hsm₂, hs0₂, -, hsag₂, -, -⟩ := exists_capped_version hL75 hκ hκ4 hb hh hη₂ u₀ m
  have hζm₁ := measurable_lifetime_of_isFlowLine hη₁
  have hζm₂ := measurable_lifetime_of_isFlowLine hη₂
  set F := cstHist ηs₁ ηs₂ (fun ω => cutLife (ζ₁ ω) m) (fun ω => cutLife (ζ₂ ω) m) d.u d.r with hF
  have hFm : Measurable F := measurable_cstHist hsm₁ hsm₂ ((measurable_cutLife m).comp hζm₁)
    ((measurable_cutLife m).comp hζm₂) d.u d.r
  set d' := stopRet ηs₁ ηs₂ d.u d.r with hd'def
  have hd'F : @RetData.IsMeasGood Ω (MeasurableSpace.comap F inferInstance) d' :=
    isMeasGood_stopRet (ζ₁ := fun ω => cutLife (ζ₁ ω) m) (ζ₂ := fun ω => cutLife (ζ₂ ω) m) le_rfl hsc₁ hsc₂
      hs0₁ hs0₂
  have hd' : d'.IsMeasGood := RetData.IsMeasGood.mono_sigma hd'F hFm.comap_le
  set β := wordM d' c₀ g₁ g₂ g₃ g₄ with hβdef
  have hβF : Measurable[MeasurableSpace.comap F inferInstance] β :=
    @measurable_wordM Ω (MeasurableSpace.comap F inferInstance) d' hd'F c₀ g₁ g₂ g₃ g₄
  -- the retained σ-algebra
  have hFret : ∀ᵐ ω ∂P, F ω = retHist76 η₁ η₂ ζ₁ ζ₂ d.u d.r ω := by
    filter_upwards [hsag₁, hsag₂] with ω h1 h2
    have e1 : ηs₁ ω = cappedPath η₁ ζ₁ m ω := funext h1
    have e2 : ηs₂ ω = cappedPath η₂ ζ₂ m ω := funext h2
    simp only [hF, retHist76, cstHist, e1, e2]
    rfl
  have hβR : Measurable[retSigma76 P η₁ η₂ ζ₁ ζ₂ d.u d.r] β := by
    intro S hS
    obtain ⟨T, hT, hTS⟩ := hβF hS
    refine ⟨?_, ⟨retHist76 η₁ η₂ ζ₁ ζ₂ d.u d.r ⁻¹' T, ⟨T, hT, rfl⟩, ?_⟩⟩
    · rw [← hTS]; exact hFm hT
    · rw [← hTS]
      filter_upwards [hFret] with ω hω
      simp only [mem_preimage, hω]
  -- the pathwise facts at a disjoint pair
  have hpg₁ := ae_isPathGood_of_isFlowLine Theorem15.aux25Statement hκ hκ4 hη₁
  have hpg₂ := ae_isPathGood_of_isFlowLine Theorem15.aux25Statement hκ hκ4 hη₂
  have hword : ∀ᵐ ω ∂P, Lemma76Exit.IsDisjointPair (η₁ ω) (ζ₁ ω) d.u (η₂ ω) (ζ₂ ω) d.r →
      β ω = ((zoneData (d.fwd ω) (η₁ ω) d.u (η₂ ω) d.r).word c₀ g₁ g₂ g₃ g₄).trunc ∧
      IsSetting (η₁ ω) (ζ₁ ω) x₁ d.u (η₂ ω) (ζ₂ ω) x₂ d.r (d.fwd ω) (d.inv ω) (d.lift ω) ∧ ω ∈ d.E ∧
      d.K ω = prefixSet (η₁ ω) d.u (η₂ ω) d.r := by
    filter_upwards [hag, hsag₁, hsag₂, ae_im_nonneg_of_isFlowLine' hη₁, ae_im_nonneg_of_isFlowLine' hη₂, hpg₁, hpg₂]
      with ω hagω e₁ e₂ hi₁ hi₂ hp₁ hp₂ hp
    obtain ⟨hG, a₁, a₂⟩ := hagω hp.1 hp.2.1
    have b₁ : ∀ s ≤ d.u, d'.η₁ ω s = η₁ ω s := fun s hs => by
      show hproj (ηs₁ ω (min s d.u)) = _
      rw [min_eq_left hs, e₁ s, capTime_eq_of_lt hp.1 hum hs, hproj_of_im_nonneg]
      exact hi₁ s ((ENNReal.coe_le_coe.2 hs).trans hp.1.le)
    have b₂ : ∀ t ≤ d.r, d'.η₂ ω t = η₂ ω t := fun t ht => by
      show hproj (ηs₂ ω (min t d.r)) = _
      rw [min_eq_left ht, e₂ t, capTime_eq_of_lt hp.2.1 hrm ht, hproj_of_im_nonneg]
      exact hi₂ t ((ENNReal.coe_le_coe.2 ht).trans hp.2.1.le)
    have hG' : ω ∈ d'.G := by
      intro t ht he
      have he' : d'.η₂ ω t = d'.η₂ ω d.r := he
      rw [b₂ t ht.le, b₂ d.r le_rfl] at he'
      have := (Sec7.IsPathGood.injOn_Icc hp₂ hp.2.1.le) ⟨zero_le, ht.le⟩ ⟨zero_le, le_rfl⟩ he'
      exact (ne_of_lt ht) this
    have hE : ω ∈ d.E := mem_E_of_isDisjointPair hd hG a₁ a₂ hp
    obtain ⟨hEiff, -, hch⟩ := RetData.chart_eq_of_agree (d := d) (G' := d'.G) (η₁' := d'.η₁) (η₂' := d'.η₂)
      hG hG' (fun s hs => (b₁ s hs).trans (a₁ s hs).symm) (fun t ht => (b₂ t ht).trans (a₂ t ht).symm)
    have hE' : ω ∈ d'.E := hEiff.2 hE
    have hfwd : d'.fwd ω = d.fwd ω := by
      have h' : d'.chart ω = d.chart ω := hch
      rw [RetData.chart_of_mem hE', RetData.chart_of_mem hE] at h'
      exact (Prod.ext_iff.1 h').1
    have hC : IsRetChart (η₁ ω) d.u (η₂ ω) d.r (d.fwd ω) (d.inv ω) (d.lift ω) :=
      (isRetChart_congr a₁ a₂).1 (hd.isRetChart hE).2
    have hs : IsSetting (η₁ ω) (ζ₁ ω) x₁ d.u (η₂ ω) (ζ₂ ω) x₂ d.r (d.fwd ω) (d.inv ω) (d.lift ω) :=
      ⟨hp₁, hp₂, hx, hp, hC⟩
    have hs' : IsSetting (η₁ ω) (ζ₁ ω) x₁ d.u (η₂ ω) (ζ₂ ω) x₂ d.r (d'.fwd ω) (d.inv ω) (d.lift ω) := by
      rw [hfwd]; exact hs
    refine ⟨?_, hs, hE, ?_⟩
    · rw [hβdef, wordM_eq_of_setting hd' hE' hs' b₁ b₂ hc₀, hfwd]
      rfl
    · rw [RetData.K_of_mem hE]; exact prefixSet_congr' a₁ a₂
  refine ⟨β, hβR, ?_, ?_⟩
  · intro ηc₁ ηc₂ g hc₁ hc₂ hm₁ hm₂ hag₁ hag₂ hg
    have hh0 := isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
    obtain ⟨hBm, hBloc, hBdet, hBunb⟩ :=
      cstUnion_facts hL75 hκ hκ4 hb hh hη₁ hη₂ hu₀ m d.u d.r hc₁ hc₂ hm₁ hm₂ hag₁ hag₂
    have hF₁ := range_facts hL75 WholeField.retainedRangeEntranceStatement hκ hκ4 hb hh hη₁ hu₀ m d.u hc₁ hm₁ hag₁
    have hF₂ := range_facts hL75 WholeField.retainedRangeEntranceStatement hκ hκ4 hb hh hη₂ hu₀ m d.r hc₂ hm₂ hag₂
    obtain ⟨G₁, hG₁⟩ := IsLocalSet.exists_isLocalSetMean hh0 hF₁.1 hF₁.2.1
    obtain ⟨G₂, hG₂⟩ := IsLocalSet.exists_isLocalSetMean hh0 hF₂.1 hF₂.2.1
    have hC₁ := ae_tendsto_sub_of_locals hh0 hBm hF₁.1 hBloc hF₁.2.1 hBdet hF₁.2.2.1 hBunb hF₁.2.2.2 hg hG₁
    have hC₂ := ae_tendsto_sub_of_locals hh0 hBm hF₂.1 hBloc hF₂.2.1 hBdet hF₂.2.2.1 hBunb hF₂.2.2.2 hg hG₂
    obtain ⟨_, _, W₁, _, _, _, -, hcoup₁, htr₁⟩ := id hη₁
    obtain ⟨_, _, W₂, _, _, _, -, hcoup₂, htr₂⟩ := id hη₂
    have hS₁ := singlePathSideHeight_slit (m := m) (q := d.u) hL75 WholeField.retainedRangeEntranceStatement hκ hκ4
      hb hh hη₁ htr₁ hu₀ hum.le hc₁ hm₁ hag₁ hG₁
    have hS₂ := singlePathSideHeight_slit (m := m) (q := d.r) hL75 WholeField.retainedRangeEntranceStatement hκ hκ4
      hb hh hη₂ htr₂ hu₀ hrm.le hc₂ hm₂ hag₂ hG₂
    have hdec := Sec7.IsLocalSetMean.ae_tendsto_zero_of_real hh0 hBm hBloc hg
    filter_upwards [hword, hag₁, hag₂, htr₁, htr₂, hcoup₁.1.2.2.2.2, hcoup₂.1.2.2.2.2, hC₁, hC₂, hS₁, hS₂, hdec,
      hG₁.2.1, hG₂.2.1] with ω hwordω e₁ e₂ htr₁ω htr₂ω hpath₁ hpath₂ hC₁ω hC₂ω hS₁ω hS₂ω hdecω hR₁ω hR₂ω hp
      v hv hvrep
    obtain ⟨hβω, hs, hE, hK⟩ := hwordω hp
    -- the sets
    have i₁ : ηc₁ ω '' Icc 0 d.u = η₁ ω '' Icc 0 d.u :=
      image_congr fun s hs => by rw [e₁ s, capTime_eq_of_lt hp.1 hum hs.2]
    have i₂ : ηc₂ ω '' Icc 0 d.r = η₂ ω '' Icc 0 d.r :=
      image_congr fun t ht => by rw [e₂ t, capTime_eq_of_lt hp.2.1 hrm ht.2]
    have hU : cstUnion ηc₁ ηc₂ d.u d.r ω = d.K ω ∩ QuantumZipper.H := by
      rw [cstUnion_eq, hK, prefixSet, i₁, i₂]
    have hA₁ : ηc₁ ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ d.u} ∩ QuantumZipper.H = η₁ ω '' Icc 0 d.u ∩ QuantumZipper.H := by
      rw [Sec7.image_capped_eq e₁ (le_min hp.1.le (ENNReal.coe_le_coe.2 hum.le))]
    have hA₂ : ηc₂ ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ d.r} ∩ QuantumZipper.H = η₂ ω '' Icc 0 d.r ∩ QuantumZipper.H := by
      rw [Sec7.image_capped_eq e₂ (le_min hp.2.1.le (ENNReal.coe_le_coe.2 hrm.le))]
    obtain ⟨vA₁, hvA₁, hvA₁r⟩ := hR₁ω
    obtain ⟨vA₂, hvA₂, hvA₂r⟩ := hR₂ω
    have hdec' := hdecω v hv hvrep
    have hcmp₁ := hC₁ω v vA₁ hv hvrep hvA₁ hvA₁r
    have hcmp₂ := hC₂ω v vA₂ hv hvrep hvA₂ hvA₂r
    rw [hU] at hdec' hcmp₁ hcmp₂
    rw [hA₁] at hcmp₁
    rw [hA₂] at hcmp₂
    have hsh₁ := hS₁ω hp.1 vA₁ hvA₁ hvA₁r
    have hsh₂ := hS₂ω hp.2.1 vA₂ hvA₂ hvA₂r
    obtain ⟨E, hEf, hlim⟩ := exists_finite_tendsto_word (χ := QuantumZipper.chiC κ) (g₁ := g₁) (g₂ := g₂)
      (g₃ := g₃) (g₄ := g₄) hd hE hs hK htr₁ω hpath₁.2.2.2.1 hpath₁.1 htr₂ω hpath₂.2.2.2.1 hpath₂.1 hu₀.2.2 hdec'
      hcmp₁ hcmp₂ (fun p F hF hFle y hy => hsh₁ p F hF hFle y hy) (fun p F hF hFle y hy => hsh₂ p F hF hFle y hy)
      hc₀ hc₀J hc₀b
    refine ⟨E, hEf, fun w hw => ?_⟩
    rw [hβω, BoundaryWord.trunc_fn]
    exact hlim w hw
  · filter_upwards [hword] with ω hω hp
    obtain ⟨hβω, hs, -, -⟩ := hω hp
    rw [hβω]
    exact ⟨(ZW.word_isSorted hs.zoneData_good hc₀).trunc, hs, leftHeights_word hs hc₀ κ θ₁ θ₂⟩

end IGBlueprint.Lib.N27_3K6
