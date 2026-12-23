import InteractingSLE.Spec.AuditFix.StrongCross
import InteractingSLE.Spec.Sec7.SideHeightBox
import InteractingSLE.Spec.Sec7.Lemma78MeanWordMeas
import InteractingSLE.Spec.Restart.R1GlueReduce
import InteractingSLE.Spec.Restart.ChartMeasFlow

/-!
# Node 27.4: the boundary word at the first contact

Two flow lines from `x₂ < x₁` with angles `θ₁ < θ₂ + π`, in a field whose boundary data are
`-λ-θ₂χ` to the left of `x₂` and `λ-θ₁χ` to the right of `x₁`. The boundary data of the field in the
first-contact chart are then exactly `-λ-θ₂χ` on `(-∞,0)` and `λ-θ₁χ` on `(0,∞)`: the data of the two
lines started at one common root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open InteractingSLE InteractingSLE.Restart LQGMetric

/-! ### The closed inputs -/

/-- Lemma 7.5 of IG I. -/
theorem lemma75 : Theorem15.Lemma75Statement.{0} :=
  Restart.FCPlumb.lemma75Statement_of_thm12_thm13
    Sec5.Aux61Cpt.theorem12Statement_of_cptCover Sec5.Aux61Cpt.theorem13Statement_of_cptCover

/-- Lemma 7.7 of IG I. -/
theorem lemma77 : Supp10.Lemma77Statement.{0} := AuditFix.Cross.lemma77_restartLim_closed.1

/-- Aux. lemma 56 at first entrances. -/
theorem aux56 : RetainedRangeEntranceStatement.{0} := WholeField.retainedRangeEntranceStatement

/-- The word and kernel at the first contact. -/
theorem wordKernel : FirstContactWordKernelStatement.{0} := by
  have h12 : Exist.Theorem12Statement.{0} := Sec5.Aux61Cpt.theorem12Statement_of_cptCover
  have h13 : Exist.Theorem13Statement.{0} := Sec5.Aux61Cpt.theorem13Statement_of_cptCover
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have h76 : Sec7.Lemma76Statement.{0} :=
    Sec7.lemma76Statement_of_detR h12p h13 lemma75
      (Wire.T15Asm.lemma76DetRStatement_of_lemma75 lemma75 h13)
  have hFC := Restart.FCPlumb.firstContactCanonCondDetStatement_of_forwardKernelsC_thm12_thm13_lemma76
    h12 h13 h12 h13 h76
    (Restart.FCPlumb.firstContactK2ForwardKernelsCStatement_of_thm12_thm13_lemma76' h12 h13 h76)
  exact Restart.firstContactWordKernelStatement_of_param lemma75 lemma77 h12p h13 hFC

/-! ### Two words with the same mean -/

/-- Two sorted words with the same mean against every test have the same heights off their jumps. -/
theorem fn_eq_of_mean {c c' : BoundaryWord} (hc : c.IsSorted) (hc' : c'.IsSorted)
    (h : ∀ φ : TestOn upperHalfPlaneOpens, ∫ z, c.mean z * φ z = ∫ z, c'.mean z * φ z) {y : ℝ}
    (hy : y ∉ c.jumps) (hy' : y ∉ c'.jumps) : c.fn y = c'.fn y := by
  have hm := c.isBoundedHarmonicExtension_mean hc
  have hm' := c'.isBoundedHarmonicExtension_mean hc'
  have he : EqOn c.mean c'.mean QuantumZipper.H :=
    Sec6.eqOn_of_integral_mul_eq QuantumZipper.isOpen_H subset_rfl hm.1 hm'.1 fun φ _ => h φ
  have h1 := hm.2.2 y (by simpa using hy)
  have h2 := hm'.2.2 y (by simpa using hy')
  have hne : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, QuantumZipper.H, Complex.closure_setOfPred_lt_im]
    simp
  exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall he)) h2

/-- Two constant heights, one on each side of zero. -/
def twoSided (l r : ℝ) (y : ℝ) : ℝ := if y < 0 then l else r

section Congr

open PiecewiseConstantBoundaryData

theorem eventually_off_finset (J : Finset ℝ) (y : ℝ) (s : Set ℝ) (hs : y ∉ s) :
    ∀ᶠ z in 𝓝[s] y, z ∉ J := by
  have h1 : ∀ᶠ z in 𝓝 y, z ∉ J.erase y :=
    (J.erase y).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzs hzJ
  exact hz (Finset.mem_erase.2 ⟨fun h => hs (h ▸ hzs), hzJ⟩)

/-- Data agreeing off a finite set have the same flow lines. -/
theorem isFlowLine_of_off_finset {κ : ℝ} {b b' : ℝ → ℝ} {J J' E : Finset ℝ} {x θ : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistOn upperHalfPlaneOpens}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hb : IsPiecewiseConstantBoundaryData b J)
    (hb' : IsPiecewiseConstantBoundaryData b' J') (he : ∀ y ∉ E, b' y = b y)
    (hF : IsFlowLine κ b' J' x θ P h η ζ) : IsFlowLine κ b J x θ P h η ζ := by
  have hL : leftLim b' = leftLim b := by
    funext y
    unfold leftLim limUnder
    rw [Filter.map_congr ((eventually_off_finset E y (Iio y) (lt_irrefl y)).mono he)]
  have hR : rightLim b' = rightLim b := by
    funext y
    unfold rightLim limUnder
    rw [Filter.map_congr ((eventually_off_finset E y (Ioi y) (lt_irrefl y)).mono he)]
  have key : ∀ {c : ℝ → ℝ} {K : Finset ℝ}, IsPiecewiseConstantBoundaryData c K → ∀ y ∉ K,
      leftLim c y = rightLim c y := by
    intro c K hc y hy
    have h1 := hc y hy
    have h2 : Tendsto c (𝓝 y) (𝓝 (c y)) := (tendsto_const_nhds).congr' (h1.mono fun z hz => hz.symm)
    have e1 : leftLim c y = c y := (h2.mono_left nhdsWithin_le_nhds).limUnder_eq
    have e2 : rightLim c y = c y := (h2.mono_left nhdsWithin_le_nhds).limUnder_eq
    rw [e1, e2]
  refine (isFlowLine_congr ?_ hL hR).1 hF
  ext y
  simp only [jumpSet, Finset.mem_filter, hL, hR]
  constructor
  · rintro ⟨-, h2⟩
    exact ⟨by_contra fun h => h2 (key hb y h), h2⟩
  · rintro ⟨-, h2⟩
    refine ⟨by_contra fun h => h2 ?_, h2⟩
    have := key hb' y h
    rwa [hL, hR] at this

theorem twoSided_valid (l r : ℝ) : IsPiecewiseConstantBoundaryData (twoSided l r) {0} := by
  intro y hy
  have hy0 : y ≠ 0 := by simpa using hy
  rcases lt_or_gt_of_ne hy0 with h | h
  · filter_upwards [gt_mem_nhds h] with z hz
    simp [twoSided, h, show z < 0 from hz]
  · filter_upwards [lt_mem_nhds h] with z hz
    simp [twoSided, h.not_gt, (show 0 < z from hz).not_gt]

end Congr

/-! ### The word at the first contact -/

section FirstContact

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {x₁ x₂ θ₁ θ₂ : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens} {η₁ η₂ : Ω → ℝ≥0 → ℂ}
  {ζ₁ ζ₂ : Ω → ℝ≥0∞}

/-- **The data in the first-contact chart are the two-sided data.** -/
theorem ae_fn_twoSided (hκ : 0 < κ) (hκ4 : κ < 4)
    (hb : IsPiecewiseConstantBoundaryData b jumps) (hx : x₂ < x₁) (hθ : θ₁ < θ₂ + Real.pi)
    (hh : IsGFFWithBoundaryData P h b jumps) (hη₁ : IsFlowLine κ b jumps x₁ θ₁ P h η₁ ζ₁)
    (hη₂ : IsFlowLine κ b jumps x₂ θ₂ P h η₂ ζ₂)
    (hl : ∀ y < x₂, b y = -sleLambda κ - θ₂ * QuantumZipper.chiC κ)
    (hr : ∀ y > x₁, b y = sleLambda κ - θ₁ * QuantumZipper.chiC κ)
    {d : PairData Ω} (hd : d.IsMeasGood) (hζ₁ : d.ζ₁ = ζ₁) (hζ₂ : d.ζ₂ = ζ₂)
    (hae : ∀ᵐ ω ∂P, ω ∈ d.G ∧ (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → d.η₁ ω s = η₁ ω s) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₂ ω → d.η₂ ω t = η₂ ω t)
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b jumps u₀) {β : Ω → BoundaryWord}
    (hsort : ∀ᵐ ω ∂P, ω ∈ meetSet d → (β ω).IsSorted)
    (hmean : IsBoxMeanIdentification κ P h η₁ η₂ ζ₁ ζ₂ u₀ hd β) :
    ∀ᵐ ω ∂P, ω ∈ meetSet d → ∃ E : Finset ℝ, ∀ y ∉ E,
      (β ω).fn y = twoSided (-sleLambda κ - θ₂ * QuantumZipper.chiC κ)
        (sleLambda κ - θ₁ * QuantumZipper.chiC κ) y := by
  classical
  obtain ⟨c₀, hc₀, hJ, hfn⟩ := BoundaryWord.exists_fn_eq_strictMonoOn hb
  set l := -sleLambda κ - θ₂ * QuantumZipper.chiC κ with hldef
  set r := sleLambda κ - θ₁ * QuantumZipper.chiC κ with hrdef
  have hside := Sec7.SideHeightBox.isBoxSideLimit_of_flowLines lemma75 lemma77 aux56 hκ hκ4 hb hx hθ hh hη₁ hη₂ hd hζ₁ hζ₂ hae hu₀
  have hword := isBoxMeanIdentification_word lemma75 lemma77 aux56 hκ hκ4 hb hx hθ hh hη₁ hη₂ hd hζ₁ hζ₂ hae
    hu₀ hc₀ hJ hfn hside
  have hboth : ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∈ meetBox d m → ∀ φ : TestOn upperHalfPlaneOpens,
      ∫ z, (β ω).mean z * φ z = ∫ z, (d.word c₀ l r ω).mean z * φ z := by
    refine ae_all_iff.2 fun m => ?_
    obtain ⟨ηc₁, ηc₂, hc₁, hc₂, hm₁, hm₂, hag₁, hag₂, g, hg, -⟩ :=
      exists_fcUnion_marked_of_isFlowLine lemma75 lemma77 aux56 hκ hκ4 hb hx hθ hh hη₁ hη₂ hu₀ m
    filter_upwards [hmean m ηc₁ ηc₂ g hc₁ hc₂ hm₁ hm₂ hag₁ hag₂ hg,
      hword m ηc₁ ηc₂ g hc₁ hc₂ hm₁ hm₂ hag₁ hag₂ hg] with ω h1 h2 hω φ
    rw [← h1 hω φ, ← h2 hω φ]
  have h01 := Supp10.ae_apply_zero_of_isFlowLine hη₁
  have h02 := Supp10.ae_apply_zero_of_isFlowLine hη₂
  filter_upwards [hboth, hsort, hae, h01, h02] with ω h1 h2 h3 h4 h5 hω
  obtain ⟨m, hm⟩ := mem_iUnion.1 hω
  have hE : ω ∈ d.E := (mem_meetBox_iff.1 hm).1
  have hK2 : ((x₂ : ℝ) : ℂ) ∈ d.K ω := by
    rw [PairData.K_of_mem hE]
    refine Or.inr ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩
    rw [h3.2.2 0 (by simp), h5]
  have hK1 : ((x₁ : ℝ) : ℂ) ∈ d.K ω := by
    rw [PairData.K_of_mem hE]
    refine Or.inl ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩
    rw [h3.2.1 0 (by simp), h4]
  refine ⟨(β ω).jumps ∪ (d.word c₀ l r ω).jumps ∪ {0, d.wordL ω, d.wordR ω}, fun y hy => ?_⟩
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨⟨hy1, hy2⟩, hy0, hyL, hyR⟩ := hy
  rw [fn_eq_of_mean (h2 hω) (hd.word_isSorted hE hc₀ l r) (h1 m hm) hy1 hy2]
  rcases lt_or_gt_of_ne hyL with hL | hL
  · have h0 : y < 0 := hL.trans_le (hd.wordL_nonpos hE)
    obtain ⟨hxa, -, hxw⟩ := hd.inv_of_lt_wordL hE hL
    have hlt : (d.inv ω y).re < x₂ := hxa.trans_le (hd.baseL_le hK2)
    rw [hd.word_fn_of_lt_wordL hE hc₀ l r hL, twoSided, ite_eq_left h0]
    rw [hfn _ ?_, hl _ hlt]
    intro hj
    exact hy2 (hd.mem_word_jumps_of_lt_wordL hE hc₀ l r hL (hJ.symm ▸ hj))
  rcases lt_or_gt_of_ne hyR with hR | hR
  · rcases lt_or_gt_of_ne hy0 with h0 | h0
    · rw [hd.word_fn_of_mem_Ioo_left hE hc₀ l r hL h0, twoSided, ite_eq_left h0]
    · rw [hd.word_fn_of_mem_Ioo_right hE hc₀ l r h0 hR, twoSided, ite_eq_right h0.not_gt]
  · have h0 : 0 < y := (hd.wordR_nonneg hE).trans_lt hR
    obtain ⟨hxa, -, hxw⟩ := hd.inv_of_wordR_lt hE hR
    have hlt : x₁ < (d.inv ω y).re := (hd.le_baseR hK1).trans_lt hxa
    rw [hd.word_fn_of_wordR_lt hE hc₀ l r hR, twoSided, ite_eq_right h0.not_gt]
    rw [hfn _ ?_, hr _ hlt]
    intro hj
    exact hy2 (hd.mem_word_jumps_of_wordR_lt hE hc₀ l r hR (hJ.symm ▸ hj))

end FirstContact

end IGBlueprint.Lib.N27_4Fin
