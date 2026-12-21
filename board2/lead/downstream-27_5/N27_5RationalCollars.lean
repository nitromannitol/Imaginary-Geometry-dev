import IGBlueprint.Lib.N27_5StripCutoff

/-! Countably many actual rational strip collars give one Borel good
set for each conditional zero-boundary field. Arbitrary later
reflected charts may use any of these already-tested collars. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real

namespace IGBlueprint.Lib.N27_5RationalCollars
open N27_5CutoffCarrier N27_5StripCutoff

/-- Entries are the horizontal center, inner half-width, horizontal
margin, smallest rescaled height, largest height, and physical
collar height, in that order. -/
def EligibleStrip (U : Window) (p : Fin 6→ℚ) : Prop :=
  0<(p 1:ℝ) ∧ 0<(p 2:ℝ) ∧ 0<(p 3:ℝ) ∧ (p 3:ℝ)<(p 4:ℝ) ∧ 0<(p 5:ℝ) ∧
  ∀ z : ℂ,|z.re-(p 0:ℝ)|<(p 1:ℝ)+(p 2:ℝ) → 0<z.im → z.im<(p 5:ℝ) → z∈points U

abbrev StripIndex (U : Window) := {p : Fin 6→ℚ // EligibleStrip U p}

/-- The same field sample satisfies the strong local noise criterion
for every rational eligible strip, with a cutoff constant on its
entire smaller rectangular observation. -/
theorem exists_rational_collar_carrier {U : Window} (hU : U≤hWin) :
    ∃ (C : StripIndex U→LocalCutoff U) (c : StripIndex U→ℝ) (E : Set (Fld U)),
      (∀ i,0<c i) ∧
      (∀ i z,|z.re-(i.val 0:ℝ)|≤(i.val 1:ℝ) → (i.val 3:ℝ)≤z.im →
        z.im≤(i.val 4:ℝ) → z∈points (C i).V ∧ (C i).ζ z=c i) ∧
      MeasurableSet E ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω→Fld U},LQGMetric.IsZeroBoundaryGFF U g P → ∀ᵐ ω∂P,g ω∈E) ∧
      ∀ g∈E,∀ i,(C i).Good g := by
  have h (i : StripIndex U) :
      ∃ C : LocalCutoff U,∃ c>0,∀ z : ℂ,|z.re-(i.val 0:ℝ)|≤(i.val 1:ℝ) →
        (i.val 3:ℝ)≤z.im → z.im≤(i.val 4:ℝ) → z∈points C.V ∧ C.ζ z=c := by
    obtain ⟨hr,he,ha,haR,hδ,hcoll⟩ := i.property
    exact exists_strip_cutoff hr he ha haR hδ hcoll
  choose C c hc hflat using h
  obtain ⟨E,hEm,hEae,hEg⟩ := exists_cutoff_carrier hU C
  exact ⟨C,c,E,hc,hflat,hEm,hEae,hEg⟩

/-- Any compact profile over the smaller half of a genuine real
collar is contained in the flat rectangle of an eligible rational
strip. Both its positive lower height and upper height may depend
on the compact profile. -/
theorem exists_index_for_compact {U : Window} {x r δ : ℝ} (hr : 0<r) (hδ : 0<δ)
    (hcoll : ∀ z : ℂ,|z.re-x|<r → 0<z.im → z.im<δ → z∈points U)
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (hKH : K⊆H)
    (hbase : ∀ z∈K,|z.re-x|≤r/2) :
    ∃ i : StripIndex U,∀ z∈K,|z.re-(i.val 0:ℝ)|≤(i.val 1:ℝ) ∧
      (i.val 3:ℝ)≤z.im ∧ z.im≤(i.val 4:ℝ) := by
  obtain ⟨qx,hx₁,hx₂⟩ := exists_rat_btwn (show x-r/8<x+r/8 by linarith)
  have hq : |(qx:ℝ)-x|<r/8 := by rw [abs_lt];constructor <;> linarith
  obtain ⟨qr,hr₁,hr₂⟩ := exists_rat_btwn (show 2*r/3<3*r/4 by linarith)
  obtain ⟨qe,he₁,he₂⟩ := exists_rat_btwn (show (0:ℝ)<r/16 by positivity)
  obtain ⟨qδ,hδ₁,hδ₂⟩ := exists_rat_btwn hδ
  obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨z₁,hz₁,hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_im.continuousOn
  obtain ⟨qa,ha₁,ha₂⟩ := exists_rat_btwn (hKH hz₀)
  obtain ⟨qR,hR₁,hR₂⟩ := exists_rat_btwn (lt_add_one (max z₁.im (qa:ℝ)))
  let p : Fin 6→ℚ := ![qx,qr,qe,qa,qR,qδ]
  have hqr : 0<(qr:ℝ) := by linarith
  have hRa : (qa:ℝ)<(qR:ℝ) := (le_max_right _ _).trans_lt hR₁
  have hvalid : EligibleStrip U p := by
    change 0<(qr:ℝ) ∧ 0<(qe:ℝ) ∧ 0<(qa:ℝ) ∧ (qa:ℝ)<(qR:ℝ) ∧ 0<(qδ:ℝ) ∧
      ∀ z : ℂ,|z.re-(qx:ℝ)|<(qr:ℝ)+(qe:ℝ) → 0<z.im → z.im<(qδ:ℝ) → z∈points U
    refine ⟨hqr,he₁,ha₁,hRa,hδ₁,fun z hz hiz hzδ=>hcoll z ?_ hiz (hzδ.trans hδ₂)⟩
    have htri := abs_sub_le z.re (qx:ℝ) x
    linarith
  refine ⟨⟨p,hvalid⟩,fun z hz=>?_⟩
  change |z.re-(qx:ℝ)|≤(qr:ℝ) ∧ (qa:ℝ)≤z.im ∧ z.im≤(qR:ℝ)
  have htri := abs_sub_le z.re x (qx:ℝ)
  have he : |x-(qx:ℝ)|=|(qx:ℝ)-x| := abs_sub_comm _ _
  rw [he] at htri
  exact ⟨by linarith [hbase z hz],ha₂.le.trans (hmin hz),
    (hmax hz).trans ((le_max_left _ _).trans hR₁.le)⟩

end IGBlueprint.Lib.N27_5RationalCollars

#print axioms IGBlueprint.Lib.N27_5RationalCollars.exists_rational_collar_carrier
#print axioms IGBlueprint.Lib.N27_5RationalCollars.exists_index_for_compact
