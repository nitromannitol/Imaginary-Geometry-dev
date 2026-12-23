import IGBlueprint.Lib.N79_1PosPts
import IGBlueprint.Lib.N80_3FinRibGph
import IGBlueprint.Lib.N80_3FinDet
import IGBlueprint.Lib.N80_3FinRibTub
import IGBlueprint.Lib.N10_7Later

/-!
# Node 80.3, part `RibbonStep`: one tube for all cuts

`UnitTube`: a chart of the tube over the unit interval, with a word whose heights depend on the constant `c` at the right edge only.
`fits_place`: its image under the dilation `spot I j` is a `Tube` of the cut, for every cut whose right heights in the ribbon are `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint N79_1Pos

/-- What the left edge shows to the path `j`, at the height `y` above its start. At `y = 0` as in `leftHeight`. -/
def sideData (p : PairParameters) (j : Bool) (y : ℝ) : ℝ :=
  -(π * chi p.q / 2) + (if 0 ≤ y then (if j then lam p.q - p.r + p.d else -lam p.q) else (if j then p.d - lam p.q else lam p.q))

/-- A chart of the unit tube with the word of the path `j` and the constant `c` at the right edge. -/
def UnitTube (p : PairParameters) (j : Bool) (m η c : ℝ) (T : N79_1Pos.Tube) : Prop :=
  ChordChart T.chart (pt '' tube m (2 * η)) (pt 0) (pt (1 + (m : ℂ) * Complex.I)) ∧
  Lift H (localCoord T.chart) T.arg ∧ Tendsto T.arg (𝓝[H] 0) (𝓝 (-(π / 2))) ∧ T.word.ready ∧
  ∀ x ∉ T.word.breaks,
    (∀ y : ℝ, T.chart (realPt x) = pt (y * Complex.I) → T.word.heights p.q x = sideData p j y + chi p.q * (π / 2)) ∧
    (∀ y : ℝ, T.chart (realPt x) = pt (1 + (y : ℂ) * Complex.I) →
      T.word.heights p.q x = c - chi p.q * (if 0 < x then π / 2 else -(3 * π / 2))) ∧
    (T.chart (realPt x) ∈ pt '' {z : ℂ | z.re ∈ Ioo 0 1} → T.word.heights p.q x = if 0 < x then lam p.q else -lam p.q)

theorem sideData_scale (p : PairParameters) (j : Bool) {s : ℝ} (hs : 0 < s) (y : ℝ) : sideData p j (s * y) = sideData p j y := by
  have e : (0 ≤ s * y) = (0 ≤ y) := propext (mul_nonneg_iff_of_pos_left hs)
  simp only [sideData, e]

/-- The tube of the cut. -/
def place (I : AnnularCut) (j : Bool) (T : N79_1Pos.Tube) : N79_1Pos.Tube := ⟨atInfinity (spot I j) ∘ T.chart, T.arg, T.word⟩

theorem mark_foot (I : AnnularCut) (j : Bool) : mark I j = foot I j := rfl

/-- The left heights in the ribbon. -/
theorem left_eq (p : PairParameters) {I : AnnularCut} {η : ℝ} (hη : 0 < η) (hs : 0 < I.modulus)
    (hg : I.force - I.driver ∈ Icc (5 * η * I.modulus) (fullTurn - 5 * η * I.modulus)) (j : Bool) {y : ℝ}
    (hy : |y| ≤ 2 * η * I.modulus) : I.leftHeight p (y + foot I j) + turn p j = sideData p j y := by
  have hpos : 0 < η * I.modulus := mul_pos hη hs
  have hT := turn_pos
  have h1 := abs_le.1 hy
  have key : ∀ (n : ℤ) (z : ℝ), 0 ≤ z - I.driver - fullTurn * n → z - I.driver - fullTurn * n < fullTurn →
      I.leftHeight p z = (-π * chi p.q / 2) + (if z - fullTurn * n < I.force then -lam p.q else lam p.q - p.r) - n * p.r := by
    intro n z a b
    have e : ⌊(z - I.driver) / fullTurn⌋ = n := by
      rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]; constructor <;> linarith
    simp only [AnnularCut.leftHeight, e]
  cases j <;> simp only [foot, turn, sideData, Bool.false_eq_true, ite_false, ite_true]
  · by_cases h0 : 0 ≤ y
    · rw [key 0 _ (by push_cast; linarith) (by push_cast; linarith [hg.1, hg.2]), ite_eq_left (by push_cast; linarith [hg.1]), ite_eq_left h0]
      push_cast; ring
    · rw [not_le] at h0
      rw [key (-1) _ (by push_cast; linarith [hg.1, hg.2]) (by push_cast; linarith), ite_eq_right (by push_cast; linarith [hg.1, hg.2]),
        ite_eq_right (not_le.2 h0)]
      push_cast; ring
  · by_cases h0 : 0 ≤ y
    · rw [key 0 _ (by push_cast; linarith [hg.1]) (by push_cast; linarith [hg.2]), ite_eq_right (by push_cast; linarith), ite_eq_left h0]
      push_cast; ring
    · rw [not_le] at h0
      rw [key 0 _ (by push_cast; linarith [hg.1]) (by push_cast; linarith [hg.2]), ite_eq_left (by push_cast; linarith), ite_eq_right (not_le.2 h0)]
      push_cast; ring

theorem image_pt (f : ℂ → ℂ) (S : Set ℂ) : atInfinity f '' (pt '' S) = pt '' (f '' S) := by
  rw [← image_comp, ← image_comp]; rfl

theorem spot_near {I : AnnularCut} (h : 0 < I.modulus) (m : Bool → ℝ) (j : Bool) (δ : ℝ) (z : ℂ) :
    spot I j z ∈ near I m j δ ↔ |z.im - m j * z.re| < δ := by
  show |(spot I j z).im - (mark I j + m j * (spot I j z).re)| < δ * I.modulus ↔ _
  rw [spot_im, spot_re, mark_foot, show I.modulus * z.im + foot I j - (foot I j + m j * (I.modulus * z.re)) = I.modulus * (z.im - m j * z.re) by ring,
    abs_mul, abs_of_pos h, mul_comm δ]
  exact mul_lt_mul_iff_right₀ h

theorem spot_band {I : AnnularCut} (h : 0 < I.modulus) (m : Bool → ℝ) (j : Bool) (δ : ℝ) :
    spot I j '' tube (m j) δ = N79_1Pos.band I m j δ := by
  have e : ∀ z, spot I j z ∈ N79_1Pos.band I m j δ ↔ z ∈ tube (m j) δ := fun z => by
    refine and_congr ?_ (spot_near h m j δ z)
    show (spot I j z).re ∈ Ioo 0 I.modulus ↔ _
    rw [spot_re]
    exact ⟨fun a => ⟨pos_of_mul_pos_right a.1 h.le |>.trans_le le_rfl, by nlinarith [a.2]⟩, fun a => ⟨mul_pos h a.1, by nlinarith [a.2]⟩⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (e z).2 hz
  · intro hw
    obtain ⟨z, rfl⟩ := (spotHomeo h j).surjective w
    exact ⟨z, (e z).1 hw, rfl⟩

/-! ### The chart -/

section Chart
variable {f : SphereMap} {V : Set ℂ} {x y : Sph}

theorem local_spot (hf : ChordChart f (pt '' V) x y) (I : AnnularCut) (j : Bool) {z : ℂ} (hz : z ∈ H) :
    localCoord (atInfinity (spot I j) ∘ f) z = spot I j (localCoord f z) := by
  obtain ⟨w, -, hw⟩ := hf.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  show value (atInfinity (spot I j) (f (pt z))) = spot I j (value (f (pt z)))
  rw [← hw]; rfl

theorem diff_local (hf : ChordChart f (pt '' V) x y) {z : ℂ} (hz : z ∈ H) : DifferentiableAt ℂ (localCoord f) z := by
  obtain ⟨w, -, hw⟩ := hf.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  exact hf.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [← hw]; exact OnePoint.coe_ne_infty _)

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem hasDeriv_spot (hf : ChordChart f (pt '' V) x y) (I : AnnularCut) (j : Bool) {z : ℂ} (hz : z ∈ H) :
    HasDerivAt (localCoord (atInfinity (spot I j) ∘ f)) (I.modulus * deriv (localCoord f) z) z := by
  refine (((diff_local hf hz).hasDerivAt.const_mul (I.modulus : ℂ)).add_const
    (((if j then I.force else I.driver : ℝ) : ℂ) * Complex.I)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_H.mem_nhds hz] with w hw using local_spot hf I j hw

theorem chart_spot (hf : ChordChart f (pt '' V) x y) {I : AnnularCut} (h : 0 < I.modulus) (j : Bool) :
    ChordChart (atInfinity (spot I j) ∘ f) (pt '' (spot I j '' V)) (atInfinity (spot I j) x) (atInfinity (spot I j) y) := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩ := hf
  have hc := spot_cont h j
  have hi := spot_inj h j
  rw [← image_pt]
  refine ⟨⟨⟨h1, ⟨(spotHomeo h j).onePointCongr.isOpenMap _ h2.1, h2.2.image _ hc.continuousOn⟩, ?_, hc.comp_continuousOn h4, ?_⟩,
    hc.comp_continuousOn h6⟩, by simp [h7], by simp [h8]⟩
  · exact (hi.injOn.bijOn_image).comp h3
  · rintro z ⟨w, hw, e⟩ -
    obtain rfl : w = z := OnePoint.coe_injective e
    exact (hasDeriv_spot ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩ I j hw).differentiableAt

theorem lift_spot (hf : ChordChart f (pt '' V) x y) {I : AnnularCut} (h : 0 < I.modulus) (j : Bool) {a : ℂ → ℝ}
    (ha : Lift H (localCoord f) a) : Lift H (localCoord (atInfinity (spot I j) ∘ f)) a := by
  refine ⟨ha.1, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := ha.2 z hz
  rw [(hasDeriv_spot hf I j hz).deriv]
  refine ⟨mul_ne_zero (by exact_mod_cast h.ne') h1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
  conv_lhs => rw [h2]
  push_cast; ring

/-- The real line goes to the closed tube. -/
theorem real_mem (hf : ChordChart f (pt '' V) x y) (u : ℝ) {w : ℂ} (hw : f (realPt u) = pt w) : w ∈ closure V := by
  have h1 : f (realPt u) ∈ closure (pt '' V) :=
    hf.1.1.2.2.1.mapsTo.closure_of_continuousOn hf.1.2 (N10_7.mem_closure_half_pt (by simp))
  rw [hw] at h1
  have := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image V
  rw [this]; exact h1

end Chart

theorem closure_tube {m w : ℝ} {z : ℂ} (hz : z ∈ closure (tube m w)) : 0 ≤ z.re ∧ |z.im - m * z.re| ≤ w := by
  have h1 : IsClosed {z : ℂ | 0 ≤ z.re ∧ |z.im - m * z.re| ≤ w} :=
    (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le (show Continuous fun z : ℂ => |z.im - m * z.re| by fun_prop) continuous_const)
  exact h1.closure_subset_iff.2 (fun z hz => ⟨hz.1.1.le, hz.2.le⟩) hz

/-- **The image of a unit tube is a tube of the cut.** -/
theorem fits_place {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η c : ℝ} {j : Bool} {T : N79_1Pos.Tube} (hη : 0 < η) (hs : 0 < I.modulus)
    (hR : RibbonFits I m η)
    (hr : ∀ y : ℝ, |y - landing I m j| ≤ 2 * η * I.modulus → y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
      I.rightHeight p y + turn p j = c)
    (hT : UnitTube p j (m j) η c T) : (place I j T).fits p I m η j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  have hsc : (I.modulus : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨?_, lift_spot h1 hs j h2, h3, h4, fun x hx => ⟨fun y hy => ?_, fun y hy hc => ?_, fun hy => ?_⟩⟩
  · have := chart_spot h1 hs j
    rw [spot_band hs m j (2 * η)] at this
    have e1 : atInfinity (spot I j) (pt 0) = I.start j := spot_start I j
    have e2 : atInfinity (spot I j) (pt (1 + (m j : ℂ) * Complex.I)) = pt ((I.modulus : ℂ) + (N79_1Pos.goal I m j : ℂ) * Complex.I) := by
      rw [spot_pt]
      congr 1
      simp only [spot, N79_1Pos.goal, landing]; push_cast; ring
    rw [e1, e2] at this
    exact this
  · obtain ⟨w, hw, e⟩ : ∃ w, T.chart (realPt x) = pt w ∧ spot I j w = y * Complex.I := by
      rcases hu : T.chart (realPt x) with _ | w
      · have h6 : atInfinity (spot I j) (T.chart (realPt x)) = pt (y * Complex.I) := hy
        rw [hu] at h6; exact absurd h6.symm (OnePoint.coe_ne_infty _)
      · have h6 : atInfinity (spot I j) (T.chart (realPt x)) = pt (y * Complex.I) := hy
        rw [hu] at h6; exact ⟨w, rfl, OnePoint.coe_injective h6⟩
    have r1 := congrArg Complex.re e
    have r2 := congrArg Complex.im e
    rw [spot_re] at r1; rw [spot_im] at r2
    simp at r1 r2
    have r3 : w.re = 0 := by rcases r1 with r1 | r1; exacts [absurd r1 hs.ne', r1]
    have hw' : w = w.im * Complex.I := by apply Complex.ext <;> simp [r3]
    have h6 := (closure_tube (real_mem h1 x hw)).2
    rw [r3, mul_zero, sub_zero] at h6
    have h7 := (h5 x hx).1 w.im (by rw [hw]; exact congrArg pt hw')
    show T.word.heights p.q x = _
    rw [h7, ← sideData_scale p j hs, ← left_eq p hη hs hR.2.1 j (y := I.modulus * w.im) (by rw [abs_mul, abs_of_pos hs]; nlinarith), r2]
  · obtain ⟨w, hw, e⟩ : ∃ w, T.chart (realPt x) = pt w ∧ spot I j w = (I.modulus : ℂ) + y * Complex.I := by
      have h6 : atInfinity (spot I j) (T.chart (realPt x)) = pt ((I.modulus : ℂ) + y * Complex.I) := hy
      rcases hu : T.chart (realPt x) with _ | w
      · rw [hu] at h6; exact absurd h6.symm (OnePoint.coe_ne_infty _)
      · rw [hu] at h6; exact ⟨w, rfl, OnePoint.coe_injective h6⟩
    have r1 := congrArg Complex.re e
    have r2 := congrArg Complex.im e
    rw [spot_re] at r1; rw [spot_im] at r2
    simp at r1 r2
    have r3 : w.re = 1 := mul_left_cancel₀ hs.ne' (by simpa using r1)
    have hw' : w = 1 + w.im * Complex.I := by apply Complex.ext <;> simp [r3]
    have h6 := (closure_tube (real_mem h1 x hw)).2
    rw [r3, mul_one] at h6
    have h7 := (h5 x hx).2.1 w.im (by rw [hw]; exact congrArg pt hw')
    show T.word.heights p.q x = _
    rw [h7, hr y ?_ hc]
    have e2 : y - landing I m j = I.modulus * (w.im - m j) := by rw [← r2]; simp only [landing, foot]; ring
    rw [e2, abs_mul, abs_of_pos hs]; nlinarith
  · refine (h5 x hx).2.2 ?_
    obtain ⟨v, hv, e⟩ := hy
    have h6 : pt v = atInfinity (spot I j) (T.chart (realPt x)) := e
    rcases hu : T.chart (realPt x) with _ | w
    · rw [hu] at h6; exact absurd h6 (OnePoint.coe_ne_infty _)
    · rw [hu] at h6
      have h8 : v = spot I j w := OnePoint.coe_injective h6
      have h7 : (spot I j w).re ∈ Ioo 0 I.modulus := by rw [← h8]; exact hv
      rw [spot_re] at h7
      exact ⟨w, ⟨pos_of_mul_pos_right h7.1 hs.le |>.trans_le le_rfl, by nlinarith [h7.2]⟩, rfl⟩

end IGBlueprint.Lib.N80_3Fin
