import IGBlueprint.Lib.N62_5FinVie
import IGBlueprint.Lib.N62_6FinTwo
import IGBlueprint.Lib.N62_6FinBal

/-!
# Node 62.6: the field near a corner

`near_ac`: if two step data agree near `0`, then near `0` the law of one field is absolutely continuous with respect to the law of the other one.
`invM`: the field in the coordinate with the corner at infinity; `inv_two`: its law for data with two heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N62_5Fin (Fol fol_law)
open IGBlueprint.Lib.N65_1Fin (Agr points_hv hv_le agr_of_zero)
open InteractingSLE (IsBoundedHarmonicExtension)

variable {k : ℝ}

/-- The window around a corner. -/
def capW (R : ℝ) : Window := win (H ∩ ball 0 R)

theorem capW_le (R : ℝ) : capW R ≤ hWin := hv_le isOpen_ball
theorem capW_pts (R : ℝ) : points (capW R) = H ∩ ball 0 R := points_hv isOpen_ball

/-- The law of a field depends on the data up to finitely many points. -/
theorem law_congr {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {S : Set ℝ} (hS : S.Finite) (h : ∀ x ∉ S, b.value x = b'.value x) : b.law = b'.law :=
  (fol_law hb).eq hb' hS h

/-- **Absolute continuity near the corner.** -/
theorem near_ac (hk : flowing k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {R R' : ℝ} (hR : 0 < R) (hRR : R < R')
    (h : ∀ y : ℝ, |y| < R' → y ≠ 0 → b.value y = b'.value y) :
    b.law.map (restrictField (capW R)) ≪ b'.law.map (restrictField (capW R)) := by
  set b₂ : Steps := ⟨fun y => if y = 0 then b.value 0 else b'.value y, insert 0 b'.changes⟩ with hb₂
  have hv₂ : b₂.valid := by
    intro y hy
    have hy' : y ∉ insert (0:ℝ) b'.changes := hy
    simp only [Finset.mem_insert, not_or] at hy'
    filter_upwards [hb' y hy'.2, isOpen_ne.mem_nhds hy'.1] with z hz hz'
    show (if z = 0 then _ else _) = (if y = 0 then _ else _)
    rw [ite_eq_right hz', ite_eq_right hy'.1, hz]
  have he : b₂.law = b'.law := law_congr hv₂ hb' (finite_singleton 0) fun x hx => ite_eq_right hx
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hgff := N27_4Fin.gff_law hb
  obtain ⟨Q, T, hQ, h1, h2, h3, h4, -⟩ := N27_4Fin.exists_world hk.1 hk.2 hb hv₂ (O := ball 0 R') isOpen_ball (y₀ := 0) (mem_ball_self (hR.trans hRR))
    (fun y hy => by
      show b.value y = if y = 0 then b.value 0 else b'.value y
      split_ifs with h0
      · rw [h0]
      · exact h y (by simpa using hy) h0)
    (V := ball (0:ℂ) R) isOpen_ball isBounded_ball (fun z hz hz0 => by
      have h5 : ‖z‖ ≤ R := by simpa using closure_ball_subset_closedBall hz
      have h6 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      simpa using (h6.trans h5).trans_lt hRR) hgff
  have hm : Measurable fun h : HField => h + T := h4.1
  have hQe : Q.map (fun h : HField => h + T) = b₂.law := by
    have h6 := N25_6Fin.mean_spec hv₂
    have h7 : ContinuousOn b₂.mean (points hWin) := fun z hz => (h6.1 z hz).1.continuousAt.continuousWithinAt
    exact N9_5Fin.gff_eq N7_1F.hWin_adm (h7.locallyIntegrableOn hWin.isOpen.measurableSet) ⟨hQ, h4.1, h4.2 _ h6⟩
  have hr : Measurable (restrictField (capW R) : HField → Fld (capW R)) := N2_3R.measurable_restrictField (capW_le R)
  have e : (restrictField (capW R) : HField → Fld (capW R)) = restrictField (capW R) ∘ fun h : HField => h + T := funext fun h => agr_of_zero isOpen_ball h3 h
  rw [e, ← Measure.map_map hr hm, ← he, ← hQe]
  exact ((h2.map hm).map hr).trans (by rw [← e])

/-! ### The corner at infinity -/

/-- The field in the coordinate `-1/z`. -/
def invM (k : ℝ) (T : HField) : HField := pullAdd hWin (fun z => -z⁻¹) (fun v => -chi k * (-2 * v.arg)) T

theorem conf_inv : Conf (fun z : ℂ => -z⁻¹) ∧ (fun z : ℂ => -z⁻¹) '' H = H := by
  have him : ∀ z : ℂ, (-z⁻¹).im = z.im / Complex.normSq z := fun z => by rw [Complex.neg_im, Complex.inv_im]; ring
  have hne : ∀ z ∈ H, z ≠ 0 := fun z hz h0 => by
    have : 0 < z.im := hz
    rw [h0] at this; exact lt_irrefl _ this
  have hm : MapsTo (fun z : ℂ => -z⁻¹) H H := fun z hz => by
    show 0 < (-z⁻¹).im
    rw [him]; exact div_pos hz (Complex.normSq_pos.2 (hne z hz))
  refine ⟨⟨fun z hz => ((differentiableAt_inv (hne z hz)).neg).differentiableWithinAt, fun z _ z' _ e => inv_injective (neg_injective e), hm⟩,
    Subset.antisymm (image_subset_iff.2 hm) fun w hw => ⟨-w⁻¹, hm hw, ?_⟩⟩
  show -(-w⁻¹)⁻¹ = w
  rw [inv_neg, inv_inv, neg_neg]

theorem inv_fol {μ : Measure HField} {g : ℝ → ℝ} (h : Fol μ g) (k : ℝ) : Measurable (invM k) ∧
    Fol (μ.map (invM k)) fun x => g (-x⁻¹) + if x < 0 then period k else 0 := by
  obtain ⟨hf, hfs⟩ := conf_inv
  have hta : ContinuousOn (fun z : ℂ => -chi k * (-2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.mul fun z hz =>
    (Complex.continuousAt_arg (.inr (ne_of_gt (show 0 < z.im from hz)))).continuousWithinAt)
  refine h.pull hf hfs hta fun S m hS hm => ?_
  refine ⟨insert 0 ((fun x : ℝ => -x⁻¹) ⁻¹' S), (hS.preimage (fun x _ y _ e => inv_injective (neg_injective e))).insert _, ?_, ?_, fun x hx => ?_⟩
  · intro z hz
    have h1 : InnerProductSpace.HarmonicAt (fun z : ℂ => m (-z⁻¹)) z :=
      N4_1.harmonicAt_comp (hm.1 _ (hf.maps hz)) (hf.hol.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
    have h2 : InnerProductSpace.HarmonicAt (fun z => 2 * chi k * (z + ((0 : ℝ) : ℂ)).arg) z :=
      InteractingSLE.Impl.harmonicOnNhd_const_mul (2 * chi k) (N15_8Fin.harmonic_arg (d := 0)) z hz
    convert h1.add h2 using 1
    funext y
    show m _ + -chi k * (-2 * y.arg) = m _ + 2 * chi k * (y + ((0:ℝ):ℂ)).arg
    rw [Complex.ofReal_zero, add_zero]; ring
  · obtain ⟨C, hC⟩ := hm.2.1
    refine ⟨C + |chi k| * (2 * Real.pi), fun z hz => (abs_add_le _ _).trans (add_le_add (hC _ (hf.maps hz)) ?_)⟩
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith [Complex.abs_arg_le_pi z]
  · have hx0 : x ≠ 0 := fun h => hx (.inl h)
    have hxS : -x⁻¹ ∉ S := fun h => hx (.inr h)
    have h1 := N15_8Fin.tendsto_arg (d := 0) (x := x) (by rwa [neg_zero])
    have h2 : Tendsto (fun z : ℂ => -chi k * (-2 * z.arg)) (𝓝[H] (x : ℂ)) (𝓝 (if x < 0 then period k else 0)) := by
      have h3 := (h1.const_mul (-2)).const_mul (-chi k)
      simp only [Complex.ofReal_zero, add_zero, neg_zero] at h3
      have e : (if x < 0 then period k else 0) = -chi k * (-2 * if x < 0 then Real.pi else 0) := by
        unfold period
        split_ifs <;> ring
      rw [e]; exact h3
    have h4 : Tendsto (fun z : ℂ => -z⁻¹) (𝓝[H] (x : ℂ)) (𝓝[H] ((-x⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hf.maps hz⟩
      have h5 : ContinuousAt (fun z : ℂ => -z⁻¹) (x:ℂ) := (continuousAt_inv₀ (by exact_mod_cast hx0)).neg
      have := h5.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
      simpa using this
    exact ((hm.2.2 _ hxS).comp h4).add h2

/-- The law of the field with two heights in the coordinate at infinity. -/
theorem inv_two (k c₀ c₁ : ℝ) : Measurable (invM k) ∧ (two c₀ c₁).law.map (invM k) = (two (c₁ + period k) c₀).law := by
  obtain ⟨h1, h2⟩ := inv_fol (fol_law (two_valid c₀ c₁)) k
  refine ⟨h1, h2.eq (two_valid _ _) (finite_singleton 0) fun x hx => ?_⟩
  show (if -x⁻¹ < 0 then c₀ else c₁) + (if x < 0 then period k else 0) = if x < 0 then c₁ + period k else c₀
  rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
  · rw [ite_eq_right (not_lt.2 (by linarith [inv_lt_zero.2 h])), ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_left (by linarith [inv_pos.2 h]), ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le), add_zero]

end IGBlueprint.Lib.N62_6Fin
