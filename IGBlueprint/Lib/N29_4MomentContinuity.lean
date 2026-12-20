import IGBlueprint.Lib.N29_4ExteriorFamily
import IGBlueprint.Lib.N29_4GreenFamily

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The mark contribution to the first moment is continuous in the original clock. -/
theorem moment_continuous {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal) (s : Side) :
    Continuous (fun t => moment a w s t) := by
  unfold moment
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul (mark_continuous ha (by
    cases s
    · simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
    · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i))

theorem readA_continuous {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    {V : ℝ≥0 → ℝ} (hV : Continuous V) (e : ℝ) :
    Continuous (fun t => readA a w t (V t) e) := by
  unfold readA
  exact (hV.add (((moment_continuous ha hw .left).add (moment_continuous ha hw .right)).div_const _)).add
    ((continuous_const.mul ((edge_continuous ha .right).sub (edge_continuous ha .left))).div_const _)

theorem cutAt_continuous {Ω : Type} (τ : Ω → WithTop ℝ≥0) {x : Ω} (hx : τ x ≠ ⊤) :
    Continuous (fun t => cutAt τ t x) := by
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.1 hx
  have he : (fun t => cutAt τ t x) = fun t => min t u := by
    funext t
    unfold cutAt
    rw [←hu,←WithTop.coe_min]
    rfl
  rw [he]
  exact continuous_id.min continuous_const

/-- The first sine martingale and its compensated square can be chosen
continuous everywhere, with simultaneous agreement on the full-measure
set where the actual driver is continuous. -/
theorem continuous_first_moment_versions {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {q : ℝ} {w : Word}
    (hw : w.legal) {W : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (W x) ∧ τ x ≠ ⊤)
    {U V : ℝ≥0 → Ω → ℝ}
    (hU : Martingale U (usualAugmentation F P) P) (hV : Martingale V (usualAugmentation F P) P)
    (hUV : ∀ᵐ x ∂P, ∀ t,
      U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (W x (cutAt τ t x)) (e x)) ∧
      V t x = (U t x)^2-4*((X x).cap (cutAt τ t x) : ℝ)) :
    ∃ U' V' : ℝ≥0 → Ω → ℝ, Martingale U' (usualAugmentation F P) P ∧
      Martingale V' (usualAugmentation F P) P ∧ (∀ x, Continuous (U' · x)) ∧
      (∀ x, Continuous (V' · x)) ∧ ∀ᵐ x ∂P, ∀ t, U' t x = U t x ∧ V' t x = V t x := by
  have hUc : ∀ᵐ x ∂P, Continuous (U · x) := by
    filter_upwards [hgeom,hUV] with x hG hE
    have h := (readA_continuous hG.1 hw hG.2.1 (e x)).comp (cutAt_continuous τ hG.2.2)
    exact (continuous_const.mul (continuous_const.mul h)).congr (fun t => (hE t).1.symm)
  have hVc : ∀ᵐ x ∂P, Continuous (V · x) := by
    filter_upwards [hgeom,hUV,hUc] with x hG hE hU'
    have h := NNReal.continuous_coe.comp (((n29_3 (X x) hG.1).2.2.1).comp (cutAt_continuous τ hG.2.2))
    exact ((hU'.pow 2).sub (continuous_const.mul h)).congr (fun t => (hE t).2.symm)
  obtain ⟨U',hU',hcU,heU⟩ := continuous_martingale_version
    (fun t N hm h0 => measurableSet_usualAugmentation_of_null hm h0 t) hU hUc (fun _ => EventuallyEq.rfl)
  obtain ⟨V',hV',hcV,heV⟩ := continuous_martingale_version
    (fun t N hm h0 => measurableSet_usualAugmentation_of_null hm h0 t) hV hVc (fun _ => EventuallyEq.rfl)
  exact ⟨U',V',hU',hV',hcU,hcV,heU.and heV |>.mono fun _ hx t => ⟨hx.1 t,hx.2 t⟩⟩

end IGBlueprint.Lib.N29_4
