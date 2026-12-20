import IGBlueprint.Lib.N29_4OrdinaryCapDriver
import IGBlueprint.Lib.N29_4ObservedMark

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The weighted sum of current observed marks. -/
def observedMoment (a : HalfPath) (w : Word) (s : Side) (t : ℝ≥0) : ℝ :=
  ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2*observedMark a s t ((w.atSide s).get i).1

theorem measurable_observedMoment {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    (t : ℝ≥0) (w : Word) (s : Side) :
    Measurable[F t] fun x => observedMoment (X x) w s t := by
  letI : MeasurableSpace Ω := F t
  unfold observedMoment
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    (@measurable_observedMark Ω mΩ F X hA s t ((w.atSide s).get i).1)

theorem observedMoment_eq {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal) (s : Side)
    (t : ℝ≥0) : observedMoment a w s t = moment a w s t := by
  unfold observedMoment moment
  apply Finset.sum_congr rfl
  intro i _
  rw [observedMark_eq ha s t (by
    cases s
    · simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
    · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i)]

/-- The ordinary driver recovered from the dense Green-bracket cuts admits
an adapted version at every deterministic original time. -/
theorem ordinary_driver_adapted_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω} (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {W V : Ω → ℝ≥0 → ℝ}
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) 0 (M x t))
    (hV : ∀ᵐ x ∂P, Continuous (V x) ∧ EqOn (V x) (W x) (S x))
    (t : ℝ≥0) :
    ∃ Y : Ω → ℝ, Measurable[usualAugmentation F P t] Y ∧ (fun x => V x t) =ᵐ[P] Y := by
  have hs' : ∀ᵐ x ∂P, Dense (S x) ∧ Continuous (V x) ∧ |(0 : ℝ)| ≤ 0 ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) 0 (M x t) := by
    filter_upwards [hs,hV] with x hx hv
    exact ⟨hx.1,hv.1,by simp,fun u hu => by rw [hv.2 hu]; exact hx.2.2 u hu⟩
  have hex (j : ℕ) := green_stopped_first_moment hX hA hw b hc (S := S) (V := V) (e := fun _ => 0)
    (le_refl (0:ℝ)) hs' (R := (j:ℝ)+1) (by positivity) t
  choose τ hτ hτT hτe U Z hU hZ hUZ using hex
  let A := fun x => limUnder atTop fun j : ℕ => U j t x
  have hAm : Measurable[usualAugmentation F P t] A :=
    (@StronglyMeasurable.limUnder ℕ Ω ℝ (usualAugmentation F P t) _ _ atTop _ _ _ _ (fun j => (hU j).1 t)).measurable
  let Y := fun x => -Real.sqrt q/2*A x-
    (observedMoment (X x) w .left t+observedMoment (X x) w .right t)/2
  have hLm := (@measurable_observedMoment Ω mΩ F X hA t w .left).mono (le_usualAugmentation F P t) le_rfl
  have hRm := (@measurable_observedMoment Ω mΩ F X hA t w .right).mono (le_usualAugmentation F P t) le_rfl
  refine ⟨Y,(measurable_const.mul hAm).sub ((hLm.add hRm).div_const _),?_⟩
  have hAll := ae_all_iff.2 hτe
  have hAll' := ae_all_iff.2 hUZ
  filter_upwards [hX,hAll,hAll'] with x hx hE hE'
  obtain ⟨R,hR⟩ := (N29_3.isCompact_image hx.1 t).isBounded.subset_closedBall (0 : ℂ)
  have hev : (fun j : ℕ => U j t x) =ᶠ[atTop] (fun _ => -(Real.sqrt q)⁻¹*(2*readA (X x) w t (V x t) 0)) := by
    filter_upwards [eventually_gt_atTop (⌈R⌉₊ : ℕ)] with j hj
    have hh : R ≤ (⌈R⌉₊:ℝ) := Nat.le_ceil R
    have hh' : (⌈R⌉₊:ℝ) < (j:ℝ) := by exact_mod_cast hj
    have htrack : (X x).track t ⊆ ball 0 ((j:ℝ)+1) := hR.trans (closedBall_subset_ball (by linarith))
    have hExit : (t : ℝ≥0∞) ≤ exitTime (ball 0 ((j:ℝ)+1)) (X x).η := by
      apply le_iInf₂
      intro v hv
      by_contra! hlt
      exact hv (htrack ⟨v,⟨zero_le,by exact_mod_cast hlt.le⟩,rfl⟩)
    have hτ' : (τ j x : WithTop ℝ≥0) = t := (hE j).trans (min_eq_right (by exact_mod_cast hExit))
    have hcut : cutAt (τ j) t x = t := by
      apply WithTop.coe_injective
      rw [coe_cutAt,hτ',min_self]
    rw [(hE' j t).1,hcut]
  have hlim := (tendsto_const_nhds (x := -(Real.sqrt q)⁻¹*(2*readA (X x) w t (V x t) 0))).congr' hev.symm
  change V x t = Y x
  dsimp [Y,A]
  rw [hlim.limUnder_eq,observedMoment_eq hx hw .left,observedMoment_eq hx hw .right]
  unfold readA
  field_simp [Real.sqrt_pos.2 hq |>.ne']
  ring

end IGBlueprint.Lib.N29_4
