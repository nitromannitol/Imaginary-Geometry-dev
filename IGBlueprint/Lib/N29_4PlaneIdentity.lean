import IGBlueprint.Lib.N29_4PlaneFamily
import IGBlueprint.Lib.N29_4PlaneActualMixed
import IGBlueprint.Lib.N29_4ClockIntegral
import IGBlueprint.Lib.N29_4JointRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- For each fixed high point the actual imaginary Loewner equation
holds simultaneously at all stopped cuts in the original clock. -/
theorem green_stopped_plane_identity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω}
    (hc : GreenBrackets P F X M) {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}
    {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ Continuous (V x) ∧ |e x| ≤ E ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      ∀ z : ℂ, 64*(R+1)+8*wordRadius w (R+1)+2 < z.im →
        ∀ᵐ x ∂P, ∀ t : ℝ≥0, 2*(z.im-((X x).g (cutAt τ t x) z).im) =
          ∫ u in Ioc 0 t, mixedCoefficient (X x) (V x) (cutAt τ u x) z ∂
            (continuousClock (fun v x => 4*((X x).cap (cutAt τ v x) : ℝ)) x).measure := by
  obtain ⟨τ,hτ,hτT,hτe,U,NU,hU,hNU,hUe,hfamily⟩ :=
    green_stopped_plane_family hX hA hw b hc hE hs hR T
  refine ⟨τ,hτT,hτe,fun z hz => ?_⟩
  have hR' : 0 < R+1 := by linarith
  have hB := wordRadius_ge w (R+1)
  have hz' : 8*(R+1)+2 < z.im := by linarith
  have hgeom : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (V x) ∧ |e x| ≤ E ∧
      ∃ T' : ℝ≥0, τ x = T' ∧ (X x).track T' ⊆ closedBall 0 (R+1) ∧
        fillH ((X x).track T') ⊆ closedBall 0 (R+1) ∧
        ∀ t ≤ T', V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) := by
    filter_upwards [hX,hs,hτe] with x hx hS hτx
    obtain ⟨T',hT'⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hτT x))
    have hExit : (T' : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      have h : (T' : WithTop ℝ≥0) = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T :=
        hT'.trans hτx
      have he : (T' : ℝ≥0∞) = min (exitTime (ball 0 R) (X x).η) (T : ℝ≥0∞) := h
      exact he.le.trans (min_le_left _ _)
    have htrack := (track_bounded_of_before_exit hx hR hExit).trans (closedBall_subset_closedBall (by linarith : R ≤ R+1))
    have hK := (hull_bounded_of_before_exit hx hR hExit).trans (closedBall_subset_closedBall (by linarith : R ≤ R+1))
    exact ⟨hx,hS.2.1,hS.2.2.1,T',hT'.symm,htrack,hK,fun t _ =>
      continuous_driver_between_edges hx hS.1 hS.2.1 (fun t ht => (hS.2.2.2 t ht).1) t⟩
  have hgK : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      fillH ((X x).track t) ⊆ closedBall 0 (R+1) := by
    filter_upwards [hgeom] with x hx t ht
    obtain ⟨T',hT',_,hK,_⟩ := hx.2.2.2
    rw [hT'] at ht
    exact (fillH_mono (image_mono (Icc_subset_Icc_right (WithTop.coe_le_coe.1 ht)))).trans hK
  obtain ⟨θ,hθ,hθc,hθb,hθe⟩ := stopped_mixedCoefficient_version_at hX hA
    (hs.mono fun x hx => hx.2.1) hVa hτ (fun x => ne_top_of_le_ne_top WithTop.coe_ne_top (hτT x)) hR' hz' hgK
  obtain ⟨Y,NY,NC,hY,hNY,hNC,_,hYeq⟩ := hfamily z hz'
  have heq : ∀ᵐ x ∂P, ∀ t,
      U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (V x (cutAt τ t x)) (e x)) ∧
      Y t x = (X x).forceMean q w b (cutAt τ t x) (V x (cutAt τ t x)) (e x) z ∧
      NU t x = U t x^2-4*((X x).cap (cutAt τ t x) : ℝ) ∧
      NY t x = Y t x^2-actualGreenDiff (X x) (cutAt τ t x) z z ∧
      NC t x = U t x*Y t x-2*(z.im-((X x).g (cutAt τ t x) z).im) ∧
      θ t x = mixedCoefficient (X x) (V x) (cutAt τ t x) z := by
    filter_upwards [hUe,hYeq,hθe] with x hu hy hθ' t
    exact ⟨(hu t).1,(hy t).1,(hu t).2,(hy t).2.1,(hy t).2.2,hθ' t⟩
  let A := fun u x => 4*((X x).cap (cutAt τ u x) : ℝ)
  let C := fun u x => 2*(z.im-((X x).g (cutAt τ u x) z).im)
  have hfixed (t : ℝ≥0) : ∀ᵐ x ∂P, C t x-C 0 x =
      ∫ u in Ioc 0 t, θ u x ∂(continuousClock A x).measure := by
    filter_upwards [actual_mixed_bracket_at hq hw b hR' hE hz hgeom hU hY hNU hNY hNC hθ heq (zero_le (a := t))]
      with x hx
    convert hx using 1
    dsimp [C]; ring
  have hg : ∀ᵐ x ∂P, Continuous (A · x) ∧ Monotone (A · x) ∧ Continuous (C · x) ∧
      Continuous (θ · x) ∧ ∀ u, |θ u x| ≤ 2/z.im := by
    filter_upwards [hgeom] with x hx
    obtain ⟨ha,hV,he,T',hT',ht,hK,hdriver⟩ := hx
    have hc : Continuous (fun t => cutAt τ t x) := cutAt_continuous τ (by rw [hT']; exact WithTop.coe_ne_top)
    have hcut (u : ℝ≥0) : cutAt τ u x ≤ T' := by
      apply WithTop.coe_le_coe.1
      rw [coe_cutAt,hT']; exact min_le_right _ _
    refine ⟨continuous_const.mul (NNReal.continuous_coe.comp ((n29_3 (X x) ha).2.2.1.comp hc)),?_,?_,hθc x,fun u => hθb u x⟩
    · intro i j hij
      have hm : cutAt τ i x ≤ cutAt τ j x := WithTop.coe_le_coe.1 (by
        rw [coe_cutAt,coe_cutAt]; exact min_le_min_right _ (WithTop.coe_le_coe.2 hij))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (n29_3 (X x) ha).2.2.2.1 hm) (by norm_num)
    · exact continuous_const.mul (continuous_const.sub (continuous_im.comp
        ((high_read_continuous_at ha hR' hK (show 8*(R+1) < z.im by linarith)).1.comp_continuous hc hcut)))
  have hall := simultaneous_clock_identity hg hfixed
  filter_upwards [hall,hθe,hX] with x hx hθ' ha t
  have hzero : cutAt τ 0 x = 0 := by apply WithTop.coe_injective; rw [coe_cutAt]; simp
  have h0' := actual_map_zero ha (show z ∈ H by change 0 < z.im; linarith)
  have he : C 0 x = 0 := by dsimp [C]; rw [hzero,h0']; ring
  have h := hx t
  rw [he,sub_zero] at h
  convert h using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun u => (hθ' u).symm

end IGBlueprint.Lib.N29_4
