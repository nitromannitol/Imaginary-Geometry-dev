import IGBlueprint.Lib.N21_1PairCutIntegrable
import IGBlueprint.Lib.N21_1PairMarkedShift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A continuous path solving the marked equation on all positive cuts
has integrable reciprocals and zero endpoint occupation from the very
start. The sum of the gaps controls the two singular integrals. -/
theorem marked_positive_cuts_integrable {ι : Type*} [Fintype ι] {q μ l r : ℝ}
    {R : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι}
    (hV : Continuous V) (hRc : Continuous R) (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {T : ℝ≥0} {a : ℕ → ℝ≥0} (haT : ∀ n, a n ≤ T)
    (hanti : Antitone a) (halim : Tendsto a atTop (𝓝 0))
    (h0 : 0 ≤ (V 0).1 ∧ 0 ≤ (V 0).2.1)
    (h : ∀ n, MarkedPairPath q μ l r R dr (fun s => B (a n+s)-B (a n))
      (fun s => V (a n+s)) (T-a n)) :
    (∀ t ≤ T, 0 ≤ (V t).1 ∧ 0 ≤ (V t).2.1) ∧
    (∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < (V u.toNNReal).1 ∧ 0 < (V u.toNNReal).2.1) ∧
    IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 T ∧
    IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).2.1)⁻¹) volume 0 T := by
  have ha (n : ℕ) : a n+(T-a n)=T := add_tsub_cancel_of_le (haT n)
  have hn (t : ℝ≥0) (ht : t ≤ T) : 0 ≤ (V t).1 ∧ 0 ≤ (V t).2.1 := by
    by_cases hzero : t=0
    · simpa only [hzero] using h0
    · obtain ⟨n,hn⟩ := (halim.eventually_lt_const (pos_iff_ne_zero.2 hzero)).exists
      have hge : t-a n ≤ T-a n := tsub_le_tsub_right ht _
      have hh := (h n).nonneg (t-a n) hge
      simpa only [add_tsub_cancel_of_le hn.le] using hh
  have hpos (n : ℕ) : ∀ᵐ u ∂volume.restrict (Icc (a n:ℝ) (T:ℝ)),
      0 < (V u.toNNReal).1 ∧ 0 < (V u.toNNReal).2.1 := by
    have hh := ae_pos_of_shift (X := fun s => (V s).1) (Y := fun s => (V s).2.1) (a := a n) (h := T-a n) (h n).pos
    rwa [ha] at hh
  have hlim : Tendsto (fun n => (a n:ℝ)) atTop (𝓝 0) := by
    change Tendsto (NNReal.toReal ∘ a) atTop (𝓝 0)
    simpa only [NNReal.coe_zero] using (NNReal.continuous_coe.continuousAt.tendsto.comp halim)
  have hpos₀ : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),
      0 < (V u.toNNReal).1 ∧ 0 < (V u.toNNReal).2.1 := ae_at_initial_cut hlim hpos
  let fx (t : ℝ≥0) := ((V t).1)⁻¹
  let fy (t : ℝ≥0) := ((V t).2.1)⁻¹
  have hI₁ (n : ℕ) : IntervalIntegrable (fun u : ℝ => fx u.toNNReal) volume (a n) T := by
    have hh := intervalIntegrable_of_shift (f := fx) (a := a n) (h := T-a n) (h n).intX
    rwa [ha] at hh
  have hI₂ (n : ℕ) : IntervalIntegrable (fun u : ℝ => fy u.toNNReal) volume (a n) T := by
    have hh := intervalIntegrable_of_shift (f := fy) (a := a n) (h := T-a n) (h n).intY
    rwa [ha] at hh
  let C := (V T).1+(V T).2.1
  have hb (n : ℕ) : (∫ u in (a n:ℝ)..T, fx u.toNNReal) ≤ C ∧
      (∫ u in (a n:ℝ)..T, fy u.toNNReal) ≤ C := by
    let s := T-a n
    let X (t : ℝ≥0) := (V (a n+t)).1
    let Y (t : ℝ≥0) := (V (a n+t)).2.1
    let I := ∫ u in (0:ℝ)..s, 2/X u.toNNReal+R (X u.toNNReal)
    let J := ∫ u in (0:ℝ)..s, 2/Y u.toNNReal+R (Y u.toNNReal)
    have hxI : IntervalIntegrable (fun u : ℝ => (X u.toNNReal)⁻¹) volume 0 s := (h n).intX
    have hyI : IntervalIntegrable (fun u : ℝ => (Y u.toNNReal)⁻¹) volume 0 s := (h n).intY
    have hxR : IntervalIntegrable (fun u : ℝ => R (X u.toNNReal)) volume 0 s :=
      (hRc.comp ((hV.fst.comp (continuous_const.add continuous_id)).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hyR : IntervalIntegrable (fun u : ℝ => R (Y u.toNNReal)) volume 0 s :=
      (hRc.comp ((hV.snd.fst.comp (continuous_const.add continuous_id)).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hi : IntervalIntegrable (fun u : ℝ => 2/X u.toNNReal+R (X u.toNNReal)) volume 0 s := by
      simp only [div_eq_mul_inv]
      exact (hxI.const_mul 2).add hxR
    have hj : IntervalIntegrable (fun u : ℝ => 2/Y u.toNNReal+R (Y u.toNNReal)) volume 0 s := by
      simp only [div_eq_mul_inv]
      exact (hyI.const_mul 2).add hyR
    have hpos' : ∀ᵐ u ∂volume.restrict (Icc 0 (s:ℝ)), 0 < X u.toNNReal ∧ 0 < Y u.toNNReal := (h n).pos
    have hIx : (∫ u in (0:ℝ)..s, (X u.toNNReal)⁻¹) ≤ I := by
      apply intervalIntegral.integral_mono_ae_restrict (show 0 ≤ (s:ℝ) from s.2) hxI hi
      exact hpos'.mono fun _ hu => by simpa only [one_div] using hRp _ hu.1
    have hJy : (∫ u in (0:ℝ)..s, (Y u.toNNReal)⁻¹) ≤ J := by
      apply intervalIntegral.integral_mono_ae_restrict (show 0 ≤ (s:ℝ) from s.2) hyI hj
      exact hpos'.mono fun _ hu => by simpa only [one_div] using hRp _ hu.2
    have hI0 : 0 ≤ I := by
      refine (intervalIntegral.integral_nonneg_of_ae_restrict (show 0 ≤ (s:ℝ) from s.2)
        (hpos'.mono fun _ hu => inv_nonneg.2 hu.1.le)).trans hIx
    have hJ0 : 0 ≤ J := by
      refine (intervalIntegral.integral_nonneg_of_ae_restrict (show 0 ≤ (s:ℝ) from s.2)
        (hpos'.mono fun _ hu => inv_nonneg.2 hu.2.le)).trans hJy
    obtain ⟨hx,hy,-⟩ := (h n).eq s le_rfl
    change (V (a n+s)).1=(V (a n+0)).1+Real.sqrt q*(B (a n+s)-B (a n))+q*μ*s+(1+r/2)*I-l/2*J+
      ∫ u in (0:ℝ)..s, dr.driver (V (a n+u.toNNReal)) at hx
    change (V (a n+s)).2.1=(V (a n+0)).2.1-Real.sqrt q*(B (a n+s)-B (a n))-q*μ*s+(1+l/2)*J-r/2*I-
      ∫ u in (0:ℝ)..s, dr.driver (V (a n+u.toNNReal)) at hy
    have hs : a n+s=T := ha n
    rw [hs,add_zero] at hx hy
    have hSum : I+J ≤ C := by
      dsimp [C]; linarith [(hn (a n) (haT n)).1,(hn (a n) (haT n)).2]
    have hshift : (a n:ℝ)+(s:ℝ)=(T:ℝ) := by exact_mod_cast hs
    have hX := vector_integral_shift fx (a n) (show 0 ≤ (s:ℝ) from s.2)
    have hY := vector_integral_shift fy (a n) (show 0 ≤ (s:ℝ) from s.2)
    rw [hshift] at hX hY
    rw [hX,hY]
    exact ⟨hIx.trans (by linarith),hJy.trans (by linarith)⟩
  have hxa : Measurable (fun u : ℝ => fx u.toNNReal) := measurable_inv.comp (hV.fst.measurable.comp continuous_real_toNNReal.measurable)
  have hya : Measurable (fun u : ℝ => fy u.toNNReal) := measurable_inv.comp (hV.snd.fst.measurable.comp continuous_real_toNNReal.measurable)
  have hanti' : Antitone (fun n => (a n:ℝ)) := fun n m hnm => NNReal.coe_le_coe.2 (hanti hnm)
  have hfx := intervalIntegrable_of_positive_cuts hxa (show 0 ≤ (T:ℝ) from T.2)
    (fun u hu => inv_nonneg.2 (hn u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)).1)
    (fun n => (a n).2) (fun n => NNReal.coe_le_coe.2 (haT n)) hanti' hlim hI₁ (fun n => (hb n).1)
  have hfy := intervalIntegrable_of_positive_cuts hya (show 0 ≤ (T:ℝ) from T.2)
    (fun u hu => inv_nonneg.2 (hn u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)).2)
    (fun n => (a n).2) (fun n => NNReal.coe_le_coe.2 (haT n)) hanti' hlim hI₂ (fun n => (hb n).2)
  exact ⟨hn,hpos₀,hfx,hfy⟩

end IGBlueprint.Lib.N21_1Pair
