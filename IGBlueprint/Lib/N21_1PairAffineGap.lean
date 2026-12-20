import IGBlueprint.Lib.N21_1PairBoundedSegment

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- The force coordinates with their original turn offsets retained. -/
def liftedForce (a : CircleWord) (R : Radial) (i : a.Idx) (t : ℝ≥0) : ℝ :=
  R.V i.val t+a.offset i

theorem rawPrefix_affine_driver {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) {t : ℝ≥0} (ht : t ≤ T) :
    R.W t+(∑ j : a.Idx,(a.ρ j/2)*liftedForce a R j t)=
      z.1+Real.sqrt q*B t+q*μ*t+(∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j)) := by
  obtain ⟨_,_,hf,hw⟩ := h t ht
  have he (j : a.Idx) : liftedForce a R j t=(z.2 j+a.offset j)+cotInt (R.gap a j) t := by
    unfold liftedForce
    rw [(hf j).2]
    ring
  simp only [he,mul_add,Finset.sum_add_distrib,hw]
  have hsum : (∑ j : a.Idx,(a.ρ j/2)*cotInt (R.gap a j) t)=
      (∑ j : a.Idx,a.ρ j*cotInt (R.gap a j) t)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring

/-- The gap is affine in any chosen force coordinate. The remaining
force terms depend only on differences of lifted angles. -/
theorem rawPrefix_affine_gap {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) {t : ℝ≥0} (ht : t ≤ T) (i : a.Idx) :
    R.gap a i t=(1+a.total/2)*liftedForce a R i t+
      (∑ j : a.Idx,(a.ρ j/2)*(liftedForce a R j t-liftedForce a R i t))-
      (z.1+Real.sqrt q*B t+q*μ*t+(∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j))) := by
  have hdriver := rawPrefix_affine_driver h ht
  have hsum : (∑ j : a.Idx,(a.ρ j/2)*(liftedForce a R j t-liftedForce a R i t))=
      (∑ j : a.Idx,(a.ρ j/2)*liftedForce a R j t)-(a.total/2)*liftedForce a R i t := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,CircleWord.total]
  change liftedForce a R i t-R.W t=_
  rw [hsum,← hdriver]
  ring

/-- Ordered lifted force separations decrease along any live radial
prefix. This is independent of the continuation weights. -/
theorem rawPrefix_spread_nonincreasing {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a)
    {i j : a.Idx} (hij : i ≤ j) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    liftedForce a R j t-liftedForce a R i t≤liftedForce a R j s-liftedForce a R i s := by
  have ho₁ := (ordered_cut_iff a R s).1 (h s (hst.trans ht)).1
  have ho₂ := (ordered_cut_iff a R t).1 (h t ht).1
  have h₁ : 0≤R.gap a j s-R.gap a i s := sub_nonneg.2 (ho₁.1 hij)
  have h₂ : 0≤R.gap a j t-R.gap a i t := sub_nonneg.2 (ho₂.1 hij)
  have hh := radial_gap_distance_nonincreasing_of_forces ⟨hR.1,hR.2.1⟩
    (fun u hu => (h u (hu.trans ht)).2.2.1) j i hst
  rw [abs_of_nonneg h₁,abs_of_nonneg h₂] at hh
  unfold liftedForce Radial.gap at *
  linarith

/-- If the total force weight differs from minus two, bounded driving
noise implies uniform bounds for every lifted force coordinate on a
finite prefix, even when the cut reaches a continuation threshold. -/
theorem rawPrefix_force_bound {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hρ : a.total ≠ -2)
    {t : ℝ≥0} (ht : t ≤ T) (i : a.Idx) :
    |liftedForce a R i t| ≤
      (2*π+ (∑ j : a.Idx,|a.ρ j/2| *(2*π))+
        |z.1+Real.sqrt q*B t+q*μ*t+(∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j))|) /
        |1+a.total/2| := by
  have hgap := (ordered_cut_iff a R t).1 (h t ht).1
  have hg (j : a.Idx) : |liftedForce a R j t-liftedForce a R i t| ≤2*π := by
    have hji := hgap.2 j
    have hii := hgap.2 i
    unfold liftedForce Radial.gap at *
    exact abs_le.2 ⟨by linarith [hji.1,hii.2],by linarith [hji.2,hii.1]⟩
  let E := ∑ j : a.Idx,(a.ρ j/2)*(liftedForce a R j t-liftedForce a R i t)
  let C := z.1+Real.sqrt q*B t+q*μ*t+(∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j))
  have he : |E| ≤∑ j : a.Idx,|a.ρ j/2| *(2*π) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _))
  have hE : (1+a.total/2)*liftedForce a R i t=R.gap a i t + (-E+C) := by
    have hh := rawPrefix_affine_gap h ht i
    change R.gap a i t=(1+a.total/2)*liftedForce a R i t+E-C at hh
    linarith
  have hcoef : 0 < |1+a.total/2| := abs_pos.2 (fun hh => hρ (by linarith))
  apply (le_div_iff₀ hcoef).2
  rw [mul_comm,← abs_mul,hE]
  have hgb : |R.gap a i t| ≤2*π := by rw [abs_of_nonneg (hgap.2 i).1]; exact (hgap.2 i).2
  calc
    |R.gap a i t+(-E+C)| ≤ |R.gap a i t|+|-E+C| := abs_add_le _ _
    _ ≤ 2*π+(|E|+|C|) := by
      have hh := abs_add_le (-E) C
      rw [abs_neg] at hh
      exact add_le_add hgb hh
    _ ≤ _ := by linarith

end IGBlueprint.Lib.N21_1Pair
