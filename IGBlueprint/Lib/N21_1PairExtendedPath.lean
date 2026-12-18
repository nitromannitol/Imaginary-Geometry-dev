import IGBlueprint.Lib.N21_1PairWindowValid
import IGBlueprint.Lib.N21_1PairExtendedWindow

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC

/-- The full original-clock extended pair equations on a finite horizon.
Both gaps have locally integrable reciprocals and zero occupation at zero. -/
structure ExtendedPairPath (q μ l r : ℝ) (R : ℝ → ℝ)
    (B X Y W : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop where
  nonneg : ∀ t ≤ T, 0 ≤ X t ∧ 0 ≤ Y t
  pos : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < X u.toNNReal ∧ 0 < Y u.toNNReal
  intX : IntervalIntegrable (fun u : ℝ => (X u.toNNReal)⁻¹) volume 0 T
  intY : IntervalIntegrable (fun u : ℝ => (Y u.toNNReal)⁻¹) volume 0 T
  eq : ∀ t ≤ T,
    let I := ∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)
    let J := ∫ u in (0:ℝ)..t, 2/Y u.toNNReal+R (Y u.toNNReal)
    X t = X 0+Real.sqrt q*B t+q*μ*t+(1+r/2)*I-l/2*J ∧
    Y t = Y 0-Real.sqrt q*B t-q*μ*t+(1+l/2)*J-r/2*I ∧
    W t = W 0+Real.sqrt q*B t+q*μ*t+r/2*I-l/2*J

/-- Restrict the extended equation and its local integrability to a
smaller deterministic horizon. -/
theorem ExtendedPairPath.restrict {q μ l r : ℝ} {R : ℝ → ℝ} {B X Y W : ℝ≥0 → ℝ}
    {T S : ℝ≥0} (h : ExtendedPairPath q μ l r R B X Y W T) (hS : S ≤ T) :
    ExtendedPairPath q μ l r R B X Y W S := by
  have hsub : uIcc (0:ℝ) (S:ℝ) ⊆ uIcc 0 (T:ℝ) := by
    rw [uIcc_of_le (show 0 ≤ (S:ℝ) from S.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 hS)
  exact ⟨fun t ht => h.nonneg t (ht.trans hS),
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hS)) le_rfl) h.pos,
    h.intX.mono_set hsub,h.intY.mono_set hsub,fun t ht => h.eq t (ht.trans hS)⟩

/-- If the extended large-gap coordinate never reaches the lower
threshold, its truncated drift is the actual extended cotangent. -/
theorem extendedPairPath_of_left_window {q μ l r : ℝ} {T : ℝ≥0}
    {R c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : ∀ y ≥ ε, c y = 2/y+R y)
    {B X Y W : ℝ≥0 → ℝ} (hYc : Continuous Y)
    (hX : ∀ t, 0 ≤ X t) (hY : ∀ t ≤ T, ε ≤ Y t)
    (hXi : IntervalIntegrable (fun u : ℝ => (X u.toNNReal)⁻¹) volume 0 T)
    (hXp : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < X u.toNNReal)
    (he : ∀ t ≤ T,
      let I := ∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)
      let J := ∫ u in (0:ℝ)..t, c (Y u.toNNReal)
      X t = X 0+Real.sqrt q*B t+q*μ*t+(1+r/2)*I-l/2*J ∧
      Y t = Y 0-Real.sqrt q*B t-q*μ*t+(1+l/2)*J-r/2*I ∧
      W t = W 0+Real.sqrt q*B t+q*μ*t+r/2*I-l/2*J) :
    ExtendedPairPath q μ l r R B X Y W T := by
  have hYp (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) : 0 < Y u.toNNReal :=
    hε.trans_le (hY _ (Real.toNNReal_le_iff_le_coe.2 hu.2))
  refine ⟨fun t ht => ⟨hX t,hε.le.trans (hY t ht)⟩,?_,hXi,?_,?_⟩
  · filter_upwards [hXp,ae_restrict_mem measurableSet_Icc] with u hp hu
    exact ⟨hp,hYp u hu⟩
  · exact (((hYc.comp continuous_real_toNNReal).continuousOn).inv₀
      (fun u hu => (hYp u hu).ne')).intervalIntegrable_of_Icc T.2
  · intro t ht
    have hJ : (∫ u in (0:ℝ)..t, c (Y u.toNNReal)) = ∫ u in (0:ℝ)..t, 2/Y u.toNNReal+R (Y u.toNNReal) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      exact hc _ (hY _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
    have hh := he t ht
    dsimp only at hh ⊢
    rwa [hJ] at hh

/-- Swapping the two gap coordinates and negating both the driving noise
and driver interchanges the two force weights. -/
theorem ExtendedPairPath.reflect {q μ l r : ℝ} {R : ℝ → ℝ}
    {B X Y W : ℝ≥0 → ℝ} {T : ℝ≥0} (h : ExtendedPairPath q μ l r R B X Y W T) :
    ExtendedPairPath q (-μ) r l R (-B) Y X (-W) T := by
  refine ⟨fun t ht => ⟨(h.nonneg t ht).2,(h.nonneg t ht).1⟩,
    h.pos.mono fun _ hu => ⟨hu.2,hu.1⟩,h.intY,h.intX,?_⟩
  intro t ht
  obtain ⟨hx,hy,hw⟩ := h.eq t ht
  dsimp only at hx hy hw ⊢
  simp only [Pi.neg_apply]
  constructor
  · rw [hy]; ring
  constructor
  · rw [hx]; ring
  · rw [hw]; ring

/-- Equality on the finite horizon suffices for the extended equation,
irrespective of the continuation of either path afterwards. -/
theorem ExtendedPairPath.congr {q μ l r : ℝ} {R : ℝ → ℝ}
    {B X Y W X' Y' W' : ℝ≥0 → ℝ} {T : ℝ≥0}
    (h : ExtendedPairPath q μ l r R B X Y W T)
    (hx : ∀ t ≤ T, X t = X' t) (hy : ∀ t ≤ T, Y t = Y' t) (hw : ∀ t ≤ T, W t = W' t) :
    ExtendedPairPath q μ l r R B X' Y' W' T := by
  have hx' (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) := hx u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
  have hy' (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) := hy u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
  refine ⟨fun t ht => by rw [← hx t ht,← hy t ht]; exact h.nonneg t ht,?_,?_,?_,?_⟩
  · filter_upwards [h.pos,ae_restrict_mem measurableSet_Icc] with u hu hmem
    rw [← hx' u hmem,← hy' u hmem]
    exact hu
  · apply h.intX.congr
    intro u hu
    rw [uIoc_of_le (show 0 ≤ (T:ℝ) from T.2)] at hu
    exact congrArg (fun x : ℝ => x⁻¹) (hx' u ⟨hu.1.le,hu.2⟩)
  · apply h.intY.congr
    intro u hu
    rw [uIoc_of_le (show 0 ≤ (T:ℝ) from T.2)] at hu
    exact congrArg (fun x : ℝ => x⁻¹) (hy' u ⟨hu.1.le,hu.2⟩)
  · intro t ht
    have hI : (∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)) =
        ∫ u in (0:ℝ)..t, 2/X' u.toNNReal+R (X' u.toNNReal) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      exact congrArg (fun x => 2/x+R x) (hx u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
    have hJ : (∫ u in (0:ℝ)..t, 2/Y u.toNNReal+R (Y u.toNNReal)) =
        ∫ u in (0:ℝ)..t, 2/Y' u.toNNReal+R (Y' u.toNNReal) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      exact congrArg (fun x => 2/x+R x) (hy u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
    have hh := h.eq t ht
    dsimp only at hh ⊢
    rw [hI,hJ,hx t ht,hy t ht,hw t ht,hx 0 bot_le,hy 0 bot_le,hw 0 bot_le] at hh
    exact hh

/-- On every smaller horizon the width is nondecreasing and grows with
the indicated quadratic lower bound. -/
theorem ExtendedPairPath.width_growth {q μ l r : ℝ} {R : ℝ → ℝ}
    {B X Y W : ℝ≥0 → ℝ} {T : ℝ≥0} (h : ExtendedPairPath q μ l r R B X Y W T)
    (hXc : Continuous X) (hYc : Continuous Y) (hRc : Continuous R)
    (hR : ∀ x > 0, 1/x ≤ 2/x+R x) (t : ℝ≥0) (ht : t ≤ T) :
    (X 0+Y 0)^2+8*(t:ℝ) ≤ (X t+Y t)^2 ∧ X 0+Y 0 ≤ X t+Y t := by
  let g (u : ℝ) := (2/X u.toNNReal+R (X u.toNNReal))+(2/Y u.toNNReal+R (Y u.toNNReal))
  have hsub (s : ℝ≥0) (hs : s ≤ T) : uIcc (0:ℝ) (s:ℝ) ⊆ uIcc 0 (T:ℝ) := by
    rw [uIcc_of_le (show 0 ≤ (s:ℝ) from s.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs)
  have hix (s : ℝ≥0) (hs : s ≤ T) : IntervalIntegrable (fun u : ℝ => 2/X u.toNNReal+R (X u.toNNReal)) volume 0 s := by
    simp only [div_eq_mul_inv]
    exact ((h.intX.mono_set (hsub s hs)).const_mul _).add
      ((hRc.comp (hXc.comp continuous_real_toNNReal)).intervalIntegrable _ _)
  have hiy (s : ℝ≥0) (hs : s ≤ T) : IntervalIntegrable (fun u : ℝ => 2/Y u.toNNReal+R (Y u.toNNReal)) volume 0 s := by
    simp only [div_eq_mul_inv]
    exact ((h.intY.mono_set (hsub s hs)).const_mul _).add
      ((hRc.comp (hYc.comp continuous_real_toNNReal)).intervalIntegrable _ _)
  have hprim : IsPrim (fun u : ℝ => X (min u.toNNReal t)+Y (min u.toNNReal t)) (cutAt t (posDens g)) := by
    apply isPrim_stopPath_local (F := fun s => X s+Y s) ((hix t ht).add (hiy t ht))
    intro s hs
    obtain ⟨hx,hy,-⟩ := h.eq s (hs.trans ht)
    rw [intervalIntegral.integral_add (hix s (hs.trans ht)) (hiy s (hs.trans ht)),hx,hy]
    ring
  have hpos : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), 0 < X (min u.toNNReal t) ∧ 0 < Y (min u.toNNReal t) ∧
        cutAt t (posDens g) u = (2/X (min u.toNNReal t)+R (X (min u.toNNReal t)))+
          (2/Y (min u.toNNReal t)+R (Y (min u.toNNReal t))) := by
    have hpo := ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)) le_rfl) h.pos
    have hn0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    have hn1 : ∀ᵐ u : ℝ ∂volume, u ≠ (t:ℝ) := by rw [ae_iff]; simp
    have hn := hn0.and hn1
    filter_upwards [hpo,ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hn] with u hu hm hne
    have h₀ := lt_of_le_of_ne hm.1 hne.1.symm
    have h₁ := lt_of_le_of_ne hm.2 hne.2
    simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hm.2),cutAt,posDens,h₀,h₁,if_true,g]
    exact ⟨hu.1,hu.2,trivial⟩
  have hh := extended_width_growth (a := 0) (b := (t:ℝ)) t.2 hR hprim hpos
  simpa only [Real.toNNReal_zero,Real.toNNReal_coe,min_eq_left (zero_le : (0:ℝ≥0) ≤ t),min_self,sub_zero] using hh

end IGBlueprint.Lib.N21_1Pair
