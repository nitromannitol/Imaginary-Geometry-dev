import IGBlueprint.Lib.N30_1EnclosingLoops
import IGBlueprint.Lib.N30_1Disk

/-! Compact truncation around arbitrarily early enclosing loops.
For a chosen exterior face of finitely many stopped traversals,
the erased initial tails lie within retained loops and do not
alter that face. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)

namespace IGBlueprint.Lib.N30_1EarlyLoopReduction

/-- A point beyond a closed ball containing a Jordan loop belongs
to the unbounded side of that loop. -/
theorem mem_jordanOut_of_far {J : Set ℂ} {a z : ℂ} {r : ℝ}
    (hJ : J ⊆ closedBall a r) (hz : r < ‖z-a‖) (hza : z ≠ a) :
    z ∈ jordanOut J := by
  have hzJ : z ∉ J := fun h => hz.not_ge (by simpa only [mem_closedBall,dist_eq_norm] using hJ h)
  let L := (fun t : ℝ => a+(t : ℂ)*(z-a)) '' Ici 1
  have hLpre : IsPreconnected L := isPreconnected_Ici.image _ (by fun_prop)
  have hzL : z ∈ L := ⟨1,mem_Ici.2 le_rfl,by simp⟩
  have hLsub : L ⊆ Jᶜ := by
    rintro _ ⟨t,ht,rfl⟩ he
    have h := hJ he
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht)] at h
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (z-a))]
  have hLcomp := hLpre.subset_connectedComponentIn hzL hLsub
  refine ⟨hzJ,?_⟩
  intro hb
  obtain ⟨R,hR⟩ := hb.subset_closedBall a
  have hh : 0 < ‖z-a‖ := norm_pos_iff.2
    (fun h => hza (sub_eq_zero.1 h))
  obtain ⟨t,ht⟩ := exists_gt (max 1 (R/‖z-a‖))
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht.le
  have htm : a+(t : ℂ)*(z-a) ∈ L := ⟨t,ht1,rfl⟩
  have h := hR (hLcomp htm)
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans ht1)] at h
  have hlt : R < t*‖z-a‖ := (div_lt_iff₀ hh).1 ((le_max_right _ _).trans_lt ht)
  exact hlt.not_ge h

/-- A finite family whose paths converge to their seeds and carry
arbitrarily early Jordan loops enclosing those seeds can be replaced
by compact real-clock intervals for the purpose of any chosen face
of the complement. -/
theorem exists_compact_truncation {m : ℕ} (seed : Fin m → ℂ)
    (η : Fin m → ℝ → ℂ) (t : Fin m → ℝ)
    (hTail : ∀ i, Tendsto (η i) atBot (𝓝 (seed i)))
    (hLoop : ∀ i T, ∃ u v : ℝ, u < v ∧ v ≤ T ∧
      IsJordanCurve (η i '' Icc u v) ∧ seed i ∈ jordanIn (η i '' Icc u v))
    {V : Set ℂ} {z : ℂ} (hz : z ∈ V \ ⋃ i, insert (seed i) (η i '' Iic (t i))) :
    ∃ s : Fin m → ℝ, (∀ i, s i < t i) ∧
      connectedComponentIn (V \ ⋃ i, insert (seed i) (η i '' Iic (t i))) z =
        connectedComponentIn (V \ ⋃ i, η i '' Icc (s i) (t i)) z := by
  let K := ⋃ i, insert (seed i) (η i '' Iic (t i))
  have hFar (i : Fin m) : z ≠ seed i := fun h =>
    hz.2 (mem_iUnion.2 ⟨i,Or.inl h⟩)
  have hchoose (i : Fin m) :
      ∃ s u v : ℝ, s < u ∧ u < v ∧ v ≤ t i ∧
        IsJordanCurve (η i '' Icc u v) ∧
        seed i ∈ jordanIn (η i '' Icc u v) ∧
        z ∈ jordanOut (η i '' Icc u v) ∧
        ∀ q ≤ s, η i q ∈ jordanIn (η i '' Icc u v) := by
    let r := ‖z-seed i‖ / 2
    have hr0 : 0 < ‖z-seed i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hFar i))
    have hr : 0 < r := div_pos hr0 (by norm_num)
    have hrz : r < ‖z-seed i‖ := by dsimp [r]; linarith
    obtain ⟨T,hT⟩ := eventually_atBot.1 ((hTail i).eventually (ball_mem_nhds (seed i) hr))
    obtain ⟨u,v,huv,hv,hJ,hseed⟩ := hLoop i (min T (t i))
    have hJD : η i '' Icc u v ⊆ closedBall (seed i) r := by
      rintro _ ⟨q,hq,rfl⟩
      exact ball_subset_closedBall (hT q (hq.2.trans (hv.trans (min_le_left _ _))))
    have hout := mem_jordanOut_of_far hJD hrz (hFar i)
    have hInsideOpen := (JordanSides hJ).1
    obtain ⟨T',hT'⟩ := eventually_atBot.1 ((hTail i).eventually (hInsideOpen.mem_nhds hseed))
    let s := min T' (u-1)
    have hs : s < u := (min_le_right _ _).trans_lt (sub_lt_self _ one_pos)
    refine ⟨s,u,v,hs,huv,hv.trans (min_le_right _ _),hJ,hseed,hout,fun q hq => ?_⟩
    exact hT' q (hq.trans (min_le_left _ _))
  choose s u v hs huv hvt hJ hseed hout hinside using hchoose
  let K' := ⋃ i, η i '' Icc (s i) (t i)
  let J := fun i => η i '' Icc (u i) (v i)
  have hkeep : K' ⊆ K := by
    rintro p hp
    obtain ⟨i,⟨q,hq,rfl⟩⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i,Or.inr ⟨q,hq.2,rfl⟩⟩
  have hloops (i : Fin m) : J i ⊆ K' := by
    rintro _ ⟨q,hq,rfl⟩
    exact mem_iUnion.2 ⟨i,⟨q,⟨(hs i).le.trans hq.1,hq.2.trans (hvt i)⟩,rfl⟩⟩
  have hremoved : K \ K' ⊆ ⋃ i, jordanIn (J i) := by
    rintro p ⟨hp,hp'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.1 hp
    rcases hi with rfl | ⟨q,hq,rfl⟩
    · exact mem_iUnion.2 ⟨i,hseed i⟩
    · have hq' : q ≤ s i := by
        by_contra! h
        exact hp' (mem_iUnion.2 ⟨i,⟨q,⟨h.le,hq⟩,rfl⟩⟩)
      exact mem_iUnion.2 ⟨i,hinside i q hq'⟩
  exact ⟨s,fun i => (hs i).trans ((huv i).trans_le (hvt i)),
    N30_1EnclosingLoops.connectedComponentIn_eq_of_remove_enclosed J hJ hkeep hloops hremoved
      ⟨hz.1,fun h => hz.2 (hkeep h)⟩ hout⟩

end IGBlueprint.Lib.N30_1EarlyLoopReduction
