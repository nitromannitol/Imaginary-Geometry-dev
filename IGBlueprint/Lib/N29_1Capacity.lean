import IGBlueprint.Lib.N29_1Y
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N29_1Fresh

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- A generated ray cannot spend a nondegenerate interval retracing its past. -/
theorem not_retrace {e : PlaneRay} (he : e.generated) {a b : ℝ} (hab : a < b) :
    ¬ e.η '' Icc a b ⊆ e.trace a := by
  intro hold
  have htrace : e.trace b = e.trace a := by
    apply Subset.antisymm
    · intro z hz
      rcases mem_insert_iff.1 hz with rfl | ⟨s, hs, rfl⟩
      · exact N24_5Ray.zero_mem_trace e a
      · rcases le_or_gt s a with hsa | hsa
        · exact mem_insert_of_mem _ ⟨s, hsa, rfl⟩
        · exact hold ⟨s, ⟨hsa.le, hs⟩, rfl⟩
    · exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hab.le))
  have ha := (N24_5Ray.atTip_of_generated he a).1
  have hb := (N24_5Ray.atTip_of_generated he b).1
  rw [htrace] at hb
  have h := N24_5Ray.exp_le_of_reciprocalDisk (N24_5Ray.zero_mem_trace e a) ha hb
  rw [Real.exp_le_exp] at h
  linarith

private theorem continuousOn_time {f : ℝ → ℂ} (hf : ProperLine f) :
    ContinuousOn (Function.invFun f) (range f) := by
  rintro _ ⟨s, rfl⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsep⟩ := hf.exists_sep s hε
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨t, rfl⟩ ht
  rw [Function.leftInverse_invFun hf.inj t, Function.leftInverse_invFun hf.inj s, Real.dist_eq]
  exact lt_of_not_ge fun h => (not_le_of_gt ht) (by simpa [dist_eq_norm] using hsep t h)

/-- Two pointwise distinct lifts of the same generated ray cannot share a nondegenerate arc.
On a common arc, the local time correspondence has a strict gap. Its later traversal would
then spend an interval in the earlier trace. -/
theorem no_runAlong_of_same_projection {e : PlaneRay} (he : e.generated) {f g : ℝ → ℂ}
    (hf : ProperLine f) (hg : Continuous g) (hgi : Function.Injective g)
    (hfexp : ∀ s, Complex.exp (f s) = e.η s) (hgexp : ∀ s, Complex.exp (g s) = e.η s)
    (hfg : ∀ s, f s ≠ g s) {a b : ℝ} (hab : a < b) :
    ¬ g '' Icc a b ⊆ range f := by
  intro hsub
  let R := Function.invFun f ∘ g
  have hgR : MapsTo g (Icc a b) (range f) := fun s hs => hsub ⟨s, hs, rfl⟩
  have hR : ContinuousOn R (Icc a b) := (continuousOn_time hf).comp hg.continuousOn hgR
  have hpos : ∀ s ∈ Icc a b, f (R s) = g s := fun s hs => Function.invFun_eq (hgR hs)
  have hη : ∀ s ∈ Icc a b, e.η (R s) = e.η s := by
    intro s hs
    rw [← hfexp, hpos s hs, hgexp]
  have hneq : ∀ s ∈ Icc a b, R s ≠ s := by
    intro s hs h
    exact hfg s (by simpa only [h] using hpos s hs)
  let m := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hm : m ∈ Icc a b := ⟨ham.le, hmb.le⟩
  have near (P : ℝ → Prop) (hP : ∀ᶠ s in 𝓝[Icc a b] m, P s) :
      ∃ v > m, Icc m v ⊆ Icc a b ∧ ∀ s ∈ Icc m v, P s := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hP)
    let v := min (m + δ / 2) b
    have hmv : m < v := lt_min (by linarith) hmb
    have hsub' : Icc m v ⊆ Icc a b := Icc_subset_Icc ham.le (min_le_right _ _)
    refine ⟨v, hmv, hsub', fun s hs => hball ?_ (hsub' hs)⟩
    rw [Real.dist_eq, abs_lt]
    have hv : v ≤ m + δ / 2 := min_le_left _ _
    constructor <;> linarith [hs.1, hs.2]
  let c := (R m + m) / 2
  rcases lt_or_gt_of_ne (hneq m hm) with hlt | hgt
  · have hRc : R m < c := by dsimp [c]; linarith
    have hcm : c < m := by dsimp [c]; linarith
    have hevent : ∀ᶠ s in 𝓝[Icc a b] m, R s < c := (hR m hm).eventually (Iio_mem_nhds hRc)
    obtain ⟨v, hv, hvsub, hvR⟩ := near _ hevent
    apply not_retrace he hv
    rintro _ ⟨s, hs, rfl⟩
    exact mem_insert_of_mem _ ⟨R s, ((hvR s hs).trans hcm).le, hη s (hvsub hs)⟩
  · have hmc : m < c := by dsimp [c]; linarith
    have hcR : c < R m := by dsimp [c]; linarith
    have hnear : ∀ᶠ s in 𝓝[Icc a b] m, s < c ∧ c < R s :=
      ((eventually_lt_nhds hmc).filter_mono nhdsWithin_le_nhds).and
        ((hR m hm).eventually (Ioi_mem_nhds hcR))
    obtain ⟨v, hv, hvsub, hvR⟩ := near _ hnear
    have hne : R m ≠ R v := fun h => hv.ne (hgi (by
      rw [← hpos m hm, ← hpos v (hvsub (right_mem_Icc.2 hv.le)), h]))
    have hc : c < min (R m) (R v) := lt_min hcR (hvR v (right_mem_Icc.2 hv.le)).2
    have hcover : Icc (min (R m) (R v)) (max (R m) (R v)) ⊆ R '' Icc m v := by
      rcases le_total (R m) (R v) with h | h
      · simpa [min_eq_left h, max_eq_right h] using intermediate_value_Icc hv.le (hR.mono hvsub)
      · simpa [min_eq_right h, max_eq_left h] using intermediate_value_Icc' hv.le (hR.mono hvsub)
    apply not_retrace he (min_lt_max.mpr hne)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hcover hs
    exact mem_insert_of_mem _ ⟨t, ((hvR t ht).1.trans hc).le, (hη t (hvsub ht)).symm⟩

/-- Distinct deck translates of a proper lift of a generated ray share no open arc. -/
theorem no_runAlong_deck {e : PlaneRay} (he : e.generated) {f : ℝ → ℂ}
    (hf : ProperLine f) (hfexp : ∀ s, Complex.exp (f s) = e.η s)
    {j : ℤ} (hj : j ≠ 0) {a b : ℝ} (hab : a < b) :
    ¬ (deck j ∘ f) '' Icc a b ⊆ range f := by
  refine no_runAlong_of_same_projection he hf (hf.cont.add continuous_const)
    (fun _ _ h => hf.inj (add_right_cancel h)) hfexp (fun s => (exp_deck j (f s)).trans (hfexp s))
    ?_ hab
  intro s h
  have hturn : (fullTurn : ℂ) ≠ 0 := by
    exact_mod_cast (show fullTurn ≠ 0 by unfold fullTurn; positivity)
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  have hz : f s + 0 = f s + (fullTurn : ℂ) * j * Complex.I := by simpa [deck] using h
  exact mul_ne_zero (mul_ne_zero hturn hjC) Complex.I_ne_zero (add_left_cancel hz).symm

end IGBlueprint.Lib.N29_1
