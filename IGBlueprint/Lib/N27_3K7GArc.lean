import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.N29_5FinUnif

/-!
# Node 27.3, piece K7G: a curve which stays near an arc and reaches its end

`injOn_of_local`: a continuous real function which is locally injective on an interval is injective.
`arc_reach`: a curve which, before a fixed time, comes close to the end of a compact set while it stays near this
set, reaches the end inside the set. `fol_of_reach`: a locally injective curve inside a simple arc, from
its start to its end, follows the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3K7G

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {s u t v E : ℝ} {α β : ℝ → ℂ}

/-- Local injectivity on an interval gives injectivity for real functions. -/
theorem injOn_of_local {g : ℝ → ℝ} (hc : ContinuousOn g (Icc s u))
    (hl : ∀ x ∈ Icc s u, ∃ d > 0, InjOn g (Icc s u ∩ Icc (x - d) (x + d))) : InjOn g (Icc s u) := by
  have key : ∀ x ∈ Icc s u, ∀ y ∈ Icc s u, x < y → g x ≠ g y := by
    intro x hx y hy hxy he
    have hsub : Icc x y ⊆ Icc s u := Icc_subset_Icc hx.1 hy.2
    obtain ⟨c, hcm, hex⟩ := exists_Ioo_extr_on_Icc hxy (hc.mono hsub) he
    obtain ⟨d, hd, hi⟩ := hl c (hsub (Ioo_subset_Icc_self hcm))
    set d' := min d (min (c - x) (y - c)) with hd'
    have h0 : 0 < d' := lt_min hd (lt_min (by linarith [hcm.1]) (by linarith [hcm.2]))
    have h1 : d' ≤ d := min_le_left _ _
    have h2 : d' ≤ c - x := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : d' ≤ y - c := (min_le_right _ _).trans (min_le_right _ _)
    have hJ : Icc (c - d') (c + d') ⊆ Icc x y := Icc_subset_Icc (by linarith) (by linarith)
    have hi' : InjOn g (Icc (c - d') (c + d')) := hi.mono (subset_inter (hJ.trans hsub)
      (Icc_subset_Icc (by linarith) (by linarith)))
    have hle : c - d' ≤ c + d' := by linarith
    have m0 : c ∈ Icc (c - d') (c + d') := ⟨by linarith, by linarith⟩
    have m1 : c - d' ∈ Icc (c - d') (c + d') := ⟨le_rfl, hle⟩
    have m2 : c + d' ∈ Icc (c - d') (c + d') := ⟨hle, le_rfl⟩
    have l1 : c - d' < c := by linarith
    have l2 : c < c + d' := by linarith
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hle ((hc.mono hsub).mono hJ) hi' with hm | hm
    · rcases hex with h | h
      · exact absurd (h (hJ m1)) (not_le.2 (hm m1 m0 l1))
      · exact absurd (h (hJ m2)) (not_le.2 (hm m0 m2 l2))
    · rcases hex with h | h
      · exact absurd (h (hJ m2)) (not_le.2 (hm m0 m2 l2))
      · exact absurd (h (hJ m1)) (not_le.2 (hm m1 m0 l1))
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact absurd he (key x hx y hy h)
  · exact h
  · exact absurd he.symm (key y hy x hx h)

/-- **A curve near a compact set reaches a point of it inside the set.** -/
theorem arc_reach {A : Set ℂ} (hA : IsCompact A) {e : ℂ} (hc : ContinuousOn β (Icc t E))
    (h : ∀ δ > 0, ∃ x ∈ Icc t E, β x ∈ ball e δ ∧ ∀ y ∈ Icc t x, β y ∈ thickening δ A) :
    ∃ x ∈ Icc t E, β x = e ∧ ∀ y ∈ Icc t x, β y ∈ A := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose x hx h1 h2 using fun n : ℕ => h _ (hpos n)
  obtain ⟨x₀, hx₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  have h0 : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hb : ∀ y ∈ Icc t E, ContinuousWithinAt β (Icc t E) y := fun y hy => hc y hy
  have hlim' : Tendsto (fun n => β (x (φ n))) atTop (𝓝 (β x₀)) :=
    (hb x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hx (φ n)⟩)
  have hend : β x₀ = e := by
    refine tendsto_nhds_unique hlim' (tendsto_iff_dist_tendsto_zero.2 ?_)
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (h1 (φ n))).le) h0
  have hne : A.Nonempty := by
    obtain ⟨z, hz, -⟩ := mem_thickening_iff.1 (h2 0 t ⟨le_rfl, (hx 0).1⟩)
    exact ⟨z, hz⟩
  have hcl : ∀ y, (∀ᶠ n in atTop, β y ∈ thickening (1 / (((φ n : ℕ) : ℝ) + 1)) A) → β y ∈ A := by
    intro y hy
    rw [← hA.isClosed.closure_eq, mem_closure_iff_infDist_zero hne]
    refine le_antisymm (ge_of_tendsto h0 (hy.mono fun n hn => ?_)) infDist_nonneg
    obtain ⟨z, hz, h3⟩ := mem_thickening_iff.1 hn
    exact (infDist_le_dist_of_mem hz).trans h3.le
  have hin : ∀ y ∈ Icc t E, y < x₀ → β y ∈ A := fun y hy hyx =>
    hcl y ((hlim.eventually (lt_mem_nhds hyx)).mono fun n hn => h2 (φ n) y ⟨hy.1, le_of_lt hn⟩)
  refine ⟨x₀, hx₀, hend, fun y hy => ?_⟩
  rcases hy.2.eq_or_lt with rfl | hyx
  · -- the end point is a limit of points near `A`
    have h3 : β y ∈ closure A := by
      rw [mem_closure_iff_infDist_zero hne]
      refine le_antisymm (ge_of_tendsto (f := fun n => 1 / (((φ n : ℕ) : ℝ) + 1) +
        dist (β y) (β (x (φ n)))) (x := atTop) ?_ (Eventually.of_forall fun n => ?_)) infDist_nonneg
      · have h4 : Tendsto (fun n => dist (β y) (β (x (φ n)))) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := β y)).dist hlim'
        simpa using h0.add h4
      · obtain ⟨z, hz, h5⟩ := mem_thickening_iff.1 (h2 (φ n) (x (φ n)) ⟨(hx _).1, le_rfl⟩)
        have h6 := infDist_le_dist_of_mem (x := β y) hz
        have h7 := dist_triangle (β y) (β (x (φ n))) z
        linarith
    rwa [hA.isClosed.closure_eq] at h3
  · exact hin y ⟨hy.1, hy.2.trans hx₀.2⟩ hyx

/-- **A locally injective curve inside a simple arc, from its start to its end, follows the arc.** -/
theorem fol_of_reach (hsu : s < u) (ca : ContinuousOn α (Icc s u)) (ia : InjOn α (Icc s u)) (htv : t ≤ v)
    (cb : ContinuousOn β (Icc t v)) (hl : ∀ x ∈ Icc t v, ∃ d > 0, InjOn β (Icc (x - d) (x + d)))
    (h0 : α s = β t) (h1 : β v = α u) (hin : ∀ y ∈ Icc t v, β y ∈ α '' Icc s u) :
    InjOn β (Icc t v) ∧ ∃ σ, σ s = t ∧ σ u = v ∧ Fol α β s u σ := by
  -- the clock of the second curve on the arc
  set g : ℝ → ℝ := fun y => Function.invFunOn α (Icc s u) (β y) with hg
  have hgm : ∀ y ∈ Icc t v, g y ∈ Icc s u ∧ α (g y) = β y := fun y hy =>
    ⟨Function.invFunOn_mem (hin y hy), Function.invFunOn_eq (hin y hy)⟩
  have hgc : ContinuousOn g (Icc t v) :=
    (N29_5Fin.continuousOn_invFunOn isCompact_Icc ca ia).comp cb hin
  have hgi : InjOn g (Icc t v) := by
    refine injOn_of_local hgc fun x hx => ?_
    obtain ⟨d, hd, hi⟩ := hl x hx
    refine ⟨d, hd, fun y hy y' hy' he => hi hy.2 hy'.2 ?_⟩
    rw [← (hgm y hy.1).2, ← (hgm y' hy'.1).2, he]
  have ib : InjOn β (Icc t v) := fun y hy y' hy' he => hgi hy hy' (by rw [hg]; simp only [he])
  have g0 : g t = s := ia (hgm t ⟨le_rfl, htv⟩).1 ⟨le_rfl, hsu.le⟩ (by rw [(hgm t ⟨le_rfl, htv⟩).2, h0])
  have g1 : g v = u := ia (hgm v ⟨htv, le_rfl⟩).1 ⟨hsu.le, le_rfl⟩ (by rw [(hgm v ⟨htv, le_rfl⟩).2, h1])
  obtain ⟨σ, h2, h3, h4, h5, h6⟩ := follow_of_subset hsu htv ca cb ia ib h0 fun r hr => by
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc htv hgc (by rw [g0, g1]; exact hr)
    exact ⟨y, hy, (hgm y hy).2.symm⟩
  have h7 : σ u = v := by
    refine ib ⟨?_, h5⟩ ⟨htv, le_rfl⟩ (by rw [h6 u ⟨hsu.le, le_rfl⟩, h1])
    rw [← h4]; exact h3.monotoneOn ⟨le_rfl, hsu.le⟩ ⟨hsu.le, le_rfl⟩ hsu.le
  exact ⟨ib, σ, h4, h7, h2, h3, h6⟩

end IGBlueprint.Lib.N27_3K7G
