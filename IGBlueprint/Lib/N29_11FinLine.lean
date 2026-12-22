import IGBlueprint.Lib.N29_1ChartOrientation
import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.N28_4FinGerm

/-!
# Node 29.11: proper lines and a continuous path in log coordinates

* `down_sub_of_up`, `down_sub_of_down`, `up_sub`: the order of proper lines.
* `exists_run`: a path which runs in a proper line on an interval has a directed or a reversed
  common arc with it.
* `mem_of_mat`: a common tail of the projections is a common tail of the log paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N29_11Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {A B f b : ℝ → ℂ}

/-! ### Order of lines -/

theorem down_sub_of_up (hA : ProperLine A) (hB : ProperLine B)
    (h : range B ⊆ closure (upSet A)) : downSet A ⊆ downSet B := by
  obtain ⟨-, hD, hdis, -, -, hc, -, ⟨Y, hY⟩⟩ := hA.sides
  obtain ⟨hU', hD', hdis', hcov', -, -, -, ⟨Y', hY'⟩⟩ := hB.sides
  have h1 : downSet A ⊆ upSet B ∪ downSet B := by
    rw [hcov']
    exact fun z hz hzB => Set.disjoint_left.1 (hdis.symm.closure_right hD) hz (h hzB)
  rcases hc.subset_or_subset hU' hD' hdis' h1 with h2 | h2
  · exact absurd (hY' _ (min_le_right Y Y'))
      (Set.disjoint_left.1 hdis' (h2 (hY _ (min_le_left Y Y'))))
  · exact h2

theorem up_sub_of_down (hA : ProperLine A) (hB : ProperLine B)
    (h : range A ⊆ closure (downSet B)) : upSet B ⊆ upSet A := by
  obtain ⟨hU, -, hdis, -, hc, -, ⟨Y, hY⟩, -⟩ := hB.sides
  obtain ⟨hU', hD', hdis', hcov', -, -, ⟨Y', hY'⟩, -⟩ := hA.sides
  have h1 : upSet B ⊆ upSet A ∪ downSet A := by
    rw [hcov']
    exact fun z hz hzB => Set.disjoint_left.1 (hdis.closure_right hU) hz (h hzB)
  rcases hc.subset_or_subset hU' hD' hdis' h1 with h2 | h2
  · exact h2
  · exact absurd (h2 (hY _ (le_max_left Y Y')))
      (Set.disjoint_left.1 hdis' (hY' _ (le_max_right Y Y')))

theorem down_sub_of_up_sub (hA : ProperLine A) (hB : ProperLine B)
    (h : upSet B ⊆ upSet A) : downSet A ⊆ downSet B := by
  obtain ⟨-, hD, hdis, -, -, -, -, -⟩ := hA.sides
  obtain ⟨-, -, -, hcov', -, -, -, -⟩ := hB.sides
  have h1 : Disjoint (downSet A) (upSet B) := hdis.symm.mono_right h
  intro z hz
  have h2 : z ∉ range B := fun h3 =>
    Set.disjoint_left.1 (h1.closure_right hD) hz (hB.subset_closure_sides h3).1
  have h3 : z ∈ upSet B ∪ downSet B := by rw [hcov']; exact h2
  exact h3.resolve_left (Set.disjoint_left.1 h1 hz)

theorem up_sub (hA : ProperLine A) (hB : ProperLine B)
    (h : downSet A ⊆ downSet B) : upSet B ⊆ upSet A := by
  obtain ⟨-, -, -, hcov, -, -, -, -⟩ := hA.sides
  obtain ⟨hU, -, hdis, -, -, -, -, -⟩ := hB.sides
  have h1 : Disjoint (upSet B) (downSet A) := hdis.mono_right h
  intro z hz
  have h2 : z ∉ range A := fun h3 =>
    Set.disjoint_left.1 (h1.closure_right hU) hz (hA.subset_closure_sides h3).2
  have h3 : z ∈ upSet A ∪ downSet A := by rw [hcov]; exact h2
  exact h3.resolve_right (Set.disjoint_left.1 h1 hz)

theorem down_sub_of_down (hA : ProperLine A) (hB : ProperLine B)
    (h : range A ⊆ closure (downSet B)) : downSet A ⊆ downSet B :=
  down_sub_of_up_sub hA hB (up_sub_of_down hA hB h)

/-! ### Running along a line -/

/-- The projection of a log path. -/
def prj (z : ℂ) (f : ℝ → ℂ) : ℝ → ℂ := fun t => Complex.exp (f t) + z

/-- A path in a proper line has a common arc with it, directed or reversed. -/
theorem exists_run (hf : ProperLine f) (hb : Continuous b) {z : ℂ}
    (hloc : ∀ t, LocArc (prj z b) t) {u v : ℝ} (huv : u < v) (h : b '' Icc u v ⊆ range f) :
    ∃ t ∈ Icc u v, ∃ s, f s = b t ∧
      (Co (prj z f) (prj z b) s t ∨ Co (prj z f) (neg (prj z b)) s (-t)) := by
  obtain ⟨d, hd, -, hi⟩ := hloc u
  set w := min v (u + d) with hw
  have huw : u < w := lt_min huv (by linarith)
  have hsub : Icc u w ⊆ Icc u v := Icc_subset_Icc le_rfl (min_le_left _ _)
  let R := Function.invFun f ∘ b
  have hR : ∀ r ∈ Icc u w, f (R r) = b r := fun r hr =>
    Function.invFun_eq (h (mem_image_of_mem _ (hsub hr)))
  have hRc : ContinuousOn R (Icc u w) := (N29_1.continuousOn_time hf).comp hb.continuousOn
    fun r hr => h (mem_image_of_mem _ (hsub hr))
  have hRi : InjOn R (Icc u w) := fun p hp q hq he => by
    have h1 : b p = b q := by rw [← hR p hp, ← hR q hq, he]
    refine hi ⟨by linarith [hp.1], hp.2.trans (min_le_right _ _)⟩
      ⟨by linarith [hq.1], hq.2.trans (min_le_right _ _)⟩ ?_
    show Complex.exp (b p) + z = Complex.exp (b q) + z
    rw [h1]
  have hpos : ∀ r ∈ Icc u w, prj z f (R r) = prj z b r := fun r hr => by
    show Complex.exp (f (R r)) + z = _
    rw [hR r hr]; rfl
  rcases hRc.strictMonoOn_of_injOn_Icc' huw.le hRi with hm | hm
  · refine ⟨u, ⟨le_rfl, huv.le⟩, R u, hR u ⟨le_rfl, huw.le⟩, Or.inl (Co.symm ?_)⟩
    exact ⟨w, huw, R, rfl, hRc, hm, hpos⟩
  · refine ⟨w, hsub ⟨huw.le, le_rfl⟩, R w, hR w ⟨huw.le, le_rfl⟩, Or.inr (Co.symm ?_)⟩
    have hn : ∀ r ∈ Icc (-w) (-u), -r ∈ Icc u w := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    refine ⟨-u, by linarith, fun r => R (-r), by simp, hRc.comp continuousOn_neg hn,
      fun p hp q hq hpq => hm (hn q hq) (hn p hp) (by linarith), fun r hr => hpos _ (hn r hr)⟩

/-- If the projections agree from a common point on, so do the log paths. -/
theorem mem_of_mat (hf : Continuous f) (hb : Continuous b) {z : ℂ} {s t : ℝ}
    (h0 : f s = b t) (h : Mat (prj z f) (prj z b) s t) : ∀ r, t ≤ r → b r ∈ range f := by
  obtain ⟨e, he⟩ := h
  have hc1 : Continuous fun r : Ici s => b (e r) := hb.comp (continuous_subtype_val.comp e.continuous)
  have hc2 : Continuous fun r : Ici s => f r := hf.comp continuous_subtype_val
  have hc : PreconnectedSpace (Ici s) := Subtype.preconnectedSpace isPreconnected_Ici
  have h1 : (fun r : Ici s => b (e r)) = fun r : Ici s => f r :=
    Complex.isCoveringMap_exp.eq_of_comp_eq hc1 hc2
      (funext fun r => Subtype.ext (add_right_cancel (b := z) (he r))) ⟨s, self_mem_Ici⟩ (by
        show b (e ⟨s, self_mem_Ici⟩) = f s
        rw [iso_base, h0])
  intro r hr
  refine ⟨e.symm ⟨r, hr⟩, ?_⟩
  have := congrFun h1 (e.symm ⟨r, hr⟩)
  simp only [e.apply_symm_apply] at this
  exact this.symm

end IGBlueprint.Lib.N29_11Fin
