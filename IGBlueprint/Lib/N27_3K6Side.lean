import IGBlueprint.Lib.N27_3K6Left
import IGBlueprint.Lib.N27_3FinSide

/-!
# K6, part B.5: right of the tip in the chart is right of the first prefix

The first prefix `α[0, a]` is continued by the chart image of the vertical ray at the chart point `M` of its tip. This
is a proper curve (`ray_proper`), and the part of the domain to the right of the vertical ray lies in its right side
(`mem_rightSide`). So points close to a chart point `y > M` on the prefix are not on its left in any flattening
(`not_left`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Restart InteractingSLE.Supp9B
open Supp7 Sec7 Sec7.Lemma76F Sec7.Lemma76G

variable {α β : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {x₁ x₂ : ℝ} {a r : ℝ≥0} {φ ψ : ℂ → ℂ} {lift : ℂ → ℝ} {M : ℝ}

/-- The vertical chart ray at `M`. -/
def vert (M : ℝ) (s : ℝ) : ℂ := (M : ℂ) + (s : ℂ) * Complex.I

theorem vert_re (M s : ℝ) : (vert M s).re = M := by simp [vert]
theorem vert_im (M s : ℝ) : (vert M s).im = s := by simp [vert]

/-- The first prefix, continued by the chart image of the vertical ray at its tip. -/
def ray (α : ℝ≥0 → ℂ) (a : ℝ≥0) (ψ : ℂ → ℂ) (M : ℝ) (t : ℝ≥0) : ℂ :=
  if t ≤ a then α t else ψ (vert M ((t : ℝ) - a))

theorem ray_le {t : ℝ≥0} (h : t ≤ a) : ray α a ψ M t = α t := ite_eq_left h

theorem ray_ge (hM : ψ M = α a) {t : ℝ≥0} (h : a ≤ t) : ray α a ψ M t = ψ (vert M ((t : ℝ) - a)) := by
  rcases h.eq_or_lt with rfl | h
  · rw [ray_le le_rfl, ← hM]; simp [vert]
  · exact ite_eq_right h.not_ge

/-- The bounded displacement of the chart and the size of the prefix. -/
theorem exists_bounds (hs : IsSetting α ζ₁ x₁ a β ζ₂ x₂ r φ ψ lift) :
    ∃ C R : ℝ, 0 ≤ C ∧ (∀ w : ℂ, 0 ≤ w.im → ‖ψ w - w‖ ≤ C) ∧ ∀ t ≤ a, ‖α t‖ ≤ R := by
  obtain ⟨C, hC⟩ := hs.disp
  obtain ⟨R, hR⟩ := hs.isCompact₁.isBounded.exists_norm_le
  exact ⟨C, R, (norm_nonneg _).trans (hC 0 (by simp [QuantumZipper.Hbar])), hC,
    fun t ht => hR _ ⟨t, ⟨zero_le, ht⟩, rfl⟩⟩

theorem mem_dom (hs : IsSetting α ζ₁ x₁ a β ζ₂ x₂ r φ ψ lift) {w : ℂ} (hw : 0 < w.im) :
    0 < (ψ w).im ∧ ∀ t ≤ a, ψ w ≠ α t := by
  have h1 := hs.bij.mapsTo (show w ∈ QuantumZipper.H from hw)
  exact ⟨h1.1, fun t ht h => IsSetting.notMem_D_of_mem_K (Or.inl ⟨t, ⟨zero_le, ht⟩, rfl⟩) (h ▸ h1)⟩

/-- The continued prefix is a proper curve. -/
theorem ray_proper (hs : IsSetting α ζ₁ x₁ a β ζ₂ x₂ r φ ψ lift) (hM : ψ M = α a) :
    IsProperCurve (ray α a ψ M) := by
  obtain ⟨C, R, hC0, hC, hR⟩ := exists_bounds hs
  have hv : ∀ {t : ℝ≥0}, a < t → 0 < (vert M ((t : ℝ) - a)).im := fun {t} h => by
    rw [vert_im]; exact sub_pos.2 (NNReal.coe_lt_coe.2 h)
  refine ⟨?_, ?_, fun t => ?_, ?_⟩
  · have hU : (Iic a ∪ Ici a : Set ℝ≥0) = univ := Iic_union_Ici
    rw [← continuousOn_univ, ← hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · refine (hs.hc₁.mono fun t ht => ⟨zero_le, ht⟩).congr fun t ht => ray_le ht
    · have h1 : ContinuousOn (fun t : ℝ≥0 => ψ (vert M ((t : ℝ) - a))) (Ici a) := by
        refine hs.ψc.comp (Continuous.continuousOn ?_) fun t ht => ?_
        · unfold vert; fun_prop
        · show 0 ≤ (vert M ((t : ℝ) - a)).im
          rw [vert_im]; exact sub_nonneg.2 (NNReal.coe_le_coe.2 ht)
      exact h1.congr fun t ht => ray_ge hM ht
  · have key : ∀ {s t : ℝ≥0}, s ≤ a → a < t → ray α a ψ M s ≠ ray α a ψ M t := fun {s t} h1 h2 h => by
      rw [ray_le h1, ray_ge hM h2.le] at h
      exact (mem_dom hs (hv h2)).2 s h1 h.symm
    intro s t h
    rcases le_or_gt s a with h1 | h1 <;> rcases le_or_gt t a with h2 | h2
    · rw [ray_le h1, ray_le h2] at h
      exact hs.hi₁ ⟨zero_le, h1⟩ ⟨zero_le, h2⟩ h
    · exact absurd h (key h1 h2)
    · exact absurd h.symm (key h2 h1)
    · rw [ray_ge hM h1.le, ray_ge hM h2.le] at h
      have h3 := congrArg Complex.im (hs.bij.injOn (hv h1) (hv h2) h)
      rw [vert_im, vert_im] at h3
      exact NNReal.coe_injective (by linarith)
  · rcases le_or_gt t a with h | h
    · rw [ray_le h]; exact hs.im₁ _ ⟨t, ⟨zero_le, h⟩, rfl⟩
    · rw [ray_ge hM h.le]; exact (mem_dom hs (hv h)).1.le
  · have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ) - a - C) atTop atTop := by
      refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ ?_)
      exact NNReal.tendsto_coe_atTop.2 tendsto_id
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [ray_ge hM ht.le]
    have h2 := hC _ (hv ht).le
    have h3 : (t : ℝ) - a ≤ ‖vert M ((t : ℝ) - a)‖ := by
      have := Complex.abs_im_le_norm (vert M ((t : ℝ) - a))
      rw [vert_im] at this
      exact (le_abs_self _).trans this
    have h4 := norm_sub_norm_le (vert M ((t : ℝ) - a)) (ψ (vert M ((t : ℝ) - a)))
    rw [norm_sub_rev] at h4
    linarith

/-- **The part of the domain to the right of the vertical ray is in the right side of the continued prefix.** -/
theorem mem_rightSide (hs : IsSetting α ζ₁ x₁ a β ζ₂ x₂ r φ ψ lift) (hM : ψ M = α a) {w : ℂ} (hw : 0 < w.im)
    (hMw : M < w.re) : ψ w ∈ rightSide (ray α a ψ M) := by
  obtain ⟨C, R, hC0, hC, hR⟩ := exists_bounds hs
  set γ := ray α a ψ M with hγ
  have h0 : γ 0 = α 0 := ray_le zero_le
  have h0i : (γ 0).im = 0 := by rw [h0]; exact hs.h0₁
  set S := seedRayClosure γ
  -- the three connected pieces
  let A₁ : Set ℂ := {z | 0 < z.im} ∩ {z | M < z.re}
  let A₂ : Set ℂ := {z | max R (M + C) < z.re}
  let A₃ : Set ℂ := {z | (γ 0).re < z.re} ∩ {z | z.im < 0}
  have hA₁ : IsPreconnected (ψ '' A₁) :=
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_gt M)).isPreconnected.image _
      (hs.ψc.mono fun z hz => show 0 ≤ z.im from le_of_lt hz.1)
  have hA₂ : IsPreconnected A₂ := (convex_halfSpace_re_gt _).isPreconnected
  have hA₃ : IsPreconnected A₃ := ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h0R : (γ 0).re ≤ R := by
    rw [h0]; exact (Complex.re_le_norm _).trans (hR 0 zero_le)
  have hd₁ : ψ '' A₁ ⊆ Sᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (⟨t, ht⟩ | ⟨-, h⟩)
    · rcases le_or_gt t a with h | h
      · rw [hγ, ray_le h] at ht
        exact (mem_dom hs hz.1).2 t h ht.symm
      · rw [hγ, ray_ge hM h.le] at ht
        have h1 : (0 : ℝ) < (vert M ((t : ℝ) - a)).im := by
          rw [vert_im]; exact sub_pos.2 (NNReal.coe_lt_coe.2 h)
        have h2 := congrArg Complex.re (hs.bij.injOn h1 hz.1 ht)
        rw [vert_re] at h2
        exact absurd h2 (ne_of_lt hz.2)
    · rw [h0i] at h
      exact absurd (mem_dom hs hz.1).1 (not_lt.2 h)
  have hd₂ : A₂ ⊆ Sᶜ := by
    rintro z hz (⟨t, rfl⟩ | ⟨h, -⟩)
    · have hz' : max R (M + C) < (γ t).re := hz
      rcases le_or_gt t a with h | h
      · rw [hγ, ray_le h] at hz'
        exact absurd ((le_max_left _ _).trans_lt hz') (not_lt.2 ((Complex.re_le_norm _).trans (hR t h)))
      · rw [hγ, ray_ge hM h.le] at hz'
        have h1 : (0 : ℝ) < (vert M ((t : ℝ) - a)).im := by
          rw [vert_im]; exact sub_pos.2 (NNReal.coe_lt_coe.2 h)
        have h2 := (Complex.re_le_norm _).trans (hC _ h1.le)
        rw [Complex.sub_re, vert_re] at h2
        linarith [(le_max_right R (M + C)).trans_lt hz']
    · have hz' : max R (M + C) < z.re := hz
      rw [h] at hz'
      exact absurd ((le_max_left _ _).trans_lt hz') (not_lt.2 h0R)
  have hd₃ : A₃ ⊆ Sᶜ := by
    rintro z hz (⟨t, rfl⟩ | ⟨h, -⟩)
    · exact absurd hz.2 (not_lt.2 ((ray_proper hs hM).2.2.1 t))
    · exact absurd hz.1 (by rw [mem_ofPred_eq, h]; exact lt_irrefl _)
  -- they meet
  set N : ℝ := max R (M + C) + 1 with hN
  have hNR : R < N := (le_max_left _ _).trans_lt (lt_add_one _)
  have hNM : M + C < N := (le_max_right _ _).trans_lt (lt_add_one _)
  have hm₁₂ : (ψ '' A₁ ∩ A₂).Nonempty := by
    let z : ℂ := ((N + C : ℝ) : ℂ) + Complex.I
    have hzi : z.im = 1 := by simp [z]
    have hzr : z.re = N + C := by simp [z]
    refine ⟨ψ z, ⟨z, ⟨by rw [mem_ofPred_eq, hzi]; exact one_pos, by rw [mem_ofPred_eq, hzr]; linarith⟩, rfl⟩, ?_⟩
    have h2 := (Complex.abs_re_le_norm _).trans (hC z (by rw [hzi]; exact zero_le_one))
    rw [Complex.sub_re, hzr] at h2
    show max R (M + C) < (ψ z).re
    linarith [(abs_le.1 h2).1]
  have hm₂₃ : (A₂ ∩ A₃).Nonempty := by
    refine ⟨(N : ℂ) - Complex.I, ?_, ?_, ?_⟩
    · show max R (M + C) < _
      simp [hN]
    · show (γ 0).re < _
      simpa using h0R.trans_lt hNR
    · show _ < (0 : ℝ)
      simp
  have hU : IsPreconnected (ψ '' A₁ ∪ (A₂ ∪ A₃)) :=
    hA₁.union' (hm₁₂.mono (inter_subset_inter_right _ subset_union_left)) (hA₂.union' hm₂₃ hA₃)
  refine hU.subset_connectedComponentIn (Or.inr (Or.inr ⟨?_, ?_⟩)) ?_ (Or.inl ⟨w, ⟨hw, hMw⟩, rfl⟩)
  · simp
  · simp [h0i]
  · exact union_subset hd₁ (union_subset hd₂ hd₃)

/-- **Right of the tip in the chart is not left in the plane.** -/
theorem not_left (hs : IsSetting α ζ₁ x₁ a β ζ₂ x₂ r φ ψ lift) (hM : ψ M = α a) {u : ℝ≥0} (hu0 : 0 < u)
    (hua : u < a) {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {d : ℝ} (hF : PairLift univ F L)
    (hS : Straight F (realTime α) u d) :
    ∀ᶠ z in 𝓝 (α u), ∀ w : ℂ, 0 < w.im → M < w.re → ψ w = z → (F z).im ≤ 0 := by
  set γ := ray α a ψ M with hγdef
  have hγ : IsProperCurve γ := ray_proper hs hM
  have h0 : γ 0 = α 0 := ray_le zero_le
  have h0i : (γ 0).im = 0 := by rw [h0]; exact hs.h0₁
  have hu0r : (0 : ℝ) < u := NNReal.coe_pos.2 hu0
  have huar : (u : ℝ) < a := NNReal.coe_lt_coe.2 hua
  obtain ⟨F₁, L₁, d₁, hF₁, hS₁, hsd⟩ := local_sides hγ h0i hu0r
  set δ := min (min d d₁) (min (u : ℝ) (a - u)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hS.pos hS₁.pos) (lt_min hu0r (by linarith))
  have hδ1 : δ ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ d₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ a - u := (min_le_right _ _).trans (min_le_right _ _)
  have heq : ∀ v ∈ Icc ((u : ℝ) - δ) (u + δ), closedLine γ v = realTime α v := by
    intro v hv
    rw [closedLine_pos (by linarith [hv.1])]
    exact ray_le (Real.toNNReal_le_iff_le_coe.2 (by linarith [hv.2]))
  have hmid : (u : ℝ) ∈ Icc ((u : ℝ) - δ) (u + δ) := ⟨by linarith, by linarith⟩
  have hpt : closedLine γ u = α u := by rw [heq _ hmid, realTime_coe]
  have hS' : Straight F (closedLine γ) u δ := by
    have h1 := hS.shrink hδ0 hδ1
    refine ⟨hδ0, by rw [heq _ hmid]; exact h1.zero, fun v hv v' hv' hvv => ?_, fun v hv => ?_⟩
    · simp only [heq v hv, heq v' hv']; exact h1.mono hv hv' hvv
    · rw [heq v hv]; exact h1.real v hv
  have hS₁' := hS₁.shrink hδ0 hδ2
  have hcont : Continuous (closedLine γ) := (closedLine_embedding hγ h0i).continuous
  have hsame := same_side hF₁ hF univ_mem F.continuous.continuousOn hS₁' hS' hcont.continuousOn (by
    filter_upwards [hS'.on_arc hcont.continuousOn] with z hz h
    obtain ⟨x, hx, rfl⟩ := hz h
    exact hS₁'.real x hx)
  rw [hpt] at hsame hsd
  filter_upwards [hsame, hsd] with z h1 h2 w hw hMw hwz
  by_contra! h3
  refine ExtYu.disjoint_sides hγ h0i ?_ (h2.1 (h1.1.2 h3)) (hwz ▸ mem_rightSide hs hM hw hMw)
  rw [← hwz]; exact (mem_dom hs hw).1

end IGBlueprint.Lib.N27_3K6
