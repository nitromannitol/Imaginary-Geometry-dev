import IGBlueprint.Lib.N6_4FinWin
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N5_2Y

/-!
# Node 13.2: fields near both ends, for words with marks on both sides

The corridor comparison of node 6.4 for an arbitrary ordered word `w` without marks in the missing
interval (`corr_gen`): the field of a word read through an embedding with the boundary heights of `w`
is, on a window which stays away from the missing interval, equivalent to the field of one common word
(`exists_common_word`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N6_4Fin

variable {a b j k : ℝ}

theorem back_cont {t : ℝ} (ht : t ≠ -j) : ContinuousAt (back j) t := by
  unfold back
  have h : t - -j ≠ 0 := sub_ne_zero.2 ht
  exact continuousAt_const.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const) h)

/-- Only finitely many points of the finite coordinate come from marks. -/
theorem finite_back (hj : 0 < j) (w : Word) : {t : ℝ | t = -j ∨ back j t ∈ w.marks}.Finite := by
  have h1 : ((fun t => back j t) ⁻¹' w.marks ∩ {t | t ≠ -j}).Finite := by
    refine Set.Finite.of_finite_image (f := back j) ((N5_2Fin.finite_marks w).subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.1
    · intro t ht u hu h
      have h2 := (dn_real (j := j) (x := t) ht.2).trans
        ((congrArg realPt h).trans (dn_real (j := j) (x := u) hu.2).symm)
      exact realPt_inj (mb_inj (pow_ne_zero 2 hj.ne') h2)
  refine (h1.union (finite_singleton (-j))).subset ?_
  rintro t (h | h)
  · exact Or.inr h
  · by_cases h' : t = -j
    · exact Or.inr h'
    · exact Or.inl ⟨h, h'⟩

/-- The boundary heights in the finite coordinate. -/
def coHeight (k a b j : ℝ) (w : Word) (t : ℝ) : ℝ :=
  if t ∈ Ioo (lo j b) (hi j a) then
    w.heights k (back j t) + if t < -j then 2 * π * chi k else 0 else 0

/-- **One word with the heights of `w` near both ends.** -/
theorem exists_common_word (hk : 0 < k) (hj : 0 < j) (w : Word) :
    ∃ v : Word, v.ordered ∧ ∃ S : Set ℝ, S.Finite ∧ ∀ t ∈ Ioo (lo j b) (hi j a), t ∉ S →
      v.heights k t = w.heights k (back j t) + if t < -j then 2 * π * chi k else 0 := by
  have hS := finite_back hj w
  let J : Finset ℝ := hS.toFinset ∪ {lo j b, hi j a}
  have hJ : ∀ {t : ℝ}, t ∉ J → t ≠ -j ∧ back j t ∉ w.marks ∧ t ≠ lo j b ∧ t ≠ hi j a := by
    intro t ht
    simp only [J, Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, not_or] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩
  have hv : (⟨coHeight k a b j w, J⟩ : Steps).valid := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hJ ht
    show ∀ᶠ y in 𝓝 t, coHeight k a b j w y = coHeight k a b j w t
    by_cases hI : t ∈ Ioo (lo j b) (hi j a)
    · have e1 : ∀ᶠ y in 𝓝 t, y ∈ Ioo (lo j b) (hi j a) := Ioo_mem_nhds hI.1 hI.2
      have e2 : ∀ᶠ y in 𝓝 t, w.heights k (back j y) = w.heights k (back j t) := by
        have h5 : back j t ∉ (N7_1H.stepsOf k w).changes := fun h => h2 (by
          rw [← N7_1H.coe_marksF]; exact h)
        exact (back_cont h1).eventually (N7_1H.stepsOf_valid k w _ h5)
      have e3 : ∀ᶠ y in 𝓝 t, (y < -j ↔ t < -j) := by
        rcases lt_or_gt_of_ne h1 with h | h
        · filter_upwards [Iio_mem_nhds h] with z hz
          exact ⟨fun _ => h, fun _ => hz⟩
        · filter_upwards [Ioi_mem_nhds h] with z hz
          exact ⟨fun h' => absurd h' (not_lt.2 (le_of_lt hz)), fun h' => absurd h' (not_lt.2 h.le)⟩
      filter_upwards [e1, e2, e3] with y h5 h6 h7
      unfold coHeight
      rw [ite_eq_left h5, ite_eq_left hI, h6]
      simp only [h7]
    · have e1 : ∀ᶠ y in 𝓝 t, y ∉ Ioo (lo j b) (hi j a) := by
        rcases lt_or_gt_of_ne h3 with h | h
        · filter_upwards [Iio_mem_nhds h] with z hz h'
          exact absurd h'.1 (not_lt.2 (le_of_lt hz))
        · have h5 : hi j a < t := lt_of_le_of_ne (not_lt.1 fun h' => hI ⟨h, h'⟩) h4.symm
          filter_upwards [Ioi_mem_nhds h5] with z hz h'
          exact absurd h'.2 (not_lt.2 (le_of_lt hz))
      filter_upwards [e1] with y h5
      unfold coHeight
      rw [ite_eq_right h5, ite_eq_right hI]
  refine ⟨(⟨coHeight k a b j w, J⟩ : Steps).word k 0 0, N5_2.word_ordered _ _ _ _,
    insert 0 (J : Set ℝ), (Finset.finite_toSet J).insert 0, fun t ht hS => ?_⟩
  rw [mem_insert_iff, not_or] at hS
  rw [N5_2Fin.heights_value hk hv 0 0 hS.1 (by rw [add_zero]; exact hS.2), add_zero, zero_mul,
    add_zero]
  show coHeight k a b j w t = _
  unfold coHeight
  rw [ite_eq_left ht]

/-- **The corridor comparison.** -/
theorem corr_gen (h41 : CorrClause k) (hj0 : 0 < j) (hj : j ∈ Ioo a b)
    {W : Window} (hW : Obs W j a b) {w w₀ : Word} {v : Word} (hv : v.ordered) {S : Set ℝ}
    (hS : S.Finite) (hvh : ∀ t ∈ Ioo (lo j b) (hi j a), t ∉ S →
      v.heights k t = w₀.heights k (back j t) + if t < -j then 2 * π * chi k else 0)
    {f : ℂ → ℂ} {A : ℂ → ℝ} {g : ℝ → ℝ} (hf : Emb f A g j a b)
    (hg : ∀ x : ℝ, x ∉ Icc a b → x ∉ w₀.marks →
      g x ∉ w.marks ∧ w.heights k (g x) = w₀.heights k x) :
    Equivalent ((w.field k).map (coordField W f A (chi k)))
      ((v.field k).map (restrictField W)) := by
  let C : Corridor := ⟨hWin, W, 0, -j, f, A⟩
  have hopen : ∀ t ∈ Ioo (lo j b) (hi j a), ∃ r > 0, Ioo (t - r) (t + r) ⊆ Ioo (lo j b) (hi j a) := by
    intro t ht
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_Ioo t ht
    exact ⟨r, hr, by rwa [Real.ball_eq_Ioo] at hb⟩
  have hfits : C.fits hWin := by
    refine ⟨greenian_hWin, isRegion_H, Subset.rfl, hW.region, hW.cpt, inter_subset_right, hW.sub,
      ?_, hW.zero, hW.mid, hf.diff, hf.inj, hf.maps, hf.lift, fun x hx => ?_⟩
    · show (0 : ℝ) ≠ -j
      linarith
    · obtain ⟨r, hr, hb⟩ := hopen x (hW.off x hx)
      exact ⟨r, hr, inter_subset_right, fun t ht K hK hKc => hf.leave t (hb ht) K hK hKc⟩
  have hmw := N4_1.mean_spec' k w
  have hmh := N4_1.mean_spec' k v
  obtain ⟨M₁, hM₁⟩ := hmw.2.1
  obtain ⟨M₂, hM₂⟩ := hmh.2.1
  have hharm : InnerProductSpace.HarmonicOnNhd
      (fun z => w.mean k (f z) - chi k * A z - v.mean k z) QuantumZipper.H := by
    intro z hz
    have h1 := N4_1.harmonicAt_comp (hmw.1 (f z) (hf.maps hz))
      (hf.diff.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
    have h2 := (InteractingSLE.Impl.harmonicOnNhd_const_mul (chi k)
      (N4_1.harmonicOnNhd_lift QuantumZipper.isOpen_H hf.diff hf.lift)) z hz
    exact (h1.sub h2).sub (hmh.1 z hz)
  set S' : Set ℝ := ({t | t = -j ∨ back j t ∈ w₀.marks} ∪ S) ∪ v.marks with hS'
  have hSf : S'.Finite := ((finite_back hj0 w₀).union hS).union (N5_2Fin.finite_marks v)
  have hlim : ∀ t ∈ Ioo (lo j b) (hi j a), t ∉ S' → Tendsto
      (fun z => w.mean k (f z) - chi k * A z - v.mean k z) (𝓝[QuantumZipper.H] (t : ℂ))
        (𝓝 0) := by
    intro t ht htS
    simp only [hS', mem_union, mem_ofPred_eq, not_or] at htS
    obtain ⟨⟨⟨htj, hxm⟩, htS⟩, htv⟩ := htS
    have hfH : Tendsto f (𝓝[H] (t : ℂ)) (𝓝[QuantumZipper.H] ((g (back j t) : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hf.value t ht htj, by
        filter_upwards [self_mem_nhdsWithin] with z hz using hf.maps hz⟩
    have hxi : back j t ∉ Icc a b := (dn_cases hj0 hj ht htj).2
    obtain ⟨h1, h2⟩ := hg _ hxi hxm
    have key : ∀ α : ℝ, Tendsto A (𝓝[H] (t : ℂ)) (𝓝 α) →
        v.heights k t = w₀.heights k (back j t) - chi k * α →
        Tendsto (fun z => w.mean k (f z) - chi k * A z - v.mean k z)
            (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
      intro α hα he
      have h3 := ((hmw.2.2 _ h1).comp hfH).sub (hα.const_mul (chi k)) |>.sub (hmh.2.2 t htv)
      rw [h2, he, sub_self] at h3
      exact h3
    have h4 := hvh t ht htS
    rcases lt_or_gt_of_ne htj with h | h
    · rw [ite_eq_left h] at h4
      exact key _ (hf.far t ht h) (by rw [h4]; ring)
    · rw [ite_eq_right (not_lt.2 h.le)] at h4
      exact key _ (hf.near t ht h) (by rw [h4]; ring)
  have hmatch : C.matched k v (w.mean k) := by
    intro x hx
    obtain ⟨r, hr, hb⟩ := hopen x (hW.off x hx)
    refine ⟨r, hr, HarmRemovable.tendsto_zero_of_finite hSf (hharm.mono inter_subset_right) ?_
      fun s hs hsS => hlim s (hb hs) hsS⟩
    intro t _ ht
    obtain ⟨δ, hδ, M, hM⟩ := hf.bdd t (hb ht)
    refine ⟨δ, hδ, M₁ + |chi k| * M + M₂, fun z hz => ?_⟩
    have h1 := hM₁ (f z) (hf.maps hz.2)
    have h2 := hM₂ z hz.2
    have h3 := hM z hz
    calc |w.mean k (f z) - chi k * A z - v.mean k z|
        ≤ |w.mean k (f z)| + |chi k * A z| + |v.mean k z| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ M₁ + |chi k| * M + M₂ := by
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (chi k))
          linarith
  exact h41 C hWin v (w.mean k) hfits hv hmw.1 hmatch

end IGBlueprint.Lib.N13_2Fin
