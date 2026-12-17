import IGBlueprint.Lib.PlaneAlignment
import IGBlueprint.Lib.SectorSeparation

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

private theorem pivot_of_ratio (w v ρ : ℝ) (z : ℂ) (R x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 fullTurn) (hz : star z / z = cis θ) :
    (PlaneTurn.before w v ρ z R x).pivot = θ := by
  let o := PlaneTurn.before w v ρ z R x
  have hp : o.poleImage = cis (w + θ) := by
    change cis w * star z / z = _
    rw [mul_div_assoc, hz, N21_2.cis_add]
  have hex : ∃ y, y ∈ Ioo 0 fullTurn ∧ cis (w + y) = o.poleImage := ⟨θ, hθ, hp.symm⟩
  have hspec : o.pivot ∈ Ioo 0 fullTurn ∧ cis (w + o.pivot) = o.poleImage :=
    Classical.epsilon_spec hex
  have hθ' := hθ.2
  have hπ' := hspec.1.2
  unfold fullTurn at hθ' hπ'
  have he := SectorSeparation.eq_of_cis_eq (hspec.2.trans hp)
    (by linarith [hθ.1]) (by linarith [hspec.1.1])
  exact add_left_cancel he

/-- Zero and the single reciprocal force mark contain the chart word's jump set. -/
theorem marks_subset_single (w v ρ : ℝ) (z : ℂ) (R x : ℝ) :
    let o := PlaneTurn.before w v ρ z R x
    o.word.marks ⊆ ({0, o.location (0 : Fin 1)} : Set ℝ) := by
  intro o
  let i₀ : o.a.Idx := (0 : Fin 1)
  have hword : o.word = ⟨(if o.pivot < o.a.gap i₀ then [(o.location i₀, ρ)] else []),
      (if o.a.gap i₀ < o.pivot then [(o.location i₀, ρ)] else [])⟩ := by
    have hlist : List.ofFn (fun i : o.a.Idx => i) = [i₀] := by
      change List.ofFn (fun i : Fin 1 => i) = [(0 : Fin 1)]
      simp [List.ofFn_succ]
    unfold Opening.word
    change Word.mk ((List.ofFn (fun i : o.a.Idx => i)).reverse.filter _ |>.map _)
      ((List.ofFn (fun i : o.a.Idx => i)).filter _ |>.map _) = _
    rw [hlist, List.reverse_singleton]
    have hρ : o.a.ρ i₀ = ρ := rfl
    have singleton_filter (P : o.a.Idx → Bool) :
        [i₀].filter P = if P i₀ then [i₀] else [] := by
      rw [List.filter_cons]
      simp
    rw [singleton_filter, singleton_filter]
    simp only [decide_eq_true_eq]
    split_ifs <;> simp [hρ]
  intro y hy
  rcases hy with hy | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl hy
  · have hmem : y ∈ o.word.left.map Prod.fst :=
      List.mem_map.2 ⟨_, List.get_mem o.word.left i, hi⟩
    rw [hword] at hmem
    change y ∈ (if _ then _ else _ : List (ℝ × ℝ)).map Prod.fst at hmem
    split_ifs at hmem <;> simp_all [i₀]
  · have hmem : y ∈ o.word.right.map Prod.fst :=
      List.mem_map.2 ⟨_, List.get_mem o.word.right i, hi⟩
    rw [hword] at hmem
    change y ∈ (if _ then _ else _ : List (ℝ × ℝ)).map Prod.fst at hmem
    split_ifs at hmem <;> simp_all [i₀]

/-- Every legal one-mark exterior word has an unforced opening in a finite family of choices.
The radius, target and anchoring point can all be taken rational in their real coordinates. -/
theorem exists_small_unforced_opening {w v ρ : ℝ} (hw : (CircleWord.reciprocal w v ρ).legal) :
    ∃ z ∈ ({Complex.I, -1 + Complex.I} : Set ℂ),
      ∃ x ∈ ({(1 : ℝ) / 10, 11 / 100, -1 / 10, -11 / 100} : Set ℝ),
        (PlaneTurn.before w v ρ z (1 / 16) x).valid ∧
          (PlaneTurn.before w v ρ z (1 / 16) x).unforced := by
  let i₀ : Fin 1 := 0
  let d := (CircleWord.reciprocal w v ρ).gap i₀
  have hd : d ∈ Icc 0 (2 * π) := hw.1.2 i₀
  have hangle : cis (w + d) = cis v := by
    have he : w + d = v + 2 * π := by
      change w + (v + 2 * π * ((1 : ℤ) : ℝ) - w) = v + 2 * π
      push_cast
      ring
    rw [he]
    simpa only [add_sub_cancel_right] using (PlaneTurn.cis_sub_two_pi (v + 2 * π)).symm
  have htargets : ∃ z ∈ ({Complex.I, -1 + Complex.I} : Set ℂ), ∃ θ ∈ Ioo 0 fullTurn,
      star z / z = cis θ ∧ 1 = z.im ∧ d ≠ θ := by
    have hcis₁ : cis π = -1 := by simp [cis, Complex.exp_mul_I]
    have hcis₂ : cis (π / 2) = Complex.I := by simp [cis, Complex.exp_mul_I]
    by_cases h : d = π
    · refine ⟨-1 + Complex.I, by simp, π / 2, ⟨by positivity, ?_⟩, ?_, by simp, ?_⟩
      · unfold fullTurn; linarith [Real.pi_pos]
      · rw [hcis₂, div_eq_iff (show (-1 + Complex.I : ℂ) ≠ 0 by
          intro hz; have := congrArg Complex.im hz; simp at this)]
        simp [mul_add, Complex.I_mul_I]
        ring
      · rw [h]; linarith [Real.pi_pos]
    · refine ⟨Complex.I, Or.inl rfl, π, ⟨Real.pi_pos, ?_⟩, ?_, Complex.I_im.symm, h⟩
      · unfold fullTurn; linarith [Real.pi_pos]
      · rw [hcis₁, div_eq_iff Complex.I_ne_zero]; simp
  obtain ⟨z, hz, θ, hθ, hratio, him, hne⟩ := htargets
  let o := fun x => PlaneTurn.before w v ρ z (1 / 16) x
  have hp (x : ℝ) : (o x).pivot = θ := pivot_of_ratio w v ρ z _ x hθ hratio
  have hpole (x : ℝ) : cis ((o x).a.v i₀) ≠ (o x).poleImage := by
    intro he
    have ho : (o x).poleImage = cis (w + θ) := by
      change cis w * star z / z = _
      rw [mul_div_assoc, hratio, N21_2.cis_add]
    have h : cis (w + d) = cis (w + θ) := hangle.trans (he.trans ho)
    have hθ' := hθ.2
    unfold fullTurn at hθ'
    exact hne (add_left_cancel (SectorSeparation.eq_of_cis_eq h
      (by linarith [hd.2, hθ.1]) (by linarith [hd.1, hθ'])))
  have hfinish (x : ℝ) (hx : |x| ∈ Ioo (3 * (1 / 16) / 2) (2 * (1 / 16))) (hx₀ : x ≠ 0)
      (hmark : x ≠ (o 0).location i₀) (hsign : (d < θ → x < 0) ∧ (θ < d → 0 < x)) :
      (o x).valid ∧ (o x).unforced := by
    refine ⟨⟨hw, by norm_num, by change 8 * (1 / 16 : ℝ) < z.im; rw [← him]; norm_num,
      ?_, hx, ?_⟩, ?_⟩
    · intro i
      have hi : (i : Fin 1) = i₀ := @Subsingleton.elim (Fin 1) inferInstance i i₀
      rw [hi]
      exact hpole x
    · intro hx'
      have hm := marks_subset_single w v ρ z (1 / 16) x hx'
      exact (mem_insert_iff.1 hm).elim hx₀ (fun h => hmark (mem_singleton_iff.1 h))
    · intro i
      have hi : (i : Fin 1) = i₀ := @Subsingleton.elim (Fin 1) inferInstance i i₀
      rw [hi, hp x]
      exact hsign
  refine ⟨z, hz, ?_⟩
  rcases lt_or_gt_of_ne hne with hl | hg
  · by_cases h : (-1 / 10 : ℝ) = (o 0).location i₀
    · refine ⟨-11 / 100, by norm_num, hfinish _ (by norm_num) (by norm_num) ?_ ⟨by norm_num, ?_⟩⟩
      · rw [← h]; norm_num
      · exact fun hn => (not_lt_of_gt hl hn).elim
    · exact ⟨-1 / 10, by norm_num, hfinish _ (by norm_num) (by norm_num) h
        ⟨by norm_num, fun hn => (not_lt_of_gt hl hn).elim⟩⟩
  · by_cases h : (1 / 10 : ℝ) = (o 0).location i₀
    · refine ⟨11 / 100, by norm_num, hfinish _ (by norm_num) (by norm_num) ?_ ⟨?_, by norm_num⟩⟩
      · rw [← h]; norm_num
      · exact fun hn => (not_lt_of_gt hg hn).elim
    · exact ⟨1 / 10, by norm_num, hfinish _ (by norm_num) (by norm_num) h
        ⟨fun hn => (not_lt_of_gt hg hn).elim, by norm_num⟩⟩

end IGBlueprint.Lib.N29_2
