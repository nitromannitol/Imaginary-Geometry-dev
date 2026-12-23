import IGBlueprint.Lib.N29_12FinSep
import IGBlueprint.Lib.N30_1FinPairLift

/-!
# Node 29.13: crossings of a line which is proper in a chart

`g` is a path such that `A ∘ g` is a proper line for a homeomorphism `A` of the plane. `sides_chart`: the sides of a
flattening of `exp ∘ g` are the sides of the line, if `A` keeps the orientation. `one_chart`: a path which obeys the rule `NR` at
all contacts with `g` crosses it at most once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)

variable {A : ℂ ≃ₜ ℂ} {g b : ℝ → ℂ} {k D : ℝ}

theorem argOf_inv {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  have h1 := N27_3Fin.argOf_star h
  have h2 : (0 : ℝ) < (Complex.normSq z)⁻¹ := inv_pos.2 (Complex.normSq_pos.2 h.1)
  have h3 := N27_3Fin.argOf_mul h1 (N27_3Fin.argOf_of_pos h2)
  rw [add_zero] at h3
  rw [Complex.inv_def]
  exact h3

/-- **The sides in a chart.** -/
theorem sides_chart {LA : ℂ → ℂ → ℝ} (hA : PairLift univ A LA) (hf : ProperLine (A ∘ g)) {s : ℝ} {F : Flattening}
    (hF : F.straight (pass (ex g)) s) : ∃ W ∈ 𝓝 (g s), ∀ w ∈ W,
      (0 < (F.F (Complex.exp w)).im ↔ A w ∈ upSet (A ∘ g)) ∧
      ((F.F (Complex.exp w)).im < 0 ↔ A w ∈ downSet (A ∘ g)) := by
  obtain ⟨V, hVo, hVs, K, hKc, hK⟩ := N29_1.projected_flattening_turn (p := g s) (c := 0) hF.1
  simp only [add_zero] at hK
  have hF' : F.straight ((⟨univ, g, fun _ _ => 0, 0⟩ : Passage).project 0) s := by
    rw [← prj_zero] at hF
    exact hF
  obtain ⟨V₁, hV₁o, hV₁s, c1, c2, c3, c4, N, hN, c5, c6⟩ := N29_1.projectStraightChart hF'
  simp only [add_zero] at c1 c2 c3 c4 c5 c6
  let φ : ℂ → ℂ := fun w => F.F (Complex.exp (A.symm w))
  have hsy : ∀ z, A.symm (A z) = z := A.symm_apply_apply
  have hchart : N29_1.StraightChart (A ∘ g) s φ := by
    refine ⟨A '' V₁, A.isOpenMap _ hV₁o, mem_image_of_mem _ hV₁s, ?_, ?_, fun W hW hWo => ?_, ?_, N, hN, ?_, ?_⟩
    · exact (F.F.continuous.comp (Complex.continuous_exp.comp A.symm.continuous)).continuousOn
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      refine congrArg A (c2 hx hy ?_)
      simpa only [φ, hsy] using h
    · have e : φ '' W = (fun w => F.F (Complex.exp w)) '' (A.symm '' W) := by rw [image_image]
      rw [e]
      refine c3 _ ?_ (A.symm.isOpenMap _ hWo)
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hW hw
      rw [hsy]; exact hx
    · show F.F (Complex.exp (A.symm (A (g s)))) = 0
      rw [hsy]; exact c4
    · simpa only [φ, Function.comp_apply, hsy] using c5
    · simpa only [φ, Function.comp_apply, hsy] using c6
  have hφ : Continuous φ := F.F.continuous.comp (Complex.continuous_exp.comp A.symm.continuous)
  let K' : ℂ → ℂ → ℝ := fun u v => K (A.symm u) (A.symm v) + -LA (A.symm u) (A.symm v)
  have d1 : ContinuousOn (Function.uncurry K') {z | z.1 ∈ A.symm ⁻¹' V ∧ z.2 ∈ A.symm ⁻¹' V ∧ z.1 ≠ z.2} := by
    have hm : ContinuousOn (fun z : ℂ × ℂ => (A.symm z.1, A.symm z.2))
        {z | z.1 ∈ A.symm ⁻¹' V ∧ z.2 ∈ A.symm ⁻¹' V ∧ z.1 ≠ z.2} :=
      ((A.symm.continuous.comp continuous_fst).prodMk (A.symm.continuous.comp continuous_snd)).continuousOn
    exact (hKc.comp hm fun z hz => ⟨hz.1, hz.2.1, fun h => hz.2.2 (A.symm.injective h)⟩).add
      (hA.1.comp hm fun z hz => ⟨trivial, trivial, fun h => hz.2.2 (A.symm.injective h)⟩).neg
  have d2 : ∀ u ∈ A.symm ⁻¹' V, ∀ v ∈ A.symm ⁻¹' V, u ≠ v → ArgOf (K' u v) ((φ v - φ u) / (v - u)) := by
    intro u hu v hv huv
    have hne : A.symm u ≠ A.symm v := fun h => huv (A.symm.injective h)
    have h1 := hK _ hu _ hv hne
    have h2 := argOf_inv (hA.2 _ trivial _ trivial hne).1
    have h3 := N27_3Fin.argOf_mul h1 h2
    rw [A.apply_symm_apply, A.apply_symm_apply] at h3
    have e : (φ v - φ u) / (v - u) = (F.F (Complex.exp (A.symm v)) - F.F (Complex.exp (A.symm u))) /
        (A.symm v - A.symm u) * ((v - u) / (A.symm v - A.symm u))⁻¹ := by
      have h4 : A.symm v - A.symm u ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      have h5 : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
      show (F.F _ - F.F _) / _ = _
      field_simp
    rw [e]; exact h3
  obtain ⟨W, hW, h⟩ := N29_1.oriented_sides_of_turn hf hchart hφ (hVo.preimage A.symm.continuous)
    (by show A.symm (A (g s)) ∈ V; rw [hsy]; exact hVs) d1 d2
  refine ⟨A ⁻¹' W, A.continuous.continuousAt.preimage_mem_nhds hW, fun w hw => ?_⟩
  have := h (A w) hw
  simpa only [φ, hsy] using this

theorem switched_chart {LA : ℂ → ℂ → ℝ} (hA : PairLift univ A LA) (hf : ProperLine (A ∘ g)) (hb : Continuous b)
    {s t : ℝ} (hst : g s = b t) {F : Flattening} (hF : F.straight (pass (ex g)) s) (e : Side) :
    F.switched e (pass (ex b)) t ↔ Switches (A ∘ b) (sd1 (A ∘ g) e) (sd1 (A ∘ g) e.opp) t := by
  obtain ⟨W, hW, hside⟩ := sides_chart hA hf hF
  have hn : ∀ᶠ u in 𝓝 t, b u ∈ W := hb.continuousAt.preimage_mem_nhds (hst ▸ hW)
  have key : ∀ e' : Side, ∀ᶠ u in 𝓝 t,
      (0 < F.height e' (pass (ex b)) u ↔ (A ∘ b) u ∈ sd1 (A ∘ g) e') := fun e' => by
    filter_upwards [hn] with u hu
    rw [N27_3Fin.height_pos_iff]
    cases e'
    · exact (hside _ hu).1
    · exact (hside _ hu).2
  exact and_congr (frequently_congr (nhdsWithin_le_nhds (key e)))
    (frequently_congr (nhdsWithin_le_nhds (key e.opp)))

theorem locArc_chart (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t) (t : ℝ) : LocArc (ex (A ∘ b)) t := by
  obtain ⟨d, hd, -, hi⟩ := hloc t
  have hc : Continuous (A ∘ b) := A.continuous.comp hb
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := t)) 1 one_pos
  have hm : 0 < min d (η / 2) := lt_min hd (by linarith)
  refine ⟨_, hm, (Complex.continuous_exp.comp hc).continuousOn, fun p hp q hq he => ?_⟩
  have hsub : ∀ r ∈ Icc (t - min d (η / 2)) (t + min d (η / 2)), r ∈ Icc (t - d) (t + d) ∧
      (A ∘ b) r ∈ ball ((A ∘ b) t) 1 := fun r hr => by
    have := min_le_left d (η / 2)
    have := min_le_right d (η / 2)
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, h1 (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])⟩
  have h2 := N29_1.exp_injOn_ball _ (hsub p hp).2 (hsub q hq).2 he
  exact hi (hsub p hp).1 (hsub q hq).1 (congrArg Complex.exp (A.injective h2))

theorem co_chart {x y : ℝ → ℂ} {s t : ℝ} (hx : Continuous x) (hy : Continuous y) (h0 : A (x s) = A (y t))
    (h : Co (ex (A ∘ x)) (ex (A ∘ y)) s t) : Co (ex x) (ex y) s t := by
  obtain ⟨u, hu, σ, h1, hσ⟩ := Co.log (A.continuous.comp hx).continuousAt (A.continuous.comp hy).continuousAt h0 h
  exact ⟨u, hu, σ, h1, hσ.cont, hσ.mono, fun r hr => congrArg Complex.exp (A.injective (hσ.pos r hr))⟩

theorem noarc_chart (hf : ProperLine (A ∘ g)) (hg : Continuous g) (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hR : ∀ s t, g s = b t → NR k D (ex g) (ex b) s t) : ∀ u v, u < v → ¬ (A ∘ b) '' Icc u v ⊆ range (A ∘ g) :=
  fun u v huv h => by
    obtain ⟨t, -, s, hs, h1⟩ := exists_run hf (A.continuous.comp hb) (z := 0)
      (by rw [prj_zero]; exact locArc_chart hb hloc) huv h
    rw [prj_zero, prj_zero] at h1
    have hs' : g s = b t := A.injective hs
    rcases h1 with h1 | h1
    · exact (hR s t hs').out (co_chart hg hb hs h1)
    · refine (hR s t hs').rev (co_chart (y := neg b) hg (hb.comp continuous_neg) ?_ h1)
      show A (g s) = A (b (- -t)); rw [neg_neg]; exact hs

/-- The complex conjugate of a proper line. -/
theorem properLine_conj {f : ℝ → ℂ} (hf : ProperLine f) : ProperLine (star ∘ f) :=
  ⟨continuous_star.comp hf.cont, star_injective.comp hf.inj, hf.lo, hf.hi⟩

/-- A chart with the same line which keeps the orientation. -/
theorem exists_orient (hf : ProperLine (A ∘ g)) : ∃ (A' : ℂ ≃ₜ ℂ) (LA : ℂ → ℂ → ℝ), PairLift univ A' LA ∧
    ProperLine (A' ∘ g) := by
  rcases N30_1Fin.pairLift_or_conj A with ⟨L, hL⟩ | ⟨L, hL⟩
  · exact ⟨A, L, hL, hf⟩
  · exact ⟨A.trans Complex.conjCLE.toHomeomorph, L, hL, properLine_conj hf⟩

/-- **At most one crossing.** -/
theorem one_chart (hf : ProperLine (A ∘ g)) (hg : Continuous g) (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hga : ∀ s, LocArc (ex g) s) (hR : ∀ s t, g s = b t → NR k D (ex g) (ex b) s t) :
    {q : ℝ × ℝ | g q.1 = b q.2 ∧ XP (ex g) (ex b) q.1 q.2}.Subsingleton := by
  obtain ⟨B, LA, hB, hf'⟩ := exists_orient hf
  have key : ∀ s t, g s = b t → XP (ex g) (ex b) s t →
      ∃ e, Dir k D e ∧ Switches (B ∘ b) (sd1 (B ∘ g) e) (sd1 (B ∘ g) e.opp) t := by
    rintro s t h0 ⟨-, e, F, hF, hs⟩
    exact ⟨e, (hR s t h0).dir e F hF hs, (switched_chart hB hf' hb h0 hF e).1 hs⟩
  have harc := noarc_chart hf' hg hb hloc hR
  rintro ⟨s, t⟩ ⟨h1, h⟩ ⟨s', t'⟩ ⟨h1', h'⟩
  obtain ⟨e, h2, h3⟩ := key s t h1 h
  obtain ⟨e', h2', h3'⟩ := key s' t' h1' h'
  obtain rfl := h2.unique h2'
  have hsub := N29_1.switches_subsingleton hf' (B.continuous.comp hb) harc (pair_sd (B ∘ g) e) (fun r hr hsw => by
    obtain ⟨u, hu⟩ := hr
    have hu' : g u = b r := B.injective hu
    obtain ⟨F, hF⟩ := exists_flat (hga u)
    have h4 : F.switched e.opp (pass (ex b)) r := by
      refine (switched_chart hB hf' hb hu' hF e.opp).2 ?_
      have : e.opp.opp = e := by cases e <;> rfl
      rw [this]; exact hsw
    have h5 := ((hR u r hu').dir e.opp F hF h4).unique h2
    cases e <;> exact Side.noConfusion h5)
  obtain rfl : t = t' := hsub h3 h3'
  have h6 : g s = g s' := h1.trans h1'.symm
  obtain rfl : s = s' := hf.inj (congrArg A h6)
  rfl

end IGBlueprint.Lib.N29_13Fin
