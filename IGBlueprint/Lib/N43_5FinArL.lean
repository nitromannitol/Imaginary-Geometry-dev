import IGBlueprint.Lib.N43_5FinPie

/-!
# Node 43.5: the word of a mean, from the words of earlier means

`word_of_limits`: a mean of logarithmic growth, whose word in the chart of a component has locally constant boundary values off a
finite set, is a Poisson word there. `limit_word`: this holds if every finite set of real points (one point `x₀` excepted) is seen
in an earlier domain, where the earlier mean is a Poisson word with at most `N` changes. The number `N` does not depend on the
finite set, so that there are finitely many changes in all.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin

/-- **A word from its boundary values.** -/
theorem word_of_limits {χ : ℝ} {S V : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} {M : HField} (hB : IsOpen (H \ S))
    (hM : HarmonicDist M (H \ S)) (hg : Grows S M) (hV : IsComp (H \ S) V) (hF : IsConformalBijection F H V) (hα : Lift H F α)
    (E : Finset ℝ) (hlim : ∀ x ∉ E, ∃ c : ℝ, ∀ᶠ y : ℝ in 𝓝 x, Tendsto (word F α χ M) (𝓝[H] (y : ℂ)) (𝓝 c)) :
    ∃ b : Steps, b.valid ∧ coordField hWin F α χ M = regular hWin b.mean := by
  have hOH : H \ S ⊆ H := sdiff_subset
  have hVs : V ⊆ H \ S := SphereTopology.isComp_subset hV
  set U := word F α χ M with hU
  let b : Steps := ⟨fun x => limUnder (𝓝[H] (x : ℂ)) U, E⟩
  have hval : ∀ {y c : ℝ}, Tendsto U (𝓝[H] (y : ℂ)) (𝓝 c) → b.value y = c := fun {y c} h => by
    have := Two.neBot y
    exact h.limUnder_eq
  have hb : b.valid := fun x hxE => by
    obtain ⟨c, hc⟩ := hlim x hxE
    filter_upwards [hc] with y hy
    rw [hval hy, hval hc.self_of_nhds]
  have hbm := N25_6Fin.mean_spec hb
  have hUh : Harmonic H U := word_harm hB hOH hM hVs hF hα
  obtain ⟨C, hC⟩ := hbm.2.1
  have hzero := vanish (D := fun w => U w - b.mean w) (hUh.sub hbm.1) E.finite_toSet
    (fun x hxE => by
      obtain ⟨c, hc⟩ := hlim x hxE
      have h3 := hc.self_of_nhds.sub (hbm.2.2 x hxE)
      rwa [hval hc.self_of_nhds, sub_self] at h3)
    (fun x => ⟨1, one_pos, by
      have h3 := chartBound_add (word_growth hB hV hF hα (χ := χ) hg x)
        (chartBound_smul (chartBound_bdd (f := fun w => b.mean (w + x)) fun w hw => hC _ (shift_mem hw x)) (-1))
      convert h3 using 2 with w
      ring⟩)
    ⟨1, one_pos, by
      have h3 := chartBound_add (word_growth_inf hB hV hF hα (χ := χ) hg)
        (chartBound_smul (chartBound_bdd (f := fun w => b.mean (ivt w)) fun w hw => hC _ (ivt_mem hw)) (-1))
      convert h3 using 2 with w
      simp only [comp_apply]
      ring⟩
  refine ⟨b, hb, N25_2Pin.fld_ext fun φ => ?_⟩
  rw [coord_apply hB hOH hM hVs hF hα φ, N25_2.regular_apply (N37_3Cy.locInt_harmH hbm.1) φ]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show U w * φ w = b.mean w * φ w
  by_cases hw : w ∈ H
  · rw [sub_eq_zero.1 (hzero w hw)]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h), mul_zero, mul_zero]

/-- **An earlier mean** `T` on the domain `A`, which is the word `b` in the chart `G` of the part `W`. -/
structure Early (χ : ℝ) (N : ℕ) (A B V : Set ℂ) (M : HField) (W : Set ℂ) (G : ℂ → ℂ) (αG : ℂ → ℝ) (b : Steps) (T : HField) :
    Prop where
  isOpen : IsOpen A
  sub : A ⊆ H
  finer : B ⊆ A
  harm : HarmonicDist T A
  part : W ⊆ A
  seen : V ⊆ W
  conf : IsConformalBijection G H W
  lift : Lift H G αG
  valid : b.valid
  card : b.changes.card ≤ N
  spec : ∀ u ∈ H, hvalue T (G u) - χ * αG u = b.mean u
  odd : inheritsOn A B T M

theorem card_bad (b : Steps) : (bad b).ncard ≤ b.changes.card + 1 := by
  refine (ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (ncard_image_le b.changes.finite_toSet).trans ?_
  rw [ncard_coe_finset]

/-- **At a point of the bank** of the earlier domain, whose value is not bad, the word has a locally constant limit. -/
theorem Early.limit {χ : ℝ} {N : ℕ} {A B V W : Set ℂ} {M T : HField} {G F : ℂ → ℂ} {αG α : ℂ → ℝ} {b : Steps}
    (e : Early χ N A B V M W G αG b T) (hB : IsOpen B) (hM : HarmonicDist M B) (hVB : V ⊆ B)
    (hF : IsConformalBijection F H V) (hα : Lift H F α) (t : Two W G F) {x : ℝ} (hbk : Bank A F x) (hbad : t.val x ∉ bad b) :
    ∃ c : ℝ, ∀ᶠ y : ℝ in 𝓝 x, Tendsto (word F α χ M) (𝓝[H] (y : ℂ)) (𝓝 c) := by
  have hbk' : Bank W F x := by
    obtain ⟨r, hr, h⟩ := hbk
    exact ⟨r, hr, bankChart_mono e.part h fun w hw => t.maps (shift_mem hw.1 x)⟩
  obtain ⟨c, hc⟩ := side_limit t e.valid e.lift hα e.spec hbk' hbad
  refine ⟨c, ?_⟩
  obtain ⟨r, hr, h⟩ := hbk
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, y - x ∈ Ioo (-(r / 2)) (r / 2) := by
    have h1 : Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 0) := by
      have h : Continuous fun y : ℝ => y - x := continuous_id.sub continuous_const
      have h' := h.tendsto x
      rwa [sub_self] at h'
    exact h1.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hc, hnear] with y h1 hy
  have h2 := N27_1Fin.oddAcross_lim (e.odd r _ h (fun w hw => hVB (hF.2.mapsTo (shift_mem hw.1 x))) (r / 2)
    ⟨by linarith, by linarith⟩) _ hy
  have h3 : Tendsto (fun w : ℂ => w + ((-x : ℝ) : ℂ)) (𝓝[H] (y : ℂ)) (𝓝[H] ((y - x : ℝ) : ℂ)) := by
    have := tendsto_shift (-x) y
    rwa [← sub_eq_add_neg] at this
  have h4 := (h2.comp h3).add h1
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : F w ∈ B := hVB (hF.2.mapsTo hw)
  obtain ⟨g1, a1, a2⟩ := hM
  obtain ⟨g2, b1, b2⟩ := e.harm
  have b1' : Harmonic B g2 := fun w hw => b1 w (e.finer hw)
  have b2' : Represents T B g2 := fun φ hφ => b2 φ (hφ.trans e.finer)
  have hBH : B ⊆ points hWin := e.finer.trans e.sub
  simp only [comp_apply]
  rw [show w + ((-x : ℝ) : ℂ) + x = w by push_cast; ring, N27_3K1.hvalue_sub hB hBH a1 b1' a2 b2' hw',
    word, N26_2.hvalue_eq hB hBH a1 a2 hw', N26_2.hvalue_eq hB hBH b1' b2' hw']
  ring

/-- **The word of a mean from the words of earlier means.** -/
theorem limit_word {χ : ℝ} {N : ℕ} {S V : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} {M : HField} (hB : IsOpen (H \ S))
    (hM : HarmonicDist M (H \ S)) (hg : Grows S M) (hV : IsComp (H \ S) V) (hF : IsConformalBijection F H V) (hα : Lift H F α)
    {X : Set ℝ} (hX : X.Finite) (hJ : ∀ J : Finset ℝ, (∀ x ∈ J, x ∉ X) →
      ∃ (A W : Set ℂ) (G : ℂ → ℂ) (αG : ℂ → ℝ) (b : Steps) (T : HField), Early χ N A (H \ S) V M W G αG b T ∧ ∀ x ∈ J, Bank A F x) :
    ∃ b : Steps, b.valid ∧ coordField hWin F α χ M = regular hWin b.mean := by
  have hVs : V ⊆ H \ S := SphereTopology.isComp_subset hV
  set E : Set ℝ := {x | ¬ ∃ c : ℝ, ∀ᶠ y : ℝ in 𝓝 x, Tendsto (word F α χ M) (𝓝[H] (y : ℂ)) (𝓝 c)} with hE
  have hfin : (E \ X).Finite := by
    by_contra hinf
    obtain ⟨J, hJE, hJc⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 2)
    obtain ⟨A, W, G, αG, b, T, e, hbk⟩ := hJ J fun x hx => (hJE hx).2
    have t : Two W G F := ⟨e.conf, hF.1, hF.2.injOn, fun w hw => e.seen (hF.2.mapsTo hw)⟩
    have h1 : ∀ x ∈ J, t.val x ∈ bad b := fun x hx => by
      by_contra h
      exact (hJE hx).1 (e.limit hB hM hVs hF hα t (hbk x hx) h)
    have h2 : InjOn t.val (J : Set ℝ) := t.val_inj.mono fun x hx => by
      obtain ⟨r, hr, h⟩ := hbk x hx
      exact ⟨r, hr, bankChart_mono e.part h fun w hw => t.maps (shift_mem hw.1 x)⟩
    have h3 := ncard_le_ncard_of_injOn t.val h1 h2 (finite_bad b)
    rw [ncard_coe_finset, hJc] at h3
    have h4 := card_bad b
    have h5 := e.card
    omega
  refine word_of_limits hB hM hg hV hF hα (hfin.union hX).toFinset fun x hx => ?_
  by_contra h
  exact hx ((Finite.mem_toFinset _).2 (by
    by_cases hx' : x ∈ X
    · exact .inr hx'
    · exact .inl ⟨h, hx'⟩))

end IGBlueprint.Lib.N43_5Fin
