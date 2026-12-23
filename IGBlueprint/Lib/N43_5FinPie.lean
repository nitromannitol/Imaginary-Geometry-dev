import IGBlueprint.Lib.N43_5FinTop
import IGBlueprint.Lib.N43_5FinWnd

/-!
# Node 43.5: `PieceStep` and `UniqStep`

In the chart of `TopStep` each finite real point is a bank of one arm alone. There the mean differs from the word of this arm by a
function which is zero at the bank, so its boundary values are locally constant off finitely many points (`side_limit`). The growth is
logarithmic also at the pole, so no singular part is left (`vanish`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin

/-- The field read in a chart is the word. -/
theorem coord_apply {A V : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} {χ : ℝ} {M : HField} (hA : IsOpen A) (hAH : A ⊆ H)
    (hM : HarmonicDist M A) (hV : V ⊆ A) (hF : IsConformalBijection F H V) (hα : Lift H F α) (φ : HTest) :
    coordField hWin F α χ M φ = ∫ z, word F α χ M z * φ z := by
  have hc : ContinuousOn (fun z => -χ * α z) (points hWin) := continuousOn_const.mul hα.1
  obtain ⟨P, h1, h2, h3, -⟩ := N4_1.pullAdd_eq (V := hWin) (g := fun z => -χ * α z) hF.1 hF.2.injOn
    (fun w hw => hAH (hV (hF.2.mapsTo hw))) (fun z hz => (hα.2 z hz).1) hc
  obtain ⟨h4, h5⟩ := harm_hvalue hA hAH hM
  have h6 : tsupport (P φ : ℂ → ℝ) ⊆ A := (h1 φ).trans ((hF.2.image_eq : F '' points hWin = V).subset.trans hV)
  have h7 : ContinuousOn (fun z => hvalue M (F z)) (points hWin) := by
    have h : ContinuousOn (hvalue M) A := fun w hw => (h4 w hw).1.continuousAt.continuousWithinAt
    exact h.comp hF.1.continuousOn fun w hw => hV (hF.2.mapsTo hw)
  show pullAdd hWin F (fun z => -χ * α z) M φ = _
  rw [h2, h5 _ h6, h3, ← integral_add (N25_2.integrable_mul_test h7 φ) (N25_2.integrable_mul_test hc φ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show hvalue M (F z) * φ z + -χ * α z * φ z = word F α χ M z * φ z
  unfold word
  ring

/-- **One side.** Off finitely many points of the bank of `A` the word of `M` has locally constant boundary values. -/
theorem one_side {K : ℝ} {A B V : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} {T M : HField} (hA : IsOpen A) (hAH : A ⊆ H) (hB : IsOpen B)
    (hBA : B ⊆ A) (hT : poissonPieces K A T) (hM : HarmonicDist M B) (ho : inheritsOn A B T M) (hV : IsComp B V)
    (hF : IsConformalBijection F H V) (hα : Lift H F α) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, (∃ r : ℝ, 0 < r ∧ bankChart A r fun w => F (w + x)) →
      ∃ c : ℝ, ∀ᶠ y : ℝ in 𝓝 x, Tendsto (word F α (chi K) M) (𝓝[H] (y : ℂ)) (𝓝 c) := by
  have hVB : V ⊆ B := SphereTopology.isComp_subset hV
  obtain ⟨v, hv⟩ : V.Nonempty := ⟨_, hF.2.mapsTo I_mem_H⟩
  have hVc : IsPreconnected V := by
    obtain ⟨z, -, rfl⟩ := hV
    exact isPreconnected_connectedComponentIn
  set W := connectedComponentIn A v with hW
  have hWA : IsComp A W := ⟨v, hBA (hVB hv), rfl⟩
  have hVW : V ⊆ W := hVc.subset_connectedComponentIn hv (hVB.trans hBA)
  obtain ⟨g, αG, b, hg, hαG, hb, he⟩ := hT.2 W hWA
  have hG := conf_of_ext hg
  have hWs : W ⊆ A := connectedComponentIn_subset _ _
  -- the word of `T` is the mean of `b`
  have hbm := N25_6Fin.mean_spec hb
  have hu : ∀ u ∈ H, hvalue T (localCoord g u) - chi K * αG u = b.mean u := fun u hu => by
    have h1 : Represents (U := hWin) (regular hWin b.mean) H (word (localCoord g) αG (chi K) T) := fun φ _ => by
      rw [← he]
      exact coord_apply hA hAH hT.1 hWs hG hαG φ
    have h2 : Represents (U := hWin) (regular hWin b.mean) H b.mean := fun φ _ =>
      N25_2.regular_apply (N37_3Cy.locInt_harmH hbm.1) φ
    exact (N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H subset_rfl (word_harm hA hAH hT.1 hWs hG hαG) h1 hu).symm.trans
      (N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H subset_rfl hbm.1 h2 hu)
  have t : Two W (localCoord g) F := ⟨hG, hF.1, hF.2.injOn, fun w hw => hVW (hF.2.mapsTo hw)⟩
  refine ⟨_, t.finite_over (finite_bad b), fun x hx hbk => ?_⟩
  have hbk' : Bank W F x := by
    obtain ⟨r, hr, h⟩ := hbk
    exact ⟨r, hr, bankChart_mono hWs h fun w hw => t.maps (shift_mem hw.1 x)⟩
  obtain ⟨c, hc⟩ := side_limit t hb hαG hα hu hbk' fun h => hx ⟨hbk', h⟩
  refine ⟨c, ?_⟩
  obtain ⟨r, hr, h⟩ := hbk
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, y - x ∈ Ioo (-(r / 2)) (r / 2) := by
    have h1 : Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 0) := by
      have h : Continuous fun y : ℝ => y - x := continuous_id.sub continuous_const
      have h' := h.tendsto x
      rwa [sub_self] at h'
    exact h1.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hc, hnear] with y h1 hy
  have h2 := N27_1Fin.oddAcross_lim (ho r _ h (fun w hw => hVB (hF.2.mapsTo (shift_mem hw.1 x))) (r / 2) ⟨by linarith, by linarith⟩) _ hy
  have h3 : Tendsto (fun w : ℂ => w + ((-x : ℝ) : ℂ)) (𝓝[H] (y : ℂ)) (𝓝[H] ((y - x : ℝ) : ℂ)) := by
    have := tendsto_shift (-x) y
    rwa [← sub_eq_add_neg] at this
  have h4 := (h2.comp h3).add h1
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : F w ∈ B := hVB (hF.2.mapsTo hw)
  obtain ⟨g1, a1, a2⟩ := hM
  obtain ⟨g2, b1, b2⟩ := hT.1
  have b1' : Harmonic B g2 := fun w hw => b1 w (hBA hw)
  have b2' : Represents T B g2 := fun φ hφ => b2 φ (hφ.trans hBA)
  have hBH : B ⊆ points hWin := hBA.trans hAH
  simp only [comp_apply]
  rw [show w + ((-x : ℝ) : ℂ) + x = w by push_cast; ring, N27_3K1.hvalue_sub hB hBH a1 b1' a2 b2' hw',
    word, N26_2.hvalue_eq hB hBH a1 a2 hw', N26_2.hvalue_eq hB hBH b1' b2' hw']
  ring

theorem off2_eq (L R : Curve) : off2 L R = off L ∩ off R := by
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun h => h2 (.inl h)⟩, h1, fun h => h2 (.inr h)⟩
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    exact ⟨h1, fun h => h.elim h2 h3⟩

theorem isOpen_off2 (L R : Curve) : IsOpen (off2 L R) := by
  rw [off2_eq]; exact (isOpen_off L).inter (isOpen_off R)

/-- **`PieceStep`.** -/
theorem pieceStep : PieceStep := by
  classical
  intro K z L R T₁ T₂ M _ a
  refine ⟨a.harm, fun V hV => ?_⟩
  obtain ⟨f, hf, hx⟩ := topStep z L R a.arcs V hV
  set F := localCoord f with hFd
  have hF : IsConformalBijection F H V := conf_of_ext hf
  have hOH : off2 L R ⊆ H := sdiff_subset
  have hOL : off2 L R ⊆ off L := by rw [off2_eq]; exact inter_subset_left
  have hOR : off2 L R ⊆ off R := by rw [off2_eq]; exact inter_subset_right
  have hO := isOpen_off2 L R
  have hVs : V ⊆ off2 L R := SphereTopology.isComp_subset hV
  obtain ⟨α, hα⟩ := IGBlueprint.Lib.N31_5Fin.Com.exists_lift_H hF.1 hF.2.injOn
  obtain ⟨E₁, hE₁, h1⟩ := one_side (isOpen_off L) sdiff_subset hO hOL a.pieceL a.harm a.oddL hV hF hα
  obtain ⟨E₂, hE₂, h2⟩ := one_side (isOpen_off R) sdiff_subset hO hOR a.pieceR a.harm a.oddR hV hF hα
  set U := word F α (chi K) M with hU
  set E : Finset ℝ := (hE₁.union hE₂).toFinset with hE
  have hlim : ∀ x ∉ E, ∃ c : ℝ, ∀ᶠ y : ℝ in 𝓝 x, Tendsto U (𝓝[H] (y : ℂ)) (𝓝 c) := fun x hxE => by
    have hxE' : x ∉ E₁ ∪ E₂ := fun h => hxE ((Finite.mem_toFinset _).2 h)
    obtain ⟨r, hr, h | h⟩ := hx x
    · exact h1 x (fun h => hxE' (.inl h)) ⟨r, hr, h⟩
    · exact h2 x (fun h => hxE' (.inr h)) ⟨r, hr, h⟩
  let b : Steps := ⟨fun x => limUnder (𝓝[H] (x : ℂ)) U, E⟩
  have hval : ∀ {y c : ℝ}, Tendsto U (𝓝[H] (y : ℂ)) (𝓝 c) → b.value y = c := fun {y c} h => by
    have := Two.neBot y
    exact h.limUnder_eq
  have hb : b.valid := fun x hxE => by
    obtain ⟨c, hc⟩ := hlim x hxE
    filter_upwards [hc] with y hy
    rw [hval hy, hval hc.self_of_nhds]
  have hbm := N25_6Fin.mean_spec hb
  have hUh : Harmonic H U := word_harm hO hOH a.harm hVs hF hα
  obtain ⟨C, hC⟩ := hbm.2.1
  have hbd : ∀ r, chartBound (fun w => -1 * b.mean w) r := fun r => chartBound_smul (chartBound_bdd hC) _
  have hzero := vanish (D := fun w => U w - b.mean w) (hUh.sub hbm.1) E.finite_toSet
    (fun x hxE => by
      obtain ⟨c, hc⟩ := hlim x hxE
      have h3 := hc.self_of_nhds.sub (hbm.2.2 x hxE)
      rwa [hval hc.self_of_nhds, sub_self] at h3)
    (fun x => ⟨1, one_pos, by
      have h3 := chartBound_add (word_growth hO hV hF hα (χ := chi K) a.grows x)
        (chartBound_smul (chartBound_bdd (f := fun w => b.mean (w + x)) fun w hw => hC _ (shift_mem hw x)) (-1))
      convert h3 using 2 with w
      ring⟩)
    ⟨1, one_pos, by
      have h3 := chartBound_add (word_growth_inf hO hV hF hα (χ := chi K) a.grows)
        (chartBound_smul (chartBound_bdd (f := fun w => b.mean (ivt w)) fun w hw => hC _ (ivt_mem hw)) (-1))
      convert h3 using 2 with w
      simp only [comp_apply]
      ring⟩
  refine ⟨f, α, b, hf, hα, hb, N25_2Pin.fld_ext fun φ => ?_⟩
  rw [coord_apply hO hOH a.harm hVs hF hα φ, N25_2.regular_apply (N37_3Cy.locInt_harmH hbm.1) φ]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show U w * φ w = b.mean w * φ w
  by_cases hw : w ∈ H
  · rw [sub_eq_zero.1 (hzero w hw)]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h), mul_zero, mul_zero]

/-- At a bank of `A` the mean `M` and the mean `T` have the same boundary values. -/
theorem same_bank {A B V : Set ℂ} {F : ℂ → ℂ} {T M : HField} (hAH : A ⊆ H) (hB : IsOpen B) (hBA : B ⊆ A) (hT : HarmonicDist T A)
    (hM : HarmonicDist M B) (ho : inheritsOn A B T M) (hVB : V ⊆ B) (hF : IsConformalBijection F H V) {x r : ℝ}
    (h : bankChart A r fun w => F (w + x)) : Tendsto (fun w => hvalue M (F w) - hvalue T (F w)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hr := h.1
  have h2 := N27_1Fin.oddAcross_lim (ho r _ h (fun w hw => hVB (hF.2.mapsTo (shift_mem hw.1 x))) (r / 2) ⟨by linarith, by linarith⟩) 0
    ⟨by linarith, by linarith⟩
  have h3 := tendsto_shift (-x) x
  rw [add_neg_cancel] at h3
  refine (h2.comp h3).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : F w ∈ B := hVB (hF.2.mapsTo hw)
  obtain ⟨g1, a1, a2⟩ := hM
  obtain ⟨g2, b1, b2⟩ := hT
  have b1' : Harmonic B g2 := fun w hw => b1 w (hBA hw)
  have b2' : Represents T B g2 := fun φ hφ => b2 φ (hφ.trans hBA)
  have hBH : B ⊆ points hWin := hBA.trans hAH
  simp only [comp_apply]
  rw [show w + ((-x : ℝ) : ℂ) + x = w by push_cast; ring, N27_3K1.hvalue_sub hB hBH a1 b1' a2 b2' hw',
    N26_2.hvalue_eq hB hBH a1 a2 hw', N26_2.hvalue_eq hB hBH b1' b2' hw']

/-- **`UniqStep`.** -/
theorem uniqStep : UniqStep := by
  intro K z L R L' R' T₁ T₂ M M' a a' eL eR φ hφ
  have hOH : off2 L R ⊆ H := sdiff_subset
  have hOL : off2 L R ⊆ off L := by rw [off2_eq]; exact inter_subset_left
  have hOR : off2 L R ⊆ off R := by rw [off2_eq]; exact inter_subset_right
  have hO := isOpen_off2 L R
  have e2 : off2 L' R' = off2 L R := by rw [off2_eq, off2_eq, eL, eR]
  have hM' : HarmonicDist M' (off2 L R) := by rw [← e2]; exact a'.harm
  have oL : inheritsOn (off L) (off2 L R) T₁ M' := by rw [← e2, eL]; exact a'.oddL
  have oR : inheritsOn (off R) (off2 L R) T₂ M' := by rw [← e2, eR]; exact a'.oddR
  have key : ∀ u ∈ off2 L R, hvalue M u = hvalue M' u := by
    intro u hu
    set V := connectedComponentIn (off2 L R) u
    have hV : IsComp (off2 L R) V := ⟨u, hu, rfl⟩
    have hV' : IsComp (off2 L' R') V := by rw [e2]; exact hV
    obtain ⟨f, hf, hx⟩ := topStep z L R a.arcs V hV
    set F := localCoord f
    have hF : IsConformalBijection F H V := conf_of_ext hf
    have hVs : V ⊆ off2 L R := SphereTopology.isComp_subset hV
    obtain ⟨α, hα⟩ := N31_5Fin.Com.exists_lift_H hF.1 hF.2.injOn
    have hsub : ∀ w, word F α (chi K) M w - word F α (chi K) M' w = hvalue M (F w) - hvalue M' (F w) := fun w => by
      unfold word; ring
    have hzero := vanish (D := fun w => word F α (chi K) M w - word F α (chi K) M' w)
      ((word_harm hO hOH a.harm hVs hF hα).sub (word_harm hO hOH hM' hVs hF hα)) finite_empty
      (fun x _ => by
        obtain ⟨r, -, h | h⟩ := hx x
        · have h1 := (same_bank sdiff_subset hO hOL a.pieceL.1 a.harm a.oddL hVs hF h).sub
            (same_bank sdiff_subset hO hOL a.pieceL.1 hM' oL hVs hF h)
          rw [sub_zero] at h1
          exact h1.congr fun w => by rw [hsub]; ring
        · have h1 := (same_bank sdiff_subset hO hOR a.pieceR.1 a.harm a.oddR hVs hF h).sub
            (same_bank sdiff_subset hO hOR a.pieceR.1 hM' oR hVs hF h)
          rw [sub_zero] at h1
          exact h1.congr fun w => by rw [hsub]; ring)
      (fun x => ⟨1, one_pos, by
        have h3 := chartBound_add (word_growth hO hV hF hα (χ := chi K) a.grows x)
          (chartBound_smul (word_growth (isOpen_off2 L' R') hV' hF hα (χ := chi K) a'.grows x) (-1))
        convert h3 using 2 with w
        ring⟩)
      ⟨1, one_pos, by
        have h3 := chartBound_add (word_growth_inf hO hV hF hα (χ := chi K) a.grows)
          (chartBound_smul (word_growth_inf (isOpen_off2 L' R') hV' hF hα (χ := chi K) a'.grows) (-1))
        convert h3 using 2 with w
        simp only [comp_apply]
        ring⟩
    obtain ⟨w, hw, rfl⟩ := hF.2.surjOn (mem_connectedComponentIn hu : u ∈ V)
    have h4 := hzero w hw
    simp only [hsub] at h4
    exact sub_eq_zero.1 h4
  rw [(harm_hvalue hO hOH a.harm).2 φ hφ, (harm_hvalue hO hOH hM').2 φ hφ]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show hvalue M w * φ w = hvalue M' w * φ w
  by_cases hw : w ∈ off2 L R
  · rw [key w hw]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ h), mul_zero, mul_zero]

end IGBlueprint.Lib.N43_5Fin
