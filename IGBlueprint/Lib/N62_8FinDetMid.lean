import IGBlueprint.Lib.N62_8FinDetFld
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N27_4FinPock

/-!
# Node 62.8: `GermStep`

`real_log`: a logarithm of the derivative of a real germ, real on the real line.
`germStep`: the restarted stage and the sample of the cap are compared by `Rigid`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

/-- A logarithm of a nonvanishing function which is positive on the diameter. -/
theorem real_log {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 2)) (hne : ∀ z ∈ ball (0 : ℂ) 2, h z ≠ 0)
    (hr : ∀ x : ℝ, |x| < 2 → (h x).im = 0 ∧ 0 < (h x).re) :
    ∃ ϑ : ℂ → ℂ, DifferentiableOn ℂ ϑ (ball 0 2) ∧ (∀ z ∈ ball (0 : ℂ) 2, Complex.exp (ϑ z) = h z) ∧
      ∀ x : ℝ, |x| < 2 → (ϑ x).im = 0 := by
  have h0 := hr 0 (by simp)
  rw [Complex.ofReal_zero] at h0
  have h00 : h 0 = (((h 0).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0.1])
  have h0n : h 0 ≠ 0 := hne 0 (mem_ball_self two_pos)
  have hm : MapsTo (fun w : ℂ => 2 * w) (ball 0 1) (ball 0 2) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_two]; linarith
  have hm' : MapsTo (fun w : ℂ => w / 2) (ball 0 2) (ball 0 1) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_div, Complex.norm_two]; linarith
  obtain ⟨L, hL, hL0, hLe⟩ := N21_3.exists_log_ball (h := fun w => h (2 * w) / h 0)
    ((hd.comp (by fun_prop) hm).div_const _) (fun w hw => div_ne_zero (hne _ (hm hw)) h0n)
    (by simp only [mul_zero]; exact div_self h0n)
  set ϑ : ℂ → ℂ := fun z => L (z / 2) + (Real.log (h 0).re : ℝ) with hϑ
  have hϑd : DifferentiableOn ℂ ϑ (ball 0 2) := (hL.comp (by fun_prop) hm').add (differentiableOn_const _)
  have hϑe : ∀ z ∈ ball (0 : ℂ) 2, Complex.exp (ϑ z) = h z := fun z hz => by
    simp only [hϑ]
    rw [Complex.exp_add, hLe _ (hm' hz), ← Complex.ofReal_exp, Real.exp_log h0.2, ← h00,
      mul_div_cancel₀ z (two_ne_zero' ℂ), div_mul_cancel₀ _ h0n]
  refine ⟨ϑ, hϑd, hϑe, fun x hx => ?_⟩
  have hb : ∀ y ∈ Ioo (-2 : ℝ) 2, (y : ℂ) ∈ ball (0 : ℂ) 2 := fun y hy => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hy
  have h1 := N29_1.connected_turn_constant (U := Ioo (-2 : ℝ) 2) isPreconnected_Ioo (d := fun y : ℝ => (ϑ y).im)
    (Complex.continuous_im.comp_continuousOn (hϑd.continuousOn.comp Complex.continuous_ofReal.continuousOn hb))
    (fun y hy => by
      have h2 := argOf_exp (ϑ y)
      have h3 := hr y (abs_lt.2 hy)
      have h4 : h y = (((h y).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h3.1])
      rw [hϑe _ (hb y hy), h4] at h2
      obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff h2 (N27_3Fin.argOf_of_pos h3.2)
      exact ⟨j, by rw [← hj, sub_zero]⟩)
    (abs_lt.1 hx) (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by constructor <;> norm_num)
  have h5 : (ϑ ((0 : ℝ) : ℂ)).im = 0 := by
    simp only [hϑ, Complex.ofReal_zero, zero_div, hL0, zero_add, Complex.ofReal_im]
  exact h1.trans h5

theorem pull_restrict {U V W : Window} (hVU : V ≤ U) {f : ℂ → ℂ} {a : ℂ → ℝ} (σ : ℝ)
    (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W)) (hm : MapsTo f (points W) (points V))
    (ha : ContinuousOn a (points W)) (h : Fld U) :
    coordField W f a σ (restrictField V h) = coordField W f a σ h := by
  unfold coordField
  rw [← N21_2.pullAdd_id_restrict hVU, N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hVU
    continuousOn_const hd hi hm (ha.const_mul _)]
  exact N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) fun z _ => zero_add _

variable {k : ℝ}

/-- **Piece 2.** -/
theorem germStep (hk : flowing k) : GermStep k := by
  intro U O V S θ q t x₀ s' t' h w X g d A C R T τ hR hr hG hM hP hO hVO hi hT hC
  obtain ⟨c₁, g₁, hcg, heq⟩ := hT
  obtain ⟨e1, e2⟩ := Prod.mk.inj heq
  have hland := hG.landing _ _ _ hC.land
  have hcapH : ∀ z ∈ points d.cap, z ∈ H := fun z hz => by rw [cap_points] at hz; exact hz.1
  obtain ⟨G, Gd, Gi, G0, GH, Gr, Gz, hτ, Ge, Gs, Gl⟩ := exists_germ hG.ready.1 hG.gen hG.contW hG.zero hM.marks hC.land
    hC.cont hC.inj hC.diff (fun z hz => hcapH _ (hC.up hz)) hC.foot hC.wall hC.arc hC.off hC.window
  obtain ⟨⟨hc1, hc2⟩, -⟩ := landing_facts hG.ready.1 hG.gen hG.contW hG.zero hM.marks hC.land
  have hsub : halfDisk 2 ⊆ ball (0 : ℂ) 2 := fun z hz => hz.2
  have ho : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  obtain ⟨ϑ, ϑd, ϑe, ϑr⟩ := real_log (Gd.deriv isOpen_ball)
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball Gd Gi hz) fun x hx => (Gr x hx).2
  obtain ⟨b, gb, Wb, b0, bl, bs⟩ := hM.restart _ _ _ hC.land
  have R₀ : N43_1Fin.Rst X b τ := ⟨hG.gen, gb, hG.contW, Wb, hG.zero, b0, hτ, hC.land.1, bl, bs, hG.simple.1⟩
  -- the argument of the chart of the cap
  obtain ⟨i1, i2, i3, -⟩ := hi
  have hL : Lift (halfDisk 2) R.chart.f R.arg := by have := i2.1; rwa [i1] at this
  have hTc : MapsTo T (halfDisk 2) (points d.cap) := hC.up
  have hfe : ∀ z ∈ halfDisk 2, R.chart.f =ᶠ[𝓝 z] localCoord d.F ∘ T := fun z hz => by
    filter_upwards [ho.mem_nhds hz] with v hv using (hC.coord v (subset_closure hv)).symm
  set ψ : ℂ → ℝ := fun z => R.arg z - d.arg (T z) with hψ
  have hψc : ContinuousOn ψ (halfDisk 2) := hL.1.sub (hP.lift.1.comp hC.diff.continuousOn hTc)
  have hψa : ∀ z ∈ halfDisk 2, ArgOf (ψ z) (deriv T z) := fun z hz => by
    refine N28_2P2b.argOf_diff' (z := deriv (localCoord d.F) (T z)) ?_ (hP.lift.2 _ (hTc hz))
    have h1 := hL.2 z hz
    rw [(hfe z hz).deriv_eq, deriv_comp z (hP.diff.differentiableAt (d.cap.isOpen.mem_nhds (hTc hz)))
      (hC.diff.differentiableAt (ho.mem_nhds hz))] at h1
    exact h1
  obtain ⟨n, hn⟩ := cap_active (k := k) (ϑ := ϑ) R₀ g (Gd.mono hsub) (Gi.mono hsub) GH (ϑd.continuousOn.mono hsub)
    (fun z hz => ϑe z (hsub hz)) (fun z hz => by
      have h1 := Gz z (half_sub_base hz)
      rw [R₀.unzip_spec.2 _ (GH hz)] at h1
      exact (pt_inj h1).symm) hψc hψa
  -- the field of the cap
  have hd2 : DifferentiableOn ℂ T (points (hCap 2)) := by rw [cap_pts]; exact hC.diff
  have hi2 : InjOn T (points (hCap 2)) := by rw [cap_pts]; exact hC.inj.mono subset_closure
  have hm2 : MapsTo T (points (hCap 2)) (points d.cap) := by rw [cap_pts]; exact hTc
  have hinc : R.incidentField k C (restrictField V (restrictField O h)) = coordField (hCap 2) T ψ (chi k) g := by
    have hci := (coord_inj hP.maps hP.inj).mono (cap_rim hP.pos)
    have hcm : MapsTo (localCoord d.F) (points d.cap) (points U) := fun z hz => value_mem hP.maps (cap_rim hP.pos hz)
    rw [coord_change hP.diff hci hcm hP.lift hP.field (a := ψ) hd2 hi2 hm2 (by rw [cap_pts]; exact hψc)]
    have hfd : DifferentiableOn ℂ (localCoord d.F ∘ T) (points (hCap 2)) := hP.diff.comp hd2 hm2
    have hfi : InjOn (localCoord d.F ∘ T) (points (hCap 2)) := hci.comp hi2 hm2
    have hfa : ContinuousOn (fun z => ψ z + d.arg (T z)) (points (hCap 2)) := by
      rw [cap_pts]; exact hψc.add (hP.lift.1.comp hC.diff.continuousOn hTc)
    have hfV : MapsTo (localCoord d.F ∘ T) (points (hCap 2)) (points V) := fun z hz => by
      rw [cap_pts] at hz
      rw [Function.comp, hC.coord z (subset_closure hz)]
      exact i3 ⟨z, hz, rfl⟩
    have h1 : R.incidentField k C (restrictField V (restrictField O h)) =
        coordField (hCap 2) (localCoord d.F ∘ T) (fun z => ψ z + d.arg (T z)) (chi k)
          (shift (restrictField V (restrictField O h)) (-C.offset)) :=
      N4_6FieldRead.pullAdd_congr_on _ (fun z hz => by
        rw [cap_pts] at hz; exact (hC.coord z (subset_closure hz)).symm) fun z _ => by simp only [hψ, sub_add_cancel]
    rw [h1, hP.offset, neg_neg, N21_2.restrictField_trans hVO hO, ← N21_2.restrict_shift (hVO.trans hO),
      pull_restrict (hVO.trans hO) _ hfd hfi hfV hfa]
    exact N21_2.pullAdd_shift_window hfd hfi (hfV.mono_right (hVO.trans hO)) (hfa.const_mul _) h _
  rw [hinc, hn] at e2
  have hn0 := zero_turn hk (hr _ hcg) (hr _ hland) hc1 Gd Gi G0 GH Gr Gl ϑd ϑr e2.symm
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at e2
  have hop : N62_4.openingWord (Word.one d.s 0 q) = N62_4.openingWord (X.reword w τ) := by
    have h1 := cum_one d.s q le_rfl
    have h2 : (Word.one d.s 0 q).cum d.s.opp 0 = 0 := N27_4Fin.one_cum_opp
    unfold N62_4.openingWord
    revert h1 h2 hc1 hc2
    cases d.s <;> intro hc1 hc2 h1 h2 <;> simp only [Side.opp] at hc2 h2 <;> rw [hc1, hc2, h1, h2]
  obtain ⟨t₁, ht₁, σ, -, σc, σm, σr, σa, σf⟩ := hR _ _ _ _ _ _ hcg hland hop G ϑ 2 two_pos Gd Gi G0 GH ϑd ϑe
    (fun x hx => ⟨(Gr x hx).1, ϑr x hx⟩)
    (fun s y hy _ => by
      revert hy
      cases d.s <;> cases s <;> simp [Word.sites, Word.one, Word.atSide, Side.select])
    Gs e2.symm (3 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨c₁, G, t₁, σ, e1, Gz, ht₁, σc, σm, σr, σa, σf⟩

end IGBlueprint.Lib.N62_8Fin
