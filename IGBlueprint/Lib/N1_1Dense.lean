import IGBlueprint.Lib.MathlibAll
import InteractingSLE.Foundations.Loewner.YuanCharacterisationMarkov
import InteractingSLE.Foundations.Loewner.ConformalImage

/-!
# Node 1.1, step 1: lifts at a dense set of cut times suffice

The restart statement is used at countably many stops (rational clock values, IG.tex 199-201), so
lifts of the remaining path are available only for cut times in a dense set. The printed route
extends them to all cut times by a cluster-set argument (IG.tex 208-215). Here the same end is
reached quantitatively: Yuan's local growth estimate holds at the good cut times (as in Leo's
proof of `exists_loewner_of_hasContinuousOwnFuture`), and for a cut time `s` with a good `r ≤ s`
close to it, `g_{K_s} = g_L ∘ g_{K_r}` with `L = g_{K_r}(K_s \ K_r)` a small hull, so Leo's
`IsMapOut.norm_sub_center_le` carries the estimate from `r` to `s`. Then Leo's
`exists_loewner_of_localGrowth` gives the Loewner chain (`exists_loewner_of_dense`).
-/

set_option autoImplicit false
noncomputable section

open Complex Set Metric Filter Topology Function
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open InteractingSLE InteractingSLE.YuanCharacterisation InteractingSLE.ConformalImage

/-- A continuous own future after the cut time `r`. -/
def OwnFutureAt (η : ℝ → ℂ) (S r : ℝ) : Prop :=
  ∃ β : ℝ → ℂ, ContinuousOn β (Icc r S) ∧ MapsTo β (Icc r S) Hbar ∧
    ∀ u ∈ Icc r S, invExt (fillH (η '' Icc 0 r)) (β u) = η u

/-- **Yuan's theorem from own futures at left-dense cut times.** -/
theorem exists_loewner_of_dense {η : ℝ → ℂ} {S : ℝ} (hS : 0 < S)
    (hη : ContinuousOn η (Icc 0 S)) (h0 : η 0 = 0) (hHbar : MapsTo η (Icc 0 S) Hbar)
    (hmono : StrictMonoOn (fun t => fillH (η '' Icc 0 t)) (Icc 0 S))
    (hD : ∀ s ∈ Ico 0 S, ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ OwnFutureAt η S r) :
    ∃ W : ℝ → ℝ, Continuous W ∧ W 0 = 0 ∧ ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Icc 0 S) ∧
      ContinuousOn σ (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, QuantumZipper.fwdHull W (σ t) = fillH (η '' Icc 0 t) := by
  obtain ⟨C₁, hC₁, hcmp⟩ := le_mul_hmIoo
  have hcmp' : HmComparison C₁ := hcmp
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn hη
  set R := |M| + 1 with hRdef
  have hRpos : 0 < R := by positivity
  have hηR : ∀ u ∈ Icc 0 S, ‖η u‖ ≤ R := fun u hu => by
    linarith [hM u hu, le_abs_self M]
  -- the local growth estimate at the good cut times (Leo's argument)
  have hA : ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ S → t - s ≤ δ →
      OwnFutureAt η S s → ∃ x : ℝ, ∀ z ∈ fillH (η '' Icc 0 t) \ fillH (η '' Icc 0 s),
        ‖ConformalImage.mapOut (fillH (η '' Icc 0 s)) z - x‖ ≤ ε := by
    intro ε hε
    set K₀ := 480 * C₁ + 1 with hK₀
    have hK₀pos : 0 < K₀ := by positivity
    set d := min R (ε ^ 2 / (K₀ ^ 2 * R)) with hd
    have hdpos : 0 < d := lt_min hRpos (by positivity)
    have hdR : d ≤ R := min_le_left _ _
    have hρ : 2 * (240 * C₁ * √(d * R)) ≤ ε := by
      have h1 : d * R ≤ (ε / K₀) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right R (ε ^ 2 / (K₀ ^ 2 * R))) hRpos.le
        rw [← hd] at this
        calc d * R ≤ ε ^ 2 / (K₀ ^ 2 * R) * R := this
          _ = (ε / K₀) ^ 2 := by field_simp
      have h2 : √(d * R) ≤ ε / K₀ := Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
      have h3 : 480 * C₁ * √(d * R) ≤ 480 * C₁ * (ε / K₀) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : 480 * C₁ * (ε / K₀) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hK₀pos]
        nlinarith
      linarith
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hη) d hdpos
    refine ⟨δ / 2, by positivity, fun s t hs hst htS hts hown => ?_⟩
    rcases eq_or_lt_of_le hst with hst' | hst'
    · refine ⟨0, fun z hz => ?_⟩
      rw [hst'] at hz
      exact absurd hz.1 hz.2
    obtain ⟨β, hβc, hβH, hβ⟩ := hown
    obtain ⟨F, hext, hFfr, hFeq⟩ := exists_isBdryExt_invExt hs
      (hη.mono (Icc_subset_Icc_right (hst'.trans_le htS).le))
      (fun u hu => hHbar ⟨hu.1, hu.2.trans (hst'.trans_le htS).le⟩) h0
    have hβ' : ∀ u ∈ Icc s t, F (β u) = η u := fun u hu => by
      have hu' : u ∈ Icc s S := ⟨hu.1, hu.2.trans htS⟩
      rw [← hFeq (hβH hu'), hβ u hu']
    have hosc : ∀ u ∈ Icc s t, ‖η u - η s‖ ≤ d := by
      intro u hu
      have := hδu u ⟨hs.trans hu.1, hu.2.trans htS⟩ s ⟨hs, (hst'.trans_le htS).le⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])
      rw [dist_eq_norm] at this
      exact this.le
    obtain ⟨x, hx⟩ := exists_forall_norm_lift_sub_le hC₁ hcmp'
      (hη.mono (Icc_subset_Icc_right htS)) h0 (fun u hu => hHbar ⟨hu.1, hu.2.trans htS⟩)
      (fun u hu => hηR u ⟨hu.1, hu.2.trans htS⟩) hs hst' hdpos hdR hosc hext
      (hβc.mono (Icc_subset_Icc_right htS)) (fun u hu => hβH ⟨hu.1, hu.2.trans htS⟩) hβ'
    have htr : ∀ u ∈ Ioc s t, η u ∈ H \ fillH (η '' Icc 0 s) →
        ‖ConformalImage.mapOut (fillH (η '' Icc 0 s)) (η u) - x‖ ≤ 240 * C₁ * √(d * R) := by
      intro u hu hηu
      have hu' : u ∈ Icc s t := Ioc_subset_Icc_self hu
      have hβuH : β u ∈ H := by
        by_contra hn
        have hfr := hFfr ⟨hβH ⟨hu'.1, hu'.2.trans htS⟩, hn⟩
        rw [hext.hull.isOpen.frontier_eq, hβ' u hu'] at hfr
        exact hfr.2 hηu
      have hgβ := (hext.mem (β u) hβuH).2
      rw [hβ' u hu'] at hgβ
      rw [hgβ]
      exact hx u hu' hβuH
    refine ⟨x, fun z hz => ?_⟩
    have := norm_mapOut_sub_le_of_trace (R := R + 1) (by linarith) hη h0
      (fun u hu => by linarith [hηR u hu]) hs hst htS htr hz
    linarith
  -- from the good cut times to all cut times
  refine exists_loewner_of_localGrowth hS hη h0 hmono fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, hA'⟩ := hA (ε / 6) (by positivity)
  refine ⟨δ₁ / 2, by positivity, fun s t hs hst htS hts => ?_⟩
  rcases eq_or_lt_of_le hst with hst' | hst'
  · refine ⟨0, fun z hz => ?_⟩
    rw [hst'] at hz
    exact absurd hz.1 hz.2
  have hsS : s < S := hst'.trans_le htS
  obtain ⟨r, hr0, hrs, hsr, hown⟩ := hD s ⟨hs, hsS⟩ (δ₁ / 2) (by positivity)
  obtain ⟨x, hx⟩ := hA' r t hr0 (hrs.trans hst) htS (by linarith) hown
  set K : ℝ → Set ℂ := fun u => fillH (η '' Icc 0 u) with hK
  have hKh : ∀ u ∈ Icc 0 S, IsHPHull (K u) := fun u hu =>
    isHPHull_fillH_image (hη.mono (Icc_subset_Icc_right hu.2)) hu.1 h0
  have hKmono : ∀ a ∈ Icc 0 S, ∀ b ∈ Icc 0 S, a ≤ b → K a ⊆ K b := fun a ha b hb hab => by
    rcases eq_or_lt_of_le hab with hab' | hlt
    · rw [hab']
    · exact (hmono ha hb hlt).le
  have hr : r ∈ Icc 0 S := ⟨hr0, hrs.trans hsS.le⟩
  have hs' : s ∈ Icc 0 S := ⟨hs, hsS.le⟩
  have ht' : t ∈ Icc 0 S := ⟨hs.trans hst, htS⟩
  have hrsK := hKmono r hr s hs' hrs
  have hstK := hKmono s hs' t ht' hst
  have hgr := ConformalImage.isMapOut_mapOut (hKh r hr)
  set L := ConformalImage.mapOut (K r) '' (K s \ K r) with hL
  have hLh : IsHPHull L := hgr.isHPHull_image (hKh r hr) (hKh s hs') hrsK
  have hcomp := (ConformalImage.isMapOut_mapOut (hKh s hs')).eqOn (hKh s hs')
    (hgr.comp (hKh r hr) (hKh s hs') hrsK (ConformalImage.isMapOut_mapOut hLh))
  have hLx : L ⊆ closedBall (x : ℂ) (ε / 6) := by
    rintro _ ⟨z', hz', rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hx z' ⟨hstK hz'.1, hz'.2⟩
  refine ⟨x, fun z hz => ?_⟩
  have hzH : z ∈ H := (hKh t ht').1 hz.1
  have hzr : z ∉ K r := fun h => hz.2 (hrsK h)
  have hv := hx z ⟨hz.1, hzr⟩
  have hvH : ConformalImage.mapOut (K r) z ∈ H := hgr.1.2.mapsTo ⟨hzH, hzr⟩
  have hvL : ConformalImage.mapOut (K r) z ∉ L := by
    rintro ⟨z', hz', hzz'⟩
    have := hgr.1.2.injOn ⟨(hKh s hs').1 hz'.1, hz'.2⟩ ⟨hzH, hzr⟩ hzz'
    exact hz.2 (this ▸ hz'.1)
  have hest := (ConformalImage.isMapOut_mapOut hLh).norm_sub_center_le hLh (by positivity : (0 : ℝ) < ε / 6)
    hLx ⟨hvH, hvL⟩
  rw [hcomp ⟨hzH, hz.2⟩]
  simp only [Function.comp_apply]
  linarith

end IGBlueprint.Lib.N1_1
