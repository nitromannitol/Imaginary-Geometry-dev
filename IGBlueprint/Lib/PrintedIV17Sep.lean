import IGBlueprint.Lib.PrintedP4Domain
import IGBlueprint.Lib.P4K4Rays

/-!
# IG IV Theorem 1.7 (ii): two flow lines from the real line do not separate

A flow line from the real line has a local arc at every time, and every one of its times is fresh. With the
second clause of the interaction theorem in the half-plane, taken as a hypothesis, this gives that two such
lines which have arrived together at any common point of the half-plane leave it together, at matching
heights. So this holds at every point of a stretch which they share.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.P4K4 IGBlueprint.Lib.N28_2Fin

namespace IGBlueprint.PrintedIV.Domain

/-- **A flow line from the real line is simple, has a local arc at every time, and every one of its times is
fresh.** -/
theorem ae_boundary_line_fresh {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField) (hlaw : HasLawOn P h b.law)
    (x θ : ℝ) (A : Ω → Passage) (hA : IsLine k b P h (.bdry x) θ A) :
    ∀ᵐ ω ∂P, (A ω).I = Ioo 0 1 ∧ IsPath (A ω) ∧ InjOn (A ω).pos (Ico 0 1) ∧
      ∀ s ∈ (A ω).I, (A ω).fresh s := by
  obtain ⟨hr, X, hX, rfl⟩ := hA
  have : IsProbabilityMeasure b.law := isProb_law hlaw
  have hline : ∀ᵐ ω ∂P, X ω = b.line k x θ (h ω) := by
    obtain ⟨-, η, ζ, hF, hX'⟩ := hX
    filter_upwards [hX', IGBlueprint.Lib.N62_6Fin.line_eq_of hk.1 (d := b) hF] with ω h1 h2
    rw [h1, h2]
  have hs := ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact ae_line_sample (x := x) (θ := θ) hk hb hr)
  filter_upwards [hline, hs] with ω e ride
  obtain ⟨τ, R⟩ := ride
  rw [e]
  refine ⟨R.I, isPath_line R, R.posInj, fun s hs => ?_⟩
  have hs' : s ∈ Ioo (0 : ℝ) 1 := R.I ▸ hs
  refine ⟨R.localArc hs', ⟨hs, self_mem_Iic⟩, fun N hN hc => ?_⟩
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hsub : Icc 0 (s - d) ⊆ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨ht.1, ht.2.trans_lt (by linarith [hs'.2])⟩
  have hcl := (isCompact_Icc.image_of_continuousOn (R.posCont.mono hsub)).isClosed
  have hfar : ((boundaryPassage k θ (b.line k x θ (h ω))).I ∩ Iic s) \ N ⊆ Icc 0 (s - d) := by
    intro t ht
    have h0 : t ∈ Ioo (0 : ℝ) 1 := R.I ▸ ht.1.1
    have hts : t ≤ s := ht.1.2
    refine ⟨h0.1.le, not_lt.1 fun hlt => ht.2 (hball ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts)]
    linarith
  obtain ⟨t, ht, he⟩ := closure_minimal (image_mono hfar) hcl hc
  have := R.posInj (hsub ht) (Ioo_subset_Ico_self hs') he
  linarith [ht.2]

/-- **Two lines from the real line do not separate, at fresh points.** If the two have come along each other
to a common point of the half-plane which is fresh for both, then they leave it together, and at matching
heights. -/
theorem boundary_lines_no_separate_of (half : InteractionHalfPlane) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) (x y θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P h (.bdry x) θ₁ A) (hB : IsLine k b P h (.bdry y) θ₂ B) :
    ∀ᵐ ω ∂P, ∀ s t, (A ω).freshAt (B ω) s t → (A ω).pos s ∈ H → (A ω).sameIn (B ω) s t →
      (A ω).sameOut (B ω) s t ∧ (A ω).matchedOut (B ω) k s t := by
  filter_upwards [half P k hk b hb h hh hlaw (.bdry x) (.bdry y) θ₁ θ₂ A B hA hB]
    with ω hω s t hf hH hin
  have hm := ((hω.2.1 s t hf hH).1 hin).2
  refine ⟨?_, hm⟩
  obtain ⟨u, hu, v, hv, hsu, htv, hag⟩ := hm
  exact ⟨u, hu, v, hv, hsu, htv, hag.1⟩

/-- **Two lines from the real line do not separate.** If the two have come along each other to a common
point of the half-plane, then they leave it together, and at matching heights. -/
theorem boundary_lines_no_separate_every_of (half : InteractionHalfPlane) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) (x y θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P h (.bdry x) θ₁ A) (hB : IsLine k b P h (.bdry y) θ₂ B) :
    ∀ᵐ ω ∂P, ∀ s ∈ (A ω).I, ∀ t ∈ (B ω).I, (A ω).pos s = (B ω).pos t → (A ω).pos s ∈ H →
      (A ω).sameIn (B ω) s t → (A ω).sameOut (B ω) s t ∧ (A ω).matchedOut (B ω) k s t := by
  filter_upwards [boundary_lines_no_separate_of half P k hk b hb h hh hlaw x y θ₁ θ₂ A B hA hB,
    ae_boundary_line_fresh P k hk b hb h hlaw x θ₁ A hA,
    ae_boundary_line_fresh P k hk b hb h hlaw y θ₂ B hB] with ω h1 ha hc s hs t ht he hH hin
  exact h1 s t ⟨ha.2.2.2 s hs, hc.2.2.2 t ht, he⟩ hH hin

end IGBlueprint.PrintedIV.Domain
