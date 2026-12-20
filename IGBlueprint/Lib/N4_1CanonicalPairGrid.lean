import IGBlueprint.Lib.N4_1CanonicalPairField
import IGBlueprint.Lib.N4_1ActualPairBoundaryGrid

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 1600000 in
theorem actual_pair_field_of_canonical_grid {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {d : Curve} (hd : d.trace⊆closure (onSphere N.inner.inside))
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (hap : a.path=launchRecordMap N A d) (hbp : b.path=launchRecordMap N B d)
    (haLc : ∀ i, Continuous (a.toDrive.left A.word i)) (haRc : ∀ i, Continuous (a.toDrive.right A.word i))
    (hbLc : ∀ i, Continuous (b.toDrive.left B.word i)) (hbRc : ∀ i, Continuous (b.toDrive.right B.word i))
    (haL : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.left A.word i r.toNNReal) s)
    (haR : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.right A.word i r.toNNReal) s)
    (hbL : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.left B.word i r.toNNReal) t)
    (hbR : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.right B.word i r.toNNReal) t)
    (haL0 : ∀ i,a.toDrive.left A.word i 0=A.word.xL i) (haR0 : ∀ i,a.toDrive.right A.word i 0=A.word.xR i)
    (hbL0 : ∀ i,b.toDrive.left B.word i 0=B.word.xL i) (hbR0 : ∀ i,b.toDrive.right B.word i 0=B.word.xR i)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {e : ℕ → ℂ} (he : DenseRange e)
    {mref : ℂ → ℝ} {ψ φ : ℂ → ℂ} {α β : ℂ → ℝ}
    (hchart : EqOn (ψ ∘ localCoord A.embed) (φ ∘ localCoord B.embed) (points N.outer.inside))
    (hlift : EqOn (fun z => α (localCoord A.embed z)+A.arg z)
      (fun z => β (localCoord B.embed z)+B.arg z) (points N.outer.inside))
    (p₁ p₂ : Test N.middle.inside →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ)=against (u ∘ localCoord A.embed) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ)=against (u ∘ localCoord B.embed) φ)
    {μ ν : Measure (Fld N.middle.inside)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M₁ M₂ : Fld N.middle.inside)
    (C₁ C₂ : CoordJ → CoordJ → ℝ)
    (hC₁ : ∀ i j, C₁ i j=greenCov (H\(a.η '' Icc 0 s))
      (p₁ (comb N.middle.inside i)) (p₁ (comb N.middle.inside j)))
    (hC₂ : ∀ i j, C₂ i j=greenCov (H\(b.η '' Icc 0 t))
      (p₂ (comb N.middle.inside i)) (p₂ (comb N.middle.inside j)))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * M₁ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₁ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M₂ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₂ i j)) :
    let δ := fun z => canonicalLaunchDiscrepancy q A a s mref ψ α z-
      canonicalLaunchDiscrepancy q B b t mref φ β z
    let W₁ := fun r : ℝ => a.W r.toNNReal
    let W₂ := fun r : ℝ => b.W r.toNNReal
    (∀ ξ : Test N.middle.inside, Integrable (fun z => δ z*ξ z)) →
    (∀ ξ : Test N.middle.inside, M₁ ξ-M₂ ξ=∫ z, δ z*ξ z) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord A.embed (e k)∈H\fwdHull W₁ s →
      fwdMap W₁ s (localCoord A.embed (e k))∈{z | (gmap W₁ s (A.wall L)).re-W₁ s-η<z.re ∧
        z.re<(gmap W₁ s (A.wall R)).re-W₁ s+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q A a s mref ψ α (fwdMap W₁ s (localCoord A.embed (e k)))|≤ε) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord B.embed (e k)∈H\fwdHull W₂ t →
      fwdMap W₂ t (localCoord B.embed (e k))∈{z | (gmap W₂ t (B.wall L)).re-W₂ t-η<z.re ∧
        z.re<(gmap W₂ t (B.wall R)).re-W₂ t+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q B b t mref φ β (fwdMap W₂ t (localCoord B.embed (e k)))|≤ε) →
    Equivalent μ ν := by
  intro δ W₁ W₂ hInt hmean hgridA hgridB
  obtain ⟨hΓc,hΓ,htraceA,htraceB,hKA,hKB,hK₁,hK₂,hfill⟩ :=
    paired_record_hulls hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
  obtain ⟨hδ,hzero⟩ := canonical_pair_profile ha hb hchart hlift hfill
  have hcompare : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\fwdHull W₁ s →
      δ z=canonicalCenteredDiscrepancy q A a s mref ψ α (fwdMap W₁ s (localCoord A.embed z))-
        canonicalCenteredDiscrepancy q B b t mref φ β (fwdMap W₂ t (localCoord B.embed z)) := by
    intro z hz hzA
    have hzB : localCoord B.embed z∈H\fwdHull W₂ t :=
      ⟨(embed_pt hb hz).2,fun h => hzA.2 ((hfill z (subset_closure hz)).2 h)⟩
    unfold δ
    rw [canonical_centered_read haw ha0 hzA,canonical_centered_read hbw hb0 hzB]
  refine actual_pair_field_equiv hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
    p₁ p₂ hp₁ hp₂ M₁ M₂ δ C₁ C₂ hC₁ hC₂ hμ hν hInt hmean
    (fun z hz h => hzero z (middle_subset_outer hn hz) h)
    (paired_mean_profile_harmonic hn ha hb haw hbw ha0 hfill q hδ) ?_
  exact actual_pair_mean_boundary_grid hn ha hb hm hag hbg haw hbw ha0 hb0 hs ht hal hbl haLc haRc hbLc hbRc
    haL haR hbL hbR haL0 haR0 hbL0 hbR0 hx hL hLi hRi hRx hlA hrA hlB hrB he hK₁ hK₂ hfill hδ hcompare hgridA hgridB
end IGBlueprint.Lib.N4_1
