import IGBlueprint.Lib.PrintedP18Stops
import IGBlueprint.Lib.PrintedP4AnyStops
import IGBlueprint.Lib.PrintedP4LawDomain

/-!
# IG IV, Theorem 1.8: stops in any order in a domain, and the integers of the mixture

"Fix `N ∈ ℕ`. For each `1 ≤ j ≤ N`, suppose that `ξⱼ` are non-random and that `τⱼ` is a stopping time for
the filtration `F_t^j`": nothing is said on the order of two stops of one line. "Then the conditional law
of `h` given `F` is that of a GFF on `D_N` with flow line boundary conditions with angle `θ_{ξⱼ}` on each
of `η_{ξⱼ}([0,τⱼ])` and the same boundary conditions as `h` on `∂D`", "where `h` is defined up to a global
multiple of `2πχ` if `D = ℂ`."

1. `CommutationDomainAnyOrderFor`: the law in a simply connected domain, stops in any order. It follows
   from the half plane form (`domainAnyOrder_of_halfPlane`), and without the clause on the integers from the
   half plane form without it (`domainAnyStops_of_halfPlane`).
2. `WindingPlane`: in the plane, given the positions alone, every mean of the mixture which has positive
   weight has the flow line heights of the pieces up to `2πχ nᵢ` on the line `i`, with one integer for all
   pieces of that line. The stops there have no order either: `SurveyRun.legal` asks for none.

The clause on the integers is our reading of flow line boundary conditions when the number of turns of a
line around its start is not seen; the print does not write it out.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint.PrintedIV.Domain

/-! The transport of test functions, as in the proof for stops in time order. -/

section Transport
variable {U V : Window} {F G : ℂ → ℂ}
/-- The change of variables for the pushed test function. -/
private theorem int_push (hF : IsConformalBijection F V U) (u : ℂ → ℝ) (φ : Test V) :
    ∫ w, u w * confPushTest hF φ w = ∫ z, u (F z) * φ z := by
  obtain ⟨P, hPs, -, hPu, hPj⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := U)
    (b := fun _ => 0) hF.1 hF.2.injOn hF.2.mapsTo continuousOn_const
  have e : P φ = confPushTest hF φ := by
    refine IGBlueprint.Lib.N9_5.push_unique (fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF.1 hF.2.injOn hz) φ (hPs φ) ?_ (hPj φ)
      fun z hz => IGBlueprint.Lib.N9_5Fin.confPush_val hF φ hz
    rw [show F '' points V = points U from hF.2.image_eq]
    exact (confPushTest hF φ).tsupport_subset
  rw [← e]
  exact hPu u φ

/-- Pushing a test function there and back gives it again. -/
private theorem push_push (hF : IsConformalBijection F V U) (hG : IsConformalBijection G U V)
    (hFG : ∀ w ∈ points U, F (G w) = w) (φ : Test U) :
    confPushTest hF (confPushTest hG φ) = φ := by
  refine TestFunction.ext fun w => ?_
  by_cases hw : w ∈ points U
  swap
  · rw [image_eq_zero_of_notMem_tsupport fun h => hw ((confPushTest hF _).tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)]
  have hz : G w ∈ points V := hG.2.mapsTo hw
  have h1 : HasDerivAt (F ∘ G) (deriv F (G w) * deriv G w) w :=
    (hF.1.differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt.comp w
      (hG.1.differentiableAt (U.isOpen.mem_nhds hw)).hasDerivAt
  have h2 : HasDerivAt (F ∘ G) 1 w := by
    refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hw] with y hy
    exact hFG y hy
  have h3 : ‖deriv F (G w)‖ * ‖deriv G w‖ = 1 := by
    rw [← norm_mul, h1.unique h2, norm_one]
  have e1 := IGBlueprint.Lib.N9_5Fin.confPush_val hF (confPushTest hG φ) hz
  have e2 := IGBlueprint.Lib.N9_5Fin.confPush_val hG φ hw
  rw [hFG w hw] at e1
  rw [← e2, ← e1, mul_assoc, ← mul_pow, h3, one_pow, mul_one]

end Transport

/-- A test function on the domain, read on the half-plane: the values of the field and of a mean at it
differ from those on the half-plane by one constant, and the Green covariances agree. -/
private theorem test_moved' {c : Chart} (hc : c.good) (k : ℝ) (φ : Test c.D) :
    ∃ (ψ : Test hWin) (c₀ : ℝ), (∀ h₀ : Fld c.D, h₀ φ = c.pull k h₀ ψ + c₀) ∧
      (∀ X : HField, moved c k X φ = X ψ + c₀) ∧
      ∀ A : Set ℂ, IsOpen A → A ⊆ points hWin → greenCov (c.f '' A) φ φ = greenCov A ψ ψ := by
  have hi := Chart.inv_conformal hc
  set ψ : Test hWin := confPushTest hi φ with hψ
  refine ⟨ψ, ∫ z, chi k * c.a z * ψ z, fun h₀ => ?_, fun X => ?_, fun A hA hAH => ?_⟩
  · have e : c.pull k h₀ ψ = h₀ φ + ∫ z, -chi k * c.a z * ψ z := by
      show pullAdd hWin c.f (fun z => -chi k * c.a z) h₀ ψ = _
      rw [IGBlueprint.Lib.N9_5Fin.pull_eq hc.2.1 (Chart.cont_back hc k), hψ,
        push_push hc.2.1 hi (Chart.f_inv hc)]
    rw [e]
    simp only [neg_mul, integral_neg]
    ring
  · rw [moved, IGBlueprint.Lib.N9_5Fin.pull_eq hi (Chart.cont_shift hc k), hψ,
      int_push hi (fun z => chi k * c.a z) φ]
  · have hO := Chart.isOpen_image hc hA hAH
    have hsub : c.f '' A ⊆ points c.D := (image_mono hAH).trans hc.2.1.2.mapsTo.image_subset
    have hgo : IsConformalBijection c.inv (c.f '' A) A := by
      refine ⟨hi.1.mono hsub, ?_, hi.2.injOn.mono hsub, fun z hz => ?_⟩
      · rintro w ⟨z, hz, rfl⟩
        rwa [Chart.inv_f hc z (hAH hz)]
      · exact ⟨c.f z, mem_image_of_mem _ hz, Chart.inv_f hc z (hAH hz)⟩
    exact (IGBlueprint.Lib.N21_1Pair.covariance_conformal_subdomain (U := c.D) (V := hWin)
      (O := ⟨c.f '' A, hO⟩) (Q := ⟨A, hA⟩) hi hsub hgo φ φ).symm

/-- The law in the upper half plane. `M` is the mean of the field given the
pieces, `J` the integers, `K` their law given the positions, `Mv` the mean for given positions and integers. -/
def PartsH {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω)
    (M : Ω → HField) (J : Ω → (Fin N → ℤ)) (K : (Fin N → Piece) → Measure (Fin N → ℤ))
    (Mv : (Fin N → Piece) × (Fin N → ℤ) → HField) : Prop :=
  (∀ᵐ ω ∂P, HarmonicDist (M ω) (S.rest ω)) ∧
  GreenGiven P (readSigma P S.record) S.h M S.rest ∧
  -- the mean is a function of the pieces
  (∀ χ : HTest, ∃ F : (Fin N → Piece) → ℝ,
    Measurable F ∧ ∀ᵐ ω ∂P, M ω χ = F (S.record ω)) ∧
  -- flow line boundary values on the pieces, the given values on the rest of the boundary
  (∀ᵐ ω ∂P,
    (∀ j i, S.ξ j = .inr i → ∀ u ∈ (S.ray i ω).I, (u : EReal) < S.ρ j ω →
      BankedIn S.k (M ω) (S.ray i ω) (S.rest ω) u) ∧
    (∀ j i, S.ξ j = .inl i → ∀ u ∈ (S.line i ω).I,
      (S.line i ω).pos u ∈ S.η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < S.σ j ω} →
        BankedIn S.k (M ω) (S.line i ω) (S.rest ω) u) ∧
    ∀ y : ℝ, (∀ j, (y : ℂ) ∉ S.seen j ω) → y ∉ S.b.changes →
      Tendsto (hvalue (M ω)) (𝓝[S.rest ω] (y : ℂ)) (𝓝 (S.b.value y))) ∧
  -- given the positions alone, a mixture over the integers
  Given P S.geo J K ∧ Measurable Mv ∧ (∀ᵐ ω ∂P, M ω = Mv (S.geo ω, J ω)) ∧
  ∀ ψ : HTest, condExp (readSigma P S.geo) P (fun ω => cis (S.h ω ψ)) =ᵐ[P]
    fun ω => ∑' a : Fin N → ℤ,
      ((K (S.geo ω) {a}).toReal : ℂ) *
        charGaussian (Mv (S.geo ω, a) ψ) (greenCov (S.rest ω) ψ ψ)

/-- Every mean of the mixture which has positive weight has the flow line heights of the drawn pieces up to
`2πχ n i` on the line `i` from inside, with one integer for all its pieces, and exactly the heights of the
lines from the boundary and the given boundary values. -/
def TurnsH {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω)
    (K : (Fin N → Piece) → Measure (Fin N → ℤ)) (Mv : (Fin N → Piece) × (Fin N → ℤ) → HField) : Prop :=
  ∀ᵐ ω ∂P, ∀ a : Fin N → ℤ, K (S.geo ω) {a} ≠ 0 →
    ∃ n : Fin q → ℤ,
      HarmonicDist (Mv (S.geo ω, a)) (S.rest ω) ∧
      (∀ j i, S.ξ j = .inr i → ∀ u ∈ (S.ray i ω).I, (u : EReal) < S.ρ j ω →
        BankedShift S.k (Mv (S.geo ω, a)) (S.ray i ω) (S.rest ω) u (2 * π * chi S.k * n i)) ∧
      (∀ j i, S.ξ j = .inl i → ∀ u ∈ (S.line i ω).I,
        (S.line i ω).pos u ∈ S.η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < S.σ j ω} →
          BankedIn S.k (Mv (S.geo ω, a)) (S.line i ω) (S.rest ω) u) ∧
      ∀ y : ℝ, (∀ j, (y : ℂ) ∉ S.seen j ω) → y ∉ S.b.changes →
        Tendsto (hvalue (Mv (S.geo ω, a))) (𝓝[S.rest ω] (y : ℂ)) (𝓝 (S.b.value y))

/-- The law in the domain `c.D`: `h₀` is the field there, `S` has the lines, the stops and the field read in
the chart. `M` is the mean of the field given the pieces, `J` the integers, `K` their law given the positions,
`Mv` the mean for given positions and integers. -/
def PartsD (c : Chart) {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω)
    (h₀ : Ω → Fld c.D) (M : Ω → Fld c.D) (J : Ω → (Fin N → ℤ)) (K : (Fin N → Piece) → Measure (Fin N → ℤ))
    (Mv : (Fin N → Piece) × (Fin N → ℤ) → Fld c.D) : Prop :=
  (∀ᵐ ω ∂P, HarmonicDist (M ω) (c.f '' S.rest ω)) ∧
  GreenGiven P (readSigma P S.record) h₀ M (fun ω => c.f '' S.rest ω) ∧
  -- the mean is a function of the pieces
  (∀ χ : Test c.D, ∃ F : (Fin N → Piece) → ℝ,
    Measurable F ∧ ∀ᵐ ω ∂P, M ω χ = F (S.record ω)) ∧
  -- flow line boundary values on the pieces, the given values on the rest of the boundary
  (∀ᵐ ω ∂P,
    (∀ j i, S.ξ j = .inr i → ∀ u ∈ (S.ray i ω).I, (u : EReal) < S.ρ j ω →
      BankedIn S.k (c.pull S.k (M ω)) (S.ray i ω) (S.rest ω) u) ∧
    (∀ j i, S.ξ j = .inl i → ∀ u ∈ (S.line i ω).I,
      (S.line i ω).pos u ∈ S.η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < S.σ j ω} →
        BankedIn S.k (c.pull S.k (M ω)) (S.line i ω) (S.rest ω) u) ∧
    ∀ y : ℝ, (∀ j, (y : ℂ) ∉ S.seen j ω) → y ∉ S.b.changes →
      Tendsto (hvalue (c.pull S.k (M ω))) (𝓝[S.rest ω] (y : ℂ)) (𝓝 (S.b.value y))) ∧
  -- given the positions alone, a mixture over the integers
  Given P S.geo J K ∧ Measurable Mv ∧ (∀ᵐ ω ∂P, M ω = Mv (S.geo ω, J ω)) ∧
  ∀ ψ : Test c.D, condExp (readSigma P S.geo) P (fun ω => cis (h₀ ω ψ)) =ᵐ[P]
    fun ω => ∑' a : Fin N → ℤ,
      ((K (S.geo ω) {a}).toReal : ℂ) *
        charGaussian (Mv (S.geo ω, a) ψ) (greenCov (c.f '' S.rest ω) ψ ψ)

/-- Every mean of the mixture which has positive weight has the flow line heights of the drawn pieces up to
`2πχ n i` on the line `i` from inside, with one integer for all its pieces, and exactly the heights of the
lines from the boundary and the given boundary values. -/
def TurnsD (c : Chart) {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω)
    (K : (Fin N → Piece) → Measure (Fin N → ℤ)) (Mv : (Fin N → Piece) × (Fin N → ℤ) → Fld c.D) : Prop :=
  ∀ᵐ ω ∂P, ∀ a : Fin N → ℤ, K (S.geo ω) {a} ≠ 0 →
    ∃ n : Fin q → ℤ,
      HarmonicDist (Mv (S.geo ω, a)) (c.f '' S.rest ω) ∧
      (∀ j i, S.ξ j = .inr i → ∀ u ∈ (S.ray i ω).I, (u : EReal) < S.ρ j ω →
        BankedShift S.k (c.pull S.k (Mv (S.geo ω, a))) (S.ray i ω) (S.rest ω) u (2 * π * chi S.k * n i)) ∧
      (∀ j i, S.ξ j = .inl i → ∀ u ∈ (S.line i ω).I,
        (S.line i ω).pos u ∈ S.η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < S.σ j ω} →
          BankedIn S.k (c.pull S.k (Mv (S.geo ω, a))) (S.line i ω) (S.rest ω) u) ∧
      ∀ y : ℝ, (∀ j, (y : ℂ) ∉ S.seen j ω) → y ∉ S.b.changes →
        Tendsto (hvalue (c.pull S.k (Mv (S.geo ω, a)))) (𝓝[S.rest ω] (y : ℂ)) (𝓝 (S.b.value y))

/-- The law with the integers in the upper half plane: the conclusion of `CommutationHalfPlaneAnyOrderFor`. -/
def LawIntegersH {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  AEMeasurable S.record P ∧ ∃ M J K Mv, PartsH P S M J K Mv ∧ TurnsH P S K Mv

/-- The same in the domain `c.D`. -/
def LawIntegersD (c : Chart) {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Lines p q N Ω) (h₀ : Ω → Fld c.D) : Prop :=
  AEMeasurable S.record P ∧ ∃ M J K Mv, PartsD c P S h₀ M J K Mv ∧ TurnsD c P S K Mv

/-- The law in the domain `c.D`, without the clause on the integers. -/
def LawD (c : Chart) {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Lines p q N Ω) (h₀ : Ω → Fld c.D) : Prop :=
  AEMeasurable S.record P ∧ ∃ M J K Mv, PartsD c P S h₀ M J K Mv

/-- The half plane form with the hypotheses written out gives the one about `Lines`. -/
theorem lawIntegersH_of_anyOrder {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyOrderFor Gap) : InHalfPlane Gap LawIntegersH := by
  intro p q N Ω _ P _ S hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hS
  obtain ⟨a1, M, a2, a3, a4, a5, J, K, Mv, a6, a7, a8, a9, a10⟩ :=
    H₀ Ω P S.k S.b S.h h1 h2 h3 h4 p q S.x S.φ S.z S.θ S.η S.ζ S.γ h5 h6 h7 h8 N S.ξ S.σ S.ρ h9 h10
      h11 h12 h13 S.zs S.C h14 h15
  exact ⟨a1, M, J, K, Mv,
    ⟨a2, a3, a4, a5.mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2.1⟩, a6, a7, a8, a9⟩, a10⟩

/-- The same for the proved form, which has no clause on the integers. -/
theorem lawH_of_anyStops {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyStopsFor Gap) : InHalfPlane Gap LawH := by
  intro p q N Ω _ P _ S hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hS
  obtain ⟨a1, M, a2, a3, a4, a5, J, K, Mv, a6, a7, a8, a9⟩ :=
    H₀ Ω P S.k S.b S.h h1 h2 h3 h4 p q S.x S.φ S.z S.θ S.η S.ζ S.γ h5 h6 h7 h8 N S.ξ S.σ S.ρ h9 h10
      h11 h12 h13 S.zs S.C h14 h15
  exact ⟨a1, M, a2, a3, a4, a5.mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2.1⟩, J, K, Mv, a6, a7, a8, a9⟩

/-- `T` holds for all lines and stops in every simply connected domain, `T` a statement about the field on
the domain. -/
def OnDomains (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop)
    (T : ∀ (c : Chart) {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω], Measure Ω → Lines p q N Ω →
      (Ω → Fld c.D) → Prop) : Prop :=
  ∀ (c : Chart), c.good →
  ∀ (p q N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Lines p q N Ω) (h₀ : Ω → Fld c.D), Measurable h₀ →
    HasLawOn P h₀ (gffLaw c.D (c.mean S.k S.b)) → S.h = (fun ω => c.pull S.k (h₀ ω)) →
    S.legal Gap P → T c P S h₀

/-- **Theorem 1.8, the law, in a simply connected domain, stops in any order**, with the integers. -/
def CommutationDomainAnyOrderFor (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  OnDomains Gap LawIntegersD

/-- The same without the clause on the integers. -/
def CommutationDomainAnyStopsFor (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  OnDomains Gap LawD

/-- Under the gaps below `π` of the proved law. -/
def CommutationDomainAnyOrderNarrow : Prop :=
  CommutationDomainAnyOrderFor fun _ x φ => BoundaryNarrow x φ

/-- The points which are left are open. -/
theorem Lines.isOpen_rest {p q N : ℕ} {Ω : Type} (S : Lines p q N Ω) (ω : Ω) : IsOpen (S.rest ω) := by
  have hcl : ∀ j, IsClosed (S.seen j ω) := by
    intro j
    unfold Lines.seen
    cases S.ξ j with
    | inl i => exact isClosed_closure
    | inr i =>
      simp only [Sum.elim_inr]
      split_ifs
      · exact isClosed_closure
      · exact isClosed_empty
      · exact isClosed_closure
  exact hWin.isOpen.sdiff (isClosed_iUnion_of_finite hcl)

/-- The transport of the law from the half plane to the domain. -/
theorem partsD_of_partsH {c : Chart} (hc : c.good) {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Lines p q N Ω} {h₀ : Ω → Fld c.D} (hSh : S.h = fun ω => c.pull S.k (h₀ ω))
    {M : Ω → HField} {J : Ω → (Fin N → ℤ)} {K : (Fin N → Piece) → Measure (Fin N → ℤ)}
    {Mv : (Fin N → Piece) × (Fin N → ℤ) → HField} (H₀ : PartsH P S M J K Mv) :
    PartsD c P S h₀ (fun ω => moved c S.k (M ω)) J K (fun a => moved c S.k (Mv a)) := by
  obtain ⟨hharm, hG, hmean, hbank, hgiven, hMv, hae, hcf⟩ := H₀
  rw [hSh] at hG
  have hopen := S.isOpen_rest
  have hsub : ∀ ω, S.rest ω ⊆ points hWin := fun ω => sdiff_subset
  have hmv : Measurable (moved c S.k) :=
    IGBlueprint.Lib.N9_5Fin.meas_pull (Chart.inv_conformal hc) (Chart.cont_shift hc S.k)
  refine ⟨?_, ?_, ?_, ?_, hgiven, hmv.comp hMv, ?_, ?_⟩
  · filter_upwards [hharm] with ω hω
    exact harmonic_moved hc S.k (hopen ω) (hsub ω) hω
  · exact green_moved hc S.k hopen hsub hG
  · intro χ
    obtain ⟨ψ, c₀, -, hX, -⟩ := test_moved' hc S.k χ
    obtain ⟨F, hF, hFe⟩ := hmean ψ
    refine ⟨fun r => F r + c₀, hF.add_const _, ?_⟩
    filter_upwards [hFe] with ω hω
    rw [hX, hω]
  · filter_upwards [hbank] with ω hω
    simp only [pull_moved hc]
    exact hω
  · filter_upwards [hae] with ω hω
    rw [hω]
  · intro ψ
    obtain ⟨ψ', c₀, hf, hX, hcov⟩ := test_moved' hc S.k ψ
    have e1 : (fun ω => cis (h₀ ω ψ)) = cis c₀ • fun ω => cis (S.h ω ψ') := by
      funext ω
      simp only [Pi.smul_apply, smul_eq_mul, hf (h₀ ω), cis, hSh]
      push_cast
      rw [add_mul, Complex.exp_add, mul_comm]
    rw [e1]
    refine (condExp_smul (cis c₀) (fun ω => cis (S.h ω ψ')) (readSigma P S.geo)).trans ?_
    filter_upwards [hcf ψ'] with ω hω
    rw [Pi.smul_apply, hω, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [hX, hcov _ (hopen ω) (hsub ω)]
    have : cis c₀ * charGaussian (Mv (S.geo ω, a) ψ') (greenCov (S.rest ω) ψ' ψ')
        = charGaussian (Mv (S.geo ω, a) ψ' + c₀) (greenCov (S.rest ω) ψ' ψ') := by
      simp only [charGaussian, cis, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← this]
    ring

/-- The transport of the clause on the integers. -/
theorem turnsD_of_turnsH {c : Chart} (hc : c.good) {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Lines p q N Ω} {K : (Fin N → Piece) → Measure (Fin N → ℤ)}
    {Mv : (Fin N → Piece) × (Fin N → ℤ) → HField} (H₀ : TurnsH P S K Mv) :
    TurnsD c P S K (fun a => moved c S.k (Mv a)) := by
  filter_upwards [H₀] with ω hω a ha
  obtain ⟨n, h1, h2⟩ := hω a ha
  refine ⟨n, harmonic_moved hc S.k (S.isOpen_rest ω) sdiff_subset h1, ?_⟩
  simp only [pull_moved hc]
  exact h2

/-- **From the half plane to every simply connected domain**, with the integers. -/
theorem domainAnyOrder_of_halfPlane {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : InHalfPlane Gap LawIntegersH) : CommutationDomainAnyOrderFor Gap := by
  intro c hc p q N Ω _ P _ S h₀ _ _ hSh hS
  obtain ⟨hrec, M, J, K, Mv, h1, h2⟩ := H₀ p q N Ω P S hS
  exact ⟨hrec, _, J, K, _, partsD_of_partsH hc hSh h1, turnsD_of_turnsH hc h2⟩

/-- **The law in every simply connected domain with stops in any order**, from the proved half plane form. -/
theorem domainAnyStops_of_halfPlane {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyStopsFor Gap) : CommutationDomainAnyStopsFor Gap := by
  intro c hc p q N Ω _ P _ S h₀ _ _ hSh hS
  obtain ⟨hrec, M, a2, a3, a4, a5, J, K, Mv, a6, a7, a8, a9⟩ := lawH_of_anyStops H₀ p q N Ω P S hS
  exact ⟨hrec, _, J, K, _, partsD_of_partsH hc hSh ⟨a2, a3, a4, a5, a6, a7, a8, a9⟩⟩

/-! The plane. -/

/-- Flow line heights of the mean `N₀` on the drawn pieces, up to `n i` full turns on the line `i`: the
clause on the pieces in `SurveyRun.prescriptions`, with `n i` added to the index of the line. -/
def turned {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (r : SurveyRun d m Ω) (x : Ω)
    (N₀ : Fld d.b.U) (a : Fin n → ℤ) : Prop :=
  let V := r.complement x
  ∀ j : Fin m, ∀ t : ℚ, (r.s x j).atCut.containsTime t →
    let i := (r.s x j).label
    let z := d.z i
    let U := around d.b.U z
    let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x + a i)
    Ray.live U (r.γ x i) t → e.freshTip t →
    ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R →
      ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
      DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points V) →
      (∀ y ∈ Ioo (-R) R, f y - z ∈ e.trace t) →
      ∀ u ∈ Ioo 0 R, oddAcross u
        (fun w => hvalue N₀ (f w) - (e.mean d.p t (f w-z) - d.θ i*d.p.σ))

/-- **The integers of the mixture in the plane**: the kernel `K` and the means `N₀` can be chosen as in
`SurveyRun.mixture`, so that every mean of positive weight has the flow line heights up to full turns, one
number of turns for each line. -/
def WindingPlane : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω) (r : SurveyRun d m Ω),
    d.b = Background.plane (period d.p.q) → d.ordinary → r.legal P →
    let P₁ := P.restrict r.positive
    ∃ (M : Ω → Fld d.b.U) (K : Reports n → Measure (Charges m))
      (N₀ : Reports n × Charges m → Fld d.b.U),
      r.marked P M ∧ r.prescriptions P M ∧
      Given P₁ r.Z r.J K ∧ Measurable N₀ ∧ (∀ᵐ x ∂P₁, M x = N₀ (r.Z x, r.J x)) ∧
      (∀ φ : Test d.b.U, condExp (readSigma P₁ r.Z) P₁ (fun x => cis (r.field x φ)) =ᵐ[P₁]
        fun x => ∑' a : Charges m, ((K (r.Z x) {a}).toReal : ℂ) *
          charGaussian (N₀ (r.Z x, a) φ) (greenCov (points (r.complement x)) φ φ)) ∧
      ∀ᵐ x ∂P₁, ∀ a : Charges m, K (r.Z x) {a} ≠ 0 →
        HarmonicDist (N₀ (r.Z x, a)) (points (r.complement x)) ∧
        ∃ b : Fin n → ℤ, turned r x (N₀ (r.Z x, a)) b

/-- The statement contains the mixture of the proved plane form. -/
theorem mixture_of_windingPlane (H₀ : WindingPlane) {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (d : Survey n) (P : Measure Ω) (r : SurveyRun d m Ω)
    (hb : d.b = Background.plane (period d.p.q)) (ho : d.ordinary) (hl : r.legal P) :
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M := by
  obtain ⟨M, K, N₀, h1, h2, h3, h4, h5, h6, -⟩ := H₀ n m Ω d P r hb ho hl
  exact ⟨M, h1, h2, K, N₀, h3, h4, h5, h6⟩

end IGBlueprint.PrintedIV.P18
