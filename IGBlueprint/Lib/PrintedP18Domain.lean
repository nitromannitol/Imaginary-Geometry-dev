import IGBlueprint.Lib.PrintedP4Full3Root
import IGBlueprint.Lib.PrintedP4LawDomain

/-!
# IG IV, Theorem 1.8 in a simply connected domain, with whole interior lines

The half-plane statement, applied to the field read in the chart. The lines, their times, the helper
lines and the sets they cover are read in the chart; the mean goes back to the domain with the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.PrintedIV1_8

namespace IGBlueprint.PrintedIV.Domain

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
theorem test_moved {c : Chart} (hc : c.good) (k : ℝ) (φ : Test c.D) :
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

/-- Version 3 with narrow gaps in a simply connected domain `c.D`. The lines, their times, the
helper lines and the sets they cover are read in the chart; the field, its mean and the
conditional laws are those on the domain. -/
def CommutationDomainFull2Narrow : Prop :=
  ∀ (c : Chart), c.good → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h₀ : Ω → Fld c.D), flowing k → b.valid →
    Measurable h₀ → HasLawOn P h₀ (gffLaw c.D (c.mean k b)) →
    let h : Ω → HField := fun ω => c.pull k (h₀ ω)
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
    BoundaryNarrow x φ →
  ∀ (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, if ρ j ω = ⊤ then rayWhole (z i) (γ i) k (θ i) ω
          else if ρ j ω = ⊥ then 0
          else rayPast (z i) (γ i) k (θ i) (ρ j ω).toReal ω)) (ξ j)
    let before : (j : Fin N) → Ω → {l : Fin N // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- whether nothing of an interior line is drawn is known to the earlier pieces
    (∀ j i, ξ j = .inr i → Known P (observed (before j)) {ω | ρ j ω = ⊥}) →
    -- each stop is a stopping time of its line together with the earlier pieces
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ (t : EReal)}) →
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    -- the positions alone
    let geo := fun ω j => Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) (rec₁ j ω)
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => if ρ j ω = ⊤ then rayAll (z i) (γ i) k (θ i) ω
          else if ρ j ω = ⊥ then ∅
          else raySeen (z i) (γ i) k (θ i) (fun ω => (ρ j ω).toReal) ω) (ξ j)
    let all : Ω → Set ℂ := fun ω => ⋃ j, seen j ω
    let rest : Ω → Set ℂ := fun ω => H \ all ω
    let others : Fin N → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    AEMeasurable record P ∧
    ∃ M : Ω → Fld c.D,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (c.f '' rest ω)) ∧
      GreenGiven P (readSigma P record) h₀ M (fun ω => c.f '' rest ω) ∧
      -- the mean is a function of the record
      (∀ χ : Test c.D, ∃ F : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) → ℝ,
        Measurable F ∧ ∀ᵐ ω ∂P, M ω χ = F (record ω)) ∧
      (∀ᵐ ω ∂P,
        (∀ j i, ξ j = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, (u : EReal) < ρ j ω → BankedIn k (c.pull k (M ω)) A (rest ω) u) ∧
        (∀ j i, ξ j = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
            BankedIn k (c.pull k (M ω)) B (rest ω) u) ∧
        (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
          Tendsto (hvalue (c.pull k (M ω))) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) ∧
        (∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ s : ℝ, ρ j ω = (s : EReal) → s ∈ A.I → A.pos s ∉ others j ω →
            tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) s ∧
            ∀ t, s < t → (∀ v ∈ Ioc s t, v ∈ A.I ∧ A.pos v ∉ others j ω) →
              ∃ n a c, s < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
                (∀ v ∈ Icc a c, A.pos v ∉ others j ω) ∧
                joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (rest ω)
                  (A.piece a c)) ∧
        (∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
          ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
            (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ others j ω) →
            ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
              (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others j ω) ∧
              joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i)) (rest ω)
                (linePiece (η i ω) a c)) ∧
        -- an interior line of which nothing is drawn, from its start up to its first contact
        (∀ i : Fin q, (∀ j, ξ j = .inr i → ρ j ω = ⊥) → z i ∉ all ω →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          let pr : Seed := .flow k 0 0
          (∀ᶠ m : ℕ in atTop,
            let D : TravelDisk := ⟨z i, (1/2 : ℝ)^m⟩
            let g := moveField (around D.collar (z i)) (z i) (θ i * pr.σ) (h ω)
            let c := D.graph pr.q (z i) (reduceField (Seed.flow pr.q 0 0).r g)
            insideCompactly D.outer hWin ∧ Disjoint (points D.outer) (all ω) ∧
              ∃ t, Ray.live (around hWin (z i)) (γ i ω) t ∧
                Ray.front hWin (z i) (γ i ω) t = c.map (translate (z i))) ∧
          ∀ t ∈ A.I, (∀ v ∈ A.I, v ≤ t → A.pos v ∉ all ω) →
            ∃ n a c, a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ all ω) ∧
              joinedBy (Passage.ray hWin (zs n) (C (.inr i) n ω) k (θ i)) (rest ω)
                (A.piece a c))) ∧
      -- given the positions alone, the law is a mixture over the integers
      ∃ (J : Ω → (Fin N → ℤ))
        (K : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) → Measure (Fin N → ℤ))
        (Mv : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) × (Fin N → ℤ) → Fld c.D),
        Given P geo J K ∧ Measurable Mv ∧ (∀ᵐ ω ∂P, M ω = Mv (geo ω, J ω)) ∧
        ∀ ψ : Test c.D, condExp (readSigma P geo) P (fun ω => cis (h₀ ω ψ)) =ᵐ[P]
          fun ω => ∑' a : Fin N → ℤ,
            ((K (geo ω) {a}).toReal : ℂ) *
              charGaussian (Mv (geo ω, a) ψ) (greenCov (c.f '' rest ω) ψ ψ)

/-- **Theorem 1.8 in a simply connected domain, full form, narrow gaps.** -/
theorem commutationDomainFull2Narrow_holds : CommutationDomainFull2Narrow := by
  intro c hc Ω _ P _ k b h₀ hk hb hm hlaw h p q x φ z θ η ζ γ hη hγ hind hnar N ξ σ ρ hσ hζ hmono
    rec₁ before hzero hsl hsr zs C hzs hC record geo seen all rest others
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h₀ hm hlaw
  obtain ⟨hrec, M, hharm, ⟨hMm, hMread, hMcf⟩, hmean, hbank, J, K, Mv, hgiven, hMv, hae, hcf⟩ :=
    commutationHalfPlaneFull2Narrow_holds Ω P k b h hk hb hh hlaw' p q x φ z θ η ζ γ hη hγ hind hnar
      N ξ σ ρ hσ hζ hmono hzero hsl hsr zs C hzs hC
  have hopen : ∀ ω, IsOpen (rest ω) := by
    intro ω
    have hcl : ∀ j, IsClosed (seen j ω) := by
      intro j
      show IsClosed (Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => if ρ j ω = ⊤ then rayAll (z i) (γ i) k (θ i) ω
          else if ρ j ω = ⊥ then ∅
          else raySeen (z i) (γ i) k (θ i) (fun ω => (ρ j ω).toReal) ω) (ξ j))
      cases ξ j with
      | inl i => exact isClosed_closure
      | inr i =>
        simp only [Sum.elim_inr]
        split_ifs
        · exact isClosed_closure
        · exact isClosed_empty
        · exact isClosed_closure
    exact hWin.isOpen.sdiff (isClosed_iUnion_of_finite hcl)
  have hsub : ∀ ω, rest ω ⊆ points hWin := fun ω => sdiff_subset
  have hmv : Measurable (moved c k) :=
    IGBlueprint.Lib.N9_5Fin.meas_pull (Chart.inv_conformal hc) (Chart.cont_shift hc k)
  refine ⟨hrec, fun ω => moved c k (M ω), ?_, ?_, ?_, ?_, J, K, fun a => moved c k (Mv a),
    hgiven, hmv.comp hMv, ?_, ?_⟩
  · filter_upwards [hharm] with ω hω
    exact harmonic_moved hc k (hopen ω) (hsub ω) hω
  · exact green_moved hc k hopen hsub ⟨hMm, hMread, hMcf⟩
  · intro χ
    obtain ⟨ψ, c₀, -, hX, -⟩ := test_moved hc k χ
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
    obtain ⟨ψ', c₀, hf, hX, hcov⟩ := test_moved hc k ψ
    have e1 : (fun ω => cis (h₀ ω ψ)) = cis c₀ • fun ω => cis (h ω ψ') := by
      funext ω
      simp only [Pi.smul_apply, smul_eq_mul, hf (h₀ ω), cis, h]
      push_cast
      rw [add_mul, Complex.exp_add, mul_comm]
    rw [e1]
    refine (condExp_smul (cis c₀) (fun ω => cis (h ω ψ')) (readSigma P geo)).trans ?_
    filter_upwards [hcf ψ'] with ω hω
    rw [Pi.smul_apply, hω, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [hX, hcov _ (hopen ω) (hsub ω)]
    have : cis c₀ * charGaussian (Mv (geo ω, a) ψ') (greenCov (rest ω) ψ' ψ')
        = charGaussian (Mv (geo ω, a) ψ' + c₀) (greenCov (rest ω) ψ' ψ') := by
      simp only [charGaussian, cis, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← this]
    ring

end IGBlueprint.PrintedIV.Domain
