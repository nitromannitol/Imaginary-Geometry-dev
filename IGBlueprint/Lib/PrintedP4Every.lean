import IGBlueprint.Lib.PrintedIV17Holds

/-!
Theorem 1.7 of Imaginary Geometry IV: the rule of interaction at every common point of two flow lines,
each started inside the domain or on the real line.

`InteractionHalfPlane` states the rule at first contacts, at fresh visits, and at every common point of two
lines from inside. For a line from the real line and a line from inside, the second may return to a point
of itself; the statements below include those later visits. The line from the real line is covered near the
point by a ray from a dense start, and `two_ray_rule` holds at every common point of the two rays.

Common points on the boundary of the domain are not covered here (the print allows starts and hits there).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE

namespace IGBlueprint.PrintedIV.Domain

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.P4K4
open IGBlueprint.PrintedIV.Assembly

/-- A ray and a line from the real line of one field: the rule in both orders at every common point of the
half-plane. -/
theorem ruleAt_ray_line_every {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      ∀ s t, A.pairedAt B s t → A.pos s ∈ H → RuleAt k A B s t ∧ RuleAt k B A t s := by
  obtain ⟨d, hd, -⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H) Subset.rfl subset_closure
  have hγ' : ∀ i, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (d i) φ h
      (fun ω => halfRay k φ b (d i) (h ω)) := fun i =>
    half_sample hk hb hlaw (hd.1 (mem_range_self i))
  have h1 : ∀ᵐ ω ∂P, ∀ i, ∀ s t,
      let A := Passage.ray hWin z (γ ω) k θ
      let C := Passage.ray hWin (d i) (halfRay k φ b (d i) (h ω)) k φ
      A.pairedAt C s t → MeetRule k A C s t ∧ MeetRule k C A t s := by
    refine ae_all_iff.2 fun i => ?_
    have hs : ∀ j : Fin 2, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (![z, d i] j)
        (![θ, φ] j) h fun ω => ![γ ω, halfRay k φ b (d i) (h ω)] j := fun j => by
      fin_cases j
      exacts [hγ, hγ' i]
    exact two_ray_rule (P := P) (k := k) (U := hWin) (m := b.mean) hk ![z, d i] ![θ, φ]
      IGBlueprint.Lib.N6_4Fin.greenian_hWin IGBlueprint.Lib.N25_6Fin.hWin_ne_top
      IGBlueprint.Lib.N4_1.isConnected_H (IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb).1
      (h := h) (γ := fun ω => ![γ ω, halfRay k φ b (d i) (h ω)]) (by exact hlaw) hs
  have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
  have hfresh := ae_boundary_line_fresh P k hk b hb h hlaw x φ (fun ω => boundaryPassage k φ (X ω))
    ⟨hr, X, hX, rfl⟩
  filter_upwards [cover_of coverShared_holds P k x φ hk b hb hr h hh hlaw X hX d hd, h1, hF, hfresh]
    with ω cov r1 fa0 fr
  intro A B s t hp hH
  obtain ⟨-, cov⟩ := cov
  have pA : IsPath A := (show Fine (around hWin z) (γ ω) from fa0).isPath
  have htI : t ∈ B.I := by
    obtain ⟨e, he, hsub, -⟩ := hp.2.1
    exact hsub ⟨by linarith, by linarith⟩
  have hsI : s ∈ A.I := by
    obtain ⟨e, he, hsub, -⟩ := hp.1
    exact hsub ⟨by linarith, by linarith⟩
  obtain ⟨i, τ, hC, tw⟩ := cov t (fr.2.2.2 t htI) (hp.2.2 ▸ hH)
  have q := r1 i s τ ⟨hp.1, hC.1, hp.2.2.trans tw.pos.symm⟩
  exact ⟨RuleAt.tr (twin_refl pA hsI) tw ⟨q.1.1, q.1.2.1⟩, RuleAt.tr tw (twin_refl pA hsI) ⟨q.2.1, q.2.2.1⟩⟩

/-- In the half-plane: at every common point in `H` of the two lines, the rule of Theorem 1.7 holds, or the
two have come along together and go on together. -/
theorem interaction_every_halfPlane {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hg : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P h s₁ θ₁ A) (hB : IsLine k b P h s₂ θ₂ B) :
    ∀ᵐ ω ∂P, ∀ s t, (A ω).pairedAt (B ω) s t → (A ω).pos s ∈ H → Meets k (A ω) (B ω) s t := by
  have half := Assembly.flow_line_interaction_halfPlane P k hk b hb h hg hlaw s₁ s₂ θ₁ θ₂ A B hA hB
  cases s₁ with
  | inner z =>
    cases s₂ with
    | inner w =>
      filter_upwards [half] with ω h1 s t hp _
      exact h1.2.2.1 trivial trivial s t hp
    | bdry y =>
      obtain ⟨γ, hγ, rfl⟩ := hA
      obtain ⟨hr, Y, hY, rfl⟩ := hB
      filter_upwards [ruleAt_ray_line_every P k y θ₁ θ₂ z hk b hb hr h hg hlaw γ hγ Y hY] with ω h1 s t hp hH
      exact (h1 s t hp hH).1
  | bdry x =>
    cases s₂ with
    | inner w =>
      obtain ⟨hr, X, hX, rfl⟩ := hA
      obtain ⟨δ, hδ, rfl⟩ := hB
      filter_upwards [ruleAt_ray_line_every P k x θ₂ θ₁ w hk b hb hr h hg hlaw δ hδ X hX] with ω h1 s t hp hH
      exact (h1 t s ⟨hp.2.1, hp.1, hp.2.2.symm⟩ (hp.2.2 ▸ hH)).2
    | bdry y =>
      filter_upwards [half, ae_boundary_line_fresh P k hk b hb h hlaw x θ₁ A hA,
        ae_boundary_line_fresh P k hk b hb h hlaw y θ₂ B hB] with ω h1 ha hc s t hp hH
      have hs : s ∈ (A ω).I := by
        obtain ⟨e, he, hsub, -⟩ := hp.1
        exact hsub ⟨by linarith, by linarith⟩
      have ht : t ∈ (B ω).I := by
        obtain ⟨e, he, hsub, -⟩ := hp.2.1
        exact hsub ⟨by linarith, by linarith⟩
      exact h1.2.1 s t ⟨ha.2.2.2 s hs, hc.2.2.2 t ht, hp.2.2⟩ hH

/-- The same in a simply connected domain: times and common points are those of the chart. -/
theorem interaction_every_domain (c : Chart) (hc : c.good) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → Fld c.D) (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b)))
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A)
    (hB : IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B) :
    ∀ᵐ ω ∂P, ∀ s t, (A ω).pairedAt (B ω) s t → (A ω).pos s ∈ H → Meets k (A ω) (B ω) s t := by
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h hm hlaw
  exact interaction_every_halfPlane P k hk b hb _ hh hlaw' s₁ s₂ θ₁ θ₂ A B hA hB

end IGBlueprint.PrintedIV.Domain
