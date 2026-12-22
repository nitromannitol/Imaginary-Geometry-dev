import IGBlueprint.Lib.N30_4FinCurTwo
import IGBlueprint.Lib.N30_4FinRing
import IGBlueprint.Lib.N30_4FinOwL

/-!
# Node 30.4: the ray between its two stops, and the field far away

`far_field`: an event of the ray up to the second stop, the field near the ball, and the field far from the ball has
probability zero if it has probability zero whenever the far field is replaced by a function of the ray up to the first stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi N30_2FinA1

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
  {i : Fin n} {k : ℕ} {s₀ ρ : ℝ} {c : ℂ}

theorem fit1 [NeZero n] (hs : d.samples P h γ) : Fit P (run1 h γ i k s₀) := (geo1 hs).fit

theorem fit2 [NeZero n] (hs : d.samples P h γ) : Fit P (run2 h γ i k s₀ ρ c) := (geo2 hs).fit

omit [MeasurableSpace Ω] in
theorem ns1 (x : Ω) (j : Fin 1) : ((run1 h γ i k s₀).s x j).atCut ≠ .seed := by
  have h0 : (run1 h γ i k s₀).s x 0 = ⟨i, .cut (sg d γ i k s₀ x), false⟩ := snoc_last (ρ := run0 h γ) x
  rw [Subsingleton.elim j 0, h0]; simp

omit [MeasurableSpace Ω] in
theorem ns2 (x : Ω) (j : Fin 2) : ((run2 h γ i k s₀ ρ c).s x j).atCut ≠ .seed := by
  have h1 : (run2 h γ i k s₀ ρ c).s x (Fin.last 1) = ⟨i, .cut (tT d γ i k s₀ ρ c x), false⟩ := snoc_last x
  have h0 : (run2 h γ i k s₀ ρ c).s x (Fin.castSucc 0) = ⟨i, .cut (sg d γ i k s₀ x), false⟩ :=
    (snoc_s x 0).trans (snoc_last (ρ := run0 h γ) x)
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [h1]; simp
  · rw [Subsingleton.elim j 0, h0]; simp

theorem aem_R1 [NeZero n] (hs : d.samples P h γ) : AEMeasurable (run1 h γ i k s₀).R P :=
  N25_1Fin.aemeasurable_record_all (fit1 hs).2.1

theorem aem_R2 [NeZero n] (hs : d.samples P h γ) : AEMeasurable (run2 h γ i k s₀ ρ c).R P :=
  N25_1Fin.aemeasurable_record_all (fit2 hs).2.1

theorem aem_fld [NeZero n] (hs : d.samples P h γ) : AEMeasurable (run2 h γ i k s₀ ρ c).field P :=
  N30_3Fin.aemeasurable_field _ hs (fit2 hs).2.1.1 (fit2 hs).2.2

section

variable {s t : ℝ} (h01 : ρ < s) (h12 : s < t) {B O : Window} (hB : B ≤ d.b.U) (hO : O ≤ d.b.U)
  (hBs : points B ⊆ Metric.closedBall c s) (hBb : points d.b.U ∩ Metric.ball c s ⊆ points B)
  (hOt : Disjoint (points O) (Metric.ball c t)) {A : Set (Reports n × Fld B × Fld O)} (hA : MeasurableSet A)

include h01 h12 hB hO hBs hBb hOt hA

theorem far_std [NeZero n] (hP : StdAe P) (hs : d.samples P h γ)
    (H : ∀ g : Reports n → Fld O, Measurable g → ∀ᵐ x ∂P, ((run2 h γ i k s₀ ρ c).R x,
      restrictField B ((run2 h γ i k s₀ ρ c).field x), g ((run1 h γ i k s₀).R x)) ∉ A) :
    ∀ᵐ x ∂P, ((run2 h γ i k s₀ ρ c).R x, restrictField B ((run2 h γ i k s₀ ρ c).field x),
      restrictField O ((run2 h γ i k s₀ ρ c).field x)) ∉ A := by
  have hprob : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨M₁, W₁, a1, a2, a3⟩ := obs (geo1 (i := i) (k := k) (s₀ := s₀) hs) (ae_of_all _ fun x => ⟨0, ns1 x 0⟩)
  obtain ⟨M₂, W₂, b1, b2, b3⟩ := obs (geo2 (i := i) (k := k) (s₀ := s₀) (ρ := ρ) (c := c) hs) (ae_of_all _ fun x => ⟨0, ns2 x 0⟩)
  rw [field_eq (ρ := ρ) (c := c)] at a1
  refine decouple ringAc ownLocal h01 h12 hB hO hBs hBb hOt hP (aem_R1 hs) (aem_R2 hs)
    (std_rec (fit1 hs) (ae_of_all _ ns1)) (std_rec (fit2 hs) (ae_of_all _ ns2)) (ϖ := fun L => L.take 1)
    (measurable_take 1) (ae_of_all _ fun x => ?_) (aem_fld hs) a1 b1 ?_ ?_ hA H
  · rw [R1_eq, R2_eq]; rfl
  · filter_upwards [a2, a3] with x h1 h2
    rw [h1]; exact h2
  · filter_upwards [a2, b2, b3, ae_reg (fit1 (i := i) (k := k) (s₀ := s₀) hs),
      ae_reg (fit2 (i := i) (k := k) (s₀ := s₀) (ρ := ρ) (c := c) hs)] with x h1 h2 h3 h4 h5
    rw [h1, h2]
    exact ⟨(geom h4 h5).1, h3.2.1, (geom h4 h5).2, h3.2.2⟩

/-- **The far field may be replaced by a function of the ray up to the first stop.** -/
theorem far_field [NeZero n] (hs : d.samples P h γ)
    (H : ∀ g : Reports n → Fld O, Measurable g → ∀ᵐ x ∂P, ((run2 h γ i k s₀ ρ c).R x,
      restrictField B ((run2 h γ i k s₀ ρ c).field x), g ((run1 h γ i k s₀).R x)) ∉ A) :
    ∀ᵐ x ∂P, ((run2 h γ i k s₀ ρ c).R x, restrictField B ((run2 h γ i k s₀ ρ c).field x),
      restrictField O ((run2 h γ i k s₀ ρ c).field x)) ∉ A := by
  have hrB : Measurable (restrictField (U := d.b.U) B) := N2_3R.measurable_restrictField hB
  have hrO : Measurable (restrictField (U := d.b.U) O) := N2_3R.measurable_restrictField hO
  obtain ⟨Ω', _, P', r', Ψ, hstd, hΨ, hP', hs', -, -, he⟩ :=
    N30_2FinA1.canonical d 0 P (run0 h γ) hs (geo0 hs).fit.2.1 (geo0 hs).2.2
  have e2 : ∀ᵐ x ∂P, (run2 r'.h r'.γ i k s₀ ρ c).R (Ψ x) = (run2 h γ i k s₀ ρ c).R x ∧
      (run2 r'.h r'.γ i k s₀ ρ c).field (Ψ x) = (run2 h γ i k s₀ ρ c).field x ∧
      (run1 r'.h r'.γ i k s₀).R (Ψ x) = (run1 h γ i k s₀).R x := by
    filter_upwards [he] with x hx
    have h1 : r'.h (Ψ x) = h x := hx.1
    have h2 : r'.γ (Ψ x) = γ x := hx.2.1
    have h3 : sg d r'.γ i k s₀ (Ψ x) = sg d γ i k s₀ x := by unfold sg En; rw [h2]
    have h4 : tT d r'.γ i k s₀ ρ c (Ψ x) = tT d γ i k s₀ ρ c x := by unfold tT; rw [h3]; unfold En; rw [h2]
    refine ⟨by rw [R2_eq, R2_eq, h2, h3, h4], ?_, by rw [R1_eq, R1_eq, h2, h3]⟩
    show shift (r'.h (Ψ x)) (-(((run2 r'.h r'.γ i k s₀ ρ c).origin (Ψ x) : ℤ) : ℝ) * d.p.r) =
      shift (h x) (-(((run2 h γ i k s₀ ρ c).origin x : ℤ) : ℝ) * d.p.r)
    rw [origin2, origin2, h1, h2, h3]
  -- almost sure events of the records and the field on the two spaces
  have key : ∀ {F' : Ω' → Reports n × Fld B × Fld O} {F : Ω → Reports n × Fld B × Fld O}, AEMeasurable F' P' →
      (∀ᵐ x ∂P, F' (Ψ x) = F x) → ((∀ᵐ y ∂P', F' y ∉ A) ↔ ∀ᵐ x ∂P, F x ∉ A) := fun {F' F} hF' hF => by
    have hF'' : AEMeasurable F' (P.map Ψ) := by rw [hP']; exact hF'
    have h1 : (∀ᵐ y ∂P', F' y ∉ A) ↔ ∀ᵐ z ∂P'.map F', z ∉ A := (ae_map_iff hF' hA.compl).symm
    have h2 : P'.map F' = P.map (F' ∘ Ψ) := by rw [← hP', AEMeasurable.map_map_of_aemeasurable hF'' hΨ]
    have h3 : (∀ᵐ z ∂P.map (F' ∘ Ψ), z ∉ A) ↔ ∀ᵐ x ∂P, F' (Ψ x) ∉ A := ae_map_iff (hF''.comp_aemeasurable hΨ) hA.compl
    rw [h1, h2, h3]
    exact ⟨fun h => by filter_upwards [h, hF] with x a b; rwa [← b], fun h => by filter_upwards [h, hF] with x a b; rwa [b]⟩
  have hfm := aem_fld (i := i) (k := k) (s₀ := s₀) (ρ := ρ) (c := c) hs'
  have hRm := aem_R2 (i := i) (k := k) (s₀ := s₀) (ρ := ρ) (c := c) hs'
  refine (key (hRm.prodMk ((hrB.comp_aemeasurable hfm).prodMk (hrO.comp_aemeasurable hfm))) ?_).1
    (far_std h01 h12 hB hO hBs hBb hOt hA hstd hs' fun g hg => ?_)
  · filter_upwards [e2] with x hx
    simp only [Function.comp, hx.1, hx.2.1]
  · refine (key (hRm.prodMk ((hrB.comp_aemeasurable hfm).prodMk (hg.comp_aemeasurable (aem_R1 hs')))) ?_).2 (H g hg)
    filter_upwards [e2] with x hx
    simp only [Function.comp, hx.1, hx.2.1, hx.2.2]

end

end IGBlueprint.Lib.N30_4FinCur
