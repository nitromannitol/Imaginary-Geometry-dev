import IGBlueprint.Lib.N56_8FinCrA

/-!
# Node 56.8: the first contact of two lines whose data are constant outside the roots

`ae_dims'`: `N52_1Fin.ae_dims` for all angles with `θ₁ - θ₂ < π`. Before the contact the lines may be able to stop; on the event
of a contact before the ends both lines are complete.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin
open InteractingSLE InteractingSLE.Restart InteractingSLE.Supp9B

/-- A clock on all times onto the rest of a life shows that the life is infinite. -/
theorem life_top {c : ℝ≥0 → ℝ≥0} {s₀ : ℝ≥0} {ζ : ℝ≥0∞} (h1 : StrictMonoOn c {u | (u : ℝ≥0∞) ≤ ⊤})
    (h2 : c '' {u | (u : ℝ≥0∞) ≤ ⊤} = {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ζ}) (h0 : (s₀ : ℝ≥0∞) ≤ ζ) : ζ = ⊤ := by
  by_contra hne
  lift ζ to ℝ≥0 using hne with v
  obtain ⟨u, hu, e⟩ : v ∈ c '' {u | (u : ℝ≥0∞) ≤ ⊤} := by rw [h2]; exact ⟨ENNReal.coe_le_coe.1 h0, le_rfl⟩
  have h3 : c (u + 1) ∈ {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ v} := h2 ▸ mem_image_of_mem c (show ((u + 1 : ℝ≥0) : ℝ≥0∞) ≤ ⊤ from le_top)
  have h4 : c u < c (u + 1) := h1 (show ((u : ℝ≥0) : ℝ≥0∞) ≤ ⊤ from le_top)
    (show ((u + 1 : ℝ≥0) : ℝ≥0∞) ≤ ⊤ from le_top) (lt_add_one u)
  rw [e] at h4
  exact absurd (ENNReal.coe_le_coe.1 h3.2) (not_le.2 h4)

/-- A completed trace which ends at the pole has an infinite life. -/
theorem ct_top {γ : ℝ≥0 → ℂ} {U : ℝ≥0∞} (hc : ContinuousOn γ {u | (u : ℝ≥0∞) ≤ U}) (h : halfChord (completedTrace γ U)) :
    U = ⊤ := by
  by_contra hne
  have h1 : (completedTrace γ U).run 1 = pole := h.2.1
  have h2 : pole ∈ (completedTrace γ U).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  rw [completedTrace_eq, trace_ofFun (continuousOn_ctFun ⟨hc, fun h => absurd h hne⟩)] at h2
  obtain ⟨u, -, h3⟩ := h2
  unfold ctFun at h3
  split_ifs at h3 with h4
  · exact OnePoint.coe_ne_infty _ h3
  · exact OnePoint.coe_ne_infty _ h3

theorem proper_of_nice {x : ℝ} {Γ : ℝ≥0 → ℂ} (h : Nice x Γ ⊤) : IsProperCurve Γ := by
  refine ⟨?_, fun s t e => h.inj ENNReal.coe_lt_top ENNReal.coe_lt_top e, fun t => h.im t le_top, ?_⟩
  · refine continuousOn_univ.1 (h.reg.1.mono fun t _ => ?_)
    exact (le_top : (t : ℝ≥0∞) ≤ ⊤)
  · have h5 : Tendsto ((fun z : ℂ => (z : Sph)) ∘ Γ) atTop (𝓝 pole) := h.reg.2 rfl
    rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
      ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_dims' {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x₂ x₁ θ₁ θ₂ : ℝ} (hx : x₂ < x₁)
    (hθ : θ₁ ≠ θ₂) (hπ : θ₁ - θ₂ < Real.pi) (hc : |θ₁ - θ₂| * chi k / lam k - 2 < k / 2 - 2)
    (hl : ∀ y < x₂, b.value y = -lam k - θ₂ * chi k) (hr : ∀ y > x₁, b.value y = lam k - θ₁ * chi k)
    (w₂ : (b.word k x₂ θ₂).ready) (w₁ : (b.word k x₁ θ₁).ready) {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h b.value b.changes) {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hη₁ : IsFlowLine k b.value b.changes x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine k b.value b.changes x₂ θ₂ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, (∃ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₁ ω ∧ (t : ℝ≥0∞) < ζ₂ ω ∧ η₁ ω s = η₂ ω t) → IsProperCurve (η₁ ω) ∧
      IsProperCurve (η₂ ω) ∧ ∃ s₀ t₀, Dims (η₁ ω) (η₂ ω) s₀ t₀ (ExtMillerWu.dI k (|θ₁ - θ₂| * chi k / lam k - 2)) := by
  obtain ⟨d, hd, γ₁, γ₂, U₁, U₂, e1, e2, hae, -, -, -, -, c1, c2, mE, hclock, hlaw⟩ :=
    exists_contact_pair hk.1 hk.2 hb hx (by linarith) hl hr hh hη₁ hη₂
  have n₂ := ae_nice hk hb hh w₂ hη₂
  have n₁ := ae_nice hk hb hh w₁ hη₁
  have key := ae_of_cond (P := P) mE fun h0 => by
    have : IsProbabilityMeasure (P[|meetSet d]) := cond_isProbabilityMeasure h0
    exact ae_thick' hk hθ hπ hc (hlaw h0).1 (hlaw h0).2
  filter_upwards [hae, hclock, n₁, n₂, key] with ω h1 h2 g3 g4 h9 ⟨s, t, hs, ht, hst⟩
  have h6 : ω ∈ d.E := ⟨h1.1, s, t, by
    rw [e1, e2]; exact ⟨hs.le, ht.le, by rw [h1.2.1 s hs.le, h1.2.2 t ht.le]; exact hst⟩⟩
  have h7 := hd.isFirstContact h6
  rw [e1, e2] at h7
  have h7' : IsFirstContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) (d.s₀ ω) (d.t₀ ω) :=
    ⟨h7.1, h7.2.1, by rw [← h1.2.1 _ h7.1, ← h1.2.2 _ h7.2.1]; exact h7.2.2.1, fun s t hs ht hst =>
      h7.2.2.2 s t hs ht (by rw [h1.2.1 s hs, h1.2.2 t ht]; exact hst)⟩
  obtain ⟨i1, i2⟩ := h7'.2.2.2 s t hs.le ht.le hst
  obtain ⟨h5, hfc⟩ := h2 _ _ h7' ((ENNReal.coe_le_coe.2 i1).trans_lt hs) ((ENNReal.coe_le_coe.2 i2).trans_lt ht)
  have hT := h9 h5
  have u1 : U₁ ω = ⊤ := ct_top (c1 ω) hT.halfA
  have u2 : U₂ ω = ⊤ := ct_top (c2 ω) hT.halfB
  obtain ⟨c, c', q1, q2, q3, q4, q5, q6, q7, q8⟩ := id hfc
  have z1 : ζ₁ ω = ⊤ := by rw [u1] at q1 q2; exact life_top q1 q2 h7.1
  have z2 : ζ₂ ω = ⊤ := by rw [u2] at q3 q4; exact life_top q3 q4 h7.2.1
  rw [z1] at g3 h7 h7' q2
  rw [z2] at g4 h7 h7' q4
  have a1 : d.η₁ ω = η₁ ω := funext fun s => h1.2.1 s (by rw [z1]; exact le_top)
  have a2 : d.η₂ ω = η₂ ω := funext fun s => h1.2.2 s (by rw [z2]; exact le_top)
  have p1 := proper_of_nice g3
  have p2 := proper_of_nice g4
  have hO := contact_outer' hd h6
  obtain ⟨-, hC⟩ := hd.isFirstContactChart h6
  have hF : Front .left (η₁ ω) (η₂ ω) x₁ x₂ (d.inv ω) (d.s₀ ω) (d.t₀ ω) (d.K ω) (completedTrace (γ₁ ω) (U₁ ω))
      (completedTrace (γ₂ ω) (U₂ ω)) :=
    { Γ0 := g3.zero, Δ0 := g4.zero, Γp := p1, Δp := p2
      pre := by rw [PairData.K_of_mem h6, a1, a2]; rfl
      zero := by rw [← a1]; exact hC.2.2.2.2.2.2.2.2.1
      meet := h7'.2.2.1
      first := fun s t hst => h7'.2.2.2 s t le_top le_top hst
      A := clock_trace (c1 ω) q1 q2 q5 q7 p1.2.2.2 hO.near
      B := clock_trace (c2 ω) q3 q4 q6 q8 p2.2.2.2 hO.near }
  exact ⟨p1, p2, _, _, dims_of_front hF (contact_plate hd h6) hT⟩

end IGBlueprint.Lib.N56_8Fin
