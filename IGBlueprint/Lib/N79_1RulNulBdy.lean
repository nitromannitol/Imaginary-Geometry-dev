import IGBlueprint.Lib.N79_1RulNulDom

/-!
# `NullStep` (step 1b of 79.1): the boundary of a component, read in its chart

`Comp.places`: off finitely many real points the chart of `U` is at a free point of one of the two edges, or it runs along the open part of one
of the two lines. The points left out are the contacts of the two lines, the ends of the lines, and the ends of the free interval of the left edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulNul

open IGBlueprint N29_1 N29_5Fin N79_1RulWal

variable {f g : ℝ → ℂ} {e e' M Y Y' : ℝ} {U : Set ℂ}

/-- The free points of the left edge near `U`. -/
def Free (f g : ℝ → ℂ) (U : Set ℂ) : Set ℂ := {p | p ∈ closure U ∧ p ∈ Gap f g ∧ p.re = 0}

theorem Comp.corners (X : Two f g e e' M Y Y') (C : Comp f g M U) : ∃ q₁ q₂ : ℂ, ∀ p ∈ closure (Free f g U), p ∉ Gap f g → p = q₁ ∨ p = q₂ := by
  by_cases hne : ∃ y₀, vp 0 y₀ ∈ closure U ∧ vp 0 y₀ ∈ Gap f g
  · obtain ⟨c, c', hcc, -, -, hin, hall⟩ := X.ends C.toCell (Or.inl rfl) hne
    have hsub : Free f g U ⊆ {p : ℂ | p.re = 0} ∩ {p : ℂ | p.im ∈ Icc c c'} := by
      rintro p ⟨h1, h2, h3⟩
      refine ⟨h3, ?_⟩
      rw [eq_vp h3] at h1 h2
      exact Ioo_subset_Icc_self (hall _ h1 h2)
    have hcl : IsClosed ({p : ℂ | p.re = 0} ∩ {p : ℂ | p.im ∈ Icc c c'}) :=
      (isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_Icc.preimage Complex.continuous_im)
    refine ⟨vp 0 c, vp 0 c', fun p hp hn => ?_⟩
    obtain ⟨h1, h2⟩ := closure_minimal hsub hcl hp
    have h1 : p.re = 0 := h1
    have h2 : p.im ∈ Icc c c' := h2
    rw [eq_vp h1] at hn ⊢
    rcases h2.1.eq_or_lt with h3 | h3
    · left; rw [h3]
    rcases h2.2.eq_or_lt with h4 | h4
    · right; rw [h4]
    · exact absurd (hin _ ⟨h3, h4⟩) hn
  · refine ⟨0, 0, fun p hp => ?_⟩
    have : Free f g U = ∅ := eq_empty_of_forall_notMem fun q hq => hne ⟨q.im, by rw [← eq_vp hq.2.2]; exact hq.1, by rw [← eq_vp hq.2.2]; exact hq.2.1⟩
    rw [this, closure_empty] at hp
    exact hp.elim

/-- Near a point of the line `h` which is not left out, the chart runs along `h`. -/
theorem runs_along {h k : ℝ → ℂ} {e₀ Y₀ : ℝ} (L : Line h e₀ M Y₀) (hk : IsClosed (range k)) (C : Comp f g M U)
    (near : ∀ w ∈ closure U, w ∈ range h ∨ w ∈ range k ∨ w ∈ Gap f g) {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hin : ∀ y, ψ y ∈ closure U)
    (hout : ∀ y, ψ y ∉ U) {x : ℝ} (hx : ψ x ∈ range h) (n1 : ψ x ∉ range k) (n2 : ψ x ≠ h 0) (n3 : ψ x ≠ h 1)
    (n4 : ψ x ∉ closure (Free f g U)) : ∀ᶠ y in 𝓝 x, ψ y ∈ h '' Ioo 0 1 := by
  have hM : (ψ x).re < M := by
    refine lt_of_le_of_ne (C.re_cl (hin x)).2 fun h1 => ?_
    obtain ⟨t, ht⟩ := hx
    rw [← ht] at h1 n3
    exact n3 (by rw [L.edge h1])
  have t0 := hψ.tendsto x
  filter_upwards [t0.eventually (hk.isOpen_compl.mem_nhds n1), t0.eventually (isOpen_ne.mem_nhds n2), t0.eventually (isOpen_ne.mem_nhds n3),
    t0.eventually (isClosed_closure.isOpen_compl.mem_nhds n4), t0.eventually ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hM)]
    with y a1 a2 a3 a4 a5
  have hre := C.re_cl (hin y)
  rcases near _ (hin y) with ⟨t, ht⟩ | h1 | h1
  · rw [← ht] at a2 a3 hre
    refine ⟨t, ⟨lt_of_le_of_ne (L.time hre.1) fun h2 => a2 (by rw [h2]), lt_of_le_of_ne (L.late hre.2) fun h2 => a3 (by rw [h2])⟩, ht⟩
  · exact absurd h1 a1
  · rcases hre.1.eq_or_lt with h2 | h2
    · exact absurd (subset_closure (show ψ y ∈ Free f g U from ⟨hin y, h1, h2.symm⟩)) a4
    · exact absurd (C.full _ (hin y) h1 ⟨h2, a5⟩) (hout y)

/-- **The places of the chart.** -/
theorem Comp.places (X : Two f g e e' M Y Y') (C : Comp f g M U) {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hi : Function.Injective ψ)
    (hin : ∀ y, ψ y ∈ closure U) (hout : ∀ y, ψ y ∉ U) : ∃ S : Set ℝ, S.Finite ∧ ∀ x ∉ S,
      (ψ x ∈ Gap f g ∧ ((ψ x).re = 0 ∨ (ψ x).re = M)) ∨ (∀ᶠ y in 𝓝 x, ψ y ∈ f '' Ioo 0 1) ∨ ∀ᶠ y in 𝓝 x, ψ y ∈ g '' Ioo 0 1 := by
  obtain ⟨p₁, p₂, hp⟩ := C.contacts X
  obtain ⟨q₁, q₂, hq⟩ := C.corners X
  set P : Set ℂ := {p₁, p₂, q₁, q₂, f 0, f 1, g 0, g 1} with hP
  refine ⟨ψ ⁻¹' P, (toFinite P).preimage hi.injOn, fun x hx => ?_⟩
  simp only [hP, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hx
  have ncon : ψ x ∈ range f → ψ x ∉ range g := fun h1 h2 => (hp _ (hin x) h1 h2).elim x1 x2
  have ncor : ψ x ∉ Gap f g → ψ x ∉ closure (Free f g U) := fun h1 h2 => (hq _ h2 h1).elim x3 x4
  have cl : ∀ {l : ℝ → ℂ}, ProperLine l → IsClosed (range l) := fun hl => by
    rw [← isOpen_compl_iff, ← hl.sides.2.2.2.1]; exact hl.sides.1.union hl.sides.2.1
  rcases C.near X (hin x) with h1 | h1 | h1
  · exact Or.inr (Or.inl (runs_along X.F (cl X.G.proper) C (fun w hw => C.near X hw) hψ hin hout h1 (ncon h1) x5 x6
      (ncor fun h => (X.gap_off h).1 h1)))
  · refine Or.inr (Or.inr (runs_along X.G (cl X.F.proper) C (fun w hw => ?_) hψ hin hout h1 (fun h => ncon h h1) x7 x8
      (ncor fun h => (X.gap_off h).2 h1)))
    rcases C.near X hw with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  · refine Or.inl ⟨h1, ?_⟩
    have hre := C.re_cl (hin x)
    by_contra hn
    rw [not_or] at hn
    exact hout x (C.full _ (hin x) h1 ⟨lt_of_le_of_ne hre.1 (Ne.symm hn.1), lt_of_le_of_ne hre.2 hn.2⟩)

end IGBlueprint.Lib.N79_1RulNul
