import IGBlueprint.Lib.N27_3FinLaunch

/-!
# Node 27.3: the own field of a ray, read in a tip chart

`Tip.field_id`: the field which the interior test of the opening `o` reads on the middle cap of a
fitting nest is the corridor field `coordField Ob (phys K o ∘ G) aC χ` read by the launch of the
chart. This is the field identity of node 27.1 for a nest that does not depend on the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im

section Match

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {g k : ℂ → ℂ} {δ' a D : ℝ}
  (n : Nst G k₀ δ g k δ' a D)

include n in
/-- The branches of the frozen window term are the logarithms of the chart. -/
theorem Nst.sameBranch {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (S0 δ)) {f : ℂ → ℂ}
    (he : ∀ u ∈ S0 δ, Complex.exp (ℓ u) = f (hat G k₀ u)) {α : ℝ} (h0 : (ℓ 0).im = α) {u : ℂ}
    (hu : u ∈ H) (hp : G u ∈ points (inest g k a D).outer.inside) :
    Opening.sameBranch (inest g k a D) f α (G u) = (ℓ u).im := by
  have hz := zero_mem_S0 n.h.pos
  have hb0 : back G k₀ δ 0 = 0 := by
    have := n.h.back_hat hz; rwa [n.h.hat_zero] at this
  set Z := closure (points (inest g k a D).outer.inside) with hZ
  have hc : ContinuousOn (fun p => (ℓ (back G k₀ δ p)).im) Z := fun p hp => by
    obtain ⟨v, -, h1, rfl⟩ := n.outer_closure hp
    have h3 : ContinuousAt ℓ (back G k₀ δ (hat G k₀ v)) := by
      rw [n.h.back_hat h1]; exact contAt_S0 hℓ h1
    exact (Complex.continuous_im.continuousAt.comp (h3.comp (n.h.cont_back h1))).continuousWithinAt
  have hg : ∀ p ∈ Z, ArgOf (ℓ (back G k₀ δ p)).im (f p) := fun p hp => by
    obtain ⟨v, -, h1, rfl⟩ := n.outer_closure hp
    rw [n.h.back_hat h1]; exact N27_1Fin.argOf_im (he _ h1)
  have h := Classical.epsilon_spec (p := fun l' : ℂ → ℝ =>
    ContinuousOn l' Z ∧ l' 0 = α ∧ ∀ z ∈ Z, ArgOf (l' z) (f z))
    ⟨_, hc, by rw [hb0]; exact h0, hg⟩
  have h1 := lift_unique n.preconn h.1 hc h.2.2 hg n.zero_mem (by rw [h.2.1, hb0]; exact h0.symm)
    (G u) (subset_closure hp)
  refine h1.trans ?_
  have h2 := n.h.back_hat (z := u) (Or.inl hu)
  rw [hat_up hu] at h2
  rw [h2]

include C L n

/-- **The additive terms agree.** -/
theorem Tip.term_eq {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) (hK : e.trace τ = K)
    {p : Seed} (hp : Flat p) (hstr : o.a.strength p.q = 2 * chi p.q) {u : ℂ} (hu : u ∈ H)
    (hu' : G u ∈ points (inest g k a D).outer.inside) :
    o.windowTerm (inest g k a D) p.q p.b (G u) - e.chartTerm p τ (phys K o (G u)) =
      -chi p.q * aC K ℓ₁ ℓ₂ ℓ₃ u + -chi p.q * (lch default G k₀ δ ℓ₃).arg (G u) := by
  have h1 := n.sameBranch (α := o.a.w) L.d1 L.e1 (by rw [L.n1]; simp) hu hu'
  have h2 := n.sameBranch L.d2 L.e2 L.n2 hu hu'
  have hζ := C.zet_mem L hu
  have hph : phys K o (G u) ∈ ext K := by
    rw [C.phys_zet L hu]; exact C.hull.F_mem (E_mem_punc hζ)
  subst hK
  have hb : back G k₀ δ (G u) = u := by
    have := C.chart.back_hat (z := u) (Or.inl hu); rwa [hat_up hu] at this
  unfold Opening.windowTerm
  rw [h1, h2, chartTerm_eq hg hτ hp hph, hstr, hp.b]
  show _ = _ + -chi p.q * -(ℓ₃ (back G k₀ δ (G u))).im
  rw [hb]
  unfold aC turnArg
  rw [← C.phys_zet L hu, zet_re]
  unfold Seed.σ
  ring

/-- **The field identity.** -/
theorem Tip.field_id {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) (hK : e.trace τ = K)
    {p : Seed} (hp : Flat p) (hstr : o.a.strength p.q = 2 * chi p.q) (w : Word) {V Ob : Window}
    (hOb : points Ob ⊆ H) (hd1 : DifferentiableOn ℂ (fun u => phys K o (G u)) (points Ob))
    (hi1 : InjOn (fun u => phys K o (G u)) (points Ob))
    (hm1 : MapsTo (fun u => phys K o (G u)) (points Ob) (points V))
    (hsub : closure (kcap (a + 3) (3 * D / 4)) ∩ H ⊆ points Ob) (h : Fld V) :
    pullAdd (inest g k a D).middle.inside (localCoord (e.inv τ) ∘ o.f)
      (fun z => o.windowTerm (inest g k a D) p.q p.b z -
        e.chartTerm p τ ((localCoord (e.inv τ) ∘ o.f) z)) h =
    coordField (inest g k a D).middle.inside (localCoord (lch w G k₀ δ ℓ₃).embed)
      (lch w G k₀ δ ℓ₃).arg (chi p.q)
      (coordField Ob (fun u => phys K o (G u)) (aC K ℓ₁ ℓ₂ ℓ₃) (chi p.q) h) := by
  set M := points (inest g k a D).middle.inside with hM
  have hmo : M ⊆ points (inest g k a D).outer.inside := n.mid_sub
  have key : ∀ q ∈ M, ∃ u ∈ points Ob, u ∈ H ∧ q = hat G k₀ u ∧ q = G u ∧ back G k₀ δ q = u := fun q hq => by
    obtain ⟨v, hv, h1, h2, h3⟩ := n.outer_points (hmo hq)
    exact ⟨v, hsub ⟨hv, h1⟩, h1, h3, h2, by rw [h3]; exact n.h.back_hat (Or.inl h1)⟩
  have hF : localCoord (e.inv τ) = F K := by rw [(ray_trace hg hτ).1, hK]; rfl
  have hemb : localCoord (lch w G k₀ δ ℓ₃).embed = back G k₀ δ := rfl
  have hl := C.aC_lift L
  rw [hF, hemb]
  unfold coordField
  have hca : ContinuousOn (fun z => -chi p.q * aC K ℓ₁ ℓ₂ ℓ₃ z) (points Ob) :=
    continuousOn_const.mul (hl.1.mono hOb)
  rw [N4_6FieldCompose.pullAdd_comp hd1 hi1 hm1 hca (g := back G k₀ δ) ?_ ?_ ?_ ?_]
  · refine N4_6FieldRead.pullAdd_congr_on h (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨u, -, h1, -, h3, h4⟩ := key q hq
      show F K (o.f q) = phys K o (G (back G k₀ δ q))
      rw [h4, ← h3]; rfl
    · obtain ⟨u, -, h1, -, h3, h4⟩ := key q hq
      have h5 := C.term_eq L n hg hτ hK hp hstr h1 (h3 ▸ hmo hq)
      rw [← h3] at h5
      show _ - e.chartTerm p τ (phys K o q) = -chi p.q * aC K ℓ₁ ℓ₂ ℓ₃ (back G k₀ δ q) + -chi p.q * _
      rw [h4]; exact h5
  · intro q hq
    obtain ⟨u, -, h1, h2, -, -⟩ := key q hq
    rw [h2]; exact (n.h.hasDeriv_back (Or.inl h1)).differentiableAt.differentiableWithinAt
  · intro q hq q' hq' he
    obtain ⟨u, -, -, h2, -, h4⟩ := key q hq
    obtain ⟨u', -, -, h2', -, h4'⟩ := key q' hq'
    rw [h4, h4'] at he
    rw [h2, h2', he]
  · intro q hq
    obtain ⟨u, h0, -, -, -, h4⟩ := key q hq
    rw [h4]; exact h0
  · intro q hq
    obtain ⟨u, -, h1, h2, -, h4⟩ := key q hq
    have h3 : ContinuousAt ℓ₃ (back G k₀ δ q) := by rw [h4]; exact contAt_S0 L.d3 (Or.inl h1)
    have h5 : ContinuousAt (back G k₀ δ) q := by rw [h2]; exact n.h.cont_back (Or.inl h1)
    exact (continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp (h3.comp h5)).neg).continuousWithinAt

end Match

end IGBlueprint.Lib.N27_3Fin
