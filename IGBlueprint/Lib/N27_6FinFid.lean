import IGBlueprint.Lib.N27_6FinLch

/-!
# Node 27.6: the field identity for a general seed

`field_id`: the field which the interior test reads in a nest of the region chart is the field of the ray in the tip
chart, with the additive term `tmG` of the seed, read by the launch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin hiding outer_closure outer_points outer_flat launch_valid launch_matches mid_sub_outer
  preconn_outer zero_mem_outer sameBranch_back argOf_diff argOf_arg argOf_im field_id term_eq
open IGBlueprint.Lib.N27_5Fin (tmG tmG_cont chartTerm_all)

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {G₂ k₂ : ℂ → ℂ} {δ₂ : ℝ} (h₂ : CapChart G₂ δ₂ k₂)
  (hm' : MapsTo k₂ (ball 0 δ₂) (ball 0 δ)) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ₂)

include C L h₂ hm' ha hd hdδ

/-- **The additive terms agree**, for every good seed. -/
theorem term_gen {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) (hK : e.trace τ = K)
    {p : Seed} (hp : p.good) (ho : o.a = e.lifted p.ρ τ) {u : ℂ} (hu : u ∈ H)
    (hu' : G u ∈ points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside) :
    o.windowTerm (inest (G ∘ G₂) (k₀ ∘ k₂) a d) p.q p.b (G u) - e.chartTerm p τ (phys K o (G u)) =
      tmG p K ℓ₁ ℓ₂ ℓ₃ u + -chi p.q * (lch default G k₀ δ ℓ₃).arg (G u) := by
  have h1 := sameBranch_back C L h₂ le_rfl hm' ha hd hdδ (α := o.a.w) L.d1 L.e1 (by rw [L.n1]; simp) hu hu'
  have h2 := sameBranch_back C L h₂ le_rfl hm' ha hd hdδ L.d2 L.e2 L.n2 hu hu'
  have hζ := C.zet_mem L hu
  subst hK
  have hb : back G k₀ δ (G u) = u := by
    have := C.chart.back_hat (z := u) (Or.inl hu); rwa [hat_up hu] at this
  have hn : Real.log ‖o.f (G u)‖ = (ℓ₁ u).re := by
    have h3 := L.e1 u (Or.inl hu)
    rw [hat_up hu] at h3
    rw [← h3, Complex.norm_exp, Real.log_exp]
  unfold Opening.windowTerm tmG
  rw [h1, h2, hn, C.phys_zet L hu, chartTerm_all hg hτ hp hζ, ho, N27_5Fin.strength_lifted]
  show _ = _ + -chi p.q * -(ℓ₃ (back G k₀ δ (G u))).im
  rw [hb, zet_re, zet_im]
  unfold aC turnArg phiL
  rw [zet_re]
  unfold Seed.σ
  ring

/-- **The field identity**, for every good seed. -/
theorem field_id {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) (hK : e.trace τ = K)
    {p : Seed} (hp : p.good) (ho : o.a = e.lifted p.ρ τ) (w : Word) {V Ob : Window}
    (hOb : points Ob ⊆ H) (hd1 : DifferentiableOn ℂ (fun u => phys K o (G u)) (points Ob))
    (hi1 : InjOn (fun u => phys K o (G u)) (points Ob))
    (hm1 : MapsTo (fun u => phys K o (G u)) (points Ob) (points V))
    (hsub : G₂ '' kcap (a + 2) (d / 2) ⊆ points Ob) (h : Fld V) :
    pullAdd (inest (G ∘ G₂) (k₀ ∘ k₂) a d).middle.inside (localCoord (e.inv τ) ∘ o.f)
      (fun z => o.windowTerm (inest (G ∘ G₂) (k₀ ∘ k₂) a d) p.q p.b z -
        e.chartTerm p τ ((localCoord (e.inv τ) ∘ o.f) z)) h =
    coordField (inest (G ∘ G₂) (k₀ ∘ k₂) a d).middle.inside (localCoord (lch w G k₀ δ ℓ₃).embed)
      (lch w G k₀ δ ℓ₃).arg (chi p.q)
      (pullAdd Ob (fun u => phys K o (G u)) (tmG p K ℓ₁ ℓ₂ ℓ₃) h) := by
  set M := points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).middle.inside with hM
  have hmo : M ⊆ points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside := mid_sub_outer C h₂ le_rfl hm' ha hd hdδ
  have key : ∀ q ∈ M, ∃ u ∈ points Ob, u ∈ H ∧ q = hat G k₀ u ∧ q = G u ∧ back G k₀ δ q = u := fun q hq => by
    obtain ⟨v, hv, h1, rfl⟩ := outer_points C h₂ hm' ha hd hdδ (hmo hq)
    exact ⟨G₂ v, hsub ⟨v, hv, rfl⟩, h1, rfl, hat_up h1, C.chart.back_hat (Or.inl h1)⟩
  have hF : localCoord (e.inv τ) = F K := by rw [(ray_trace hg hτ).1, hK]; rfl
  have hemb : localCoord (lch w G k₀ δ ℓ₃).embed = back G k₀ δ := rfl
  rw [hF, hemb]
  unfold coordField
  have hca : ContinuousOn (tmG p K ℓ₁ ℓ₂ ℓ₃) (points Ob) := (tmG_cont C L p).mono hOb
  rw [N4_6FieldCompose.pullAdd_comp hd1 hi1 hm1 hca (g := back G k₀ δ) ?_ ?_ ?_ ?_]
  · refine N4_6FieldRead.pullAdd_congr_on h (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨u, -, h1, -, h3, h4⟩ := key q hq
      show F K (o.f q) = phys K o (G (back G k₀ δ q))
      rw [h4, ← h3]; rfl
    · obtain ⟨u, -, h1, -, h3, h4⟩ := key q hq
      have h5 := term_gen C L h₂ hm' ha hd hdδ hg hτ hK hp ho h1 (h3 ▸ hmo hq)
      rw [← h3] at h5
      show _ - e.chartTerm p τ (phys K o q) = tmG p K ℓ₁ ℓ₂ ℓ₃ (back G k₀ δ q) + -chi p.q * _
      rw [h4]; exact h5
  · intro q hq
    obtain ⟨u, -, h1, h2, -, -⟩ := key q hq
    rw [h2]; exact (C.chart.hasDeriv_back (Or.inl h1)).differentiableAt.differentiableWithinAt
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
    have h5 : ContinuousAt (back G k₀ δ) q := by rw [h2]; exact C.chart.cont_back (Or.inl h1)
    exact (continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp (h3.comp h5)).neg).continuousWithinAt

end IGBlueprint.Lib.N27_6Fin
