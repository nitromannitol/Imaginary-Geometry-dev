import IGBlueprint.Lib.N27_5FinTerm
import IGBlueprint.Lib.N27_3FinRead

/-!
# Node 27.5: the interior test at the tip, read in the coordinate of a tip chart

`nst_self`: the image caps of a tip chart are a nest that fits the chart itself. `Tip.read_id`: if the
field read by the interior test is the field of the launch of the chart, then the field of the launch is
the field of the ray in the coordinate of the chart, on the middle cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im

/-- The middle region. -/
def mid (a D : ℝ) : Window := win (kcap (a + 1) (D / 3))

theorem points_mid (a D : ℝ) : points (mid a D) = kcap (a + 1) (D / 3) := points_win (isOpen_kcap _ _)

theorem mid_up {a D : ℝ} {u : ℂ} (hu : u ∈ points (mid a D)) : u ∈ H := by
  rw [points_mid] at hu; exact hu.1

theorem fits_self {G k₀ : ℂ → ℂ} {δ : ℝ} (h : CapChart G δ k₀) {a D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hδ : D < δ) : Fits G k₀ a D G k₀ :=
  ⟨image_sub h h (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      fun z hz w hw he => by
        have h1 : z ∈ S0 δ := h.dom' (kcap_region (h := a + 2) (d := D / 2) (by linarith) (by linarith))
          (by linarith) (by linarith) hz
        have h2 : w ∈ S0 δ := h.dom' (kcap_region (h := a + 3) (d := 3 * D / 4) (by linarith) (by linarith))
          (by linarith) (by linarith) (edge_sub (by linarith) (by linarith) hw)
        have h3 := h.injS0 h1 h2 he
        subst h3
        exact cap_disjoint_edge (by linarith) (by linarith) (by linarith) (by linarith) hz hw,
    image_sub h h ha (by linarith) (by linarith) ha (by linarith) (by linarith)
      fun z hz w hw he => by
        have h1 : z ∈ S0 δ := h.dom' (kcap_region (h := a) (d := D / 5) (by linarith) (by linarith))
          (by linarith) (by linarith) hz
        have h2 : w ∈ S0 δ := h.dom' (kcap_region (h := a) (d := D / 4) (by linarith) (by linarith))
          (by linarith) (by linarith) (edge_sub (by linarith) (by linarith) hw)
        have h3 := h.injS0 h1 h2 he
        subst h3
        exact cap_disjoint_edge (by linarith) (by linarith) (by linarith) (by linarith) hz hw⟩

theorem nst_self {G k₀ : ℂ → ℂ} {δ : ℝ} (h : CapChart G δ k₀) {a D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hδ : D < δ) : Nst G k₀ δ G k₀ δ a D := ⟨h, h, ha, hD, hδ, hδ, fits_self h ha hD hδ⟩

/-- The additive term of the coordinate of the chart. -/
def tmG (p : Seed) (K : Set ℂ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (u : ℂ) : ℝ :=
  -chi p.q * aC K ℓ₁ ℓ₂ ℓ₃ u - p.A * (phiL K ℓ₁ u).im - p.b * (phiL K ℓ₁ u).re

section Read

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ a D : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem mid_points (h : CapChart G δ k₀) (ha : 0 < a) (hD : 0 < D) (hδ : D < δ) :
    points (inest G k₀ a D).middle.inside = G '' points (mid a D) := by
  rw [points_mid]
  exact points_win (h.icap_region (a := a + 1) (d := D / 3) (by linarith) (by linarith) (by linarith)).op

theorem mid_sub_hat (h : CapChart G δ k₀) (ha : 0 < a) (hD : 0 < D) (hδ : D < δ) {u : ℂ}
    (hu : u ∈ points (mid a D)) : G u ∈ points (inest G k₀ a D).middle.inside := by
  rw [mid_points h ha hD hδ]; exact ⟨u, hu, rfl⟩

theorem lch_field (h : CapChart G δ k₀) (ha : 0 < a) (hD : 0 < D) (hδ : D < δ)
    (d3 : DifferentiableOn ℂ ℓ₃ (S0 δ)) (w : Word) (q : ℝ) (h₀ : HField) :
    pullAdd (mid a D) G (fun u => chi q * -(ℓ₃ u).im)
      ((lch w G k₀ δ ℓ₃).localField (inest G k₀ a D) q h₀) = restrictField (mid a D) h₀ := by
  have hb : ∀ u ∈ H, back G k₀ δ (G u) = u := fun u hu => by
    have := h.back_hat (z := u) (Or.inl hu); rwa [hat_up hu] at this
  have key : ∀ v ∈ points (inest G k₀ a D).middle.inside, ∃ u ∈ points (mid a D), u ∈ H ∧ v = G u ∧
      v = hat G k₀ u ∧ back G k₀ δ v = u := fun v hv => by
    rw [mid_points h ha hD hδ] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, hu, mid_up hu, rfl, (hat_up (mid_up hu)).symm, hb u (mid_up hu)⟩
  have hW : mid a D ≤ hWin := fun u hu => mid_up hu
  have h1 := pull_back (V := (inest G k₀ a D).middle.inside) hW (f := back G k₀ δ) (fi := G)
    (g := fun v => -chi q * -(ℓ₃ (back G k₀ δ v)).im) ?_ ?_ ?_ ?_ (h.diff.mono fun u hu => mid_up hu)
    (fun u hu => mid_sub_hat h ha hD hδ hu) (fun u hu => hb u (mid_up hu)) h₀
  · rw [← h1]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun u hu => ?_
    show chi q * -(ℓ₃ u).im = -(-chi q * -(ℓ₃ (back G k₀ δ (G u))).im)
    rw [hb u (mid_up hu)]; ring
  · intro v hv
    obtain ⟨u, -, h2, -, h3, -⟩ := key v hv
    rw [h3]; exact (h.hasDeriv_back (Or.inl h2)).differentiableAt.differentiableWithinAt
  · intro v hv v' hv' he
    obtain ⟨u, -, -, h2, -, h4⟩ := key v hv
    obtain ⟨u', -, -, h2', -, h4'⟩ := key v' hv'
    rw [h4, h4'] at he
    rw [h2, h2', he]
  · intro v hv
    obtain ⟨u, -, h2, -, -, h4⟩ := key v hv
    rw [h4]; exact h2
  · intro v hv
    obtain ⟨u, -, h2, -, h3, h4⟩ := key v hv
    have h5 : ContinuousAt ℓ₃ (back G k₀ δ v) := by rw [h4]; exact contAt_S0 d3 (Or.inl h2)
    have h6 : ContinuousAt (back G k₀ δ) v := by rw [h3]; exact h.cont_back (Or.inl h2)
    exact (continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp (h5.comp h6)).neg).continuousWithinAt

theorem tmG_cont (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (p : Seed) :
    ContinuousOn (tmG p K ℓ₁ ℓ₂ ℓ₃) H := by
  have h1 := (C.phiL_diff L).continuousOn
  exact ((continuousOn_const.mul (C.aC_lift L).1).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))

/-- **The field of the launch is the field of the ray in the coordinate of the chart.** -/
theorem Tip.read_id (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (ha : 0 < a) (hD : 0 < D)
    (hδ : D < δ) {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) (hK : e.trace τ = K)
    {p : Seed} (hp : p.good) (ho : o.a = e.lifted p.ρ τ) (w : Word) {V : Window}
    (hm : MapsTo (fun u => phys K o (G u)) (points (mid a D)) (points V)) {h : Fld V} {h₀ : HField}
    (he : pullAdd (inest G k₀ a D).middle.inside (localCoord (e.inv τ) ∘ o.f)
      (fun z => o.windowTerm (inest G k₀ a D) p.q p.b z -
        e.chartTerm p τ ((localCoord (e.inv τ) ∘ o.f) z)) h =
      (lch w G k₀ δ ℓ₃).localField (inest G k₀ a D) p.q h₀) :
    restrictField (mid a D) h₀ =
      pullAdd (mid a D) (fun u => phys K o (G u)) (tmG p K ℓ₁ ℓ₂ ℓ₃) h := by
  have hc := C.chart
  have n := nst_self hc ha hD hδ
  have hF : localCoord (e.inv τ) = F K := by rw [(ray_trace hg hτ).1, hK]; rfl
  have hup : ∀ u ∈ points (mid a D), u ∈ H := fun u hu => mid_up hu
  have hb : ∀ u ∈ H, back G k₀ δ (G u) = u := fun u hu => by
    have := hc.back_hat (z := u) (Or.inl hu); rwa [hat_up hu] at this
  have key : ∀ v ∈ points (inest G k₀ a D).middle.inside, ∃ u ∈ points (mid a D), u ∈ H ∧ v = G u ∧
      v = hat G k₀ u ∧ back G k₀ δ v = u := fun v hv => by
    rw [mid_points hc ha hD hδ] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, hu, mid_up hu, rfl, (hat_up (mid_up hu)).symm, hb u (mid_up hu)⟩
  -- the additive term of the test
  have hterm : ∀ u ∈ points (mid a D), o.windowTerm (inest G k₀ a D) p.q p.b (G u) -
      e.chartTerm p τ (phys K o (G u)) = tmG p K ℓ₁ ℓ₂ ℓ₃ u - chi p.q * -(ℓ₃ u).im := fun u hu => by
    rw [Tip.term_all C L n hg hτ hK hp ho (hup u hu) (n.mid_sub (mid_sub_hat hc ha hD hδ hu))]
    have h1 := hb u (hup u hu)
    unfold aP lP tmG
    rw [h1]
    show -chi p.q * (_ + -(ℓ₃ (back G k₀ δ (G u))).im) - _ - _ = _
    rw [h1]; ring
  have hT : ContinuousOn (fun v => tmG p K ℓ₁ ℓ₂ ℓ₃ (back G k₀ δ v) - chi p.q * -(ℓ₃ (back G k₀ δ v)).im)
      (points (inest G k₀ a D).middle.inside) := fun v hv => by
    obtain ⟨u, -, h2, -, h3, h4⟩ := key v hv
    have h6 : ContinuousAt (back G k₀ δ) v := by rw [h3]; exact hc.cont_back (Or.inl h2)
    have h5 : ContinuousAt ℓ₃ (back G k₀ δ v) := by rw [h4]; exact contAt_S0 L.d3 (Or.inl h2)
    have h7 : ContinuousAt (tmG p K ℓ₁ ℓ₂ ℓ₃) (back G k₀ δ v) := by
      rw [h4]; exact (tmG_cont C L p).continuousAt (isOpen_H.mem_nhds h2)
    exact ((h7.comp h6).sub (continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp (h5.comp h6)).neg)).continuousWithinAt
  rw [← lch_field hc ha hD hδ L.d3 w p.q h₀, ← he, hF]
  have h8 : pullAdd (inest G k₀ a D).middle.inside (F K ∘ o.f)
      (fun z => o.windowTerm (inest G k₀ a D) p.q p.b z - e.chartTerm p τ ((F K ∘ o.f) z)) h =
      pullAdd (inest G k₀ a D).middle.inside (phys K o)
        (fun v => tmG p K ℓ₁ ℓ₂ ℓ₃ (back G k₀ δ v) - chi p.q * -(ℓ₃ (back G k₀ δ v)).im) h := by
    refine N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) fun v hv => ?_
    obtain ⟨u, h1, -, h3, -, h4⟩ := key v hv
    show o.windowTerm (inest G k₀ a D) p.q p.b v - e.chartTerm p τ (phys K o v) =
      tmG p K ℓ₁ ℓ₂ ℓ₃ (back G k₀ δ v) - chi p.q * -(ℓ₃ (back G k₀ δ v)).im
    rw [h4, h3]; exact hterm u h1
  have hpd : DifferentiableOn ℂ (phys K o) (points (inest G k₀ a D).middle.inside) := by
    have h9 := (C.phys_diff.mono hup)
    intro v hv
    obtain ⟨u, hu, h2, h3, h3', h4⟩ := key v hv
    have h10 : DifferentiableAt ℂ (fun u => phys K o (G u)) (back G k₀ δ v) := by
      rw [h4]; exact C.phys_diff.differentiableAt (isOpen_H.mem_nhds h2)
    have h11 : DifferentiableAt ℂ (back G k₀ δ) v := by
      rw [h3']; exact (hc.hasDeriv_back (Or.inl h2)).differentiableAt
    refine ((h10.comp v h11).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(inest G k₀ a D).middle.inside.isOpen.mem_nhds hv] with v' hv'
    obtain ⟨u', -, -, h12, -, h13⟩ := key v' hv'
    show phys K o v' = phys K o (G (back G k₀ δ v'))
    rw [h13, ← h12]
  have hpi : InjOn (phys K o) (points (inest G k₀ a D).middle.inside) := fun v hv v' hv' h9 => by
    obtain ⟨u, -, h2, h3, -, -⟩ := key v hv
    obtain ⟨u', -, h2', h3', -, -⟩ := key v' hv'
    rw [h3, h3'] at h9
    rw [h3, h3', C.phys_inj h2 h2' h9]
  have hpm : MapsTo (phys K o) (points (inest G k₀ a D).middle.inside) (points V) := fun v hv => by
    obtain ⟨u, h1, -, h3, -, -⟩ := key v hv
    rw [h3]; exact hm h1
  rw [h8, N4_6FieldCompose.pullAdd_comp hpd hpi hpm hT (hc.diff.mono hup) (hc.inj.mono hup)
    (fun u hu => mid_sub_hat hc ha hD hδ hu) ?_]
  · refine N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) fun u hu => ?_
    show tmG p K ℓ₁ ℓ₂ ℓ₃ (back G k₀ δ (G u)) - chi p.q * -(ℓ₃ (back G k₀ δ (G u))).im + chi p.q * -(ℓ₃ u).im = _
    rw [hb u (hup u hu)]; ring
  · exact continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn
      (L.d3.continuousOn.mono fun u hu => Or.inl (hup u hu))).neg)

end Read

end IGBlueprint.Lib.N27_5Fin
