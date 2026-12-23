import IGBlueprint.Lib.N40_4FinRsi
import IGBlueprint.Lib.N40_4FinVsb
import IGBlueprint.Lib.N29_8FibMean

/-!
# Node 40.4: the mean at the two sides of the tip, off finitely many points

`side_lim`: the mean in the chart of a lens, read with the argument of the chart of the path, has the value `-λ` on the left and `λ`
on the right of the driver, at each point which was drawn after the last change and is not a place of a mark. `fresh_late`,
`fresh_start`: which points were drawn after a given time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_4Fin

variable {e : PlaneRay} {l : Lens} {X : HalfPath} {κ : ℝ≥0 → ℝ} {s : ℝ≥0} {W : ℝ≥0 → ℝ}
  {ζ : ℂ → ℂ} {z : ℝ → ℝ} {a x : ℝ}

/-- The point `z x` of the circle was drawn after the time `a`. -/
def Drawn (e : PlaneRay) (a q θ : ℝ) : Prop := ∃ b ∈ Icc a q, e.η b = Complex.exp (Psi e q (θ : ℂ))

section
variable (h : Cross e l X κ) (hW : X.driven W) (hs : 0 < s) (hS : Side2 e l X κ W s ζ z) (hsH : X.η s ∈ H)
include h hW hs hS hsH

omit hs in
theorem side_of (hx : x ∈ Ioo (X.edge .left s) (X.edge .right s)) (hxW : x ≠ W s) :
    z x + e.U (κ s) ∈ Ioo 0 (2 * π - e.X (κ s)) ∨ z x + e.U (κ s) ∈ Ioo (-e.X (κ s)) 0 := by
  rcases lt_or_gt_of_ne hxW with h1 | h1
  · exact Or.inr (side_left' h hW hS hsH ⟨hx.1, h1⟩)
  · exact Or.inl (side_right' h hW hS hsH ⟨h1, hx.2⟩)

omit hW hs hsH in
theorem psi_at (hx : x ∈ Ioo (X.edge .left s) (X.edge .right s)) {G : ℂ} (hg : Tendsto (gl l X s) (𝓝[H] (x : ℂ)) (𝓝 G)) :
    Vis e (κ s) (z x : ℂ) ∧ Psi e (κ s) (z x : ℂ) = G := by
  have : (𝓝[H] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
  exact psi_lim h.fine (F := 𝓝[H] (x : ℂ)) (t := κ s)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hS.maps hy, hS.eq y hy⟩) (hS.edge.lim x hx) hg

omit hW hs hsH in
/-- A point which goes to a time `u > 0` of the path was drawn at the time `κ u`. -/
theorem fresh_late (hx : x ∈ Ioo (X.edge .left s) (X.edge .right s)) {u : ℝ≥0} (hu : 0 < u) (hus : u ≤ s)
    (hxu : Fi X s x = X.η u) (ha : a ≤ κ u) : Drawn e a (κ s) (z x) :=
  ⟨κ u, ⟨ha, kappa_le h hu hus⟩, by rw [(psi_at h hS hx (gl_lim h hu hxu)).2, h.fine.exp]⟩

/-- If the path starts after the time `a`, all points were drawn after `a`. -/
theorem fresh_start (hx : x ∈ Ioo (X.edge .left s) (X.edge .right s)) (hxW : x ≠ W s) (ha : ∀ u, 0 < u → a ≤ κ u)
    (hst : ∀ τ, Tendsto l.liftMap (𝓝[H] 0) (𝓝 (e.tipLog τ)) → a ≤ τ) : Drawn e a (κ s) (z x) := by
  obtain ⟨u, hu, hxu⟩ := Fi_mid h.val h.inj hW hx
  rcases eq_or_lt_of_le (zero_le (a := u)) with h0 | h0
  · have h1 : Tendsto (Fi X s) (𝓝[H] (x : ℂ)) (𝓝[H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Fi_lim h.val s x
        rwa [← hxu, ← h0, h.val.2.1] at this
      · filter_upwards [self_mem_nhdsWithin] with y hy using ((Fi_conf h.val s).2.mapsTo hy).1
    rcases h.start with h2 | ⟨τ, hτ, h2⟩
    · exfalso
      have : (𝓝[H] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
      have hv := vis_side' h.fine (side_of h hW hS hsH hx hxW)
      have h3 : Tendsto (fun y => (gl l X s y).re) (𝓝[H] (x : ℂ)) atBot := h2.comp h1
      have h4 : Tendsto (gl l X s) (𝓝[H] (x : ℂ)) (𝓝 (Psi e (κ s) (z x : ℂ))) := by
        have h5 : Tendsto ζ (𝓝[H] (x : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (z x : ℂ)) := tendsto_nhdsWithin_iff.2
          ⟨hS.edge.lim x hx, by filter_upwards [self_mem_nhdsWithin] with y hy using le_of_lt (show 0 < (ζ y).im from hS.maps hy)⟩
        refine ((Psi_cont h.fine.gen hv).tendsto.comp h5).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy using hS.eq y hy
      exact not_tendsto_nhds_of_tendsto_atBot h3 _ ((Complex.continuous_re.tendsto _).comp h4)
    · exact ⟨τ, ⟨hst τ h2, (hτ s hs).le⟩, by rw [(psi_at h hS hx (h2.comp h1)).2, h.fine.exp]⟩
  · exact fresh_late h hS hx h0 hu.2 hxu.symm (ha u h0)

/-- **The mean at the two sides of the tip.** -/
theorem side_lim {p : Seed} (hp : p.good) {φ : ℝ} {J : ℂ → ℝ} {O : Set ℂ} {E : Set ℝ}
    (hO : ∀ v ∈ H, v ∉ X.track s → Complex.exp (l.liftMap v) ∈ O)
    (hD : ∀ θ ρ : ℝ, Fresh e a (κ s) θ → θ ∉ E → 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi e (κ s) v) ∈ O) →
      SideVal e p (κ s) φ J θ)
    (hx : x ∈ Ioo (X.edge .left s) (X.edge .right s)) (hxW : x ≠ W s) (hE : z x ∉ E) (hdr : Drawn e a (κ s) (z x)) :
    Tendsto (fun y => lmean l p φ J (Fi X s y) + p.σ * al X s y) (𝓝[H] (x : ℂ)) (𝓝 (if x < W s then -lam p.q else lam p.q)) := by
  obtain ⟨Λ, hΛ⟩ := (Fi_nearId h.val s).exists_secArg
  have hsd := side_of h hW hS hsH hx hxW
  have hζ : Tendsto ζ (𝓝[H] (x : ℂ)) (𝓝[H] ((z x : ℝ) : ℂ)) := tendsto_nhdsWithin_iff.2
    ⟨hS.edge.lim x hx, by filter_upwards [self_mem_nhdsWithin] with y hy using hS.maps hy⟩
  obtain ⟨ρ, hρ, hon⟩ := hS.edge.onto x hx 1 one_pos
  have h1 := (hD (z x) ρ ⟨vis_side' h.fine hsd, hdr, hsd⟩ hE hρ fun v hv => by
    obtain ⟨y, hy, rfl⟩ := hon v hv
    rw [hS.eq y hy.1]
    exact hO _ ((Fi_conf h.val s).2.mapsTo hy.1).1 (exterior_track ((Fi_conf h.val s).2.mapsTo hy.1)))
  have h1 := h1.comp hζ
  have hr : Tendsto (reading e p (κ s)) (𝓝[H] ((z x : ℝ) : ℂ)) (𝓝 (if x < W s then -lam p.q else lam p.q)) := by
    rcases lt_or_gt_of_ne hxW with h2 | h2
    · rw [ite_eq_left h2]; exact reading_left h.fine.gen hp (side_left' h hW hS hsH ⟨hx.1, h2⟩)
    · rw [ite_eq_right h2.not_gt]; exact reading_right h.fine.gen hp (side_right' h hW hS hsH ⟨h2, hx.2⟩)
  have h2 := (h1.add (hr.comp hζ)).sub ((side_arg h hW hs hS hsH hΛ hx).const_mul p.σ)
  rw [zero_add, mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [al_sec h.val hΛ hy]
  simp only [Function.comp_apply, reading, lmean, hS.eq y hy, gl]
  ring

omit h hW hs hsH in
/-- The points which go to a finite set are finitely many. -/
theorem finite_pre {E : Set ℝ} (hE : E.Finite) : {x | x ∈ Ioo (X.edge .left s) (X.edge .right s) ∧ z x ∈ E}.Finite :=
  Set.Finite.of_finite_image (hE.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
    fun x hx y hy hxy => hS.edge.mono.injOn hx.1 hy.1 hxy

end

end IGBlueprint.Lib.N40_4Fin
