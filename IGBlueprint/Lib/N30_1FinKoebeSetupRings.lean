import IGBlueprint.Lib.N30_1FinKoebeSetupStep

/-!
# The first rings (for `GoalSetup`)

The exterior map `g` of a hole `A` gives the ring map `ζ ↦ g (c + r ζ)` on every `1 < |ζ| < q`
(`ring_of_iso`). For `q` close to `1` the ring lies in a given neighbourhood of `A`
(`eventually_ring_sub`), so finitely many disjoint holes have disjoint rings (`exists_rings`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1FinKoebe

/-- The ring map of the exterior map `g` from the outside of the disc of centre `c`, radius `r`. -/
def rmap (c : ℂ) (r : ℝ) (g : ℂ → ℂ) (ζ : ℂ) : ℂ := g (c + r * ζ)

theorem norm_aff {c ζ : ℂ} {r : ℝ} (hr : 0 < r) : dist (c + r * ζ) c = r * ‖ζ‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem aff_surj {c w : ℂ} {r : ℝ} (hr : 0 < r) : ∃ ζ : ℂ, c + r * ζ = w := by
  have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  exact ⟨(w - c) / r, by field_simp; ring⟩

/-- The affine image of a set of radii `1 < |ζ|`, `P |ζ|`. -/
theorem rmap_image {c : ℂ} {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) (P Q : ℝ → Prop)
    (hPQ : ∀ t, P t ↔ Q (r * t)) :
    rmap c r g '' {ζ | 1 < ‖ζ‖ ∧ P ‖ζ‖} = g '' ({w | Q (dist w c)} \ closedBall c r) := by
  ext z
  constructor
  · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
    refine ⟨c + r * ζ, ⟨?_, fun h => ?_⟩, rfl⟩
    · change Q (dist (c + r * ζ) c)
      rw [norm_aff hr]; exact (hPQ _).1 h2
    · rw [mem_closedBall, norm_aff hr] at h
      nlinarith
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    obtain ⟨ζ, rfl⟩ := aff_surj (c := c) (w := w) hr
    have h1' : Q (dist (c + r * ζ) c) := h1
    rw [norm_aff hr] at h1'
    rw [mem_closedBall, norm_aff hr, not_le] at h2
    exact ⟨ζ, ⟨by nlinarith, (hPQ _).2 h1'⟩, rfl⟩

variable {A : Set ℂ} {c : ℂ} {r : ℝ} {f g : ℂ → ℂ}

theorem ring_of_iso (hr : 0 < r) (h : Iso A (closedBall c r) f g) (q : ℝ) :
    Ring A q (rmap c r g) := by
  have hm : MapsTo (fun ζ : ℂ => c + r * ζ) (Ann 1 q) (closedBall c r)ᶜ := fun ζ hζ h1 => by
    rw [mem_closedBall, norm_aff hr] at h1
    nlinarith [hζ.1]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨h.dg.comp (by fun_prop) hm, h.symm.injOn.comp (fun x _ y _ e => ?_) hm, ?_,
    fun s h1 _ => ?_, fun s h1 _ => ?_⟩
  · exact mul_left_cancel₀ hr' (add_left_cancel e)
  · rw [disjoint_left]
    rintro _ ⟨ζ, hζ, rfl⟩ h1
    exact h.mg (hm hζ) h1
  · have h2 := rmap_image (c := c) hr g (fun t => t < s) (fun t => t < r * s)
      fun t => (mul_lt_mul_iff_right₀ hr).symm
    have h3 := h.symm.fill_open (S := ball c (r * s))
      (closedBall_subset_ball (by nlinarith)) isOpen_ball
    exact (congrArg (fun T => IsOpen (A ∪ T)) h2).mpr h3
  · have h2 := rmap_image (c := c) hr g (fun t => t ≤ s) (fun t => t ≤ r * s)
      fun t => (mul_le_mul_iff_right₀ hr).symm
    have h3 := h.symm.fill_cpt (S := closedBall c (r * s))
      (closedBall_subset_closedBall (by nlinarith)) (isCompact_closedBall _ _)
    exact (congrArg (fun T => IsCompact (A ∪ T)) h2).mpr h3

/-- Thin rings lie in a given neighbourhood of the hole. -/
theorem eventually_ring_sub (hr : 0 < r) (h : Iso A (closedBall c r) f g) {U : Set ℂ}
    (hU : IsOpen U) (hA : A ⊆ U) : ∀ᶠ q in 𝓝[>] (1 : ℝ), rmap c r g '' Ann 1 q ⊆ U := by
  have hF : IsClosed (f '' Uᶜ) := h.closed hU.isClosed_compl (compl_subset_compl.2 hA)
  have hd : closedBall c r ⊆ (f '' Uᶜ)ᶜ := by
    rintro w hw ⟨z, hz, rfl⟩
    exact h.mf (fun h1 => hz (hA h1)) hw
  obtain ⟨δ, hδ, hs⟩ := (isCompact_closedBall c r).exists_thickening_subset_open hF.isOpen_compl hd
  rw [thickening_closedBall hδ hr.le] at hs
  have h1 : (1 : ℝ) < 1 + δ / r := by linarith [div_pos hδ hr]
  filter_upwards [Ioo_mem_nhdsGT h1] with q hq
  rintro _ ⟨ζ, hζ, rfl⟩
  by_contra hzU
  have h2 : r * ‖ζ‖ < δ + r := by
    have h3 : ‖ζ‖ < 1 + δ / r := hζ.2.trans hq.2
    calc r * ‖ζ‖ < r * (1 + δ / r) := mul_lt_mul_of_pos_left h3 hr
      _ = δ + r := by field_simp; ring
  have h4 : c + r * ζ ∈ (closedBall c r)ᶜ := fun h1 => by
    rw [mem_closedBall, norm_aff hr] at h1
    nlinarith [hζ.1]
  exact hs (by rw [mem_ball, norm_aff hr]; exact h2) ⟨_, hzU, h.fg _ h4⟩

variable {n : ℕ}

/-- **Disjoint bounded rings around all holes.** -/
theorem exists_rings (hG : GoalRiemann) {K : Fin n → Set ℂ} (hK : Config K) :
    ∃ (q : ℝ) (ψ : Fin n → ℂ → ℂ), Rings K q ψ ∧
      ∀ j, Bornology.IsBounded (ψ j '' Ann 1 q) := by
  have h1 := fun j => riemann_iso hG (hK.comp j) (hK.conn j) (hK.nt j) (conn_compl_of_config hK j)
  choose c r f g hr hi using h1
  -- disjoint neighbourhoods of the holes
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (thickening δ (K i)) (thickening δ (K j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun δ h => absurd e h
    · obtain ⟨δ, hδ, hd⟩ :=
        (hK.disj i j e).exists_thickenings (hK.comp i) (hK.comp j).isClosed
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε _
      exact hd.mono (thickening_mono hε.2.le _) (thickening_mono hε.2.le _)
  obtain ⟨δ, hd, hδ⟩ := (h2.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  have h3 : ∀ᶠ q in 𝓝[>] (1 : ℝ), ∀ j,
      rmap (c j) (r j) (g j) '' Ann 1 q ⊆ thickening δ (K j) :=
    eventually_all.2 fun j => eventually_ring_sub (hr j) (hi j) isOpen_thickening
      (self_subset_thickening hδ _)
  obtain ⟨q, hq, hq1⟩ := (h3.and self_mem_nhdsWithin).exists
  refine ⟨q, fun j => rmap (c j) (r j) (g j), ⟨hq1, fun j => ring_of_iso (hr j) (hi j) q,
    fun j l e => ?_, fun j l e => ?_, hK.disj⟩, fun j => ?_⟩
  · exact (hd j l e).mono (hq j) (self_subset_thickening hδ _)
  · exact (hd j l e).mono (hq j) (hq l)
  · exact (hK.comp j).isBounded.thickening.subset (hq j)

end IGBlueprint.Lib.N30_1FinKoebe
