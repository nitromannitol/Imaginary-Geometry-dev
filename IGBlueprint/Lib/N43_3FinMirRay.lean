import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N24_4Lift
import IGBlueprint.Lib.N24_5Scale
import IGBlueprint.Lib.N20_1Rotate
import IGBlueprint.Lib.N20_2Mirror
import IGBlueprint.Lib.N5_4Mirror

/-!
# Node 43.3: the mirrored plane ray

`rv e`: the ray `e` reflected by `σ z = - star z`. The angle becomes `-U - π` (plus a multiple of `2π`), the gap becomes
`2π - X`. The exterior maps are conjugated by the mirror. The reflected ray of a generated ray is generated.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N24_5Scale IGBlueprint.Lib.N24_5Ray
open IGBlueprint.Lib.N5_4 (mirrorHomeo)
open IGBlueprint.Lib.N1_1 (mirror_mirror mirror_pt mirror_pole)

/-! ### The mirror of the plane -/

theorem sig_real (x : ℝ) (z : ℂ) : sigma ((x : ℂ) * z) = (x : ℂ) * sigma z := by
  simp only [sigma_apply, star_mul', Complex.star_def, Complex.conj_ofReal]; ring

theorem sig_neg_one (z : ℂ) : cis π * star z = sigma z := by
  rw [sigma_apply, show cis π = -1 from Complex.exp_pi_mul_I]; ring

theorem sig_cis (x : ℝ) : sigma (cis x) = cis (π - x) := by
  rw [← sig_neg_one, Complex.star_def, ← N20_2.cis_neg_eq_conj, ← N24_5Scale.cis_add, sub_eq_add_neg]

theorem sig_inv (z : ℂ) : sigma z⁻¹ = (sigma z)⁻¹ := by
  rw [sigma_apply, sigma_apply, star_inv₀, inv_neg]

theorem sig_zero : sigma 0 = 0 := map_zero sigma

theorem sig_D {z : ℂ} : sigma z ∈ D ↔ z ∈ D := by
  unfold D
  rw [mem_ball_zero_iff, mem_ball_zero_iff, sigma_apply, norm_neg, norm_star]

theorem sig_cl {z : ℂ} (hz : z ∈ closure D) : sigma z ∈ closure D :=
  (show MapsTo sigma D D from fun _ h => sig_D.2 h).closure sigma.continuous hz

theorem sig_ne {z : ℂ} : sigma z ≠ 0 ↔ z ≠ 0 := by
  rw [Ne, Ne, map_eq_zero_iff sigma sigma.injective]

theorem mirror_sig (z : ℂ) : mirror (pt z) = pt (sigma z) := rfl

theorem value_mirror (x : Sph) : value (mirror x) = sigma (value x) := by
  induction x using OnePoint.rec with
  | infty => exact sig_zero.symm
  | coe z => rfl

/-- The conjugate of a holomorphic germ by the mirror. -/
theorem deriv_sig {g : ℂ → ℂ} {g' z : ℂ} (h : HasDerivAt g g' (sigma z)) :
    HasDerivAt (fun x => sigma (g (sigma x))) (star g') z := by
  have h1 : HasDerivAt (fun x => g (-x)) (-g') (star z) := by
    have h2 : HasDerivAt (fun x : ℂ => -x) (-1) (star z) := (hasDerivAt_id _).neg
    have h3 := HasDerivAt.comp (star z) (h₂ := g) (h := fun x : ℂ => -x) h h2
    rw [mul_neg_one] at h3
    exact h3
  have h4 := HasDerivAt.conj_conj h1
  rw [Complex.star_def, Complex.conj_conj] at h4
  have h5 := HasDerivAt.neg h4
  rw [map_neg, neg_neg] at h5
  exact h5

theorem mirror_inj : Function.Injective mirror := mirrorHomeo.injective

theorem mirror_disc : mirror '' disc = disc := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨sigma z, sig_D.2 hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pt (sigma z), ⟨_, sig_D.2 hz, rfl⟩, by rw [mirror_sig, sigma_sigma]⟩

theorem mirror_cl {x : Sph} : mirror x ∈ closure disc ↔ x ∈ closure disc := by
  have h : mirror '' closure disc = closure disc := by
    have h1 := mirrorHomeo.image_closure disc
    have h2 : (mirrorHomeo : Sph → Sph) = mirror := rfl
    rw [h2, mirror_disc] at h1
    exact h1
  constructor
  · intro hx
    rw [← h]
    exact ⟨_, hx, mirror_mirror x⟩
  · intro hx
    rw [← h]
    exact mem_image_of_mem _ hx

theorem image_pt_sig (K : Set ℂ) : pt '' (sigma '' K) = mirror '' (pt '' K) := by
  simp only [image_image]; rfl

theorem unb_sig (K : Set ℂ) : unboundedComp (sigma '' K) = mirror '' unboundedComp K := by
  have hp : pole ∈ (pt '' K)ᶜ := fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
  have h2 : (mirrorHomeo : Sph → Sph) = mirror := rfl
  have h3 := mirrorHomeo.image_connectedComponentIn hp
  rw [mirrorHomeo.image_compl, h2, mirror_pole] at h3
  rw [unboundedComp, unboundedComp, image_pt_sig, h3]

theorem lc_mir (f : SphereMap) (w : ℂ) : localCoord (mirror ∘ f ∘ mirror) w = sigma (localCoord f (sigma w)) :=
  value_mirror _

theorem inv_mir (f : SphereMap) (w : ℂ) :
    localCoord (invert ∘ mirror ∘ f ∘ mirror) w = sigma (localCoord (invert ∘ f) (sigma w)) := by
  show value (invert (mirror (f (mirror (pt w))))) = sigma (value (invert (f (pt (sigma w)))))
  rw [value_invert, value_mirror, value_invert, sig_inv, mirror_sig]

/-- Reflecting a normalized exterior map. -/
theorem rec_mir {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f) :
    reciprocalDisk (sigma '' K) s (mirror ∘ f ∘ mirror) := by
  obtain ⟨⟨⟨hU, hV, hbij, hc, hhol⟩, hcl⟩, hp, hder⟩ := hf
  have hm : ContinuousOn mirror (closure disc) := N3_2.continuous_mirror.continuousOn
  have hmd : MapsTo mirror disc disc := fun x hx => mirror_disc ▸ mem_image_of_mem mirror hx
  have hbm : BijOn mirror disc disc := by
    refine ⟨hmd, (mirrorHomeo.injective.injOn : InjOn mirror disc), fun x hx => ?_⟩
    rw [mirror_disc]; exact hx
  unfold reciprocalDisk
  rw [unb_sig]
  refine ⟨⟨⟨hU, ⟨mirrorHomeo.isOpenMap _ hV.1, hV.2.image _ N3_2.continuous_mirror.continuousOn⟩, ?_, ?_,
    fun z hz hzp => ?_⟩, ?_⟩, ?_, ?_⟩
  · exact ((mirrorHomeo.injective.injOn : InjOn mirror _).bijOn_image).comp (hbij.comp hbm)
  · exact N3_2.continuous_mirror.comp_continuousOn (hc.comp (hm.mono subset_closure) hmd)
  · have h1 : f (pt (sigma z)) ≠ pole := fun h0 => hzp (by
      show mirror (f (mirror (pt z))) = pole
      rw [mirror_sig, h0]; rfl)
    have h2 := (hhol (sigma z) (hmd hz) h1).hasDerivAt
    exact ((deriv_sig h2).congr_of_eventuallyEq (.of_forall fun w => lc_mir f w)).differentiableAt
  · exact N3_2.continuous_mirror.comp_continuousOn (hcl.comp hm fun x hx => mirror_cl.2 hx)
  · show mirror (f (mirror (pt 0))) = pole
    rw [mirror_sig, sig_zero, hp]; rfl
  · have hne : deriv (localCoord (invert ∘ f)) 0 ≠ 0 := by
      rw [hder]; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h1 := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    rw [hder, ← sig_zero] at h1
    have h2 := (deriv_sig h1).congr_of_eventuallyEq (.of_forall fun w => inv_mir f w)
    rw [h2.deriv, Complex.star_def, Complex.conj_ofReal]

/-! ### The reflected ray -/

/-- The reflected ray. -/
def rv (e : PlaneRay) : PlaneRay :=
  ⟨fun t => fracTurn (-e.U 0 - π) + e.U 0 - e.U t, fun t => fullTurn - e.X t, fun t => sigma (e.η t)⟩

variable (e : PlaneRay)

theorem rv_U : ∃ m : ℤ, ∀ t, (rv e).U t = -e.U t - π + 2 * π * m := by
  obtain ⟨m, hm⟩ := N24_4.integer_angle (-e.U 0 - π)
  refine ⟨m, fun t => ?_⟩
  show fracTurn (-e.U 0 - π) + e.U 0 - e.U t = _
  rw [hm]; ring

theorem rv_cis (t : ℝ) : cis ((rv e).U t) = sigma (cis (e.U t)) := by
  obtain ⟨m, hm⟩ := rv_U e
  rw [hm, N21_2.cis_add, N21_2.cis_int, mul_one, sig_cis]
  have h : cis (-(2 * π)) = 1 := by simpa using N21_2.cis_int (-1)
  rw [show -e.U t - π = (π - e.U t) + -(2 * π) by ring, N21_2.cis_add, h, mul_one]

theorem cis_w (t : ℝ) : cis (e.w t) = star (cis (e.U t)) := by
  show cis (-fracTurn (e.U t)) = _
  rw [N20_2.cis_neg_eq_conj, cis_fracTurn]; rfl

theorem rv_w (t : ℝ) : cis ((rv e).w t) = sigma (cis (e.w t)) := by
  rw [cis_w, cis_w, rv_cis]; simp [sigma_apply]

theorem rv_ww (t : ℝ) : cis ((rv e).w t + e.w t) = -1 := by
  have h : cis (e.w t) * star (cis (e.w t)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ArcNonconstancy.norm_cis]; simp
  rw [N24_5Scale.cis_add, rv_w, sigma_apply, neg_mul, mul_comm, h]

theorem rv_trace (t : ℝ) : (rv e).trace t = sigma '' e.trace t := by
  simp only [PlaneRay.trace, image_insert_eq, sig_zero, image_image]; rfl

theorem rv_outside {t : ℝ} {z : ℂ} : sigma z ∈ (rv e).outside t ↔ z ∈ e.outside t := by
  unfold PlaneRay.outside
  rw [rv_trace, mem_compl_iff, mem_compl_iff, sigma.injective.mem_set_image]

theorem rv_domain (t : ℝ) : (rv e).domain t = mirror '' e.domain t := by
  unfold PlaneRay.domain; rw [rv_trace, unb_sig]

theorem rv_exterior {t : ℝ} {z : ℂ} : sigma z ∈ (rv e).exterior t ↔ z ∈ e.exterior t := by
  show mirror (pt z) ∈ (rv e).domain t ↔ pt z ∈ e.domain t
  rw [rv_domain]
  exact mirror_inj.mem_set_image

theorem rv_loss (z : ℂ) : (rv e).loss (sigma z) = e.loss z := by
  unfold PlaneRay.loss; simp only [rv_exterior]

theorem rv_normalized : (rv e).normalized := by
  show fracTurn (-e.U 0 - π) + e.U 0 - e.U 0 = fracTurn (fracTurn (-e.U 0 - π) + e.U 0 - e.U 0)
  rw [add_sub_cancel_right]
  exact (fracTurn_congr (cis_fracTurn _)).symm

theorem rv_rv {e : PlaneRay} (he : e.normalized) : rv (rv e) = e := by
  have h0 : fracTurn (-(rv e).U 0 - π) = e.U 0 := by
    rw [he]
    refine fracTurn_congr ?_
    have h : cis (-(2 * π)) = 1 := by simpa using N21_2.cis_int (-1)
    have h1 := rv_cis e 0
    rw [sig_cis] at h1
    rw [sub_eq_add_neg, N24_5Scale.cis_add, N20_2.cis_neg_eq_conj, h1, ← N20_2.cis_neg_eq_conj, ← N24_5Scale.cis_add,
      show -(π - e.U 0) + -π = e.U 0 + -(2 * π) by ring, N24_5Scale.cis_add, h, mul_one]
  have hU : (rv (rv e)).U = e.U := by
    funext t
    show fracTurn (-(rv e).U 0 - π) + (rv e).U 0 - (rv e).U t = e.U t
    rw [h0]
    show e.U 0 + (fracTurn (-e.U 0 - π) + e.U 0 - e.U 0) - (fracTurn (-e.U 0 - π) + e.U 0 - e.U t) = _
    ring
  have hX : (rv (rv e)).X = e.X := funext fun t => sub_sub_cancel _ _
  have hη : (rv (rv e)).η = e.η := funext fun t => sigma_sigma _
  cases e
  simp only [rv] at *
  congr

end IGBlueprint.Lib.N43_3Fin.Mir
