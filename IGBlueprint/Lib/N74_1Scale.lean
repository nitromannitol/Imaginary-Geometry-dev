import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.N74_1

/-!
# Node 74.1: uniqueness of the exterior map and rescaling of a ray

* `eq_of_reciprocalDisk`: two maps with `reciprocalDisk K s` that are `pole` off `closure disc`
  are equal (Schwarz's lemma for the transition map and its inverse);
* `inv_spec`: the chosen map `e.inv u` of a generated ray is such a map.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N74_1Scale

open IGBlueprint IGBlueprint.Lib.N74_1Ray

/-! ### The transition map between two reciprocal charts -/

theorem exists_transition {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s t : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K t f₂) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ MapsTo φ D D ∧ φ 0 = 0 ∧
      (∀ z ∈ D, recip f₂ (φ z) = recip f₁ z) ∧
      deriv (recip f₁) 0 = deriv (recip f₂) 0 * deriv φ 0 := by
  have hD : IsOpen D := isOpen_ball
  have hd₂ := differentiableOn_recip h₂ hK
  have hi₂ := injOn_recip h₂ hK
  set E := QuantumZipper.CA.univalentOPH hD hd₂ hi₂ with hE
  have himg : ∀ z ∈ D, recip f₁ z ∈ recip f₂ '' D := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := h₂.1.1.2.2.1.surjOn (mem_of_mem_D h₁ hz)
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w, hw, by rw [recip_apply, recip_apply, hyz]⟩
  set φ : ℂ → ℂ := fun z => E.symm (recip f₁ z) with hφ
  have hφD : MapsTo φ D D := fun z hz => by
    have : recip f₁ z ∈ E.target := himg z hz
    exact E.map_target this
  have hφd : DifferentiableOn ℂ φ D :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hd₂ hi₂).comp
      (differentiableOn_recip h₁ hK) himg
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hφ0 : φ 0 = 0 := by
    show E.symm (recip f₁ 0) = 0
    have h := QuantumZipper.CA.univalentOPH_symm_apply_apply hD hd₂ hi₂ h0D
    rw [recip_zero h₂] at h
    rw [recip_zero h₁]
    exact h
  have hcomp : ∀ z ∈ D, recip f₂ (φ z) = recip f₁ z := fun z hz =>
    QuantumZipper.CA.univalentOPH_apply_symm_apply hD hd₂ hi₂ (himg z hz)
  refine ⟨φ, hφd, hφD, hφ0, hcomp, ?_⟩
  have hev : recip f₁ =ᶠ[𝓝 0] recip f₂ ∘ φ := by
    filter_upwards [hD.mem_nhds h0D] with z hz
    exact (hcomp z hz).symm
  have hdφ : DifferentiableAt ℂ φ 0 := hφd.differentiableAt (hD.mem_nhds h0D)
  have hd2 : DifferentiableAt ℂ (recip f₂) (φ 0) := by
    rw [hφ0]
    exact hd₂.differentiableAt (hD.mem_nhds h0D)
  rw [hev.deriv_eq, deriv_comp 0 hd2 hdφ, hφ0]

/-- Two uniformizations with the same normalization have the same reciprocal chart. -/
theorem eqOn_recip {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K s f₂) :
    EqOn (recip f₁) (recip f₂) D := by
  obtain ⟨φ, hφd, hφD, hφ0, hφc, hφch⟩ := exists_transition hK h₁ h₂
  obtain ⟨ψ, hψd, hψD, hψ0, hψc, -⟩ := exists_transition hK h₂ h₁
  have e₁ : deriv (recip f₁) 0 = (Real.exp (-s) : ℂ) := h₁.2.2
  have e₂ : deriv (recip f₂) 0 = (Real.exp (-s) : ℂ) := h₂.2.2
  rw [e₁, e₂] at hφch
  have hne : ((Real.exp (-s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hφ1 : deriv φ 0 = 1 := by
    have := hφch
    field_simp at this
    exact this.symm
  have hinj := injOn_recip h₁ hK
  have hψφ : ∀ z ∈ D, ψ (φ z) = z := fun z hz =>
    hinj (hψD (hφD hz)) hz (by rw [hψc _ (hφD hz), hφc z hz])
  have hmaps : ∀ {g : ℂ → ℂ}, MapsTo g D D → MapsTo g (ball 0 1) (closedBall 0 1) :=
    fun hg _ hz => ball_subset_closedBall (hg hz)
  have hnorm : ∀ z ∈ D, ‖φ z‖ = ‖z‖ := by
    intro z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have a := Complex.norm_le_norm_of_mapsTo_ball hφd (hmaps hφD) hφ0 hz'
    have b := Complex.norm_le_norm_of_mapsTo_ball hψd (hmaps hψD) hψ0
      (show ‖φ z‖ < 1 from mem_ball_zero_iff.1 (hφD hz))
    rw [hψφ z hz] at b
    exact le_antisymm a b
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  set h := dslope φ 0 with hh
  have hhd : DifferentiableOn ℂ h D :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0D)).2 hφd
  have hmul : ∀ z, φ z = z * h z := fun z => by
    have := sub_smul_dslope φ 0 z
    rw [hφ0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hh0 : h 0 = 1 := by rw [hh, dslope_same, hφ1]
  have hmax : IsMaxOn (norm ∘ h) D 0 := by
    intro z hz
    show ‖h z‖ ≤ ‖h 0‖
    rw [hh0, norm_one]
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hh0, norm_one]
    · have := hnorm z hz
      rw [hmul z, norm_mul] at this
      have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have : ‖h z‖ = 1 := by
        have h2 : ‖z‖ * ‖h z‖ = ‖z‖ * 1 := by rw [mul_one]; exact this
        exact mul_left_cancel₀ hzpos.ne' h2
      rw [this]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hhd h0D hmax
  intro z hz
  have hφz : φ z = z := by
    rw [hmul z, hconst hz]
    simp [hh0]
  rw [← hφc z hz, hφz]

/-- **Uniqueness of the exterior map.** -/
theorem eq_of_reciprocalDisk {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K s f₂)
    (o₁ : ∀ x ∉ closure disc, f₁ x = pole) (o₂ : ∀ x ∉ closure disc, f₂ x = pole) :
    f₁ = f₂ := by
  have hdisc : EqOn f₁ f₂ disc := by
    rintro _ ⟨z, hz, rfl⟩
    have h := eqOn_recip hK h₁ h₂ hz
    rw [recip_apply, recip_apply, inv_inj] at h
    have m₁ := mem_of_mem_D h₁ hz
    have m₂ := mem_of_mem_D h₂ hz
    have n : ∀ {y}, y ∈ unboundedComp K → y ∈ ({pt 0}ᶜ : Set Sph) := fun hy hy0 =>
      pt_zero_notMem_unboundedComp hK (mem_singleton_iff.1 hy0 ▸ hy)
    exact value_injOn (n m₁) (n m₂) h
  have hcl : EqOn f₁ f₂ (closure disc) :=
    hdisc.of_subset_closure h₁.1.2 h₂.1.2 subset_closure subset_rfl
  funext x
  by_cases hx : x ∈ closure disc
  · exact hcl hx
  · rw [o₁ x hx, o₂ x hx]

/-- `reciprocalDisk` only sees the values on `closure disc`. -/
theorem reciprocalDisk_congr {K : Set ℂ} {s : ℝ} {f g : SphereMap} (hf : reciprocalDisk K s f)
    (hfg : EqOn f g (closure disc)) : reciprocalDisk K s g := by
  have hD : ∀ {z : ℂ}, z ∈ D → localCoord g =ᶠ[𝓝 z] localCoord f := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    show value (g (pt w)) = value (f (pt w))
    rw [hfg (subset_closure (mem_image_of_mem pt hw))]
  have hdg : EqOn f g disc := fun x hx => hfg (subset_closure hx)
  obtain ⟨⟨⟨hU, hV, hbij, hc, hhol⟩, hcl⟩, hp, hder⟩ := hf
  refine ⟨⟨⟨hU, hV, hbij.congr hdg, hc.congr fun x hx => (hdg hx).symm, fun z hz hzp => ?_⟩,
    hcl.congr fun x hx => (hfg hx).symm⟩, ?_, ?_⟩
  · have hzD := ArcNonconstancy.mem_ball_of_pt_mem_disc hz
    rw [← hdg hz] at hzp
    exact (hhol z hz hzp).congr_of_eventuallyEq (hD hzD)
  · rw [← hfg (subset_closure (mem_image_of_mem pt (mem_ball_self one_pos)))]
    exact hp
  · have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
    have hev : localCoord (invert ∘ g) =ᶠ[𝓝 0] localCoord (invert ∘ f) := by
      filter_upwards [isOpen_ball.mem_nhds h0D] with w hw
      show value (invert (g (pt w))) = value (invert (f (pt w)))
      rw [hfg (subset_closure (mem_image_of_mem pt hw))]
    rw [hev.deriv_eq]
    exact hder

/-- The chosen exterior map of a generated ray: normalized, and `pole` off `closure disc`. -/
theorem inv_spec {e : PlaneRay} (hg : e.generated) (u : ℝ) :
    reciprocalDisk (e.trace u) u (e.inv u) ∧ ∀ x ∉ closure disc, e.inv u x = pole := by
  have h := (atTip_of_generated hg u).1
  classical
  let f' : SphereMap := fun x => if x ∈ closure disc then e.inv u x else pole
  have hex : ∃ f, reciprocalDisk (e.trace u) u f ∧ ∀ x ∉ closure disc, f x = pole :=
    ⟨f', reciprocalDisk_congr h fun x hx => by simp [f', hx],
      fun x hx => by simp [f', hx]⟩
  exact Classical.epsilon_spec hex

/-- Any normalized exterior map that is `pole` off `closure disc` is the chosen one. -/
theorem inv_eq {e : PlaneRay} (hg : e.generated) (u : ℝ) {f : SphereMap}
    (hf : reciprocalDisk (e.trace u) u f) (hfo : ∀ x ∉ closure disc, f x = pole) : e.inv u = f :=
  eq_of_reciprocalDisk (zero_mem_trace e u) (inv_spec hg u).1 hf (inv_spec hg u).2 hfo

/-! ### Dilations of the sphere -/

/-- `dilation (exp (-t₀))` as a homeomorphism. -/
def dilHomeo (t₀ : ℝ) : Sph ≃ₜ Sph :=
  (Homeomorph.mulLeft₀ ((Real.exp (-t₀) : ℝ) : ℂ)
    (by exact_mod_cast (Real.exp_pos _).ne')).onePointCongr

theorem coe_dilHomeo (t₀ : ℝ) : ⇑(dilHomeo t₀) = dilation (Real.exp (-t₀)) := by
  funext x
  induction x using OnePoint.rec <;> rfl

theorem value_dilation (c : ℝ) (y : Sph) : value (dilation c y) = c * value y := by
  induction y using OnePoint.rec with
  | infty => show (0 : ℂ) = c * 0; rw [mul_zero]
  | coe z => rfl

theorem dilation_pole (c : ℝ) : dilation c pole = pole := rfl

theorem dilation_pt (c : ℝ) (z : ℂ) : dilation c (pt z) = pt ((c : ℂ) * z) := rfl

theorem image_pt_scale (c : ℝ) (K : Set ℂ) :
    pt '' ((fun z => (c : ℂ) * z) '' K) = dilation c '' (pt '' K) := by
  simp only [image_image]
  rfl

theorem unboundedComp_scale (t₀ : ℝ) (K : Set ℂ) :
    unboundedComp ((fun z => ((Real.exp (-t₀) : ℝ) : ℂ) * z) '' K) =
      dilHomeo t₀ '' unboundedComp K := by
  have hp : pole ∈ (pt '' K)ᶜ := fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
  rw [unboundedComp, unboundedComp, (dilHomeo t₀).image_connectedComponentIn hp,
    (dilHomeo t₀).image_compl, coe_dilHomeo, image_pt_scale]
  rfl

/-- Rescaling a normalized exterior map. -/
theorem reciprocalDisk_scale {K : Set ℂ} {s t₀ : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K (s + t₀) f) :
    reciprocalDisk ((fun z => ((Real.exp (-t₀) : ℝ) : ℂ) * z) '' K) s
      (dilation (Real.exp (-t₀)) ∘ f) := by
  set h := dilHomeo t₀ with hh
  have hcoe : ⇑h = dilation (Real.exp (-t₀)) := coe_dilHomeo t₀
  obtain ⟨⟨⟨hU, hV, hbij, hc, hhol⟩, hcl⟩, hp, hder⟩ := hf
  unfold reciprocalDisk
  rw [unboundedComp_scale]
  have hlc : localCoord (dilation (Real.exp (-t₀)) ∘ f) =
      fun w => ((Real.exp (-t₀) : ℝ) : ℂ) * localCoord f w :=
    funext fun w => value_dilation _ _
  refine ⟨⟨⟨hU, ⟨h.isOpenMap _ hV.1, hV.2.image _ h.continuous.continuousOn⟩, ?_, ?_,
    fun z hz hzp => ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [← hcoe]
    exact (h.injective.injOn.bijOn_image).comp hbij
  · rw [← hcoe]
    exact h.continuous.comp_continuousOn hc
  · have hfz : f (pt z) ≠ pole := fun h0 => hzp (by simp only [Function.comp_apply, h0]; rfl)
    rw [hlc]
    exact (hhol z hz hfz).const_mul _
  · rw [← hcoe]
    exact h.continuous.comp_continuousOn hcl
  · simp only [Function.comp_apply, hp]
    rfl
  · have hlc' : localCoord (invert ∘ dilation (Real.exp (-t₀)) ∘ f) =
        fun w => (((Real.exp (-t₀) : ℝ) : ℂ))⁻¹ * recip f w := by
      funext w
      show value (invert (dilation (Real.exp (-t₀)) (f (pt w)))) = _
      rw [value_invert, value_dilation, mul_inv, recip_apply]
    rw [hlc', deriv_const_mul_field']
    show (((Real.exp (-t₀) : ℝ) : ℂ))⁻¹ * deriv (recip f) 0 = _
    rw [show deriv (recip f) 0 = _ from hder, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Real.exp_neg, ← Real.exp_add]
    congr 2
    ring

/-- The exterior map is determined by its normalization. -/
theorem exteriorInverse_eq {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K s f) (ho : ∀ x ∉ closure disc, f x = pole) :
    exteriorInverse K s = f := by
  have h := Classical.epsilon_spec
    (p := fun f => reciprocalDisk K s f ∧ ∀ z ∉ closure disc, f z = pole) ⟨f, hf, ho⟩
  exact eq_of_reciprocalDisk hK h.1 hf h.2 ho

/-! ### The rescaled ray `e.viewedAt t₀` -/

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add]

theorem cis_fracTurn (x : ℝ) : cis (fracTurn x) = cis x := by
  have h := Complex.norm_mul_exp_arg_mul_I (cis x)
  rw [ArcNonconstancy.norm_cis, Complex.ofReal_one, one_mul] at h
  exact h

theorem fracTurn_congr {x y : ℝ} (h : cis x = cis y) : fracTurn x = fracTurn y := by
  unfold fracTurn
  rw [h]

section View

variable (e : PlaneRay) (t₀ : ℝ)

theorem w_viewedAt (s : ℝ) : (e.viewedAt t₀).w s = e.w (s + t₀) := by
  show -fracTurn (fracTurn (e.U t₀) + (e.U (s + t₀) - e.U t₀)) = -fracTurn (e.U (s + t₀))
  congr 1
  refine fracTurn_congr ?_
  rw [cis_add, cis_fracTurn, ← cis_add]
  ring_nf

theorem trace_viewedAt (s : ℝ) :
    (e.viewedAt t₀).trace s =
      (fun z => ((Real.exp (-t₀) : ℝ) : ℂ) * z) '' e.trace (s + t₀) := by
  simp only [PlaneRay.trace, PlaneRay.viewedAt, image_insert_eq, mul_zero, image_image]
  congr 1
  ext z
  simp only [mem_image, mem_Iic]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + t₀, by linarith, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y - t₀, by linarith, by simp⟩

theorem inward_viewedAt (s : ℝ) : (e.viewedAt t₀).inward s = e.inward (s + t₀) := by
  have hw := w_viewedAt e t₀ s
  have hU : ∀ t : ℝ, (e.viewedAt t₀).U (s + t) - (e.viewedAt t₀).U s =
      e.U (s + t₀ + t) - e.U (s + t₀) := by
    intro t
    show fracTurn (e.U t₀) + (e.U (s + t + t₀) - e.U t₀) -
      (fracTurn (e.U t₀) + (e.U (s + t₀) - e.U t₀)) = _
    rw [add_right_comm s t t₀]
    ring
  have hX : ∀ t : ℝ, (e.viewedAt t₀).X (s + t) = e.X (s + t₀ + t) := by
    intro t
    show e.X (s + t + t₀) = _
    rw [add_right_comm]
  simp only [PlaneRay.inward, hw, hU, hX]

variable {e}

theorem inv_viewedAt (hg : e.generated) (s : ℝ) :
    (e.viewedAt t₀).inv s = dilation (Real.exp (-t₀)) ∘ e.inv (s + t₀) := by
  have hspec := inv_spec hg (s + t₀)
  show exteriorInverse ((e.viewedAt t₀).trace s) s = _
  rw [trace_viewedAt]
  refine exteriorInverse_eq (show (0 : ℂ) ∈ (fun z => ((Real.exp (-t₀) : ℝ) : ℂ) * z) ''
    e.trace (s + t₀) from ⟨0, zero_mem_trace e _, mul_zero _⟩)
    (reciprocalDisk_scale hspec.1) fun x hx => ?_
  simp only [Function.comp_apply, hspec.2 x hx]
  rfl

theorem atTip_viewedAt (hg : e.generated) (s : ℝ) : (e.viewedAt t₀).atTip s := by
  have hspec := inv_spec hg (s + t₀)
  refine ⟨?_, ?_⟩
  · rw [inv_viewedAt t₀ hg, trace_viewedAt]
    exact reciprocalDisk_scale hspec.1
  · rw [inv_viewedAt t₀ hg, w_viewedAt, Function.comp_apply,
      (atTip_of_generated hg (s + t₀)).2]
    rfl

/-- **The rescaled ray is generated.** -/
theorem viewedAt_generated (hg : e.generated) : (e.viewedAt t₀).generated := by
  have hU : Continuous e.U := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((hg (x+1)).2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hη := continuous_eta hg
  intro T
  refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
  · have h1 : Tendsto (fun s : ℝ => e.η (s + t₀)) atBot (𝓝 0) :=
      (hg 0).1.comp (tendsto_atBot_add_const_right _ t₀ tendsto_id)
    have h2 := h1.const_mul (((Real.exp (-t₀) : ℝ) : ℂ))
    rw [mul_zero] at h2
    exact h2
  · exact (continuous_const.add
      ((hU.comp (continuous_id.add continuous_const)).sub continuous_const)).continuousOn
  · exact (continuous_const.mul (hη.comp (continuous_id.add continuous_const))).continuousOn
  have hgt := (hg (T + t₀)).2.2.2 (s + t₀) (by linarith)
  refine ⟨hgt.1, atTip_viewedAt t₀ hg s, ?_, fun t hst => ?_⟩
  · rw [inward_viewedAt]
    have hset : {t : ℝ≥0 | s + t ≤ T} = {t : ℝ≥0 | s + t₀ + t ≤ T + t₀} := by
      ext t
      show s + (t : ℝ) ≤ T ↔ s + t₀ + (t : ℝ) ≤ T + t₀
      constructor <;> intro h <;> linarith
    rw [hset]
    exact hgt.2.2.1
  · have hstep := hgt.2.2.2 t (by linarith)
    obtain ⟨h1, h2, h3⟩ := hstep
    refine ⟨?_, ?_, ?_⟩
    · rw [inward_viewedAt]
      exact h1
    · rw [inward_viewedAt, inv_viewedAt t₀ hg, Function.comp_apply, h2]
      show pt _ = pt (((Real.exp (-t₀) : ℝ) : ℂ) * e.η (s + t + t₀))
      rw [add_right_comm s t t₀]
    · intro z hz
      rw [inward_viewedAt, inv_viewedAt t₀ hg, inv_viewedAt t₀ hg, Function.comp_apply,
        Function.comp_apply, ← h3 z hz, add_right_comm s t t₀]

end View

/-! ### The path of the rescaled ray -/

/-- The change of clock `u ↦ a u / (1 + (a - 1) u)` of `[0,1]`. -/
def clk (a u : ℝ) : ℝ := a * u / (1 + (a - 1) * u)

section Clock

variable {a : ℝ} (ha : 0 < a)
include ha

theorem clk_den_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < 1 + (a - 1) * u := by
  rcases hu.2.lt_or_eq with h | h
  · nlinarith [mul_nonneg ha.le hu.1]
  · rw [h]; linarith

theorem clk_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clk a u ∈ Icc (0 : ℝ) 1 := by
  have hd := clk_den_pos ha hu
  unfold clk
  constructor
  · exact div_nonneg (mul_nonneg ha.le hu.1) hd.le
  · rw [div_le_one hd]
    linarith [hu.2]

theorem clk_strictMonoOn {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huv : u < v) : clk a u < clk a v := by
  unfold clk
  rw [div_lt_div_iff₀ (clk_den_pos ha hu) (clk_den_pos ha hv)]
  nlinarith

theorem clk_surj {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, clk a u = v := by
  have hd : 0 < a - (a - 1) * v := by
    rcases hv.2.lt_or_eq with h | h
    · nlinarith [mul_pos ha (sub_pos.2 h), hv.1]
    · rw [h]; linarith
  refine ⟨v / (a - (a - 1) * v), ⟨div_nonneg hv.1 hd.le, ?_⟩, ?_⟩
  · rw [div_le_one hd]
    nlinarith [hv.1, hv.2]
  · unfold clk
    have hd0 := hd.ne'
    have ha0 := ha.ne'
    have e1 : 1 + (a - 1) * (v / (a - (a - 1) * v)) = a / (a - (a - 1) * v) := by
      rw [eq_div_iff hd0, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd0]
      ring
    rw [e1]
    field_simp
    have h2 : a - v * (a - 1) ≠ 0 := by rw [mul_comm]; exact hd0
    rw [mul_div_assoc, div_self h2, mul_one]

omit ha in
theorem clk_zero : clk a 0 = 0 := by simp [clk]

theorem clk_one : clk a 1 = 1 := by
  unfold clk
  rw [show 1 + (a - 1) * 1 = a by ring, mul_one, div_self ha.ne']

theorem log_clk {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    Real.log (clk a u / (1 - clk a u)) = Real.log (u / (1 - u)) + Real.log a := by
  have hd : 0 < 1 + (a - 1) * u := clk_den_pos ha ⟨h0.le, h1.le⟩
  have heq : clk a u / (1 - clk a u) = a * (u / (1 - u)) := by
    unfold clk
    have e1 : 1 - a * u / (1 + (a - 1) * u) = (1 - u) / (1 + (a - 1) * u) := by
      rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
      ring
    rw [e1, div_div_div_cancel_right₀ hd.ne', mul_div_assoc]
  rw [heq, Real.log_mul ha.ne' (div_pos h0 (by linarith)).ne', add_comm]

end Clock

/-- The clock change as an order isomorphism of `[0,1]`. -/
def clkIso {a : ℝ} (ha : 0 < a) : unitInterval ≃o unitInterval :=
  StrictMono.orderIsoOfSurjective (fun u => ⟨clk a u, clk_mem ha u.2⟩)
    (show StrictMono (fun u : unitInterval => (⟨clk a u, clk_mem ha u.2⟩ : unitInterval)) from
      fun u v h => clk_strictMonoOn ha u.2 v.2 h)
    (fun v => by
      obtain ⟨u, hu, huv⟩ := clk_surj ha v.2
      exact ⟨⟨u, hu⟩, Subtype.ext huv⟩)

theorem clkIso_apply {a : ℝ} (ha : 0 < a) (u : unitInterval) :
    (clkIso ha u : ℝ) = clk a u := by
  unfold clkIso
  exact congrArg Subtype.val (congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) u)

theorem pathFun_viewedAt (e : PlaneRay) (t₀ : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    pathFun (e.viewedAt t₀) u =
      dilation (Real.exp (-t₀)) (pathFun e (clk (Real.exp t₀) u)) := by
  have ha := Real.exp_pos t₀
  rcases hu.1.lt_or_eq with h0 | h0
  · rcases hu.2.lt_or_eq with h1 | h1
    · have hc := clk_mem ha hu
      have hc0 : 0 < clk (Real.exp t₀) u := by
        unfold clk
        exact div_pos (mul_pos ha h0) (clk_den_pos ha hu)
      have hc1 : clk (Real.exp t₀) u < 1 := by
        have := clk_strictMonoOn ha hu ⟨zero_le_one, le_rfl⟩ h1
        rwa [clk_one ha] at this
      unfold pathFun
      simp only [not_le.2 h0, h1, not_le.2 hc0, hc1, ↓reduceIte, log_clk ha h0 h1, Real.log_exp]
      rfl
    · subst h1
      rw [clk_one ha]
      unfold pathFun
      simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte]
      rfl
  · subst h0
    rw [clk_zero]
    unfold pathFun
    simp only [le_refl, ↓reduceIte]
    show pt 0 = pt (_ * 0)
    rw [mul_zero]

/-- **The path of the rescaled ray is the rescaled path.** -/
theorem viewedAt_path {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (t₀ : ℝ) :
    (e.viewedAt t₀).path = e.path.map (dilation (Real.exp (-t₀))) := by
  have ha := Real.exp_pos t₀
  set P := rawPath hg ht with hP
  have hdc : ContinuousOn (dilation (Real.exp (-t₀))) univ := by
    rw [← coe_dilHomeo]
    exact (dilHomeo t₀).continuous.continuousOn
  rw [path_eq_ofRaw hg ht, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hdc]
  set Q := N17_2Chart.comp (dilation (Real.exp (-t₀))) P hdc fun _ => mem_univ _ with hQ
  let Q' : RawCurve := ⟨fun u => Q (clkIso ha u), Q.continuous.comp (clkIso ha).continuous⟩
  have h1 : (e.viewedAt t₀).path = Curve.ofRaw Q' := by
    refine N17_2Chart.ofFun_eq fun u => ?_
    show Q' u = pathFun (e.viewedAt t₀) u
    rw [pathFun_viewedAt e t₀ u.2, ← clkIso_apply ha]
    rfl
  rw [h1]
  refine Quot.sound (le_antisymm ?_ (IGBlueprint.Lib.matchCost_nonneg' _ _))
  refine IGBlueprint.Lib.matchCost_le Q' Q (clkIso ha) 0 fun u => ?_
  show sdist (Q (clkIso ha u)) (Q (clkIso ha u)) ≤ 0
  rw [IGBlueprint.Lib.CurveBorel.sdist_self]

/-! ### The gap at a cut is the gap at cut `0` of the rescaled ray -/

theorem seed_viewedAt {e : PlaneRay} (hg : e.generated) (t₀ s : ℝ) :
    seed (e.viewedAt t₀) s = seed e (s + t₀) := by
  unfold seed
  congr 1
  funext z
  rw [inv_viewedAt t₀ hg, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · intro h
    have h' : dilHomeo t₀ (e.inv (s + t₀) (pt z)) = dilHomeo t₀ (pt 0) := by
      rw [coe_dilHomeo, h]
      exact (congrArg pt (mul_zero _)).symm
    exact (dilHomeo t₀).injective h'
  · intro h
    rw [h]
    exact congrArg pt (mul_zero _)

theorem gap_viewedAt {e : PlaneRay} (hg : e.generated) (u : ℝ) :
    ‖cis ((e.viewedAt u).w 0) - seed (e.viewedAt u) 0‖ = ‖cis (e.w u) - seed e u‖ := by
  rw [w_viewedAt, seed_viewedAt hg, zero_add]

theorem transient_viewedAt {e : PlaneRay} (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (t₀ : ℝ) : Tendsto (e.viewedAt t₀).η atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded] at ht ⊢
  have h1 : Tendsto (fun s : ℝ => ‖e.η (s + t₀)‖) atTop atTop :=
    ht.comp (tendsto_atTop_add_const_right _ t₀ tendsto_id)
  have h2 := h1.const_mul_atTop (Real.exp_pos (-t₀))
  refine h2.congr fun s => ?_
  show Real.exp (-t₀) * ‖e.η (s + t₀)‖ = ‖((Real.exp (-t₀) : ℝ) : ℂ) * e.η (s + t₀)‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **(G) at every cut from (G) at cut `0`.** -/
theorem gap_uniform_of_zero (B : Set Curve) (hsB : B ⊆ {c | c.Simple})
    (h0 : ∃ c > (0 : ℝ), ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple → e.path ∈ B →
      c ≤ ‖cis (e.w 0) - seed e 0‖) :
    ∃ c > (0 : ℝ), ∀ u : ℝ, ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp (-u))) ∈ B → c ≤ ‖cis (e.w u) - seed e u‖ := by
  obtain ⟨c, hc, h⟩ := h0
  refine ⟨c, hc, fun u e hg ht _ hB => ?_⟩
  have hpath := viewedAt_path hg ht u
  rw [← hpath] at hB
  rw [← gap_viewedAt hg u]
  exact h (e.viewedAt u) (viewedAt_generated u hg) (transient_viewedAt ht u) (hsB hB) hB

/-! ### Compact families of curves are sequentially compact -/

section Compact

attribute [-instance] IGBlueprint.curveTopology

/-- `curveTopology` is the topology of the metric `fd` (`CurveBorel`). -/
theorem curveTopology_eq : IGBlueprint.curveTopology = (inferInstance : TopologicalSpace Curve) := by
  have hb : TopologicalSpace.IsTopologicalBasis
      {A : Set Curve | ∃ (c : Curve) (r : ℝ), A = {b | c.fd b < r}} := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨c, r, rfl⟩
      rw [IGBlueprint.Lib.CurveBorel.ball_eq]
      exact Metric.isOpen_ball
    · intro a u hau hu
      obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu a hau
      refine ⟨{b | a.fd b < ε}, ⟨a, ε, rfl⟩, ?_, ?_⟩
      · show a.fd a < ε
        rw [← IGBlueprint.Lib.CurveBorel.dist_eq_fd, dist_self]
        exact hε
      · rw [IGBlueprint.Lib.CurveBorel.ball_eq]
        exact hεu
  exact hb.eq_generateFrom.symm

/-- **A compact family of curves is sequentially compact for `fd`.** -/
theorem exists_subseq {B : Set Curve} (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    {c : ℕ → Curve} (hc : ∀ n, c n ∈ B) :
    ∃ A ∈ B, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (c (φ n)).fd A) atTop (𝓝 0) := by
  rw [curveTopology_eq] at hB
  obtain ⟨A, hA, φ, hφ, hlim⟩ := hB.tendsto_subseq hc
  refine ⟨A, hA, φ, hφ, ?_⟩
  have := (tendsto_iff_dist_tendsto_zero.1 hlim)
  simpa only [Function.comp_apply, IGBlueprint.Lib.CurveBorel.dist_eq_fd] using this

end Compact

/-! ### Node 74.1 from (G) at cut `0` and (Dv) -/

/-- **74.1 from (G) at cut `0` and (Dv).** With `N74_1.n74_1_of` and `gap_uniform_of_zero`. -/
theorem n74_1_of_zero (B : Set Curve) (hs : B ⊆ properCurves ∩ {c | c.Simple})
    (hG : ∃ c > (0 : ℝ), ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple → e.path ∈ B →
      c ≤ ‖cis (e.w 0) - seed e 0‖)
    (hD : ∃ C > (1 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp n)) ∈ B →
      e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
      ∃ R : ℝ, N74_1.slitCrossRatio e n R ∧
        ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j n ∘ e.inv (-(n : ℝ))))
            (pt ⁻¹' (e.inv (-(n : ℝ)) ⁻¹' e.domain n) ∩ D) ∧
          AnalyticAt ℂ φ (seed e (-(n : ℝ))) ∧
          C⁻¹*‖deriv φ (seed e (-(n : ℝ)))‖ ≤ R ∧
          R ≤ C*‖deriv φ (seed e (-(n : ℝ)))‖) :
    ∃ C > (1 : ℝ), ∃ N : ℕ, ∀ n : ℕ, ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp n)) ∈ B →
      e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
      let s : ℝ := -(n : ℝ)
      let t : ℝ := n
      (∀ u ∈ ({s,t} : Set ℝ), C⁻¹ ≤ ‖cis (e.w u)-seed e u‖) ∧
      (N ≤ n → ∃ R : ℝ, N74_1.slitCrossRatio e n R ∧
        ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j t ∘ e.inv s)) (pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D) ∧
          AnalyticAt ℂ φ (seed e s) ∧
          C⁻¹*‖deriv φ (seed e s)‖ ≤ R ∧ R ≤ C*‖deriv φ (seed e s)‖) :=
  N74_1.n74_1_of B (gap_uniform_of_zero B (fun _ hc => (hs hc).2) hG) hD

end IGBlueprint.Lib.N74_1Scale
