import IGBlueprint.Lib.N29_7FinIndex
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N20_1

/-! A lens stays in the exterior of the trace as long as part of its walls is not drawn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N23_1 RadSew
  IGBlueprint.Lib.N23_1Fin

variable {e : PlaneRay} {s : ℝ} {F : ℂ → ℂ} {τ σ : ℝ → ℝ} {T : ℂ → ℂ → ℝ}

/-- The exterior shrinks strictly. -/
theorem domain_ne (hg : e.generated) {u t : ℝ} (hut : u < t) : e.domain u ≠ e.domain t := by
  intro he
  set c : ℝ≥0 := (t - u).toNNReal with hc
  have hc0 : (0 : ℝ) < c := by rw [hc, Real.coe_toNNReal _ (by linarith)]; linarith
  have hct : u + (c : ℝ) = t := by rw [hc, Real.coe_toNNReal _ (by linarith)]; ring
  have hWc : ContinuousOn (fun r : ℝ => (e.inward u).W r.toNNReal) (Icc 0 (c : ℝ)) :=
    RadSew.contW (inward_allGen hg u).cont c
  set f : ℂ → ℂ := radialInv (e.inward u).W c with hf
  have hstep : ∀ z ∈ D, e.inv t (pt z) = e.inv u (pt (f z)) := fun z hz => by
    have := (step_at hg u c).2.2 z (subset_closure hz)
    rwa [hct] at this
  have hbu := (ext_inv hg u).1.2.2.1
  have hbt := (ext_inv hg t).1.2.2.1
  have hfD : MapsTo f D D := fun z hz => RadSew.radialInv_mem_D (inward_allGen hg u).cont hz
  have hsurj : ∀ q ∈ D, ∃ z ∈ D, f z = q := by
    intro q hq
    have h1 : e.inv u (pt q) ∈ e.domain t := he ▸ hbu.mapsTo (mem_image_of_mem pt hq)
    obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := hbt.surjOn h1
    rw [hstep z hz] at h2
    exact ⟨z, hz, OnePoint.coe_injective (hbu.injOn (mem_image_of_mem pt (hfD hz)) (mem_image_of_mem pt hq) h2)⟩
  have hfd : DifferentiableOn ℂ f D := radialInv_differentiableOn hWc
  have hfi : InjOn f D := RadGen.injOn_radialInv hWc
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hf0 : f 0 = 0 := radialInv_zero hWc
  set h := Function.invFunOn f D with hh
  have hhD : ∀ q ∈ D, h q ∈ D := fun q hq => Function.invFunOn_mem (hsurj q hq)
  have hhd : DifferentiableOn ℂ h D := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := hsurj q hq
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hfd hfi hz).differentiableAt.differentiableWithinAt
  have hh0 : h 0 = 0 := hfi (hhD 0 h0D) h0D (by rw [Function.invFunOn_eq (hsurj 0 h0D), hf0])
  have h1 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hfd hfi h0D
  rw [hf0] at h1
  have h1 : HasDerivAt h (deriv f 0)⁻¹ 0 := h1
  have h2 := Complex.norm_deriv_le_one_of_mapsTo_ball (f := h) (c := 0) (R := 1) hhd
    (fun q hq => by rw [hh0]; exact ball_subset_closedBall (hhD q hq)) one_pos
  rw [h1.deriv, N20_1.deriv_radialInv_zero hWc, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_neg, neg_neg] at h2
  have := Real.add_one_le_exp (c : ℝ)
  linarith

theorem trace_mono (e : PlaneRay) {u t : ℝ} (h : u ≤ t) : e.trace u ⊆ e.trace t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 h))

theorem domain_anti (e : PlaneRay) {u t : ℝ} (h : u ≤ t) : e.domain t ⊆ e.domain u :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (trace_mono e h)))

/-- A stretch of the ray is never contained in its past. -/
theorem exists_new (hg : e.generated) {t₁ t₂ : ℝ} (h1 : s ≤ t₁) (h2 : t₁ < t₂) :
    ∃ t ∈ Icc t₁ t₂, e.η t ∉ e.trace s := by
  by_contra hc
  push Not at hc
  refine domain_ne hg h2 ?_
  have : e.trace t₁ = e.trace t₂ := by
    refine (trace_mono e h2.le).antisymm ?_
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · exact mem_insert _ _
    · rcases le_or_gt t t₁ with h | h
      · exact mem_insert_of_mem _ ⟨t, h, rfl⟩
      · exact trace_mono e h1 (hc t ⟨h.le, ht⟩)
  unfold PlaneRay.domain
  rw [this]

/-- A later point is on the boundary of the exterior, or inside it. -/
theorem later_closure (hg : e.generated) {t : ℝ} (h : s ≤ t) : pt (e.η t) ∈ closure (e.domain s) := by
  have h1 := (step_at hg s (t - s).toNNReal).2.1
  rw [Real.coe_toNNReal _ (sub_nonneg.2 h), add_sub_cancel] at h1
  rw [← h1]
  refine ArcNonconstancy.mapsTo_closure (ext_inv hg s) (ArcNonconstancy.image_closedBall_subset (mem_image_of_mem pt ?_))
  have := tip_closure hg s (t - s).toNNReal
  rwa [D, closure_ball _ one_ne_zero] at this

/-- The image of the half plane lies in the exterior at time `s`. -/
def Adm (e : PlaneRay) (F : ℂ → ℂ) (s : ℝ) : Prop := ∀ z ∈ H, pt (cexp (F z)) ∈ e.domain s

theorem Adm.anti {t : ℝ} (h : Adm e F t) (hst : s ≤ t) : Adm e F s := fun z hz => domain_anti e hst (h z hz)

section
variable (hd : ContinuousOn F H) (hslit : ∀ z ∈ H, ∀ t, cexp (F z) ≠ e.η t)
include hd hslit

/-- All of the image lies in one component. -/
theorem adm_of_one {z₀ : ℂ} (hz₀ : z₀ ∈ H) (h : pt (cexp (F z₀)) ∈ e.domain s) : Adm e F s := by
  have hpre : IsPreconnected ((fun z => pt (cexp (F z))) '' H) := convex_H.isPreconnected.image _
    (OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn hd))
  have hsub : (fun z => pt (cexp (F z))) '' H ⊆ (pt '' e.trace s)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have he : w = cexp (F z) := OnePoint.coe_injective he
    rcases hw with rfl | ⟨t, -, rfl⟩
    · exact Complex.exp_ne_zero _ he.symm
    · exact hslit z hz t he.symm
  intro z hz
  have h1 := hpre.subset_connectedComponentIn (mem_image_of_mem _ hz₀) hsub
  have h2 : connectedComponentIn (pt '' e.trace s)ᶜ (pt (cexp (F z₀))) = e.domain s := (connectedComponentIn_eq h).symm
  rw [← h2]
  exact h1 (mem_image_of_mem _ hz)

end

/-- **A lens with an undrawn wall point is not swallowed.** -/
theorem Cellmap.adm (C : Cellmap e F τ σ T) (hslit : ∀ z ∈ H, ∀ t, cexp (F z) ≠ e.η t)
    (hw : (∃ x > 0, s < τ x) ∨ ∃ x < 0, s < σ x) : Adm e F s := by
  have hg := C.fine.gen
  -- an interval of late times on a wall
  obtain ⟨t₁, t₂, ht, hst, hI⟩ : ∃ t₁ t₂, t₁ < t₂ ∧ s < t₁ ∧ ∀ t ∈ Icc t₁ t₂, ∃ x : ℝ, x ≠ 0 ∧ cexp (F x) = e.η t := by
    rcases hw with ⟨x, hx, hs⟩ | ⟨x, hx, hs⟩
    · refine ⟨τ x, τ (x + 1), C.wall.rm hx (show (0 : ℝ) < x + 1 by linarith) (by linarith), hs, fun t ht => ?_⟩
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (show x ≤ x + 1 by linarith)
        (C.wall.rc.mono fun u hu => (show (0 : ℝ) < u from lt_of_lt_of_le hx hu.1)) ht
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      exact ⟨u, hu0.ne', by rw [C.wall.right u hu0, C.fine.exp]⟩
    · refine ⟨σ x, σ (x - 1), C.wall.la (show x - 1 < (0 : ℝ) by linarith) hx (by linarith), hs, fun t ht => ?_⟩
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' (show x - 1 ≤ x by linarith)
        (C.wall.lc.mono fun u hu => (show u < (0 : ℝ) from lt_of_le_of_lt hu.2 hx)) ht
      have hu0 : u < 0 := lt_of_le_of_lt hu.2 hx
      exact ⟨u, hu0.ne, by rw [C.wall.left u hu0, Function.comp_apply, exp_deck', C.fine.exp]⟩
  obtain ⟨t, htI, htn⟩ := exists_new hg hst.le ht
  obtain ⟨x, hx0, hx⟩ := hI t htI
  have hO : IsOpen (pt '' e.trace s)ᶜ := (isClosed_pt_trace hg s).isOpen_compl
  have hmem : pt (e.η t) ∈ (pt '' e.trace s)ᶜ := by
    rintro ⟨w, hw, he⟩
    exact htn (OnePoint.coe_injective he ▸ hw)
  set V := connectedComponentIn (pt '' e.trace s)ᶜ (pt (e.η t)) with hV
  have hVo : IsOpen V := hO.connectedComponentIn
  have hVn : V ∈ 𝓝 (pt (e.η t)) := hVo.mem_nhds (mem_connectedComponentIn hmem)
  obtain ⟨y, hyV, hyd⟩ := mem_closure_iff_nhds.1 (later_closure hg (hst.le.trans htI.1)) V hVn
  have hVd : V = e.domain s := (connectedComponentIn_eq hyV).trans (connectedComponentIn_eq hyd).symm
  have hlim : Tendsto (fun z => pt (cexp (F z))) (𝓝[H] (x : ℂ)) (𝓝 (pt (e.η t))) := by
    rw [← hx]
    refine ((OnePoint.continuous_coe.comp Complex.continuous_exp).tendsto _).comp ?_
    exact (C.cont x ⟨ofReal_clH x, by simpa using hx0⟩).mono_left (nhdsWithin_mono _ H_sub)
  have : (𝓝[H] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
  obtain ⟨z, hz1, hz2⟩ := ((hlim.eventually hVn).and self_mem_nhdsWithin).exists
  exact adm_of_one C.diff.continuousOn hslit hz2 (hVd ▸ hz1)

/-- Before the loss of one point, the whole lens is outside. -/
theorem Cellmap.adm_of_lt (C : Cellmap e F τ σ T) (hslit : ∀ z ∈ H, ∀ t, cexp (F z) ≠ e.η t) {z : ℂ} (hz : z ∈ H)
    (h : cexp (F z) ∈ e.exterior s) : Adm e F s := adm_of_one C.diff.continuousOn hslit hz h

end IGBlueprint.Lib.N29_7Fin
