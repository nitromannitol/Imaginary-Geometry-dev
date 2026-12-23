import IGBlueprint.Lib.N56_2FinWal

/-!
# Node 56.4: a disk map near one access of a wall

Let `f` be a disk map onto a component `U` of the complement of `P`, and let `R` be a line whose points near `u` are over `P` while the points on the
side `S` near `u` are over the complement of `P`. If the circle point `z` over `exp u` is approached from `S`, then near `z` the logarithm `lgm u ∘ f` is a
chart of the side `S` (`Nbh.exists_chart`): it sends the disk to `S` and the circle to `R`, it is injective, it covers the side near each
circle point, and the accesses from `S` are unique.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N56_2Fin (log_back back_cont inv_cont inv_mem accessStep disc_of)

/-- A flat neighborhood of `u`. -/
structure Nbh (u : ℂ) (R S : Set ℂ) (P : Region) (F : ℂ ≃ₜ ℂ) (ε : ℝ) : Prop where
  pos : 0 < ε
  zero : F u = 0
  real : ∀ v, v ∈ R ↔ (F v).im = 0
  side : ∀ v, v ∈ S ↔ F v ∈ H
  near : ∀ v, F v ∈ ball (0:ℂ) ε → v ∈ ball u 1 ∧ (v ∈ R → pt (Complex.exp v) ∈ P) ∧ (v ∈ S → pt (Complex.exp v) ∉ P)

/-- The logarithm near `u`. -/
def lgm (u : ℂ) (y : Sph) : ℂ := u + Complex.log (value y * Complex.exp (-u))

/-- The side near `u`, on the sphere. -/
def Gs (S : Set ℂ) (F : ℂ ≃ₜ ℂ) (ε : ℝ) : Region := (pt ∘ Complex.exp) '' {v | v ∈ S ∧ F v ∈ Metric.ball (0:ℂ) ε}

/-- The points of the closed disk over the side. -/
def Ap (f : SphereMap) (S : Set ℂ) (F : ℂ ≃ₜ ℂ) (ε : ℝ) : Set ℂ := {ζ ∈ closure D | f (pt ζ) ∈ Gs S F ε}

/-- The chart. -/
structure Crt (f : SphereMap) (u z : ℂ) (R S : Set ℂ) (F : ℂ ≃ₜ ℂ) (ε δ : ℝ) : Prop where
  pos : 0 < δ
  val : ∀ ζ ∈ closure D ∩ ball z δ, f (pt ζ) = pt (Complex.exp (lgm u (f (pt ζ)))) ∧ F (lgm u (f (pt ζ))) ∈ ball (0:ℂ) ε
  cont : ContinuousOn (fun ζ => lgm u (f (pt ζ))) (closure D ∩ ball z δ)
  inn : ∀ ζ ∈ D ∩ ball z δ, lgm u (f (pt ζ)) ∈ S
  out : ∀ ζ ∈ circle ∩ ball z δ, lgm u (f (pt ζ)) ∈ R
  acl : ∀ ζ ∈ circle ∩ ball z δ, ζ ∈ closure (Ap f S F ε)
  uniq : ∀ ζ ∈ circle ∩ ball z δ, ∀ ζ' ∈ circle, f (pt ζ') = f (pt ζ) → ζ' ∈ closure (Ap f S F ε) → ζ' = ζ
  cov : ∀ ζ ∈ circle ∩ ball z δ, ∀ η > 0, ∃ ε' > 0, ball (lgm u (f (pt ζ))) ε' ∩ S ⊆ (fun ζ => lgm u (f (pt ζ))) '' (D ∩ ball ζ η)

variable {u z : ℂ} {R S : Set ℂ} {P U : Region} {F : ℂ ≃ₜ ℂ} {ε : ℝ} {f : SphereMap}

theorem lgm_exp {v : ℂ} (hv : v ∈ ball u 1) : lgm u (pt (Complex.exp v)) = v := log_back hv

theorem lgm_cont {v : ℂ} (hv : v ∈ ball u 1) : ContinuousAt (lgm u) (pt (Complex.exp v)) := by
  have h1 : value (pt (Complex.exp v)) * Complex.exp (-u) = Complex.exp (v - u) := by
    show Complex.exp v * _ = _; rw [← Complex.exp_add, sub_eq_add_neg]
  refine continuousAt_const.add (ContinuousAt.clog ((WindSwap.continuousAt_value (OnePoint.coe_ne_infty _)).mul continuousAt_const) ?_)
  rw [h1]
  have h2 : |(v - u).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact hv)
  rw [abs_lt] at h2
  have hπ := Real.pi_gt_three
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rw [Complex.arg_exp, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
  linarith

namespace Nbh
variable (B : Nbh u R S P F ε)
include B

/-- A chart of the side at a point of the line. -/
theorem half {p : ℂ} (hp : p ∈ R) (hpe : F p ∈ ball (0:ℂ) ε) (hf : Extended f disc U) (hGU : Gs S F ε ⊆ U) (hx : pt (Complex.exp p) ∉ U) :
    ∃ v ∈ circle, f (pt v) = pt (Complex.exp p) ∧ (∀ ζ' ∈ circle, f (pt ζ') = pt (Complex.exp p) → ζ' ∈ closure (Ap f S F ε) → ζ' = v) ∧
      ∀ η > 0, ∃ ε' > 0, ∀ y ∈ ball p ε' ∩ S, ∃ ζ ∈ D ∩ ball v η, f (pt ζ) = pt (Complex.exp y) := by
  obtain ⟨r, hr, hrε⟩ := Metric.mem_nhds_iff.1 (isOpen_ball.mem_nhds hpe)
  have him : (F p).im = 0 := (B.real p).1 hp
  set φ : ℂ → Sph := fun y => pt (Complex.exp (F.symm (y + F p))) with hφ
  have φc : Continuous φ := OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (F.symm.continuous.comp (continuous_id.add continuous_const)))
  have φ0 : φ 0 = pt (Complex.exp p) := by simp [hφ]
  have φG : ∀ y ∈ H ∩ ball (0:ℂ) r, φ y ∈ Gs S F ε := fun y hy => by
    refine ⟨F.symm (y + F p), ⟨(B.side _).2 ?_, ?_⟩, rfl⟩
    · rw [F.apply_symm_apply]; show 0 < (y + F p).im; rw [Complex.add_im, him, add_zero]; exact hy.1
    · rw [F.apply_symm_apply]; exact hrε (by rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hy.2)
  have φx : Tendsto φ (𝓝[H] 0) (𝓝 (pt (Complex.exp p))) := by rw [← φ0]; exact (φc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨_, ⟨v, hv, rfl⟩, fv, hlim⟩ := accessStep f U _ φ r hr hf φc.continuousOn (fun y hy => hGU (φG y hy)) φx hx
  have hpb := (B.near p hpe).1
  refine ⟨v, hv, fv, fun ζ' hζ hfζ hcl => ?_, fun η hη => ?_⟩
  · have hne : (𝓝[Ap f S F ε] ζ').NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hcD : closure D = closedBall 0 1 := N74_1Full.closure_D
    have hζ' : ζ' ∈ closure D := by rw [hcD]; exact sphere_subset_closedBall hζ
    have h1 : Tendsto (fun ζ => f (pt ζ)) (𝓝[Ap f S F ε] ζ') (𝓝 (pt (Complex.exp p))) := by
      rw [← hfζ]
      refine (hf.2 (pt ζ') (N45_1Fin.pt_mem_cl hζ')).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto ζ').mono_left nhdsWithin_le_nhds, ?_⟩)
      exact eventually_mem_nhdsWithin.mono fun ζ hζ => N45_1Fin.pt_mem_cl hζ.1
    have h2 : Tendsto (fun ζ => F (lgm u (f (pt ζ))) - F p) (𝓝[Ap f S F ε] ζ') (𝓝[H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 := (F.continuous.continuousAt.comp (lgm_cont hpb)).tendsto.comp h1
        rw [Function.comp_apply, lgm_exp hpb] at h3
        have := h3.sub_const (F p)
        rwa [sub_self] at this
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ
        obtain ⟨y, ⟨hy, hye⟩, e⟩ := hζ.2
        rw [← e]
        show 0 < (F (lgm u (pt (Complex.exp y))) - F p).im
        rw [lgm_exp (B.near y hye).1, Complex.sub_im, him, sub_zero]; exact (B.side y).1 hy
    have h3 : Tendsto (fun ζ => pt ζ) (𝓝[Ap f S F ε] ζ') (𝓝 (pt v)) := by
      refine (hlim.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      obtain ⟨y, ⟨hy, hye⟩, e⟩ := id hζ.2
      have h4 : φ (F (lgm u (f (pt ζ))) - F p) = f (pt ζ) := by
        rw [← e]
        show pt (Complex.exp (F.symm (F (lgm u (pt (Complex.exp y))) - F p + F p))) = _
        rw [lgm_exp (B.near y hye).1, sub_add_cancel, F.symm_apply_apply]; rfl
      have h5 := hGU hζ.2
      show InverseOn f disc (φ _) = _
      rw [h4]
      have h6 := inv_mem hf h5
      exact hf.1.2.2.1.injOn h6.1 (disc_of hf (N45_1Fin.pt_mem_cl hζ.1) h5) h6.2
    exact OnePoint.coe_injective (tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto ζ').mono_left nhdsWithin_le_nhds) h3)
  · have h1 : ∀ᶠ y in 𝓝[H] (0:ℂ), InverseOn f disc (φ y) ∈ pt '' ball v η ∧ y ∈ ball (0:ℂ) r :=
      (hlim.eventually_mem ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨v, mem_ball_self hη, rfl⟩)).and
        (nhdsWithin_le_nhds (ball_mem_nhds _ hr))
    rw [eventually_nhdsWithin_iff] at h1
    have h2 : Tendsto (fun y => F y - F p) (𝓝 p) (𝓝 0) := by
      have := (F.continuous.tendsto p).sub_const (F p); rwa [sub_self] at this
    obtain ⟨ε', hε', h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually h1)
    refine ⟨ε', hε', fun y hy => ?_⟩
    have h4 : F y - F p ∈ H := by
      show 0 < (F y - F p).im
      rw [Complex.sub_im, him, sub_zero]; exact (B.side y).1 hy.2
    obtain ⟨⟨ζ, hζ, e⟩, h5⟩ := h3 hy.1 h4
    have h6 : φ (F y - F p) = pt (Complex.exp y) := by simp [hφ]
    have h7 := inv_mem hf (hGU (φG _ ⟨h4, h5⟩))
    rw [← e, h6] at h7
    obtain ⟨ζ₁, h8, h9⟩ := h7.1
    exact ⟨ζ, ⟨OnePoint.coe_injective h9 ▸ h8, hζ⟩, h7.2⟩

/-- **The chart at an access from the side.** -/
theorem exists_chart (hf : Extended f disc U) (hUP : Disjoint U P) (hfr : ∀ ζ ∈ circle, f (pt ζ) ∈ P)
    (hcomp : ∀ G : Region, IsPreconnected G → G ⊆ Pᶜ → (G ∩ U).Nonempty → G ⊆ U)
    (hz : z ∈ circle) (hfz : f (pt z) = pt (Complex.exp u)) (hcl : z ∈ closure (Ap f S F ε)) : ∃ δ, Crt f u z R S F ε δ := by
  have hcD : closure D = closedBall 0 1 := N74_1Full.closure_D
  have hsub : circle ⊆ closure D := by rw [hcD]; exact sphere_subset_closedBall
  have hdc : ∀ ζ ∈ closure D, ζ ∉ circle → ζ ∈ D := fun ζ h h' => by
    rw [hcD, mem_closedBall_zero_iff] at h
    exact mem_ball_zero_iff.2 (lt_of_le_of_ne h fun e => h' (mem_sphere_zero_iff_norm.2 e))
  have hApD : ∀ ζ ∈ Ap f S F ε, ζ ∈ D := fun ζ hζ => hdc ζ hζ.1 fun h => by
    obtain ⟨y, ⟨hy, hye⟩, e⟩ := hζ.2
    exact (B.near y hye).2.2 hy (by have := hfr ζ h; rw [← e] at this; exact this)
  have hDU : ∀ ζ ∈ D, f (pt ζ) ∈ U := fun ζ hζ => hf.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
  have hGc : IsPreconnected (Gs S F ε) := by
    have e : Gs S F ε = (fun y => pt (Complex.exp (F.symm y))) '' (H ∩ ball (0:ℂ) ε) := by
      ext y
      constructor
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨F v, ⟨(B.side v).1 h1, h2⟩, by simp⟩
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
        exact ⟨F.symm v, ⟨(B.side _).2 (by rwa [F.apply_symm_apply]), by rwa [F.apply_symm_apply]⟩, rfl⟩
    rw [e]
    exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _
      (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp F.symm.continuous)).continuousOn
  have hGU : Gs S F ε ⊆ U := by
    obtain ⟨ζ, hζ⟩ := closure_nonempty_iff.1 ⟨z, hcl⟩
    refine hcomp _ hGc ?_ ⟨_, hζ.2, hDU ζ (hApD ζ hζ)⟩
    rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
    exact (B.near v h2).2.2 h1
  -- the size of the chart
  have hNo : IsOpen ((pt ∘ Complex.exp) '' (F ⁻¹' ball (0:ℂ) ε)) := by
    rw [image_comp]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ (isOpen_ball.preimage F.continuous))
  have hc : ContinuousOn (fun ζ => f (pt ζ)) (closure D) :=
    hf.2.comp OnePoint.continuous_coe.continuousOn fun _ => N45_1Fin.pt_mem_cl
  have hev := (hc z (hsub hz)).eventually_mem (hNo.mem_nhds (by
    beta_reduce; rw [hfz]; exact ⟨u, by rw [mem_preimage, B.zero]; exact mem_ball_self B.pos, rfl⟩))
  obtain ⟨δ, hδ, hN⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hval : ∀ ζ ∈ closure D ∩ ball z δ, f (pt ζ) = pt (Complex.exp (lgm u (f (pt ζ)))) ∧ F (lgm u (f (pt ζ))) ∈ ball (0:ℂ) ε := fun ζ hζ => by
    obtain ⟨v, hv, e⟩ := hN hζ.2 hζ.1
    have e : pt (Complex.exp v) = f (pt ζ) := e
    rw [← e, lgm_exp (B.near v hv).1]; exact ⟨rfl, hv⟩
  have hcont : ContinuousOn (fun ζ => lgm u (f (pt ζ))) (closure D ∩ ball z δ) := fun ζ hζ => by
    have h1 := hval ζ hζ
    have h2 := lgm_cont (B.near _ h1.2).1
    rw [← h1.1] at h2
    exact ContinuousAt.comp_continuousWithinAt (f := fun ζ => f (pt ζ)) h2 ((hc ζ hζ.1).mono inter_subset_left)
  have himc : ContinuousOn (fun ζ => (F (lgm u (f (pt ζ)))).im) (closure D ∩ ball z δ) :=
    Complex.continuous_im.comp_continuousOn (F.continuous.comp_continuousOn hcont)
  have hDs : D ∩ ball z δ ⊆ closure D ∩ ball z δ := inter_subset_inter_left _ subset_closure
  have hpos : ∀ ζ ∈ D ∩ ball z δ, 0 < (F (lgm u (f (pt ζ)))).im := by
    obtain ⟨ζ₁, h1, h2⟩ := Metric.mem_closure_iff.1 hcl δ hδ
    have h1' : ζ₁ ∈ D ∩ ball z δ := ⟨hApD _ h1, by rw [mem_ball, dist_comm]; exact h2⟩
    have h3 : 0 < (F (lgm u (f (pt ζ₁)))).im := by
      obtain ⟨y, ⟨hy, hye⟩, e⟩ := h1.2
      rw [← e]
      show 0 < (F (lgm u (pt (Complex.exp y)))).im
      rw [lgm_exp (B.near y hye).1]; exact (B.side y).1 hy
    intro ζ hζ
    by_contra hn
    have hpre : IsPreconnected (D ∩ ball z δ) := ((convex_ball (0:ℂ) 1).inter (convex_ball z δ)).isPreconnected
    obtain ⟨ζ₂, h4, h5⟩ := hpre.intermediate_value hζ h1' (himc.mono hDs) ⟨not_lt.1 hn, h3.le⟩
    have h6 := hval ζ₂ (hDs h4)
    have h7 := (B.near _ h6.2).2.1 ((B.real _).2 h5)
    rw [← h6.1] at h7
    exact Set.disjoint_left.1 hUP (hDU ζ₂ h4.1) h7
  have hinn : ∀ ζ ∈ D ∩ ball z δ, lgm u (f (pt ζ)) ∈ S := fun ζ hζ => (B.side _).2 (hpos ζ hζ)
  have hclo : ∀ ζ ∈ circle ∩ ball z δ, ζ ∈ closure (D ∩ ball z δ) := fun ζ hζ => by
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hζ.2, hsub hζ.1⟩
  have hout : ∀ ζ ∈ circle ∩ ball z δ, lgm u (f (pt ζ)) ∈ R := fun ζ hζ => by
    have hm : ζ ∈ closure D ∩ ball z δ := ⟨hsub hζ.1, hζ.2⟩
    have h1 := hval ζ hm
    refine (B.real _).2 (le_antisymm (not_lt.1 fun h2 => ?_) ?_)
    · have h3 := (B.near _ h1.2).2.2 ((B.side _).2 h2)
      rw [← h1.1] at h3
      exact h3 (hfr ζ hζ.1)
    · have : (𝓝[D ∩ ball z δ] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hclo ζ hζ)
      exact ge_of_tendsto ((himc ζ hm).mono hDs).tendsto (eventually_mem_nhdsWithin.mono fun y hy => (hpos y hy).le)
  have hAp : ∀ ζ ∈ circle ∩ ball z δ, ζ ∈ closure (Ap f S F ε) := fun ζ hζ => by
    refine closure_mono (fun y hy => ?_) (hclo ζ hζ)
    have h1 := hval y (hDs hy)
    exact ⟨subset_closure hy.1, _, ⟨hinn y hy, h1.2⟩, h1.1.symm⟩
  have hhalf : ∀ ζ ∈ circle ∩ ball z δ, (∀ ζ' ∈ circle, f (pt ζ') = f (pt ζ) → ζ' ∈ closure (Ap f S F ε) → ζ' = ζ) ∧
      ∀ η > 0, ∃ ε' > 0, ∀ y ∈ ball (lgm u (f (pt ζ))) ε' ∩ S, ∃ ζ₁ ∈ D ∩ ball ζ η, f (pt ζ₁) = pt (Complex.exp y) := fun ζ hζ => by
    have h1 := hval ζ ⟨hsub hζ.1, hζ.2⟩
    have hx : pt (Complex.exp (lgm u (f (pt ζ)))) ∉ U := by
      rw [← h1.1]; exact fun h => Set.disjoint_left.1 hUP h (hfr ζ hζ.1)
    obtain ⟨v, hv, -, h2, h3⟩ := B.half (hout ζ hζ) h1.2 hf hGU hx
    have hv' : ζ = v := h2 ζ hζ.1 h1.1 (hAp ζ hζ)
    subst hv'
    exact ⟨fun ζ' h4 h5 h6 => h2 ζ' h4 (h5.trans h1.1) h6, h3⟩
  refine ⟨δ, hδ, hval, hcont, hinn, hout, hAp, fun ζ hζ => (hhalf ζ hζ).1, fun ζ hζ η hη => ?_⟩
  obtain ⟨ε₁, h1, h2⟩ := (hhalf ζ hζ).2 η hη
  have h3 := hval ζ ⟨hsub hζ.1, hζ.2⟩
  obtain ⟨ε₂, h4, h5⟩ := Metric.mem_nhds_iff.1 (F.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h3.2))
  refine ⟨min ε₁ ε₂, lt_min h1 h4, fun y hy => ?_⟩
  obtain ⟨ζ₁, h6, h7⟩ := h2 y ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
  refine ⟨ζ₁, h6, ?_⟩
  show lgm u (f (pt ζ₁)) = y
  rw [h7, lgm_exp (B.near y (h5 (ball_subset_ball (min_le_right _ _) hy.1))).1]

end Nbh

end IGBlueprint.Lib.N56_4Fin
