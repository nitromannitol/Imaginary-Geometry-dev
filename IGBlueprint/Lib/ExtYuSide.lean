import IGBlueprint.Lib.ExtYuScene
import InteractingSLE.Spec.RealContact.TermK2Ends
import InteractingSLE.Spec.Sec7.Aux37SideReflect

/-!
# Boundary comparison for a hull read in a chart (deterministic part)

For the comparison map `S = f_s ∘ F ∘ f_T⁻¹` of a `Scene`: vanishing imaginary part right of the left image of
`0`, a strictly increasing real boundary map `X`, the sign of `X`, and vanishing argument of `S'`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol)
open scoped Real

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE HalfPlaneSep MartChar.RealFlow

/-- A family of boundary limits in `2πℤ` over an interval is constant. -/
theorem limit_const {a : ℂ → ℝ} {J : Set ℝ} (hJ : IsPreconnected J)
    (h : ∀ ξ ∈ J, ∃ n : ℤ, Tendsto a (𝓝[H] (ξ : ℂ)) (𝓝 (2 * π * n))) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ J)
    (h0 : Tendsto a (𝓝[H] (ξ₀ : ℂ)) (𝓝 0)) {ξ : ℝ} (hξ : ξ ∈ J) : Tendsto a (𝓝[H] (ξ : ℂ)) (𝓝 0) := by
  have hne : ∀ x : ℝ, (𝓝[H] (x : ℂ)).NeBot := fun x => FiniteEndpoint.neBot_nhdsWithin_H (by simp)
  set f : ℝ → ℝ := fun x => extendFrom H a (x : ℂ) with hf
  have hval : ∀ x ∈ J, ∀ y, Tendsto a (𝓝[H] (x : ℂ)) (𝓝 y) → f x = y := fun x _ y hy => by
    have := hne x
    have hcl : (x : ℂ) ∈ closure H := mem_closure_iff_nhdsWithin_neBot.2 this
    exact extendFrom_eq hcl hy
  have hfc : ContinuousOn f J := by
    have h1 : ContinuousOn (extendFrom H a) ((fun x : ℝ => (x : ℂ)) '' J) := by
      refine continuousOn_extendFrom ?_ ?_
      · rintro _ ⟨x, -, rfl⟩; exact mem_closure_iff_nhdsWithin_neBot.2 (hne x)
      · rintro _ ⟨x, hx, rfl⟩; obtain ⟨n, hn⟩ := h x hx; exact ⟨_, hn⟩
    exact h1.comp Complex.continuous_ofReal.continuousOn (mapsTo_image _ _)
  obtain ⟨n, hn⟩ := h ξ hξ
  have e0 : f ξ₀ = 0 := hval _ hξ₀ _ h0
  have e1 : f ξ = 2 * π * n := hval _ hξ _ hn
  have hint : ∀ x ∈ J, ∃ k : ℤ, f x = 2 * π * k := fun x hx => by
    obtain ⟨k, hk⟩ := h x hx; exact ⟨k, hval x hx _ hk⟩
  have hc : IsPreconnected (f '' J) := hJ.image f hfc
  rcases eq_or_ne n 0 with hn0 | hn0
  · rw [hn0] at hn; simpa using hn
  exfalso
  have hmem : ∀ y, y ∈ uIcc (f ξ₀) (f ξ) → ∃ k : ℤ, y = 2 * π * k := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hc.ordConnected.uIcc_subset (mem_image_of_mem f hξ₀) (mem_image_of_mem f hξ) hy
    exact hint x hx
  have h2 := Real.pi_pos
  rcases lt_or_gt_of_ne hn0 with hlt | hgt
  · have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hlt)
    obtain ⟨k, hk⟩ := hmem (-π) (by rw [e0, e1]; exact mem_uIcc.2 (Or.inr ⟨by nlinarith, by linarith⟩))
    have h4 : (2 * k : ℝ) = -1 := by
      have : π * (2 * k) = π * (-1) := by linarith
      exact mul_left_cancel₀ h2.ne' this
    have h5 : (2 * k : ℤ) = -1 := by exact_mod_cast h4
    omega
  · have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hgt
    obtain ⟨k, hk⟩ := hmem π (by rw [e0, e1]; exact mem_uIcc.2 (Or.inl ⟨h2.le, by nlinarith⟩))
    have h4 : (2 * k : ℝ) = 1 := by
      have : π * (2 * k) = π * 1 := by linarith
      exact mul_left_cancel₀ h2.ne' this
    have h5 : (2 * k : ℤ) = 1 := by exact_mod_cast h4
    omega

/-- A conformal map of `ℍ ∖ K` landing at a surviving real point has the inverse landing. -/
theorem tendsto_fwdMapInv_alive {V : ℝ → ℝ} {T : ℝ} (hV : Continuous V) (hV0 : V 0 = 0) (hT : 0 ≤ T) {x : ℝ}
    {v : ℝ → ℂ} (hv : IsForwardSol V (x : ℂ) T v) : Tendsto (fwdMapInv V T) (𝓝[H] (v T)) (𝓝[H] (x : ℂ)) := by
  have hcl := Supp8.GB6.exists_ball_disjoint_of_notMem_closure
    (RealContact.Term.notMem_closure_fwdHull_of_alive hV hT ⟨v, hv⟩)
  obtain ⟨r, hr, hd⟩ := hcl
  have hsub : H ∩ ball (x : ℂ) r ⊆ H \ fwdHull V T := fun z hz => ⟨hz.1, Set.disjoint_left.1 hd hz.2⟩
  obtain ⟨G, hG⟩ := Sec5.Aux61TwoS.exists_isPosReflect (Ξ := fwdMap V T) (v := x) hr
    ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hV hT).mono hsub)
    (fun z hz => QuantumZipper.FwdHolo.mapsTo_fwdMap hV hT (hsub hz))
    (fun z hz w hw h => by
      rw [← QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hT (hsub hz), h,
        QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hT (hsub hw)])
    (fun y hy => by
      have hyd : ((y : ℝ) : ℂ) ∉ H \ fwdHull V T := fun h =>
        absurd (show (0 : ℝ) < ((y : ℝ) : ℂ).im from h.1) (by simp)
      have h1 := (isMapOut_fwdMap hV hV0 hT).tendsto_im_nhdsWithin (isHPHull_fwdHull hV hT) hyd
      have hle : 𝓝[H] (y : ℂ) ≤ 𝓝[H \ fwdHull V T] (y : ℂ) := by
        refine nhdsWithin_le_iff.2 ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)] with z hz hzb
        exact hsub ⟨hz, hzb⟩
      refine (h1.mono_left hle).congr fun z => by simp)
  have hxb : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have := FiniteEndpoint.neBot_nhdsWithin_H (z := (x : ℂ)) (by simp)
  have he : v T = G x := tendsto_nhds_unique (tendsto_fwdMap_of_isForwardSol hV hT hv) (hG.tendsto hxb)
  rw [he]
  exact hG.tendsto_leftInv fun w hw => QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hT (hsub hw)

namespace Scene

variable {W V : ℝ → ℝ} {s T : ℝ} {E E' Λ : Set ℂ} {F A : ℂ → ℂ} (S : Scene W s E V T E' Λ F A)

/-- The comparison map. -/
def cmp (W V : ℝ → ℝ) (s T : ℝ) (F : ℂ → ℂ) (y : ℂ) : ℂ := fwdMap W s (F (fwdMapInv V T y))

/-- The left image of `0`. -/
def lft (V : ℝ → ℝ) (T : ℝ) : ℝ := -rightImg (fun s => -V s) 0 T - V T

/-- The right image of `0`. -/
def rgt (V : ℝ → ℝ) (T : ℝ) : ℝ := rightImg V 0 T - V T

include S

theorem inv_mem {y : ℂ} (hy : y ∈ H) : fwdMapInv V T y ∈ H \ fwdHull V T :=
  QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.hV S.hV0 S.hT hy

theorem F_inv_mem {y : ℂ} (hy : y ∈ H) : F (fwdMapInv V T y) ∈ H \ fwdHull W s := by
  have h := S.image_subset (mem_image_of_mem F (S.inv_mem hy))
  exact ⟨h.1, fun hK => h.2 (Or.inl hK)⟩

theorem cmp_mem {y : ℂ} (hy : y ∈ H) : cmp W V s T F y ∈ H :=
  QuantumZipper.FwdHolo.mapsTo_fwdMap S.hW S.hs (S.F_inv_mem hy)

theorem inv_cmp {y : ℂ} (hy : y ∈ H) : fwdMapInv W s (cmp W V s T F y) = F (fwdMapInv V T y) :=
  QuantumZipper.RS.fwdMapInv_fwdMap S.hW S.hW0 S.hs (S.F_inv_mem hy)

theorem lft_nonpos : lft V T ≤ 0 := by
  have := Sec5.Aux61Cpt.le_rightImg_zero (w := fun r => -V r) S.hV.neg S.hT
  unfold lft; linarith

theorem tendsto_F_nhds {q : ℂ} (hq : q ∈ Hbar) : Tendsto F (𝓝[H] q) (𝓝 (F q)) :=
  (S.hFc q hq).mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => (le_of_lt hz : (0 : ℝ) ≤ z.im))

/-- **The imaginary part of the comparison map vanishes right of the left image of `0`.** -/
theorem tendsto_im {ξ : ℝ} (hξ : lft V T < ξ) :
    Tendsto (fun y => (cmp W V s T F y).im) (𝓝[H] (ξ : ℂ)) (𝓝 0) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
  have hH : ∀ᶠ y in (𝒰 : Filter ℂ), y ∈ H := h𝒰 self_mem_nhdsWithin
  obtain ⟨q, hq, hlim, hcase⟩ := S.cluster h𝒰
  have hFq : F q ∉ H \ fwdHull W s := by
    rcases hcase with hE | ⟨x, rfl, hx0, v, hv, hvT⟩
    · rcases S.EE (mem_image_of_mem F hE) with h | h
      · rw [S.hK]; exact fun h' => (H_diff_fillH_subset_H_diff S.hE.isClosed h').2 h
      · exact fun h' => absurd h (ne_of_gt h'.1)
    · rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · exfalso
        have h1 := WangWu.re_fwdMap_le_neg_rightImg S.hV S.hV0 S.hT hneg hv
        rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨S.hT, le_rfl⟩, hvT, Complex.ofReal_re] at h1
        exact absurd h1 (not_le.2 hξ)
      · exact fun h' => absurd (S.base x hpos).1 (ne_of_gt h'.1)
  have h1 := (isMapOut_fwdMap S.hW S.hW0 S.hs).tendsto_im_nhdsWithin (isHPHull_fwdHull S.hW S.hs) hFq
  have h2 : Tendsto (fun y => F (fwdMapInv V T y)) 𝒰 (𝓝[H \ fwdHull W s] (F q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(S.tendsto_F_nhds hq).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩), ?_⟩
    · exact hH.mono fun y hy => (S.inv_mem hy).1
    · exact hH.mono fun y hy => S.F_inv_mem hy
  refine (h1.comp h2).congr fun y => by simp [cmp]

theorem differentiableOn_cmp : DifferentiableOn ℂ (cmp W V s T F) H := by
  have h1 : DifferentiableOn ℂ (fwdMapInv V T) H :=
    (Chart.isConformal_id.loewner S.hV S.hV0 S.hT).1
  exact (QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hW S.hs).comp
    (S.hFd.comp h1 fun y hy => (S.inv_mem hy).1) fun y hy => S.F_inv_mem hy

theorem injOn_cmp : InjOn (cmp W V s T F) H := fun y hy y' hy' h => by
  have h1 := congrArg (fwdMapInv W s) h
  rw [S.inv_cmp hy, S.inv_cmp hy'] at h1
  have h2 := S.injH (S.inv_mem hy).1 (S.inv_mem hy').1 h1
  rw [← QuantumZipper.RS.fwdMap_fwdMapInv S.hV S.hV0 S.hT hy, h2,
    QuantumZipper.RS.fwdMap_fwdMapInv S.hV S.hV0 S.hT hy']

/-- **The reflection of the comparison map** across any interval right of the left image of `0`. -/
theorem exists_reflect {c : ℝ} (hc : lft V T < c) :
    ∃ G, Sec5.Aux61TwoS.IsPosReflect (cmp W V s T F) G c (c - lft V T) := by
  refine Sec5.Aux61TwoS.exists_isPosReflect (sub_pos.2 hc) (S.differentiableOn_cmp.mono inter_subset_left)
    (fun y hy => S.cmp_mem hy.1) (S.injOn_cmp.mono inter_subset_left) fun x hx => S.tendsto_im ?_
  have := (Sec7.Aux37Side.ofReal_mem_ball_iff (x := c)).1 hx
  linarith [this.1]

/-- The boundary map. -/
def bmap (W V : ℝ → ℝ) (s T : ℝ) (F : ℂ → ℂ) (ξ : ℝ) : ℝ := (extendFrom H (cmp W V s T F) (ξ : ℂ)).re

omit S in
theorem refl_val {G : ℂ → ℂ} {c r : ℝ} (hG : Sec5.Aux61TwoS.IsPosReflect (cmp W V s T F) G c r) {ξ : ℝ}
    (hξ : (ξ : ℂ) ∈ ball (c : ℂ) r) : G ξ = bmap W V s T F ξ := by
  have hne := FiniteEndpoint.neBot_nhdsWithin_H (z := (ξ : ℂ)) (by simp)
  have h1 : extendFrom H (cmp W V s T F) (ξ : ℂ) = G ξ :=
    extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 hne) (hG.tendsto hξ)
  exact Complex.ext (by simp [bmap, h1]) (by simp [hG.im_eq_zero hξ])

omit S in
theorem mem_ball_of {c ξ l : ℝ} (h1 : l < ξ) (h2 : ξ ≤ c) : (ξ : ℂ) ∈ ball (c : ℂ) (c - l) :=
  (Sec7.Aux37Side.ofReal_mem_ball_iff (x := c)).2 ⟨by linarith, by linarith⟩

include S

theorem tendsto_cmp {ξ : ℝ} (hξ : lft V T < ξ) :
    Tendsto (cmp W V s T F) (𝓝[H] (ξ : ℂ)) (𝓝[H] (bmap W V s T F ξ : ℂ)) := by
  obtain ⟨G, hG⟩ := S.exists_reflect hξ
  rw [← refl_val hG (mem_ball_self hG.pos)]
  exact hG.tendsto_nhdsWithin (mem_ball_self hG.pos)

theorem strictMonoOn_bmap : StrictMonoOn (bmap W V s T F) (Ioi (lft V T)) := by
  intro ξ hξ ξ' hξ' hlt
  obtain ⟨G, hG⟩ := S.exists_reflect hξ'
  have h := Sec5.Aux61Cpt.IsPosReflect.strictMonoOn_re hG
    (show ξ ∈ Ioo (ξ' - (ξ' - lft V T)) (ξ' + (ξ' - lft V T)) by
      simp only [mem_Ioi] at hξ hξ'; constructor <;> linarith)
    (show ξ' ∈ Ioo (ξ' - (ξ' - lft V T)) (ξ' + (ξ' - lft V T)) by
      simp only [mem_Ioi] at hξ hξ'; constructor <;> linarith) hlt
  simp only at h
  rwa [refl_val hG (mem_ball_of hξ hlt.le), refl_val hG (mem_ball_of hξ' le_rfl), Complex.ofReal_re,
    Complex.ofReal_re] at h

theorem continuousOn_bmap : ContinuousOn (bmap W V s T F) (Ioi (lft V T)) := by
  intro ξ hξ
  obtain ⟨G, hG⟩ := S.exists_reflect hξ
  have hb : (ξ : ℂ) ∈ ball (ξ : ℂ) (ξ - lft V T) := mem_ball_self hG.pos
  have hc : ContinuousAt (fun x : ℝ => (G x).re) ξ :=
    (Complex.continuous_re.continuousAt.comp (hG.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt).comp
      Complex.continuous_ofReal.continuousAt
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hb)] with x hx
  rw [refl_val hG hx, Complex.ofReal_re]

/-- A small half-disc at a boundary value is covered by the chart. -/
theorem exists_halfDisc {ξ : ℝ} (hξ : lft V T < ξ) : ∃ d > 0,
    fwdMapInv W s '' (H ∩ ball ((bmap W V s T F ξ : ℝ) : ℂ) d) ⊆ F '' (H \ fwdHull V T) := by
  obtain ⟨G, hG⟩ := S.exists_reflect hξ
  obtain ⟨δ, hδ, h⟩ := Sec5.Aux61Cpt.IsPosReflect.exists_local_preimage hG
  rw [refl_val hG (mem_ball_self hG.pos)] at h
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨ζ, ⟨hζH, hζ⟩, rfl⟩
  obtain ⟨t, ht, rfl, htH, -⟩ := h ζ hζ
  have htH' : t ∈ H := htH hζH
  rw [hG.eqOn ⟨htH', ht⟩, S.inv_cmp htH']
  exact mem_image_of_mem F (S.inv_mem htH')

/-- The boundary value `0` is taken only at `0`. -/
theorem eq_zero_of_bmap (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (h0 : bmap W V s T F ξ = 0) : ξ = 0 := by
  obtain ⟨-, l, hl, hlH, hl0, hlF⟩ := S.tip hT0
  obtain ⟨Fi, -, hFi⟩ := S.exists_inverse
  obtain ⟨G, hG⟩ := S.exists_reflect hξ
  have h1 := hG.tendsto_leftInv (Θ := fun w => fwdMap V T (Fi (fwdMapInv W s w))) fun y hy => by
    rw [S.inv_cmp hy.1, hFi _ (S.inv_mem hy.1).1, QuantumZipper.RS.fwdMap_fwdMapInv S.hV S.hV0 S.hT hy.1]
  rw [refl_val hG (mem_ball_self hG.pos), h0] at h1
  have h2 : Tendsto (fun q => fwdMap W s (F q)) l (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hlF, hlH.mono fun q hq => ?_⟩
    have h := S.image_subset (mem_image_of_mem F hq)
    exact QuantumZipper.FwdHolo.mapsTo_fwdMap S.hW S.hs ⟨h.1, fun hK => h.2 (Or.inl hK)⟩
  have h3 := (h1.comp h2).mono_right nhdsWithin_le_nhds
  have h4 : Tendsto (fwdMap V T) l (𝓝 (ξ : ℂ)) := h3.congr' (hlH.mono fun q hq => by
    have h := S.image_subset (mem_image_of_mem F hq)
    simp only [Function.comp_apply]
    rw [QuantumZipper.RS.fwdMapInv_fwdMap S.hW S.hW0 S.hs ⟨h.1, fun hK => h.2 (Or.inl hK)⟩, hFi q hq.1])
  exact_mod_cast tendsto_nhds_unique h4 hl0

theorem bmap_zero (hT0 : 0 < T) (h0 : lft V T < 0) : bmap W V s T F 0 = 0 := by
  obtain ⟨-, l, hl, hlH, hl0, hlF⟩ := S.tip hT0
  have h1 := (S.tendsto_cmp h0).mono_right nhdsWithin_le_nhds
  have h2 : Tendsto (fwdMap V T) l (𝓝[H] ((0 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hl0, hlH.mono fun q hq => QuantumZipper.FwdHolo.mapsTo_fwdMap S.hV S.hT hq⟩
  have h3 : Tendsto (fun q => fwdMap W s (F q)) l (𝓝 ((bmap W V s T F 0 : ℝ) : ℂ)) :=
    (h1.comp h2).congr' (hlH.mono fun q hq => by
      simp only [Function.comp_apply, cmp]
      rw [QuantumZipper.RS.fwdMapInv_fwdMap S.hV S.hV0 S.hT hq])
  exact_mod_cast tendsto_nhds_unique h3 hlF

/-- **A far base point**: it survives both hulls, with positive boundary value and vanishing arguments. -/
theorem exists_base : ∃ (x : ℝ) (v v' : ℝ → ℂ), 0 < x ∧ IsForwardSol V (x : ℂ) T v ∧ IsForwardSol W (F x) s v' ∧
    0 < (v' s).re ∧ lft V T < (v T).re ∧ v T = ((v T).re : ℂ) ∧ v' s = ((v' s).re : ℂ) ∧ F x = ((F x).re : ℂ) := by
  have hbd : Bornology.IsBounded (closure (fwdHull V T)) := (isHPHull_fwdHull S.hV S.hT).2.1.closure
  obtain ⟨R, hR⟩ := hbd.subset_ball 0
  set x : ℝ := max R 1 with hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hxK : (x : ℂ) ∉ closure (fwdHull V T) := fun h => by
    have := hR h
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] at this
    exact absurd (le_max_left R 1) (not_le.2 this)
  obtain ⟨v, hv⟩ := Aux10.exists_isForwardSol_of_notMem_closure S.hV S.hV0 S.hT hx0.ne' hxK
  obtain ⟨r, hr, hd⟩ := Supp8.GB6.exists_ball_disjoint_of_notMem_closure hxK
  set r₁ := min r x with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr hx0
  have hsub : H ∩ ball (x : ℂ) r₁ ⊆ H \ fwdHull V T := fun z hz =>
    ⟨hz.1, Set.disjoint_left.1 hd (ball_subset_ball (min_le_left _ _) hz.2)⟩
  obtain ⟨G, hG⟩ := Sec5.Aux61TwoS.exists_isPosReflect (Ξ := F) (v := x) hr₁0 (S.hFd.mono inter_subset_left)
    (fun z hz => (S.mapsTo hz.1).1) (S.injH.mono inter_subset_left) (fun y hy => by
      have hy0 : 0 < y := by
        have := ((Sec7.Aux37Side.ofReal_mem_ball_iff (x := x)).1 hy).1
        linarith [min_le_right r x]
      have h1 := (Complex.continuous_im.tendsto _).comp (S.tendsto_F_nhds (q := (y : ℂ)) (by simp [Hbar]))
      rwa [(S.base y hy0).1] at h1)
  have hxb : (x : ℂ) ∈ ball (x : ℂ) r₁ := mem_ball_self hr₁0
  have hne := FiniteEndpoint.neBot_nhdsWithin_H (z := (x : ℂ)) (by simp)
  have hGx : G x = F x := tendsto_nhds_unique (hG.tendsto hxb) (S.tendsto_F_nhds (by simp [Hbar]))
  obtain ⟨δ, hδ, h⟩ := Sec5.Aux61Cpt.IsPosReflect.exists_local_preimage hG
  rw [hGx] at h
  have hFre : F x = ((F x).re : ℂ) := Complex.ext (by simp) (by simp [(S.base x hx0).1])
  have hFK : (((F x).re : ℝ) : ℂ) ∉ closure (fwdHull W s) := by
    rw [← hFre]
    intro hcl
    obtain ⟨z, hz, hzb⟩ := Metric.mem_closure_iff.1 hcl δ hδ
    obtain ⟨t, ht, hGt, htH, -⟩ := h z (by rwa [mem_ball'])
    have hzH : z ∈ H := hz.1
    have htm : t ∈ H ∩ ball (x : ℂ) r₁ := ⟨htH hzH, ht⟩
    rw [hG.eqOn htm] at hGt
    have := S.image_subset (mem_image_of_mem F (hsub htm))
    rw [hGt] at this
    exact this.2 (Or.inl hz)
  have hF0 := (S.base x hx0).2
  obtain ⟨v', hv'⟩ := Aux10.exists_isForwardSol_of_notMem_closure S.hW S.hW0 S.hs hF0.ne' hFK
  have hre : ∀ {U : ℝ → ℝ} {y t : ℝ} {w : ℝ → ℂ}, Continuous U → 0 ≤ t → IsForwardSol U (y : ℂ) t w →
      w t = ((w t).re : ℂ) := fun hU ht hw =>
    Complex.ext (by simp) (by simp [im_eq_zero_of_isForwardSol_real hU hw ⟨ht, le_rfl⟩])
  refine ⟨x, v, v', hx0, hv, by rw [hFre]; exact hv', ?_, ?_, hre S.hV S.hT hv, hre S.hW S.hs hv', hFre⟩
  · have := InteractingSLE.re_fwdMap_pos S.hW S.hW0 hF0 hv' ⟨S.hs, le_rfl⟩
    rwa [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv' ⟨S.hs, le_rfl⟩] at this
  · have := InteractingSLE.re_fwdMap_pos S.hV S.hV0 hx0 hv ⟨S.hT, le_rfl⟩
    rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨S.hT, le_rfl⟩] at this
    exact S.lft_nonpos.trans_lt this

end Scene

end IGBlueprint.Lib.ExtYu
