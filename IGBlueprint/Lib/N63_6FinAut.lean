import IGBlueprint.Lib.N63_6FinLnd

/-!
# Node 63.6: after the landing the two remaining domains differ by a scaling

`Two.into`: the remaining domain of the first path is carried into that of the second. `Two.scale`: in the half-plane coordinates of
the two remaining domains the transition is `ζ ↦ l * ζ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zip_eq)
open QuantumZipper (Hbar fwdHull fwdMapInv)

variable {k r s : ℝ} {φ θ φ' θ' : ℂ → ℂ} {w w' : Word} {a a' : Stage} {f f' : HField} {V : Set (Word × (Curve × HField))}
  {τ τ' : ℝ≥0} {x x' : ℝ}

/-- The inverse of a chart. -/
def bk (S : Sym φ θ) : ℂ → ℂ := (QuantumZipper.CA.univalentOPH isOpen_ball S.hol S.inj).symm

theorem bk_app (S : Sym φ θ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : bk S (φ z) = z :=
  QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball S.hol S.inj hz

theorem bk_diff (S : Sym φ θ) : DifferentiableOn ℂ (bk S) (φ '' ball 0 1) :=
  QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball S.hol S.inj

theorem img_open (S : Sym φ θ) : IsOpen (φ '' ball 0 1) := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball S.hol S.inj

theorem img_sc (S : Sym φ θ) : IsSimplyConnected (φ '' ball 0 1) :=
  InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_ball ⟨S.hol, S.inj.bijOn_image⟩
    (InteractingSLE.isSimplyConnected_ball 0 one_pos)

theorem img_conv (S : Sym φ θ) (u v : ℝ) (hu : (u:ℂ) ∈ φ '' ball 0 1) (hv : (v:ℂ) ∈ φ '' ball 0 1) :
    ∀ t ∈ Icc u v, (t:ℂ) ∈ φ '' ball 0 1 := by
  have key : ∀ y : ℝ, (y:ℂ) ∈ φ '' ball 0 1 → ∃ q ∈ Ioo (-1:ℝ) 1, (φ q).re = y := by
    rintro y ⟨z, hz, h⟩
    have h1 := im_zero_of (of_sym S) hz (by rw [h]; simp)
    refine ⟨z.re, abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)), ?_⟩
    rw [show ((z.re:ℝ):ℂ) = z from Complex.ext rfl (by simp [h1]), h]; simp
  obtain ⟨p, hp, h1⟩ := key u hu
  obtain ⟨q, hq, h2⟩ := key v hv
  intro t ht
  have hc : ContinuousOn (fun y : ℝ => (φ y).re) (Ioo (-1) 1) := fun y hy =>
    ((continuous_re.continuousAt.comp (S.deriv_at (real_ball hy)).continuousAt).comp continuous_ofReal.continuousAt).continuousWithinAt
  have h3 := isPreconnected_Ioo.intermediate_value (a := p) (b := q) hp hq hc
  rw [h1, h2] at h3
  obtain ⟨y, hy, h4⟩ := h3 ht
  exact ⟨y, real_ball hy, by have h5 : (φ y).re = t := h4; rw [S.real hy, h5]⟩

theorem Same.symm (h : Same r s φ φ' a a' τ τ') : Same s r φ' φ a' a τ' τ := ⟨h.bwd, h.fwd⟩

theorem ti_far (hs : 0 < s) : Tendsto (ti s) (𝓝[≠] (-s:ℂ)) (Bornology.cobounded ℂ) := by
  have h1 : Tendsto (fun z : ℂ => (s:ℂ) + z) (𝓝[≠] (-s:ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_const.add continuous_id).tendsto (-s:ℂ)).mono_left (nhdsWithin_le_nhds (s := {(-s:ℂ)}ᶜ))
        (f := fun z : ℂ => (s:ℂ) + z)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      exact hz (by rw [mem_singleton_iff] at h ⊢; linear_combination h)
  have h2 := (Filter.tendsto_inv₀_nhdsNE_zero (α := ℂ)).comp h1
  have h3 := (InteractingSLE.tendsto_affine_cobounded (𝕜 := ℂ) (α := -(s*s:ℂ)) (β := s)
    (neg_ne_zero.2 (mul_ne_zero (ofReal_ne_zero.2 hs.ne') (ofReal_ne_zero.2 hs.ne')))).comp h2
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h4 : (s:ℂ) + z ≠ 0 := fun h => hz (by rw [mem_singleton_iff]; linear_combination h)
  simp only [Function.comp_apply]
  unfold ti; field_simp; ring

/-- Two samples which land together. -/
structure Pair (k r s : ℝ) (φ θ φ' θ' : ℂ → ℂ) (w w' : Word) (a a' : Stage) (f f' : HField)
    (V : Set (Word × (Curve × HField))) (τ τ' : ℝ≥0) (x x' : ℝ) : Prop where
  two : Two k r s φ θ φ' θ' w w' a a' f f' V
  land : Land r w a τ x
  land' : Land s w' a' τ' x'
  same : Same r s φ φ' a a' τ τ'

namespace Pair

theorem symm (P : Pair k r s φ θ φ' θ' w w' a a' f f' V τ τ' x x') : Pair k s r φ' θ' φ θ w' w a' a f' f V τ' τ x' x :=
  ⟨P.two.symm, P.land', P.land, P.same.symm⟩

variable (P : Pair k r s φ θ φ' θ' w w' a a' f f' V τ τ' x x')
include P

/-- The chart point of a point of the remaining half-plane. -/
theorem val {ζ : ℂ} (hζ : ζ ∈ Hbar) : ∃ v ∈ ball (0:ℂ) 1, 0 ≤ v.im ∧ φ v = tm r (zipMap a τ ζ) ∧ φ' v ≠ -s := by
  have T := P.two
  obtain ⟨c, hc, hφ, hφ'⟩ := T.cor
  have hcb := real_ball ⟨hc.1, hc.2.trans one_pos⟩
  obtain ⟨v, hv, h1⟩ := P.land.inside (img_open T.S) (img_sc T.S) (img_conv T.S) ⟨0, mem_ball_self one_pos, T.S.zero⟩
    ⟨c, hcb, by rw [hφ]; push_cast; rfl⟩ (fun u hu => by obtain ⟨v, hv, -, h1, -⟩ := P.same.fwd u hu; exact ⟨v, hv, h1.symm⟩) ζ hζ
  refine ⟨v, hv, im_of (of_sym T.S) hv ?_, h1, fun h2 => ?_⟩
  · rw [h1, tm_im]
    have : (0:ℝ) ≤ (zipMap a τ ζ).im := P.land.lmap.plate.maps hζ
    exact div_nonneg (by positivity) (normSq_nonneg _)
  · have h3 : v = c := T.S'.inj hv hcb (by rw [h2, hφ']; push_cast; rfl)
    rw [h3, hφ] at h1
    exact tm_ne T.rpos (P.land.ne hζ) (by rw [← h1]; push_cast; rfl)

/-- The transition on the remaining half-plane, with values in the second half-plane before the landing. -/
def jp (_ : Pair k r s φ θ φ' θ' w w' a a' f f' V τ τ' x x') (S : Sym φ θ) (ζ : ℂ) : ℂ :=
  ti s (φ' (bk S (tm r (zipMap a τ ζ))))

theorem jp_eq {ζ v : ℂ} (hv : v ∈ ball (0:ℂ) 1) (h : φ v = tm r (zipMap a τ ζ)) : P.jp P.two.S ζ = ti s (φ' v) := by
  unfold jp; rw [← h, bk_app _ hv]

theorem jp_cont : ContinuousOn (P.jp P.two.S) Hbar := by
  intro ζ hζ
  have T := P.two
  obtain ⟨v, hv, h0, h1, h2⟩ := P.val hζ
  have c1 : ContinuousWithinAt (fun ζ => tm r (zipMap a τ ζ)) Hbar ζ :=
    (tm_diff (P.land.ne hζ)).continuousAt.comp_continuousWithinAt (P.land.lmap.plate.cont ζ hζ)
  have c2 : ContinuousAt (bk T.S) (tm r (zipMap a τ ζ)) :=
    ((bk_diff T.S).differentiableAt ((img_open T.S).mem_nhds ⟨v, hv, h1⟩)).continuousAt
  have c3 : ContinuousAt (fun y => ti s (φ' y)) (bk T.S (tm r (zipMap a τ ζ))) := by
    rw [← h1, bk_app _ hv]
    exact (ti_diff h2).continuousAt.comp (T.S'.hol.differentiableAt (isOpen_ball.mem_nhds hv)).continuousAt
  have c4 : ContinuousWithinAt (fun ζ => bk T.S (tm r (zipMap a τ ζ))) Hbar ζ :=
    ContinuousAt.comp_continuousWithinAt (f := fun ζ => tm r (zipMap a τ ζ)) c2 c1
  exact ContinuousAt.comp_continuousWithinAt (f := fun ζ => bk T.S (tm r (zipMap a τ ζ))) c3 c4

theorem jp_diff : DifferentiableOn ℂ (P.jp P.two.S) QuantumZipper.H := by
  intro ζ hζ
  have T := P.two
  obtain ⟨v, hv, h0, h1, h2⟩ := P.val (H_Hbar hζ)
  have c1 : DifferentiableWithinAt ℂ (fun ζ => tm r (zipMap a τ ζ)) QuantumZipper.H ζ :=
    (tm_diff (P.land.ne (H_Hbar hζ))).differentiableAt.comp_differentiableWithinAt ζ (P.land.lmap.plate.hol ζ hζ)
  have c2 : DifferentiableAt ℂ (bk T.S) (tm r (zipMap a τ ζ)) :=
    (bk_diff T.S).differentiableAt ((img_open T.S).mem_nhds ⟨v, hv, h1⟩)
  have c3 : DifferentiableAt ℂ (fun y => ti s (φ' y)) (bk T.S (tm r (zipMap a τ ζ))) := by
    rw [← h1, bk_app _ hv]
    exact (ti_diff h2).differentiableAt.comp v (T.S'.hol.differentiableAt (isOpen_ball.mem_nhds hv))
  have c4 : DifferentiableWithinAt ℂ (fun ζ => bk T.S (tm r (zipMap a τ ζ))) QuantumZipper.H ζ :=
    DifferentiableAt.comp_differentiableWithinAt (f := fun ζ => tm r (zipMap a τ ζ)) ζ c2 c1
  exact DifferentiableAt.comp_differentiableWithinAt (f := fun ζ => bk T.S (tm r (zipMap a τ ζ))) ζ c3 c4

theorem jp_far : Tendsto (P.jp P.two.S) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) (Bornology.cobounded ℂ) := by
  have T := P.two
  obtain ⟨c, hc, hφ, hφ'⟩ := T.cor
  have hcb := real_ball ⟨hc.1, hc.2.trans one_pos⟩
  have c1 : Tendsto (fun ζ => tm r (zipMap a τ ζ)) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) (𝓝 (φ c)) := by
    have := (tm_far (r := r)).comp (tendsto_norm_atTop_iff_cobounded.1 P.land.lmap.plate.far)
    rw [hφ]; push_cast; exact this
  have c2 : Tendsto (bk T.S) (𝓝 (φ c)) (𝓝 c) := by
    have := ((bk_diff T.S).differentiableAt ((img_open T.S).mem_nhds ⟨_, hcb, rfl⟩)).continuousAt.tendsto
    rwa [bk_app _ hcb] at this
  have c3 : Tendsto φ' (𝓝 (c:ℂ)) (𝓝 (-s:ℂ)) := by
    have := (T.S'.hol.differentiableAt (isOpen_ball.mem_nhds hcb)).continuousAt.tendsto
    rw [hφ'] at this; push_cast at this; exact this
  refine (ti_far T.spos).comp (tendsto_nhdsWithin_iff.2 ⟨c3.comp (c2.comp c1), ?_⟩)
  filter_upwards [mem_inf_of_right (mem_principal_self Hbar)] with ζ hζ
  obtain ⟨v, hv, h0, h1, h2⟩ := P.val hζ
  show φ' (bk T.S (tm r (zipMap a τ ζ))) ≠ -s
  rwa [← h1, bk_app _ hv]

/-- **The remaining domain of the first path is carried into that of the second.** -/
theorem into : ∀ ζ ∈ QuantumZipper.H, ∃ ξ ∈ QuantumZipper.H, zipMap a' τ' ξ = P.jp P.two.S ζ := by
  have T := P.two
  have hH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hP' := P.land'.lmap.plate
  have hO : IsOpen (zipMap a' τ' '' QuantumZipper.H) := QuantumZipper.CA.isOpen_image_of_injOn' hH hP'.hol hP'.inj
  have hC : IsClosed (zipMap a' τ' '' Hbar) := by
    have hbc : IsClosed Hbar := by rw [← cl_H]; exact isClosed_closure
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ Hbar, R ≤ ‖z‖ → ‖y‖ + 1 < ‖zipMap a' τ' z‖ := by
      have h1 := hP'.far.eventually (eventually_gt_atTop (‖y‖+1))
      rw [eventually_inf_principal] at h1
      have h2 : ∀ᶠ z in comap norm atTop, z ∈ Hbar → ‖y‖ + 1 < ‖zipMap a' τ' z‖ := by rwa [comap_norm_atTop]
      obtain ⟨R, hR⟩ := (eventually_atTop.1 (eventually_comap.1 h2))
      exact ⟨R, fun z hz hzR => hR _ hzR z rfl hz⟩
    have hK : IsCompact (zipMap a' τ' '' (closedBall 0 R ∩ Hbar)) :=
      ((isCompact_closedBall _ _).inter_right hbc).image_of_continuousOn (hP'.cont.mono inter_subset_right)
    have h3 := isOpen_ball.inter_closure (s := ball (0:ℂ) (‖y‖+1)) ⟨mem_ball_zero_iff.2 (by linarith), hy⟩
    refine image_mono inter_subset_right (closure_minimal ?_ hK.isClosed h3)
    rintro _ ⟨h4, z, hz, rfl⟩
    refine ⟨z, ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h5 => ?_), hz⟩, rfl⟩
    exact absurd (hR z hz h5.le) (not_lt.2 (mem_ball_zero_iff.1 h4).le)
  -- the image of the first remaining domain
  have hgH : ∀ ζ ∈ QuantumZipper.H, P.jp P.two.S ζ ∈ QuantumZipper.H := by
    intro ζ hζ
    obtain ⟨v, hv, h0, h1, h2⟩ := P.val (H_Hbar hζ)
    rw [P.jp_eq hv h1]
    refine ti_H T.spos (T.S'.maps ⟨lt_of_le_of_ne h0 fun h3 => ?_, hv⟩)
    have h4 : 0 < (φ v).im := by rw [h1]; exact tm_H T.rpos (P.land.lmap.plate.up hζ)
    have h5 : v = ((v.re:ℝ):ℂ) := Complex.ext rfl (by simp [← h3])
    rw [h5, T.S.real (abs_lt.1 ((abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hv)))] at h4
    simp at h4
  have hoff : ∀ ζ ∈ QuantumZipper.H, P.jp P.two.S ζ ∈ zipMap a' τ' '' Hbar → P.jp P.two.S ζ ∈ zipMap a' τ' '' QuantumZipper.H := by
    rintro ζ hζ ⟨ξ, hξ, h⟩
    rcases (show (0:ℝ) ≤ ξ.im from hξ).lt_or_eq with h1 | h1
    · exact ⟨ξ, h1, h⟩
    · exfalso
      have hξr : ξ = ((ξ.re:ℝ):ℂ) := Complex.ext rfl (by simp [← h1])
      have h3 : 0 < (P.jp P.two.S ζ).im := hgH ζ hζ
      rw [← h, hξr] at h3
      rcases P.land'.realcase ξ.re with ⟨u, hu, h4⟩ | ⟨v, hv, h4⟩ | ⟨v, hv, h4⟩
      · obtain ⟨v, hv, h5, h6, h7⟩ := P.val (H_Hbar hζ)
        obtain ⟨v', hv', -, h8, u', hu', h9⟩ := P.same.bwd u hu.2
        rw [h4, ← hξr, h, P.jp_eq hv h6, tm_ti T.spos h7] at h8
        rw [← T.S'.inj hv hv' h8, h6] at h9
        have h10 := tm_inj T.rpos (P.land.pastne hu') (P.land.ne (H_Hbar hζ)) h9
        exact P.land.lmap.off ζ hζ ⟨u', ⟨zero_le, hu'⟩, h10⟩
      · rw [h4] at h3; simp at h3
      · rw [h4] at h3; simp at h3
  have hgc : ContinuousOn (P.jp P.two.S) QuantumZipper.H := P.jp_cont.mono H_Hbar
  have hpre : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  -- far away the image is in the second remaining domain
  obtain ⟨ζ₀, hζ₀, h₀⟩ : ∃ ζ ∈ QuantumZipper.H, P.jp P.two.S ζ ∈ zipMap a' τ' '' QuantumZipper.H := by
    have hb : Bornology.IsBounded (fwdHull a'.toDrive.realDriver τ') := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := τ')).exists_bound_of_continuousOn
        (N27_4Fin.drv_cont P.land'.reg).continuousOn
      exact isBounded_closedBall.subset (QuantumZipper.CaraR.fwdHull_subset_closedBall (N27_4Fin.drv_cont P.land'.reg)
        (NNReal.coe_pos.2 P.land'.time) fun u hu => hM u hu)
    have h1 := P.jp_far.eventually (Bornology.isBounded_def.1 hb)
    have h2 : Tendsto (fun n : ℕ => ((n:ℂ)+1)*I) atTop (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) := by
      refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 (Eventually.of_forall fun n => ?_)⟩
      · have : ∀ n : ℕ, ‖((n:ℂ)+1)*I‖ = n+1 := fun n => by
          rw [norm_mul, norm_I, mul_one]
          have := Complex.norm_natCast (n+1); push_cast at this; exact this
        simp only [this]
        exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      · show (0:ℝ) ≤ _; simp; positivity
    obtain ⟨n, hn⟩ := (h2.eventually h1).exists
    have hnH : ((n:ℂ)+1)*I ∈ QuantumZipper.H := by show (0:ℝ) < _; simp; positivity
    refine ⟨_, hnH, ?_⟩
    have h3 : P.jp P.two.S (((n:ℂ)+1)*I) ∈ QuantumZipper.H \ fwdHull a'.toDrive.realDriver τ' := ⟨hgH _ hnH, hn⟩
    rw [← QuantumZipper.RS.image_fwdMapInv_H (N27_4Fin.drv_cont P.land'.reg) (N27_4Fin.drv_zero P.land'.reg) τ'.coe_nonneg] at h3
    obtain ⟨z, hz, h4⟩ := h3
    exact ⟨z, hz, by rw [zip_eq P.land'.reg (P.land'.all _) hz]; exact h4⟩
  have hsub : P.jp P.two.S '' QuantumZipper.H ⊆ zipMap a' τ' '' QuantumZipper.H := by
    rcases isPreconnected_iff_subset_of_disjoint.1 (hpre.image _ hgc) (zipMap a' τ' '' QuantumZipper.H) (zipMap a' τ' '' Hbar)ᶜ hO
      hC.isOpen_compl (by
        rintro _ ⟨ζ, hζ, rfl⟩
        by_cases h : P.jp P.two.S ζ ∈ zipMap a' τ' '' Hbar
        · exact Or.inl (hoff ζ hζ h)
        · exact Or.inr h) (by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun _ h1 h2 => h2 (image_mono H_Hbar h1)) with h | h
    · exact h
    · exact absurd (image_mono H_Hbar h₀) (h ⟨ζ₀, hζ₀, rfl⟩)
  intro ζ hζ
  obtain ⟨ξ, hξ, h⟩ := hsub ⟨ζ, hζ, rfl⟩
  exact ⟨ξ, hξ, h⟩

end Pair

end IGBlueprint.Lib.N63_6Fin
