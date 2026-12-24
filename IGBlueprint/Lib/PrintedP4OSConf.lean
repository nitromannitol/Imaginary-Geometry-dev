import IGBlueprint.Lib.PrintedP4OSSplit
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Meetings
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_6FinDia
import IGBlueprint.Lib.N27_6FinSec
import IGBlueprint.Lib.N27_3FinArg
import IGBlueprint.Lib.N79_1RingUnique

/-! # Half discs at the boundary of a domain bounded by finitely many arcs

The domain is read in the coordinate `(w - z₀)⁻¹`, in which it is the component of the complement of a compact,
connected and locally connected set `F` of the plane in the sphere which holds the point at infinity, that is the image
of `z₀`, and its frontier lies on finitely many simple arcs of the plane which do not enter it.  The point `0`, the image of the point at infinity, may lie on `F` or in
the domain; in the second case the domain in the variable `w` is a punctured disc.

Statement only; proof to follow. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV.OneSidedCore

/-- A univalent map of a disc with one point removed, with values in the disc, extends to a univalent map of
the disc into the disc. -/
private lemma extend_inj {P : Set ℂ} (hP : P.Subsingleton) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1 \ P)) (hi : InjOn h (ball 0 1 \ P))
    (hm : MapsTo h (ball 0 1 \ P) (ball 0 1)) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ InjOn H (ball 0 1) ∧ MapsTo H (ball 0 1) (ball 0 1) ∧
      EqOn H h (ball 0 1 \ P) := by
  by_cases hp : ∃ p ∈ P, p ∈ ball (0 : ℂ) 1
  swap
  · have e : ball (0 : ℂ) 1 \ P = ball 0 1 :=
      sdiff_eq_left.2 (disjoint_left.2 fun x hx hxP => hp ⟨x, hxP, hx⟩)
    rw [e] at hd hi hm ⊢
    exact ⟨h, hd, hi, hm, fun _ _ => rfl⟩
  obtain ⟨p, hpP, hpb⟩ := hp
  have e : P = {p} := hP.eq_singleton_of_mem hpP
  subst e
  set H := Function.update h p (limUnder (𝓝[≠] p) h) with hH
  have heq : EqOn H h (ball 0 1 \ {p}) := fun x hx => Function.update_of_ne (by simpa using hx.2) _ _
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (isOpen_ball.mem_nhds hpb) hd ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_ball_zero_iff.1 (hm hx)).le
  have hdense : ball (0 : ℂ) 1 ⊆ closure (ball 0 1 \ {p}) := by
    rw [sdiff_eq]
    exact (dense_compl_singleton p).open_subset_closure_inter isOpen_ball
  have hcl : MapsTo H (ball 0 1) (closedBall 0 1) := by
    intro x hx
    have h1 : ContinuousWithinAt H (ball 0 1 \ {p}) x :=
      (hHd.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).continuousWithinAt
    have h2 := h1.mem_closure (hdense hx) (show MapsTo H (ball 0 1 \ {p}) (ball 0 1) from
      fun y hy => by rw [heq hy]; exact hm hy)
    exact closure_ball_subset_closedBall h2
  have hopen : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (H '' s) := by
    rcases (hHd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | ho
    · exfalso
      have m : ∀ x : ℝ, 0 < x → x < 1 → x ≠ p.re → (x : ℂ) ∈ ball (0 : ℂ) 1 \ {p} := by
        refine fun x h0 h1 hx => ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1
        · rintro (he : (x : ℂ) = p)
          exact hx (by rw [← he, Complex.ofReal_re])
      obtain ⟨x, hx, hxp⟩ : ∃ x ∈ Ioo (0 : ℝ) (1 / 2), x ≠ p.re :=
        ((Ioo_infinite (by norm_num)).sdiff (finite_singleton p.re)).nonempty.imp fun _ h => ⟨h.1, h.2⟩
      obtain ⟨y, hy, hyp⟩ : ∃ y ∈ Ioo (1 / 2 : ℝ) 1, y ≠ p.re :=
        ((Ioo_infinite (by norm_num)).sdiff (finite_singleton p.re)).nonempty.imp fun _ h => ⟨h.1, h.2⟩
      have mx := m x hx.1 (by linarith [hx.2]) hxp
      have my := m y (by linarith [hy.1]) hy.2 hyp
      have := hi mx my (by rw [← heq mx, ← heq my, hw _ mx.1, hw _ my.1])
      have := Complex.ofReal_injective this
      linarith [hx.2, hy.1]
    · exact ho
  have hinto : MapsTo H (ball 0 1) (ball 0 1) := by
    intro x hx
    have h1 : H '' ball 0 1 ⊆ interior (closedBall (0 : ℂ) 1) :=
      interior_maximal (image_subset_iff.2 hcl) (hopen _ Subset.rfl isOpen_ball)
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at h1
    exact h1 (mem_image_of_mem H hx)
  refine ⟨H, hHd, ?_, hinto, heq⟩
  intro a ha b hb hab
  by_contra hne
  obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := t2_separation hne
  have oA := hopen _ (inter_subset_right (s := A)) (hA.inter isOpen_ball)
  have oB := hopen _ (inter_subset_right (s := B)) (hB.inter isOpen_ball)
  have hy : H a ∈ H '' (A ∩ ball 0 1) ∩ H '' (B ∩ ball 0 1) :=
    ⟨mem_image_of_mem H ⟨haA, ha⟩, hab ▸ mem_image_of_mem H ⟨hbB, hb⟩⟩
  have hdn : H a ∈ closure ({H p}ᶜ : Set ℂ) := (dense_compl_singleton (H p)) _
  obtain ⟨y, ⟨⟨x, hx, rfl⟩, x', hx', e'⟩, hyp⟩ := mem_closure_iff.1 hdn _ (oA.inter oB) hy
  have nx : x ∈ ball (0 : ℂ) 1 \ {p} := ⟨hx.2, fun c : x = p => hyp (by rw [c]; rfl)⟩
  have nx' : x' ∈ ball (0 : ℂ) 1 \ {p} := ⟨hx'.2, fun c : x' = p => hyp (by rw [← e', c]; rfl)⟩
  have := hi nx nx' (by rw [← heq nx, ← heq nx', e'])
  exact disjoint_left.1 hAB hx.1 (this ▸ hx'.1)

/-- A conformal bijection between discs with one point removed is the restriction of one of the disc. -/
private lemma conformal_punct {P Q : Set ℂ} (hP : P.Subsingleton) (hQ : Q.Subsingleton) {R S : ℂ → ℂ}
    (hRd : DifferentiableOn ℂ R (ball 0 1 \ Q)) (hSd : DifferentiableOn ℂ S (ball 0 1 \ P))
    (hRm : MapsTo R (ball 0 1 \ Q) (ball 0 1 \ P)) (hSm : MapsTo S (ball 0 1 \ P) (ball 0 1 \ Q))
    (hSR : ∀ x ∈ ball (0 : ℂ) 1 \ Q, S (R x) = x) (hRS : ∀ y ∈ ball (0 : ℂ) 1 \ P, R (S y) = y) :
    ∃ H : ℂ → ℂ, IsConformalBijection H (ball 0 1) (ball 0 1) ∧ EqOn H R (ball 0 1 \ Q) := by
  obtain ⟨H, hHd, -, hHm, hHR⟩ := extend_inj hQ hRd (LeftInvOn.injOn hSR) (fun x hx => (hRm hx).1)
  obtain ⟨K, hKd, -, hKm, hKS⟩ := extend_inj hP hSd (LeftInvOn.injOn hRS) (fun x hx => (hSm hx).1)
  have dense : ∀ T : Set ℂ, T.Subsingleton → ball (0 : ℂ) 1 ⊆ closure (ball 0 1 \ T) := by
    intro T hT
    rw [sdiff_eq]
    refine Dense.open_subset_closure_inter ?_ isOpen_ball
    rcases hT.eq_empty_or_singleton with h | ⟨p, h⟩
    · rw [h, compl_empty]; exact dense_univ
    · rw [h]; exact dense_compl_singleton p
  have key : ∀ (T : Set ℂ), T.Subsingleton → ∀ A B : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 1) →
      DifferentiableOn ℂ B (ball 0 1) → MapsTo A (ball 0 1) (ball 0 1) → (∀ x ∈ ball (0 : ℂ) 1 \ T, B (A x) = x) →
      ∀ x ∈ ball (0 : ℂ) 1, B (A x) = x := by
    intro T hT A B hA hB hAm h x hx
    exact EqOn.of_subset_closure (f := B ∘ A) (g := id) h (hB.continuousOn.comp hA.continuousOn hAm)
      continuousOn_id sdiff_subset (dense T hT) hx
  have KH : ∀ x ∈ ball (0 : ℂ) 1, K (H x) = x :=
    key Q hQ H K hHd hKd hHm fun x hx => by rw [hHR hx, hKS (hRm hx), hSR x hx]
  have HK : ∀ x ∈ ball (0 : ℂ) 1, H (K x) = x :=
    key P hP K H hKd hHd hKm fun x hx => by rw [hKS hx, hHR (hSm hx), hRS x hx]
  exact ⟨H, ⟨hHd, hHm, LeftInvOn.injOn KH, fun y hy => ⟨K y, hKm hy, HK y hy⟩⟩, hHR⟩

/-- Off finitely many points `ξ` of the unit circle, a conformal map `g` from the disc or the punctured disc onto `W`
has a limit at `ξ`, and there is a half disc `Φ` into `W`, sending the real segment along one of the arcs, monotonically
in the time of the arc, which covers a neighbourhood of `ξ`, in which the point at `g ζ` tends to the centre, and whose
small half discs lie in the image of any given neighbourhood of `ξ`. -/
theorem arc_half_discs {z₀ : ℂ} {W F : Set ℂ} (hFk : IsCompact F) (hFc : IsConnected F) (hFn : F.Nontrivial)
    (hFl : LocallyConnectedSpace F) {n : ℕ} (α : Fin n → ℝ → ℂ)
    (hαc : ∀ i, ContinuousOn (α i) (Icc 0 1)) (hαi : ∀ i, InjOn (α i) (Icc 0 1))
    (hα0 : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, α i s ≠ 0)
    (hout : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, pt (α i s) ∉ connectedComponentIn (pt '' F)ᶜ pole)
    (hcov : frontier (connectedComponentIn (pt '' F)ᶜ pole) ⊆ pt '' ⋃ i, α i '' Icc (0 : ℝ) 1)
    (hap : ∀ i j, i ≠ j → Apart (α i) (α j) ∨ Apart (α j) (α i))
    (hW : ∀ w, w ∈ W ↔ w = z₀ ∨ pt ((w - z₀)⁻¹) ∈ connectedComponentIn (pt '' F)ᶜ pole)
    {D : Set ℂ} (hD : D = ball 0 1 ∨ D = ball 0 1 \ {0}) (g : ℂ → ℂ) (hg : IsConformalBijection g D W) :
    ∃ Q : Set ℂ, Q.Finite ∧ ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ∉ Q →
      ∃ i, ∃ r₀ > 0, ∃ Φ : ℂ → ℂ, ∃ h : ℝ → ℝ, ∃ L : ℂ → ℂ → ℝ, ∃ a : ℂ → ℝ,
        ContinuousOn Φ (base r₀) ∧ InjOn Φ (base r₀) ∧ DifferentiableOn ℂ Φ (halfDisk r₀) ∧
        MapsTo Φ (halfDisk r₀) W ∧ PairLift (base r₀) Φ L ∧
        (∀ z ∈ halfDisk r₀, Tendsto (L z) (𝓝[≠] z) (𝓝 (a z))) ∧
        ContinuousOn h (Ioo (-r₀) r₀) ∧ (StrictMonoOn h (Ioo (-r₀) r₀) ∨ StrictAntiOn h (Ioo (-r₀) r₀)) ∧
        (∀ x ∈ Ioo (-r₀) r₀, h x ∈ Ioo (0 : ℝ) 1 ∧ Φ x = z₀ + (α i (h x))⁻¹) ∧
        Tendsto g (𝓝[D] ξ) (𝓝 (Φ 0)) ∧
        (∀ δ > 0, ∃ t > 0, Φ '' halfDisk t ⊆ g '' (D ∩ ball ξ δ)) ∧
        ∀ r ∈ Ioc 0 r₀, (∃ δ > 0, g '' (D ∩ ball ξ δ) ⊆ Φ '' halfDisk r) ∧
          Tendsto (fun ζ => Function.invFunOn Φ (halfDisk r) (g ζ)) (𝓝[D] ξ) (𝓝 0) := by
  set V : Set Sph := connectedComponentIn (pt '' F)ᶜ pole with hV
  have hpt : Function.Injective pt := OnePoint.coe_injective
  -- the chart of the disc onto the complementary component
  have hlc : LocallyConnectedSpace (pt '' F : Set Sph) := by
    have e := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage F
    exact e.symm.isOpenEmbedding.locallyConnectedSpace
  obtain ⟨f, hf⟩ := IGBlueprint.Lib.SphereRiemann.exists_extended (F := pt '' F) (U := V)
    (hFk.image OnePoint.continuous_coe) (hFc.image _ OnePoint.continuous_coe.continuousOn)
    (hFn.image hpt) hlc
    ⟨pole, by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty x hx, rfl⟩
  have hfbij : BijOn f disc V := hf.1.2.2.1
  have hVo : IsOpen V := hf.1.2.1.1
  set G : ℂ → Sph := fun z => f (pt z) with hG
  have hdisc : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => mem_image_of_mem pt hz
  have hGV : ∀ z ∈ ball (0 : ℂ) 1, G z ∈ V := fun z hz => hfbij.mapsTo (hdisc z hz)
  have hGi : InjOn G (ball 0 1) := fun a ha b hb h => hpt (hfbij.injOn (hdisc a ha) (hdisc b hb) h)
  have hGc : ContinuousOn G (ball 0 1) := hf.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn hdisc
  set P : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ G z = pt 0} with hP
  have hPs : P.Subsingleton := fun a ha b hb => hGi ha.1 hb.1 (ha.2.trans hb.2.symm)
  set U : Set ℂ := ball 0 1 \ P with hU
  have hUo : IsOpen U := isOpen_ball.sdiff hPs.finite.isClosed
  -- the same chart read in `W`
  set Λ : Sph → ℂ := fun u => u.elim z₀ (fun v => z₀ + v⁻¹) with hΛ
  have hΛpt : ∀ v, Λ (pt v) = z₀ + v⁻¹ := fun _ => rfl
  have hfin : ∀ u : Sph, u ≠ pole → u = pt (value u) := by
    intro u hu
    induction u using OnePoint.rec with
    | infty => exact absurd rfl hu
    | coe v => rfl
  have hΛv : ∀ u : Sph, u ≠ pole → Λ u = z₀ + (value u)⁻¹ := fun u hu => by
    conv_lhs => rw [hfin u hu]
    rfl
  have hΛc : ∀ u : Sph, u ≠ pt 0 → ContinuousAt Λ u := by
    intro u hu
    induction u using OnePoint.rec with
    | infty =>
      refine OnePoint.continuousAt_infty'.2 ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have h := (tendsto_inv₀_cobounded (α := ℂ)).const_add z₀
      rw [add_zero] at h
      exact h
    | coe v =>
      refine OnePoint.continuousAt_coe.2 ?_
      have hv : v ≠ 0 := fun c => hu (by rw [c]; rfl)
      exact continuousAt_const.add (continuousAt_inv₀ hv)
  set φ : ℂ → ℂ := fun z => Λ (G z) with hφ
  have hv0 : ∀ z ∈ U, G z ≠ pole → value (G z) ≠ 0 := fun z hz h c =>
    hz.2 ⟨hz.1, by rw [hfin _ h, c]⟩
  have hφW : MapsTo φ U W := by
    intro z hz
    rw [hW]
    by_cases h : G z = pole
    · left
      show Λ (G z) = z₀
      rw [h]; rfl
    · right
      have e : φ z - z₀ = (value (G z))⁻¹ := by
        show Λ (G z) - z₀ = _
        rw [hΛv _ h, add_sub_cancel_left]
      rw [e, inv_inv, ← hfin _ h]
      exact hGV z hz.1
  have hφi : InjOn φ U := by
    intro a ha b hb h
    refine hGi ha.1 hb.1 ?_
    have key : ∀ c ∈ U, G c ≠ pole → φ c ≠ z₀ := by
      intro c hc hcp e
      have : Λ (G c) = z₀ := e
      rw [hΛv _ hcp, add_eq_left, inv_eq_zero] at this
      exact hv0 c hc hcp this
    have pol : ∀ c, G c = pole → φ c = z₀ := fun c hc => by
      show Λ (G c) = z₀
      rw [hc]; rfl
    by_cases h1 : G a = pole <;> by_cases h2 : G b = pole
    · rw [h1, h2]
    · exact absurd (h.symm.trans (pol a h1)) (key b hb h2)
    · exact absurd (h.trans (pol b h2)) (key a ha h1)
    · have : Λ (G a) = Λ (G b) := h
      rw [hΛv _ h1, hΛv _ h2, add_right_inj, inv_inj] at this
      rw [hfin _ h1, hfin _ h2, this]
  have hφs : SurjOn φ U W := by
    intro w hw
    rcases (hW w).1 hw with rfl | hw'
    · obtain ⟨x, ⟨a, ha, rfl⟩, hx⟩ := hfbij.surjOn (show pole ∈ V from
        mem_connectedComponentIn (by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty x hx))
      have hx' : G a = pole := hx
      refine ⟨a, ⟨ha, fun c => OnePoint.coe_ne_infty (0 : ℂ) (c.2.symm.trans hx')⟩, ?_⟩
      show Λ (G a) = _
      rw [hx']; rfl
    · by_cases he : w = z₀
      · subst he
        obtain ⟨x, ⟨a, ha, rfl⟩, hx⟩ := hfbij.surjOn (show pole ∈ V from
          mem_connectedComponentIn (by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty x hx))
        have hx' : G a = pole := hx
        refine ⟨a, ⟨ha, fun c => OnePoint.coe_ne_infty (0 : ℂ) (c.2.symm.trans hx')⟩, ?_⟩
        show Λ (G a) = _
        rw [hx']; rfl
      obtain ⟨x, ⟨a, ha, rfl⟩, hx⟩ := hfbij.surjOn hw'
      have hx' : G a = pt ((w - z₀)⁻¹) := hx
      have hne : (w - z₀)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 he)
      refine ⟨a, ⟨ha, fun c => hne (hpt (hx'.symm.trans c.2))⟩, ?_⟩
      show Λ (G a) = w
      rw [hx', hΛpt, inv_inv, add_sub_cancel]
  have hholo : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ pole → DifferentiableAt ℂ (localCoord f) z :=
    fun z hz h => hf.1.2.2.2.2 z (hdisc z hz) h
  have hinv : ∀ z ∈ U, G z ≠ pole → DifferentiableAt ℂ (fun w => z₀ + (localCoord f w)⁻¹) z := fun z hz h =>
    ((hholo z hz.1 h).inv (hv0 z hz h)).const_add z₀
  have hφeq : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ pole → φ =ᶠ[𝓝 z] fun w => z₀ + (localCoord f w)⁻¹ := by
    intro z hz h
    have hc := hGc.continuousAt (isOpen_ball.mem_nhds hz)
    filter_upwards [hc.eventually_ne h] with w hw
    exact hΛv _ hw
  have hφd : DifferentiableOn ℂ φ U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h : G z = pole
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [hUo.mem_nhds hz] with w hw hwz
        have hwp : G w ≠ pole := fun c => hwz (hGi hw.1 hz.1 (c.trans h.symm))
        exact (hinv w hw hwp).congr_of_eventuallyEq (hφeq w hw.1 hwp)
      · refine (hΛc (G z) ?_).comp (hGc.continuousAt (isOpen_ball.mem_nhds hz.1))
        rw [h]
        exact (OnePoint.coe_ne_infty (0 : ℂ)).symm
    · exact (hinv z hz h).congr_of_eventuallyEq (hφeq z hz.1 h)
  -- the automorphism of the disc between the two charts
  obtain ⟨Q, hQ, hDQ⟩ : ∃ Q : Set ℂ, Q.Subsingleton ∧ D = ball 0 1 \ Q := by
    rcases hD with h | h
    · exact ⟨∅, subsingleton_empty, by rw [h, sdiff_empty]⟩
    · exact ⟨{0}, subsingleton_singleton, h⟩
  have hDo : IsOpen D := by rw [hDQ]; exact isOpen_ball.sdiff hQ.finite.isClosed
  have hgW : g '' D = W := hg.2.image_eq
  have hφW' : φ '' U = W := (BijOn.mk hφW hφi hφs).image_eq
  set R : ℂ → ℂ := Function.invFunOn φ U ∘ g with hR
  set S : ℂ → ℂ := Function.invFunOn g D ∘ φ with hS
  have hRm : MapsTo R D U := fun x hx => Function.invFunOn_mem (hφs (hg.2.mapsTo hx))
  have hφR : ∀ x ∈ D, φ (R x) = g x := fun x hx => Function.invFunOn_eq (hφs (hg.2.mapsTo hx))
  have hSm : MapsTo S U D := fun y hy => Function.invFunOn_mem (hg.2.surjOn (hφW hy))
  have hgS : ∀ y ∈ U, g (S y) = φ y := fun y hy => Function.invFunOn_eq (hg.2.surjOn (hφW hy))
  have hRd : DifferentiableOn ℂ R D := by
    have h := IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hUo hφd hφi
    rw [hφW'] at h
    exact h.comp hg.1 hg.2.mapsTo
  have hSd : DifferentiableOn ℂ S U := by
    have h := IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hDo hg.1 hg.2.injOn
    rw [hgW] at h
    exact h.comp hφd hφW
  obtain ⟨H, hH, hHR⟩ := conformal_punct hPs hQ (R := R) (S := S) (hDQ ▸ hRd) hSd (hDQ ▸ hRm) (hDQ ▸ hSm)
    (fun x hx => by
      rw [← hDQ] at hx
      exact hg.2.injOn (hSm (hRm hx)) hx (by rw [hgS _ (hRm hx), hφR x hx]))
    (fun y hy => hφi (hRm (hSm hy)) hy (by rw [hφR _ (hSm hy), hgS y hy]))
  rw [← hDQ] at hHR
  have hDb : D ⊆ ball 0 1 := by rw [hDQ]; exact sdiff_subset
  -- its extension to the closed disc
  have hfr : LocallyConnectedSpace (frontier (ball (0 : ℂ) 1)) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    have h : LocallyConnectedSpace Circle :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
        Circle.exp.continuous Circle.exp_surjective |>.locallyConnectedSpace
    exact h
  obtain ⟨hEH, hEc, hEm⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball isOpen_ball isBounded_ball hfr hH
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hEm
  set E := extendFrom (ball (0 : ℂ) 1) H with hE
  have hEcl : MapsTo E (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · rw [hEH (mem_ball_zero_iff.2 h)]
      exact ball_subset_closedBall (hH.2.mapsTo (mem_ball_zero_iff.2 h))
    · exact sphere_subset_closedBall (hEm (mem_sphere_zero_iff_norm.2 h))
  have hclo : ∀ z ∈ closedBall (0 : ℂ) 1, pt z ∈ closure disc := by
    intro z hz
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt hz)
  set f' : Sph → Sph := fun x => f (pt (E (value x))) with hf'
  have hf'pt : ∀ z, f' (pt z) = G (E z) := fun _ => rfl
  have hf'H : ∀ z ∈ ball (0 : ℂ) 1, f' (pt z) = G (H z) := fun z hz => by rw [hf'pt, hEH hz]
  have hf'c : ContinuousOn f' (closure disc) := by
    have hv : ContinuousOn value (closure disc) := by
      intro x hx
      obtain ⟨z, -, rfl⟩ := IGBlueprint.Lib.SphereRiemann.closure_disc_subset hx
      exact (IGBlueprint.Lib.SphereRiemann.continuousAt_value z).continuousWithinAt
    have hvm : MapsTo value (closure disc) (closedBall 0 1) := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := IGBlueprint.Lib.SphereRiemann.closure_disc_subset hx
      exact hz
    exact hf.2.comp (OnePoint.continuous_coe.comp_continuousOn (hEc.comp hv hvm))
      fun x hx => hclo _ (hEcl (hvm hx))
  have hf'ext : Extended f' disc V := by
    refine ⟨⟨hf.1.1, hf.1.2.1, ⟨?_, ?_, ?_⟩, hf'c.mono subset_closure, ?_⟩, hf'c⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hf'H z hz]
      exact hGV _ (hH.2.mapsTo hz)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      rw [hf'H a ha, hf'H b hb] at h
      exact congrArg pt (hH.2.injOn ha hb (hGi (hH.2.mapsTo ha) (hH.2.mapsTo hb) h))
    · intro y hy
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hfbij.surjOn hy
      obtain ⟨b, hb, rfl⟩ := hH.2.surjOn ha
      exact ⟨pt b, hdisc b hb, hf'H b hb⟩
    · intro z hz hp
      obtain ⟨w, hw, hwz⟩ := hz
      obtain rfl : w = z := hpt hwz
      rw [hf'H w hw] at hp
      have h1 : localCoord f' =ᶠ[𝓝 w] localCoord f ∘ H := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy
        show value (f' (pt y)) = value (f (pt (H y)))
        rw [hf'H y hy]
      exact ((hholo _ (hH.2.mapsTo hw) hp).comp w
        (hH.1.differentiableAt (isOpen_ball.mem_nhds hw))).congr_of_eventuallyEq h1
  -- its boundary values
  have hcpt : ∀ t : ℝ, cis t ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (IGBlueprint.Lib.ArcNonconstancy.norm_cis t)
  have hfront : ∀ t : ℝ, f' (cpt t) ∈ frontier V := fun t =>
    IGBlueprint.Lib.ArcNonconstancy.mapsTo_frontier hf (mem_image_of_mem pt (hEm (hcpt t)))
  have hnV : ∀ t : ℝ, f' (cpt t) ∉ V := fun t h => by
    have := (hfront t).2
    rw [hVo.interior_eq] at this
    exact this h
  set β : ℝ → ℂ := fun t => value (f' (cpt t)) with hβdef
  have hβcov : ∀ t, ∃ i, β t ∈ α i '' Icc 0 1 ∧ f' (cpt t) = pt (β t) := by
    intro t
    obtain ⟨v, hv, e⟩ := hcov (hfront t)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    have eβ : β t = v := by
      show value (f' (cpt t)) = v
      rw [← e]; rfl
    exact ⟨i, eβ ▸ hi, by rw [eβ, e]⟩
  have hβ : ∀ t, f' (cpt t) = pt (β t) := fun t => (hβcov t).choose_spec.2
  have hβc : Continuous β := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : Continuous fun s : ℝ => f' (cpt s) :=
      hf'c.comp_continuous IGBlueprint.Lib.ArcNonconstancy.continuous_cpt
        fun s => hclo _ (sphere_subset_closedBall (hcpt s))
    have h2 : ContinuousAt value (f' (cpt t)) := by
      rw [hβ t]; exact IGBlueprint.Lib.SphereRiemann.continuousAt_value _
    exact ContinuousAt.comp (g := value) (f := fun s : ℝ => f' (cpt s)) h2 (h1.continuousAt (x := t))
  obtain ⟨Q₁, hQ₁, harc⟩ := one_arc_apart hf'ext hβ hβc α hαc hαi hout (fun t => (hβcov t).imp fun _ h => h.1) hap
  refine ⟨cis '' Q₁, hQ₁.image _, fun ξ hξ hξQ => ?_⟩
  -- the angle of `ξ`
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico 0 (2 * π), cis t = ξ := by
    refine ⟨toIcoMod Real.two_pi_pos 0 ξ.arg, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 ξ.arg, ?_⟩
    have h1 : cis ξ.arg = ξ := by
      have := Complex.norm_mul_exp_arg_mul_I ξ
      rw [mem_sphere_zero_iff_norm.1 hξ, Complex.ofReal_one, one_mul] at this
      exact this
    refine Eq.trans ?_ h1
    rw [toIcoMod]
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-toIcoDiv Real.two_pi_pos 0 ξ.arg, by push_cast [zsmul_eq_mul]; ring⟩
  obtain ⟨δ, hδ, i, h, hhc, hhm, hh⟩ := harc t ht fun c => hξQ (mem_image_of_mem _ c)
  -- the half disc
  set M : ℂ → ℂ := fun z => cis t * Complex.exp (z * Complex.I) with hM
  have hMc : Continuous M := by fun_prop
  have hMd : Differentiable ℂ M := by fun_prop
  have hMn : ∀ z : ℂ, ‖M z‖ = Real.exp (-z.im) := fun z => by
    show ‖cis t * Complex.exp (z * Complex.I)‖ = _
    rw [norm_mul, mem_sphere_zero_iff_norm.1 (hcpt t), one_mul, Complex.norm_exp, Complex.mul_I_re]
  have hMcl : ∀ z : ℂ, 0 ≤ z.im → M z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, hMn, Real.exp_le_one_iff]; linarith
  have hMb : ∀ z : ℂ, 0 < z.im → M z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, hMn, Real.exp_lt_one_iff]; linarith
  have hMr : ∀ x : ℝ, pt (M x) = cpt (t + x) := fun x => by
    show pt (cis t * cis x) = pt (cis (t + x))
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  set N : ℂ → Sph := fun z => f' (pt (M z)) with hN
  have hNc : ContinuousOn N {z | 0 ≤ z.im} :=
    hf'c.comp (OnePoint.continuous_coe.comp hMc).continuousOn fun z hz => hclo _ (hMcl z hz)
  have hN0 : N 0 = pt (β t) := by
    have := hMr 0
    rw [Complex.ofReal_zero, add_zero] at this
    show f' (pt (M 0)) = _
    rw [this, hβ]
  have hreal : ∀ x : ℝ, x ∈ Ioo (-δ) δ → h (t + x) ∈ Ioo (0 : ℝ) 1 ∧ α i (h (t + x)) = β (t + x) := fun x hx =>
    hh _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hβ0 : β t ≠ 0 := by
    have := hreal 0 ⟨by linarith, hδ⟩
    rw [add_zero] at this
    rw [← this.2]
    exact hα0 i _ this.1
  obtain ⟨r₁, hr₁, hr₁δ, hr₁1, hgood⟩ : ∃ r₁ > 0, r₁ ≤ δ ∧ r₁ ≤ 1 ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ r₁ → N z ≠ pole ∧ N z ≠ pt 0 := by
    have hO : IsOpen ({pole, pt 0}ᶜ : Set Sph) := (Set.toFinite _).isClosed.isOpen_compl
    have h0 : N 0 ∈ ({pole, pt 0}ᶜ : Set Sph) := by
      rw [hN0]
      rintro (c | c)
      · exact OnePoint.coe_ne_infty (β t) c
      · exact hβ0 (hpt c)
    have h1 := (hNc 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)).preimage_mem_nhdsWithin (hO.mem_nhds h0)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (ε / 2) (min δ 1), lt_min (half_pos hε) (lt_min hδ one_pos),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), fun z hz hzn => ?_⟩
    have h3 := h2 ⟨mem_ball_zero_iff.2 (hzn.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))), hz⟩
    exact ⟨fun c => h3 (Or.inl c), fun c => h3 (Or.inr c)⟩
  set Φ : ℂ → ℂ := fun z => Λ (N z) with hΦ
  have hcl : ∀ z ∈ closure (halfDisk r₁), 0 ≤ z.im ∧ ‖z‖ ≤ r₁ := by
    intro z hz
    refine closure_minimal (t := {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ r₁}) (fun w hw => ?_)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const)) hz
    exact ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩
  have hΦc : ContinuousOn Φ (closure (halfDisk r₁)) := fun z hz =>
    (hΛc _ (hgood z (hcl z hz).1 (hcl z hz).2).2).comp_continuousWithinAt
      ((hNc z (hcl z hz).1).mono fun w hw => (hcl w hw).1)
  have hΦv : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ r₁ → Φ z = z₀ + (value (N z))⁻¹ := fun z h1 h2 =>
    hΛv _ (hgood z h1 h2).1
  have hNint : ∀ z : ℂ, 0 < z.im → N z = G (H (M z)) := fun z hz => hf'H _ (hMb z hz)
  have hNV : ∀ z : ℂ, 0 < z.im → N z ∈ V := fun z hz => by
    rw [hNint z hz]; exact hGV _ (hH.2.mapsTo (hMb z hz))
  have hNr : ∀ z : ℂ, z.im = 0 → N z = f' (cpt (t + z.re)) := fun z hz => by
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
    show f' (pt (M z)) = _
    conv_lhs => rw [e]
    rw [hMr]
  have hre : ∀ z : ℂ, ‖z‖ < r₁ → z.re ∈ Ioo (-δ) δ := fun z hz =>
    abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (hz.trans_le hr₁δ))
  have hmem : ∀ x : ℝ, x ∈ Ioo (-δ) δ → t + x ∈ Ioo (t - δ) (t + δ) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hNi : ∀ a b : ℂ, 0 ≤ a.im → ‖a‖ ≤ r₁ → 0 ≤ b.im → ‖b‖ ≤ r₁ → (a.im = 0 → ‖a‖ < r₁) →
      (b.im = 0 → ‖b‖ < r₁) → N a = N b → a = b := by
    intro a b ha han hb hbn har hbr e
    rcases ha.eq_or_lt with ha0 | ha0 <;> rcases hb.eq_or_lt with hb0 | hb0
    · have ra := hre a (har ha0.symm)
      have rb := hre b (hbr hb0.symm)
      rw [hNr a ha0.symm, hNr b hb0.symm, hβ, hβ] at e
      have e1 : α i (h (t + a.re)) = α i (h (t + b.re)) := by
        rw [(hreal _ ra).2, (hreal _ rb).2]; exact hpt e
      have e2 := hαi i (Ioo_subset_Icc_self (hreal _ ra).1) (Ioo_subset_Icc_self (hreal _ rb).1) e1
      have e3 : t + a.re = t + b.re := by
        rcases hhm with m | m
        · exact m.injOn (hmem _ ra) (hmem _ rb) e2
        · exact m.injOn (hmem _ ra) (hmem _ rb) e2
      exact Complex.ext (by linarith) (ha0.symm.trans hb0)
    · exact absurd (e ▸ hNV b hb0) (by rw [hNr a ha0.symm]; exact hnV _)
    · exact absurd (e.symm ▸ hNV a ha0) (by rw [hNr b hb0.symm]; exact hnV _)
    · rw [hNint a ha0, hNint b hb0] at e
      have e1 : M a = M b := hH.2.injOn (hMb a ha0) (hMb b hb0)
        (hGi (hH.2.mapsTo (hMb a ha0)) (hH.2.mapsTo (hMb b hb0)) e)
      have e2 : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) e1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e2
      have e3 : a - b = n * (2 * π) := by
        have : (a - b - n * (2 * π)) * Complex.I = 0 := by
          rw [sub_mul, sub_mul, hn]; ring
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right Complex.I_ne_zero)
      have e4 : ‖a - b‖ < 2 * π := by
        have := norm_sub_le a b
        linarith [Real.pi_gt_three]
      have n0 : n = 0 := by
        rw [e3, norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le] at e4
        have : |(n : ℝ)| < 1 := by
          by_contra c
          exact absurd e4 (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 c)))
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [n0, Int.cast_zero, zero_mul, sub_eq_zero] at e3
      exact e3
  -- the closure of the half disc has points on the circle of radius `r₁`, so injectivity is used on the half
  set r₂ : ℝ := r₁ / 2 with hr₂
  have hr₂0 : 0 < r₂ := half_pos hr₁
  have hr₂1 : r₂ < r₁ := half_lt_self hr₁
  have hcl₂ : ∀ z ∈ closure (halfDisk r₂), 0 ≤ z.im ∧ ‖z‖ < r₁ := by
    intro z hz
    have : z ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ r₂} :=
      closure_minimal (t := {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ r₂}) (fun w hw => ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩)
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le continuous_norm continuous_const)) hz
    exact ⟨this.1, this.2.trans_lt hr₂1⟩
  have hsub : closure (halfDisk r₂) ⊆ closure (halfDisk r₁) := fun z hz =>
    IGBlueprint.Lib.N27_6Fin.mem_clHalf (hcl₂ z hz).1 (hcl₂ z hz).2
  have hΦi : InjOn Φ (closure (halfDisk r₂)) := by
    intro a ha b hb e
    obtain ⟨a1, a2⟩ := hcl₂ a ha
    obtain ⟨b1, b2⟩ := hcl₂ b hb
    rw [hΦv a a1 a2.le, hΦv b b1 b2.le, add_right_inj, inv_inj] at e
    refine hNi a b a1 a2.le b1 b2.le (fun _ => a2) (fun _ => b2) ?_
    rw [hfin _ (hgood a a1 a2.le).1, hfin _ (hgood b b1 b2.le).1, e]
  have hΦd : DifferentiableOn ℂ Φ (halfDisk r₂) := by
    intro z hz
    have hz1 : 0 < z.im := hz.1
    have hz2 : ‖z‖ < r₁ := (mem_ball_zero_iff.1 hz.2).trans hr₂1
    have hNp : G (H (M z)) ≠ pole := hNint z hz1 ▸ (hgood z hz1.le hz2.le).1
    have hN0' : value (G (H (M z))) ≠ 0 := by
      intro c
      exact (hNint z hz1 ▸ (hgood z hz1.le hz2.le).2) (by rw [hfin _ hNp, c])
    have hHM : DifferentiableAt ℂ (fun w => H (M w)) z :=
      (hH.1.differentiableAt (isOpen_ball.mem_nhds (hMb z hz1))).comp z (hMd z)
    have h3 : DifferentiableAt ℂ (fun w => localCoord f (H (M w))) z :=
      DifferentiableAt.comp (g := localCoord f) (f := fun w => H (M w)) z
        (hholo _ (hH.2.mapsTo (hMb z hz1)) hNp) hHM
    have h1 : DifferentiableAt ℂ (fun w => z₀ + (localCoord f (H (M w)))⁻¹) z :=
      (h3.inv (show localCoord f (H (M z)) ≠ 0 from hN0')).const_add z₀
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    have h2 : ∀ᶠ w in 𝓝 z, 0 < w.im ∧ ‖w‖ < r₁ :=
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz1, hz2⟩
    filter_upwards [h2] with w hw
    rw [hΦv w hw.1.le hw.2.le, hNint w hw.1]
    rfl
  -- the lift of the secants
  have ho : IsOpen (halfDisk r₂) := IGBlueprint.Lib.N26_2.isOpen_halfDisk r₂
  have hcv : Convex ℝ (halfDisk r₂) :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)
  have hz₁ : ((r₂ / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk r₂ := by
    refine ⟨?_, ?_⟩
    · show 0 < (((r₂ / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using half_pos hr₂0
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr₂0),
        Complex.norm_I, mul_one]
      linarith
  obtain ⟨L, hL⟩ := IGBlueprint.Lib.N27_2.lift_convex ho hcv hz₁ (hΦc.mono hsub) hΦi hΦd
  obtain ⟨a, -, ha⟩ := IGBlueprint.Lib.N27_6Fin.diag_lift ho hΦd (hΦi.mono subset_closure)
    (IGBlueprint.Lib.N27_3Fin.pairLift_mono hL subset_closure)
  set r₀ : ℝ := r₂ / 2 with hr₀
  have hr₀0 : 0 < r₀ := half_pos hr₂0
  have hr₀2 : r₀ < r₂ := half_lt_self hr₂0
  have hbase : base r₀ ⊆ closure (halfDisk r₂) := fun z hz =>
    IGBlueprint.Lib.N27_6Fin.mem_clHalf hz.1 (hz.2.trans hr₀2)
  have hxr : ∀ x ∈ Ioo (-r₀) r₀, x ∈ Ioo (-δ) δ := fun x hx => by
    have : r₀ ≤ δ := by linarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hhalf : ∀ r, r ≤ r₀ → halfDisk r ⊆ halfDisk r₂ := fun r hr =>
    inter_subset_inter_right _ (ball_subset_ball (by linarith))
  refine ⟨i, r₀, hr₀0, Φ, fun x => h (t + x), L, a, hΦc.mono (hbase.trans hsub), hΦi.mono hbase,
    hΦd.mono (hhalf _ le_rfl), ?_, IGBlueprint.Lib.N27_3Fin.pairLift_mono hL hbase,
    fun z hz => ha z (hhalf _ le_rfl hz), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz1 : 0 < z.im := hz.1
    have hz2 : ‖z‖ ≤ r₁ := by
      have := mem_ball_zero_iff.1 hz.2
      linarith
    have hne := (hgood z hz1.le hz2).1
    rw [hW]
    right
    rw [hΦv z hz1.le hz2, add_sub_cancel_left, inv_inv, ← hfin _ hne]
    exact hNV z hz1
  · refine hhc.comp (by fun_prop) fun x hx => hmem x (hxr x hx)
  · rcases hhm with m | m
    · exact Or.inl fun x hx y hy hxy => m (hmem x (hxr x hx)) (hmem y (hxr y hy)) (by linarith)
    · exact Or.inr fun x hx y hy hxy => m (hmem x (hxr x hx)) (hmem y (hxr y hy)) (by linarith)
  · intro x hx
    refine ⟨(hreal x (hxr x hx)).1, ?_⟩
    have hxn : ‖(x : ℂ)‖ ≤ r₁ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_lt.2 ⟨hx.1, hx.2⟩
      linarith
    rw [hΦv x (by simp) hxn, hNr x (Complex.ofReal_im x), Complex.ofReal_re, (hreal x (hxr x hx)).2]
  -- the limit at `ξ`
  have hM0 : M 0 = cis t := by
    show cis t * Complex.exp (0 * Complex.I) = cis t
    rw [zero_mul, Complex.exp_zero, mul_one]
  have hgΦ : ∀ ζ ∈ D, g ζ = Λ (f' (pt ζ)) := fun ζ hζ => by
    rw [hf'H ζ (hDb hζ), ← hφR ζ hζ, hHR hζ]
  have hlim : Tendsto g (𝓝[D] (cis t)) (𝓝 (Φ 0)) := by
    have h1 : ContinuousWithinAt (fun ζ => f' (pt ζ)) D (cis t) := by
      have h2 := hf'c (pt (cis t)) (hclo _ (sphere_subset_closedBall (hcpt t)))
      exact h2.comp OnePoint.continuous_coe.continuousWithinAt
        fun ζ hζ => hclo _ (ball_subset_closedBall (hDb hζ))
    have h3 : f' (pt (cis t)) = N 0 := by
      show _ = f' (pt (M 0))
      rw [hM0]
    have h4 : ContinuousAt Λ (f' (pt (cis t))) := by
      rw [h3]
      exact hΛc _ (hgood 0 (by simp) (by simpa using hr₁.le)).2
    have h5 := h4.tendsto.comp h1.tendsto
    rw [h3] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (hgΦ ζ hζ).symm
  have himg : ∀ ε > 0, ∃ s > 0, Φ '' halfDisk s ⊆ g '' (D ∩ ball (cis t) ε) := by
    intro ε hε
    have h1 := hMc.continuousAt.preimage_mem_nhds (x := 0)
      (show ball (cis t) ε ∈ 𝓝 (M 0) by rw [hM0]; exact ball_mem_nhds _ hε)
    obtain ⟨s, hs, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨s, hs, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : 0 < z.im := hz.1
    have hzD : M z ∈ D := by
      rcases hD with h | h <;> rw [h]
      · exact hMb z hz1
      · exact ⟨hMb z hz1, mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)⟩
    exact ⟨M z, ⟨hzD, h2 hz.2⟩, hgΦ _ hzD⟩
  refine ⟨hlim, himg, fun r hr => ?_⟩
  -- the point at `g ζ`
  set m : ℂ → ℂ := fun ζ => -Complex.I * Complex.log (ζ / cis t) with hm
  have hcis : cis t ≠ 0 := Complex.exp_ne_zero _
  have hm0 : m (cis t) = 0 := by
    show -Complex.I * Complex.log (cis t / cis t) = 0
    rw [div_self hcis, Complex.log_one, mul_zero]
  have hmc : ContinuousAt m (cis t) := by
    refine continuousAt_const.mul (ContinuousAt.clog (continuousAt_id.div_const _) ?_)
    show cis t / cis t ∈ Complex.slitPlane
    rw [div_self hcis]
    exact Complex.one_mem_slitPlane
  have hmt : Tendsto m (𝓝[D] (cis t)) (𝓝 0) := by
    have := hmc.tendsto
    rw [hm0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ζ in 𝓝[D] (cis t), m ζ ∈ halfDisk r ∧ Φ (m ζ) = g ζ := by
    have h1 : ∀ᶠ ζ in 𝓝 (cis t), ζ ≠ 0 := eventually_ne_nhds hcis
    filter_upwards [hmt (ball_mem_nhds (0 : ℂ) hr.1), h1.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with ζ hζr hζ0 hζD
    have hζb := hDb hζD
    have him : 0 < (m ζ).im := by
      have e : (m ζ).im = -Real.log ‖ζ‖ := by
        show (-Complex.I * Complex.log (ζ / cis t)).im = _
        rw [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.log_re, norm_div,
          mem_sphere_zero_iff_norm.1 (hcpt t), div_one]
      rw [e, neg_pos]
      exact Real.log_neg (norm_pos_iff.2 hζ0) (mem_ball_zero_iff.1 hζb)
    have hMm : M (m ζ) = ζ := by
      show cis t * Complex.exp (-Complex.I * Complex.log (ζ / cis t) * Complex.I) = ζ
      have e : -Complex.I * Complex.log (ζ / cis t) * Complex.I = Complex.log (ζ / cis t) := by
        linear_combination (-Complex.log (ζ / cis t)) * Complex.I_mul_I
      rw [e, Complex.exp_log (div_ne_zero hζ0 hcis), mul_div_cancel₀ _ hcis]
    refine ⟨⟨him, hζr⟩, ?_⟩
    show Λ (f' (pt (M (m ζ)))) = g ζ
    rw [hMm, hgΦ ζ hζD]
  constructor
  · obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨ζ, ⟨hζD, hζ⟩, rfl⟩
    have h2 := h1 ⟨hζ, hζD⟩
    exact ⟨m ζ, h2.1, h2.2⟩
  · have hinj : InjOn Φ (halfDisk r) := hΦi.mono ((hhalf r hr.2).trans subset_closure)
    refine hmt.congr' ?_
    filter_upwards [hev] with ζ hζ
    rw [← hζ.2, hinj.leftInvOn_invFunOn hζ.1]

end IGBlueprint.PrintedIV.OneSidedCore
