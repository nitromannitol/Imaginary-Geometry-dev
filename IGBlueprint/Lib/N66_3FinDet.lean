import IGBlueprint.Lib.N66_3FinMid
import IGBlueprint.Lib.N66_3FinOut

/-!
# Node 66.3: the mean of a cell given the banks and the past

`Frm`: the facts on one cell at one time. `Frm.fe`: the field of the cell has the tested force mean of the half path, with an integer multiple of
`K - 4` at the edges.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_4Fin (Kf Bv)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf bR)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N43_5Fin (word)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck)
open IGBlueprint.Lib.N33_1Fin (dh dh_mem)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The angle of the chart of the past is a lift. -/
theorem fi_lift {X : HalfPath} (ha : X.valid) (t : ℝ≥0) : Lift H (Fi X t) fun y => -N29_8Fin.al X t y := by
  refine ⟨((Complex.continuous_im.comp_continuousOn (N29_8Fin.alc_diff ha t).continuousOn).neg : ContinuousOn (fun y => -N29_8Fin.al X t y) H), fun y hy => ?_⟩
  rw [← N29_8Fin.exp_alc ha hy]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (Complex.exp (-N29_8Fin.alc X t y))]
  have h2 : Complex.exp (-N29_8Fin.alc X t y) = ‖Complex.exp (-N29_8Fin.alc X t y)‖ * cis (-N29_8Fin.al X t y) := by
    rw [Complex.norm_exp]
    unfold cis N29_8Fin.al
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (-N29_8Fin.alc X t y)]
    rw [Complex.neg_im]
  rw [Complex.norm_mul_exp_arg_mul_I]; exact h2

/-- **The facts on one cell at one time.** `ρ`, `a`: the chart of the cell and its angle. `A`: the part of the half-plane which the banks leave open.
`T`, `R`, `M`: the means given the banks, given the past, given both. `d`: the circular word after the past. `G`: the inclusion of the
half-plane of the cell in the disc behind the past. `O`: the part which the past leaves open. -/
structure Frm (K : ℝ) (w v : Word) (u : ℂ) (ρ : ℂ → ℂ) (a : ℂ → ℝ) (A O S : Set ℂ) (d : CircleWord) (Θ : Angle) (s : ℝ≥0) (T R M : HField)
    (X : HalfPath) (t : ℝ≥0) (G : ℂ → ℂ) (W : ℝ) : Prop where
  pos : 0 < K
  ord : w.ordered
  leg : v.legal
  conf : Conf ρ
  lift : Lift H ρ a
  openA : IsOpen A
  subA : A ⊆ H
  comp : IsComp A (ρ '' H)
  openO : IsOpen O
  subO : O ⊆ H
  compO : IsComp O (Od u Θ s)
  offS : H \ S = A ∩ O
  harmT : HarmonicDist T A
  harmR : HarmonicDist R O
  harmM : HarmonicDist M (H \ S)
  grow : N43_5Fin.Grows S M
  oddT : inheritsOn A (H \ S) T M
  oddR : inheritsOn O (H \ S) R M
  bdry : ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, Tendsto (word ρ a (chi K) T) (𝓝[H] (x : ℂ)) (𝓝 (v.heights K x))
  total : d.total = K - 6
  some : Nonempty d.Idx
  gaps : ∀ i, d.v i ∈ Ioo d.w (d.w + 2 * π)
  ck : Ck u Θ s
  rad : ∀ p ∈ D, hvalue R (dh u (radialInv Θ s p)) = d.harmonic K (w.diskConstant K u) p + chi K * dA Θ s p
  val : X.valid
  open' : ρ '' (H \ Kf X t) = ρ '' H ∩ Od u Θ s
  mem : W ∈ Icc (X.edge .left t) (X.edge .right t)
  cont : ContinuousOn G {z | 0 ≤ z.im}
  diff : DifferentiableOn ℂ G H
  maps : MapsTo G H D
  incl : ∀ y ∈ H, ρ (Fi X t y) = dh u (radialInv Θ s (G y))
  circ : ∀ y ∈ Ioo (X.edge .left t) (X.edge .right t), G y ∈ circle
  tip : G W = cis d.w
  free : ∀ i, ∀ y ∈ Ioo (X.edge .left t) (X.edge .right t), G y ≠ cis (d.v i)

variable {K : ℝ} {w v : Word} {u : ℂ} {ρ : ℂ → ℂ} {a : ℂ → ℝ} {A O S : Set ℂ} {d : CircleWord} {Θ : Angle} {s : ℝ≥0} {T R M : HField}
    {X : HalfPath} {t : ℝ≥0} {G : ℂ → ℂ} {W : ℝ}

namespace Frm
variable (h : Frm K w v u ρ a A O S d Θ s T R M X t G W)
include h

theorem isOpenB : IsOpen (H \ S) := by rw [h.offS]; exact h.openA.inter h.openO

theorem bijF : IsConformalBijection (ρ ∘ Fi X t) H (ρ '' (H \ Kf X t)) := by
  have hF := Fi_conf h.val t
  exact ⟨h.conf.hol.comp hF.1 fun y hy => (hF.2.mapsTo hy).1, fun y hy => ⟨_, hF.2.mapsTo hy, rfl⟩,
    fun y hy z hz e => hF.2.injOn hy hz (h.conf.inj (hF.2.mapsTo hy).1 (hF.2.mapsTo hz).1 e),
    fun _ ⟨z, hz, e⟩ => by obtain ⟨y, hy, rfl⟩ := hF.2.surjOn hz; exact ⟨y, hy, e⟩⟩

theorem compV : IsComp (H \ S) (ρ '' (H \ Kf X t)) := by
  have hb := h.bijF
  have hc : IsConnected (ρ '' (H \ Kf X t)) := by
    rw [← hb.2.image_eq]
    exact ⟨⟨_, ⟨Complex.I, show (0:ℝ) < Complex.I.im by simp, rfl⟩⟩, ((convex_halfSpace_im_gt 0).isPreconnected).image _ hb.1.continuousOn⟩
  obtain ⟨z, hz⟩ := hc.1
  have hsub : ρ '' (H \ Kf X t) ⊆ H \ S := by
    rw [h.open', h.offS]; exact inter_subset_inter (SphereTopology.isComp_subset h.comp) (SphereTopology.isComp_subset h.compO)
  refine ⟨z, hsub hz, Subset.antisymm (hc.2.subset_connectedComponentIn hz hsub) fun y hy => ?_⟩
  rw [h.open']
  have hz2 : z ∈ ρ '' H ∩ Od u Θ s := h.open' ▸ hz
  constructor
  · obtain ⟨p, hp, e⟩ := h.comp
    have hz' : z ∈ connectedComponentIn A p := e ▸ hz2.1
    rw [e, connectedComponentIn_eq hz']
    exact connectedComponentIn_mono z (h.offS ▸ inter_subset_left) hy
  · obtain ⟨p, hp, e⟩ := h.compO
    have hz' : z ∈ connectedComponentIn O p := e ▸ hz2.2
    rw [e, connectedComponentIn_eq hz']
    exact connectedComponentIn_mono z (h.offS ▸ inter_subset_right) hy

theorem liftF : Lift H (ρ ∘ Fi X t) (Ta X t a) :=
  N6_4Fin.lift_comp QuantumZipper.isOpen_H h.conf.hol (Fi_conf h.val t).1 (fun _ hy => ((Fi_conf h.val t).2.mapsTo hy).1) h.lift (fi_lift h.val t)

theorem subV : ρ '' (H \ Kf X t) ⊆ H \ S := SphereTopology.isComp_subset h.compV

/-- **There is a number of the frame.** -/
theorem lim : ∃ n : ℤ, Lm K (word (ρ ∘ Fi X t) (Ta X t a) (chi K) R) (X.edge .left t) (X.edge .right t) W n :=
  mid_ex h.pos h.ord h.total h.some h.gaps h.ck h.liftF h.rad h.cont h.diff h.maps (fun y hy => h.incl y hy) h.circ h.mem h.tip h.free

/-- **The mean of the field of the cell**, for each number of the frame. -/
theorem fe {n : ℤ} (hn : Lm K (word (ρ ∘ Fi X t) (Ta X t a) (chi K) R) (X.edge .left t) (X.edge .right t) W n) {φ : HTest} (hφ : X.survives φ t) :
    coordField hWin ρ a (chi K) M φ = N48_3Fin.Fe X K v (bR K v) t W (((-n : ℤ) : ℝ) * (K - 4)) φ := by
  have hBA : H \ S ⊆ A := h.offS ▸ inter_subset_left
  have hBO : H \ S ⊆ O := h.offS ▸ inter_subset_right
  have hVB := h.subV
  have hρ : IsConformalBijection ρ H (ρ '' H) := ⟨h.conf.hol, fun z hz => ⟨z, hz, rfl⟩, h.conf.inj, fun _ hz => hz⟩
  have h1 := mid_tr h.ck h.openO h.subO h.compO h.isOpenB hBO h.harmR h.harmM h.oddR hVB h.bijF h.cont h.maps (fun y hy => h.incl y hy) h.circ hn
  obtain ⟨E, hE, h2⟩ := h.bdry
  have h3 := mean_shift (t := t) (c := n * ((K - 4) * lam K)) h.val h.leg h.isOpenB h.compV h.bijF h.liftF h.harmM h.grow h.mem
    (E₁ := Bv X t '' E) (E₂ := {W}) (hE.image _) (finite_singleton W) (fun d y hy hyd => ?_) (fun y hy hyW => h1 y hy hyW)
  · have hsub : ρ '' X.exterior t ⊆ H \ S := by rw [N29_4Fin.ext_eq h.val]; exact hVB
    rw [cell_tested h.pos h.conf h.lift h.val h.isOpenB sdiff_subset h.harmM hsub h3 hφ]
    congr 1
    have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 h.pos).ne'
    have hπ := Real.pi_ne_zero
    show -(n * ((K - 4) * (π / Real.sqrt K)) * Real.sqrt K / π) = _
    push_cast; field_simp
  · obtain ⟨x, a1, a2, a3⟩ := outer_lim (χ := chi K) (a := a) h.val h.openA h.subA h.isOpenB hBA h.harmT h.harmM h.oddT h.comp hρ hVB h.bijF hyd
    exact ⟨x, a1, a2, a3 _ (h2 x fun hx => hy ⟨x, hx, a2.symm⟩)⟩

/-- The covariance on the open side is the covariance of the half path. -/
theorem cov {φ : HTest} (hφ : X.survives φ t) : greenCov (H ∩ ρ ⁻¹' (H \ S)) φ φ = greenCov (X.exterior t) φ φ := by
  have hb := h.conf
  have e : IsComp (H ∩ ρ ⁻¹' (H \ S)) (X.exterior t) := by
    rw [N29_4Fin.ext_eq h.val]
    have hc := h.compV
    have hsub : H \ Kf X t ⊆ H ∩ ρ ⁻¹' (H \ S) := fun z hz => ⟨hz.1, h.subV ⟨z, hz, rfl⟩⟩
    have hcon : IsConnected (H \ Kf X t) := by
      have hF := Fi_conf h.val t
      have e0 : H \ Kf X t = Fi X t '' H := hF.2.image_eq.symm
      rw [e0]
      exact ⟨⟨_, ⟨Complex.I, show (0:ℝ) < Complex.I.im by simp, rfl⟩⟩, ((convex_halfSpace_im_gt 0).isPreconnected).image _ hF.1.continuousOn⟩
    obtain ⟨z, hz⟩ := hcon.1
    refine ⟨z, hsub hz, Subset.antisymm (hcon.2.subset_connectedComponentIn hz hsub) fun y hy => ?_⟩
    have hyH := connectedComponentIn_subset _ _ hy
    have h1 : ρ '' connectedComponentIn (H ∩ ρ ⁻¹' (H \ S)) z ⊆ connectedComponentIn (H \ S) (ρ z) :=
      (isPreconnected_connectedComponentIn.image _ (hb.hol.continuousOn.mono ((connectedComponentIn_subset _ _).trans inter_subset_left))).subset_connectedComponentIn
        ⟨z, mem_connectedComponentIn (hsub hz), rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (connectedComponentIn_subset _ _ hx).2)
    obtain ⟨p, hp, e⟩ := hc
    have h2 : ρ z ∈ connectedComponentIn (H \ S) p := e ▸ ⟨z, hz, rfl⟩
    have h3 := h1 ⟨y, hy, rfl⟩
    rw [← connectedComponentIn_eq h2, ← e] at h3
    obtain ⟨x, hx, hxy⟩ := h3
    rwa [← hb.inj hx.1 hyH.1 hxy]
  refine N44_2Fin.green_part ?_ e hφ
  exact hb.hol.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H h.isOpenB

end Frm

/-- **The number of the frame is determined by the past**: two frames of one cell at one time with the same half path and the same past of the driver
and of the marks have the same numbers. -/
theorem Frm.num {A' O' S' : Set ℂ} {T' R' M' : HField} {X' : HalfPath} {t' : ℝ≥0} {G' : ℂ → ℂ} {W' : ℝ} {Θ' : Angle}
    (h : Frm K w v u ρ a A O S d Θ s T R M X t G W) (h' : Frm K w v u ρ a A' O' S' d Θ' s T' R' M' X' t' G' W')
    (hX : X.track t = X'.track t') (hW : W = W') (hΘ : ∀ r ≤ s, Θ r = Θ' r) (n : ℤ) :
    Lm K (word (ρ ∘ Fi X t) (Ta X t a) (chi K) R) (X.edge .left t) (X.edge .right t) W n ↔
      Lm K (word (ρ ∘ Fi X' t') (Ta X' t' a) (chi K) R') (X'.edge .left t') (X'.edge .right t') W' n := by
  obtain ⟨c1, -, -, -, c5, -⟩ := N44_2Fin.data_congr hX
  have eF : Fi X t = Fi X' t' := by unfold Fi HalfPath.f HalfPath.data HalfPath.hydro; rw [c1]
  have eK : Kf X t = Kf X' t' := congrArg InteractingSLE.fillH hX
  have eL : N29_4Fin.Lf X t = N29_4Fin.Lf X' t' := by unfold N29_4Fin.Lf; rw [eK]
  have eT : Ta X t a = Ta X' t' a := by
    funext y; unfold Ta N29_8Fin.al N29_8Fin.alc; rw [eF, eL]
  have eI : radialInv Θ s = radialInv Θ' s := N23_1.radialInv_eq_of_prefix fun r hr => hΘ r hr
  have eA : dA Θ s = dA Θ' s := by unfold dA N51_1Fin.Krn.ldW; rw [eI]
  -- the inclusions agree
  have eG : ∀ y ∈ H, G y = G' y := fun y hy => by
    have a1 := h.incl y hy
    rw [eF, h'.incl y hy] at a1
    have m1 : radialInv Θ s (G y) ∈ D := h.ck.inv_lt (mem_ball_zero_iff.1 (h.maps hy))
    have m2 : radialInv Θ' s (G' y) ∈ D := h'.ck.inv_lt (mem_ball_zero_iff.1 (h'.maps hy))
    have a2 : radialInv Θ' s (G' y) = radialInv Θ s (G y) := N33_1Fin.injOn_dh h.ck.u m2 m1 a1
    rw [← eI] at a2
    exact ((RadGen.invOn_radial (RadSew.contW h.ck.cW s)).1.injOn (h'.maps hy) (h.maps hy) a2).symm
  have eR : ∀ y ∈ H, word (ρ ∘ Fi X t) (Ta X t a) (chi K) R y = word (ρ ∘ Fi X' t') (Ta X' t' a) (chi K) R' y := fun y hy => by
    show hvalue R (ρ (Fi X t y)) - chi K * _ = hvalue R' (ρ (Fi X' t' y)) - chi K * _
    rw [h.incl y hy, h'.incl y hy, h.rad _ (h.maps hy), h'.rad _ (h'.maps hy), eA, eT, eG y hy]
  rw [c5, c5, hW]
  exact ⟨fun k => k.congr eR, fun k => k.congr fun z hz => (eR z hz).symm⟩

end IGBlueprint.Lib.N66_3Fin
