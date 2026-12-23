import IGBlueprint.Lib.N72_6FinMeaA
import IGBlueprint.Lib.N66_3FinDet

/-!
# Node 72.6, `MeanStep`: the mean of a cell given the banks and the past

`mean_shift`: as in 66.3, for any harmonic function of logarithmic growth. `Frm`: the facts on one cell at one time; `Frm.fe`, `Frm.cov`, `Frm.num` as in 66.3. The added
function is `a = a₀ + e` with a lift `a₀` of the angle of the chart. The mean given the past enters through its values `Q` in the disc behind the past.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N43_5Fin (word Grows word_harm word_growth word_growth_inf vanish chartBound_add chartBound_smul chartBound_bdd ivt)
open IGBlueprint.Lib.N44_2Fin (Sp Sv sp_lim sp_harm sp_bdd sp_inner sp_outer)
open IGBlueprint.Lib.N66_3Fin (Df df_harm df_bdd df_lim Ta Od dA Lm outer_lim mid_tr fi_lift)
open IGBlueprint.Lib.N72_6Fin.Fib (Bd)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck)
open IGBlueprint.Lib.N33_1Fin (dh dh_mem)
open SupercriticalConformalCovariance (IsConformalBijection)

section
variable {X : HalfPath} {t : ℝ≥0} {K : ℝ} {v : Word} {F : ℂ → ℂ} {f : ℂ → ℝ} {W c : ℝ}

/-- **The mean from its boundary values.** -/
theorem mean_shift (ha : X.valid) (hv : v.legal) (hf : Harmonic H f) (hg : Bd f) (hW : W ∈ Icc (X.edge .left t) (X.edge .right t))
    {E₁ E₂ : Set ℝ} (f1 : E₁.Finite) (f2 : E₂.Finite)
    (k1 : ∀ (d : Side) (y : ℝ), y ∉ E₁ → d.sign * X.edge d t < d.sign * y → ∃ x : ℝ, X.extent d t < d.sign * x ∧ y = Bv X t x ∧
      Tendsto (f) (𝓝[H] (y : ℂ)) (𝓝 (v.heights K x)))
    (k2 : ∀ y ∈ Ioo (X.edge .left t) (X.edge .right t), y ∉ E₂ →
      Tendsto (f) (𝓝[H] (y : ℂ)) (𝓝 ((if y < W then -lam K else lam K) + c))) :
    ∀ y ∈ H, f y = Sp X K v (bR K v) t W y + c / π * Df (X.edge .left t) (X.edge .right t) y := by
  set L := X.edge .left t with hL
  set R := X.edge .right t with hR
  set E : Set ℝ := E₁ ∪ E₂ ∪ (range (VV X v t) ∪ {L, R, W}) with hE
  have hEf : E.Finite := (f1.union f2).union ((finite_range _).union (toFinite _))
  set Q : ℂ → ℝ := fun y => Sp X K v (bR K v) t W y + c / π * Df L R y with hQ
  have hQh : Harmonic H Q := sp_harm.add (InteractingSLE.Impl.harmonicOnNhd_const_mul (c / π) (df_harm L R))
  have hD : Harmonic H fun y => f y - Q y := hf.sub hQh
  obtain ⟨C₀, hC₀⟩ := sp_bdd (X := X) (q := K) (w := v) (b := bR K v) (t := t) (W := W)
  have hC : ∀ y, |Q y| ≤ C₀ + |c / π| * (2 * π) := fun y => by
    refine (abs_add_le _ _).trans (add_le_add (hC₀ y) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (df_bdd L R y) (abs_nonneg _)
  have key := vanish hD hEf ?_ ?_ ?_
  · intro y hy; exact sub_eq_zero.1 (key y hy)
  · intro y hy
    simp only [hE, mem_union, mem_insert_iff, mem_singleton_iff, not_or, mem_range, not_exists] at hy
    obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hy
    have hs := (sp_lim (X := X) (t := t) (q := K) (b := bR K v) (w := v) h6 fun i h => h3 i h.symm).add ((df_lim h4 h5).const_mul (c / π))
    have hp : c / π * π = c := div_mul_cancel₀ _ Real.pi_ne_zero
    have goal : Tendsto (f) (𝓝[H] (y : ℂ))
        (𝓝 (Sv X K v (bR K v) t W y + c / π * ((if y < R then π else 0) - if y < L then π else 0))) := by
      have out : ∀ d : Side, d.sign * X.edge d t < d.sign * y → y ≠ X.edge d t → ((if y < R then π else 0) - if y < L then π else 0) = 0 →
          Tendsto (f) (𝓝[H] (y : ℂ)) (𝓝 (Sv X K v (bR K v) t W y + c / π * ((if y < R then π else 0) - if y < L then π else 0))) :=
        fun d hd hne h0 => by
        obtain ⟨x, a1, a2, a3⟩ := k1 d y h1 hd
        rw [h0, mul_zero, add_zero]
        rw [a2] at hne ⊢
        rw [sp_outer ha hv hW a1 hne, ← a2]; exact a3
      have hLR : L ≤ R := hW.1.trans hW.2
      rcases lt_or_gt_of_ne h4 with h | h
      · refine out .left (by show (-1:ℝ) * _ < -1 * _; linarith) h4 ?_
        rw [ite_eq_left (h.trans_le hLR), ite_eq_left h, sub_self]
      · rcases lt_or_gt_of_ne h5 with h' | h'
        · rw [sp_inner ha hv ⟨h, h'⟩, ite_eq_left h', ite_eq_right (not_lt.2 h.le), sub_zero, hp]
          exact k2 y ⟨h, h'⟩ h2
        · refine out .right (by show (1:ℝ) * _ < 1 * _; linarith) h5 ?_
          rw [ite_eq_right (not_lt.2 h'.le), ite_eq_right (not_lt.2 h.le), sub_self]
    have := goal.sub hs
    rwa [sub_self] at this
  · intro x
    refine ⟨1, one_pos, ?_⟩
    have a1 := hg.1 x
    have a2 := chartBound_add a1 (chartBound_smul (r := 1) (chartBound_bdd (f := fun y => Q (y + x)) fun y _ => hC _) (-1))
    refine (congrArg (fun f => chartBound f 1) (funext fun y => ?_)).mp a2
    ring
  · refine ⟨1, one_pos, ?_⟩
    have a1 := hg.2
    have a2 := chartBound_add a1 (chartBound_smul (r := 1) (chartBound_bdd (f := fun y => Q (ivt y)) fun y _ => hC _) (-1))
    refine (congrArg (fun f => chartBound f 1) (funext fun y => ?_)).mp a2
    simp only [Function.comp_apply]; ring

end

/-- **The facts on one cell at one time.** `ρ`, `a`: the chart of the cell and its angle. `A`: the part of the half-plane which the banks leave open.
`T`, `R`, `M`: the means given the banks, given the past, given both. `Q`: the values of `R` in the disc behind the past. `G`: the inclusion of the
half-plane of the cell in the disc behind the past. `O`: the part which the past leaves open. -/
structure Frm (K : ℝ) (v : Word) (u : ℂ) (ρ : ℂ → ℂ) (a a₀ e : ℂ → ℝ) (A O S : Set ℂ) (Q : ℂ → ℝ) (Θ : Angle) (s : ℝ≥0) (T R M : HField)
    (X : HalfPath) (t : ℝ≥0) (G : ℂ → ℂ) (W : ℝ) : Prop where
  pos : 0 < K
  leg : v.legal
  conf : Conf ρ
  lift : Lift H ρ a₀
  split : ∀ z, a z = a₀ z + e z
  eharm : Harmonic H e
  ebd : Bd fun y => e (Fi X t y)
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
  ck : Ck u Θ s
  rad : ∀ p ∈ D, hvalue R (dh u (radialInv Θ s p)) = Q p
  val : X.valid
  open' : ρ '' (H \ Kf X t) = ρ '' H ∩ Od u Θ s
  mem : W ∈ Icc (X.edge .left t) (X.edge .right t)
  cont : ContinuousOn G {z | 0 ≤ z.im}
  diff : DifferentiableOn ℂ G H
  maps : MapsTo G H D
  incl : ∀ y ∈ H, ρ (Fi X t y) = dh u (radialInv Θ s (G y))
  circ : ∀ y ∈ Ioo (X.edge .left t) (X.edge .right t), G y ∈ circle
  lim : ∃ n : ℤ, Lm K (word (ρ ∘ Fi X t) (Ta X t a) (chi K) R) (X.edge .left t) (X.edge .right t) W n

variable {K : ℝ} {v : Word} {u : ℂ} {ρ : ℂ → ℂ} {a a₀ e : ℂ → ℝ} {A O S : Set ℂ} {Q : ℂ → ℝ} {Θ : Angle} {s : ℝ≥0} {T R M : HField}
    {X : HalfPath} {t : ℝ≥0} {G : ℂ → ℂ} {W : ℝ}

namespace Frm
variable (h : Frm K v u ρ a a₀ e A O S Q Θ s T R M X t G W)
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

theorem liftF : Lift H (ρ ∘ Fi X t) (Ta X t a₀) :=
  N6_4Fin.lift_comp QuantumZipper.isOpen_H h.conf.hol (Fi_conf h.val t).1 (fun _ hy => ((Fi_conf h.val t).2.mapsTo hy).1) h.lift (fi_lift h.val t)

theorem subV : ρ '' (H \ Kf X t) ⊆ H \ S := SphereTopology.isComp_subset h.compV

theorem ang : Ang ρ a := by
  refine ⟨fun z hz => (h.lift.2 z hz).1, ?_⟩
  have h1 := (N43_3Fin.Rst.lift_harm h.conf.hol h.lift).add h.eharm
  rwa [show a = a₀ + e from funext h.split]

/-- The mean in the frame of the half path is harmonic and of logarithmic growth. -/
theorem reg : Harmonic H (word (ρ ∘ Fi X t) (Ta X t a) (chi K) M) ∧ Bd (word (ρ ∘ Fi X t) (Ta X t a) (chi K) M) := by
  have hE : Harmonic H fun y => e (Fi X t y) := fun y hy =>
    N4_1.harmonicAt_comp (h.eharm _ ((Fi_conf h.val t).2.mapsTo hy).1) ((Fi_conf h.val t).1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hy))
  have e1 : word (ρ ∘ Fi X t) (Ta X t a) (chi K) M = fun y => word (ρ ∘ Fi X t) (Ta X t a₀) (chi K) M y + -chi K * e (Fi X t y) := funext fun y => by
    unfold word Ta; rw [h.split]; ring
  rw [e1]
  refine ⟨(word_harm h.isOpenB sdiff_subset h.harmM h.subV h.bijF h.liftF).add (InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi K) hE), ?_⟩
  exact Bd.add ⟨fun x => word_growth h.isOpenB h.compV h.bijF h.liftF h.grow x, word_growth_inf h.isOpenB h.compV h.bijF h.liftF h.grow⟩ (h.ebd.smul _)

/-- **The mean of the field of the cell**, for each number of the frame. -/
theorem fe {n : ℤ} (hn : Lm K (word (ρ ∘ Fi X t) (Ta X t a) (chi K) R) (X.edge .left t) (X.edge .right t) W n) {φ : HTest} (hφ : X.survives φ t) :
    coordField hWin ρ a (chi K) M φ = N48_3Fin.Fe X K v (bR K v) t W (((-n : ℤ) : ℝ) * (K - 4)) φ := by
  have hBA : H \ S ⊆ A := h.offS ▸ inter_subset_left
  have hBO : H \ S ⊆ O := h.offS ▸ inter_subset_right
  have hVB := h.subV
  have hρ : IsConformalBijection ρ H (ρ '' H) := ⟨h.conf.hol, fun z hz => ⟨z, hz, rfl⟩, h.conf.inj, fun _ hz => hz⟩
  have h1 := mid_tr h.ck h.openO h.subO h.compO h.isOpenB hBO h.harmR h.harmM h.oddR hVB h.bijF h.cont h.maps (fun y hy => h.incl y hy) h.circ hn
  obtain ⟨E, hE, h2⟩ := h.bdry
  have h3 := mean_shift (t := t) (c := n * ((K - 4) * lam K)) h.val h.leg h.reg.1 h.reg.2 h.mem
    (E₁ := Bv X t '' E) (E₂ := {W}) (hE.image _) (finite_singleton W) (fun d y hy hyd => ?_) (fun y hy hyW => h1 y hy hyW)
  · have hsub : ρ '' X.exterior t ⊆ H \ S := by rw [N29_4Fin.ext_eq h.val]; exact hVB
    rw [cell_tested h.pos h.conf h.ang h.val h.isOpenB sdiff_subset h.harmM hsub h3 hφ]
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
    (h : Frm K v u ρ a a₀ e A O S Q Θ s T R M X t G W) (h' : Frm K v u ρ a a₀ e A' O' S' Q Θ' s T' R' M' X' t' G' W')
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
    rw [h.incl y hy, h'.incl y hy, h.rad _ (h.maps hy), h'.rad _ (h'.maps hy), eT, eG y hy]
  rw [c5, c5, hW]
  exact ⟨fun k => k.congr eR, fun k => k.congr fun z hz => (eR z hz).symm⟩

end IGBlueprint.Lib.N72_6Fin.Mea
