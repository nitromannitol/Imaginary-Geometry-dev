import IGBlueprint.Lib.N77_2FinAcc
import IGBlueprint.Lib.N33_1FinDsk
import InteractingSLE.Foundations.Loewner.YuanCharacterisationMarkov

/-!
# Node 77.2: the future in the half-plane

`Slot`: a cut `s₀`, a chart of its exterior, the lifted future `β` and an access `ζ` which is kept up to time `S₁`.
In the half-plane with `ζ` at infinity the lifted future is the path `x`, and `ph` is the chart back to the disc. The
exterior at time `t` is the image of the complement of the filling of `x` up to time `t` (`Slot.mem_iff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin
open InteractingSLE (fillH)

structure Slot (γ : ℝ → ℂ) (s₀ S₁ : ℝ) (F : SphereMap) (J : Sph → ℂ) (β : ℝ → ℂ) (ζ q u : ℂ) (Z : Set ℂ) : Prop where
  fut : Fut γ
  lt : s₀ < S₁
  ext : Extended F disc (Ex γ s₀)
  pole : F (pt 0) = pole
  Jc : ContinuousOn J (Ex γ s₀)
  Jm : ∀ y ∈ Ex γ s₀, J y ∈ D ∧ F (pt (J y)) = y
  βc : ContinuousOn β (Ici s₀)
  βm : ∀ t, s₀ ≤ t → β t ∈ closedBall (0 : ℂ) 1 ∧ F (pt (β t)) = pt (γ t)
  ζn : ‖ζ‖ = 1
  ζF : F (pt ζ) = pt q
  Zc : IsPreconnected Z
  Z0 : (0 : ℂ) ∈ Z
  ZD : Z ⊆ D
  Zζ : ζ ∈ closure Z
  miss : ∀ t, s₀ ≤ t → t ≤ S₁ → γ t ≠ q ∧ ∀ z ∈ Z, F (pt z) ≠ pt (γ t)
  um : u ∈ QuantumZipper.H
  base : dh u (ζ⁻¹ * β s₀) = 0

/-- The chart from the half-plane to the disc: `u` goes to `0` and infinity to `ζ`. -/
def ph (u ζ w : ℂ) : ℂ := ζ * hd u w
/-- Its inverse. -/
def hp (u ζ z : ℂ) : ℂ := dh u (ζ⁻¹ * z)

section Charts

variable {u ζ : ℂ} (hu : u ∈ QuantumZipper.H) (hζ : ‖ζ‖ = 1)
include hu hζ

omit hu in
theorem zne : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; exact zero_ne_one hζ

omit hζ in
theorem den_ne {w : ℂ} (hw : 0 ≤ w.im) : w - star u ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : (0 : ℝ) < u.im := hu
  simp at h1
  linarith

omit hζ in
theorem norm_hd_le {w : ℂ} (hw : 0 ≤ w.im) : ‖hd u w‖ ≤ 1 ∧ (0 < w.im → ‖hd u w‖ < 1) := by
  have h2 : (0 : ℝ) < u.im := hu
  have h0 := norm_pos_iff.2 (den_ne hu hw)
  have e : ‖w - star u‖ ^ 2 = ‖w - u‖ ^ 2 + 4 * w.im * u.im := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  unfold hd
  rw [norm_div, div_le_one h0, div_lt_one h0]
  constructor
  · refine le_of_sq_le_sq ?_ h0.le
    rw [e]; nlinarith [mul_nonneg hw h2.le]
  · intro h3
    refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
    rw [e]; nlinarith [mul_pos h3 h2]

theorem ph_D {w : ℂ} (hw : w ∈ QuantumZipper.H) : ph u ζ w ∈ D := by
  show _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, ph, norm_mul, hζ, one_mul]
  exact (norm_hd_le hu (le_of_lt hw)).2 hw

theorem ph_ball {w : ℂ} (hw : w ∈ QuantumZipper.Hbar) : ph u ζ w ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, ph, norm_mul, hζ, one_mul]
  exact (norm_hd_le hu hw).1

theorem hp_ph {w : ℂ} (hw : w ∈ QuantumZipper.Hbar) : hp u ζ (ph u ζ w) = w := by
  rw [hp, ph, inv_mul_cancel_left₀ (zne hζ)]
  exact dh_hd hu (den_ne hu hw)

theorem ph_hp {z : ℂ} (hz : z ≠ ζ) : ph u ζ (hp u ζ z) = z := by
  have h1 : 1 - ζ⁻¹ * z ≠ 0 := fun h => hz (by
    have := mul_inv_cancel_left₀ (zne hζ) z
    rw [← this, show ζ⁻¹ * z = 1 by linear_combination -h, mul_one])
  rw [hp, ph, hd_dh hu h1, mul_inv_cancel_left₀ (zne hζ)]

omit hζ in
theorem ph_cont : ContinuousOn (ph u ζ) QuantumZipper.Hbar := by
  unfold ph hd
  exact continuousOn_const.mul ((by fun_prop : ContinuousOn (fun w : ℂ => w - u) _).div (by fun_prop)
    fun w hw => den_ne hu hw)

omit hu in
theorem hp_im {z : ℂ} : (hp u ζ z).im = u.im * (1 - ‖z‖ ^ 2) / Complex.normSq (1 - ζ⁻¹ * z) := by
  rw [hp, dh_im, Complex.normSq_eq_norm_sq (ζ⁻¹ * z), norm_mul, norm_inv, hζ, inv_one, one_mul]

theorem hp_bar {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : hp u ζ z ∈ QuantumZipper.Hbar := by
  show 0 ≤ (hp u ζ z).im
  rw [hp_im hζ]
  have h2 : (0 : ℝ) < u.im := hu
  have h3 := mem_closedBall_zero_iff.1 hz
  exact div_nonneg (mul_nonneg h2.le (by nlinarith [norm_nonneg z])) (Complex.normSq_nonneg _)

theorem hp_H {z : ℂ} (hz : z ∈ D) : hp u ζ z ∈ QuantumZipper.H := by
  have : ζ⁻¹ * z ∈ D := by
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hζ, inv_one, one_mul]; exact mem_ball_zero_iff.1 hz
  exact dh_mem hu this

omit hu in
theorem hp_cont : ContinuousOn (hp u ζ) {ζ}ᶜ := by
  unfold hp dh
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz h => hz ?_
  have := mul_inv_cancel_left₀ (zne hζ) z
  rw [mem_singleton_iff, ← this, show ζ⁻¹ * z = 1 by linear_combination -h, mul_one]

omit hu hζ in
theorem hp_zero : hp u ζ 0 = u := by simp [hp, dh]

end Charts

namespace Slot

variable {γ : ℝ → ℂ} {s₀ S₁ : ℝ} {F : SphereMap} {J : Sph → ℂ} {β : ℝ → ℂ} {ζ q u : ℂ} {Z : Set ℂ}
  (h : Slot γ s₀ S₁ F J β ζ q u Z)
include h

theorem β_ne {t : ℝ} (h1 : s₀ ≤ t) (h2 : t ≤ S₁) : β t ≠ ζ := fun e =>
  (h.miss t h1 h2).1 (OnePoint.coe_injective ((h.βm t h1).2.symm.trans (e ▸ h.ζF)))

/-- The lifted path in the half-plane. -/
theorem x_spec {t : ℝ} (h1 : s₀ ≤ t) (h2 : t ≤ S₁) : hp u ζ (β t) ∈ QuantumZipper.Hbar ∧
    ph u ζ (hp u ζ (β t)) = β t ∧ F (pt (ph u ζ (hp u ζ (β t)))) = pt (γ t) := by
  have e := ph_hp h.um h.ζn (h.β_ne h1 h2)
  exact ⟨hp_bar h.um h.ζn (h.βm t h1).1, e, by rw [e]; exact (h.βm t h1).2⟩

theorem x_H {t : ℝ} (h1 : s₀ ≤ t) (hE : pt (γ t) ∈ Ex γ s₀) : hp u ζ (β t) ∈ QuantumZipper.H := by
  refine hp_H h.um h.ζn (mem_ball_zero_iff.2 ?_)
  refine (mem_closedBall_zero_iff.1 (h.βm t h1).1).lt_of_ne fun e => ?_
  exact bdry h.ext (β t) e (by rw [(h.βm t h1).2]; exact hE)

theorem x_cont : ContinuousOn (fun t => hp u ζ (β t)) (Icc s₀ S₁) :=
  (hp_cont h.ζn).comp (h.βc.mono Icc_subset_Ici_self) fun _ ht => h.β_ne ht.1 ht.2

theorem F_mem {w : ℂ} (hw : w ∈ QuantumZipper.H) : F (pt (ph u ζ w)) ∈ Ex γ s₀ :=
  h.ext.1.2.2.1.mapsTo ⟨_, ph_D h.um h.ζn hw, rfl⟩

theorem F_inj {w w' : ℂ} (hw : w ∈ QuantumZipper.H) (hw' : w' ∈ QuantumZipper.H)
    (e : F (pt (ph u ζ w)) = F (pt (ph u ζ w'))) : w = w' := by
  have h1 := OnePoint.coe_injective (h.ext.1.2.2.1.injOn ⟨_, ph_D h.um h.ζn hw, rfl⟩
    ⟨_, ph_D h.um h.ζn hw', rfl⟩ e)
  have h2 : ph u ζ w = ph u ζ w' := h1
  rw [← hp_ph h.um h.ζn (QuantumZipper.H_subset_Hbar hw), h2,
    hp_ph h.um h.ζn (QuantumZipper.H_subset_Hbar hw')]

theorem F_cont : ContinuousOn (fun w => F (pt (ph u ζ w))) QuantumZipper.Hbar :=
  (cont_ball h.ext).comp (ph_cont h.um) fun _ hw => ph_ball h.um h.ζn hw

theorem J_spec {y : Sph} (hy : y ∈ Ex γ s₀) : hp u ζ (J y) ∈ QuantumZipper.H ∧
    F (pt (ph u ζ (hp u ζ (J y)))) = y := by
  have h1 := h.Jm y hy
  have h2 : J y ≠ ζ := fun e => by
    have := mem_ball_zero_iff.1 h1.1
    rw [e, h.ζn] at this; exact lt_irrefl _ this
  exact ⟨hp_H h.um h.ζn h1.1, by rw [ph_hp h.um h.ζn h2]; exact h1.2⟩

theorem J_cont : ContinuousOn (fun y => hp u ζ (J y)) (Ex γ s₀) :=
  (hp_cont h.ζn).comp h.Jc fun y hy e => by
    have := mem_ball_zero_iff.1 (h.Jm y hy).1
    rw [e, h.ζn] at this; exact lt_irrefl _ this

theorem u_pole : F (pt (ph u ζ u)) = IGBlueprint.pole := by
  have : ph u ζ u = 0 := by simp [ph, hd]
  rw [this, h.pole]

/-- The path up to `t` in the half-plane. -/
theorem compact_x {t : ℝ} (h2 : t ≤ S₁) : IsCompact ((fun t => hp u ζ (β t)) '' Icc s₀ t) :=
  isCompact_Icc.image_of_continuousOn (h.x_cont.mono (Icc_subset_Icc_right h2))

/-- The arc to infinity is off the path. -/
theorem arc_off {t : ℝ} (h2 : t ≤ S₁) : hp u ζ '' Z ⊆ QuantumZipper.H \ (fun t => hp u ζ (β t)) '' Icc s₀ t := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨hp_H h.um h.ζn (h.ZD hz), ?_⟩
  rintro ⟨v, hv, e⟩
  have hzζ : z ≠ ζ := fun e => by
    have := mem_ball_zero_iff.1 (h.ZD hz)
    rw [e, h.ζn] at this; exact lt_irrefl _ this
  have h3 := h.x_spec hv.1 (hv.2.trans h2)
  have h4 : β v = z := by rw [← h3.2.1, ← ph_hp h.um h.ζn hzζ]; exact congrArg _ e
  exact (h.miss v hv.1 (hv.2.trans h2)).2 z hz (h4 ▸ (h.βm v hv.1).2)

theorem arc_unbounded : ¬ Bornology.IsBounded (hp u ζ '' Z) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  -- `ζ` would be at a positive distance from `Z`
  have hcl : closure (hp u ζ '' Z) ⊆ QuantumZipper.Hbar := by
    refine closure_minimal ?_ (isClosed_le continuous_const Complex.continuous_im)
    rintro _ ⟨z, hz, rfl⟩; exact hp_bar h.um h.ζn (ball_subset_closedBall (h.ZD hz))
  have hK : IsCompact (closure (hp u ζ '' Z)) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure (closure_minimal hR isClosed_closedBall)
  have h1 : IsCompact (ph u ζ '' closure (hp u ζ '' Z)) :=
    hK.image_of_continuousOn ((ph_cont h.um).mono hcl)
  have h2 : Z ⊆ ph u ζ '' closure (hp u ζ '' Z) := fun z hz => by
    have hzζ : z ≠ ζ := fun e => by
      have := mem_ball_zero_iff.1 (h.ZD hz)
      rw [e, h.ζn] at this; exact lt_irrefl _ this
    exact ⟨_, subset_closure ⟨z, hz, rfl⟩, ph_hp h.um h.ζn hzζ⟩
  obtain ⟨w, hw, e⟩ := closure_minimal h2 h1.isClosed h.Zζ
  have h3 : hd u w = 1 := by
    have : ζ * hd u w = ζ * 1 := by rw [mul_one]; exact e
    exact mul_left_cancel₀ (zne h.ζn) this
  unfold hd at h3
  rw [div_eq_one_iff_eq (den_ne h.um (hcl hw))] at h3
  exact sub_star_ne h.um (by linear_combination -h3)

/-- The complement of the filling is the component of `u`. -/
theorem compl_fill {t : ℝ} (h2 : t ≤ S₁) :
    QuantumZipper.H \ fillH ((fun t => hp u ζ (β t)) '' Icc s₀ t) =
      connectedComponentIn (QuantumZipper.H \ (fun t => hp u ζ (β t)) '' Icc s₀ t) u := by
  set P := (fun t => hp u ζ (β t)) '' Icc s₀ t
  have hP : IsCompact P := h.compact_x h2
  obtain ⟨R, hR, hPR⟩ := InteractingSLE.exists_closure_subset_ball hP.isBounded
  have hu0 : u ∈ hp u ζ '' Z := ⟨0, h.Z0, hp_zero⟩
  have hsub := h.arc_off h2
  have hc : IsPreconnected (hp u ζ '' Z) := h.Zc.image _ ((hp_cont h.ζn).mono fun z hz e => by
    have := mem_ball_zero_iff.1 (h.ZD hz)
    rw [e, h.ζn] at this; exact lt_irrefl _ this)
  have h3 := hc.subset_connectedComponentIn hu0 hsub
  rw [InteractingSLE.H_diff_fillH hR hPR]
  rw [hP.isClosed.closure_eq] at hPR ⊢
  exact (InteractingSLE.connectedComponentIn_eq_of_not_isBounded hR hPR
    fun hb => h.arc_unbounded (hb.subset h3)).symm

/-- **The exterior at time `t` in the half-plane.** -/
theorem mem_iff {t : ℝ} (h1 : s₀ ≤ t) (h2 : t ≤ S₁) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    F (pt (ph u ζ w)) ∈ Ex γ t ↔ w ∉ fillH ((fun t => hp u ζ (β t)) '' Icc s₀ t) := by
  set P := (fun t => hp u ζ (β t)) '' Icc s₀ t
  set Φ : ℂ → Sph := fun w => F (pt (ph u ζ w))
  have huP : u ∈ QuantumZipper.H \ P := h.arc_off h2 ⟨0, h.Z0, hp_zero⟩
  have key : w ∉ fillH P ↔ w ∈ connectedComponentIn (QuantumZipper.H \ P) u := by
    rw [← h.compl_fill h2]; exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
  rw [key]
  constructor
  · intro hwE
    let Ψ : Sph → ℂ := fun y => hp u ζ (J y)
    have hsub := ex_anti γ h1
    have hc : IsPreconnected (Ψ '' Ex γ t) := isPreconnected_connectedComponentIn.image _ (h.J_cont.mono hsub)
    have hin : ∀ v ∈ QuantumZipper.H, Φ v ∈ Ex γ t → Ψ (Φ v) = v := fun v hv hvE =>
      h.F_inj (h.J_spec (hsub hvE)).1 hv (h.J_spec (hsub hvE)).2
    refine hc.subset_connectedComponentIn (x := u) ?_ ?_ ⟨_, hwE, hin w hw hwE⟩
    · refine ⟨_, pole_mem_ex γ t, ?_⟩
      have := hin u h.um (by show F _ ∈ _; rw [h.u_pole]; exact pole_mem_ex γ t)
      rwa [show Φ u = IGBlueprint.pole from h.u_pole] at this
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨(h.J_spec (hsub hy)).1, ?_⟩
      rintro ⟨v, hv, e⟩
      have h3 := (h.x_spec hv.1 (hv.2.trans h2)).2.2
      have h4 : hp u ζ (β v) = Ψ y := e
      rw [h4, (h.J_spec (hsub hy)).2] at h3
      exact not_mem_of_ex (h3 ▸ hy) (Or.inr ⟨v, hv.2, rfl⟩)
  · intro hwC
    have hCsub : connectedComponentIn (QuantumZipper.H \ P) u ⊆ QuantumZipper.H \ P := connectedComponentIn_subset _ _
    have hc : IsPreconnected (Φ '' connectedComponentIn (QuantumZipper.H \ P) u) :=
      isPreconnected_connectedComponentIn.image _ (h.F_cont.mono fun v hv => QuantumZipper.H_subset_Hbar (hCsub hv).1)
    refine hc.subset_connectedComponentIn (x := IGBlueprint.pole) ⟨u, mem_connectedComponentIn huP, h.u_pole⟩ ?_ ⟨w, hwC, rfl⟩
    rintro _ ⟨v, hv, rfl⟩ ⟨z, hz, e⟩
    have hvH := (hCsub hv).1
    have hvE : Φ v ∈ Ex γ s₀ := h.F_mem hvH
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · exact not_mem_of_ex (show pt 0 ∈ Ex γ s₀ from e ▸ hvE) (Or.inl rfl)
    · rcases le_total r s₀ with hrs | hrs
      · exact not_mem_of_ex (show pt (γ r) ∈ Ex γ s₀ from e ▸ hvE) (Or.inr ⟨r, hrs, rfl⟩)
      · have h3 := h.x_spec hrs (le_trans hr h2)
        have h5 : hp u ζ (β r) ∈ QuantumZipper.H := h.x_H hrs (e ▸ hvE)
        exact (hCsub hv).2 ⟨r, ⟨hrs, hr⟩, h.F_inj h5 hvH (h3.2.2.trans e)⟩

end Slot

end IGBlueprint.Lib.N77_2Fin
