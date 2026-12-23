import IGBlueprint.Lib.N77_2FinWin
import IGBlueprint.Lib.N77_2FinSpl
import IGBlueprint.Lib.N33_1FinIWin
import IGBlueprint.Lib.RadWinC
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-!
# Node 77.2: the lifted future is a radial Loewner trace

`Slot.exists_radial`: up to time `S₁` the lifted future `β` is, after a change of time, the tip of a generated radial chain.
`Slot.dom_iff`: the domain of this chain is the preimage of the exterior at the later time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin
open InteractingSLE (fillH)

section Rot

variable {W : Angle} {T : ℝ} {θ A C k : ℝ → ℝ}

theorem zc_rot (c : ℝ) : SW.zc (fun s => c + θ s) (fun s => c + W s) = SW.zc θ W := by
  funext s; unfold SW.zc; rw [add_sub_add_left_eq_sub]

theorem rot_window (hw : SW.IsWindow W T θ A C k) (c : ℝ) :
    SW.IsWindow (fun s => c + W s) T (fun s => c + θ s) A C k where
  nonneg := hw.nonneg
  cont := continuousOn_const.add hw.cont
  pole s hs := by rw [add_sub_add_left_eq_sub]; exact (hw.pole s hs).const_add c
  sep s hs := by rw [add_sub_add_left_eq_sub]; exact hw.sep s hs
  A_pos := hw.A_pos
  A_deriv s hs := by rw [zc_rot]; exact hw.A_deriv s hs
  C_deriv s hs := by rw [zc_rot]; exact hw.C_deriv s hs
  u_deriv s hs := by unfold SW.udot; rw [zc_rot]; exact hw.u_deriv s hs
  u_zero := hw.u_zero

theorem chord_rot (c : ℝ) : SW.chordDriver A C (fun s => c + θ s) (fun s => c + W s) k T =
    SW.chordDriver A C θ W k T := by
  funext v; unfold SW.chordDriver SW.wch; rw [zc_rot]

end Rot

theorem mobInv_hd {u : ℂ} (hu : u ∈ QuantumZipper.H) (ζ : ℂ) {w : ℂ} (hw : w ∈ QuantumZipper.Hbar) :
    SW.mobInv u.im u.re ζ w = ph u ζ w := by
  have h1 : (u.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hu)
  have h2 := den_ne hu hw
  have e1 : u = u.re + u.im * Complex.I := (Complex.re_add_im u).symm
  have e2 : star u = u.re - u.im * Complex.I := by apply Complex.ext <;> simp
  have e3 : (w - u.re) / u.im - Complex.I = (w - u) / u.im := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; linear_combination e1
  have e4 : (w - u.re) / u.im + Complex.I = (w - star u) / u.im := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1, e2]; ring
  rw [SW.mobInv, ph, hd, e3, e4, div_div_div_cancel_right₀ h1]

namespace Slot

variable {γ : ℝ → ℂ} {s₀ S₁ : ℝ} {F : SphereMap} {J : Sph → ℂ} {β : ℝ → ℂ} {ζ q u : ℂ} {Z : Set ℂ}
  (h : Slot γ s₀ S₁ F J β ζ q u Z)
include h

/-- **The lifted future is the tip of a generated radial chain.** -/
theorem exists_radial : ∃ (W : Angle) (k : ℝ → ℝ), Continuous W ∧ k s₀ = 0 ∧ StrictMonoOn k (Icc s₀ S₁) ∧
    ContinuousOn k (Icc s₀ S₁) ∧ (∀ r : ℝ≥0, (r : ℝ) ≤ k S₁ → diskGenerated W r) ∧
    ContinuousOn (radialTip W) {r : ℝ≥0 | (r : ℝ) ≤ k S₁} ∧
    ∀ t ∈ Icc s₀ S₁, radialTip W (k t).toNNReal = β t := by
  obtain ⟨W₀, hWc, hW0, σ, hσ0, hσm, hσc, hσ⟩ := h.exists_driver
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, cis φ = ζ := ⟨ζ.arg, by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rw [h.ζn, Complex.ofReal_one, one_mul] at this
    exact this⟩
  set L := S₁ - s₀ with hL
  have hL0 : 0 < L := sub_pos.2 h.lt
  set T := σ L with hTdef
  have l0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL0.le⟩
  have l1 : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hT : 0 < T := by rw [← hσ0]; exact hσm l0 l1 hL0
  have hu : u ∈ QuantumZipper.H \ QuantumZipper.fwdHull W₀ T := by
    refine ⟨h.um, ?_⟩
    rw [hσ L l1, image_tr, show s₀ + L = S₁ by rw [hL]; ring]
    have h1 := mem_connectedComponentIn (h.arc_off le_rfl ⟨0, h.Z0, hp_zero⟩)
    rw [← h.compl_fill le_rfl] at h1
    exact h1.2
  obtain ⟨V, τ, hVe, hTτ, hB⟩ := exists_blow hWc hW0 hT.le hu
  set R := ck V u T with hRdef
  have hR : tm V u R = T := hB.tm_ck hT.le hTτ
  have hR0 : 0 < R := by rw [← hB.ck_zero]; exact hB.ck_lt le_rfl hT hTτ
  have hw := rot_window (hB.window hR0.le) φ
  set Cd := SW.chordDriver (rA V u) (rC V u) (fun s => φ + rTh V u s) (fun s => φ + rW V u s) (tm V u) R with hCddef
  have hCd : EqOn Cd W₀ (Icc 0 T) := fun v hv => by
    rw [hCddef, chord_rot, hB.chord_eq hR0.le (by rw [hR]; exact hv), hVe hv]
  have hσmem : ∀ v ∈ Icc 0 L, σ v ∈ Icc 0 T := fun v hv => SW.clock_mem hL0.le hσm hσ0 hv
  have hinv : ∀ v ∈ Icc 0 L, SW.invClock σ L (σ v) = v := fun v hv => SW.invClock_clock hL0.le hσc hσm hσ0 hv
  have hspec : ∀ v ∈ Icc 0 T, SW.invClock σ L v ∈ Icc 0 L ∧ σ (SW.invClock σ L v) = v := fun v hv =>
    SW.invClock_spec hL0.le hσc hσ0 hv
  let η : ℝ → ℂ := fun v => tr β u ζ s₀ (SW.invClock σ L v)
  have hηc : ContinuousOn η (Icc 0 (tm V u R)) := by
    rw [hR]
    exact h.tr_cont.comp (SW.continuous_invClock hL0.le hσc hσm hσ0).continuousOn fun v hv => (hspec v hv).1
  have himg : ∀ v ∈ Icc 0 L, η '' Icc 0 (σ v) = tr β u ζ s₀ '' Icc 0 v := by
    intro v hv
    ext w
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 := hspec r ⟨hr.1, hr.2.trans (hσmem v hv).2⟩
      refine ⟨_, ⟨h1.1.1, ?_⟩, rfl⟩
      by_contra hn
      have h2 := hσm hv h1.1 (not_le.1 hn)
      rw [h1.2] at h2
      exact absurd hr.2 (not_le.2 h2)
    · rintro ⟨r, hr, rfl⟩
      have h1 : r ∈ Icc 0 L := ⟨hr.1, hr.2.trans hv.2⟩
      exact ⟨σ r, ⟨(hσmem r h1).1, hσm.monotoneOn h1 hv hr.2⟩, by show tr _ _ _ _ _ = _; rw [hinv r h1]⟩
  have hη : InteractingSLE.IsLoewnerTraceLT Cd (tm V u R) η := by
    refine ⟨?_, hηc.mono Ico_subset_Icc_self, fun t ht ht1 => ?_⟩
    · show tr _ _ _ _ _ = _
      have := hinv 0 l0
      rw [hσ0] at this
      rw [this, h.tr_zero]
    · rw [hR] at ht1
      have h1 := hspec t ⟨ht, ht1.le⟩
      rw [InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt ht ht1 hCd]
      have h2 := hσ _ h1.1
      have h3 := himg _ h1.1
      rw [h1.2] at h2 h3
      rw [h2, h3]
  have hc0 : Cd 0 = 0 := by rw [hCd ⟨le_rfl, hT.le⟩, hW0]
  have hck : ∀ t ∈ Icc s₀ S₁, t - s₀ ∈ Icc 0 L := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ckm := hB.ck_strict hT.le hTτ
  have hkm : StrictMonoOn (fun t => ck V u (σ (t - s₀))) (Icc s₀ S₁) := fun a ha b hb hab =>
    ckm (hσmem _ (hck a ha)) (hσmem _ (hck b hb)) (hσm (hck a ha) (hck b hb) (by linarith))
  have hk0 : ck V u (σ (s₀ - s₀)) = 0 := by rw [sub_self, hσ0, hB.ck_zero]
  have hk1 : ck V u (σ (S₁ - s₀)) = R := rfl
  refine ⟨fun s => φ + rW V u s, fun t => ck V u (σ (t - s₀)), continuous_const.add hB.rW_cont, hk0, hkm, ?_, ?_, ?_, ?_⟩
  · exact (hB.ck_cont hT.le hTτ).comp (hσc.comp (by fun_prop) hck) fun t ht => hσmem _ (hck t ht)
  · intro r hr
    exact hw.diskGenerated_of_window hc0 hη hηc hR0 hr
  · exact hw.continuousOn_radialTip hc0 hη hηc
  · intro t ht
    have m0 : s₀ ∈ Icc s₀ S₁ := ⟨le_rfl, h.lt.le⟩
    have m1 : S₁ ∈ Icc s₀ S₁ := ⟨h.lt.le, le_rfl⟩
    have b1 : 0 ≤ ck V u (σ (t - s₀)) := by
      have := hkm.monotoneOn m0 ht ht.1
      simp only [hk0] at this; exact this
    have b2 : ck V u (σ (t - s₀)) ≤ R := hkm.monotoneOn ht m1 ht.2
    have hv := hσmem _ (hck t ht)
    have h1 := hw.radialTip_eq hc0 hη hηc (t := (ck V u (σ (t - s₀))).toNNReal) (by rw [Real.coe_toNNReal _ b1]; exact b2)
    show radialTip _ (ck V u (σ (t - s₀))).toNNReal = β t
    rw [h1, Real.coe_toNNReal _ b1, hB.tm_ck hv.1 (hv.2.trans_lt hTτ)]
    obtain ⟨e1, e2, e3⟩ := hB.at_zero
    have e4 : cis (φ + rTh V u 0) = ζ := by
      have : cis fullTurn = 1 := by unfold cis fullTurn; push_cast; exact Complex.exp_two_pi_mul_I
      rw [e3, ← cis_mul_cis, this, mul_one, hφ]
    have e5 : η (σ (t - s₀)) = hp u ζ (β t) := by
      show tr _ _ _ _ _ = _
      rw [hinv _ (hck t ht), tr, add_sub_cancel]
    have h2 := h.x_spec ht.1 ht.2
    rw [e1, e2, e4, e5, mobInv_hd h.um ζ h2.1, h2.2.1]

/-- **The exterior at a later time in the disc.** -/
theorem dom_iff {t : ℝ} (h1 : s₀ ≤ t) {z : ℂ} (hz : z ∈ D) :
    F (pt z) ∈ Ex γ t ↔ z ∈ connectedComponentIn (D \ β '' Icc s₀ t) 0 := by
  have hFc : ContinuousOn (fun z => F (pt z)) D := (cont_ball h.ext).mono ball_subset_closedBall
  have hin : ∀ v ∈ D, F (pt v) ∈ Ex γ s₀ := fun v hv => h.ext.1.2.2.1.mapsTo ⟨v, hv, rfl⟩
  have hinj : ∀ v ∈ D, ∀ w ∈ D, F (pt v) = F (pt w) → v = w := fun v hv w hw e =>
    OnePoint.coe_injective (h.ext.1.2.2.1.injOn ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ e)
  have hD0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hsub := ex_anti γ h1
  have hβD : ∀ r, s₀ ≤ r → pt (γ r) ∈ Ex γ s₀ → β r ∈ D := fun r hr hE => by
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (h.βm r hr).1).lt_of_ne fun e => ?_)
    exact bdry h.ext (β r) e (by rw [(h.βm r hr).2]; exact hE)
  constructor
  · intro hE
    have hc : IsPreconnected (J '' Ex γ t) := isPreconnected_connectedComponentIn.image _ (h.Jc.mono hsub)
    refine hc.subset_connectedComponentIn (x := 0) ?_ ?_ ⟨_, hE, hinj _ (h.Jm _ (hsub hE)).1 _ hz (h.Jm _ (hsub hE)).2⟩
    · have h3 := h.Jm _ (hsub (pole_mem_ex γ t))
      exact ⟨_, pole_mem_ex γ t, hinj _ h3.1 _ hD0 (h3.2.trans h.pole.symm)⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨(h.Jm y (hsub hy)).1, ?_⟩
      rintro ⟨r, hr, e⟩
      have h3 := (h.βm r hr.1).2
      rw [e, (h.Jm y (hsub hy)).2] at h3
      exact not_mem_of_ex (h3 ▸ hy) (Or.inr ⟨r, hr.2, rfl⟩)
  · intro hC
    have hCs : connectedComponentIn (D \ β '' Icc s₀ t) 0 ⊆ D \ β '' Icc s₀ t := connectedComponentIn_subset _ _
    have hne : (0 : ℂ) ∈ connectedComponentIn (D \ β '' Icc s₀ t) 0 := by
      have : (connectedComponentIn (D \ β '' Icc s₀ t) 0).Nonempty := ⟨z, hC⟩
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 this)
    have hc : IsPreconnected ((fun z => F (pt z)) '' connectedComponentIn (D \ β '' Icc s₀ t) 0) :=
      isPreconnected_connectedComponentIn.image _ (hFc.mono fun v hv => (hCs hv).1)
    refine hc.subset_connectedComponentIn (x := IGBlueprint.pole) ⟨0, hne, h.pole⟩ ?_ ⟨z, hC, rfl⟩
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    have hvE := hin v (hCs hv).1
    rcases hw with rfl | ⟨r, hr, rfl⟩
    · exact not_mem_of_ex (show pt 0 ∈ Ex γ s₀ from e ▸ hvE) (Or.inl rfl)
    · rcases le_total r s₀ with hrs | hrs
      · exact not_mem_of_ex (show pt (γ r) ∈ Ex γ s₀ from e ▸ hvE) (Or.inr ⟨r, hrs, rfl⟩)
      · refine (hCs hv).2 ⟨r, ⟨hrs, hr⟩, hinj _ (hβD r hrs (e ▸ hvE)) _ (hCs hv).1 ?_⟩
        rw [(h.βm r hrs).2]; exact e

end Slot

end IGBlueprint.Lib.N77_2Fin
