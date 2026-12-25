import QuantumZipper.Proofs.Thm18.G1PsiExtCara
import QuantumZipper.Proofs.Thm18.JordanChord
import QuantumZipper.Proofs.Complex.KernelChordK1
import IGBlueprint.Chordal

/-! # 11-J, the boundary values of the chart of the left side of a simple chord

`ext_exists`: a chart `F` of `leftComponent η` with `F(0) = 0`, `F(∞) = ∞` extends to a continuous injective map `G` of the closed
half-plane (Carathéodory, library), and `G` is on the real points in `(-∞,0] ∪ η[0,∞)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric QuantumZipper QuantumZipper.CA QuantumZipper.CA.Uniformizer QuantumZipper.CA.Kernel

namespace MoT.S11J

variable {η : ℝ → ℂ}

theorem isClosed_chord (hη : IsSimpleChord η) : IsClosed (chordSet η) := isClosed_chordSet hη

/-- The `θ`-curve without an interior point of the chord is connected. -/
theorem theta_diff_chord (hη : IsSimpleChord η) {t : ℝ} (ht : 0 < t) :
    IsPreconnected (thetaCurve η \ {cayley (η t)}) := by
  set a := t / (1 + t) with ha
  have ha01 := div_one_add_mem ht.le
  have ha0 : 0 < a := by positivity
  have hat : chordArc η a = cayley (η t) := by
    unfold chordArc; rw [ite_eq_left ha01.2, stretch_inv ht.le]
  have hS : cayley (η t) ∉ sphere (0 : ℂ) 1 := fun h => by
    have := mem_ball_zero_iff.1 (bijOn_cayley_H.mapsTo (hη.2.2.2.1 t ht))
    rw [mem_sphere_zero_iff_norm] at h; linarith
  have hinj : InjOn (chordArc η) (Icc 0 1) := by
    intro x hx y hy hxy
    unfold chordArc at hxy
    have hne : ∀ z ∈ Icc (0 : ℝ) 1, z < 1 → cayley (η (stretch z)) ≠ 1 := fun z hz h1 =>
      cayley_ne_one (add_I_ne_zero_of_mem_Hbar (chordSet_subset_Hbar hη ⟨_, stretch_nonneg hz.1 h1, rfl⟩))
    split_ifs at hxy with h1 h2 h2
    · have h3 := cayley_injOn_Hbar (chordSet_subset_Hbar hη ⟨_, stretch_nonneg hx.1 h1, rfl⟩)
        (chordSet_subset_Hbar hη ⟨_, stretch_nonneg hy.1 h2, rfl⟩) hxy
      have h4 := hη.2.2.1 (stretch_nonneg hx.1 h1) (stretch_nonneg hy.1 h2) h3
      unfold stretch at h4
      rw [div_eq_div_iff (by linarith) (by linarith)] at h4
      linarith
    · exact absurd hxy (hne x hx h1)
    · exact absurd hxy.symm (hne y hy h2)
    · linarith [hx.2, hy.2]
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha01.1, ha01.2.le⟩
  have e : thetaCurve η \ {cayley (η t)} = (sphere (0 : ℂ) 1 ∪ chordArc η '' Ico 0 a) ∪ chordArc η '' Ioc a 1 := by
    rw [thetaCurve_eq_arc, ← hat]
    ext w
    constructor
    · rintro ⟨h | ⟨x, hx, rfl⟩, h2⟩
      · exact Or.inl (Or.inl h)
      · rcases lt_trichotomy x a with h3 | rfl | h3
        · exact Or.inl (Or.inr ⟨x, ⟨hx.1, h3⟩, rfl⟩)
        · exact absurd rfl h2
        · exact Or.inr ⟨x, ⟨h3, hx.2⟩, rfl⟩
    · rintro ((h | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl h, fun h2 => hS ?_⟩
        rw [mem_singleton_iff] at h2
        rw [← hat, ← h2]; exact h
      · have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans haI.2⟩
        exact ⟨Or.inr ⟨x, hx', rfl⟩, fun h2 => hx.2.ne (hinj hx' haI h2)⟩
      · have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨ha0.le.trans hx.1.le, hx.2⟩
        exact ⟨Or.inr ⟨x, hx', rfl⟩, fun h2 => hx.1.ne' (hinj hx' haI h2)⟩
  have hc := continuousOn_chordArc hη
  rw [e]
  have hs : IsPreconnected (sphere (0 : ℂ) 1) := isPreconnected_sphere (by simp) 0 1
  have h0 : chordArc η 0 = -1 := by simp [chordArc, stretch, hη.1, cayley_zero]
  have h1 : chordArc η 1 = 1 := by simp [chordArc]
  refine (IsPreconnected.union (-1) (by simp) (show (-1 : ℂ) ∈ chordArc η '' Ico 0 a from ⟨0, ⟨le_rfl, ha0⟩, h0⟩) hs (isPreconnected_Ico.image _
    (hc.mono fun x hx => ⟨hx.1, hx.2.le.trans haI.2⟩))).union 1 (Or.inl (by simp)) ⟨1, ⟨ha01.2, le_rfl⟩, h1⟩
    (isPreconnected_Ioc.image _ (hc.mono fun x hx => ⟨ha0.le.trans hx.1.le, hx.2⟩))

/-- A positive real point is not in the closure of the left component. -/
theorem notMem_closure_left (hη : IsSimpleChord η) {y : ℝ} (hy : 0 < y) : (y : ℂ) ∉ closure (leftComponent η) := by
  have hy' : (y : ℂ) ∉ chordSet η := fun h => by
    have := eq_zero_of_mem_chordSet_of_im_nonpos hη h (by simp)
    exact hy.ne' (by exact_mod_cast this)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_chord hη).isOpen_compl _ hy'
  have hη' := isSimpleChord_refl_comp hη
  have hsub : H ∩ ball (y : ℂ) r ⊆ rightComponent η := fun z hz => by
    rw [mem_rightComponent_iff]
    have hrefl : ∀ w : ℂ, dist (refl w) ((-y : ℝ) : ℂ) = dist w y := fun w => by
      rw [← refl_ofReal, dist_eq_norm, dist_eq_norm, ← norm_refl (w - y)]
      congr 1; simp only [Uniformizer.refl, map_sub]; ring
    refine inter_ball_subset_leftComponent (r := r) (neg_lt_zero.2 hy) (fun t ht h => ?_) ⟨refl_mem_H_iff.2 hz.1, ?_⟩
    · rw [mem_ball, Function.comp_apply, hrefl] at h
      exact hb h ⟨t, ht, rfl⟩
    · rw [mem_ball, hrefl]; exact hz.2
  intro hcl
  obtain ⟨z, hzb, hzD⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
  exact Set.disjoint_left.1 (JordanChord.chordSides_disjoint hη) hzD (hsub ⟨leftComponent_subset_H η hzD, hzb⟩)

/-- **The extension of the chart to the closed half-plane.** -/
theorem ext_exists (hη : IsSimpleChord η) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hb : BijOn F H (leftComponent η))
    (hinf : Tendsto F (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ)) :
    ∃ G : ℂ → ℂ, EqOn G F H ∧ ContinuousOn G Hbar ∧ InjOn G Hbar ∧
      ∀ x : ℝ, (∃ y : ℝ, y ≤ 0 ∧ G x = y) ∨ G x ∈ chordSet η := by
  set D := leftComponent η with hD
  have h := carHyp_cayley_comp hη hb hd
  obtain ⟨Φ, hEq, hΦ, hΦf, wInf, -, hInf⟩ := Car.continuousOn_extension h (ulc_thetaCurve hη)
  have hwInf : wInf = 1 := by
    have := Car.neBot_cobounded_inf_H
    exact tendsto_nhds_unique hInf (tendsto_cayley_cobounded.comp hinf)
  have hMaps : MapsTo (cayley ∘ F) H (ball 0 1) := fun z hz => h.bdd (h.bij.mapsTo hz)
  have hΦ1 : ∀ x : ℝ, Φ x ≠ 1 := (Car.eq_of_isPreconnected_diff h hEq hΦ hInf (isPreconnected_thetaCurve_diff_one hη)).2 hwInf
  have hre : ∀ z ∈ Hbar, z ∈ H ∨ z = ((z.re : ℝ) : ℂ) := fun z hz =>
    (show (0 : ℝ) ≤ z.im from hz).lt_or_eq.imp id fun h0 => Complex.ext (by simp) (by simp [← h0])
  have hne : ∀ z ∈ Hbar, Φ z ≠ 1 := fun z hz => by
    rcases hre z hz with h1 | h1
    · rw [hEq h1]; exact ne_one_of_mem_unitBall (hMaps h1)
    · rw [h1]; exact hΦ1 _
  have hcG : ∀ z ∈ Hbar, cayley (cayleyInv (Φ z)) = Φ z := fun z hz => cayley_cayleyInv (hne z hz)
  have hGF : EqOn (cayleyInv ∘ Φ) F H := fun z hz => by
    show cayleyInv (Φ z) = F z
    rw [hEq hz]
    exact cayleyInv_cayley (add_I_ne_zero_of_mem_Hbar (H_subset_Hbar (leftComponent_subset_H η (hb.mapsTo hz))))
  have hGc : ContinuousOn (cayleyInv ∘ Φ) Hbar := continuousOn_cayleyInv.comp hΦ fun z hz => hne z hz
  have hxb : ∀ x : ℝ, (x : ℂ) ∈ Hbar := fun x => ofReal_mem_Hbar' x
  -- the real points
  have hth : ∀ x : ℝ, (∃ y : ℝ, y ≤ 0 ∧ (cayleyInv ∘ Φ) x = y) ∨ (cayleyInv ∘ Φ) x ∈ chordSet η := by
    intro x
    have h1 : Φ x ∈ thetaCurve η \ {1} := ⟨h.frontier_sub (hΦf x), hΦ1 x⟩
    rw [thetaCurve_diff_one hη] at h1
    obtain ⟨w, hw, hwx⟩ := h1
    have hw' : (cayleyInv ∘ Φ) x = w := by
      show cayleyInv (Φ x) = w
      rw [← hwx]; exact cayleyInv_cayley (add_I_ne_zero_of_mem_Hbar (theta_subset_Hbar hη hw))
    rw [hw']
    rcases hw with hw | hw
    · have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [show w.im = 0 from hw])
      refine Or.inl ⟨w.re, ?_, hwr⟩
      by_contra hpos
      refine notMem_closure_left hη (not_le.1 hpos) ?_
      rw [← hwr, ← hw', ← hD, ← hb.image_eq]
      have h2 := ((hGc _ (hxb x)).mono H_subset_Hbar).mem_closure_image
        (by rw [Car.closure_H_eq_Hbar]; exact hxb x)
      rwa [hGF.image_eq] at h2
    · exact Or.inr hw
  have hrinj : ∀ x y : ℝ, Φ x = Φ y → x = y := by
    intro x y hxy
    have hc : IsPreconnected (thetaCurve η \ {Φ x}) := by
      have e := hcG _ (hxb x)
      rcases hth x with ⟨v, hv, h2⟩ | ⟨t, ht, h2⟩
      · rw [show cayleyInv (Φ x) = v from h2] at e
        rw [← e]
        rcases hv.lt_or_eq with h3 | rfl
        · exact isPreconnected_thetaCurve_diff_cayley_neg hη h3
        · rw [Complex.ofReal_zero]; exact isPreconnected_thetaCurve_diff_cayley_zero hη
      · rw [show cayleyInv (Φ x) = η t from h2.symm] at e
        rw [← e]
        rcases (mem_Ici.1 ht).lt_or_eq with h3 | rfl
        · exact theta_diff_chord hη h3
        · rw [hη.1]; exact isPreconnected_thetaCurve_diff_cayley_zero hη
    exact (Car.eq_of_isPreconnected_diff h hEq hΦ hInf hc).1 x y rfl hxy.symm
  have hoff : ∀ x : ℝ, ∀ z ∈ H, Φ x ≠ Φ z := fun x z hz e => by
    have h1 := hΦf x
    rw [h.isOpen.frontier_eq] at h1
    exact h1.2 (by rw [e, hEq hz]; exact h.bij.mapsTo hz)
  refine ⟨cayleyInv ∘ Φ, hGF, hGc, fun a ha b hb' hab => ?_, hth⟩
  have hab' : Φ a = Φ b := by rw [← hcG a ha, ← hcG b hb']; exact congrArg cayley hab
  rcases hre a ha with h1 | h1 <;> rcases hre b hb' with h2 | h2
  · exact h.bij.injOn h1 h2 (by rw [← hEq h1, ← hEq h2, hab'])
  · rw [h2] at hab'; exact absurd hab'.symm (hoff _ _ h1)
  · rw [h1] at hab'; exact absurd hab' (hoff _ _ h2)
  · rw [h1, h2] at hab' ⊢; rw [hrinj _ _ hab']

end MoT.S11J
