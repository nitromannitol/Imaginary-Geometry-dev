import IGBlueprint.Lib.N5_4BufferedTube

/-! Jordan corridors around prescribed planar crosscuts, with full
upper-half-plane collars at the two real endpoints. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N5_4

open N30_1Arc

theorem exists_halfDisk_homeo {R : ℝ} (hR : 0 < R) :
    ∃ B : ℂ ≃ₜ ℂ, B '' ball 0 1 = (H ∩ ball (0:ℂ) R) := by
  obtain ⟨G, -, hG⟩ := exists_homeo_param (continuousOn_loop isArc_u₀ isArc_v₀)
    (injOn_loop isArc_u₀ isArc_v₀ disjoint_u₀_v₀)
  rw [Γ₀_eq, jordanIn_model] at hG
  let S : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (α := ℂ) (R : ℂ)
    (Complex.ofReal_ne_zero.mpr hR.ne')
  refine ⟨G.trans S, ?_⟩
  change (S ∘ G) '' ball 0 1 = _
  rw [image_comp, hG]
  have hS (z : ℂ) : S z ∈ (H ∩ ball (0:ℂ) R) ↔ z ∈ H ∩ D := by
    change (0 < ((R : ℂ) * z).im ∧ (R : ℂ) * z ∈ ball 0 R) ↔
      (0 < z.im ∧ z ∈ ball 0 1)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [mul_pos_iff_of_pos_left hR]
    exact and_congr_right fun _ => by simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hR : R * ‖z‖ < R * 1 ↔ ‖z‖ < 1)
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hS y).2 hy
  · intro hz
    refine ⟨S.symm z, (hS _).1 (by simpa using hz), S.apply_symm_apply z⟩

/-- A planar crosscut with real endpoints admits a bounded embedded
Jordan corridor. Its real boundary contacts are restricted to the
given endpoint neighborhoods, and both endpoints have full collars. -/
theorem exists_crosscut_corridor_with_arc {w : ℝ → ℂ} {a b : ℝ} {O O₀ O₁ : Set ℂ}
    (hw : IsArcFrom w (a : ℂ) (b : ℂ)) (hab : a ≠ b)
    (hin : arcInt w ⊆ H) (hO : IsOpen O) (htube : arc w ⊆ O)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (ha : (a : ℂ) ∈ O₀)
    (hb : (b : ℂ) ∈ O₁) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      g (-1) = (a : ℂ) ∧ g 1 = (b : ℂ) ∧ g '' closedBall 0 1 ⊆ O ∧
      IsOpen (g '' ball 0 1) ∧ g '' ball 0 1 ⊆ H ∧
      (g '' closedBall 0 1) ∩ (Complex.ofReal '' univ) ⊆ O₀ ∪ O₁ ∧
      (∀ x ∈ ({a,b} : Set ℝ), ∃ δ > 0, ball (x : ℂ) δ ∩ H ⊆ g '' ball 0 1) ∧
      g '' ball 0 1 = jordanIn (g '' sphere 0 1) ∧ arcInt w ⊆ g '' ball 0 1 := by
  have hK : IsCompact (arc w) := isCompact_Icc.image_of_continuousOn hw.1
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hBnd : arc w ⊆ ball 0 R := hr.trans (ball_subset_ball (le_max_left _ _))
  have haB : (a : ℂ) ∈ ball 0 R := hBnd ⟨0, by simp, hw.2.2.1⟩
  have hbB : (b : ℂ) ∈ ball 0 R := hBnd ⟨1, by simp, hw.2.2.2⟩
  let V := (H ∩ ball (0:ℂ) R)
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  obtain ⟨B,hB⟩ := exists_halfDisk_homeo hR
  change B '' ball 0 1 = V at hB
  have hBs : B '' sphere 0 1 = frontier V := by
    rw [← hB, ← B.image_frontier, frontier_ball (0:ℂ) one_ne_zero]
  have hreal (x : ℝ) (hx : (x : ℂ) ∈ ball 0 R) : (x : ℂ) ∈ frontier V := by
    rw [frontier, hVo.interior_eq]
    refine ⟨?_, ?_⟩
    · change (x : ℂ) ∈ closure (H ∩ ball 0 R)
      rw [inter_comm]
      refine isOpen_ball.inter_closure ⟨hx, ?_⟩
      change (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      simp
    · intro hx
      have h := hx.1
      change 0 < (x : ℂ).im at h
      simp at h
  let v := B.symm ∘ w
  have hv : IsArcFrom v (B.symm (a : ℂ)) (B.symm (b : ℂ)) :=
    ⟨B.symm.continuous.comp_continuousOn hw.1,
      fun x hx y hy he => hw.2.1 hx hy (B.symm.injective he),
      by simp [v,hw.2.2.1], by simp [v,hw.2.2.2]⟩
  have has : B.symm (a : ℂ) ∈ sphere 0 1 := by
    obtain ⟨z,hz,he⟩ := hBs.symm ▸ hreal a haB
    simpa [← he] using hz
  have hbs : B.symm (b : ℂ) ∈ sphere 0 1 := by
    obtain ⟨z,hz,he⟩ := hBs.symm ▸ hreal b hbB
    simpa [← he] using hz
  have hvint : arcInt v ⊆ ball 0 1 := by
    rintro _ ⟨t,ht,rfl⟩
    have hm : w t ∈ V := ⟨hin ⟨t,ht,rfl⟩,hBnd ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩⟩
    rw [← hB] at hm
    obtain ⟨z,hz,he⟩ := hm
    simpa [v,← he] using hz
  obtain ⟨F,hFc,hFi,hFb,hFs,hFw⟩ := exists_disk_straighten hv has hbs
    (fun he => hab (Complex.ofReal_injective (B.symm.injective he))) hvint
  let P := B ∘ F
  have hPc : ContinuousOn P (closedBall 0 1) := B.continuous.comp_continuousOn hFc
  have hPi : InjOn P (closedBall 0 1) := fun x hx y hy he => hFi hx hy (B.injective he)
  have hPb : P '' ball 0 1 = V := by rw [show P = B ∘ F from rfl,image_comp,hFb,hB]
  have hPs : P '' sphere 0 1 = frontier V := by rw [show P = B ∘ F from rfl,image_comp,hFs,hBs]
  have hPw (t : ℝ) (ht : t ∈ Icc 0 1) : P (u₀ t) = w t := by
    simp [P,hFw t ht,v]
  have hP0 : P (-1) = (a : ℂ) := by simpa [u₀,hw.2.2.1] using hPw 0 (by simp)
  have hP1 : P 1 = (b : ℂ) := by simpa [isArc_u₀.2.2.2,hw.2.2.2] using hPw 1 (by simp)
  have hdiam : P '' (Complex.ofReal '' Icc (-1) 1) ⊆ O := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have hs : (t+1)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he : u₀ ((t+1)/2) = (t : ℂ) := by unfold u₀; congr 1; ring
    rw [← he,hPw _ hs]
    exact htube ⟨_,hs,rfl⟩
  obtain ⟨g,hgc,hgi,hg0,hg1,hgO,hgo,hgV,hcontact,hcollar,hj,hcore⟩ :=
    exists_buffered_disk_with_diameter hPc hPi hPb hVo hO hdiam hO₀ hO₁ (hP0.symm ▸ ha) (hP1.symm ▸ hb)
  refine ⟨g,hgc,hgi,hg0.trans hP0,hg1.trans hP1,hgO,hgo,
    hgV.trans inter_subset_left,?_,?_,hj,?_⟩
  · rintro z ⟨hz,⟨x,-,rfl⟩⟩
    have hcl : g '' closedBall 0 1 ⊆ closure (g '' ball 0 1) := by
      rw [← closure_ball (0:ℂ) one_ne_zero]
      exact (by rw [closure_ball (0:ℂ) one_ne_zero]; exact hgc : ContinuousOn g (closure (ball 0 1))).image_closure
    have hxcl := closure_mono hgV (hcl hz)
    have hxb : (x : ℂ) ∈ frontier V := by
      rw [frontier,hVo.interior_eq]
      refine ⟨hxcl,?_⟩
      intro h
      have hi := h.1
      change 0 < (x : ℂ).im at hi
      simp at hi
    exact hcontact ⟨hz,hPs.symm ▸ hxb⟩
  · intro x hx
    have hxB : (x : ℂ) ∈ ball 0 R := by rcases hx with rfl | rfl <;> assumption
    obtain ⟨d,hd,hdB⟩ := Metric.isOpen_iff.1 isOpen_ball _ hxB
    obtain ⟨δ,hδ,hδg⟩ : ∃ δ > 0, ball (x : ℂ) δ ∩ V ⊆ g '' ball 0 1 := by
      rcases hx with rfl | rfl
      · simpa [hP0] using hcollar (-1) (by simp)
      · simpa [hP1] using hcollar 1 (by simp)
    refine ⟨min d δ, lt_min hd hδ, ?_⟩
    intro z hz
    exact hδg ⟨ball_subset_ball (min_le_right _ _) hz.1,
      hz.2, hdB (ball_subset_ball (min_le_left _ _) hz.1)⟩
  · rintro _ ⟨t,ht,rfl⟩
    have ht' : (2*t-1:ℝ)∈Ioo (-1) 1 := by constructor <;> linarith [ht.1,ht.2]
    rw [←hPw t (Ioo_subset_Icc_self ht)]
    exact hcore ⟨u₀ t,⟨2*t-1,ht',rfl⟩,rfl⟩

theorem exists_crosscut_corridor {w : ℝ → ℂ} {a b : ℝ} {O O₀ O₁ : Set ℂ}
    (hw : IsArcFrom w (a : ℂ) (b : ℂ)) (hab : a ≠ b)
    (hin : arcInt w ⊆ H) (hO : IsOpen O) (htube : arc w ⊆ O)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (ha : (a : ℂ) ∈ O₀)
    (hb : (b : ℂ) ∈ O₁) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      g (-1) = (a : ℂ) ∧ g 1 = (b : ℂ) ∧ g '' closedBall 0 1 ⊆ O ∧
      IsOpen (g '' ball 0 1) ∧ g '' ball 0 1 ⊆ H ∧
      (g '' closedBall 0 1) ∩ (Complex.ofReal '' univ) ⊆ O₀ ∪ O₁ ∧
      (∀ x ∈ ({a,b} : Set ℝ), ∃ δ > 0, ball (x : ℂ) δ ∩ H ⊆ g '' ball 0 1) ∧
      g '' ball 0 1 = jordanIn (g '' sphere 0 1) := by
  obtain ⟨g,hgc,hgi,hg0,hg1,hgO,hgo,hgH,hcontact,hcollar,hj,-⟩ :=
    exists_crosscut_corridor_with_arc hw hab hin hO htube hO₀ hO₁ ha hb
  exact ⟨g,hgc,hgi,hg0,hg1,hgO,hgo,hgH,hcontact,hcollar,hj⟩

end IGBlueprint.Lib.N5_4
