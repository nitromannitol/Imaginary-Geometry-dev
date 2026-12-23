import IGBlueprint.Lib.N79_1RulPstDtnUni
import IGBlueprint.Lib.N79_1RulWalTop

/-!
# `DiskTurn` (step 1b of 79.1): the past of the line is off the disk

`off_late`: before its visit of a contact the line does not meet the later part of a continued wall. `off_disk`: nor the closed disk. `entry`: hence the
secants of the line from the entrance have the turn `T 0 z + arg z`, for each turn `T` with `Fits` and `Walls`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulDtn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulWal IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1Rul (Fits)

variable {P : ℝ → ℂ} {σ₀ M : ℝ}

theorem off_late {F Fh : ℝ → ℂ} {T T₁ Y h a : ℝ} (X : N79_1RulWal.Fin F Fh T T₁ M Y h) (pos : ∀ t, 0 ≤ t → 0 ≤ (F t).re) (a0 : 0 ≤ a)
    (e : P σ₀ = Fh a) (neg : ∀ r < 0, (P r).re < 0) (left : ∀ r < σ₀, (P r).re < M) (before : ∀ r, 0 ≤ r → r < σ₀ → ∀ x, P r = F x → x < a) :
    ∀ r ≤ σ₀, ∀ v, a < v → P r ≠ Fh v := by
  intro r hr v hv h
  rcases hr.lt_or_eq with hr | rfl
  · rcases le_total v T with h1 | h1
    · rw [X.early v h1] at h
      rcases lt_or_ge r 0 with h2 | h2
      · have h3 := neg r h2
        rw [h] at h3; linarith [pos v (a0.trans hv.le)]
      · exact absurd (before r h2 hr v h) (not_lt.2 hv.le)
    · have h2 := left r hr
      rw [h] at h2; linarith [X.re_ge h1]
  · exact hv.ne (X.proper.inj (e.symm.trans h))

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {l l' Fh Kh : ℝ → ℂ} {a a' b b' : ℝ}

/-- **The past of the line is off the closed disk.** -/
theorem off_disk (hD : D ∈ I.disks A second) (Q : Plane I D (localCoord D.chart) l l') (W : N79_1RulWal.Wall (localCoord D.chart) Fh Kh a a' b b') (hP : ProperLine P)
    (e : P σ₀ = localCoord D.chart 0) (neg : ∀ r < 0, (P r).re < 0) (s1 : ∀ r ≤ σ₀, ∀ v, a < v → P r ≠ Fh v) (s2 : ∀ r ≤ σ₀, ∀ v, b < v → P r ≠ Kh v)
    {τ σ : ℝ → ℝ} (h1 : N79_1RulWal.Runs (fun x : ℝ => localCoord D.chart ((1 * x : ℝ) : ℂ)) Fh a a' τ)
    (h2 : N79_1RulWal.Runs (fun x : ℝ => localCoord D.chart ((-1 * x : ℝ) : ℂ)) Kh b b' σ) :
    ∀ r < σ₀, ∀ z ∈ closure H, P r ≠ localCoord D.chart z := by
  have hm : D.marked := hD.2.1
  set f := localCoord D.chart with hf
  have him : D.chart '' half = D.U := (N79_1Rul.chart_strip hm).1.1.1.2.2.1.image_eq
  have cH : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz => N4_5.pt_mem_closure_half (mem_cl.1 hz)
  -- the exit is on the lower wall
  have hexit : D.chart pole = pt (Fh a') := by
    have h1 : Tendsto (fun x : ℝ => ((x : ℝ) : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 (closure H)) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun x => real_cl x)⟩
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
      simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact tendsto_abs_atTop_atTop
    have h2 : Tendsto (fun x : ℝ => pt (x : ℂ)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => cH _ (real_cl x)⟩
      refine Tendsto.comp ?_ (h1.mono_right inf_le_left)
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    have h3 := (N79_1Rul.chart_cont hm pole N1_1.pole_mem_closure_half).tendsto.comp h2
    have h4 : Tendsto (fun x : ℝ => pt (f (x : ℂ))) atTop (𝓝 (pt (Fh a'))) := (pt_emb.continuous.tendsto _).comp (W.lim.comp h1)
    exact tendsto_nhds_unique h3 (h4.congr fun x => (Q.val _ (real_cl x)).symm)
  have f0 : 0 ≤ (f 0).re := by
    have : (0 : ℂ) ∈ closure H := mem_cl.2 le_rfl
    exact closure_minimal (show f '' H ⊆ {w | 0 ≤ w.re} by rintro _ ⟨z, hz, rfl⟩; exact (Q.strip z hz).1.le)
      (isClosed_le continuous_const Complex.continuous_re) (Q.cont.image_closure ⟨0, this, rfl⟩)
  -- the past is off the boundary
  have hbd : ∀ r < σ₀, ∀ x ∈ closure half, x ∉ half → pt (P r) ≠ D.chart x := by
    intro r hr x hx hxn h
    by_cases hp : x = pole
    · rw [hp, hexit] at h
      exact s1 r hr.le a' W.haa (pt_emb.injective h)
    obtain ⟨z, rfl⟩ := exists_pt hp
    have hz0 : 0 ≤ z.im := N59_2Fin.closure_half_im hx
    have hz : z = ((z.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp
        by_contra hne
        exact hxn ⟨z, show 0 < z.im from lt_of_le_of_ne hz0 (Ne.symm hne), rfl⟩
    rw [Q.val z (mem_cl.2 hz0)] at h
    replace h := pt_emb.injective h
    obtain ⟨y, hy⟩ : ∃ y : ℝ, z = y := ⟨_, hz⟩
    subst hy
    rcases lt_trichotomy y 0 with hy | hy | hy
    · have h3 := h2.eq (-y) (by linarith)
      simp only [neg_mul_neg, one_mul] at h3
      exact s2 r hr.le _ (h2.gt (by linarith : 0 < -y)) (h.trans h3.symm)
    · rw [hy, Complex.ofReal_zero, ← e] at h
      exact hr.ne (hP.inj h)
    · have h3 := h1.eq y hy.le
      simp only [one_mul] at h3
      exact s1 r hr.le _ (h1.gt hy) (h.trans h3.symm)
  -- connectedness of the past
  have hK : IsClosed (D.chart '' closure half) := (N79_1Rul.isCompact_half.image_of_continuousOn (N79_1Rul.chart_cont hm)).isClosed
  have hPc : Continuous fun r => pt (P r) := pt_emb.continuous.comp hP.cont
  have hO : IsOpen D.U := (N79_1Rul.chart_strip hm).1.1.1.2.1.1
  have hsub : Iio σ₀ ⊆ (fun r => pt (P r)) ⁻¹' (D.chart '' closure half)ᶜ := by
    have hs0 : 0 ≤ σ₀ := by by_contra hn; have := neg _ (not_le.1 hn); rw [e] at this; linarith
    refine isPreconnected_Iio.subset_left_of_subset_union (hK.isOpen_compl.preimage hPc) (hO.preimage hPc) ?_ (fun r hr => ?_)
      ⟨-1, show (-1:ℝ) < σ₀ by linarith, ?_⟩
    · refine Set.disjoint_left.2 fun r h1 h2 => h1 ?_
      have h2 : pt (P r) ∈ D.U := h2
      rw [← him] at h2; exact image_mono subset_closure h2
    · by_cases h : pt (P r) ∈ D.chart '' closure half
      · right
        obtain ⟨x, hx, h1⟩ := h
        by_cases hxh : x ∈ half
        · show pt (P r) ∈ D.U
          rw [← him]; exact ⟨x, hxh, h1⟩
        · exact absurd h1.symm (hbd r hr x hx hxh)
      · exact Or.inl h
    · rintro ⟨x, hx, h1⟩
      by_cases hxh : x ∈ half
      · obtain ⟨z, hz, rfl⟩ := hxh
        rw [Q.val z (subset_closure hz)] at h1
        have h2 := (Q.strip z hz).1
        rw [show f z = P (-1) from pt_emb.injective h1] at h2
        linarith [neg (-1) (by norm_num)]
      · exact hbd (-1) (by linarith) x hx hxh h1.symm
  intro r hr z hz h
  exact hsub hr ⟨pt z, cH z hz, (Q.val z hz).trans (congrArg pt h.symm)⟩

variable {φ φ' : ℝ → ℝ} {e e' s₀ s₀' h₀ Y Y' : ℝ}

/-- **The secants from the entrance**, for a turn which fits the held line. -/
theorem entry (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) (hP : ProperLine P) (he : D.enter = pt (P σ₀))
    (neg : ∀ r < 0, (P r).re < 0) (left : ∀ r < σ₀, (P r).re < I.modulus)
    (before : ∀ a b, 0 ≤ a → D.enter = pt (dev l s₀ h₀ a) → dev l s₀ h₀ a = dev l' s₀' h₀ b → ∀ r, 0 ≤ r → r < σ₀ →
      (∀ x, P r = dev l s₀ h₀ x → x < a) ∧ ∀ x, P r = dev l' s₀' h₀ x → x < b)
    {T : ℂ → ℂ → ℝ} {α : ℂ → ℝ} (hfit : Fits I A second D T α) (hw : N79_1Rul.Walls I A second D α) :
    Plane I D (localCoord D.chart) l l' ∧ P σ₀ = localCoord D.chart 0 ∧
      ∀ z ∈ closure H, z ≠ 0 → ∀ u, σ₀ < u → P u = localCoord D.chart z → logSecants univ P σ₀ u = T 0 z + z.arg := by
  obtain ⟨Fh, Kh, T₁, T₁', h, h', a, a', b, b', Q, a0, b0, hen, hab, G⟩ := chart_good X hD
  have R := X.P.X
  have Dt := duet_of X.P
  obtain ⟨caT, cbT⟩ := Dt.contact hab
  have eF : P σ₀ = Fh a := by rw [G.X.early a caT.le]; exact pt_emb.injective (he.symm.trans hen)
  have eK : P σ₀ = Kh b := by rw [G.X'.early b cbT.le, ← hab]; exact pt_emb.injective (he.symm.trans hen)
  have e0 : P σ₀ = localCoord D.chart 0 := eF.trans G.W.zF.symm
  have bf := before a b a0 hen hab
  have s1 := off_late G.X Dt.pF a0 eF neg left fun r h1 h2 => (bf r h1 h2).1
  have s2 := off_late G.X' Dt.pK b0 eK neg left fun r h1 h2 => (bf r h1 h2).2
  obtain ⟨T', τ, σ, hT', h1, h2, h3, h4⟩ := G.W.turns Q.diff G.dis
  have s3 := off_disk hD Q G.W hP e0 neg s1 s2 h1 h2
  have L : Flank .right (localCoord D.chart) Fh a a' T' τ := ⟨h1, fun x hx y hy hxy => by
    have ex : |x| = x := by have := (ray_abs hx).1; simpa [Side.sign] using this
    have ey : |y| = y := by have := (ray_abs hy).1; simpa [Side.sign] using this
    rw [h3 _ _ (abs_nonneg x) hxy, ex, ey]
    show _ = _ + (0:ℝ); rw [add_zero]⟩
  have B : Bank l (N79_1Rul.rail I A second .right) Fh φ e s₀ h₀ T₁ I.modulus Y h :=
    ⟨R.D, X.joint, Dt.sF, G.X, X.rep, lt_one R.s1 R.wide R.D.re0 R.right, R.re⟩
  have hre : ∀ z ∈ closure H, 0 ≤ (localCoord D.chart z).re := fun z hz =>
    closure_minimal (show localCoord D.chart '' H ⊆ {w | 0 ≤ w.re} by rintro _ ⟨z, hz, rfl⟩; exact (Q.strip z hz).1.le)
      (isClosed_le continuous_const Complex.continuous_re) (Q.cont.image_closure ⟨z, hz, rfl⟩)
  refine ⟨Q, e0, fun z hz hz0 u hu hu' => ?_⟩
  rw [turn_eq B L Q a0 G.ha R.lt G.low hT' hfit hw hz hz0]
  have h5 := h3 0 1 le_rfl one_pos
  rw [h1.zero] at h5
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h5
  have h6 := h1.eq 1 zero_le_one
  simp only [mul_one, Complex.ofReal_one] at h6
  exact entrance_turn Q.cont Q.inj hT' hre G.X.proper hP e0 (h1.gt one_pos) G.W.zF.symm h6 h5 s1 s3 hz hz0 hu hu'

end IGBlueprint.Lib.N79_1RulDtn

#print axioms IGBlueprint.Lib.N79_1RulDtn.entry
