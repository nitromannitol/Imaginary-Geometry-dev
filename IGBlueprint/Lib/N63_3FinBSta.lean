import IGBlueprint.Lib.N63_3FinBVew
import IGBlueprint.Lib.N62_8FinBkGerm

/-!
# Node 63.3: two launches at the end of one curve

**`out_beg`**: `P` is a curve in the half-plane which lands on the line at the time `t₀`. The charts `M₁` and `M₂` of two launches follow `P` on one side
and the line on the other side, and `M₂` is a chart of the whole complement of `P`. With the same weights the two launches run together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)

variable {M₁ M₂ : SphereMap} {s : Side} {p₀ k φ q t₀ : ℝ} {S : Set Sample} {U : Window} {O : SphereMap} {h : Fld U} {w₁ w₂ : Word} {c₁ c₂ : Curve}
  {g₁ g₂ : HField} {P : ℝ → Sph}

/-- A chart of the complement of a curve. -/
structure Whole (M : SphereMap) (P : ℝ → Sph) (t₀ : ℝ) (s : Side) (p₀ : ℝ) : Prop where
  fin : ∀ z : ℂ, 0 ≤ z.im → M (pt z) ≠ pole
  bdd : ∀ C : ℝ, ∃ D : ℝ, ∀ z ∈ H, ‖localCoord M z‖ ≤ C → ‖z‖ ≤ D
  all : ∀ C ⊆ H, IsPreconnected C → (∀ w ∈ C, ∀ r ∈ Icc 0 t₀, pt w ≠ P r) → (∃ v : ℝ, s.sign * p₀ < s.sign * v ∧ (v : ℂ) ∈ closure C) →
    C ⊆ localCoord M '' H
  side : ∀ y v : ℝ, M (realPt y) = realPt v → s.sign * p₀ < s.sign * v → 0 < s.sign * y
  base : ∀ y : ℝ, M (realPt y) = realPt p₀ → 0 ≤ s.sign * y → y = 0

theorem lc_cont {M : SphereMap} {A : Set ℂ} (hc : ContinuousOn (fun z : ℂ => M (pt z)) A) (hn : ∀ z ∈ A, M (pt z) ≠ pole) : ContinuousOn (localCoord M) A :=
  fun z hz => ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hn z hz)) (hc z hz)

/-- **Two launches at the end of one curve.** -/
theorem out_beg (hk : flowing k) (hR : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) (I₁ : N63_1Fin.Inc M₁) (I₂ : N63_1Fin.Inc M₂)
    (h₁ : (w₁, (c₁, g₁)) ∈ S) (h₂ : (w₂, (c₂, g₂)) ∈ S) (a₁ : w₁.cum s 0 = q) (b₁ : w₁.cum s.opp 0 = 0) (a₂ : w₂.cum s 0 = q) (b₂ : w₂.cum s.opp 0 = 0)
    (hP : ContinuousOn P (Icc 0 t₀)) (hne : ∀ r ∈ Ico 0 t₀, P r ≠ P t₀) (B₁ : Bk P t₀ M₁ s) (B₂ : Bk P t₀ M₂ s) (F : Fw M₁ s p₀) (W : Whole M₂ P t₀ s p₀)
    (f₁ : Rdg (chi k) φ (localCoord (O ∘ M₁)) g₁ h) (f₂ : Rdg (chi k) φ (localCoord (O ∘ M₂)) g₂ h) :
    Out (fun u => M₁ (c₁.run u)) (fun u => M₂ (c₂.run u)) 0 0 := by
  have hz0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hHc : ∀ z : ℂ, z ∈ N59_2Fin.Hc ↔ 0 ≤ z.im := fun z => Iff.rfl
  -- the chart of the complement
  set f := localCoord M₂ with hf
  set E := f '' H with hE
  set g := Function.invFunOn f H with hg
  have hinj : InjOn f H := lc_inj I₂
  have hgf : ∀ z ∈ H, g (f z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hgE : ∀ v ∈ E, g v ∈ H ∧ f (g v) = v := fun v hv => ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have C : N62_8Fin.Flap E f g := ⟨lc_cont (inc_cts I₂) W.fin, I₂.diff, fun z hz => ⟨z, hz, rfl⟩,
    SmallGammaGeodesics.CC.differentiableOn_leftInv N29_7Fin.H_open I₂.diff hinj hgf, fun v hv => (hgE v hv).1, hgf, fun v hv => (hgE v hv).2, W.bdd⟩
  obtain ⟨ε₁, hε₁, hoff⟩ := off_past I₁ B₁ hP hne
  obtain ⟨a, ha, hon⟩ := B₂.onto
  obtain ⟨ε₂, hε₂, ρ, -, -, -, ρi, ρe⟩ := B₁.small ha
  obtain ⟨f0, ε₃, hε₃, F1⟩ := F
  have hfin : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (0 : ℂ), M₁ (pt z) ≠ pole := by
    refine (inc_cts I₁ 0 (by simp)).eventually (isOpen_compl_singleton.mem_nhds ?_)
    show M₁ (pt 0) ≠ pole
    rw [f0]; exact OnePoint.coe_ne_infty _
  obtain ⟨ε₄, hε₄, F2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hfin)
  obtain ⟨r, hr, d1, d2, d3, d4⟩ : ∃ r > 0, r ≤ ε₁ ∧ r ≤ ε₂ ∧ r ≤ ε₃ ∧ r ≤ ε₄ :=
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hbr : ∀ z ∈ ball (((0 : ℝ) : ℂ)) r, ‖z‖ < r := fun z hz => by rwa [hz0, mem_ball_zero_iff] at hz
  -- the line of the first chart is not in the open image
  have hline : ∀ y : ℝ, |y| < r → localCoord M₁ y ∉ E := fun y hy => by
    have hab : |s.sign * y| = |y| := by cases s <;> simp [Side.sign]
    have hreal : ∀ v : ℝ, M₁ (realPt y) = realPt v → localCoord M₁ y ∉ E := fun v hv => by
      rintro ⟨z, hz, e⟩
      have h1 : 0 < (f z).im := (inc_pt I₂ hz).2
      rw [e] at h1
      have h2 : localCoord M₁ y = (v : ℂ) := by show value (M₁ (realPt y)) = _; rw [hv]; rfl
      rw [h2] at h1; simp at h1
    rcases lt_trichotomy (s.sign * y) 0 with h | h | h
    · rw [← hab, abs_of_neg h] at hy
      have h3 : -(s.sign * y) ∈ Icc 0 ε₂ := ⟨by linarith, hy.le.trans d2⟩
      have h4 := ρe _ h3
      have hsq : s.sign * (s.sign * y) = y := by cases s <;> simp [Side.sign]
      rw [mul_neg, neg_neg, hsq] at h4
      obtain ⟨x, hx⟩ := hon _ ⟨(ρi _ h3).1.le, (ρi _ h3).2⟩
      rintro ⟨z, hz, e⟩
      refine inc_real I₂ x ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      rw [hx, ← h4, (inc_pt I₂ hz).1]
      show pt (f z) = _
      rw [e]
      exact N4_5.pt_value' (F2 y (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, ← hab, abs_of_neg h]; exact hy.trans_le d4) (by simp))
    · have h3 : y = 0 := by cases s <;> simpa [Side.sign] using h
      exact hreal p₀ (by rw [h3, ← f0]; exact congrArg M₁ (congrArg pt hz0))
    · rw [← hab, abs_of_pos h] at hy
      obtain ⟨v, -, h3⟩ := F1 _ ⟨h, hy.trans_le d3⟩
      have hsq : s.sign * (s.sign * y) = y := by cases s <;> simp [Side.sign]
      rw [hsq] at h3; exact hreal v h3
  have hlc : ContinuousOn (localCoord M₁) (ball ((0 : ℝ) : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) :=
    lc_cont ((inc_cts I₁).mono fun z hz => hz.2) fun z hz => F2 z (by rw [mem_ball_zero_iff]; exact (hbr z hz.1).trans_le d4) hz.2
  have hmE : MapsTo (localCoord M₁) (ball ((0 : ℝ) : ℂ) r ∩ H) E := by
    have hsb : ball ((0 : ℝ) : ℂ) r ∩ H ⊆ ball ((0 : ℝ) : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} := fun z hz => ⟨hz.1, show 0 ≤ z.im from le_of_lt hz.2⟩
    have hcv : IsPreconnected (ball ((0 : ℝ) : ℂ) r ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    refine mapsTo_iff_image_subset.2 (W.all _ ?_ (hcv.image _ (hlc.mono hsb)) ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩; exact (inc_pt I₁ hz.2).2
    · rintro _ ⟨z, hz, rfl⟩ u hu
      rw [← (inc_pt I₁ hz.2).1]; exact hoff z hz.2 ((hbr z hz.1).trans_le d1) u hu
    · obtain ⟨v, h7, h8⟩ := F1 (r / 2) ⟨half_pos hr, (half_lt_self hr).trans_le d3⟩
      have hxm : ((s.sign * (r / 2) : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := by
        rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, show |s.sign * (r / 2)| = |r / 2| by cases s <;> simp [Side.sign],
          abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      have hx0 : (0 : ℝ) ≤ ((s.sign * (r / 2) : ℝ) : ℂ).im := by simp
      refine ⟨v, h7, ?_⟩
      have h9 : localCoord M₁ ((s.sign * (r / 2) : ℝ) : ℂ) = (v : ℂ) := by show value (M₁ (realPt _)) = _; rw [h8]; rfl
      rw [← h9]
      exact ((hlc _ ⟨hxm, hx0⟩).mono hsb).mem_closure_image (isOpen_ball.inter_closure ⟨hxm, N59_2Fin.mem_closure_uh hx0⟩)
  obtain ⟨G, δ, hδ, hδr, hRH, hup, hl, hfG, hre⟩ := C.collar (ψ := localCoord M₁) (p := 0) hr hlc
    (I₁.diff.mono fun z hz => hz.2) hmE
    ((lc_inj I₁).mono fun z hz => hz.2) (fun y hy => hline y (by have := hbr _ hy; rwa [Complex.norm_real, Real.norm_eq_abs] at this))
  -- the relation
  have hrel : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < δ → 0 ≤ (G z).im → M₂ (pt (G z)) = M₁ (pt z) := fun z hz hlt hG => by
    have h3 := hfG z (by rw [hz0, mem_ball_zero_iff]; exact hlt) hz
    rw [← N4_5.pt_value' (W.fin (G z) hG), ← N4_5.pt_value' (F2 z (by rw [mem_ball_zero_iff]; linarith) hz)]
    exact congrArg pt h3
  have hGr : ∀ x : ℝ, |x| < δ → G x = (((G x).re : ℝ) : ℂ) := fun x hx =>
    Complex.ext (by simp) (by simp [hRH.real x (by rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx)])
  have hG0 : G 0 = 0 := by
    have h3 := hGr 0 (by simpa using hδ)
    rw [hz0] at h3
    have h4 := hrel 0 (by simp) (by simpa using hδ) (by rw [h3]; simp)
    rw [f0, h3] at h4
    have hcg : ContinuousAt G 0 := by
      have := hRH.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
      rwa [hz0] at this
    have h5 : Tendsto (fun x : ℝ => s.sign * (G ((s.sign * x : ℝ) : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 (s.sign * (G 0).re)) := by
      have h6 : Tendsto (fun x : ℝ => ((s.sign * x : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have : Continuous fun x : ℝ => ((s.sign * x : ℝ) : ℂ) := by fun_prop
        have h7 := this.tendsto 0
        simpa using h7
      exact ((Complex.continuous_re.tendsto _).comp (hcg.tendsto.comp (h6.mono_left nhdsWithin_le_nhds))).const_mul _
    have h6 : 0 ≤ s.sign * (G 0).re := by
      refine ge_of_tendsto h5 ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (hr.trans_le d3))] with x hx
      have hxa : |s.sign * x| = x := by
        rw [show |s.sign * x| = |x| by cases s <;> simp [Side.sign], abs_of_pos hx.1]
      have hxδ : |s.sign * x| < δ := by rw [hxa]; exact hx.2.trans_le (min_le_left _ _)
      obtain ⟨v, h7, h8⟩ := F1 x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
      have h9 := hGr _ hxδ
      have h10 := hrel ((s.sign * x : ℝ) : ℂ) (by simp) (by rwa [Complex.norm_real, Real.norm_eq_abs]) (by rw [h9]; simp)
      rw [h9] at h10
      exact (W.side _ v (h10.trans h8) h7).le
    rw [h3, W.base _ h4 h6, hz0]
  obtain ⟨Ψ, r', ρ', hr', hrδ, hgm⟩ := N59_2Fin.exists_germ hδ hRH hl hre
  have hsub := ball_subset_ball (x := (0 : ℂ)) hrδ
  have hm : ∀ z ∈ ball (0 : ℂ) δ, z ∈ ball (((0 : ℝ) : ℂ)) δ := fun z hz => by rwa [hz0]
  have HG : Gm G r' := by
    refine ⟨hr', by have := hRH.diff.mono (ball_subset_ball hrδ); rwa [hz0] at this, by have := hgm.injG; rwa [hz0] at this, hG0, fun z hz => ?_, fun x hx => ?_, fun z hz => hl z (hm z (hsub hz))⟩
    · have h3 := hm z (hsub hz.2)
      rw [hup z h3 hz.1]
      exact (hgE _ (hmE ⟨ball_subset_ball hδr h3, hz.1⟩)).1
    · have h3 : (x : ℂ) ∈ ball (((0 : ℝ) : ℂ)) δ := hm _ (hsub (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx))
      exact ⟨hRH.real x h3, hRH.deriv.real x h3, hre _ h3⟩
  exact out_start hk hR hRd I₁ I₂ h₁ h₂ a₁ b₁ a₂ b₂ f₁ f₂ HG fun z hz =>
    (hrel z (le_of_lt hz.1) (by have := hsub hz.2; rwa [mem_ball_zero_iff] at this) (le_of_lt (HG.up hz))).symm

end IGBlueprint.Lib.N63_3Fin
