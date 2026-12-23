import IGBlueprint.Lib.N63_3FinBRea
import IGBlueprint.Lib.N63_3FinCnt
import IGBlueprint.Lib.N63_3FinBLnd
import IGBlueprint.Lib.N62_4CorStep
import IGBlueprint.Lib.N6_3Nest

/-!
# Node 63.3: two curves at one genuine contact

**`out_con`**: two stages of one field, seen through charts `M₁` and `M₂`, arrive together at a genuine point with the same weight on both. Then they go
on together. The contact may be a limit of earlier contacts, so this is the second clause of 4.6 (`cnt_step`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads cap_pts)
open IGBlueprint.Lib.N6_3Nest (cdisk semiCap semiCap_valid onSphere_hCap closure_semi halfDisk_sub_cdisk isCompact_cdisk)

variable {M₁ M₂ : SphereMap} {s : Side} {k φ v ρ : ℝ} {S V : Set Sample} {U : Window} {O : SphereMap} {h : Fld U} {w w₁ w₂ : Word} {c₁ c₂ : Curve}
  {g₁ g₂ : HField} {X₁ X₂ : Stage} {t₁ t₂ x₁ x₂ : ℝ}

theorem semi_cl (hρ : 0 < ρ) : closure (onSphere (semiCap ρ).inside) = pt '' cdisk ρ := by
  show closure (onSphere (hCap ρ)) = _
  rw [onSphere_hCap, closure_semi hρ]

/-- The view through a map of the half disc. -/
theorem good_view {F : ℂ → ℂ} {a : ℂ → ℝ} (hρ : 0 < ρ) (hw : w.ready) (hc : ContinuousOn F (cdisk ρ)) (hi : InjOn F (cdisk ρ)) (hu : MapsTo F (halfDisk ρ) H)
    (hd : DifferentiableOn ℂ F (halfDisk ρ)) (hl : Lift (halfDisk ρ) F a) (hm : StrictMonoOn (fun x : ℝ => (F x).re) (Icc (-ρ) ρ))
    (hr : ∀ x ∈ Ioo (-ρ) ρ, (F (x : ℂ)).im = 0 ∧ (F (x : ℂ)).re ∈ s.ray ∧ (F (x : ℂ)).re ∉ w.marks ∧ w.cum s |(F (x : ℂ)).re| = v) :
    (⟨w, atInfinity F, a⟩ : BankView).good (semiCap ρ) v s := by
  have hp : points (semiCap ρ).inside = halfDisk ρ := cap_pts ρ
  show w.ready ∧ ContinuousOn (atInfinity F) (closure (onSphere (semiCap ρ).inside)) ∧ InjOn (atInfinity F) (closure (onSphere (semiCap ρ).inside)) ∧ _ ∧ _ ∧ _
  rw [semi_cl hρ]
  refine ⟨hw, ?_, ?_, ?_, ?_, by rw [hp]; exact hd, by rw [hp]; exact hl, hm, fun x hx => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousWithinAt (fun p : Sph => F (value p)) (pt '' cdisk ρ) (pt z) :=
      ContinuousWithinAt.comp (g := F) (f := value) (t := cdisk ρ) (hc z hz) (N1_1.continuousAt_value z).continuousWithinAt (by rintro _ ⟨u, hu, rfl⟩; exact hu)
    refine (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt h1).congr ?_ rfl
    rintro _ ⟨u, -, rfl⟩; rfl
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨u, hu, rfl⟩ e
    exact congrArg pt (hi hz hu (OnePoint.coe_injective e))
  · show MapsTo _ (onSphere (hCap ρ)) half
    rw [onSphere_hCap]
    rintro _ ⟨z, hz, rfl⟩; exact ⟨F z, hu hz, rfl⟩
  · rintro ⟨_, ⟨z, -, rfl⟩, e⟩; exact OnePoint.coe_ne_infty _ e
  · obtain ⟨h1, h2, h3, h4⟩ := hr x hx
    exact ⟨_, h2, congrArg pt (Complex.ext (by simp) (by simp [h1])), h3, h4⟩

theorem inv_of {f : SphereMap} {D : Set Sph} (hi : InjOn f D) {p : Sph} (hp : p ∈ D) : InverseOn f D (f p) = p := by
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec (p := fun x => x ∈ D ∧ f x = f p) ⟨p, hp, rfl⟩
  exact hi h1 hp h2

theorem Gm.mono_real {G : ℂ → ℂ} {R : ℝ} (H : Gm G R) (hρ : ρ < R) : StrictMonoOn (fun x : ℝ => (G x).re) (Icc (-ρ) ρ) := by
  have h1 : ∀ x : ℝ, |x| < R → HasDerivAt (fun x : ℝ => (G x).re) (deriv G x).re x := fun x hx =>
    (H.diff.differentiableAt (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]))).hasDerivAt.real_of_complex
  have h2 : ∀ x ∈ Icc (-ρ) ρ, |x| < R := fun x hx => (abs_le.2 hx).trans_lt hρ
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => (h1 x (h2 x hx)).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(h1 x (h2 x (interior_subset hx))).deriv]
  exact (H.real x (h2 x (interior_subset hx))).2.2

theorem cdisk_ball {R : ℝ} (hρ : ρ < R) : cdisk ρ ⊆ ball (0 : ℂ) R := fun z hz => by rw [mem_ball_zero_iff]; exact hz.2.trans_lt hρ

theorem cdisk_real {x : ℝ} (hx : x ∈ Icc (-ρ) ρ) : (x : ℂ) ∈ cdisk ρ := ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx⟩

/-- **Two curves at one genuine contact.** -/
theorem out_con (hU : Uni k V) (hk : flowing k) (hv : -2 < v) (hSV : S ⊆ V) (I₁ : N63_1Fin.Inc M₁) (I₂ : N63_1Fin.Inc M₂)
    (St₁ : Str k S w₁ g₁ c₁ X₁) (St₂ : Str k S w₂ g₂ c₂ X₂) (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1) (hx₁ : c₁.run t₁ = realPt x₁)
    (hx₂ : c₂.run t₂ = realPt x₂) (hs₁ : x₁ ∈ s.ray) (hs₂ : x₂ ∈ s.ray) (hm₁ : x₁ ∉ w₁.marks) (hm₂ : x₂ ∉ w₂.marks) (hv₁ : w₁.cum s |x₁| = v)
    (hv₂ : w₂.cum s |x₂| = v) (hy₁ : ∀ᶠ x in 𝓝 x₁, M₁ (realPt x) ∈ range realPt) (hy₂ : ∀ᶠ x in 𝓝 x₂, M₂ (realPt x) ∈ range realPt)
    (f₁ : Rdg (chi k) φ (localCoord (O ∘ M₁)) g₁ h) (f₂ : Rdg (chi k) φ (localCoord (O ∘ M₂)) g₂ h)
    (HI : Inc (fun u => M₁ (c₁.run u)) (fun u => M₂ (c₂.run u)) t₁ t₂) : Out (fun u => M₁ (c₁.run u)) (fun u => M₂ (c₂.run u)) t₁ t₂ := by
  have h0 : M₁ (realPt x₁) = M₂ (realPt x₂) := by have := HI.eq; simp only [hx₁, hx₂] at this; exact this
  obtain ⟨ε₁, hε₁, n₁, b₁⟩ := mov_read St₁.good.reads St₁.legal.1 hs₁ hm₁ hv₁
  obtain ⟨ε₂, hε₂, n₂, b₂⟩ := mov_read St₂.good.reads St₂.legal.1 hs₂ hm₂ hv₂
  obtain ⟨r₂, hr₂, hr₂', hi, G, R, HG, hrel⟩ := real_germ I₁ I₂ hy₁ hy₂ h0 (half_pos hε₂)
  -- the fields
  have f₁' := (move_rdg (chi k) x₁ g₁).comp f₁
  have f₂' := (move_rdg (chi k) x₂ g₂).comp f₂
  obtain ⟨ϑ, ϑd, ϑe, ϑr⟩ := HG.log
  obtain ⟨n, hn⟩ := fld_germ f₁' f₂' HG (fun z hz => by
    show value (O (M₁ (pt (z + x₁)))) = value (O (M₂ (pt (G z + x₂))))
    rw [(hrel z (le_of_lt hz.1) (by have := hz.2; rwa [mem_ball_zero_iff] at this)).2]) ϑd ϑe
  have hn0 := turn_free hk ⟨ε₁, hε₁, b₁⟩ ⟨ε₂, hε₂, b₂⟩ HG ϑd ϑr hn
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  -- the cap
  obtain ⟨ρ, hρ, hρR, hρε⟩ : ∃ ρ > 0, ρ < R ∧ ρ < ε₁ :=
    ⟨min R ε₁ / 2, half_pos (lt_min HG.pos hε₁), (half_lt_self (lt_min HG.pos hε₁)).trans_le (min_le_left _ _), (half_lt_self (lt_min HG.pos hε₁)).trans_le (min_le_right _ _)⟩
  have hbR := cdisk_ball hρR
  have hhb : halfDisk ρ ⊆ ball (0 : ℂ) R := (halfDisk_sub_cdisk ρ).trans hbR
  set A : BankView := ⟨w₁, atInfinity fun z => z + x₁, fun _ => 0⟩ with hA
  set B : BankView := ⟨w₂, atInfinity fun z => G z + x₂, fun z => (ϑ z).im⟩ with hB
  have hGn : ∀ z ∈ cdisk ρ, ‖G z‖ ≤ r₂ := fun z hz => (hrel z hz.1 (hz.2.trans_lt hρR)).1
  have gA : A.good (semiCap ρ) v s := by
    refine good_view hρ St₁.good.ready (by fun_prop) (fun z _ w _ e => add_right_cancel e) (fun z hz => N63_1Fin.H_real hz.1 x₁) (by fun_prop)
      ⟨continuousOn_const, fun z _ => ?_⟩ (fun x _ y _ hxy => ?_) fun x hx => ?_
    · have : deriv (fun z : ℂ => z + (x₁ : ℂ)) z = 1 := by simp
      rw [this]; exact ⟨one_ne_zero, by simp [cis]⟩
    · show ((x : ℂ) + (x₁ : ℂ)).re < ((y : ℂ) + (x₁ : ℂ)).re
      simpa using hxy
    · have e : ((x : ℂ) + (x₁ : ℂ)).re = x + x₁ := by simp
      show ((x : ℂ) + (x₁ : ℂ)).im = 0 ∧ _
      rw [e]
      exact ⟨by simp, n₁ _ (by rw [mem_ball, Real.dist_eq, add_sub_cancel_right]; exact (abs_lt.2 hx).trans hρε)⟩
  have gB : B.good (semiCap ρ) v s := by
    refine good_view hρ St₂.good.ready ((HG.diff.continuousOn.mono hbR).add continuousOn_const) (fun z hz w hw e => HG.inj (hbR hz) (hbR hw) (add_right_cancel e))
      (fun z hz => N63_1Fin.H_real (HG.up ⟨hz.1, hhb hz⟩) x₂) ((HG.diff.mono hhb).add_const _)
      ⟨Complex.continuous_im.comp_continuousOn (ϑd.continuousOn.mono hhb), fun z hz => ?_⟩ (fun x hx y hy hxy => ?_) fun x hx => ?_
    · have h1 : deriv (fun z => G z + (x₂ : ℂ)) z = deriv G z := deriv_add_const _
      rw [h1, ← ϑe z (hhb hz)]; exact N49_1Fin.argOf_exp _
    · show (G x + (x₂ : ℂ)).re < (G y + (x₂ : ℂ)).re
      have := HG.mono_real hρR hx hy hxy
      simpa using this
    · have h1 := (HG.real x ((abs_lt.2 hx).trans hρR)).1
      have h2 := hGn _ (cdisk_real ⟨hx.1.le, hx.2.le⟩)
      have e : (G x + (x₂ : ℂ)).re = (G x).re + x₂ := by simp
      show (G x + (x₂ : ℂ)).im = 0 ∧ _
      rw [e]
      refine ⟨by simp [h1], n₂ _ ?_⟩
      rw [mem_ball, Real.dist_eq, add_sub_cancel_right]
      exact ((Complex.abs_re_le_norm _).trans h2).trans_lt (by linarith)
  have hread : A.read (semiCap ρ) k g₁ = B.read (semiCap ρ) k g₂ := by
    have hp : points (hCap ρ) = halfDisk ρ := cap_pts ρ
    have hc2 : hCap ρ ≤ hCap R := fun z h => by
      have h1 : z ∈ points (hCap ρ) := h
      show z ∈ points (hCap R)
      rw [cap_pts] at h1 ⊢; exact ⟨h1.1, ball_subset_ball hρR.le h1.2⟩
    have m : ∀ (x : ℝ) (g : HField), moveField hWin (x : ℂ) 0 g = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) g := fun _ _ => rfl
    have d : ∀ x : ℝ, DifferentiableOn ℂ (fun z : ℂ => z + (x : ℂ)) (points hWin) := fun x => by fun_prop
    have i : ∀ x : ℝ, InjOn (fun z : ℂ => z + (x : ℂ)) (points hWin) := fun x z _ w _ e => add_right_cancel e
    have j : ∀ x : ℝ, MapsTo (fun z : ℂ => z + (x : ℂ)) (points hWin) (points hWin) := fun x z hz => N63_1Fin.H_real hz x
    have e1 : A.read (semiCap ρ) k g₁ = restrictField (hCap ρ) (moveField hWin (x₁ : ℂ) 0 g₁) := by
      rw [m, N21_2.restrictField_pullAdd (cap_win ρ) (d x₁) (i x₁) (j x₁) continuousOn_const]
      exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp [hA]) _
    have e2 : B.read (semiCap ρ) k g₂ = restrictField (hCap ρ) (coordField (hCap R) G (fun z => (ϑ z).im) (chi k) (moveField hWin (x₂ : ℂ) 0 g₂)) := by
      have hG1 : DifferentiableOn ℂ G (points (hCap R)) := by rw [cap_pts]; exact HG.diff.mono fun z hz => hz.2
      have hG2 : InjOn G (points (hCap R)) := by rw [cap_pts]; exact HG.inj.mono fun z hz => hz.2
      have hG3 : MapsTo G (points (hCap R)) (points hWin) := by rw [cap_pts]; exact fun z hz => HG.up hz
      have hG4 : ContinuousOn (fun z => -chi k * (ϑ z).im) (points (hCap R)) := by
        rw [cap_pts]; exact (Complex.continuous_im.comp_continuousOn (ϑd.continuousOn.mono fun z hz => hz.2)).const_mul _
      unfold coordField
      rw [N21_2.restrictField_pullAdd hc2 hG1 hG2 hG3 hG4, m, N4_6FieldCompose.pullAdd_comp (d x₂) (i x₂) (j x₂) continuousOn_const
        (hG1.mono hc2) (hG2.mono hc2) (hG3.mono_left hc2) (hG4.mono hc2)]
      exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp [hB]) _
    rw [e1, e2, ← hn, N21_2.restrictField_trans hc2 (cap_win R)]
  have hp : points (semiCap ρ).inside = halfDisk ρ := cap_pts ρ
  have hstep := cnt_step hU (semiCap_valid hρ) hv gA gB (fun x hx => ⟨0, tendsto_const_nhds, by
      have h1 : ContinuousAt (fun z => (ϑ z).im) (x : ℂ) := Complex.continuous_im.continuousAt.comp
        (ϑd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hbR (cdisk_real ⟨hx.1.le, hx.2.le⟩))))
      have h2 := h1.tendsto
      rw [ϑr x ((abs_lt.2 hx).trans hρR)] at h2
      exact h2.mono_left nhdsWithin_le_nhds⟩)
    (cnt_det (v := v) (s := s) hk.1 hSV St₁.good St₁.legal St₁.life St₁.seed) (cnt_det (v := v) (s := s) hk.1 hSV St₂.good St₂.legal St₂.life St₂.seed) hread
  rw [St₁.path, St₂.path] at hstep
  -- the arrival
  obtain ⟨T₀, hT₀, s₀, κ, HK⟩ := HI
  set D := closure (onSphere (semiCap ρ).inside) with hD
  have hDe : D = pt '' cdisk ρ := semi_cl hρ
  have hDc : IsCompact D := by rw [hDe]; exact (isCompact_cdisk ρ).image OnePoint.continuous_coe
  have nA := N14_1.continuousOn_inverseOn hDc gA.2.1 gA.2.2.1
  have nB := N14_1.continuousOn_inverseOn hDc gB.2.1 gB.2.2.1
  have cont₁ : Continuous c₁.run := N60_4Fin.run_cont c₁
  have cont₂ : Continuous c₂.run := N60_4Fin.run_cont c₂
  have hrelD : ∀ z ∈ cdisk ρ, M₁ (pt (z + x₁)) = M₂ (pt (G z + x₂)) := fun z hz => (hrel z hz.1 (hz.2.trans_lt hρR)).2
  have i1 : t₁ ∈ Icc T₀ t₁ := ⟨hT₀.le, le_rfl⟩
  -- late times
  obtain ⟨u, hu0, huT, hut, hlate⟩ : ∃ u, 0 ≤ u ∧ T₀ ≤ u ∧ u < t₁ ∧ ∀ t ∈ Icc u t₁, 0 ≤ κ t ∧ c₁.run t ∈ pt '' ball (x₁ : ℂ) ρ ∧ c₂.run (κ t) ∈ pt '' ball (x₂ : ℂ) r₂ := by
    have hκ : Tendsto κ (𝓝[Icc T₀ t₁] t₁) (𝓝 t₂) := by have := (HK.cont t₁ i1).tendsto; rwa [HK.hi] at this
    have a1 : ∀ᶠ t in 𝓝[Icc T₀ t₁] t₁, 0 ≤ κ t := (hκ.eventually (lt_mem_nhds ht₂.1)).mono fun _ h => h.le
    have a2 : ∀ᶠ t in 𝓝[Icc T₀ t₁] t₁, c₁.run t ∈ pt '' ball (x₁ : ℂ) ρ := nhdsWithin_le_nhds (cont₁.continuousAt.preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by rw [hx₁]; exact ⟨x₁, mem_ball_self hρ, rfl⟩)))
    have a3 : ∀ᶠ t in 𝓝[Icc T₀ t₁] t₁, c₂.run (κ t) ∈ pt '' ball (x₂ : ℂ) r₂ := hκ (cont₂.continuousAt.preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by rw [hx₂]; exact ⟨x₂, mem_ball_self hr₂, rfl⟩)))
    obtain ⟨e, he, hE⟩ := Metric.mem_nhdsWithin_iff.1 (a1.and (a2.and a3))
    refine ⟨max (max T₀ 0) (t₁ - e / 2), (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_left _ _),
      max_lt (max_lt hT₀ ht₁.1) (by linarith), fun t ht => hE ⟨?_, ?_, ht.2⟩⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right (max T₀ 0) (t₁ - e / 2)).trans ht.1, ht.2]
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans ht.1
  have HK' := HK.part huT le_rfl
  rw [HK.hi] at HK'
  have hκu : κ u < t₂ := HK'.lt hut
  have hκm := HK'.maps hut.le
  have key : ∀ t ∈ Icc u t₁, ∃ z ∈ cdisk ρ, c₁.run t = A.f (pt z) ∧ c₂.run (κ t) = B.f (pt z) := fun t ht => by
    obtain ⟨h1, ⟨z', hz', e1⟩, ⟨y', hy', e2⟩⟩ := hlate t ht
    have h2 := St₁.cl ⟨hu0.trans ht.1, ht.2.trans ht₁.2.le⟩
    have h3 := St₂.cl ⟨h1, (hκm ht).2.trans ht₂.2.le⟩
    rw [← e1] at h2; rw [← e2] at h3
    have h4 : 0 ≤ (z' - (x₁ : ℂ)).im := by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact N1_1.mem_closure_half h2
    have h5 : z' - (x₁ : ℂ) ∈ cdisk ρ := ⟨h4, by have := mem_ball.1 hz'; rw [Complex.dist_eq] at this; exact this.le⟩
    refine ⟨z' - x₁, h5, by rw [← e1]; show _ = pt (z' - (x₁ : ℂ) + x₁); rw [sub_add_cancel], ?_⟩
    have h6 : M₂ (pt y') = M₂ (pt (G (z' - x₁) + x₂)) := by
      rw [← hrelD _ h5, sub_add_cancel, e1, e2]; exact (HK'.eq t ht).symm
    rw [← e2]
    refine hi ⟨y', ⟨ball_subset_closedBall hy', N29_7Fin.mem_clH.2 (N1_1.mem_closure_half h3)⟩, rfl⟩ ⟨_, ⟨?_, N29_7Fin.mem_clH.2 ?_⟩, rfl⟩ h6
    · rw [mem_closedBall, Complex.dist_eq, add_sub_cancel_right]; exact hGn _ h5
    · rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact HG.im h4 (h5.2.trans_lt hρR)
  have hinD : ∀ z ∈ cdisk ρ, pt z ∈ D := fun z hz => by rw [hDe]; exact ⟨z, hz, rfl⟩
  have k1 : c₁.run '' Icc u t₁ ⊆ A.f '' D := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, e, -⟩ := key t ht; exact ⟨_, hinD z hz, e.symm⟩
  have k2 : c₂.run '' Icc (κ u) t₂ ⊆ B.f '' D := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := HK'.onto hut.le hy
    obtain ⟨z, hz, -, e⟩ := key t ht; exact ⟨_, hinD z hz, e.symm⟩
  have o1 : A.f (realPt 0) = c₁.run t₁ := by rw [hx₁]; show pt (((0 : ℝ) : ℂ) + (x₁ : ℂ)) = _; rw [Complex.ofReal_zero, zero_add]; rfl
  have o2 : B.f (realPt 0) = c₂.run t₂ := by rw [hx₂]; show pt (G ((0 : ℝ) : ℂ) + (x₂ : ℂ)) = _; rw [Complex.ofReal_zero, HG.zero, zero_add]; rfl
  have sub1 : ∀ {a b : ℝ}, 0 ≤ a → b < 1 → Icc a b ⊆ Ico (0 : ℝ) 1 := fun ha hb x hx => ⟨ha.trans hx.1, hx.2.trans_lt hb⟩
  have cl1 : A.clear (semiCap ρ) c₁ u t₁ 0 := by
    refine ⟨hu0, hut, ht₁.2, o1.symm, k1, ?_, N62_4Cor.part_simple hu0 hut ht₁.2.le (St₁.inj.mono (sub1 hu0 ht₁.2))⟩
    rw [o1]
    rintro ⟨x, hx, e⟩
    exact absurd (St₁.inj ⟨hx.1, (hx.2.trans_lt hut).trans ht₁.2⟩ ⟨ht₁.1.le, ht₁.2⟩ e) (hx.2.trans_lt hut).ne
  have hκ0 : 0 ≤ κ u := (hlate u ⟨le_rfl, hut.le⟩).1
  have cl2 : B.clear (semiCap ρ) c₂ (κ u) t₂ 0 := by
    refine ⟨hκ0, hκu, ht₂.2, o2.symm, k2, ?_, N62_4Cor.part_simple hκ0 hκu ht₂.2.le (St₂.inj.mono (sub1 hκ0 ht₂.2))⟩
    rw [o2]
    rintro ⟨x, hx, e⟩
    exact absurd (St₂.inj ⟨hx.1, (hx.2.trans_lt hκu).trans ht₂.2⟩ ⟨ht₂.1.le, ht₂.2⟩ e) (hx.2.trans_lt hκu).ne
  have p1 : A.piece (semiCap ρ) c₁ u t₁ = arc (fun t => InverseOn A.f D (c₁.run t)) u t₁ := piece_arc hut.le (nA.mono k1)
  have p2 : B.piece (semiCap ρ) c₂ (κ u) t₂ = arc (fun t => InverseOn B.f D (c₂.run t)) (κ u) t₂ := piece_arc hκu.le (nB.mono k2)
  have hpc : A.piece (semiCap ρ) c₁ u t₁ = B.piece (semiCap ρ) c₂ (κ u) t₂ := by
    rw [p1, p2]
    refine arc_of_agr hut (nB.comp cont₂.continuousOn fun y hy => k2 ⟨y, hy, rfl⟩) (φ := κ) ⟨HK'.cont, HK'.mono, rfl, HK'.hi, fun t ht => ?_⟩
    obtain ⟨z, hz, e1, e2⟩ := key t ht
    show InverseOn A.f D (c₁.run t) = InverseOn B.f D (c₂.run (κ t))
    rw [e1, e2, inv_of gA.2.2.1 (hinD z hz), inv_of gB.2.2.1 (hinD z hz)]
  -- the departure
  obtain ⟨b, e, hb, hb1, he, he1, q1, q2, q3, -⟩ := hstep 0 ⟨neg_lt_zero.2 hρ, hρ⟩ u t₁ (κ u) t₂ cl1 cl2 hpc
  have q1' : c₁.run '' Icc t₁ b ⊆ A.f '' D := q1
  have q2' : c₂.run '' Icc t₂ e ⊆ B.f '' D := q2
  have mov : ∀ {f : SphereMap} {c : Curve} {a b : ℝ}, InjOn c.run (Ico 0 1) → 0 ≤ a → b ≤ 1 → c.run '' Icc a b ⊆ f '' D → Mov (fun t => InverseOn f D (c.run t)) a b := by
    intro f c a b hc ha hb hs x hx y hy hxy
    have hm : (x + y) / 2 ∈ Icc x y := ⟨by linarith, by linarith⟩
    refine ⟨_, hm, fun e => ?_⟩
    have e : InverseOn f D (c.run ((x + y) / 2)) = InverseOn f D (c.run x) := e
    have h1 : ∀ r ∈ Icc a b, f (InverseOn f D (c.run r)) = c.run r := fun r hr =>
      (Classical.epsilon_spec (p := fun p => p ∈ D ∧ f p = c.run r) (hs ⟨r, hr, rfl⟩)).2
    have h2 := (h1 _ ⟨hx.1.trans hm.1, hm.2.trans hy.2⟩).symm.trans ((congrArg f e).trans (h1 x hx))
    have := hc ⟨ha.trans (hx.1.trans hm.1), by linarith [hy.2]⟩ ⟨ha.trans hx.1, by linarith [hy.2]⟩ h2
    linarith
  have q4 : A.piece (semiCap ρ) c₁ t₁ b = arc (fun t => InverseOn A.f D (c₁.run t)) t₁ b := piece_arc hb.le (nA.mono q1')
  have q5 : B.piece (semiCap ρ) c₂ t₂ e = arc (fun t => InverseOn B.f D (c₂.run t)) t₂ e := piece_arc he.le (nB.mono q2')
  rw [q4, q5] at q3
  obtain ⟨χ, HX⟩ := agr_of_arc hb he (nA.comp cont₁.continuousOn fun y hy => q1' ⟨y, hy, rfl⟩) (nB.comp cont₂.continuousOn fun y hy => q2' ⟨y, hy, rfl⟩)
    (mov St₁.inj ht₁.1.le hb1 q1') (mov St₂.inj ht₂.1.le he1 q2') q3
  refine ⟨b, hb, e, χ, HX.cont, HX.mono, HX.lo, HX.hi, fun t ht => ?_⟩
  obtain ⟨p, hp, e1⟩ := q1' ⟨t, ht, rfl⟩
  obtain ⟨p', hp', e2⟩ := q2' ⟨χ t, HX.maps hb.le ht, rfl⟩
  have e3 : InverseOn A.f D (c₁.run t) = InverseOn B.f D (c₂.run (χ t)) := HX.eq t ht
  rw [← e1, ← e2, inv_of gA.2.2.1 hp, inv_of gB.2.2.1 hp'] at e3
  show M₁ (c₁.run t) = M₂ (c₂.run (χ t))
  rw [← e1, ← e2, ← e3]
  rw [hDe] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  exact hrelD z hz

end IGBlueprint.Lib.N63_3Fin
