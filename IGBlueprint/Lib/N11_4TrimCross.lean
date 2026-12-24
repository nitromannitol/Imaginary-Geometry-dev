import IGBlueprint.Lib.N11_4TrimCutPoint
import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 11.4: two continua off a region cannot alternate on the boundary of its chart

If `C` and `Y` are disjoint closed connected sets off the region `U` of a chart of the half-plane, the boundary values of the chart cannot be
in `Y`, `C`, `Y`, `C` at `x1 < x2 < x3 < ∞`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Cross

open Set Filter Topology Complex Metric
open scoped Real Pointwise
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4CutPoint

/-! ## Loops made of two paths -/

def glue (γ1 γ2 : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 2 then γ1 (2 * t) else γ2 (2 * t - 1)

theorem glue_cont {γ1 γ2 : ℝ → ℂ} (h1 : Continuous γ1) (h2 : Continuous γ2) (h : γ1 1 = γ2 0) : Continuous (glue γ1 γ2) :=
  Continuous.if_le (h1.comp (continuous_const.mul continuous_id)) (h2.comp ((continuous_const.mul continuous_id).sub continuous_const))
    continuous_id continuous_const (fun t ht => by rw [show t = 1 / 2 from ht]; norm_num; exact h)

theorem glue_sub (γ1 γ2 : ℝ → ℂ) (w : ℂ) : (fun t => glue γ1 γ2 t - w) = glue (fun t => γ1 t - w) (fun t => γ2 t - w) := by
  funext t; unfold glue; split_ifs <;> rfl

theorem glue_one (γ1 γ2 : ℝ → ℂ) : glue γ1 γ2 1 = γ2 1 := by
  unfold glue; rw [if_neg (by norm_num)]; norm_num

theorem glue_zero (γ1 γ2 : ℝ → ℂ) : glue γ1 γ2 0 = γ1 0 := by
  unfold glue; rw [if_pos (by norm_num)]; norm_num

theorem glue_mem {γ1 γ2 : ℝ → ℂ} {K : Set ℂ} (h1 : ∀ t, γ1 t ∈ K) (h2 : ∀ t, γ2 t ∈ K) (t : ℝ) : glue γ1 γ2 t ∈ K := by
  unfold glue; split_ifs
  exacts [h1 _, h2 _]

theorem turns_glue {γ1 γ2 : ℝ → ℂ} {n1 n2 : ℂ} (h1 : Turns γ1 n1) (h2 : Turns γ2 n2) (h : γ1 1 = γ2 0) :
    Turns (glue γ1 γ2) (n1 + n2) := by
  obtain ⟨L1, c1, e1, d1⟩ := h1
  obtain ⟨L2, c2, e2, d2⟩ := h2
  refine ⟨glue L1 (fun t => L2 t - L2 0 + L1 1), glue_cont c1 ((c2.sub continuous_const).add continuous_const) (by ring),
    fun t => ?_, ?_⟩
  · unfold glue; split_ifs
    · exact e1 _
    · have z0 : γ2 0 ≠ 0 := e2 0 ▸ exp_ne_zero _
      rw [exp_add, exp_sub, e2, e2, e1, h, div_mul_cancel₀ _ z0]
  · rw [glue_one, glue_zero, ← d1, ← d2]; ring

theorem turns_reverse {γ : ℝ → ℂ} {n : ℂ} (h : Turns γ n) : Turns (fun t => γ (1 - t)) (-n) := by
  obtain ⟨L, c, e, d⟩ := h
  refine ⟨fun t => L (1 - t), c.comp (continuous_const.sub continuous_id), fun t => e _, ?_⟩
  simp only [sub_self, sub_zero]
  rw [← d]; ring

/-- The turns of a loop are the same about all points of a connected set which misses a closed set holding the loop. -/
theorem turns_const {Γ : ℝ → ℂ} (hΓ : Continuous Γ) {K S : Set ℂ} (hK : IsClosed K) (hm : ∀ t, Γ t ∈ K) (hl : Γ 1 = Γ 0)
    (hS : IsPreconnected S) (dis : Disjoint S K) {w w' : ℂ} (hw : w ∈ S) (hw' : w' ∈ S) {n : ℂ}
    (h : Turns (fun t => Γ t - w) n) : Turns (fun t => Γ t - w') n := by
  have ne : ∀ v ∈ S, ∀ t, Γ t - v ≠ 0 := fun v hv t e => disjoint_left.1 dis hv (sub_eq_zero.1 e ▸ hm t)
  have ex : ∀ v : S, ∃ k, Turns (fun t => Γ t - (v : ℂ)) k := fun v => exists_turns (hΓ.sub continuous_const) (ne v v.2)
  choose N hN using ex
  have Nc : IsLocallyConstant N := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have h1 : ∀ᶠ v' in 𝓝 (v : ℂ), Turns (fun t => Γ t - v') (N v) := by
      have vK : (v : ℂ) ∈ Kᶜ := disjoint_left.1 dis v.2
      obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 hK.isOpen_compl (v : ℂ) vK
      filter_upwards [ball_mem_nhds (v : ℂ) δ0] with v' hv'
      refine turns_loop_near (hΓ.sub continuous_const) (hΓ.sub continuous_const) (hN v)
        (show Γ 1 - _ = Γ 0 - _ by rw [hl]) (show Γ 1 - v' = Γ 0 - v' by rw [hl]) fun t => ?_
      have e : Γ t - v' - (Γ t - v) = v - v' := by ring
      show ‖Γ t - v' - (Γ t - v)‖ < ‖Γ t - v‖
      rw [e]
      have h2 : δ ≤ ‖Γ t - v‖ := le_of_not_gt fun k =>
        hδ (show Γ t ∈ ball (v : ℂ) δ by rwa [mem_ball, dist_eq_norm]) (hm t)
      refine lt_of_lt_of_le ?_ h2
      rw [← dist_eq_norm, dist_comm]; exact hv'
    exact (continuous_subtype_val.continuousAt.eventually h1).mono fun v' h => (hN v').unique h
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have e : N ⟨w, hw⟩ = N ⟨w', hw'⟩ := Nc.apply_eq_of_preconnectedSpace _ _
  have h1 : N ⟨w, hw⟩ = n := (hN _).unique h
  exact h1 ▸ e ▸ hN ⟨w', hw'⟩

/-! ## The semicircle and the segment below it -/

/-- The turns of the boundary values along the semicircle differ from those along the segment by the turns of the half-disc. -/
theorem semi {F : ℂ → ℂ} (hc : ContinuousOn F {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ F {z | 0 < z.im})
    (hi : InjOn F {z | 0 < z.im}) (hb : ∀ x : ℝ, F x ∉ F '' {z | 0 < z.im}) {m r : ℝ} (r0 : 0 < r) {z : ℂ} (hz : 0 < z.im)
    (off : ∀ t, arc m r t ≠ z) {A S a s : ℂ} (hA : Turns (fun t => F (arc m r t) - F z) A)
    (hS : Turns (fun t => F (seg m r t) - F z) S) (ha : Turns (fun t => arc m r t - z) a)
    (hs : Turns (fun t => seg m r t - z) s) : A - S = a - s := by
  set H : Set ℂ := {z | 0 < z.im} with hH
  set K : Set ℂ := {z | 0 ≤ z.im} with hK
  have Ho : IsOpen H := isOpen_lt continuous_const continuous_im
  have HK : H ⊆ K := fun z hz => le_of_lt (show 0 < z.im from hz)
  have zH : z ∈ H := hz
  have aK : ∀ t, arc m r t ∈ K := fun t => by
    show 0 ≤ (arc m r t).im
    rw [arc_im]
    have h0 : (0 : ℝ) ≤ max 0 (min t 1) := le_max_left _ _
    have h1 : max 0 (min t 1) ≤ (1 : ℝ) := max_le zero_le_one (min_le_right _ _)
    exact mul_nonneg r0.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
      (mul_le_of_le_one_right Real.pi_pos.le h1))
  have sK : ∀ t, seg m r t ∈ K := fun t => by
    show 0 ≤ (seg m r t).im
    exact le_of_eq (ofReal_im _).symm
  set g : ℂ → ℂ := fun ζ => dslope F z ζ with hg
  have gc : ContinuousOn g K := fun ζ hζ => by
    by_cases h : ζ = z
    · subst h
      have hdz : DifferentiableAt ℂ F ζ := hd.differentiableAt (Ho.mem_nhds zH)
      exact (continuousAt_dslope_same.2 hdz).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne h).2 (hc ζ hζ)
  have g0 : ∀ ζ ∈ K, g ζ ≠ 0 := fun ζ hζ => by
    by_cases h : ζ = z
    · rw [h, hg]
      show dslope F z z ≠ 0
      rw [dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn Ho hd hi zH
    · show dslope F z ζ ≠ 0
      rw [dslope_of_ne _ h, slope_def_field]
      refine div_ne_zero (sub_ne_zero.2 fun e => ?_) (sub_ne_zero.2 h)
      rcases (show 0 ≤ ζ.im from hζ).eq_or_lt with h0 | h0
      · have eζ : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
        exact hb ζ.re ⟨z, zH, by rw [← eζ, e]⟩
      · exact h (hi h0 zH e)
  have gF : ∀ ζ : ℂ, g ζ * (ζ - z) = F ζ - F z := fun ζ => by
    rw [mul_comm, ← smul_eq_mul]
    exact sub_smul_dslope F z ζ
  obtain ⟨n, h1⟩ := exists_turns (gc.comp_continuous (continuous_arc m r) aK) (fun t => g0 _ (aK t))
  have h2 : Turns (fun t => g (seg m r t)) n := by
    set τ : ℝ → ℝ := fun s => max 0 (min s 1) with hτ
    have τc : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
    have τ0 : ∀ s, 0 ≤ τ s := fun s => le_max_left _ _
    have τ1 : ∀ s, τ s ≤ 1 := fun s => max_le zero_le_one (min_le_right _ _)
    set P : ℝ × ℝ → ℂ := fun p => (1 - τ p.1 : ℝ) • arc m r p.2 + (τ p.1 : ℝ) • seg m r p.2 with hP
    have PK : ∀ p, P p ∈ K := fun p => by
      show 0 ≤ (P p).im
      simp only [hP, add_im, smul_im, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith [τ1 p.1]) (aK p.2)) (mul_nonneg (τ0 p.1) (sK p.2))
    have Pc : Continuous P :=
      ((continuous_const.sub (τc.comp continuous_fst)).smul ((continuous_arc m r).comp continuous_snd)).add
        ((τc.comp continuous_fst).smul ((continuous_seg m r).comp continuous_snd))
    obtain ⟨L, Lc, eL⟩ := exists_log (f := fun p => g (P p)) ((0, 0) : ℝ × ℝ) (gc.comp_continuous Pc PK) (fun p => g0 _ (PK p))
    have P0 : ∀ t, P (0, t) = arc m r t := fun t => by simp [hP, hτ]
    have P1 : ∀ t, P (1, t) = seg m r t := fun t => by simp [hP, hτ]
    have ends : ∀ s t, t = 0 ∨ t = 1 → P (s, t) = P (0, t) := fun s t ht => by
      have e : arc m r t = seg m r t := by
        rcases ht with rfl | rfl
        · rw [arc_zero, seg_zero]
        · rw [arc_one, seg_one]
      simp only [hP, ← e]
      rw [← add_smul, ← add_smul]
      simp
    have inv : ∀ t, t = 0 ∨ t = 1 → L (1, t) - L (0, t) = L (0, t) - L (0, t) := fun t ht => by
      have c1 : Continuous fun s : ℝ => L (s, t) := Lc.comp (continuous_id.prodMk continuous_const)
      exact log_const c1 continuous_const (fun s => by
        show exp (L (s, t)) = exp (L (0, t))
        rw [eL, eL, ends s t ht]) (1 : ℝ) 0
    have i0 := sub_eq_zero.1 ((inv 0 (Or.inl rfl)).trans (sub_self _))
    have i1 := sub_eq_zero.1 ((inv 1 (Or.inr rfl)).trans (sub_self _))
    have A : Turns (fun t => g (arc m r t)) (L (0, 1) - L (0, 0)) :=
      ⟨fun t => L (0, t), Lc.comp (continuous_const.prodMk continuous_id), fun t => by rw [eL, P0], rfl⟩
    have B : Turns (fun t => g (seg m r t)) (L (1, 1) - L (1, 0)) :=
      ⟨fun t => L (1, t), Lc.comp (continuous_const.prodMk continuous_id), fun t => by rw [eL, P1], rfl⟩
    rwa [h1.unique A, ← i0, ← i1]
  have X := h1.mul ha
  have Y := h2.mul hs
  simp only [Function.comp_apply, gF] at X Y
  rw [hA.unique X, hS.unique Y]
  ring

/-! ## The statement in the plane -/

theorem cross_plane {F : ℂ → ℂ} (hc : ContinuousOn F {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ F {z | 0 < z.im})
    (hi : InjOn F {z | 0 < z.im}) (hb : ∀ x : ℝ, F x ∉ F '' {z | 0 < z.im}) {x1 x2 x3 : ℝ} (h12 : x1 < x2) (h23 : x2 < x3) {c4 : ℂ}
    (h4 : Tendsto (fun t : ℝ => F (x2 + t * I)) atTop (𝓝 c4)) {C Y : Set ℂ} (Cc : IsClosed C) (Yc : IsCompact Y)
    (Cp : IsPreconnected C) (Yp : IsPreconnected Y) (CU : Disjoint C (F '' {z | 0 < z.im})) (YU : Disjoint Y (F '' {z | 0 < z.im}))
    (CY : Disjoint C Y) (h1 : F x1 ∈ Y) (h2 : F x2 ∈ C) (h3 : F x3 ∈ Y) (h4C : c4 ∈ C) : False := by
  set H : Set ℂ := {z | 0 < z.im} with hH
  set K : Set ℂ := {z | 0 ≤ z.im} with hK
  have HK' : H ⊆ K := fun z hz => le_of_lt (show 0 < z.im from hz)
  set m : ℝ := (x1 + x3) / 2 with hm
  set r : ℝ := (x3 - x1) / 2 with hr'
  have r0 : 0 < r := by rw [hr']; linarith
  have e3 : m + r = x3 := by rw [hm, hr']; ring
  have e1 : m - r = x1 := by rw [hm, hr']; ring
  have x2m : |x2 - m| < r := by rw [abs_lt]; constructor <;> linarith
  set z : ℝ → ℂ := fun t => x2 + t * I with hz
  have zim : ∀ t, (z t).im = t := fun t => by simp [hz]
  have zre : ∀ t, (z t).re = x2 := fun t => by simp [hz]
  have zc : Continuous z := continuous_const.add (continuous_ofReal.mul continuous_const)
  have z0 : z 0 = (x2 : ℂ) := by simp [hz]
  have zH : ∀ t, 0 < t → z t ∈ H := fun t ht => by
    show 0 < (z t).im
    rwa [zim]
  -- the path along the ray from `x2` to infinity
  set K2 : Set ℂ := insert c4 (range fun t : ℝ => F (z |t|)) with hK2
  have K2c : IsCompact K2 := by
    have habs : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := by
      have e : (norm : ℝ → ℝ) = fun t => |t| := funext Real.norm_eq_abs
      exact e ▸ tendsto_norm_cocompact_atTop
    refine Tendsto.isCompact_insert_range_of_cocompact (h4.comp habs) ?_
    exact hc.comp_continuous (zc.comp continuous_abs) fun t => show 0 ≤ (z |t|).im by rw [zim]; exact abs_nonneg _
  have Y2 : Disjoint Y (C ∪ K2) := by
    refine disjoint_union_right.2 ⟨CY.symm, disjoint_left.2 fun w hw hk => ?_⟩
    rcases hk with rfl | ⟨t, rfl⟩
    · exact disjoint_left.1 CY h4C hw
    · rcases (abs_nonneg t).eq_or_lt with h0 | h0
      · simp only [← h0, z0] at hw
        exact disjoint_left.1 CY h2 hw
      · exact disjoint_left.1 YU hw ⟨_, zH _ h0, rfl⟩
  obtain ⟨δ, δ0, dis⟩ := Y2.exists_thickenings Yc (Cc.union K2c.isClosed)
  set V := thickening δ Y with hV
  have VC : Disjoint V (C ∪ K2) := dis.mono_right (self_subset_thickening δ0 _)
  have Vp : IsPreconnected V := by
    have e : V = Y + ball 0 δ := (add_ball_zero ..).symm
    rw [e, ← add_image_prod]
    exact (Yp.prod (convex_ball _ _).isPreconnected).image _ continuous_add.continuousOn
  have m1 : F x1 ∈ V := self_subset_thickening δ0 _ h1
  have m3 : F x3 ∈ V := self_subset_thickening δ0 _ h3
  obtain ⟨p, hp⟩ := (isOpen_thickening.isConnected_iff_isPathConnected.1 (⟨⟨_, m1⟩, Vp⟩ : IsConnected V)).joinedIn _ m1 _ m3
  set ε : ℝ → ℂ := ⇑p.extend with hε
  have εV : ∀ t, ε t ∈ V := fun t => hp _
  have εp : ∀ t, ε t ∈ range p := fun t => ⟨_, rfl⟩
  have εc : Continuous ε := p.continuous_extend
  have ε0 : ε 0 = F x1 := p.extend_zero
  have ε1 : ε 1 = F x3 := p.extend_one
  -- the semicircle and the segment
  have aK : ∀ t, arc m r t ∈ K := fun t => by
    show 0 ≤ (arc m r t).im
    rw [arc_im]
    have h0 : (0 : ℝ) ≤ max 0 (min t 1) := le_max_left _ _
    have h1 : max 0 (min t 1) ≤ (1 : ℝ) := max_le zero_le_one (min_le_right _ _)
    exact mul_nonneg r0.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
      (mul_le_of_le_one_right Real.pi_pos.le h1))
  have sK : ∀ t, seg m r t ∈ K := fun t => by
    show 0 ≤ (seg m r t).im
    exact le_of_eq (ofReal_im _).symm
  set A : Set ℂ := K ∩ sphere (m : ℂ) r with hA
  set S0 : Set ℂ := {w | w.im = 0} ∩ closedBall (m : ℂ) r with hS0
  have Ac : IsCompact A := (isCompact_sphere _ _).inter_left (isClosed_le continuous_const continuous_im)
  have S0c : IsCompact S0 := (isCompact_closedBall _ _).inter_left (isClosed_eq continuous_im continuous_const)
  have aA : ∀ t, arc m r t ∈ A := fun t => ⟨aK t, by rw [mem_sphere, dist_eq_norm]; exact arc_norm r0.le t⟩
  have sS : ∀ t, seg m r t ∈ S0 := fun t => by
    have h0 : (0 : ℝ) ≤ max 0 (min t 1) := le_max_left _ _
    have h1 : max 0 (min t 1) ≤ (1 : ℝ) := max_le zero_le_one (min_le_right _ _)
    have e : seg m r t = ((m + r * (1 - 2 * max 0 (min t 1)) : ℝ) : ℂ) := rfl
    refine ⟨by rw [mem_setOf_eq, e, ofReal_im], ?_⟩
    rw [mem_closedBall, dist_eq_norm, e, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have S0K : S0 ⊆ K := fun w hw => le_of_eq (show w.im = 0 from hw.1).symm
  set Fa : ℝ → ℂ := fun t => F (arc m r t) with hFa
  set Fs : ℝ → ℂ := fun t => F (seg m r t) with hFs
  have Fac : Continuous Fa := hc.comp_continuous (continuous_arc m r) aK
  have Fsc : Continuous Fs := hc.comp_continuous (continuous_seg m r) sK
  have Fa0 : Fa 0 = F x3 := by simp only [hFa, arc_zero, e3]
  have Fa1 : Fa 1 = F x1 := by simp only [hFa, arc_one, e1]
  have Fs0 : Fs 0 = F x3 := by simp only [hFs, seg_zero, e3]
  have Fs1 : Fs 1 = F x1 := by simp only [hFs, seg_one, e1]
  set K1 : Set ℂ := F '' A ∪ range p with hK1
  set K3 : Set ℂ := F '' S0 ∪ range p with hK3
  have K1c : IsClosed K1 := ((Ac.image_of_continuousOn (hc.mono inter_subset_left)).union (isCompact_range p.continuous)).isClosed
  have K3c : IsClosed K3 := ((S0c.image_of_continuousOn (hc.mono S0K)).union (isCompact_range p.continuous)).isClosed
  set Γ := glue Fa ε with hΓ
  set G := glue Fs ε with hG
  have Γc : Continuous Γ := glue_cont Fac εc (by rw [Fa1, ε0])
  have Gc : Continuous G := glue_cont Fsc εc (by rw [Fs1, ε0])
  have Γm : ∀ t, Γ t ∈ K1 := glue_mem (fun t => Or.inl ⟨_, aA t, rfl⟩) (fun t => Or.inr (εp t))
  have Gm : ∀ t, G t ∈ K3 := glue_mem (fun t => Or.inl ⟨_, sS t, rfl⟩) (fun t => Or.inr (εp t))
  have Γl : Γ 1 = Γ 0 := by rw [hΓ, glue_one, glue_zero, ε1, Fa0]
  have Gl : G 1 = G 0 := by rw [hG, glue_one, glue_zero, ε1, Fs0]
  have pV : range p ⊆ V := range_subset_iff.2 fun t => hp t
  -- `C` misses the loop along the semicircle
  have CK1 : Disjoint C K1 := by
    refine disjoint_left.2 fun w hw hk => ?_
    rcases hk with ⟨a, ha, rfl⟩ | hk
    · rcases (show 0 ≤ a.im from ha.1).eq_or_lt with h0 | h0
      · have eA : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
        have hn : |a.re - m| = r := by
          have := mem_sphere_iff_norm.1 ha.2
          rwa [eA, ← ofReal_sub, norm_real, Real.norm_eq_abs] at this
        rcases (abs_eq r0.le).1 hn with k | k
        · have : a.re = x3 := by linarith
          rw [eA, this] at hw
          exact disjoint_left.1 CY hw h3
        · have : a.re = x1 := by linarith
          rw [eA, this] at hw
          exact disjoint_left.1 CY hw h1
      · exact disjoint_left.1 CU hw ⟨a, h0, rfl⟩
    · exact disjoint_left.1 VC (pV hk) (Or.inl hw)
  have ne1 : ∀ w ∈ C, ∀ t, Γ t - w ≠ 0 := fun w hw t e => disjoint_left.1 CK1 hw (sub_eq_zero.1 e ▸ Γm t)
  obtain ⟨n, hn⟩ := exists_turns (Γc.sub continuous_const) (ne1 _ h2)
  have hn4 : Turns (fun t => Γ t - c4) n := turns_const Γc K1c Γm Γl Cp CK1 h2 h4C hn
  -- a point of the ray near `x2` and one far out
  obtain ⟨ε2, e20, B2⟩ := Metric.isOpen_iff.1 K1c.isOpen_compl (F x2) (disjoint_left.1 CK1 h2)
  obtain ⟨ε4, e40, B4⟩ := Metric.isOpen_iff.1 K1c.isOpen_compl c4 (disjoint_left.1 CK1 h4C)
  have D2 : Disjoint (ball (F x2) ε2) K1 := disjoint_left.2 fun w hw => B2 hw
  have D4 : Disjoint (ball c4 ε4) K1 := disjoint_left.2 fun w hw => B4 hw
  have lim0 : Tendsto (fun t => F (z t)) (𝓝[>] 0) (𝓝 (F x2)) := by
    have h : Tendsto z (𝓝[>] 0) (𝓝[K] (x2 : ℂ)) := tendsto_nhdsWithin_iff.2
      ⟨z0 ▸ (zc.tendsto 0).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => HK' (zH t ht)⟩
    exact (hc (x2 : ℂ) (by simp [hK])).tendsto.comp h
  obtain ⟨ts, ⟨s1, s2⟩, s0⟩ : ∃ t, (F (z t) ∈ ball (F x2) ε2 ∧ t < r - |x2 - m|) ∧ t ∈ Ioi (0 : ℝ) :=
    (((lim0.eventually (ball_mem_nhds _ e20)).and ((gt_mem_nhds (sub_pos.2 x2m)).filter_mono nhdsWithin_le_nhds)).and
      eventually_mem_nhdsWithin).exists
  obtain ⟨tb, b1, b2⟩ : ∃ t, F (z t) ∈ ball c4 ε4 ∧ r < t :=
    ((h4.eventually (ball_mem_nhds _ e40)).and (eventually_gt_atTop r)).exists
  have t0 : (0 : ℝ) < ts := s0
  have b0 : 0 < tb := r0.trans b2
  have Ws : Turns (fun t => Γ t - F (z ts)) n :=
    turns_const Γc K1c Γm Γl (convex_ball _ _).isPreconnected D2 (mem_ball_self e20) s1 hn
  have Wb : Turns (fun t => Γ t - F (z tb)) n :=
    turns_const Γc K1c Γm Γl (convex_ball _ _).isPreconnected D4 (mem_ball_self e40) b1 hn4
  -- the loop along the segment turns alike about both
  set S : Set ℂ := (fun t => F (z t)) '' Ioi 0 with hS
  have Sp : IsPreconnected S := isPreconnected_Ioi.image _
    (hc.comp zc.continuousOn fun t ht => HK' (zH t ht))
  have SK3 : Disjoint S K3 := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ (⟨a, ha, e⟩ | hk)
    · have eA : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using ha.1)
      exact hb a.re ⟨_, zH t ht, by rw [← eA, e]⟩
    · refine disjoint_left.1 VC (pV hk) (Or.inr (Or.inr ⟨t, ?_⟩))
      simp only [abs_of_pos (show 0 < t from ht)]
  have mS : F (z ts) ∈ S := ⟨ts, t0, rfl⟩
  have mB : F (z tb) ∈ S := ⟨tb, b0, rfl⟩
  have Sne : ∀ w ∈ S, ∀ t, G t - w ≠ 0 := fun w hw t e => disjoint_left.1 SK3 hw (sub_eq_zero.1 e ▸ Gm t)
  obtain ⟨k, hk⟩ := exists_turns (Gc.sub continuous_const) (Sne _ mS)
  have hkb : Turns (fun t => G t - F (z tb)) k := turns_const Gc K3c Gm Gl Sp SK3 mS mB hk
  -- the difference of the turns of the two boundary paths is the same about both points
  have key : ∀ t, 0 < t → Turns (fun s => Γ s - F (z t)) n → Turns (fun s => G s - F (z t)) k → (∀ s, F (arc m r s) ≠ F (z t)) →
      (∀ s, arc m r s ≠ z t) → ∀ a b : ℂ, Turns (fun s => arc m r s - z t) a → Turns (fun s => seg m r s - z t) b → n - k = a - b := by
    intro t t0' hΓn hGk hA hz' a b ha hb'
    have wS : F (z t) ∈ S := ⟨t, t0', rfl⟩
    have wE : ∀ s, ε s - F (z t) ≠ 0 := fun s e => by
      refine disjoint_left.1 VC (εV s) (Or.inr (Or.inr ⟨t, ?_⟩))
      simp only [abs_of_pos t0']
      exact (sub_eq_zero.1 e).symm
    have wS0 : ∀ s, F (seg m r s) - F (z t) ≠ 0 := fun s e =>
      disjoint_left.1 SK3 wS (sub_eq_zero.1 e ▸ Or.inl ⟨_, sS s, rfl⟩)
    obtain ⟨E, hE⟩ := exists_turns (εc.sub continuous_const) wE
    obtain ⟨P, hP⟩ := exists_turns (Fac.sub continuous_const) (fun s => sub_ne_zero.2 (hA s))
    obtain ⟨Q, hQ⟩ := exists_turns (Fsc.sub continuous_const) wS0
    have j1 : Fa 1 - F (z t) = ε 0 - F (z t) := by rw [Fa1, ε0]
    have j2 : Fs 1 - F (z t) = ε 0 - F (z t) := by rw [Fs1, ε0]
    have g1 : Turns (fun s => Γ s - F (z t)) (P + E) := by
      rw [hΓ, glue_sub]; exact turns_glue hP hE j1
    have g2 : Turns (fun s => G s - F (z t)) (Q + E) := by
      rw [hG, glue_sub]; exact turns_glue hQ hE j2
    have u1 : P + E = n := g1.unique hΓn
    have u2 : Q + E = k := g2.unique hGk
    have := semi hc hd hi hb r0 (zH t t0') hz' hP hQ ha hb'
    rw [← u1, ← u2, ← this]
    ring
  -- far out the two paths turn alike
  have far : n - k = 0 := by
    have im1 : ∀ s, (arc m r s - z tb).im < 0 := fun s => by
      have h1 : (arc m r s - (m : ℂ)).im ≤ r := (le_abs_self _).trans ((abs_im_le_norm _).trans (arc_norm r0.le s).le)
      rw [sub_im, ofReal_im, sub_zero] at h1
      rw [sub_im, zim]; linarith
    have im2 : ∀ s, (seg m r s - z tb).im < 0 := fun s => by
      have h1 : (seg m r s).im = 0 := (sS s).1
      rw [sub_im, zim, h1]; linarith
    have slit : ∀ w : ℂ, w.im < 0 → I * w ∈ slitPlane := fun w hw =>
      mem_slitPlane_iff.2 (Or.inl (by simp [mul_re]; linarith))
    have hza : ∀ s, arc m r s ≠ z tb := fun s e => by
      have := im1 s; rw [e, sub_self] at this; exact lt_irrefl _ this
    have Ta := turns_slit (γ := fun s => arc m r s - z tb) I_ne_zero ((continuous_arc m r).sub continuous_const)
      (fun s => slit _ (im1 s))
    have Ts := turns_slit (γ := fun s => seg m r s - z tb) I_ne_zero ((continuous_seg m r).sub continuous_const)
      (fun s => slit _ (im2 s))
    simp only [arc_zero, arc_one] at Ta
    simp only [seg_zero, seg_one] at Ts
    have := key tb b0 Wb hkb (fun s e => disjoint_left.1 D4 b1 (e ▸ Or.inl ⟨_, aA s, rfl⟩)) hza _ _ Ta Ts
    rw [this, sub_self]
  -- near the diameter they differ by one turn
  have near : n - k = 2 * π * I := by
    have zm : ‖z ts - (m : ℂ)‖ < r := by
      have e : z ts - (m : ℂ) = ((x2 - m : ℝ) : ℂ) + (ts : ℂ) * I := by rw [hz]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos t0]
      linarith
    have hza : ∀ s, arc m r s ≠ z ts := fun s e => by
      rw [← e, arc_norm r0.le] at zm; exact lt_irrefl _ zm
    have hzs : ∀ s, seg m r s - z ts ≠ 0 := fun s e => by
      have h1 : (seg m r s).im = 0 := (sS s).1
      rw [sub_eq_zero.1 e, zim] at h1; linarith
    obtain ⟨a, ha⟩ := exists_turns ((continuous_arc m r).sub continuous_const) (fun s => sub_ne_zero.2 (hza s))
    obtain ⟨b, hb'⟩ := exists_turns ((continuous_seg m r).sub continuous_const) hzs
    have h := key ts t0 Ws hk (fun s e => disjoint_left.1 D2 s1 (e ▸ Or.inl ⟨_, aA s, rfl⟩)) hza a b ha hb'
    -- the loop of the semicircle and the reversed segment
    set Λ := glue (arc m r) (fun s => seg m r (1 - s)) with hΛ
    have j : arc m r 1 = seg m r (1 - 0) := by rw [sub_zero, arc_one, seg_one]
    have Λc : Continuous Λ := glue_cont (continuous_arc m r) ((continuous_seg m r).comp (continuous_const.sub continuous_id)) j
    have Λm : ∀ s, Λ s ∈ A ∪ S0 := glue_mem (fun s => Or.inl (aA s)) (fun s => Or.inr (sS _))
    have Λl : Λ 1 = Λ 0 := by rw [hΛ, glue_one, glue_zero, sub_self, seg_zero, arc_zero]
    set D : Set ℂ := H ∩ ball (m : ℂ) r with hD
    have Dp : IsPreconnected D := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    have DA : Disjoint D (A ∪ S0) := by
      refine disjoint_left.2 fun w hw hk' => ?_
      rcases hk' with hk' | hk'
      · exact (mem_sphere.1 hk'.2 ▸ mem_ball.1 hw.2).false
      · exact (show (0 : ℝ) < w.im from hw.1).ne' hk'.1
    have zD : z ts ∈ D := ⟨zH ts t0, by rw [mem_ball, dist_eq_norm]; exact zm⟩
    have cD : (m : ℂ) + (r / 2 : ℝ) * I ∈ D := by
      refine ⟨show 0 < ((m : ℂ) + (r / 2 : ℝ) * I).im by simp; linarith, ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have loop : ∀ (w a b : ℂ), Turns (fun s => arc m r s - w) a → Turns (fun s => seg m r s - w) b →
        Turns (fun s => Λ s - w) (a + -b) := fun w a b ha hb' => by
      have g := turns_glue ha (turns_reverse hb') (by rw [sub_zero, arc_one, seg_one])
      rwa [← glue_sub] at g
    obtain ⟨c, hcA, hcS⟩ := turns_centre (m := m) r0
    have h0 := loop _ _ _ hcA hcS
    have h1 := turns_const Λc (Ac.isClosed.union S0c.isClosed) Λm Λl Dp DA cD zD h0
    have h2 := h1.unique (loop _ _ _ ha hb')
    rw [h]
    linear_combination -h2
  rw [far] at near
  exact two_pi_I_ne_zero near.symm

/-! ## On the sphere -/

theorem exchange_injective : Function.Injective exchange := by
  have v : ∀ z : ℂ, z ≠ 0 → exchange (pt z) ≠ pole ∧ exchange (pt z) ≠ pt 0 := fun z hz => by
    rw [N17_2Raw.exchange_pt hz]
    refine ⟨OnePoint.coe_ne_infty _, fun e => ?_⟩
    have : ((-1 : ℝ) : ℂ) * z⁻¹ = 0 := OnePoint.coe_injective e
    simp [hz] at this
  have cases : ∀ p : Sph, p = pole ∨ p = pt 0 ∨ ∃ z : ℂ, z ≠ 0 ∧ p = pt z := fun p => by
    induction p using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe z =>
      by_cases h : z = 0
      · exact Or.inr (Or.inl (h ▸ rfl))
      · exact Or.inr (Or.inr ⟨z, h, rfl⟩)
  have p0 : pt 0 ≠ pole := OnePoint.coe_ne_infty _
  intro p q h
  rcases cases p with rfl | rfl | ⟨z, hz, rfl⟩ <;> rcases cases q with rfl | rfl | ⟨w, hw, rfl⟩
  · rfl
  · rw [N17_2Ends.exchange_pole, N17_2Ends.exchange_pt_zero] at h; exact absurd h p0
  · rw [N17_2Ends.exchange_pole] at h; exact absurd h.symm (v w hw).2
  · rw [N17_2Ends.exchange_pole, N17_2Ends.exchange_pt_zero] at h; exact absurd h.symm p0
  · rfl
  · rw [N17_2Ends.exchange_pt_zero] at h; exact absurd h.symm (v w hw).1
  · rw [N17_2Ends.exchange_pole] at h; exact absurd h (v z hz).2
  · rw [N17_2Ends.exchange_pt_zero] at h; exact absurd h (v z hz).1
  · rw [N17_2Raw.exchange_pt hz, N17_2Raw.exchange_pt hw] at h
    have := OnePoint.coe_injective h
    exact congrArg pt (inv_injective (mul_left_cancel₀ (by norm_num) this))

/-- **Two continua off a region cannot alternate along the boundary of its chart.** -/
theorem cross_continua {a : SphereMap} {U : Region} (ha : Extended a half U) {x1 x2 x3 : ℝ} (h12 : x1 < x2) (h23 : x2 < x3)
    {C Y : Set Sph} (Cc : IsClosed C) (Yc : IsClosed Y) (Cp : IsPreconnected C) (Yp : IsPreconnected Y)
    (CU : Disjoint C U) (YU : Disjoint Y U) (CY : Disjoint C Y) (hu : ∃ u : Sph, u ∉ closure U ∧ u ∉ C ∧ u ∉ Y)
    (hp : pole ∉ U) (h1 : a (realPt x1) ∈ Y) (h2 : a (realPt x2) ∈ C) (h3 : a (realPt x3) ∈ Y) (h4 : a pole ∈ C) : False := by
  obtain ⟨u, uU, uC, uY⟩ := hu
  -- a map of the sphere which sends `u` to the pole
  obtain ⟨M, Mc, Mi, Mu, Mform⟩ : ∃ M : Sph → Sph, Continuous M ∧ Function.Injective M ∧ M u = pole ∧
      ((∀ p, M p = p) ∧ u = pole ∨ ∃ c : ℂ, u = pt c ∧ (∀ w, w ≠ c → value (M (pt w)) = -1 * (w - c)⁻¹) ∧
        value (M pole) = 0) := by
    induction u using OnePoint.rec with
    | infty => exact ⟨id, continuous_id, Function.injective_id, rfl, Or.inl ⟨fun _ => rfl, rfl⟩⟩
    | coe c =>
      set T : Sph ≃ₜ Sph := (Homeomorph.addRight (-c)).onePointCongr with hT
      have Tpt : ∀ w, T (pt w) = pt (w - c) := fun w => by
        show pt (w + -c) = pt (w - c)
        rw [sub_eq_add_neg]
      have Tp : T pole = pole := rfl
      refine ⟨exchange ∘ T, N17_2Rev.continuous_exchange.comp T.continuous, exchange_injective.comp T.injective, ?_,
        Or.inr ⟨c, rfl, fun w hw => ?_, ?_⟩⟩
      · show exchange (T (pt c)) = pole
        rw [Tpt, sub_self, N17_2Ends.exchange_pt_zero]
      · show value (exchange (T (pt w))) = _
        rw [Tpt, N17_2Raw.exchange_pt (sub_ne_zero.2 hw)]
        show ((-1 : ℝ) : ℂ) * (w - c)⁻¹ = _
        norm_num
      · show value (exchange (T pole)) = 0
        rw [Tp, N17_2Ends.exchange_pole]
        rfl
  have Mne : ∀ p, p ≠ u → M p ≠ pole := fun p hp' e => hp' (Mi (e.trans Mu.symm))
  have coe : ∀ p : Sph, p ≠ pole → ∃ w : ℂ, p = pt w := fun p hp' => by
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp'
    | coe w => exact ⟨w, rfl⟩
  have vc : ∀ p : Sph, p ≠ pole → ContinuousAt value p := fun p hp' => by
    obtain ⟨w, rfl⟩ := coe p hp'
    exact N1_1.continuousAt_value w
  have vi : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := fun p q hp' hq e => by
    obtain ⟨v, rfl⟩ := coe p hp'
    obtain ⟨w, rfl⟩ := coe q hq
    exact congrArg pt e
  set F : ℂ → ℂ := fun z => value (M (a (pt z))) with hF
  set H : Set ℂ := {z | 0 < z.im} with hH
  set K : Set ℂ := {z | 0 ≤ z.im} with hK
  have HK : H ⊆ K := fun z hz => le_of_lt (show 0 < z.im from hz)
  have Ho : IsOpen H := isOpen_lt continuous_const continuous_im
  have inH : ∀ z ∈ H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have aU : ∀ z ∈ H, a (pt z) ∈ U := fun z hz => ha.1.2.2.1.mapsTo (inH z hz)
  have au : ∀ z ∈ K, a (pt z) ≠ u := fun z hz e =>
    uU (e ▸ ha.2.image_closure.trans (closure_mono ha.1.2.2.1.mapsTo.image_subset) ⟨_, N1_1.pt_mem_cl hz, rfl⟩)
  have ptc : Continuous pt := OnePoint.continuous_coe
  have acK : ContinuousOn (fun z => a (pt z)) K := ha.2.comp ptc.continuousOn fun z hz => N1_1.pt_mem_cl hz
  have Fc : ContinuousOn F K := fun z hz =>
    (vc _ (Mne _ (au z hz))).comp_continuousWithinAt (f := fun w => M (a (pt w))) (Mc.comp_continuousOn acK z hz)
  have Fd : DifferentiableOn ℂ F H := by
    rcases Mform with ⟨Mid, up⟩ | ⟨c, uc, Mval, Mp⟩
    · intro z hz
      have h : a (pt z) ≠ pole := up ▸ au z (HK hz)
      have e : F = localCoord a := funext fun w => by rw [hF]; simp only [Mid]; rfl
      rw [e]
      exact (ha.1.2.2.2.2 z (inH z hz) h).differentiableWithinAt
    · have reg : ∀ z ∈ H, a (pt z) ≠ pole → DifferentiableAt ℂ F z := fun z hz h => by
        have d := ha.1.2.2.2.2 z (inH z hz) h
        have nz : ∀ᶠ w in 𝓝 z, w ∈ H ∧ a (pt w) ≠ pole := by
          have ct : ContinuousAt (fun w => a (pt w)) z :=
            acK.continuousAt (Filter.mem_of_superset (Ho.mem_nhds hz) HK)
          exact Filter.Eventually.and (Ho.mem_nhds hz) (ct.eventually (isOpen_ne.mem_nhds h))
        have val : ∀ w, w ∈ H → a (pt w) ≠ pole → localCoord a w - c ≠ 0 ∧ F w = -1 * (localCoord a w - c)⁻¹ := by
          intro w hw h'
          obtain ⟨v, hv⟩ := coe _ h'
          have lv : localCoord a w = v := by
            show value (a (pt w)) = v
            rw [hv]; rfl
          have vc' : v ≠ c := fun e => au w (HK hw) (by rw [hv, e, uc])
          refine ⟨by rw [lv]; exact sub_ne_zero.2 vc', ?_⟩
          show value (M (a (pt w))) = _
          rw [hv, Mval v vc', lv]
        have g : DifferentiableAt ℂ (fun w => -1 * (localCoord a w - c)⁻¹) z :=
          ((d.sub_const c).inv (val z hz h).1).const_mul (-1)
        exact g.congr_of_eventuallyEq (nz.mono fun w hw => (val w hw.1 hw.2).2)
      intro z hz
      by_cases h : a (pt z) = pole
      · have punct : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ F w := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ho.mem_nhds hz), self_mem_nhdsWithin] with w hw hne
          refine reg w hw fun e => hne ?_
          have := ha.1.2.2.1.injOn (inH w hw) (inH z hz) (e.trans h.symm)
          exact OnePoint.coe_injective this
        have ct : ContinuousAt F z := Fc.continuousAt (Filter.mem_of_superset (Ho.mem_nhds hz) HK)
        exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt punct ct).differentiableAt.differentiableWithinAt
      · exact (reg z hz h).differentiableWithinAt
  have Fi : InjOn F H := fun z hz w hw e => by
    have h := vi _ _ (Mne _ (au z (HK hz))) (Mne _ (au w (HK hw))) e
    exact OnePoint.coe_injective (ha.1.2.2.1.injOn (inH z hz) (inH w hw) (Mi h))
  have rK : ∀ x : ℝ, (x : ℂ) ∈ K := fun x => le_of_eq (ofReal_im x).symm
  have Fb : ∀ x : ℝ, F x ∉ F '' H := fun x ⟨z, hz, e⟩ => by
    have h := Mi (vi _ _ (Mne _ (au z (HK hz))) (Mne _ (au x (rK x))) e)
    have xU : a (realPt x) ∉ U := by
      by_cases k : a (realPt x) = pole
      · rw [k]; exact hp
      · exact N14_2Fin.boundary_notMem hp ha k
    exact xU (show a (pt (x : ℂ)) ∈ U from h ▸ aU z hz)
  -- the fourth point is the limit along the vertical ray
  have a4u : a pole ≠ u := fun e => uC (e ▸ h4)
  have zt : Tendsto (fun t : ℝ => (x2 : ℂ) + t * I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun t => ?_) tendsto_id)
    have h := (abs_im_le_norm ((x2 : ℂ) + t * I))
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero, zero_add] at h
    exact (le_abs_self t).trans h
  have pz : Tendsto (fun t : ℝ => pt ((x2 : ℂ) + t * I)) atTop (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← coclosedCompact_eq_cocompact] at zt
      exact OnePoint.tendsto_coe_infty.comp zt
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact N1_1.pt_mem_cl (show 0 ≤ ((x2 : ℂ) + t * I).im by simpa using ht)
  have pcl : pole ∈ closure half :=
    isClosed_closure.mem_of_tendsto (pz.mono_right nhdsWithin_le_nhds) (pz.eventually self_mem_nhdsWithin)
  have h4lim : Tendsto (fun t : ℝ => F (x2 + t * I)) atTop (𝓝 (value (M (a pole)))) :=
    (vc _ (Mne _ a4u)).tendsto.comp ((Mc.tendsto _).comp ((ha.2 pole pcl).tendsto.comp pz))
  -- the two continua in the plane
  set Φ : Sph → ℂ := fun p => value (M p) with hΦ
  have Φc : ∀ S : Set Sph, u ∉ S → ContinuousOn Φ S := fun S uS p hp' =>
    ((vc _ (Mne p fun e => uS (e ▸ hp'))).comp Mc.continuousAt).continuousWithinAt
  have Φi : ∀ p q : Sph, p ≠ u → q ≠ u → Φ p = Φ q → p = q := fun p q hp' hq e =>
    Mi (vi _ _ (Mne p hp') (Mne q hq) e)
  have off : ∀ S : Set Sph, u ∉ S → Disjoint S U → Disjoint (Φ '' S) (F '' H) := by
    intro S uS SU
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp', rfl⟩ ⟨z, hz, e⟩
    have h := Φi _ _ (au z (HK hz)) (fun e' => uS (e' ▸ hp')) e
    exact disjoint_left.1 SU hp' (h ▸ aU z hz)
  have dis : Disjoint (Φ '' C) (Φ '' Y) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp', rfl⟩ ⟨q, hq, e⟩
    have h := Φi _ _ (fun e' => uY (e' ▸ hq)) (fun e' => uC (e' ▸ hp')) e
    exact disjoint_left.1 CY hp' (h ▸ hq)
  exact cross_plane Fc Fd Fi Fb h12 h23 h4lim (Cc.isCompact.image_of_continuousOn (Φc C uC)).isClosed
    (Yc.isCompact.image_of_continuousOn (Φc Y uY)) (Cp.image _ (Φc C uC)) (Yp.image _ (Φc Y uY)) (off C uC CU) (off Y uY YU) dis
    ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩ ⟨_, h3, rfl⟩ ⟨_, h4, rfl⟩

end IGBlueprint.Lib.N11_4Cross

end
