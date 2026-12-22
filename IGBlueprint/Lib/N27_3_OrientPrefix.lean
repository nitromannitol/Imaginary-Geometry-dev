import IGBlueprint.Lib.N27_3_TripodGlue
import IGBlueprint.Lib.N27_3_FollowPrefix
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N27_4AlexanderLift

/-! The orientation of the first contact of two gate lines, from an exterior arc, node 27.3. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Foundations.ThetaCurve
open IGBlueprint.Lib.N27_3Tripod

variable {k : ℝ}

/-- Two points of an open connected plane set are joined by a simple arc inside it. -/
theorem exists_arc_in_open {W : Set ℂ} (hWo : IsOpen W) (hW : IsPreconnected W) {a b : ℂ}
    (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) :
    ∃ σ : ℝ → ℂ, IsArcFrom σ a b ∧ arc σ ⊆ W := by
  let S : Set ℂ := {c | c ∈ W ∧ (c = a ∨ ∃ σ : ℝ → ℂ, IsArcFrom σ a c ∧ arc σ ⊆ W)}
  have step : ∀ c ∈ S, ∀ d : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, seg c d t ∈ W) → d ∈ S := by
    intro c hc d hcd
    have hdW : d ∈ W := by
      have h := hcd 1 ⟨zero_le_one, le_rfl⟩
      simpa [seg] using h
    by_cases hda : d = a
    · exact ⟨hdW, Or.inl hda⟩
    refine ⟨hdW, Or.inr ?_⟩
    rcases hc.2 with hca | ⟨σ, hσ, hσW⟩
    · subst hca
      refine ⟨seg c d, isArc_seg (Ne.symm hda), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hcd t ht
    have hrev : ∀ t ∈ Icc (0 : ℝ) 1, seg d c t ∈ W := by
      intro t ht
      have h := hcd (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have e : seg c d (1 - t) = seg d c t := by
        unfold seg
        push_cast
        ring
      rwa [e] at h
    have hcont : Continuous (seg d c) := by
      unfold seg
      fun_prop
    let T0 : Set ℝ := Icc 0 1 ∩ seg d c ⁻¹' arc σ
    have hT0c : IsCompact T0 :=
      isCompact_Icc.inter_right ((isCompact_Icc.image_of_continuousOn hσ.1).isClosed.preimage hcont)
    have h1 : (1 : ℝ) ∈ T0 := by
      refine ⟨⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hσ.2.2.2]
      simp [seg]
    obtain ⟨τ0, hτ0, hmin⟩ := hT0c.exists_isLeast ⟨1, h1⟩
    obtain ⟨r, hr, hre⟩ := hτ0.2
    have hsub : ∀ t ∈ Icc (0 : ℝ) 1, seg (seg d c τ0) d t = seg d c ((1 - t) * τ0) := by
      intro t _
      unfold seg
      push_cast
      ring
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * τ0 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨mul_nonneg (by linarith [ht.2]) hτ0.1.1,
        mul_le_one₀ (by linarith [ht.1]) hτ0.1.1 hτ0.1.2⟩
    by_cases hr0 : r = 0
    · have hea : seg d c τ0 = a := by rw [← hre, hr0, hσ.2.2.1]
      refine ⟨seg a d, isArc_seg (Ne.symm hda), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [← hea, hsub t ht]
      exact hrev _ (hmem t ht)
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hin : MapsTo (fun t : ℝ => t * r) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg ht.1 hrpos.le, mul_le_one₀ ht.2 hrpos.le hr.2⟩
    have hσr : IsArcFrom (fun t => σ (t * r)) a (σ r) := by
      refine ⟨hσ.1.comp (continuous_id.mul continuous_const).continuousOn hin, ?_, ?_, ?_⟩
      · intro x hx y hy h
        exact mul_right_cancel₀ hrpos.ne' (hσ.2.1 (hin hx) (hin hy) h)
      · simpa using hσ.2.2.1
      · simp
    have hσrW : arc (fun t => σ (t * r)) ⊆ W := by
      rintro _ ⟨t, ht, rfl⟩
      exact hσW ⟨_, hin ht, rfl⟩
    by_cases hτ00 : τ0 = 0
    · have hrd : σ r = d := by
        rw [hre, hτ00]
        simp [seg]
      exact ⟨_, hrd ▸ hσr, hσrW⟩
    have hτpos : 0 < τ0 := lt_of_le_of_ne hτ0.1.1 (Ne.symm hτ00)
    have hed : σ r ≠ d := by
      intro h
      have h0 : (0 : ℝ) ∈ T0 := by
        refine ⟨⟨le_rfl, zero_le_one⟩, r, hr, ?_⟩
        rw [h]
        simp [seg]
      exact absurd (hmin h0) (not_le.2 hτpos)
    refine ⟨cat (fun t => σ (t * r)) (seg (σ r) d), isArc_cat hσr (isArc_seg hed) ?_, ?_⟩
    · rintro z ⟨⟨t, ht, rfl⟩, t', ht', e⟩
      have e1 : seg (σ r) d t' = seg d c ((1 - t') * τ0) := by rw [hre]; exact hsub t' ht'
      have h2 : (1 - t') * τ0 ∈ T0 := by
        refine ⟨hmem t' ht', t * r, hin ht, ?_⟩
        rw [← e1, e]
      have h3 := hmin h2
      have h4 : t' = 0 := by
        have h5 : t' * τ0 ≤ 0 := by nlinarith
        exact le_antisymm (le_of_not_gt fun h => absurd h5 (not_le.2 (mul_pos h hτpos))) ht'.1
      rw [mem_singleton_iff, ← e, h4]
      simp [seg]
    · have hj : (fun t => σ (t * r)) 1 = seg (σ r) d 0 := by simp [seg]
      rw [arc_cat hj]
      refine union_subset hσrW ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [hre, hsub t ht]
      exact hrev _ (hmem t ht)
  have hball : ∀ z : ℂ, ∀ ρ : ℝ, Metric.ball z ρ ⊆ W → ∀ c ∈ Metric.ball z ρ, ∀ d ∈ Metric.ball z ρ,
      ∀ t ∈ Icc (0 : ℝ) 1, seg c d t ∈ W := by
    intro z ρ h c hc d hd t ht
    refine h ?_
    have h1 := (convex_ball z ρ).add_smul_sub_mem hc hd ht
    rwa [Complex.real_smul] at h1
  have hSo : IsOpen S := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hWo z hz.1
    exact ⟨ρ, hρ, fun w hw => step z hz w (hball z ρ h z (Metric.mem_ball_self hρ) w hw)⟩
  have hcl : closure S ∩ W ⊆ S := by
    rintro z ⟨hz, hzW⟩
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hWo z hzW
    obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.1 hz ρ hρ
    exact step c hc z (hball z ρ h c (Metric.mem_ball'.2 hd) z (Metric.mem_ball_self hρ))
  have hall := hW.subset_of_closure_inter_subset hSo ⟨a, ha, ha, Or.inl rfl⟩ hcl
  exact (hall hb).2.resolve_left (Ne.symm hab)

theorem argOf_argument {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argument_of_argOf {x : ℝ} {z : ℂ} (h : ArgOf x z) (hx : x ∈ Ioc (-π) π) : z.arg = x := by
  rw [h.2]
  unfold cis
  rw [Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h.1) hx

theorem argOf_inverse {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  have e : cis (-x) = (cis x)⁻¹ := by
    unfold cis
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  rw [e, norm_inv]
  conv_lhs => rw [h.2]
  rw [mul_inv, Complex.ofReal_inv]

theorem argOf_scale {x r : ℝ} {z : ℂ} (hr : 0 < r) (h : ArgOf x z) : ArgOf x ((r : ℂ) * z) := by
  refine ⟨mul_ne_zero (by exact_mod_cast hr.ne') h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul, mul_assoc]
  exact congrArg _ h.2

theorem argOf_diagonal {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ArgOf (σ * (π / 4)) (1 + (σ : ℂ) * Complex.I) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : ‖(1 : ℂ) + (σ : ℂ) * Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    rcases hσ with h | h <;> subst h <;> norm_num
  refine ⟨fun h => by simpa using congrArg Complex.re h, ?_⟩
  have e : cis (σ * (π / 4)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + (σ : ℂ) * Complex.I) := by
    unfold cis
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hσ with h | h <;> subst h
    · rw [one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast
      ring
    · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast
      ring
  rw [hn, e]
  push_cast
  linear_combination (-(1 + (σ : ℂ) * Complex.I) / 2) * h2

theorem halfArg_diagonal (e : Side) {r : ℝ} (hr : 0 < r) :
    Flattening.halfArg e ((r : ℂ) * (1 + (e.sign : ℂ) * Complex.I)) = e.sign * (π / 4) := by
  have h : ((r : ℂ) * (1 + Complex.I)).arg = π / 4 := by
    rw [Complex.arg_real_mul _ hr]
    have h1 := argOf_diagonal (σ := 1) (Or.inl rfl)
    rw [one_mul, Complex.ofReal_one, one_mul] at h1
    exact argument_of_argOf h1 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  cases e
  · have e1 : star ((r : ℂ) * (1 + ((Side.left.sign : ℝ) : ℂ) * Complex.I)) =
        (r : ℂ) * (1 + Complex.I) := by
      simp [Side.sign]
    unfold Flattening.halfArg Side.select
    rw [if_pos rfl, e1, h]
    simp [Side.sign]
  · have e1 : (r : ℂ) * (1 + ((Side.right.sign : ℝ) : ℂ) * Complex.I) = (r : ℂ) * (1 + Complex.I) := by
      simp [Side.sign]
    unfold Flattening.halfArg Side.select
    rw [if_neg (by decide), e1, h]
    simp [Side.sign]

/-- If a plane map carries an initial arc forward along a ray, the sum of the two secant angles is
constant along the arc. -/
theorem angle_const {v : ℝ → ℂ} {arg : ℝ → ℝ → ℝ} {F : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {c : ℂ}
    {b m w0 : ℝ} (hvc : ContinuousOn v (Ico 0 1)) (hvi : InjOn v (Ico 0 1))
    (hs : liftedSecants (Ico 0 1) v arg) (hL : PairLift univ F L) (hm : m < 1) (hc : ArgOf b c)
    (hpos : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ m → ∃ r : ℝ, 0 < r ∧ F (v q) - F (v p) = (r : ℂ) * c)
    (hw : w0 ∈ Ioc 0 m) (h0 : arg 0 w0 + L (v 0) (v w0) = b) :
    ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ m → arg p q + L (v p) (v q) = b := by
  intro p q hp hpq hq
  let D : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ m}
  have hD : IsPreconnected D := by
    have e : D = (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Ici 0 ∩
        (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) ⁻¹' Ioi 0 ∩
        (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Iic m := by
      ext z
      simp [D, sub_pos, and_assoc]
    rw [e]
    exact ((((convex_Ici (0 : ℝ)).linear_preimage _).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage _)).inter
      ((convex_Iic m).linear_preimage _)).isPreconnected
  have hsub : D ⊆ secantDomain (Ico 0 1) := fun z hz =>
    ⟨⟨hz.1, (hz.2.1.trans_le hz.2.2).trans hm⟩,
      ⟨hz.1.trans hz.2.1.le, hz.2.2.trans_lt hm⟩, hz.2.1⟩
  have hne : ∀ z ∈ D, v z.1 ≠ v z.2 := fun z hz h =>
    hz.2.1.ne (hvi (hsub hz).1 (hsub hz).2.1 h)
  have h1 : ContinuousOn (fun z : ℝ × ℝ => arg z.1 z.2) D := hs.1.mono hsub
  have h2 : ContinuousOn (fun z : ℝ × ℝ => L (v z.1) (v z.2)) D := by
    have h3 : ContinuousOn (fun z : ℝ × ℝ => (v z.1, v z.2)) D :=
      (hvc.comp continuous_fst.continuousOn fun z hz => (hsub hz).1).prodMk
        (hvc.comp continuous_snd.continuousOn fun z hz => (hsub hz).2.1)
    exact hL.1.comp h3 fun z hz => ⟨mem_univ _, mem_univ _, hne z hz⟩
  have key := N5_3LiftBase.arg_lifts_eqOn hD (f := fun z : ℝ × ℝ => F (v z.2) - F (v z.1))
    (a := fun z => arg z.1 z.2 + L (v z.1) (v z.2)) (b := fun _ => b) (h1.add h2)
    continuousOn_const (fun z hz => by
      have h3 := argOf_mul (hs.2 z (hsub hz))
        (hL.2 (v z.1) (mem_univ _) (v z.2) (mem_univ _) (hne z hz)).1
      rwa [mul_div_cancel₀ _ (sub_ne_zero.2 (hne z hz).symm)] at h3)
    (fun z hz => by
      obtain ⟨r, hr, e⟩ := hpos z.1 z.2 hz.1 hz.2.1 hz.2.2
      change ArgOf b (F (v z.2) - F (v z.1))
      rw [e]
      exact argOf_scale hr hc)
    (z₀ := (0, w0)) ⟨le_rfl, hw.1, hw.2⟩ h0
  exact key (x := (p, q)) ⟨hp, hpq, hq⟩

theorem regular_passage {x θ : ℝ} {c : Curve} (hg : RegularLine x c) :
    ContinuousOn (boundaryPassage k θ c).pos (Ico 0 1) ∧
    InjOn (boundaryPassage k θ c).pos (Ico 0 1) ∧
    (boundaryPassage k θ c).pos 0 = (x : ℂ) ∧
    liftedSecants (Ico 0 1) (boundaryPassage k θ c).pos (boundaryPassage k θ c).arg ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).arg 0 t =
      ((boundaryPassage k θ c).pos t - (boundaryPassage k θ c).pos 0).arg) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).localArc s := by
  obtain ⟨hsimp, hstart, hcl, hfin⟩ := hg
  have hrun0 : c.run 0 = pt (x : ℂ) := hstart
  have h0 : (value (c.run 0)).im = 0 := by
    rw [hrun0]
    exact Complex.ofReal_im x
  have him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value (c.run t)).im := by
    intro t ht
    have h1 : c.run t ∈ closure half := hcl ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have h2 := N74_1Full.pt_value (hfin t (Ioo_subset_Ico_self ht))
    rw [← h2] at h1
    exact N9_3.im_nonneg_of_mem_closure_half h1
  have hinj : InjOn c.run (Ico 0 1) := hsimp.mono Ico_subset_Icc_self
  obtain ⟨hlift, hbase, hloc⟩ := N27_4.boundaryPassage_spec (k := k) (θ := θ) hfin hinj h0 him
  refine ⟨?_, ?_, ?_, hlift, hbase, hloc⟩
  · intro t ht
    have hcv : ContinuousAt value (c.run t) := by
      rw [← N74_1Full.pt_value (hfin t ht)]
      exact SphereRiemann.continuousAt_value _
    exact hcv.comp_continuousWithinAt
      ((N17_2Window.continuous_run c).continuousOn.continuousWithinAt ht)
  · intro s hs t ht he
    have he' : c.run s = c.run t :=
      (N74_1Full.pt_value (hfin s hs)).symm.trans
        ((congrArg pt he).trans (N74_1Full.pt_value (hfin t ht)))
    exact hinj hs ht he'
  · change value (c.run 0) = (x : ℂ)
    rw [hrun0]
    rfl

theorem isolated_prefix {A : Passage} (hI : A.I = Ioo 0 1) (hc : ContinuousOn A.pos (Ico 0 1))
    (hi : InjOn A.pos (Ico 0 1)) {s m : ℝ} (hs : 0 < s) (hsm : s ≤ m) (hm : m < 1)
    (hl : A.localArc s) : A.isolatedIn (A.I ∩ Iic m) s := by
  refine ⟨hl, ⟨by rw [hI]; exact ⟨hs, hsm.trans_lt hm⟩, hsm⟩, fun N hN hcl => ?_⟩
  obtain ⟨U, hUN, hUo, hsU⟩ := mem_nhds_iff.1 hN
  have hsub : Icc 0 m \ U ⊆ Ico (0 : ℝ) 1 := fun z hz => ⟨hz.1.1, hz.1.2.trans_lt hm⟩
  have hK : IsClosed (A.pos '' (Icc 0 m \ U)) :=
    ((isCompact_Icc.diff hUo).image_of_continuousOn (hc.mono hsub)).isClosed
  have h1 : A.pos '' ((A.I ∩ Iic m) \ N) ⊆ A.pos '' (Icc 0 m \ U) := by
    refine image_mono fun z hz => ⟨⟨?_, hz.1.2⟩, fun h => hz.2 (hUN h)⟩
    have h2 := hz.1.1
    rw [hI] at h2
    exact h2.1.le
  obtain ⟨z, hz, e⟩ := closure_minimal h1 hK hcl
  have h3 : z = s := hi (hsub hz) ⟨hs.le, hsm.trans_lt hm⟩ e
  exact hz.2 (h3 ▸ hsU)

/-- A first contact whose gate continues to infinity outside the two initial arcs has the oriented
gate data. -/
theorem orientPrefix {g : GatePair} {h : HField} {C : GateChart}
    {a b : Passage} {u r v n T s t : ℝ} {p q : ℝ → ℂ} {f j : ℝ → ℝ}
    (hg : g.valid k) (hm : points C.cap ⊆ H) (hi : InjOn C.map (points C.cap))
    (ha : Track k g.x g.α C a u r p) (hb : Track k g.y g.β C b v n q)
    (hs : s ∈ Ioo u T) (hT : T < r) (ht : t ∈ Ioo v n)
    (hfirst : a.firstAt b T s t) (he : ExteriorStart p q u v T s t)
    (hx : RegularLine g.x (g.steps.line k g.x g.α h))
    (hy : RegularLine g.y (g.steps.line k g.y g.β h))
    (hf : Clock p u r (g.first k h) f) (hj : Clock q v n (g.second k h) j)
    (hfa : Follows C k a (g.first k h) u r f)
    (hjb : Follows C k b (g.second k h) v n j) :
    ∃ e, Oriented k g h e (f T) (f s) (j t) := by
  have hxy : g.x ≠ g.y := hg.2.1
  obtain ⟨hur, hpc, hpi, hpu, hpI, hpm, hpmap, -⟩ := ha
  obtain ⟨hvn, hqc, hqi, hqv, hqI, hqm, hqmap, -⟩ := hb
  obtain ⟨-, -, -, -, habst, hdisj⟩ := hfirst
  obtain ⟨hus, hsT⟩ := hs
  obtain ⟨hvt, htn⟩ := ht
  have hsr : s < r := hsT.trans hT
  have huT : u < T := hus.trans hsT
  have hpH : ∀ i ∈ Ioc u r, p i ∈ H := fun i hi' => hm (hpm hi')
  have hqH : ∀ i ∈ Ioc v n, q i ∈ H := fun i hi' => hm (hqm hi')
  have hsI : s ∈ Ioc u r := ⟨hus, hsr.le⟩
  have htI : t ∈ Ioc v n := ⟨hvt, htn.le⟩
  have hpq : p s = q t :=
    hi (hpm hsI) (hqm htI) (by rw [hpmap s hsI, hqmap t htI]; exact habst)
  have hsIcc : s ∈ Icc u r := ⟨hus.le, hsr.le⟩
  have hcross : ∀ i ∈ Icc u T, ∀ i' ∈ Icc v t, p i = q i' → i = s ∧ i' = t := by
    intro i hiT i' hi't e
    have hir : i ∈ Icc u r := ⟨hiT.1, hiT.2.trans hT.le⟩
    have hv' : v < i' := by
      refine lt_of_le_of_ne hi't.1 fun h0 => ?_
      rw [← h0, hqv] at e
      rcases eq_or_lt_of_le hiT.1 with h1 | h1
      · rw [← h1, hpu] at e
        exact hxy (by exact_mod_cast e)
      · have h2 : 0 < (p i).im := hpH i ⟨h1, hir.2⟩
        rw [e, Complex.ofReal_im] at h2
        exact lt_irrefl _ h2
    have hi'n : i' ∈ Ioc v n := ⟨hv', hi't.2.trans htn.le⟩
    have hu' : u < i := by
      refine lt_of_le_of_ne hiT.1 fun h0 => ?_
      rw [← h0, hpu] at e
      have h2 : 0 < (q i').im := hqH i' hi'n
      rw [← e, Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
    have hiI : i ∈ Ioc u r := ⟨hu', hir.2⟩
    have hab : a.pos i = b.pos i' := by rw [← hpmap i hiI, ← hqmap i' hi'n, e]
    have hi't' : i' = t := by
      refine le_antisymm hi't.2 (le_of_not_gt fun hlt => ?_)
      have h1 : b.pos i' ∈ b.pos '' (b.I ∩ Iio t) :=
        ⟨i', ⟨hqI ⟨hv'.le, hi'n.2⟩, hlt⟩, rfl⟩
      have h2 : b.pos i' ∈ a.pos '' (a.I ∩ Iic T) := ⟨i, ⟨hpI hir, hiT.2⟩, hab⟩
      exact Set.disjoint_left.1 hdisj h1 h2
    refine ⟨?_, hi't'⟩
    have h3 : p i = p s := by
      refine hi (hpm hiI) (hpm hsI) ?_
      rw [hpmap i hiI, hpmap s hsI, hab, hi't', habst]
    exact hpi hir hsIcc h3
  -- the two arcs, the continuation and the exterior component
  let K : Set ℂ := p '' Icc u s ∪ q '' Icc v t
  let V : Set ℂ := connectedComponentIn (H \ K) (p T)
  have hsub_s : Icc u s ⊆ Icc u r := Icc_subset_Icc_right hsr.le
  have hsub_T : Icc u T ⊆ Icc u r := Icc_subset_Icc_right hT.le
  have hsub_t : Icc v t ⊆ Icc v n := Icc_subset_Icc_right htn.le
  have hKc : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn (hpc.mono hsub_s)).union
      (isCompact_Icc.image_of_continuousOn (hqc.mono hsub_t))
  have hHo : IsOpen (H : Set ℂ) := isOpen_lt continuous_const Complex.continuous_im
  have hVo : IsOpen V := (hHo.sdiff hKc.isClosed).connectedComponentIn
  have hVsub : V ⊆ H \ K := connectedComponentIn_subset _ _
  have hpV : ∀ i ∈ Ioc s T, p i ∈ V := by
    have h1 : p '' Ioc s T ⊆ H \ K := by
      rintro _ ⟨i, hiT, rfl⟩
      have hir : i ∈ Icc u r := ⟨(hus.trans hiT.1).le, hiT.2.trans hT.le⟩
      refine ⟨hpH i ⟨hus.trans hiT.1, hir.2⟩, ?_⟩
      rintro (⟨i', hi', e⟩ | ⟨i', hi', e⟩)
      · have h2 := hpi (hsub_s hi') hir e
        exact (hiT.1.trans_le (h2 ▸ hi'.2)).false
      · exact hiT.1.ne' (hcross i ⟨hir.1, hiT.2⟩ i' hi' e.symm).1
    have h2 : IsPreconnected (p '' Ioc s T) :=
      isPreconnected_Ioc.image p (hpc.mono fun i hiT =>
        ⟨(hus.trans hiT.1).le, hiT.2.trans hT.le⟩)
    intro i hiT
    exact h2.subset_connectedComponentIn ⟨T, ⟨hsT, le_rfl⟩, rfl⟩ h1 ⟨i, hiT, rfl⟩
  -- orientation and normalisation
  obtain ⟨e, hsgn⟩ : ∃ e : Side, 0 < e.sign * (g.y - g.x) := by
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact ⟨.right, by simp only [Side.sign, one_mul]; linarith⟩
    · exact ⟨.left, by simp only [Side.sign, neg_one_mul]; linarith⟩
  have hσ : e.sign = 1 ∨ e.sign = -1 := by
    cases e
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hσσ : e.sign * e.sign = 1 := by rcases hσ with h1 | h1 <;> rw [h1] <;> norm_num
  obtain ⟨d, hd, hyx⟩ : ∃ d : ℝ, 0 < d ∧ g.y - g.x = e.sign * d :=
    ⟨e.sign * (g.y - g.x), hsgn, by rw [← mul_assoc, hσσ, one_mul]⟩
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let N : ℂ ≃ₜ ℂ :=
    { toFun := fun z => (z - g.x) / d
      invFun := fun w => w * d + g.x
      left_inv := fun z => by
        change (z - g.x) / d * d + g.x = z
        rw [div_mul_cancel₀ _ hdc, sub_add_cancel]
      right_inv := fun w => by
        change (w * d + g.x - g.x) / d = w
        rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hdc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hN : ∀ z, N z = (z - g.x) / d := fun _ => rfl
  have hNim : ∀ z : ℂ, 0 < z.im → 0 < (N z).im := by
    intro z hz
    rw [hN, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos hz hd
  have hNx : N g.x = 0 := by rw [hN, sub_self, zero_div]
  have hNy : N g.y = (e.sign : ℂ) := by
    rw [hN, ← Complex.ofReal_sub, hyx, Complex.ofReal_mul, mul_div_cancel_right₀ _ hdc]
  have hNarg : ∀ z : ℂ, (N z).arg = (z - g.x).arg := by
    intro z
    rw [hN, div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.2 hd)]
  -- the radius
  have hK'c : IsCompact (p '' Icc u T ∪ q '' Icc v t) :=
    (isCompact_Icc.image_of_continuousOn (hpc.mono hsub_T)).union
      (isCompact_Icc.image_of_continuousOn (hqc.mono hsub_t))
  obtain ⟨M, hM⟩ := hK'c.exists_bound_of_continuousOn N.continuous.continuousOn
  have hMp : ∀ i ∈ Icc u T, ‖N (p i)‖ ≤ M := fun i hiT => hM _ (Or.inl ⟨i, hiT, rfl⟩)
  have hMq : ∀ i ∈ Icc v t, ‖N (q i)‖ ≤ M := fun i hiT => hM _ (Or.inr ⟨i, hiT, rfl⟩)
  have hM1 : 1 ≤ M := by
    have h1 := hMq v ⟨le_rfl, hvt.le⟩
    rw [hqv, hNy, Complex.norm_real] at h1
    rcases hσ with h2 | h2 <;> rw [h2] at h1 <;> simpa using h1
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = M + 1 := ⟨_, rfl⟩
  have hR : 1 < R := by rw [hRdef]; linarith
  have hMR : M < R := by rw [hRdef]; linarith
  -- the continuation to the circle
  obtain ⟨z, hzV, hzR⟩ : ∃ z ∈ V, R < ‖N z‖ := by
    by_contra hcon
    push_neg at hcon
    refine he (Metric.isBounded_closedBall.subset (t := Metric.closedBall (g.x : ℂ) (R * d)) fun w hw => ?_)
    have h1 := hcon w hw
    rw [hN, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ hd] at h1
    rwa [Metric.mem_closedBall, dist_eq_norm]
  have hpTV : p T ∈ V := hpV T ⟨hsT, le_rfl⟩
  have hpTz : p T ≠ z := by
    intro h1
    rw [← h1] at hzR
    exact absurd (hMp T ⟨huT.le, le_rfl⟩) (not_le.2 (hMR.trans hzR))
  obtain ⟨σ, hσa, hσV⟩ := exists_arc_in_open hVo isPreconnected_connectedComponentIn hpTV hzV hpTz
  have hsubP : Icc s T ⊆ Icc u r := fun i hiT => ⟨hus.le.trans hiT.1, hiT.2.trans hT.le⟩
  have hPc : IsClosed (p '' Icc s T) :=
    (isCompact_Icc.image_of_continuousOn (hpc.mono hsubP)).isClosed
  let Tm : Set ℝ := Icc 0 1 ∩ σ ⁻¹' (p '' Icc s T)
  have hTmc : IsCompact Tm :=
    isCompact_Icc.of_isClosed_subset (hσa.1.preimage_isClosed_of_isClosed isClosed_Icc hPc)
      inter_subset_left
  have h0Tm : (0 : ℝ) ∈ Tm :=
    ⟨⟨le_rfl, zero_le_one⟩, T, ⟨hsT.le, le_rfl⟩, hσa.2.2.1.symm⟩
  obtain ⟨τs, hτs, hmax⟩ := hTmc.exists_isGreatest ⟨0, h0Tm⟩
  obtain ⟨is, his, hise⟩ := hτs.2
  have hσmem : ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ V := fun τ hτ => hσV ⟨τ, hτ, rfl⟩
  have his' : s < is := by
    refine lt_of_le_of_ne his.1 fun h1 => ?_
    have h2 := (hVsub (hσmem τs hτs.1)).2
    rw [← hise, ← h1] at h2
    exact h2 (Or.inl ⟨s, ⟨hus.le, le_rfl⟩, rfl⟩)
  have hisT : is ∈ Icc u T := ⟨hus.le.trans his.1, his.2⟩
  have hnτs : ‖N (σ τs)‖ < R := by
    rw [← hise]
    exact (hMp is hisT).trans_lt hMR
  have hτs1 : τs < 1 := by
    refine lt_of_le_of_ne hτs.1.2 fun h1 => ?_
    rw [h1, hσa.2.2.2] at hnτs
    exact lt_asymm hnτs hzR
  have hsub1 : Icc τs 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hτs.1.1
  have hφ : ContinuousOn (fun τ => ‖N (σ τ)‖) (Icc 0 1) :=
    (N.continuous.comp_continuousOn hσa.1).norm
  let H1 : Set ℝ := Icc τs 1 ∩ (fun τ => ‖N (σ τ)‖) ⁻¹' Ici R
  have hH1c : IsCompact H1 :=
    isCompact_Icc.of_isClosed_subset
      ((hφ.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have h1H1 : (1 : ℝ) ∈ H1 := by
    refine ⟨⟨hτs1.le, le_rfl⟩, ?_⟩
    change R ≤ ‖N (σ 1)‖
    rw [hσa.2.2.2]
    exact hzR.le
  obtain ⟨τ1, hτ1, hmin⟩ := hH1c.exists_isLeast ⟨1, h1H1⟩
  have hτs1' : τs < τ1 := by
    refine lt_of_le_of_ne hτ1.1.1 fun h1 => ?_
    have h2 : R ≤ ‖N (σ τ1)‖ := hτ1.2
    rw [← h1] at h2
    exact absurd h2 (not_le.2 hnτs)
  have hτ1R : ‖N (σ τ1)‖ = R := by
    have h1 : R ∈ Icc (‖N (σ τs)‖) (‖N (σ τ1)‖) := ⟨hnτs.le, hτ1.2⟩
    obtain ⟨τ, hτ, e1⟩ := intermediate_value_Icc hτ1.1.1
      (hφ.mono ((Icc_subset_Icc_right hτ1.1.2).trans hsub1)) h1
    have h2 : τ ∈ H1 := ⟨⟨hτ.1, hτ.2.trans hτ1.1.2⟩, e1.ge⟩
    have h3 := le_antisymm hτ.2 (hmin h2)
    rw [← h3]
    exact e1
  -- the three arms
  let g1 : ℝ → ℂ := fun τ => N (p (s + τ * (is - s)))
  let g2 : ℝ → ℂ := fun τ => N (σ (τs + τ * (τ1 - τs)))
  have hin1 : ∀ τ ∈ Icc (0 : ℝ) 1, s + τ * (is - s) ∈ Icc s is := fun τ hτ =>
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.1 (sub_pos.2 his').le), by
      have h1 := mul_le_of_le_one_left (sub_pos.2 his').le hτ.2
      linarith⟩
  have hin2 : ∀ τ ∈ Icc (0 : ℝ) 1, τs + τ * (τ1 - τs) ∈ Icc τs τ1 := fun τ hτ =>
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.1 (sub_pos.2 hτs1').le), by
      have h1 := mul_le_of_le_one_left (sub_pos.2 hτs1').le hτ.2
      linarith⟩
  have hsubis : Icc s is ⊆ Icc u r := (Icc_subset_Icc_right his.2).trans hsubP
  have hsubτ : Icc τs τ1 ⊆ Icc (0 : ℝ) 1 := (Icc_subset_Icc_right hτ1.1.2).trans hsub1
  have hg1 : IsArcFrom g1 (N (p s)) (N (p is)) := by
    refine ⟨N.continuous.comp_continuousOn (hpc.comp (by fun_prop) fun τ hτ => hsubis (hin1 τ hτ)),
      ?_, ?_, ?_⟩
    · intro x1 hx1 x2 hx2 e1
      have h1 := hpi (hsubis (hin1 x1 hx1)) (hsubis (hin1 x2 hx2)) (N.injective e1)
      exact mul_right_cancel₀ (sub_pos.2 his').ne' (add_left_cancel h1)
    · simp [g1]
    · simp [g1]
  have hg2 : IsArcFrom g2 (N (p is)) (N (σ τ1)) := by
    refine ⟨N.continuous.comp_continuousOn (hσa.1.comp (by fun_prop) fun τ hτ => hsubτ (hin2 τ hτ)),
      ?_, ?_, ?_⟩
    · intro x1 hx1 x2 hx2 e1
      have h1 := hσa.2.1 (hsubτ (hin2 x1 hx1)) (hsubτ (hin2 x2 hx2)) (N.injective e1)
      exact mul_right_cancel₀ (sub_pos.2 hτs1').ne' (add_left_cancel h1)
    · simp [g2, hise]
    · simp [g2]
  let γ : ℝ → ℂ := cat g1 g2
  have hγ : IsArcFrom γ (N (p s)) (N (σ τ1)) := by
    refine isArc_cat hg1 hg2 ?_
    rintro w ⟨⟨x1, hx1, rfl⟩, x2, hx2, e1⟩
    have h1 : σ (τs + x2 * (τ1 - τs)) = p (s + x1 * (is - s)) := N.injective e1
    have h2 : τs + x2 * (τ1 - τs) ∈ Tm :=
      ⟨hsubτ (hin2 x2 hx2), _, ⟨(hin1 x1 hx1).1, (hin1 x1 hx1).2.trans his.2⟩, h1.symm⟩
    have h3 : x2 * (τ1 - τs) ≤ 0 := by linarith [hmax h2]
    have h4 : x2 = 0 := le_antisymm
      (le_of_not_gt fun h => absurd h3 (not_le.2 (mul_pos h (sub_pos.2 hτs1')))) hx2.1
    rw [mem_singleton_iff, ← e1, h4]
    simp [g2, hise]
  have hγl : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ 1 / 2 → γ τ = g1 (2 * τ) ∧ 2 * τ ∈ Icc (0 : ℝ) 1 :=
    fun τ hτ h1 => ⟨if_pos h1, by linarith [hτ.1], by linarith⟩
  have hγr : ∀ τ ∈ Icc (0 : ℝ) 1, ¬ τ ≤ 1 / 2 →
      γ τ = g2 (2 * τ - 1) ∧ 2 * τ - 1 ∈ Icc (0 : ℝ) 1 :=
    fun τ hτ h1 => ⟨if_neg h1, by linarith, by linarith [hτ.2]⟩
  have hγK : ∀ τ ∈ Icc (0 : ℝ) 1, N.symm (γ τ) ∈ K → τ = 0 := by
    intro τ hτ hK
    by_cases h1 : τ ≤ 1 / 2
    · obtain ⟨e1, h2⟩ := hγl τ hτ h1
      rw [e1] at hK
      change N.symm (N (p (s + 2 * τ * (is - s)))) ∈ K at hK
      rw [N.symm_apply_apply] at hK
      have h3 := hin1 _ h2
      rcases eq_or_lt_of_le h3.1 with h4 | h4
      · have h5 : 2 * τ * (is - s) = 0 := by linarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · linarith
        · exact absurd h6 (sub_pos.2 his').ne'
      · exact absurd hK (hVsub (hpV _ ⟨h4, h3.2.trans his.2⟩)).2
    · obtain ⟨e1, h2⟩ := hγr τ hτ h1
      rw [e1] at hK
      change N.symm (N (σ (τs + (2 * τ - 1) * (τ1 - τs)))) ∈ K at hK
      rw [N.symm_apply_apply] at hK
      exact absurd hK (hVsub (hσmem _ (hsubτ (hin2 _ h2)))).2
  have hγHD : ∀ τ ∈ Ico (0 : ℝ) 1, γ τ ∈ HD R := by
    intro τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    by_cases h1 : τ ≤ 1 / 2
    · obtain ⟨e1, h2⟩ := hγl τ hτ' h1
      have h3 := hin1 _ h2
      rw [e1]
      refine ⟨hNim _ (hpH _ ⟨hus.trans_le h3.1, (hsubis h3).2⟩), ?_⟩
      exact (hMp _ ⟨(hsubis h3).1, h3.2.trans his.2⟩).trans_lt hMR
    · obtain ⟨e1, h2⟩ := hγr τ hτ' h1
      have h3 := hin2 _ h2
      rw [e1]
      refine ⟨hNim _ (hVsub (hσmem _ (hsubτ h3))).1, ?_⟩
      have h4 : τs + (2 * τ - 1) * (τ1 - τs) < τ1 := by
        have h5 := mul_lt_of_lt_one_left (sub_pos.2 hτs1') (show 2 * τ - 1 < 1 by linarith [hτ.2])
        linarith
      refine lt_of_not_ge fun h5 => ?_
      exact absurd (hmin ⟨⟨h3.1, h3.2.trans hτ1.1.2⟩, h5⟩) (not_le.2 h4)
  have hγ1 : γ 1 = N (σ τ1) := hγ.2.2.2
  let α : ℝ → ℂ := fun τ => N (p (u + τ * (s - u)))
  let β : ℝ → ℂ := fun τ => N (q (v + τ * (t - v)))
  have hinα : ∀ τ ∈ Icc (0 : ℝ) 1, u + τ * (s - u) ∈ Icc u s := fun τ hτ =>
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.1 (sub_pos.2 hus).le), by
      have h1 := mul_le_of_le_one_left (sub_pos.2 hus).le hτ.2
      linarith⟩
  have hinβ : ∀ τ ∈ Icc (0 : ℝ) 1, v + τ * (t - v) ∈ Icc v t := fun τ hτ =>
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.1 (sub_pos.2 hvt).le), by
      have h1 := mul_le_of_le_one_left (sub_pos.2 hvt).le hτ.2
      linarith⟩
  have hα1 : α 1 = N (p s) := by simp [α]
  have hβ1 : β 1 = N (p s) := by simp [β, hpq]
  have hαinj : InjOn α (Icc 0 1) := by
    intro x1 hx1 x2 hx2 e1
    have h1 := hpi (hsub_s (hinα x1 hx1)) (hsub_s (hinα x2 hx2)) (N.injective e1)
    exact mul_right_cancel₀ (sub_pos.2 hus).ne' (add_left_cancel h1)
  have hβinj : InjOn β (Icc 0 1) := by
    intro x1 hx1 x2 hx2 e1
    have h1 := hqi (hsub_t (hinβ x1 hx1)) (hsub_t (hinβ x2 hx2)) (N.injective e1)
    exact mul_right_cancel₀ (sub_pos.2 hvt).ne' (add_left_cancel h1)
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let T0 : Tripod e.sign R :=
    { α := α
      β := β
      γ := γ
      αc := N.continuous.comp_continuousOn (hpc.comp (by fun_prop) fun τ hτ => hsub_s (hinα τ hτ))
      αi := hαinj
      βc := N.continuous.comp_continuousOn (hqc.comp (by fun_prop) fun τ hτ => hsub_t (hinβ τ hτ))
      βi := hβinj
      γc := hγ.1
      γi := hγ.2.1
      α0 := by simp [α, hpu, hNx]
      β0 := by simp [β, hqv, hNy]
      α1 := by rw [hα1, hγ.2.2.1]
      β1 := by rw [hβ1, hγ.2.2.1]
      αin := fun τ hτ => by
        have h1 := hinα τ (Ioc_subset_Icc_self hτ)
        have h2 : u < u + τ * (s - u) := lt_add_of_pos_right _ (mul_pos hτ.1 (sub_pos.2 hus))
        exact ⟨hNim _ (hpH _ ⟨h2, h1.2.trans hsr.le⟩),
          (hMp _ ⟨h1.1, h1.2.trans hsT.le⟩).trans_lt hMR⟩
      βin := fun τ hτ => by
        have h1 := hinβ τ (Ioc_subset_Icc_self hτ)
        have h2 : v < v + τ * (t - v) := lt_add_of_pos_right _ (mul_pos hτ.1 (sub_pos.2 hvt))
        exact ⟨hNim _ (hqH _ ⟨h2, h1.2.trans htn.le⟩), (hMq _ h1).trans_lt hMR⟩
      γin := hγHD
      γnorm := by rw [hγ1, hτ1R]
      γim := by
        rw [hγ1]
        exact hNim _ (hVsub (hσmem _ (hsubτ ⟨hτs1'.le, le_rfl⟩))).1
      αβ := fun x1 hx1 x2 hx2 e1 => by
        have h1 := hinα x1 hx1
        obtain ⟨h2, h3⟩ := hcross _ ⟨h1.1, h1.2.trans hsT.le⟩ _ (hinβ x2 hx2) (N.injective e1)
        constructor
        · exact mul_right_cancel₀ (sub_pos.2 hus).ne' (by linarith : x1 * (s - u) = 1 * (s - u))
        · exact mul_right_cancel₀ (sub_pos.2 hvt).ne' (by linarith : x2 * (t - v) = 1 * (t - v))
      αγ := fun x1 hx1 x2 hx2 e1 => by
        have h1 : x2 = 0 := by
          refine hγK x2 hx2 ?_
          rw [← e1]
          change N.symm (N (p (u + x1 * (s - u)))) ∈ K
          rw [N.symm_apply_apply]
          exact Or.inl ⟨_, hinα x1 hx1, rfl⟩
        refine ⟨hαinj hx1 h1mem ?_, h1⟩
        rw [e1, h1, hγ.2.2.1, hα1]
      βγ := fun x1 hx1 x2 hx2 e1 => by
        have h1 : x2 = 0 := by
          refine hγK x2 hx2 ?_
          rw [← e1]
          change N.symm (N (q (v + x1 * (t - v)))) ∈ K
          rw [N.symm_apply_apply]
          exact Or.inr ⟨_, hinβ x1 hx1, rfl⟩
        refine ⟨hβinj hx1 h1mem ?_, h1⟩
        rw [e1, h1, hγ.2.2.1, hβ1] }
  -- the flattening
  obtain ⟨G, hGr, hGu, hGl, hGT⟩ := exists_tripod_homeo hσ hR T0 (modelTripod e.sign R hσ hR)
  have hG0 : G 0 = 0 := by simpa using hGr 0
  obtain ⟨LG, hLG, hLG0⟩ := N27_4.exists_pairLift_of_halfPlane_homeo G hG0 hGu hGl
    (fun x1 hx1 => by rw [hGr]; exact ⟨by simpa using hx1, Complex.ofReal_im _⟩)
    (fun x1 hx1 => by rw [hGr]; exact ⟨by simpa using hx1, Complex.ofReal_im _⟩)
  let E : ℂ ≃ₜ ℂ :=
    { toFun := fun w => -Complex.I * w - 1
      invFun := fun w => Complex.I * (w + 1)
      left_inv := fun w => by
        change Complex.I * (-Complex.I * w - 1 + 1) = w
        linear_combination (-w) * Complex.I_mul_I
      right_inv := fun w => by
        change -Complex.I * (Complex.I * (w + 1)) - 1 = w
        linear_combination (-(w + 1)) * Complex.I_mul_I
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let F : ℂ ≃ₜ ℂ := (N.trans G).trans E
  have hF : ∀ w, F w = -Complex.I * G (N w) - 1 := fun _ => rfl
  let L : ℂ → ℂ → ℝ := fun z w => LG (N z) (N w) - π / 2
  have hL : PairLift univ F L := by
    constructor
    · have h1 : ContinuousOn (fun y : ℂ × ℂ => (N y.1, N y.2))
          {y | y.1 ∈ (univ : Set ℂ) ∧ y.2 ∈ (univ : Set ℂ) ∧ y.1 ≠ y.2} :=
        ((N.continuous.comp continuous_fst).prodMk (N.continuous.comp continuous_snd)).continuousOn
      exact (hLG.1.comp h1 fun y hy => ⟨mem_univ _, mem_univ _, N.injective.ne hy.2.2⟩).sub
        continuousOn_const
    · intro z1 _ z2 _ hne
      have h1 := hLG.2 (N z1) (mem_univ _) (N z2) (mem_univ _) (N.injective.ne hne)
      refine ⟨?_, by simp only [L, h1.2]⟩
      have h2 : ArgOf (-(π / 2)) (-Complex.I / d) := by
        refine ⟨div_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hdc, ?_⟩
        have h3 : cis (-(π / 2)) = -Complex.I := by
          unfold cis
          rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div,
            Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
        rw [h3, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg hd.le]
        push_cast
        ring
      have h3 := argOf_mul h1.1 h2
      have h4 : (F z2 - F z1) / (z2 - z1) =
          (G (N z2) - G (N z1)) / (N z2 - N z1) * (-Complex.I / d) := by
        have h5 : z2 - z1 ≠ 0 := sub_ne_zero.2 hne.symm
        have h6 : N z2 - N z1 = (z2 - z1) / d := by
          rw [hN, hN]
          ring
        rw [h6, hF, hF]
        field_simp
        ring
      rw [h4]
      exact h3
  have hLx : ∀ w : ℂ, 0 < w.im → L g.x w = (G (N w)).arg - (N w).arg - π / 2 := by
    intro w hw
    change LG (N g.x) (N w) - π / 2 = _
    rw [hNx, hLG0 (N w) (hNim w hw)]
  have hLs : ∀ w : ℂ, 0 < w.im → LG (e.sign : ℂ) w =
      (G w - (e.sign : ℂ)).arg - (w - (e.sign : ℂ)).arg := by
    intro w hw
    let D : Set (ℝ × ℂ) := univ ×ˢ {w | 0 < w.im}
    have hD : IsPreconnected D :=
      isPreconnected_univ.prod (convex_halfSpace_im_gt 0).isPreconnected
    have hne : ∀ y ∈ D, (y.1 : ℂ) ≠ y.2 := by
      intro y hy h1
      have h2 : 0 < y.2.im := hy.2
      rw [← h1, Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
    have hz1 : ∀ y ∈ D, 0 < (G y.2 - (y.1 : ℂ)).im := fun y hy => by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hGu _ hy.2
    have hz2 : ∀ y ∈ D, 0 < (y.2 - (y.1 : ℂ)).im := fun y hy => by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hy.2
    have hslit : ∀ x1 : ℂ, 0 < x1.im → x1 ∈ Complex.slitPlane := fun x1 h1 =>
      Complex.mem_slitPlane_iff.2 (Or.inr h1.ne')
    have hne0 : ∀ x1 : ℂ, 0 < x1.im → x1 ≠ 0 := fun x1 h1 => Complex.slitPlane_ne_zero (hslit x1 h1)
    have ha : ContinuousOn (fun y : ℝ × ℂ => LG (y.1 : ℂ) y.2) D := by
      have h1 : ContinuousOn (fun y : ℝ × ℂ => ((y.1 : ℂ), y.2)) D :=
        ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).continuousOn
      exact hLG.1.comp h1 fun y hy => ⟨mem_univ _, mem_univ _, hne y hy⟩
    have hb : ContinuousOn
        (fun y : ℝ × ℂ => (G y.2 - (y.1 : ℂ)).arg - (y.2 - (y.1 : ℂ)).arg) D := by
      intro y hy
      have h1 : ContinuousAt (fun y : ℝ × ℂ => G y.2 - (y.1 : ℂ)) y :=
        ((G.continuous.comp continuous_snd).sub
          (Complex.continuous_ofReal.comp continuous_fst)).continuousAt
      have h2 : ContinuousAt (fun y : ℝ × ℂ => y.2 - (y.1 : ℂ)) y :=
        (continuous_snd.sub (Complex.continuous_ofReal.comp continuous_fst)).continuousAt
      have h3 := ContinuousAt.comp (g := Complex.arg)
        (f := fun y : ℝ × ℂ => G y.2 - (y.1 : ℂ))
        (Complex.continuousAt_arg (hslit _ (hz1 y hy))) h1
      have h4 := ContinuousAt.comp (g := Complex.arg)
        (f := fun y : ℝ × ℂ => y.2 - (y.1 : ℂ))
        (Complex.continuousAt_arg (hslit _ (hz2 y hy))) h2
      exact (h3.sub h4).continuousWithinAt
    have key := N5_3LiftBase.arg_lifts_eqOn hD
      (f := fun y : ℝ × ℂ => (G y.2 - (y.1 : ℂ)) / (y.2 - (y.1 : ℂ))) ha hb
      (fun y hy => by
        have h1 := (hLG.2 (y.1 : ℂ) (mem_univ _) y.2 (mem_univ _) (hne y hy)).1
        rwa [hGr] at h1)
      (fun y hy => by
        have h1 := argOf_mul (argOf_argument (hne0 _ (hz1 y hy)))
          (argOf_inverse (argOf_argument (hne0 _ (hz2 y hy))))
        rw [← sub_eq_add_neg, ← div_eq_mul_inv] at h1
        exact h1)
      (z₀ := (0, Complex.I)) ⟨mem_univ _, by simp⟩ (by
        change LG ((0 : ℝ) : ℂ) Complex.I = _
        rw [Complex.ofReal_zero, hLG0 Complex.I (show 0 < Complex.I.im by simp), sub_zero,
          sub_zero])
    exact key (x := (e.sign, w)) ⟨mem_univ _, hw⟩
  -- clocks
  obtain ⟨hf0, hfm, hfc, hfp⟩ := hf
  obtain ⟨hj0, hjm, hjc, hjq⟩ := hj
  have hTo : T ∈ Ioo u r := ⟨huT, hT⟩
  have hso : s ∈ Ioo u r := ⟨hus, hsr⟩
  have hto : t ∈ Ioo v n := ⟨hvt, htn⟩
  have hgateT := (hfa.2.2 T hTo).1
  have hgates := (hfa.2.2 s hso).1
  have hgatet := (hjb.2.2 t hto).1
  obtain ⟨hAc, hAi, hA0, hAl, hAb, hAloc⟩ := regular_passage (k := k) (θ := g.α) hx
  obtain ⟨hBc, hBi, hB0, hBl, hBb, hBloc⟩ := regular_passage (k := k) (θ := g.β) hy
  change ContinuousOn (g.first k h).pos (Ico 0 1) at hAc
  change InjOn (g.first k h).pos (Ico 0 1) at hAi
  change (g.first k h).pos 0 = (g.x : ℂ) at hA0
  change liftedSecants (Ico 0 1) (g.first k h).pos (g.first k h).arg at hAl
  change ∀ t ∈ Ioo (0 : ℝ) 1, (g.first k h).arg 0 t =
    ((g.first k h).pos t - (g.first k h).pos 0).arg at hAb
  change ∀ s ∈ Ioo (0 : ℝ) 1, (g.first k h).localArc s at hAloc
  change ContinuousOn (g.second k h).pos (Ico 0 1) at hBc
  change InjOn (g.second k h).pos (Ico 0 1) at hBi
  change (g.second k h).pos 0 = (g.y : ℂ) at hB0
  change liftedSecants (Ico 0 1) (g.second k h).pos (g.second k h).arg at hBl
  change ∀ t ∈ Ioo (0 : ℝ) 1, (g.second k h).arg 0 t =
    ((g.second k h).pos t - (g.second k h).pos 0).arg at hBb
  change ∀ s ∈ Ioo (0 : ℝ) 1, (g.second k h).localArc s at hBloc
  have hfimg : ∀ i ∈ Icc u r, f '' Icc u i = Icc 0 (f i) := by
    intro i hir
    have h1 : Icc u i ⊆ Icc u r := Icc_subset_Icc_right hir.2
    rw [(hfc.mono h1).image_Icc_of_monotoneOn hir.1 (hfm.monotoneOn.mono h1), hf0]
  have hjimg : ∀ i ∈ Icc v n, j '' Icc v i = Icc 0 (j i) := by
    intro i hin
    have h1 : Icc v i ⊆ Icc v n := Icc_subset_Icc_right hin.2
    rw [(hjc.mono h1).image_Icc_of_monotoneOn hin.1 (hjm.monotoneOn.mono h1), hj0]
  have huu : u ∈ Icc u r := ⟨le_rfl, hur.le⟩
  have hvv : v ∈ Icc v n := ⟨le_rfl, hvn.le⟩
  have hTI : T ∈ Icc u r := ⟨huT.le, hT.le⟩
  have htIcc : t ∈ Icc v n := ⟨hvt.le, htn.le⟩
  have hisI : is ∈ Icc u r := ⟨hisT.1, his.2.trans hT.le⟩
  have hfs0 : 0 < f s := hf0 ▸ hfm huu hsIcc hus
  have hfsT : f s < f T := hfm hsIcc hTI hsT
  have hfT1 : f T < 1 := hgateT.2.1
  have hfsis : f s < f is := hfm hsIcc hisI his'
  have hfisT : f is ≤ f T := hfm.monotoneOn hisI hTI his.2
  have hfis1 : f is < 1 := hfisT.trans_lt hfT1
  have hjt0 : 0 < j t := hj0 ▸ hjm hvv htIcc hvt
  have hjt1 : j t < 1 := hgatet.2.1
  have hAs : (g.first k h).pos (f s) = p s := hfp s hsIcc
  have hBt : (g.second k h).pos (j t) = q t := hjq t htIcc
  -- the map along the two arms
  let ψ : ℝ → ℝ := fun i =>
    if i ≤ s then (i - u) / (s - u) - 1 else (i - s) / (is - s) * ((R - 1) / 2)
  have hFp : ∀ i ∈ Icc u is, F (p i) = (ψ i : ℂ) := by
    intro i hii
    by_cases h1 : i ≤ s
    · have h2 : (i - u) / (s - u) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hii.1) (sub_pos.2 hus).le,
          (div_le_one (sub_pos.2 hus)).2 (by linarith)⟩
      have h3 : α ((i - u) / (s - u)) = N (p i) := by
        change N (p (u + (i - u) / (s - u) * (s - u))) = N (p i)
        rw [div_mul_cancel₀ _ (sub_pos.2 hus).ne', add_sub_cancel]
      have h4 := (hGT _ h2).1
      change G (α ((i - u) / (s - u))) = (((i - u) / (s - u) : ℝ) : ℂ) * Complex.I at h4
      rw [h3] at h4
      have h5 : ψ i = (i - u) / (s - u) - 1 := if_pos h1
      rw [hF, h4, h5, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination (-(((i - u) / (s - u) : ℝ) : ℂ)) * Complex.I_mul_I
    · have h1' : s < i := lt_of_not_ge h1
      have h2 : (i - s) / (is - s) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_pos.2 h1').le (sub_pos.2 his').le,
          (div_le_one (sub_pos.2 his')).2 (by linarith [hii.2])⟩
      have h3 : γ ((i - s) / (is - s) / 2) = N (p i) := by
        rw [show γ ((i - s) / (is - s) / 2) = g1 ((i - s) / (is - s)) from cat_left h2]
        change N (p (s + (i - s) / (is - s) * (is - s))) = N (p i)
        rw [div_mul_cancel₀ _ (sub_pos.2 his').ne', add_sub_cancel]
      have h4 := (hGT _ (Tripod.half_mem h2)).2.2
      change G (γ ((i - s) / (is - s) / 2)) =
        ((1 + (i - s) / (is - s) / 2 * (R - 1) : ℝ) : ℂ) * Complex.I at h4
      rw [h3] at h4
      have h5 : ψ i = (i - s) / (is - s) * ((R - 1) / 2) := if_neg h1
      have h6 : (i - s) / (is - s) * ((R - 1) / 2) =
          (1 + (i - s) / (is - s) / 2 * (R - 1)) - 1 := by ring
      rw [hF, h4, h5, h6, Complex.ofReal_sub (1 + _), Complex.ofReal_one]
      linear_combination (-((1 + (i - s) / (is - s) / 2 * (R - 1) : ℝ) : ℂ)) * Complex.I_mul_I
  have hψ : ∀ i ∈ Icc u is, ∀ i' ∈ Icc u is, i < i' → ψ i < ψ i' := by
    intro i hii i' hii' hlt
    have hR2 : 0 < (R - 1) / 2 := by linarith
    by_cases h1 : i' ≤ s
    · have h2 : i ≤ s := hlt.le.trans h1
      simp only [ψ, if_pos h1, if_pos h2]
      exact sub_lt_sub_right (div_lt_div_of_pos_right (by linarith) (sub_pos.2 hus)) _
    · have h1' : s < i' := lt_of_not_ge h1
      by_cases h2 : i ≤ s
      · simp only [ψ, if_neg h1, if_pos h2]
        have h3 : (i - u) / (s - u) ≤ 1 := (div_le_one (sub_pos.2 hus)).2 (by linarith)
        have h4 : 0 < (i' - s) / (is - s) * ((R - 1) / 2) :=
          mul_pos (div_pos (sub_pos.2 h1') (sub_pos.2 his')) hR2
        linarith
      · simp only [ψ, if_neg h1, if_neg h2]
        exact mul_lt_mul_of_pos_right
          (div_lt_div_of_pos_right (by linarith) (sub_pos.2 his')) hR2
  have hposA : ∀ P Q : ℝ, 0 ≤ P → P < Q → Q ≤ f is → ∃ ρ : ℝ, 0 < ρ ∧
      F ((g.first k h).pos Q) - F ((g.first k h).pos P) = (ρ : ℂ) * 1 := by
    intro P Q hP hPQ hQ
    have hPm : P ∈ f '' Icc u is := by
      rw [hfimg is hisI]; exact ⟨hP, hPQ.le.trans hQ⟩
    have hQm : Q ∈ f '' Icc u is := by
      rw [hfimg is hisI]; exact ⟨hP.trans hPQ.le, hQ⟩
    obtain ⟨i, hii, rfl⟩ := hPm
    obtain ⟨i', hii', rfl⟩ := hQm
    have h1 : Icc u is ⊆ Icc u r := Icc_subset_Icc_right hisI.2
    have h2 : i < i' := (hfm.lt_iff_lt (h1 hii) (h1 hii')).1 hPQ
    refine ⟨ψ i' - ψ i, sub_pos.2 (hψ i hii i' hii' h2), ?_⟩
    rw [hfp i (h1 hii), hfp i' (h1 hii'), hFp i hii, hFp i' hii', Complex.ofReal_sub, mul_one]
  have hτB : ∀ i ∈ Icc v t, (i - v) / (t - v) ∈ Icc (0 : ℝ) 1 := fun i hii =>
    ⟨div_nonneg (sub_nonneg.2 hii.1) (sub_pos.2 hvt).le,
      (div_le_one (sub_pos.2 hvt)).2 (by linarith [hii.2])⟩
  have hFq : ∀ i ∈ Icc v t, F (q i) =
      (((i - v) / (t - v) - 1 : ℝ) : ℂ) * (1 + (e.sign : ℂ) * Complex.I) := by
    intro i hii
    have h3 : β ((i - v) / (t - v)) = N (q i) := by
      change N (q (v + (i - v) / (t - v) * (t - v))) = N (q i)
      rw [div_mul_cancel₀ _ (sub_pos.2 hvt).ne', add_sub_cancel]
    have h4 := (hGT _ (hτB i hii)).2.1
    change G (β ((i - v) / (t - v))) =
      (e.sign : ℂ) + (((i - v) / (t - v) : ℝ) : ℂ) * (Complex.I - (e.sign : ℂ)) at h4
    rw [h3] at h4
    rw [hF, h4, Complex.ofReal_sub _ (1 : ℝ), Complex.ofReal_one]
    linear_combination (-(((i - v) / (t - v) : ℝ) : ℂ)) * Complex.I_mul_I
  have hBpre : ∀ Q ∈ Icc (0 : ℝ) (j t), ∃ i ∈ Icc v t, j i = Q := by
    intro Q hQ
    rw [← hjimg t htIcc] at hQ
    exact hQ
  have hposB : ∀ P Q : ℝ, 0 ≤ P → P < Q → Q ≤ j t → ∃ ρ : ℝ, 0 < ρ ∧
      F ((g.second k h).pos Q) - F ((g.second k h).pos P) =
        (ρ : ℂ) * (1 + (e.sign : ℂ) * Complex.I) := by
    intro P Q hP hPQ hQ
    obtain ⟨i, hii, rfl⟩ := hBpre P ⟨hP, hPQ.le.trans hQ⟩
    obtain ⟨i', hii', rfl⟩ := hBpre Q ⟨hP.trans hPQ.le, hQ⟩
    have h2 : i < i' := (hjm.lt_iff_lt (hsub_t hii) (hsub_t hii')).1 hPQ
    refine ⟨(i' - v) / (t - v) - (i - v) / (t - v),
      sub_pos.2 (div_lt_div_of_pos_right (by linarith) (sub_pos.2 hvt)), ?_⟩
    rw [hjq i (hsub_t hii), hjq i' (hsub_t hii'), hFq i hii, hFq i' hii']
    push_cast
    ring
  -- the two angles
  have hGps : G (N (p s)) = Complex.I := by
    have h1 := (hGT 1 h1mem).1
    change G (α 1) = ((1 : ℝ) : ℂ) * Complex.I at h1
    rwa [hα1, Complex.ofReal_one, one_mul] at h1
  have hpsH : 0 < (p s).im := hpH s hsI
  have hargA : ∀ P Q : ℝ, 0 ≤ P → P < Q → Q ≤ f is →
      (g.first k h).arg P Q + L ((g.first k h).pos P) ((g.first k h).pos Q) = 0 := by
    refine angle_const hAc hAi hAl hL hfis1 (c := 1) ?_ hposA (w0 := f s) ⟨hfs0, hfsis.le⟩ ?_
    · exact ⟨one_ne_zero, by simp [cis]⟩
    · rw [hAb (f s) ⟨hfs0, hfsT.trans hfT1⟩, hA0, hAs, hLx _ hpsH, hGps, Complex.arg_I,
        hNarg]
      ring
  have hcB := argOf_diagonal hσ
  have hπ := Real.pi_pos
  have hargB : ∀ P Q : ℝ, 0 ≤ P → P < Q → Q ≤ j t →
      (g.second k h).arg P Q + L ((g.second k h).pos P) ((g.second k h).pos Q) =
        e.sign * (π / 4) := by
    refine angle_const hBc hBi hBl hL hjt1 hcB hposB (w0 := j t) ⟨hjt0, le_rfl⟩ ?_
    have hqt : 0 < (N (q t)).im := hNim _ (hqH t htI)
    have h1 : ((g.second k h).pos (j t) - (g.second k h).pos 0).arg =
        (N (q t) - (e.sign : ℂ)).arg := by
      have h2 : N (q t) - (e.sign : ℂ) = (q t - g.y) / d := by
        rw [← hNy, hN, hN]
        ring
      rw [h2, hB0, hBt, div_eq_inv_mul, ← Complex.ofReal_inv,
        Complex.arg_real_mul _ (inv_pos.2 hd)]
    have h3 : L g.y (q t) = LG (e.sign : ℂ) (N (q t)) - π / 2 := by
      change LG (N g.y) (N (q t)) - π / 2 = _
      rw [hNy]
    have h4 : G (N (q t)) = Complex.I := by rw [← hpq, hGps]
    have h5 : (Complex.I - (e.sign : ℂ)).arg = π / 2 + e.sign * (π / 4) := by
      have h6 : ArgOf (π / 2) Complex.I := by
        have h7 := argOf_argument Complex.I_ne_zero
        rwa [Complex.arg_I] at h7
      have h8 := argOf_mul h6 hcB
      have h9 : Complex.I * (1 + (e.sign : ℂ) * Complex.I) = Complex.I - (e.sign : ℂ) := by
        linear_combination (e.sign : ℂ) * Complex.I_mul_I
      rw [h9] at h8
      refine argument_of_argOf h8 ?_
      rcases hσ with h10 | h10 <;> rw [h10] <;> constructor <;> linarith
    rw [hBb (j t) ⟨hjt0, hjt1⟩, h1, hB0, hBt, h3, hLs _ hqt, h4, h5]
    ring
  -- assembly
  have hlocA := hAloc (f s) ⟨hfs0, hfsT.trans hfT1⟩
  have hlocB := hBloc (j t) ⟨hjt0, hjt1⟩
  have hAB : (g.first k h).pos (f s) = (g.second k h).pos (j t) := by rw [hAs, hBt, hpq]
  have hisoA : (g.first k h).isolatedIn ((g.first k h).I ∩ Iic (f T)) (f s) :=
    isolated_prefix rfl hAc hAi hfs0 hfsT.le hfT1 hlocA
  have hisoB : (g.second k h).fresh (j t) :=
    isolated_prefix rfl hBc hBi hjt0 le_rfl hjt1 hlocB
  have hdis : Disjoint ((g.second k h).pos '' ((g.second k h).I ∩ Iio (j t)))
      ((g.first k h).pos '' ((g.first k h).I ∩ Iic (f T))) := by
    rw [Set.disjoint_left]
    rintro w ⟨Q, ⟨hQ0, hQt⟩, rfl⟩ ⟨P, ⟨hP0, hPT⟩, e1⟩
    obtain ⟨i', hi', rfl⟩ := hBpre Q ⟨hQ0.1.le, hQt.le⟩
    have hPm : P ∈ f '' Icc u T := by
      rw [hfimg T hTI]; exact ⟨hP0.1.le, hPT⟩
    obtain ⟨i, hii, rfl⟩ := hPm
    rw [hfp i (hsub_T hii), hjq i' (hsub_t hi')] at e1
    have h1 := (hcross i hii i' hi' e1).2
    exact hQt.ne (congrArg j h1)
  have hTmem : f T ∈ (g.first k h).I := ⟨hfs0.trans hfsT, hfT1⟩
  have hfirst' : (g.first k h).firstAt (g.second k h) (f T) (f s) (j t) :=
    ⟨hTmem, hfsT, hisoA, hisoB, hAB, hdis⟩
  have hstr : Flattening.straight ⟨F, L⟩ (g.first k h) (f s) := by
    refine ⟨hL, ?_, Ioo 0 (f is), Ioo_mem_nhds hfs0 hfsis, ?_⟩
    · change F ((g.first k h).pos (f s)) = 0
      rw [hAs, hFp s ⟨hus.le, his'.le⟩]
      have h1 : ψ s = 0 := by
        simp only [ψ, if_pos le_rfl]
        rw [div_self (sub_pos.2 hus).ne', sub_self]
      rw [h1, Complex.ofReal_zero]
    have hval : ∀ P ∈ Ioo 0 (f is), ∃ i ∈ Icc u is, f i = P := by
      intro P hP
      have h1 : P ∈ f '' Icc u is := by
        rw [hfimg is hisI]; exact Ioo_subset_Icc_self hP
      exact h1
    refine ⟨fun P hP Q hQ hPQ => ?_, fun P hP => ?_⟩
    · obtain ⟨ρ, hρ, e1⟩ := hposA P Q hP.1.le hPQ hQ.2.le
      rw [mul_one, sub_eq_iff_eq_add] at e1
      change (F ((g.first k h).pos P)).re < (F ((g.first k h).pos Q)).re
      rw [e1, Complex.add_re, Complex.ofReal_re]
      linarith
    · obtain ⟨i, hii, rfl⟩ := hval P hP
      change (F ((g.first k h).pos (f i))).im = 0
      rw [hfp i ⟨hii.1, hii.2.trans hisI.2⟩, hFp i hii, Complex.ofReal_im]
  have hFB : ∀ Q ∈ Ioo 0 (j t), ∃ ρ : ℝ, 0 < ρ ∧
      F ((g.second k h).pos Q) = -((ρ : ℂ) * (1 + (e.sign : ℂ) * Complex.I)) := by
    intro Q hQ
    obtain ⟨i, hii, rfl⟩ := hBpre Q (Ioo_subset_Icc_self hQ)
    have h1 : i < t := (hjm.lt_iff_lt (hsub_t hii) htIcc).1 hQ.2
    have h2 : (i - v) / (t - v) < 1 := (div_lt_one (sub_pos.2 hvt)).2 (by linarith)
    refine ⟨1 - (i - v) / (t - v), sub_pos.2 h2, ?_⟩
    rw [hjq i (hsub_t hii), hFq i hii]
    push_cast
    ring
  have hfrom : Flattening.fromSide ⟨F, L⟩ e (g.second k h) (j t) := by
    have h1 : ∀ᶠ Q in 𝓝[<] (j t), 0 < Flattening.height ⟨F, L⟩ e (g.second k h) Q := by
      filter_upwards [Ioo_mem_nhdsLT hjt0] with Q hQ
      obtain ⟨ρ, hρ, e1⟩ := hFB Q hQ
      change 0 < -e.sign * (F ((g.second k h).pos Q)).im
      have h2 : (F ((g.second k h).pos Q)).im = -(ρ * e.sign) := by
        rw [e1]
        simp
      have h3 : -e.sign * -(ρ * e.sign) = ρ := by linear_combination ρ * hσσ
      rw [h2, h3]
      exact hρ
    exact ⟨h1.mono fun _ h => h.le, h1.frequently⟩
  have hgap : Flattening.gap ⟨F, L⟩ e (g.first k h) (g.second k h) k (f s) (j t)
      (g.height k) := by
    refine ⟨0, 0, ⟨?_, ?_⟩, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hfsis] with Q hQ
      rw [Int.cast_zero, mul_zero]
      exact hargA (f s) Q hfs0.le hQ.1 hQ.2.le
    · filter_upwards [Ioo_mem_nhdsLT hjt0] with Q hQ
      obtain ⟨ρ, hρ, e1⟩ := hFB Q hQ
      rw [Int.cast_zero, mul_zero, add_zero]
      change _ = Flattening.halfArg e (-F ((g.second k h).pos Q))
      rw [e1, neg_neg, halfArg_diagonal e hρ]
      exact hargB Q (j t) hQ.1.le hQ.2 le_rfl
    · change (g.α - g.β) * chi k = -g.β * chi k - -g.α * chi k + (((0 - 0 : ℤ)) : ℝ) * period k
      simp
      ring
  exact ⟨e, hsgn, hgateT, hgatet, hfirst', ⟨hlocA, hlocB, hAB⟩, ⟨F, L⟩, hstr, hfrom, hgap⟩

end IGBlueprint.Lib.N27_3
