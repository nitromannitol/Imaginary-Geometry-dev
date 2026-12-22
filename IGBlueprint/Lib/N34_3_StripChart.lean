import IGBlueprint.ContourCells
import IGBlueprint.Geometry
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N34_3_LensShift

/-! Node 34.3: every lens at two wall lines has the window of the pocket between them, and
its moved exponential chart is a strip chart of that window. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

/-- A gap of two proper lines is bounded above and below over a bounded strip. -/
theorem gap_bounded_strip {a c : ℝ → ℂ} (ha : N29_1.ProperLine a) (hc : N29_1.ProperLine c)
    (M : ℝ) : ∃ K : ℝ, ∀ y ∈ upSet a ∩ downSet c, |y.re| ≤ M → |y.im| ≤ K := by
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hbd : ∀ {f : ℝ → ℂ}, N29_1.ProperLine f → ∃ K : ℝ, ∀ t, |(f t).re| ≤ M' → |(f t).im| ≤ K := by
    intro f hf
    obtain ⟨T1, h1⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot (-M'))
    obtain ⟨T2, h2⟩ := eventually_atTop.1 (hf.hi.eventually_gt_atTop M')
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := T1) (b := T2)).exists_bound_of_continuousOn
      (f := fun t => (f t).im) (continuous_im.comp hf.cont).continuousOn
    refine ⟨K, fun t ht => ?_⟩
    have ht' := abs_le.1 ht
    have h3 : T1 ≤ t := by
      by_contra h
      exact absurd (h1 t (le_of_lt (not_le.1 h))) (not_lt.2 ht'.1)
    have h4 : t ≤ T2 := by
      by_contra h
      exact absurd (h2 t (le_of_lt (not_le.1 h))) (not_lt.2 ht'.2)
    exact hK t ⟨h3, h4⟩
  obtain ⟨Ka, hKa⟩ := hbd ha
  obtain ⟨Kc, hKc⟩ := hbd hc
  set K := max Ka Kc with hKdef
  refine ⟨K, fun y hy hyM => ?_⟩
  have hyM' : |y.re| ≤ M' := hyM.trans (le_max_left _ _)
  have hre := abs_le.1 hyM'
  have himax : ∀ t : ℝ, (((t:ℂ) * I).re) = 0 ∧ ((t:ℂ) * I).im = t := fun t => by simp
  rw [abs_le]
  constructor
  · -- below the strip is below `a`
    by_contra hcon
    have hlt : y.im < -K := not_le.1 hcon
    obtain ⟨-, had, hadis, hacov, -, -, -, ⟨Y, hY⟩, -⟩ := ha.sides'
    set S : Set ℂ := {w | -M' ≤ w.re} ∩ {w | w.re ≤ M'} ∩ {w | w.im < -K} with hS
    have hSc : IsPreconnected S := ((((convex_halfSpace_re_ge (-M')).inter
      (convex_halfSpace_re_le M')).inter (convex_halfSpace_im_lt (-K)))).isPreconnected
    have hSsub : S ⊆ upSet a ∪ downSet a := by
      intro w hw
      rw [hacov]
      rintro ⟨t, rfl⟩
      have h1 := hKa t (abs_le.2 ⟨hw.1.1, hw.1.2⟩)
      have h2 : (a t).im < -K := hw.2
      have h3 := (abs_le.1 h1).1
      have h4 := le_max_left Ka Kc
      linarith
    set t := min Y (-K - 1) with ht
    have htS : (t:ℂ) * I ∈ S := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show -M' ≤ ((t:ℂ) * I).re
        rw [(himax t).1]
        linarith
      · show ((t:ℂ) * I).re ≤ M'
        rw [(himax t).1]
        exact hM0
      · show ((t:ℂ) * I).im < -K
        rw [(himax t).2]
        have := min_le_right Y (-K - 1)
        linarith
    have hsub : S ⊆ downSet a := by
      refine hSc.subset_right_of_subset_union (ha.sides'.1) had hadis hSsub ?_
      exact ⟨_, htS, hY t (min_le_left _ _)⟩
    have hyS : y ∈ S := ⟨⟨hre.1, hre.2⟩, hlt⟩
    exact disjoint_left.1 hadis hy.1 (hsub hyS)
  · by_contra hcon
    have hlt : K < y.im := not_le.1 hcon
    obtain ⟨hcu, hcd, hcdis, hccov, -, -, ⟨Y, hY⟩, -, -⟩ := hc.sides'
    set S : Set ℂ := {w | -M' ≤ w.re} ∩ {w | w.re ≤ M'} ∩ {w | K < w.im} with hS
    have hSc : IsPreconnected S := ((((convex_halfSpace_re_ge (-M')).inter
      (convex_halfSpace_re_le M')).inter (convex_halfSpace_im_gt K))).isPreconnected
    have hSsub : S ⊆ upSet c ∪ downSet c := by
      intro w hw
      rw [hccov]
      rintro ⟨t, rfl⟩
      have h1 := hKc t (abs_le.2 ⟨hw.1.1, hw.1.2⟩)
      have h2 : K < (c t).im := hw.2
      have h3 := (abs_le.1 h1).2
      have h4 := le_max_right Ka Kc
      linarith
    set t := max Y (K + 1) with ht
    have htS : (t:ℂ) * I ∈ S := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show -M' ≤ ((t:ℂ) * I).re
        rw [(himax t).1]
        linarith
      · show ((t:ℂ) * I).re ≤ M'
        rw [(himax t).1]
        exact hM0
      · show K < ((t:ℂ) * I).im
        rw [(himax t).2]
        have := le_max_right Y (K + 1)
        linarith
    have hsub : S ⊆ upSet c := by
      refine hSc.subset_left_of_subset_union hcu hcd hcdis hSsub ?_
      exact ⟨_, htS, hY t (le_max_left _ _)⟩
    have hyS : y ∈ S := ⟨⟨hre.1, hre.2⟩, hlt⟩
    exact disjoint_left.1 hcdis (hsub hyS) hy.2

/-- The closure of a packed gap adds only the two packed ends to the packed closure. -/
theorem closure_packed_gap {a c : ℝ → ℂ} (ha : N29_1.ProperLine a) (hc : N29_1.ProperLine c) :
    closure (packed '' (upSet a ∩ downSet c)) ⊆
      ({pt (-1)} ∪ {pt 1}) ∪ packed '' closure (upSet a ∩ downSet c) := by
  set G := upSet a ∩ downSet c with hG
  set S : Set ℂ := dia '' G with hS
  have himg : packed '' G = pt '' S := by
    rw [hS, image_image]
    exact image_congr fun w _ => N29_5.packed_eq w
  have hSd : S ⊆ diamond := by
    rintro _ ⟨y, -, rfl⟩
    exact dia_mem y
  have hcl : IsClosed {v : ℂ | |v.re| + |v.im| ≤ 1} :=
    isClosed_le ((continuous_re.abs).add continuous_im.abs) continuous_const
  have hSle : closure S ⊆ {v : ℂ | |v.re| + |v.im| ≤ 1} :=
    closure_minimal (fun v hv =>
      show |v.re| + |v.im| ≤ 1 from le_of_lt (show |v.re| + |v.im| < 1 from hSd hv)) hcl
  have hScomp : IsCompact (closure S) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im v).trans (hSle hv)
  have h1 : closure (pt '' S) ⊆ pt '' closure S :=
    closure_minimal (image_mono subset_closure) (hScomp.image OnePoint.continuous_coe).isClosed
  rw [himg]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := h1 hx
  have hle : |w.re| + |w.im| ≤ 1 := hSle hw
  have hre1 : |w.re| ≤ 1 := by
    have := abs_nonneg w.im
    linarith
  rcases hre1.lt_or_eq with hlt | heq
  swap
  · have him : w.im = 0 := by
      have : |w.im| ≤ 0 := by linarith
      exact abs_nonpos_iff.1 this
    refine Or.inl ?_
    rcases (abs_eq zero_le_one).1 heq with h | h
    · exact Or.inr (congrArg pt (Complex.ext (by simpa using h) (by simpa using him)))
    · exact Or.inl (congrArg pt (Complex.ext (by simpa using h) (by simpa using him)))
  refine Or.inr ?_
  set M := |unsq w.re| + 1 with hM
  obtain ⟨K₀, hK₀⟩ := gap_bounded_strip ha hc M
  set K := max K₀ 0 with hK
  set O : Set ℂ := (fun v : ℂ => v.re) ⁻¹' (Ioo (-1) 1 ∩ (fun u => |unsq u|) ⁻¹' Iio M) with hO
  have hOo : IsOpen O :=
    (continuousOn_unsq.abs.isOpen_inter_preimage isOpen_Ioo isOpen_Iio).preimage continuous_re
  have hwO : w ∈ O := by
    refine ⟨abs_lt.1 hlt, ?_⟩
    show |unsq w.re| < M
    rw [hM]
    linarith
  set F : Set ℂ := {v : ℂ | |v.im| ≤ (1 - |v.re|) * squeeze K} with hF
  have hFc : IsClosed F :=
    isClosed_le continuous_im.abs ((continuous_const.sub continuous_re.abs).mul continuous_const)
  have hsub : O ∩ S ⊆ F := by
    rintro v ⟨hvO, ⟨y, hy, rfl⟩⟩
    have hyre : |y.re| ≤ M := by
      have h2 : |unsq (squeeze y.re)| < M := hvO.2
      rw [unsq_squeeze] at h2
      exact h2.le
    have hyim : |y.im| ≤ K := (hK₀ y hy hyre).trans (le_max_left _ _)
    have h3 := abs_le.1 hyim
    have h4 : |squeeze y.im| ≤ squeeze K := by
      refine abs_le.2 ⟨?_, strictMono_squeeze.monotone h3.2⟩
      rw [← squeeze_neg]
      exact strictMono_squeeze.monotone h3.1
    have h5 : 0 < 1 - |squeeze y.re| := by
      have := abs_squeeze_lt y.re
      linarith
    show |(1 - |squeeze y.re|) * squeeze y.im| ≤ (1 - |squeeze y.re|) * squeeze K
    rw [abs_mul, abs_of_pos h5]
    exact mul_le_mul_of_nonneg_left h4 h5.le
  have hwF : w ∈ F :=
    closure_minimal hsub hFc (hOo.inter_closure ⟨hwO, hw⟩)
  have hwd : w ∈ diamond := by
    have h2 : |w.im| ≤ (1 - |w.re|) * squeeze K := hwF
    have h3 : squeeze K < 1 := (le_abs_self _).trans_lt (abs_squeeze_lt K)
    have h4 : 0 < 1 - |w.re| := by linarith
    have h5 := mul_lt_mul_of_pos_left h3 h4
    show |w.re| + |w.im| < 1
    linarith
  have hin : diaInv w ∈ closure G := by
    have h2 : ContinuousAt diaInv w := continuousOn_diaInv.continuousAt (isOpen_diamond.mem_nhds hwd)
    have h3 := h2.continuousWithinAt.mem_closure_image hw
    have h4 : diaInv '' S = G := by
      rw [hS, image_image]
      simp only [diaInv_dia, image_id']
    rwa [h4] at h3
  exact ⟨diaInv w, hin, by rw [N29_5.packed_eq, dia_diaInv hwd]⟩

theorem expPacked_packed_gap (y : ℂ) : expPacked (packed y) = pt (Complex.exp y) := by
  have h : ∀ s : ℝ, |s| = 1 → packed y ≠ pt (s : ℂ) := by
    intro s hs h
    rw [N29_5.packed_eq] at h
    have h' := congrArg Complex.re (OnePoint.coe_injective h)
    have h'' : squeeze y.re = s := by simpa [dia] using h'
    have := abs_squeeze_lt y.re
    rw [h'', hs] at this
    exact lt_irrefl _ this
  have h1 : packed y ≠ pt (-1) := by simpa using h (-1) (by simp)
  have h2 : packed y ≠ pt 1 := by simpa using h 1 (by simp)
  unfold expPacked
  rw [if_neg h1, if_neg h2, unpack_packed]

theorem expPacked_neg_one : expPacked (pt (-1)) = pt 0 := by
  unfold expPacked
  rw [if_pos rfl]

theorem expPacked_one : expPacked (pt 1) = pole := by
  have h : pt (1:ℂ) ≠ pt (-1) := fun h => by
    have := OnePoint.coe_injective h
    norm_num at this
  unfold expPacked
  rw [if_neg h, if_pos rfl]

/-- The exponential chart of the packed plane is continuous on a packed pocket with its
two ends. -/
theorem continuousOn_expPacked_gap (G : Set ℂ) :
    ContinuousOn expPacked (({pt (-1)} ∪ {pt 1}) ∪ packed '' G) := by
  have himg : packed '' G = pt '' (dia '' G) := by
    rw [image_image]
    exact image_congr fun w _ => N29_5.packed_eq w
  have hcomp : ∀ v ∈ diamond, expPacked (pt v) = pt (Complex.exp (diaInv v)) := by
    intro v hv
    conv_lhs => rw [← dia_diaInv hv, ← N29_5.packed_eq]
    exact expPacked_packed_gap _
  have hsub : dia '' G ⊆ diamond := by
    rintro _ ⟨y, -, rfl⟩
    exact dia_mem y
  have hev : ∀ u : ℂ, (fun v => pt (Complex.exp (diaInv v))) =ᶠ[𝓝[dia '' G] u]
      fun v => expPacked (pt v) := fun u =>
    eventually_mem_nhdsWithin.mono fun v hv => (hcomp v (hsub hv)).symm
  -- the limit along the pocket
  have hmain : ∀ u : ℂ, ∀ q : Sph,
      Tendsto (fun v => pt (Complex.exp (diaInv v))) (𝓝[dia '' G] u) (𝓝 q) →
      Tendsto expPacked (𝓝[packed '' G] (pt u)) (𝓝 q) := by
    intro u q h
    rw [himg]
    change Tendsto expPacked (𝓝[((↑) : ℂ → OnePoint ℂ) '' (dia '' G)] ((u : ℂ) : OnePoint ℂ))
      (𝓝 q)
    rw [OnePoint.nhdsWithin_coe_image]
    exact tendsto_map'_iff.2 (h.congr' (hev u))
  -- the parameter tends to an end
  have hunsq : ∀ s : ℝ, ∀ l : Filter ℝ, Tendsto unsq (𝓝[Ioo (-1) 1] s) l →
      Tendsto (fun v : ℂ => (diaInv v).re) (𝓝[dia '' G] (s:ℂ)) l := by
    intro s l h
    refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 := (continuous_re.tendsto (s:ℂ)).mono_left (nhdsWithin_le_nhds (s := dia '' G))
      rwa [ofReal_re] at h1
    · exact eventually_mem_nhdsWithin.mono fun v hv => abs_lt.1 (diamond_re (hsub hv))
  have hπ := Real.pi_pos
  have hmap : Tendsto (fun y : ℝ => π * y / 2) (𝓝[Ioo (-1) 1] (-1))
      (𝓝[>] (-(π/2))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy => ?_⟩
    · have h1 : Continuous fun y : ℝ => π * y / 2 := by fun_prop
      have h2 := (h1.tendsto (-1)).mono_left (nhdsWithin_le_nhds (s := Ioo (-1:ℝ) 1))
      rwa [show π * (-1) / 2 = -(π/2) by ring] at h2
    · show -(π/2) < π * y / 2
      nlinarith [hy.1]
  have hmap' : Tendsto (fun y : ℝ => π * y / 2) (𝓝[Ioo (-1) 1] 1) (𝓝[<] (π/2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy => ?_⟩
    · have h1 : Continuous fun y : ℝ => π * y / 2 := by fun_prop
      have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo (-1:ℝ) 1))
      rwa [mul_one] at h2
    · show π * y / 2 < π/2
      nlinarith [hy.2]
  have hbot : Tendsto (fun v : ℂ => (diaInv v).re) (𝓝[dia '' G] ((-1:ℝ):ℂ)) atBot :=
    hunsq (-1) atBot (Real.tendsto_tan_neg_pi_div_two.comp hmap)
  have htop : Tendsto (fun v : ℂ => (diaInv v).re) (𝓝[dia '' G] ((1:ℝ):ℂ)) atTop :=
    hunsq 1 atTop (Real.tendsto_tan_pi_div_two.comp hmap')
  have hm1 : Tendsto expPacked (𝓝[packed '' G] (pt (-1))) (𝓝 (pt 0)) := by
    refine hmain _ _ ?_
    have h1 : Tendsto (fun v => Complex.exp (diaInv v)) (𝓝[dia '' G] (-1:ℂ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [Complex.norm_exp]
      rw [show (-1:ℂ) = ((-1:ℝ):ℂ) by push_cast; ring]
      exact Real.tendsto_exp_atBot.comp hbot
    exact (OnePoint.continuous_coe.tendsto (0:ℂ)).comp h1
  have hp1 : Tendsto expPacked (𝓝[packed '' G] (pt 1)) (𝓝 pole) := by
    refine hmain _ _ ?_
    have h1 : Tendsto (fun v => Complex.exp (diaInv v)) (𝓝[dia '' G] (1:ℂ))
        (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      simp only [Complex.norm_exp]
      rw [show (1:ℂ) = ((1:ℝ):ℂ) by norm_num]
      exact Real.tendsto_exp_atTop.comp htop
    exact OnePoint.tendsto_coe_infty.comp h1
  have hne : pt (-1) ≠ pt 1 := fun h => by
    have := OnePoint.coe_injective h
    norm_num at this
  have hbotf : ∀ p q : Sph, p ≠ q → 𝓝[{q}] p = ⊥ := by
    intro p q hpq
    rw [← empty_mem_iff_bot]
    refine mem_nhdsWithin.2 ⟨{q}ᶜ, isOpen_compl_singleton, hpq, ?_⟩
    rintro x ⟨hx, hx'⟩
    exact (hx hx').elim
  have hself : ∀ p : Sph, Tendsto expPacked (𝓝[{p}] p) (𝓝 (expPacked p)) := fun p =>
    continuousWithinAt_singleton
  intro x hx
  unfold ContinuousWithinAt
  rw [nhdsWithin_union, nhdsWithin_union, tendsto_sup, tendsto_sup]
  rcases hx with (hx | hx) | ⟨y, hy, rfl⟩
  · rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨hself _, ?_⟩, ?_⟩
    · rw [hbotf _ _ hne]
      exact tendsto_bot
    · rw [expPacked_neg_one]
      exact hm1
  · rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨?_, hself _⟩, ?_⟩
    · rw [hbotf _ _ hne.symm]
      exact tendsto_bot
    · rw [expPacked_one]
      exact hp1
  · have hends : ∀ s : ℝ, |s| = 1 → packed y ≠ pt (s : ℂ) := by
      intro s hs h
      rw [N29_5.packed_eq] at h
      have h' := congrArg Complex.re (OnePoint.coe_injective h)
      have h'' : squeeze y.re = s := by simpa [dia] using h'
      have := abs_squeeze_lt y.re
      rw [h'', hs] at this
      exact lt_irrefl _ this
    have h1 : packed y ≠ pt (-1) := by simpa using hends (-1) (by simp)
    have h2 : packed y ≠ pt 1 := by simpa using hends 1 (by simp)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hbotf _ _ h1]
      exact tendsto_bot
    · rw [hbotf _ _ h2]
      exact tendsto_bot
    · rw [N29_5.packed_eq]
      refine hmain _ _ ?_
      rw [← N29_5.packed_eq, expPacked_packed_gap]
      have h3 : ContinuousAt diaInv (dia y) :=
        continuousOn_diaInv.continuousAt (isOpen_diamond.mem_nhds (dia_mem y))
      have h4 := ((OnePoint.continuous_coe (X := ℂ)).comp
        Complex.continuous_exp).continuousAt.comp h3
      have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := dia '' G))
      simp only [Function.comp_apply, diaInv_dia] at h5
      exact h5

theorem expPacked_injOn_gap {G : Set ℂ} (h : InjOn Complex.exp G) :
    InjOn expPacked (({pt (-1)} ∪ {pt 1}) ∪ packed '' G) := by
  have h0 : ∀ y : ℂ, pt (Complex.exp y) ≠ pt 0 := fun y e =>
    Complex.exp_ne_zero y (OnePoint.coe_injective e)
  have h1 : ∀ y : ℂ, pt (Complex.exp y) ≠ pole := fun y => OnePoint.coe_ne_infty _
  have h2 : pt (0:ℂ) ≠ pole := OnePoint.coe_ne_infty _
  rintro x ((hx | hx) | ⟨y, hy, rfl⟩) x' ((hx' | hx') | ⟨y', hy', rfl⟩) e
  all_goals try rw [mem_singleton_iff] at hx
  all_goals try rw [mem_singleton_iff] at hx'
  all_goals try subst x
  all_goals try subst x'
  all_goals simp only [expPacked_neg_one, expPacked_one, expPacked_packed_gap] at e
  all_goals first
    | rfl
    | exact absurd e h2
    | exact absurd e.symm h2
    | exact absurd e (h0 _)
    | exact absurd e.symm (h0 _)
    | exact absurd e (h1 _)
    | exact absurd e.symm (h1 _)
    | rw [h hy hy' (OnePoint.coe_injective e)]

theorem strip_zero_mem_closure : pt 0 ∈ closure half := by
  have h : (0:ℂ) ∈ closure H := by
    have h1 : Tendsto (fun n : ℕ => ((1/((n:ℝ)+1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h2.mul_const I
    refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ?_)
    have h3 : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    show 0 < (((1/((n:ℝ)+1) : ℝ) : ℂ) * I).im
    rw [Complex.mul_I_im, Complex.ofReal_re]
    exact h3
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)

theorem strip_pole_mem_closure : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => (((n:ℝ)+1 : ℝ) : ℂ) * I) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))).congr
      fun n => ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (by positivity)]
  have h2 := OnePoint.tendsto_coe_infty.comp h1
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ?_)
  refine mem_image_of_mem _ ?_
  have h3 : (0:ℝ) < (n:ℝ)+1 := by positivity
  show 0 < ((((n:ℝ)+1 : ℝ) : ℂ) * I).im
  rw [Complex.mul_I_im, Complex.ofReal_re]
  exact h3

/-- The trace of the packed path of a proper line. -/
theorem packedLine_trace_sub {a : Passage} (ha : ProperLine a) :
    a.packedLine.trace ⊆ ({pt (-1)} ∪ {pt 1}) ∪ packed '' range a.pos := by
  rw [packedLine_eq ha, N19_2.trace_ofRaw]
  rintro _ ⟨t, rfl⟩
  rw [lineRaw_apply]
  rcases eq_or_lt_of_le t.2.1 with h | h
  · rw [← h, lineFun_zero]
    exact Or.inl (Or.inl rfl)
  rcases eq_or_lt_of_le t.2.2 with h' | h'
  · rw [h', lineFun_one]
    exact Or.inl (Or.inr rfl)
  rw [lineFun_mid a ⟨h, h'⟩]
  exact Or.inr ⟨_, mem_range_self _, rfl⟩

/-- A lens with walls on two disjoint proper lines enters at the left end and leaves at the
right end. -/
theorem incident_ends {a c : Passage} (ha : ProperLine a) (hc : ProperLine c)
    (hd : Disjoint (range a.pos) (range c.pos)) {l : Lens} (h : l.incident a c) :
    l.chart (pt 0) = pt (-1) ∧ l.chart pole = pt 1 := by
  obtain ⟨hv, -, hw⟩ := h
  have hmem : ∀ x : Sph, x ∈ a.packedLine.trace → x ∈ c.packedLine.trace →
      x = pt (-1) ∨ x = pt 1 := by
    intro x hxa hxc
    rcases packedLine_trace_sub ha hxa with (h1 | h1) | ⟨y, hy, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h1
    rcases packedLine_trace_sub hc hxc with (h2 | h2) | ⟨y', hy', e⟩
    · exact Or.inl h2
    · exact Or.inr h2
    rw [packed_injective e] at hy'
    exact absurd hy' (disjoint_left.1 hd hy)
  have hentry : l.entry = pt (-1) ∨ l.entry = pt 1 := hmem _ hw.1.1 hw.2.1.1
  have hexit : l.exit = pt (-1) ∨ l.exit = pt 1 := hmem _ hw.1.2.1 hw.2.1.2.1
  have hne : l.entry ≠ l.exit := fun e =>
    OnePoint.coe_ne_infty (0:ℂ)
      (hv.2.2.2.1.injOn strip_zero_mem_closure strip_pole_mem_closure e)
  have hle := hw.1.2.2
  have hs : a.packedLine.run 0 = pt (-1) := packedLine_start ha
  have hf : a.packedLine.run 1 = pt 1 := packedLine_finish ha
  have h0 := N14_1.firstTime_start hs
  have h1 := N14_1.firstTime_finish (packedLine_simple ha) hf
  rcases hentry with e1 | e1
  · refine ⟨e1, hexit.resolve_left fun e2 => hne (e1.trans e2.symm)⟩
  · have e2 : l.exit = pt (-1) := hexit.resolve_right fun e2 => hne (e1.trans e2.symm)
    rw [e1, e2, h0, h1] at hle
    exact absurd hle (by norm_num)

/-- **The strip chart.** A lens at two disjoint proper lines whose connected gap is mapped
injectively by `exp` onto the window `V` has that window, and its moved chart is a strip
chart of it from the base point to infinity. -/
theorem strip_chart (a c : Passage) (ha : ProperLine a) (hc : ProperLine c)
    (hd : Disjoint (range a.pos) (range c.pos)) (hcon : IsConnected (a.gapRegion c))
    (hinj : InjOn Complex.exp (closure (a.gapRegion c))) (z : ℂ) (V : Window)
    (hV : (fun w => pt (Complex.exp w + z)) '' a.gapRegion c = onSphere V)
    (l : Lens) (h : l.incident a c) :
    l.window z = V ∧ StripChart (l.chartAt z) (onSphere V) (pt z) pole := by
  have hends := incident_ends ha hc hd h
  obtain ⟨hv, ⟨w₀, hw₀, hcomp⟩, -⟩ := h
  have hdom : points l.dom = a.gapRegion c := by
    rw [hcomp]
    exact hcon.isPreconnected.connectedComponentIn hw₀
  have hpV : points V = (fun w => Complex.exp w + z) '' a.gapRegion c := by
    have h1 : pt '' ((fun w => Complex.exp w + z) '' a.gapRegion c) = pt '' points V := by
      rw [image_image]
      exact hV
    exact (image_injective.2 OnePoint.coe_injective h1).symm
  constructor
  · have h1 : (fun x => x + z) '' l.physical = points V := by
      unfold Lens.physical
      rw [hdom, image_image, hpV]
    unfold Lens.window
    unfold win
    rw [h1]
    exact TopologicalSpace.Opens.ext V.isOpen.interior_eq
  have hap : N29_1.ProperLine a.pos := ⟨ha.cont, ha.inj, ha.bot, ha.top⟩
  have hcp : N29_1.ProperLine c.pos := ⟨hc.cont, hc.inj, hc.bot, hc.top⟩
  set G := a.gapRegion c with hG
  have hGeq : G = upSet a.pos ∩ downSet c.pos := rfl
  set K : Set Sph := ({pt (-1)} ∪ {pt 1}) ∪ packed '' closure G with hK
  have hroom : closure l.room ⊆ K := by
    unfold Lens.room
    rw [hdom, hK, hGeq]
    exact closure_packed_gap hap hcp
  obtain ⟨hU, hmaps, hcont, hbij, -⟩ := hv
  obtain ⟨hreg, hregd, hgbij, -, hgd⟩ := hU
  set f := l.chartAt z with hf
  have hfx : ∀ x, f x = translate z (expPacked (l.chart x)) := fun x => rfl
  have htr : ∀ q : ℂ, translate z (pt q) = pt (q + z) := fun q => rfl
  have htrc : Continuous (translate z) := by
    have h1 : translate z = ⇑((Homeomorph.addRight z).onePointCongr) := by
      funext x
      cases x <;> rfl
    rw [h1]
    exact (Homeomorph.continuous _)
  have htri : Function.Injective (translate z) := by
    have h1 : translate z = ⇑((Homeomorph.addRight z).onePointCongr) := by
      funext x
      cases x <;> rfl
    rw [h1]
    exact (Homeomorph.injective _)
  have hfc : ContinuousOn f (closure half) := by
    have h1 : MapsTo l.chart (closure half) K := fun x hx => hroom (hbij.mapsTo hx)
    exact htrc.comp_continuousOn ((continuousOn_expPacked_gap (closure G)).comp hcont h1)
  have hfi : InjOn f (closure half) := by
    intro x hx x' hx' e
    have h1 := htri e
    have h2 := expPacked_injOn_gap hinj (hroom (hbij.mapsTo hx)) (hroom (hbij.mapsTo hx')) h1
    exact hbij.injOn hx hx' h2
  have hlift : ∀ x ∈ half, ∃ y ∈ G, l.chart x = packed y ∧ f x = pt (Complex.exp y + z) := by
    intro x hx
    obtain ⟨y, hy, e⟩ := hmaps hx
    rw [hdom] at hy
    refine ⟨y, hy, e.symm, ?_⟩
    rw [hfx, ← e, expPacked_packed_gap, htr]
  have hbf : BijOn f half (onSphere V) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, -, e⟩ := hlift x hx
      rw [e, ← hV]
      exact mem_image_of_mem _ hy
    · exact hfi.mono subset_closure
    · intro q hq
      rw [← hV] at hq
      obtain ⟨y, hy, rfl⟩ := hq
      have h1 : pt y ∈ onSphere l.dom := by
        unfold onSphere
        rw [hdom]
        exact mem_image_of_mem _ hy
      obtain ⟨x, hx, e⟩ := hgbij.surjOn h1
      obtain ⟨y', -, e', e''⟩ := hlift x hx
      have h2 : y' = y := by
        have h3 : pt (unpack (l.chart x)) = pt y := e
        rw [e', unpack_packed] at h3
        exact OnePoint.coe_injective h3
      exact ⟨x, hx, h2 ▸ e''⟩
  have hreg' : IsRegion (onSphere V) := by
    refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen, ?_⟩
    rw [← hV]
    exact hcon.image _ ((OnePoint.continuous_coe.comp
      (Complex.continuous_exp.add continuous_const)).continuousOn)
  have hdiff : ∀ w, pt w ∈ half → f (pt w) ≠ pole → DifferentiableAt ℂ (localCoord f) w := by
    intro w hw _
    have hg : DifferentiableAt ℂ (localCoord (pt ∘ unpack ∘ l.chart)) w :=
      hgd w hw (OnePoint.coe_ne_infty _)
    have hH : IsOpen H := isOpen_lt continuous_const continuous_im
    have hwH : w ∈ H := by
      obtain ⟨u, hu, e⟩ := hw
      rwa [← OnePoint.coe_injective e]
    have h1 : localCoord f =ᶠ[𝓝 w]
        fun u => Complex.exp (localCoord (pt ∘ unpack ∘ l.chart) u) + z := by
      refine Filter.eventuallyEq_of_mem (hH.mem_nhds hwH) fun u hu => ?_
      obtain ⟨y, -, e, e'⟩ := hlift (pt u) (mem_image_of_mem _ hu)
      have h2 : localCoord (pt ∘ unpack ∘ l.chart) u = y := by
        show unpack (l.chart (pt u)) = y
        rw [e, unpack_packed]
      show value (f (pt u)) = _
      rw [e', h2]
      rfl
    exact (hg.cexp.add_const z).congr_of_eventuallyEq h1
  refine ⟨⟨⟨⟨hreg, hreg', hbf, hfc.mono subset_closure, hdiff⟩, hfc⟩, ?_, ?_⟩, hfi⟩
  · rw [hfx, hends.1, expPacked_neg_one, htr, zero_add]
  · rw [hfx, hends.2, expPacked_one]
    rfl

end IGBlueprint.Lib.N34_3
