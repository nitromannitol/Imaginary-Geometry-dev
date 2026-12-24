import IGBlueprint.Lib.N81_2FinGmkC

/-!
# The mark of the grown cut, 4: `grown_stubMark` from `OneTurn` and `EdgeOnce`
Taken over from the other group (`OP81_2_GrownMark`, 81.2), texts and names unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.GrownStub

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N4_3Rep

local notation "𝕀" => unitInterval

/-! ## The lemma -/

theorem grown_stubMark (turn : OneTurn) (once : EdgeOnce) (I J : AnnularCut) (A : DirectedPair) (s : ℝ)
    (hI : I.marked) (hS : I.stubMark) (hsep : I.separated) (hA : I.ordered A) (hpole : pole ∉ A.1.trace)
    (hgr : I.growthCut A.1 s J) : J.stubMark := by
  have hgr' := hgr
  obtain ⟨-, hJm, -, -, -, T, hT, hstub, Φ, hΦ⟩ := hgr'
  have step : Step I J A s T Φ := ⟨hI, hsep, hA, hpole, hgr, hT, hstub, hΦ⟩
  have hturn := turn I J A s T Φ step
  have honce := once I J A s T Φ step
  obtain ⟨hcontΦ, hmapΦ, -, htipΦ, hfirst, hsecond⟩ := hΦ
  obtain ⟨-, -, -, hm, hExt, htip, -, ⟨e, hgen, hse, -⟩, -⟩ := hI
  obtain ⟨-, -, -, hm', hExt', -, hfd, -, -⟩ := hJm
  have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hfd1 : J.driver ≤ J.force := by linarith [hfd.1]
  have hfd2 : J.force ≤ J.driver + fullTurn := by linarith [hfd.2]
  have hsep1 : I.driver < I.force := by linarith [hsep.1]
  have hsep2 : I.force < I.driver + fullTurn := by linarith [hsep.2]
  -- the path
  have hline := hA.1 false
  simp only [Bool.false_eq_true, if_false] at hline
  obtain ⟨hsimple, hstart, -, hclos, hfirstT, hdeck⟩ := hline
  have hdisj := hA.2.1
  set A1 := A.1 with hA1
  have hAcont : Continuous A1.run := Lib.N17_2Window.continuous_run A1
  have hfin : ∀ t ∈ 𝕀, A1.run t ≠ pole := fun t ht h => hpole ⟨t, ht, h⟩
  set c : ℝ → ℂ := fun t => value (A1.run t) with hc
  have hptc : ∀ t ∈ 𝕀, pt (c t) = A1.run t := fun t ht => pt_value (hfin t ht)
  have hccont : ContinuousOn c 𝕀 := continuousOn_value.comp hAcont.continuousOn fun t ht => hfin t ht
  have hstart' : A1.run 0 = pt (I.driver*Complex.I) := by
    have := hstart
    simpa [Curve.start, AnnularCut.start] using this
  have hc0 : c 0 = I.driver*Complex.I := by
    show value (A1.run 0) = _
    rw [hstart']; rfl
  have hcre : ∀ t ∈ 𝕀, (c t).re ∈ Icc 0 I.modulus := by
    intro t ht
    have h1 : pt (c t) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := by
      rw [hptc t ht]; exact hclos ⟨t, ht, rfl⟩
    have h2 : c t ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    rwa [closure_strip _ hm] at h2
  have hcm : ∀ t ∈ 𝕀, t < 1 → (c t).re ≠ I.modulus := by
    intro t ht ht1 h
    have h1 : A1.run t ∈ I.oneEdge := ⟨c t, h, hptc t ht⟩
    have h2 : A1.firstTime I.oneEdge ≤ t :=
      csInf_le ⟨0, by
        rintro x (rfl | hx)
        · exact zero_le_one
        · exact hx.1.1⟩ (mem_insert_of_mem _ ⟨ht, h1⟩)
    rw [hfirstT] at h2
    linarith
  -- the continued part
  have hTu : ∀ u ∈ 𝕀, T*u ∈ 𝕀 := fun u hu =>
    ⟨mul_nonneg hT.1.le hu.1, mul_le_one₀ hT.2.le hu.1 hu.2⟩
  have hTlt : ∀ u ∈ 𝕀, T*u < 1 := fun u hu =>
    lt_of_le_of_lt (mul_le_of_le_one_right hT.1.le hu.2) hT.2
  set c' : ℝ → ℂ := fun u => c (T*u) with hc'
  have hc'cont : ContinuousOn c' 𝕀 :=
    hccont.comp (continuous_const.mul continuous_id).continuousOn fun u hu => hTu u hu
  have hc'0 : c' 0 = I.driver*Complex.I := by
    show c (T*0) = _
    rw [mul_zero]; exact hc0
  have hc'inj : InjOn c' 𝕀 := by
    intro u hu v hv h
    have h1 : A1.run (T*u) = A1.run (T*v) := by
      rw [← hptc _ (hTu u hu), ← hptc _ (hTu v hv)]
      exact congrArg pt h
    exact mul_left_cancel₀ hT.1.ne' (hsimple (hTu u hu) (hTu v hv) h1)
  have hc'K : ∀ u ∈ 𝕀, c' u ∈ {w : ℂ | w.re ∈ Icc 0 I.modulus} := fun u hu => hcre _ (hTu u hu)
  have hLcont := logPoint_cont I hm hExt
  set g : ℝ → Sph := fun u => I.logPoint (c' u) with hg
  have hgcont : ContinuousOn g 𝕀 := hLcont.comp hc'cont hc'K
  -- contacts with the base
  have window : ∀ t ∈ 𝕀, 0 < t → (c' t).re = 0 → (c' t).im ∈ Icc (I.force-fullTurn) I.force → False := by
    intro t ht ht0 hre him
    refine (Set.disjoint_left.1 hdisj)
      (show A1.run (T*t) ∈ A1.trace \ {A1.start} from ⟨⟨T*t, hTu t ht, rfl⟩, ?_⟩) ?_
    · intro h
      have h1 : A1.run (T*t) = A1.run 0 := h
      have h2 := hsimple (hTu t ht) unitInterval.zero_mem h1
      exact (mul_pos hT.1 ht0).ne' h2
    · refine ⟨c' t, ⟨(c' t).im, him, ?_⟩, hptc _ (hTu t ht)⟩
      apply Complex.ext <;> simp [hre]
  have onBase : ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, u < v → (∀ t ∈ Icc u v, g t = g u) → ∀ t ∈ Icc u v, (c' t).re = 0 := by
    intro u hu v hv huv hconst t0 ht0
    have hsub : Icc u v ⊆ 𝕀 := Icc_subset_Icc hu.1 hv.2
    by_contra hne
    have h0 : (c' t0).re ∈ Ioo 0 I.modulus :=
      ⟨lt_of_le_of_ne (hc'K t0 (hsub ht0)).1 (Ne.symm hne),
        lt_of_le_of_ne (hc'K t0 (hsub ht0)).2 (hcm _ (hTu t0 (hsub ht0)) (hTlt t0 (hsub ht0)))⟩
    have hO : IsOpen ({w : ℂ | w.re ∈ Ioo 0 I.modulus} ∩ Metric.ball (c' t0) fullTurn) :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter Metric.isOpen_ball
    have hev : ∀ᶠ t in 𝓝[𝕀] t0, c' t ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus} ∩ Metric.ball (c' t0) fullTurn :=
      (hc'cont t0 (hsub ht0)).eventually_mem (hO.mem_nhds ⟨h0, Metric.mem_ball_self h2π⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨t, ht, htne, htd⟩ : ∃ t ∈ Icc u v, t ≠ t0 ∧ |t - t0| < δ := by
      rcases lt_or_ge t0 v with h | h
      · have h1 : t0 < min v (t0+δ/2) := lt_min h (by linarith)
        refine ⟨min v (t0+δ/2), ⟨ht0.1.trans h1.le, min_le_left _ _⟩, h1.ne', ?_⟩
        rw [abs_of_pos (by linarith)]
        linarith [min_le_right v (t0+δ/2)]
      · have h1 : max u (t0-δ/2) < t0 := max_lt (lt_of_lt_of_le huv h) (by linarith)
        refine ⟨max u (t0-δ/2), ⟨le_max_left _ _, h1.le.trans ht0.2⟩, h1.ne, ?_⟩
        rw [abs_of_neg (by linarith)]
        linarith [le_max_right u (t0-δ/2)]
    have htI := hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hsub ht⟩
    have h1 : I.logPoint (c' t) = I.logPoint (c' t0) := (hconst t ht).trans (hconst t0 ht0).symm
    have h2 : |(c' t).im - (c' t0).im| < fullTurn := by
      have h3 := Complex.abs_im_le_norm (c' t - c' t0)
      rw [Complex.sub_im] at h3
      refine lt_of_le_of_lt h3 ?_
      rw [← dist_eq_norm]; exact htI.2
    exact htne (hc'inj (hsub ht) (hsub ht0) (logPoint_near I hExt htI.1 h0 h2 h1))
  have fromStart : ∀ v ∈ 𝕀, 0 < v → (∀ t ∈ Icc (0 : ℝ) v, g t = g 0) → False := by
    intro v hv hv0 hconst
    have hbase := onBase 0 unitInterval.zero_mem v hv hv0 hconst
    have hO : IsOpen {w : ℂ | w.im ∈ Ioo (I.force-fullTurn) I.force} := isOpen_Ioo.preimage Complex.continuous_im
    have h0 : c' 0 ∈ {w : ℂ | w.im ∈ Ioo (I.force-fullTurn) I.force} := by
      rw [hc'0]
      simp only [mem_setOf_eq, Complex.mul_I_im, Complex.ofReal_re]
      exact ⟨by linarith, hsep1⟩
    have hev : ∀ᶠ t in 𝓝[𝕀] (0 : ℝ), c' t ∈ {w : ℂ | w.im ∈ Ioo (I.force-fullTurn) I.force} :=
      (hc'cont 0 unitInterval.zero_mem).eventually_mem (hO.mem_nhds h0)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have ht0 : 0 < min v (δ/2) := lt_min hv0 (by linarith)
    have htI : min v (δ/2) ∈ 𝕀 := ⟨ht0.le, (min_le_left _ _).trans hv.2⟩
    have h1 := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      linarith [min_le_right v (δ/2)], htI⟩
    exact window _ htI ht0 (hbase _ ⟨ht0.le, min_le_left _ _⟩) (Ioo_subset_Icc_self h1)
  have fullTurnBase : ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, u < v → (∀ t ∈ Icc u v, g t = g u) →
      fullTurn ≤ |(c' u).im - (c' v).im| → False := by
    intro u hu v hv huv hconst hlong
    have hbase := onBase u hu v hv huv hconst
    have hsub : Icc u v ⊆ 𝕀 := Icc_subset_Icc hu.1 hv.2
    have himc : ContinuousOn (fun t => (c' t).im) (uIcc u v) := by
      rw [uIcc_of_le huv.le]
      exact Complex.continuous_im.comp_continuousOn (hc'cont.mono hsub)
    set lo := min (c' u).im (c' v).im with hlo
    have hhi : lo + fullTurn ≤ max (c' u).im (c' v).im := by
      have := max_sub_min_eq_abs' (c' u).im (c' v).im
      linarith
    set j : ℤ := ⌈(lo - I.force)/fullTurn⌉ with hj
    have hj1 : lo ≤ I.force + fullTurn*j := by
      have h1 := Int.le_ceil ((lo - I.force)/fullTurn)
      rw [div_le_iff₀ h2π, ← hj] at h1
      linarith
    have hj2 : I.force + fullTurn*j ≤ lo + fullTurn := by
      have h1 := Int.ceil_lt_add_one ((lo - I.force)/fullTurn)
      rw [← hj] at h1
      have h2 : (j : ℝ) - 1 < (lo - I.force)/fullTurn := by linarith
      rw [lt_div_iff₀ h2π] at h2
      linarith
    obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc himc (show I.force + fullTurn*j ∈ uIcc (c' u).im (c' v).im from
      ⟨hj1, hj2.trans hhi⟩)
    rw [uIcc_of_le huv.le] at ht
    have htI := hsub ht
    have hval : c' t = ((I.force + fullTurn*j : ℝ) : ℂ)*Complex.I := by
      apply Complex.ext
      · simp [hbase t ht]
      · simpa using hte
    have ht0 : 0 < t := by
      rcases htI.1.lt_or_eq with h | h
      · exact h
      exfalso
      rw [← h, hc'0] at hval
      have h1 := congrArg Complex.im hval
      simp only [Complex.mul_I_im, Complex.ofReal_re] at h1
      have h3 : (j : ℝ) < 0 := by
        have : fullTurn*(j : ℝ) < 0 := by linarith
        exact neg_of_mul_neg_right this h2π.le
      have h4 : (-1 : ℝ) < j := by
        have : fullTurn*(-1) < fullTurn*(j : ℝ) := by linarith
        exact lt_of_mul_lt_mul_left this h2π.le
      have h5 : j < 0 := by exact_mod_cast h3
      have h6 : -1 < j := by exact_mod_cast h4
      omega
    refine hdeck j true ⟨T*t, ⟨mul_pos hT.1 ht0, hTlt t htI⟩, ?_⟩
    rw [← hptc _ (hTu t htI)]
    refine congrArg pt ?_
    change c' t = _
    rw [hval]
    show _ = deck j (value (pt (((I.force : ℝ) : ℂ)*Complex.I)))
    rw [value_pt]
    unfold deck
    push_cast
    ring
  -- the clock of the continued part
  have hgne : ∃ u : 𝕀, g u ≠ g 0 := by
    by_contra h
    push_neg at h
    exact fromStart 1 unitInterval.one_mem one_pos fun t ht => h ⟨t, ht⟩
  have hgL : 0 < Curve.clock (Lib.N5_2.rawOf g) 1 := pos_clock hgcont hgne
  set Φg := Phi (Lib.N5_2.rawOf g) with hΦg
  set G := Curve.ofFun g with hG
  have hGrun : ∀ u : 𝕀, G.run (Φg u) = g u := fun u => Lib.N5_2.run_Phi hgcont hgL u
  have hgR : ∀ u : 𝕀, Lib.N5_2.rawOf g u = g u := Lib.N1_2.ofFun_spec hgcont
  have Φg_const : ∀ u v : 𝕀, u < v → Φg u = Φg v → ∀ t ∈ Icc (u : ℝ) v, g t = g u := by
    intro u v huv h t ht
    have htI : t ∈ 𝕀 := ⟨u.2.1.trans ht.1, ht.2.trans v.2.2⟩
    have := const_of_Phi hgL huv.le h ⟨t, htI⟩ ht.1 ht.2
    rwa [hgR, hgR] at this
  have Φg_pos : ∀ u : 𝕀, (0 : ℝ) < u → (0 : ℝ) < (Φg u : ℝ) := by
    intro u hu
    refine lt_of_le_of_ne (Φg u).2.1 fun h => ?_
    have h1 : Φg 0 = Φg u := by
      rw [hΦg, Phi_zero _ hgL]
      exact Subtype.ext h
    exact fromStart u u.2 hu (Φg_const 0 u hu h1)
  -- the grown stub
  set F : ℝ → Sph := fun u => A1.run (T*u) with hF
  have hFcont : ContinuousOn F 𝕀 := (hAcont.comp (continuous_const.mul continuous_id)).continuousOn
  have hFfin : ∀ u ∈ 𝕀, F u ≠ pole := fun u hu => hfin _ (hTu u hu)
  have hC : A1.part 0 T = Curve.ofFun F := by
    unfold Curve.part
    refine congrArg _ (funext fun x => ?_)
    simp [hF]
  have hFne : ∃ u : 𝕀, F u ≠ F 0 := by
    refine ⟨1, fun h => ?_⟩
    have h1 : c' ((1 : 𝕀) : ℝ) = c' 0 := congrArg value h
    exact one_ne_zero (hc'inj unitInterval.one_mem unitInterval.zero_mem h1)
  have hFL : 0 < Curve.clock (Lib.N5_2.rawOf F) 1 := pos_clock hFcont hFne
  have hGmap : (A1.part 0 T).map (I.logPoint ∘ value) = G := by
    rw [hC]
    set C := Curve.ofFun F with hCd
    have hCcont : ContinuousOn C.run 𝕀 := Lib.N1_2.continuousOn_run C
    set φ : ℝ → ℝ := fun x => (Phi (Lib.N5_2.rawOf F) (projIcc 0 1 zero_le_one x) : ℝ) with hφ
    have hφc : Continuous φ :=
      continuous_subtype_val.comp ((Phi_continuous _).comp continuous_projIcc)
    have hCF : ∀ x (hx : x ∈ 𝕀), C.run (φ x) = F x := by
      intro x hx
      have : φ x = (Phi (Lib.N5_2.rawOf F) ⟨x, hx⟩ : ℝ) := by
        simp only [hφ, projIcc_of_mem zero_le_one hx]
      rw [this]
      exact Lib.N5_2.run_Phi hFcont hFL ⟨x, hx⟩
    have hrange : ∀ x ∈ 𝕀, ∃ u ∈ 𝕀, C.run x = F u := by
      intro x hx
      obtain ⟨u, hu⟩ := Phi_surj _ hFL ⟨x, hx⟩
      refine ⟨u, u.2, ?_⟩
      have h1 := hCF u u.2
      have h2 : φ u = x := by
        simp only [hφ, projIcc_of_mem zero_le_one u.2, Subtype.coe_eta, hu]
      rwa [h2] at h1
    have hcomp : ContinuousOn ((I.logPoint ∘ value) ∘ C.run) 𝕀 := by
      have h1 : ContinuousOn (value ∘ C.run) 𝕀 :=
        continuousOn_value.comp hCcont fun x hx => by
          obtain ⟨u, hu, h⟩ := hrange x hx
          show C.run x ≠ pole
          rw [h]; exact hFfin u hu
      refine hLcont.comp h1 fun x hx => ?_
      obtain ⟨u, hu, h⟩ := hrange x hx
      show value (C.run x) ∈ {w : ℂ | w.re ∈ Icc 0 I.modulus}
      rw [h]; exact hc'K u hu
    show Curve.ofFun ((I.logPoint ∘ value) ∘ C.run) = G
    rw [← Lib.N5_2.ofFun_comp hcomp (φ := φ) (fun u _ => (Phi (Lib.N5_2.rawOf F) _).2) hφc.continuousOn
      (fun x _ y _ hxy => Phi_mono _ (monotone_projIcc zero_le_one hxy))
      (by
        have : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
        simp only [hφ, this, Phi_zero _ hFL]; rfl)
      (by
        have : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
        simp only [hφ, this, Phi_one _ hFL]; rfl)]
    refine Lib.N5_2.ofFun_congr fun x hx => ?_
    show I.logPoint (value (C.run (φ x))) = g x
    rw [hCF x hx]
  have hJstub : J.stub = I.stub.join G := by rw [hstub, hGmap]
  have hfinG : I.stub.finish = G.start := by
    rw [hG, start_ofFun hgcont]
    show I.stub.finish = I.logPoint (c' 0)
    rw [hc'0, htip]
  have hstubne : ¬ ∀ t : 𝕀, I.stub.run t = I.stub.run 0 := by
    intro h
    have h1 : I.stub.trace = {I.stub.run 0} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact h ⟨t, ht⟩
      · rintro _ rfl
        exact ⟨0, unitInterval.zero_mem, rfl⟩
    have h2 : ∀ x ≤ I.time, pt (e.η x) = I.stub.run 0 := by
      intro x hx
      have h3 : pt (e.η x) ∈ I.stub.trace := by
        rw [hse, Lib.N23_1.prefix_trace_eq hgen]
        exact ⟨_, mem_insert_of_mem _ ⟨x, hx, rfl⟩, rfl⟩
      rw [h1] at h3
      exact h3
    refine Lib.N24_5Ray.not_const_eta hgen (show I.time - 1 < I.time by linarith) fun x hx => ?_
    exact pt_inj ((h2 x hx.2).trans (h2 (I.time-1) (by linarith)).symm)
  set H : ℝ → Sph := Lib.N1_1J.joinF I.stub G with hH
  have hHc : Continuous H := Lib.N1_1J.continuous_joinF hfinG
  have hHleft : ∀ t : ℝ, t ≤ 1/2 → H t = I.stub.run (2*t) := fun t ht => by
    simp only [hH, Lib.N1_1J.joinF, if_pos ht]
  have hHright : ∀ t : ℝ, 1/2 ≤ t → H t = G.run (2*t-1) := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · simp only [hH, Lib.N1_1J.joinF, if_neg (not_le.2 h)]
    · rw [hHleft t h.ge, ← h]
      have h1 : (2 : ℝ)*(1/2) = 1 := by norm_num
      have h2 : (2 : ℝ)*(1/2) - 1 = 0 := by norm_num
      rw [h2, h1]; exact hfinG
  have hHne : ∃ u : 𝕀, H u ≠ H 0 := by
    by_contra h
    push_neg at h
    apply hstubne
    intro t
    have h1 := h ⟨(t : ℝ)/2, by linarith [t.2.1], by linarith [t.2.2]⟩
    simp only at h1
    rw [hHleft _ (by linarith [t.2.2]), hHleft 0 (by norm_num), mul_zero, mul_div_cancel₀ _ two_ne_zero] at h1
    exact h1
  have hHL : 0 < Curve.clock (Lib.N5_2.rawOf H) 1 := pos_clock hHc.continuousOn hHne
  set ΦJ := Phi (Lib.N5_2.rawOf H) with hΦJ
  have hJrun : ∀ u : 𝕀, J.stub.run (ΦJ u) = H u := fun u => by
    rw [hJstub, Lib.N1_1J.join_eq]
    exact Lib.N5_2.run_Phi hHc.continuousOn hHL u
  have hHR : ∀ u : 𝕀, Lib.N5_2.rawOf H u = H u := Lib.N1_2.ofFun_spec hHc.continuousOn
  have ΦJ_inj : Function.Injective ΦJ := joined_clock_inj hHc hHL hHleft hHright hstubne fun hGc => by
    obtain ⟨u, hu⟩ := hgne
    apply hu
    have h0 : g ((0 : 𝕀) : ℝ) = G.run 0 := by
      rw [← hGrun 0]; exact hGc _
    rw [← hGrun u, hGc]
    exact h0.symm
  -- the two sides
  set pg : ℝ → ℝ := fun u => (Φg (projIcc 0 1 zero_le_one u) : ℝ) with hpg
  have hpgc : Continuous pg := continuous_subtype_val.comp ((Phi_continuous _).comp continuous_projIcc)
  have hpg0 : pg 0 = 0 := by
    have : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
    simp only [hpg, this, hΦg, Phi_zero _ hgL]; rfl
  have hpg1 : pg 1 = 1 := by
    have : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
    simp only [hpg, this, hΦg, Phi_one _ hgL]; rfl
  have side := side_core I hc'cont hc'inj hpgc (fun x y hxy => Phi_mono _ (monotone_projIcc zero_le_one hxy)) hpg0 hpg1 (fun u => (Φg _).2) hHleft fun u hu => by
    have h3 : pg u ∈ Icc (0 : ℝ) 1 := (Φg _).2
    rw [hHright _ (by linarith [h3.1]), show 2*((1 + pg u)/2) - 1 = pg u by ring,
      show pg u = (Φg ⟨u, hu⟩ : ℝ) by simp only [hpg, projIcc_of_mem zero_le_one hu], hGrun]
  -- the old mark
  obtain ⟨mI1, mI2, ⟨m1c, m1a, m1d, m1v⟩, ⟨m2c, m2m, m2d, m2v⟩, mne⟩ := hS
  have e1 : uIcc I.force I.driver = Icc I.driver I.force := uIcc_of_ge hsep1.le
  have e2 : uIcc I.force (I.driver+fullTurn) = Icc I.force (I.driver+fullTurn) := uIcc_of_le hsep2.le
  obtain ⟨Z1, a1, -, Z1le, Z1gt, Z1c, Z1i, a1c, a1m, a12, a1v⟩ :=
    side I.driver 0 mI1 hsep1.ne (by simp) (by rw [add_zero, hc'0]) (fun z => by rw [add_zero])
      (fun t ht ht0 hre him => by
        rw [Complex.zero_im, add_zero, e1] at him
        exact window t ht ht0 hre ⟨by linarith [him.1], him.2⟩)
      (e1 ▸ m1c) m1d (e1 ▸ m1v) (fun τ hτ τ' hτ' hle => by
        have hmem : ∀ x ∈ 𝕀, I.force + x*(I.driver - I.force) ∈ Icc I.driver I.force := by
          intro x hx
          have h1 := mul_nonneg hx.1 (sub_nonneg.2 hsep1.le)
          have h2 := mul_le_of_le_one_left (sub_nonneg.2 hsep1.le) hx.2
          exact ⟨by nlinarith, by nlinarith⟩
        exact m1a (hmem τ' hτ') (hmem τ hτ) (by nlinarith))
  obtain ⟨Z2, a2, -, Z2le, Z2gt, Z2c, Z2i, a2c, a2m, a22, a2v⟩ :=
    side (I.driver+fullTurn) (fullTurn*Complex.I) mI2 hsep2.ne' (by simp)
      (by rw [hc'0]; push_cast; ring) (logPoint_period I)
      (fun t ht ht0 hre him => by
        rw [show (fullTurn*Complex.I : ℂ).im = fullTurn by simp, e2] at him
        exact window t ht ht0 hre ⟨by linarith [him.1], by linarith [him.2]⟩)
      (e2 ▸ m2c) m2d (e2 ▸ m2v) (fun τ hτ τ' hτ' hle => by
        have hmem : ∀ x ∈ 𝕀, I.force + x*(I.driver+fullTurn - I.force) ∈ Icc I.force (I.driver+fullTurn) := by
          intro x hx
          have h1 := mul_nonneg hx.1 (sub_nonneg.2 hsep2.le)
          have h2 := mul_le_of_le_one_left (sub_nonneg.2 hsep2.le) hx.2
          exact ⟨by nlinarith, by nlinarith⟩
        exact m2m (hmem τ hτ) (hmem τ' hτ') (by nlinarith))
  -- the finish of the continued part
  have hfinish : value (A1.part 0 T).finish = c' 1 := by
    rw [hC, finish_of hFcont]
  -- the boundary values
  set E : ℝ → ℂ := fun y => extendFrom J.openStrip Φ ((y : ℂ)*Complex.I) with hE
  have hclJ : ∀ y : ℝ, (y : ℂ)*Complex.I ∈ closure J.openStrip := by
    intro y
    have h1 : closure J.openStrip = {w : ℂ | w.re ∈ Icc 0 J.modulus} := closure_strip _ hm'
    rw [h1]
    exact ⟨by simp, by simpa using hm'.le⟩
  have hne : ∀ y : ℝ, (𝓝[J.openStrip] ((y : ℂ)*Complex.I)).NeBot := fun y =>
    mem_closure_iff_nhdsWithin_neBot.1 (hclJ y)
  have hlim : ∀ y ∈ Icc J.driver (J.driver+fullTurn), ∃ z, Tendsto Φ (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 z) := by
    intro y hy
    rcases le_total y J.force with h | h
    · obtain ⟨z, -, hz⟩ := hfirst y ⟨hy.1, h⟩
      exact ⟨z, hz⟩
    · obtain ⟨z, -, hz⟩ := hsecond y ⟨h, hy.2⟩
      exact ⟨z, hz⟩
  have hEeq : ∀ y z, Tendsto Φ (𝓝[J.openStrip] ((y : ℝ)*Complex.I)) (𝓝 z) → E y = z := fun y z h =>
    extendFrom_eq (hclJ y) h
  have hEt : ∀ y ∈ Icc J.driver (J.driver+fullTurn), Tendsto Φ (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (E y)) := by
    intro y hy
    obtain ⟨z, hz⟩ := hlim y hy
    rwa [hEeq y z hz]
  have hEc : ContinuousOn E (Icc J.driver (J.driver+fullTurn)) := by
    have h1 : ContinuousOn (extendFrom J.openStrip Φ)
        ((fun y : ℝ => (y : ℂ)*Complex.I) '' Icc J.driver (J.driver+fullTurn)) :=
      continuousOn_extendFrom (by rintro _ ⟨y, -, rfl⟩; exact hclJ y)
        (by rintro _ ⟨y, hy, rfl⟩; exact hlim y hy)
    exact h1.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) (mapsTo_image _ _)
  -- the traces of the two pieces
  have hCtrace : (A1.part 0 T).trace = F '' 𝕀 := by
    rw [hC]; exact Lib.N30_2Trace.trace_ofFun hFcont
  have hline := line_join_trace
  have hmulI : Continuous (atInfinity fun z : ℂ => z*Complex.I) :=
    (Homeomorph.onePointCongr (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero)).continuous
  have hmc : Continuous fun z : ℂ => z*Complex.I := continuous_id.mul continuous_const
  have hdeckc : Continuous (atInfinity (deck 1)) :=
    (Homeomorph.onePointCongr (Homeomorph.addRight (fullTurn*((1 : ℤ) : ℂ)*Complex.I))).continuous
  have hlfin : ∀ x y : ℝ, ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = pt ((y : ℂ)*Complex.I) := by
    intro x y
    have hr : Continuous fun t : ℝ => realPt (x + t*(y-x)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))
    have h1 : Continuous (atInfinity (fun z : ℂ => z*Complex.I) ∘ (linePiece x y).run) :=
      hmulI.comp (Lib.N17_2Window.continuous_run _)
    show (Curve.ofFun _).finish = _
    rw [finish_of h1.continuousOn]
    show atInfinity (fun z => z*Complex.I) (linePiece x y).finish = _
    unfold linePiece
    rw [finish_of hr.continuousOn]
    have h2 : x + 1*(y-x) = y := by ring
    rw [h2]; rfl
  have hA0 : (A1.part 0 T).start = pt ((I.driver : ℂ)*Complex.I) := by
    rw [hC, start_ofFun hFcont]
    show A1.run (T*0) = _
    rw [mul_zero]; exact hstart'
  have hshift : (AnnularCut.liftShift (A1.part 0 T) 1).start = pt (((I.driver+fullTurn : ℝ) : ℂ)*Complex.I) ∧
      (AnnularCut.liftShift (A1.part 0 T) 1).trace = atInfinity (deck 1) '' (A1.part 0 T).trace := by
    refine ⟨?_, Lib.N30_2Trace.trace_map _ hdeckc⟩
    have h1 : Continuous (atInfinity (deck 1) ∘ (A1.part 0 T).run) :=
      hdeckc.comp (Lib.N17_2Window.continuous_run _)
    show (Curve.ofFun _).start = _
    rw [start_ofFun h1.continuousOn]
    show atInfinity (deck 1) (A1.part 0 T).start = _
    rw [hA0]
    refine congrArg pt ?_
    unfold deck
    push_cast
    ring
  have img1 : ∀ y ∈ Icc J.driver J.force, ∃ τ ∈ Icc (0 : ℝ) 2, (Z1 τ).1 = E y := by
    intro y hy
    obtain ⟨z, hz, hzt⟩ := hfirst y hy
    rw [hEeq y z hzt]
    have hz' : pt z ∈ (((linePiece I.force I.driver).map (atInfinity fun z => z*Complex.I)).join
        (A1.part 0 T)).trace := hz
    rcases hline _ _ (fun z : ℂ => z*Complex.I) hmc hmulI _ (by rw [hlfin, hA0]) z hz' with
      ⟨t, ht, h⟩ | h
    · refine ⟨t, ⟨ht.1, ht.2.trans one_le_two⟩, ?_⟩
      rw [(Z1le t ht.2).1]
      exact (pt_inj (h.trans rfl)).symm
    · rw [hCtrace] at h
      obtain ⟨u, hu, h⟩ := h
      have hz2 : z = c' u := by
        refine pt_inj ?_
        rw [← h]
        exact (hptc _ (hTu u hu)).symm
      rcases hu.1.lt_or_eq with h0 | h0
      · refine ⟨u+1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        rw [(Z1gt (u+1) (by linarith)).1, add_zero, add_sub_cancel_right, hz2]
      · refine ⟨1, ⟨zero_le_one, one_le_two⟩, ?_⟩
        rw [(Z1le 1 le_rfl).1, hz2, ← h0, hc'0]
        congr 2
        ring
  have img2 : ∀ y ∈ Icc J.force (J.driver+fullTurn), ∃ τ ∈ Icc (0 : ℝ) 2, (Z2 τ).1 = E y := by
    intro y hy
    obtain ⟨z, hz, hzt⟩ := hsecond y hy
    rw [hEeq y z hzt]
    have hz' : pt z ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity fun z => z*Complex.I)).join
        (AnnularCut.liftShift (A1.part 0 T) 1)).trace := hz
    rcases hline _ _ (fun z : ℂ => z*Complex.I) hmc hmulI _ (by rw [hlfin, hshift.1]) z hz' with
      ⟨t, ht, h⟩ | h
    · refine ⟨t, ⟨ht.1, ht.2.trans one_le_two⟩, ?_⟩
      rw [(Z2le t ht.2).1]
      exact (pt_inj (h.trans rfl)).symm
    · rw [hshift.2, hCtrace] at h
      obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := h
      have hz2 : z = c' u + fullTurn*Complex.I := by
        refine pt_inj ?_
        rw [← h]
        show atInfinity (deck 1) (A1.run (T*u)) = _
        rw [← hptc _ (hTu u hu)]
        refine congrArg pt ?_
        unfold deck
        push_cast
        ring
      rcases hu.1.lt_or_eq with h0 | h0
      · refine ⟨u+1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        rw [(Z2gt (u+1) (by linarith)).1, add_sub_cancel_right, hz2]
      · refine ⟨1, ⟨zero_le_one, one_le_two⟩, ?_⟩
        rw [(Z2le 1 le_rfl).1, hz2, ← h0, hc'0, one_mul]
        push_cast
        ring
  set p1 : ℝ → ℝ := fun y => Function.invFunOn (fun τ => (Z1 τ).1) (Icc 0 2) (E y) with hp1
  set p2 : ℝ → ℝ := fun y => Function.invFunOn (fun τ => (Z2 τ).1) (Icc 0 2) (E y) with hp2
  have p1s : ∀ y ∈ Icc J.driver J.force, p1 y ∈ Icc (0 : ℝ) 2 ∧ (Z1 (p1 y)).1 = E y := fun y hy =>
    ⟨Function.invFunOn_mem (img1 y hy), Function.invFunOn_eq (f := fun τ => (Z1 τ).1) (img1 y hy)⟩
  have p2s : ∀ y ∈ Icc J.force (J.driver+fullTurn), p2 y ∈ Icc (0 : ℝ) 2 ∧ (Z2 (p2 y)).1 = E y := fun y hy =>
    ⟨Function.invFunOn_mem (img2 y hy), Function.invFunOn_eq (f := fun τ => (Z2 τ).1) (img2 y hy)⟩
  have sub1 : Icc J.driver J.force ⊆ Icc J.driver (J.driver+fullTurn) := Icc_subset_Icc_right hfd2
  have sub2 : Icc J.force (J.driver+fullTurn) ⊆ Icc J.driver (J.driver+fullTurn) := Icc_subset_Icc_left hfd1
  have p1c : ContinuousOn p1 (Icc J.driver J.force) :=
    contOn_of_inj isCompact_Icc Z1c Z1i (fun y hy => (p1s y hy).1)
      ((hEc.mono sub1).congr fun y hy => (p1s y hy).2)
  have p2c : ContinuousOn p2 (Icc J.force (J.driver+fullTurn)) :=
    contOn_of_inj isCompact_Icc Z2c Z2i (fun y hy => (p2s y hy).1)
      ((hEc.mono sub2).congr fun y hy => (p2s y hy).2)
  have p1i : InjOn p1 (Icc J.driver J.force) := by
    intro y hy y' hy' h
    have hEq : E y = E y' := by rw [← (p1s y hy).2, ← (p1s y' hy').2, h]
    exact honce _ _ (Or.inl ⟨rfl, rfl⟩) y hy y' hy' (E y) (hEt y (sub1 hy)) (hEq ▸ hEt y' (sub1 hy'))
  have p2i : InjOn p2 (Icc J.force (J.driver+fullTurn)) := by
    intro y hy y' hy' h
    have hEq : E y = E y' := by rw [← (p2s y hy).2, ← (p2s y' hy').2, h]
    exact honce _ _ (Or.inr ⟨rfl, rfl⟩) y hy y' hy' (E y) (hEt y (sub2 hy)) (hEq ▸ hEt y' (sub2 hy'))
  have two : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨zero_le_two, le_rfl⟩
  have Z12 : (Z1 2).1 = c' 1 := by
    rw [(Z1gt 2 one_lt_two).1, add_zero]; norm_num
  have Z22 : (Z2 2).1 = c' 1 + fullTurn*Complex.I := by
    rw [(Z2gt 2 one_lt_two).1]; norm_num
  have hmemd : J.driver ∈ Icc J.driver J.force := ⟨le_rfl, hfd1⟩
  have hmemd' : J.driver + fullTurn ∈ Icc J.force (J.driver+fullTurn) := ⟨hfd2, le_rfl⟩
  have hEd : E J.driver = c' 1 := by
    rw [← hfinish]
    exact hEeq _ _ htipΦ
  have p1d : p1 J.driver = 2 :=
    Z1i (p1s _ hmemd).1 two (((p1s _ hmemd).2.trans hEd).trans Z12.symm)
  have hEd' : E (J.driver+fullTurn) = c' 1 + fullTurn*Complex.I := by
    refine hEeq _ _ ?_
    have hmap : Tendsto (fun w : ℂ => w - fullTurn*Complex.I)
        (𝓝[J.openStrip] (((J.driver+fullTurn : ℝ) : ℂ)*Complex.I))
        (𝓝[J.openStrip] ((J.driver : ℂ)*Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : ((J.driver+fullTurn : ℝ) : ℂ)*Complex.I - fullTurn*Complex.I = (J.driver : ℂ)*Complex.I := by
          push_cast; ring
        rw [← h1]
        exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        show (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus
        have e : (w - fullTurn*Complex.I).re = w.re := by simp
        rw [e]; exact hw
    have h1 := (htipΦ.comp hmap).add_const (fullTurn*Complex.I)
    rw [hfinish] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - fullTurn*Complex.I ∈ J.openStrip := by
      show (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus
      have e : (w - fullTurn*Complex.I).re = w.re := by simp
      rw [e]; exact hw
    have h2 := hturn _ hw'
    rw [sub_add_cancel] at h2
    exact h2.symm
  have p2d : p2 (J.driver+fullTurn) = 2 :=
    Z2i (p2s _ hmemd').1 two (((p2s _ hmemd').2.trans hEd').trans Z22.symm)
  have p1a : AntitoneOn p1 (Icc J.driver J.force) := by
    refine (ContinuousOn.strictAntiOn_of_injOn_Icc hfd1 ?_ p1c p1i).antitoneOn
    rw [p1d]; exact (p1s _ ⟨hfd1, le_rfl⟩).1.2
  have p2m : MonotoneOn p2 (Icc J.force (J.driver+fullTurn)) := by
    refine (ContinuousOn.strictMonoOn_of_injOn_Icc hfd2 ?_ p2c p2i).monotoneOn
    rw [p2d]; exact (p2s _ ⟨le_rfl, hfd2⟩).1.2
  -- the edge of the grown cut
  have hedge : ∀ y ∈ Icc J.driver (J.driver+fullTurn), J.logPoint (y*Complex.I) = I.logPoint (E y) := by
    intro y hy
    have := hne y
    have hL' := logPoint_cont J hm' hExt'
    have hy0 : (y : ℂ)*Complex.I ∈ {w : ℂ | w.re ∈ Icc 0 J.modulus} := ⟨by simp, by simpa using hm'.le⟩
    have t1 : Tendsto J.logPoint (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (J.logPoint ((y : ℂ)*Complex.I))) :=
      (hL' _ hy0).mono_left (nhdsWithin_mono _ fun w hw => Ioo_subset_Icc_self hw)
    have hEy : E y ∈ {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
      rw [← closure_strip _ hm]
      refine mem_closure_of_tendsto (hEt y hy) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hmapΦ w hw).1
    have t2 : Tendsto (I.logPoint ∘ Φ) (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (I.logPoint (E y))) := by
      refine (hLcont _ hEy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hEt y hy, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with w hw using Ioo_subset_Icc_self (hmapΦ w hw).1
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw using (hmapΦ w hw).2
  -- the new mark
  set q : ℝ → ℝ := fun x => (ΦJ (projIcc 0 1 zero_le_one x) : ℝ) with hq
  have hqc : Continuous q := continuous_subtype_val.comp ((Phi_continuous _).comp continuous_projIcc)
  have hqm : Monotone q := fun x y hxy => Phi_mono _ (monotone_projIcc zero_le_one hxy)
  have hq01 : ∀ x, q x ∈ Icc (0 : ℝ) 1 := fun x => (ΦJ _).2
  have hq1 : q 1 = 1 := by
    have : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
    simp only [hq, this, hΦJ, Phi_one _ hHL]; rfl
  have hq0 : q 0 = 0 := by
    have : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
    simp only [hq, this, hΦJ, Phi_zero _ hHL]; rfl
  have hqrun : ∀ x ∈ 𝕀, J.stub.run (q x) = H x := by
    intro x hx
    have : q x = (ΦJ ⟨x, hx⟩ : ℝ) := by simp only [hq, projIcc_of_mem zero_le_one hx]
    rw [this]; exact hJrun _
  have hqinj : ∀ x ∈ 𝕀, ∀ x' ∈ 𝕀, q x = q x' → x = x' := by
    intro x hx x' hx' h
    have h1 : ΦJ ⟨x, hx⟩ = ΦJ ⟨x', hx'⟩ := by
      refine Subtype.ext ?_
      simpa only [hq, projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hx'] using h
    exact congrArg Subtype.val (ΦJ_inj h1)
  refine ⟨fun y => q (a1 (p1 y)).2, fun y => q (a2 (p2 y)).2, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hqc.comp_continuousOn (a1c.comp p1c fun y hy => (p1s y hy).1)
  · intro y hy y' hy' h
    exact hqm (a1m (p1s y' hy').1 (p1s y hy).1 (p1a hy hy' h))
  · show q (a1 (p1 J.driver)).2 = 1
    rw [p1d, a12, hq1]
  · intro y hy
    refine ⟨hq01 _, ?_⟩
    have h1 := a1v _ (p1s y hy).1
    rw [hqrun _ h1.1, ← h1.2, (p1s y hy).2]
    exact hedge y (sub1 hy)
  · exact hqc.comp_continuousOn (a2c.comp p2c fun y hy => (p2s y hy).1)
  · intro y hy y' hy' h
    exact hqm (a2m (p2s y hy).1 (p2s y' hy').1 (p2m hy hy' h))
  · show q (a2 (p2 (J.driver+fullTurn))).2 = 1
    rw [p2d, a22, hq1]
  · intro y hy
    refine ⟨hq01 _, ?_⟩
    have h1 := a2v _ (p2s y hy).1
    rw [hqrun _ h1.1, ← h1.2, (p2s y hy).2]
    exact hedge y (sub2 hy)
  · show q (a1 (p1 J.force)).2 ≠ q (a2 (p2 J.force)).2 ∨
      (q (a1 (p1 J.force)).2 = 0 ∧ q (a2 (p2 J.force)).2 = 0)
    by_cases heq : q (a1 (p1 J.force)).2 = q (a2 (p2 J.force)).2
    swap
    · exact Or.inl heq
    refine Or.inr ?_
    have hf1 : J.force ∈ Icc J.driver J.force := ⟨hfd1, le_rfl⟩
    have hf2 : J.force ∈ Icc J.force (J.driver+fullTurn) := ⟨le_rfl, hfd2⟩
    obtain ⟨t1m, t1Z⟩ := p1s _ hf1
    obtain ⟨t2m, t2Z⟩ := p2s _ hf2
    have ZZ : (Z1 (p1 J.force)).1 = (Z2 (p2 J.force)).1 := t1Z.trans t2Z.symm
    have aa : (a1 (p1 J.force)).2 = (a2 (p2 J.force)).2 := hqinj _ (a1v _ t1m).1 _ (a2v _ t2m).1 heq
    have key : (a1 (p1 J.force)).2 = 0 := mark_key hsep1 hsep2 h2π (fun y hy => (m1v y hy).1) (fun y hy => (m2v y hy).1) mne
      (fun u hu h0 => by
        have := Φg_pos ⟨u, hu⟩ h0
        simpa only [hpg, projIcc_of_mem zero_le_one hu] using this)
      (fun u hu v hv h he hl => fullTurnBase u hu v hv h (Φg_const ⟨u, hu⟩ ⟨v, hv⟩ h (Subtype.ext (by
        simpa only [hpg, projIcc_of_mem zero_le_one hu, projIcc_of_mem zero_le_one hv] using he))) hl)
      Z1le Z1gt Z2le Z2gt t1m t2m ZZ aa
    have k2 : (a2 (p2 J.force)).2 = 0 := aa ▸ key
    exact ⟨by rw [key, hq0], by rw [k2, hq0]⟩


end IGBlueprint.GrownStub

end
