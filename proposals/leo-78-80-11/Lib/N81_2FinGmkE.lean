import IGBlueprint.Lib.N81_2FinGmkB
import IGBlueprint.Lib.N81_2FinGmkC

/-!
# `OneTurn`: one turn of the grown annulus is one turn of the old one

The grown cut's own map, read in the ring of the old cut, is a ring map of `disc \ hull` (`QGrown.piece_region` gives the
region, the author `piece_ring`, `piece_lift` and `piece_map` give a lift with `Φ₀ (w + 2πi) = Φ₀ w + 2πi` and
`I.logPoint ∘ Φ₀ = J.logPoint`). Any other reading `Φ` differs from `Φ₀` by a constant multiple of `2πi`.
Taken over from the other group (`OP81_2_GrownMark`, 81.2), texts and names unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.GrownStub

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N4_3Rep IGBlueprint.QGrown
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

local notation "𝕀" => unitInterval

/-- A point of the closed ring of a marked cut that is not on the outer circle is read inside the outer region. -/
lemma read_inside (C : AnnularCut) (hC : C.marked) : ∀ y ∈ cAnn (q C), ‖y‖ < 1 → C.map (pt y) ∈ C.outer.region := by
  intro y hy hy1
  rcases hy.1.lt_or_eq with h | h
  · exact ((map_facts C hC).2.1 (show y ∈ Ann (q C) 1 from ⟨h, hy1⟩)).1
  · have h1 := piece_edge C hC y h.symm
    have h2 : C.stub.trace ⊆ C.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
    exact hC.2.1 (h2 h1)

lemma isClosed_cAnn (r : ℝ) : IsClosed (cAnn r) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma isCompact_cAnn (r : ℝ) : IsCompact (cAnn r) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_cAnn r)
    fun _ hx => mem_closedBall_zero_iff.2 hx.2

/-- The ring map of the grown cut, read in the ring of the old cut. -/
lemma ring_of_region (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (K : Set ℂ)
    (hqK : closedBall 0 (q I) ⊆ K) (hr : J.region = I.map '' (pt '' (ball 0 1 \ K))) :
    ∃ f : ℂ → ℂ, RingMap K J.modulus f := by
  have hm' : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  obtain ⟨hNc, hNm, hNi, hNd⟩ := map_facts J hJ
  set M : ℂ → Sph := fun z => I.map (pt z) with hM
  set N : ℂ → Sph := fun z => J.map (pt z) with hN
  have hfinM : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hfinN : ∀ y ∈ Ann (q J) 1, N y ≠ pole := fun y hy h => pole_notin_region J hJ (h ▸ (hNm hy).1)
  set G : ℂ → ℂ := fun z => value (M z) with hG
  have hGinj : InjOn G (Ann (q I) 1) := fun x hx y hy h => hFi hx hy (by
    show M x = M y
    rw [← pt_value (hfinM x hx), ← pt_value (hfinM y hy)]; exact congrArg pt h)
  have hKA : ∀ x ∈ ball (0 : ℂ) 1 \ K, x ∈ Ann (q I) 1 := by
    intro x hx
    refine ⟨?_, mem_ball_zero_iff.1 hx.1⟩
    by_contra h
    exact hx.2 (hqK (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  set f : ℂ → ℂ := fun z => Function.invFunOn G (Ann (q I) 1) (value (N z)) with hf
  have hf1 : ∀ z ∈ Ann (q J) 1, f z ∈ ball (0 : ℂ) 1 \ K ∧ M (f z) = N z := by
    intro z hz
    have h : N z ∈ J.region := hNm hz
    rw [hr] at h
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h
    have h1 : f z = x := by
      show Function.invFunOn G (Ann (q I) 1) (value (N z)) = x
      rw [show value (N z) = G x from (congrArg value e).symm]
      exact hGinj.leftInvOn_invFunOn (hKA x hx)
    rw [h1]
    exact ⟨hx, e⟩
  have hbij : BijOn f (Ann (q J) 1) (ball 0 1 \ K) := by
    refine ⟨fun z hz => (hf1 z hz).1, fun a ha b hb e => hNi ha hb ?_, fun x hx => ?_⟩
    · show N a = N b
      rw [← (hf1 a ha).2, ← (hf1 b hb).2, e]
    · have h : M x ∈ J.region := by
        rw [hr]
        exact ⟨pt x, mem_image_of_mem _ hx, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hJ.2.2.2.2.1.1.2.2.1.surjOn h
      refine ⟨z, hz, ?_⟩
      show Function.invFunOn G (Ann (q I) 1) (value (J.map (pt z))) = x
      rw [e]
      exact hGinj.leftInvOn_invFunOn (hKA x hx)
  have hdiff : DifferentiableOn ℂ f (Ann (q J) 1) := by
    have hGb : BijOn G (Ann (q I) 1) (G '' Ann (q I) 1) := hGinj.bijOn_image
    have hk := differentiableOn_inv (isOpen_ann (q I) 1) hFd hGb
    refine hk.comp hNd fun z hz => ?_
    refine ⟨f z, hKA _ (hf1 z hz).1, ?_⟩
    show value (M (f z)) = value (N z)
    rw [(hf1 z hz).2]
  have hout : ∀ ε > (0 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ Ann (q J) 1, ρ < ‖z‖ → 1 - ε < ‖f z‖ := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have h := fun n : ℕ => hcon (1 - 1 / ((n : ℝ) + 2)) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith)
    choose z hz hzn hzf using h
    have hc : IsCompact (cAnn (q J) ×ˢ (cAnn (q I) ∩ closedBall 0 (1 - ε))) :=
      (isCompact_cAnn _).prod ((isCompact_cAnn _).inter_right isClosed_closedBall)
    have hmem : ∀ n, (z n, f (z n)) ∈ cAnn (q J) ×ˢ (cAnn (q I) ∩ closedBall 0 (1 - ε)) := by
      intro n
      have h1 := hKA _ (hf1 _ (hz n)).1
      exact ⟨⟨(hz n).1.le, (hz n).2.le⟩, ⟨h1.1.le, h1.2.le⟩, mem_closedBall_zero_iff.2 (hzf n)⟩
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hbε⟩, φ, hφ, hlim⟩ := hc.tendsto_subseq hmem
    have h1 : Tendsto (fun n => z (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
    have h2 : Tendsto (fun n => f (z (φ n))) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
    have ha1 : ‖a‖ = 1 := by
      refine le_antisymm ha.2 ?_
      have h3 : Tendsto (fun n : ℕ => 1 - 1 / ((φ n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      rw [sub_zero] at h3
      exact le_of_tendsto_of_tendsto' h3 h1.norm fun n => (hzn (φ n)).le
    have h4 : Tendsto (fun n => N (z (φ n))) atTop (𝓝 (N a)) :=
      (hNc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h1, Eventually.of_forall fun n => (hmem (φ n)).1⟩)
    have h5 : Tendsto (fun n => M (f (z (φ n)))) atTop (𝓝 (M b)) :=
      (hFc b hb).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h2, Eventually.of_forall fun n => (hmem (φ n)).2.1⟩)
    have h6 : M b = N a := tendsto_nhds_unique h5
      (h4.congr fun n => ((hf1 _ (hz (φ n))).2).symm)
    have hb1 : ‖b‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hbε) (by linarith)
    have h7 := read_inside I hI b hb hb1
    have h8 := outer_out J hJ a ha1
    rw [ho] at h8
    have h9 : N a ∈ I.outer.region := by
      rw [← h6]; exact h7
    exact h8 h9
  have hback : ∀ ρ < (1 : ℝ), ∃ r < (1 : ℝ), ∀ z ∈ Ann (q J) 1, r < ‖f z‖ → ρ < ‖z‖ := by
    intro ρ hρ
    by_contra hcon
    push Not at hcon
    have h := fun n : ℕ => hcon (1 - 1 / ((n : ℝ) + 2)) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith)
    choose z hz hzf hzn using h
    have hc : IsCompact ((cAnn (q J) ∩ closedBall 0 ρ) ×ˢ cAnn (q I)) :=
      ((isCompact_cAnn _).inter_right isClosed_closedBall).prod (isCompact_cAnn _)
    have hmem : ∀ n, (z n, f (z n)) ∈ (cAnn (q J) ∩ closedBall 0 ρ) ×ˢ cAnn (q I) := by
      intro n
      have h1 := hKA _ (hf1 _ (hz n)).1
      exact ⟨⟨⟨(hz n).1.le, (hz n).2.le⟩, mem_closedBall_zero_iff.2 (hzn n)⟩, h1.1.le, h1.2.le⟩
    obtain ⟨⟨a, b⟩, ⟨⟨ha, haρ⟩, hb⟩, φ, hφ, hlim⟩ := hc.tendsto_subseq hmem
    have h1 : Tendsto (fun n => z (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
    have h2 : Tendsto (fun n => f (z (φ n))) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
    have hb1 : ‖b‖ = 1 := by
      refine le_antisymm hb.2 ?_
      have h3 : Tendsto (fun n : ℕ => 1 - 1 / ((φ n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      rw [sub_zero] at h3
      exact le_of_tendsto_of_tendsto' h3 h2.norm fun n => (hzf (φ n)).le
    have h4 : Tendsto (fun n => N (z (φ n))) atTop (𝓝 (N a)) :=
      (hNc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h1, Eventually.of_forall fun n => (hmem (φ n)).1.1⟩)
    have h5 : Tendsto (fun n => M (f (z (φ n)))) atTop (𝓝 (M b)) :=
      (hFc b hb).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h2, Eventually.of_forall fun n => (hmem (φ n)).2⟩)
    have h6 : M b = N a := tendsto_nhds_unique h5
      (h4.congr fun n => ((hf1 _ (hz (φ n))).2).symm)
    have ha1 : ‖a‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 haρ) hρ
    have h7 := read_inside J hJ a ha ha1
    rw [ho] at h7
    exact outer_out I hI b hb1 (by
      show M b ∈ I.outer.region
      rw [h6]; exact h7)
  exact ⟨f, ⟨hm', hdiff, hbij, hout, hback⟩⟩

/-- The part of the first path up to time `T` is a part of a shorter part that carries `LineData`. -/
lemma line_of_step {I J : AnnularCut} {A : DirectedPair} {s T : ℝ} {Φ : ℂ → ℂ} (h : Step I J A s T Φ) :
    ∃ (B : Curve) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧ LineData I B ∧ B.part 0 r = A.1.part 0 T := by
  have hm : 0 < I.modulus := h.marked.2.2.2.1
  have hline := h.ordered.1 false
  simp only [Bool.false_eq_true, if_false] at hline
  obtain ⟨hsimple, hstart, hfinish, hclos, hfirstT, -⟩ := hline
  have hT := h.time
  have hpole := h.finite
  set A1 := A.1 with hA1
  have hAcont : Continuous A1.run := Lib.N17_2Window.continuous_run A1
  have hfin : ∀ t ∈ 𝕀, A1.run t ≠ pole := fun t ht h => hpole ⟨t, ht, h⟩
  set c : ℝ → ℂ := fun t => value (A1.run t) with hc
  have hptc : ∀ t ∈ 𝕀, pt (c t) = A1.run t := fun t ht => pt_value (hfin t ht)
  have hccont : ContinuousOn c 𝕀 := continuousOn_value.comp hAcont.continuousOn fun t ht => hfin t ht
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
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have hc1 : 0 < (c 1).re := by
    obtain ⟨z, hz, e⟩ := hfinish
    have h1 : c 1 = z := by
      show value (A1.run 1) = z
      rw [show A1.run 1 = pt z from e.symm]; rfl
    rw [h1, show z.re = I.modulus from hz]; exact hm
  have hev : ∀ᶠ t in 𝓝[𝕀] (1 : ℝ), 0 < (c t).re :=
    ((Complex.continuous_re.comp_continuousOn hccont) 1 h1I).eventually (lt_mem_nhds hc1)
  have hsub : Ioo T 1 ⊆ 𝕀 := fun t ht => ⟨(hT.1.trans ht.1).le, ht.2.le⟩
  haveI : (𝓝[Ioo T 1] (1 : ℝ)).NeBot := right_nhdsWithin_Ioo_neBot hT.2
  obtain ⟨T', hpos, hT'⟩ := ((hev.filter_mono (nhdsWithin_mono _ hsub)).and self_mem_nhdsWithin).exists
  have hT'0 : 0 < T' := hT.1.trans hT'.1
  have hT'I : T' ∈ 𝕀 := ⟨hT'0.le, hT'.2.le⟩
  have hr : T / T' ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hT.1 hT'0, (div_lt_one hT'0).2 hT'.1⟩
  refine ⟨A1.part 0 T', T / T', hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Lib.N4_5B.simple_part hsimple le_rfl hT'0 hT'.2.le
  · rw [Lib.N31_6.start_part]; exact hstart
  · rw [Lib.N31_6.finish_part]
    exact ⟨c T', ⟨hpos, lt_of_le_of_ne (hcre T' hT'I).2 (hcm T' hT'I hT'.2)⟩, hptc T' hT'I⟩
  · rw [Lib.N15_1.trace_part A1 le_rfl hT'0.le hT'.2.le]
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ 𝕀 := ⟨ht.1, ht.2.trans hT'.2.le⟩
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hT'.2
    rcases (hcre t htI).1.lt_or_eq with h0 | h0
    · exact Or.inl ⟨c t, ⟨h0, lt_of_le_of_ne (hcre t htI).2 (hcm t htI ht1)⟩, hptc t htI⟩
    · exact Or.inr ⟨c t, h0.symm, hptc t htI⟩
  · rw [Lib.N1_1.part_part A1 hT'I ⟨hr.1.le, hr.2.le⟩, mul_div_cancel₀ T hT'0.ne']

/-- A reading of the grown strip in the old one that turns once. -/
lemma turning_reading {I J : AnnularCut} {A : DirectedPair} {s T : ℝ} {Φ : ℂ → ℂ} (h : Step I J A s T Φ) :
    ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ J.openStrip ∧
      (∀ w ∈ J.openStrip, Ψ w ∈ I.openStrip ∧ I.logPoint (Ψ w) = J.logPoint w) ∧
      ∀ w ∈ J.openStrip, Ψ (w + fullTurn*Complex.I) = Ψ w + fullTurn*Complex.I := by
  have hI := h.marked
  have ho : J.outer = I.outer := h.growth.1
  have hJ : J.marked := h.growth.2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs : 0 < J.modulus := hJ.2.2.2.1
  have hq1 : q I < 1 := by rw [QGrown.q, Real.exp_lt_one_iff]; linarith
  obtain ⟨B, r, hr, hB, hpart⟩ := line_of_step h
  have hstub : J.stub = stubAfter I (B.part 0 r) := by rw [stubAfter, hpart]; exact h.stub
  obtain ⟨-, -, hreg⟩ := piece_region I J B r hI hB hr ho hstub
  have hH := hull_at I B r hI hB hr
  have hqK : closedBall 0 (q I) ⊆ hullAt I B r := fun x hx =>
    ⟨closedBall_subset_ball hq1 hx, fun h => h.1.2 (Or.inl hx)⟩
  obtain ⟨f, hf⟩ := ring_of_region I J hI hJ ho _ hqK hreg
  obtain ⟨g, hg⟩ := piece_ring I B r J.modulus f hI hB hr hf
  obtain ⟨Ψ, hΨ⟩ := piece_lift I (hullAt I B r) J.modulus g hm hs hqK hg
  obtain ⟨-, hmap, -⟩ := piece_map I J (hullAt I B r) g hI ho hs hqK hH.compact hH.sub hg hreg
  have hsub : J.openStrip ⊆ cStrip J.modulus := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  refine ⟨Ψ, hΨ.cont.mono hsub, fun w hw => ⟨hΨ.strip w hw, ?_⟩, fun w hw => hΨ.turn w (hsub hw)⟩
  have h1 : Complex.exp (w - (J.modulus : ℂ)) ∈ cAnn (Real.exp (-J.modulus)) := by
    have h2 : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h2]; exact Real.exp_le_exp.2 (by linarith [hw.1])
    · rw [h2, Real.exp_le_one_iff]; linarith [hw.2]
  show I.map (pt (Complex.exp (Ψ w - (I.modulus : ℂ)))) = J.map (pt (Complex.exp (w - (J.modulus : ℂ))))
  rw [hΨ.eq w (hsub hw), hmap _ h1]

lemma convex_openStrip (C : AnnularCut) : Convex ℝ C.openStrip :=
  (convex_Ioo (0 : ℝ) C.modulus).linear_preimage Complex.reLm

lemma exp_mem_ann (C : AnnularCut) (hm : 0 < C.modulus) {w : ℂ} (hw : w ∈ C.openStrip) :
    Complex.exp (w - (C.modulus : ℂ)) ∈ Ann (q C) 1 := by
  have h : ‖Complex.exp (w - (C.modulus : ℂ))‖ = Real.exp (w.re - C.modulus) := by
    rw [Complex.norm_exp]; simp
  refine ⟨?_, ?_⟩
  · rw [h, QGrown.q]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
  · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]

theorem oneTurn : OneTurn := by
  intro I J A s T Φ h w hw
  have hm : 0 < I.modulus := h.marked.2.2.2.1
  obtain ⟨Ψ, hΨc, hΨ, hΨt⟩ := turning_reading h
  obtain ⟨hΦc, hΦ, -⟩ := h.lifts
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hinj := (map_facts I h.marked).2.2.1
  have hk : ∀ v ∈ J.openStrip, ∃ n : ℤ, Φ v - Ψ v = n * (2 * π * Complex.I) := by
    intro v hv
    have h1 := exp_mem_ann I hm (hΦ v hv).1
    have h2 := exp_mem_ann I hm (hΨ v hv).1
    have e := hinj h1 h2 (by
      show I.logPoint (Φ v) = I.logPoint (Ψ v)
      rw [(hΦ v hv).2, (hΨ v hv).2])
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    exact ⟨n, by linear_combination hn⟩
  set d : ℂ → ℝ := fun v => (Φ v - Ψ v).im / (2 * π) with hd
  have hdn : ∀ v (n : ℤ), Φ v - Ψ v = n * (2 * π * Complex.I) → d v = n := by
    intro v n e
    rw [hd]
    simp only [e]
    have : ((n : ℂ) * (2 * π * Complex.I)).im = (n : ℝ) * (2 * π) := by simp
    rw [this, mul_div_cancel_right₀ _ h2π.ne']
  have hdc : ContinuousOn d J.openStrip :=
    (Complex.continuous_im.comp_continuousOn (hΦc.sub hΨc)).div_const _
  have hper : w + fullTurn*Complex.I ∈ J.openStrip := by
    show (w + fullTurn*Complex.I).re ∈ Ioo 0 J.modulus
    have : (w + fullTurn*Complex.I).re = w.re := by simp
    rw [this]; exact hw
  have hP : IsPreconnected (d '' J.openStrip) := (convex_openStrip J).isPreconnected.image _ hdc
  have half : ∀ n1 n2 : ℤ, (n1 : ℝ) ∈ d '' J.openStrip → (n2 : ℝ) ∈ d '' J.openStrip → n1 < n2 → False := by
    intro n1 n2 h1 h2 hlt
    have h3 : (n1 : ℝ) + 1 / 2 ∈ d '' J.openStrip := by
      refine hP.Icc_subset h1 h2 ⟨by linarith, ?_⟩
      have : (n1 : ℝ) + 1 ≤ n2 := by exact_mod_cast hlt
      linarith
    obtain ⟨v, hv, e⟩ := h3
    obtain ⟨n, hn⟩ := hk v hv
    rw [hdn v n hn] at e
    have h4 : (2 : ℝ) * n = 2 * n1 + 1 := by rw [e]; ring
    have h5 : 2 * n = 2 * n1 + 1 := by exact_mod_cast h4
    omega
  obtain ⟨a, ha⟩ := hk w hw
  obtain ⟨b, hb⟩ := hk _ hper
  have hab : a = b := by
    have h1 : (a : ℝ) ∈ d '' J.openStrip := ⟨w, hw, hdn _ _ ha⟩
    have h2 : (b : ℝ) ∈ d '' J.openStrip := ⟨_, hper, hdn _ _ hb⟩
    rcases lt_trichotomy a b with h | h | h
    · exact (half a b h1 h2 h).elim
    · exact h
    · exact (half b a h2 h1 h).elim
  have h1 := hΨt w hw
  rw [← hab] at hb
  linear_combination hb - ha + h1

end IGBlueprint.GrownStub

end
