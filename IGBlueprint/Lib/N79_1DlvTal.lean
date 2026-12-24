import IGBlueprint.Lib.N79_1DlvCor
import IGBlueprint.Lib.N79_1SndEnd
import IGBlueprint.Lib.N79_1SndTailFromJ

/-!
# Node 79.1, line 2 of a grown cut: the rest of the landed line 2 of `I`, seen in `J`

`tail_in` is `Root79TailDeep.tail_at_fin` (N79_1SndEnd) with a longer conclusion, the lift stays in `Xset`; the proof is the same text. `lane_of`: by `SideStep` a point which is
read between line 1 of `I` and its translate is between line 1 of `J` and its translate. `landed_tail`: the rest of a landed line 2 is a landed curve in the closed gap.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dlv

section Lift

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail IGBlueprint.Root79XCover IGBlueprint.Root79TailDeep
open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge
open scoped NNReal ENNReal Real Classical

/-- The lift of the rest of line 2 to the closed strip of `J`, between line 1 and its translate. -/
theorem tail_in (hs : XSideFin) (hx : XCoverFin) {I J : AnnularCut} {A B G : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}
    (g : Grown I J A T Φ) (h2 : Second I A G) (hc : Closes I J Φ Φc) (hB : A.Prefix B) (ho : I.ordered (B, G))
    (hfin : LineFinite B) :
    ∃ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) ∧
      ∃ l : ℝ → ℂ, ContinuousOn l (Icc T₀ 1) ∧ l T₀ = J.force * Complex.I ∧
        ∀ t ∈ Icc T₀ 1, l t ∈ Xset I J Φ B ∧ G.run t = pt (Φc (l t)) := by
  obtain ⟨hF, T₀, hT₀, e1, rest⟩ := hx I J A B G T Φ Φc g hc h2 hB ho hfin
  refine ⟨T₀, hT₀, e1, ?_⟩
  set X := Xset I J Φ B with hX
  have inj : InjOn Φc X := Root79TailDeep.injX_fin hs g hc hB ho hfin
  set v : ℝ → ℂ := fun t => value (G.run t) with hv
  set l : ℝ → ℂ := fun t => Function.invFunOn Φc X (v t) with hl
  have at_ : ∀ t ∈ Icc T₀ 1, l t ∈ X ∧ Φc (l t) = v t ∧ G.run t = pt (Φc (l t)) := by
    intro t ht
    obtain ⟨w, hw, ew⟩ := rest t ht
    have vw : v t = Φc w := by show value (G.run t) = Φc w; rw [ew]; rfl
    have lw : l t = w := by
      show Function.invFunOn Φc X (v t) = w
      rw [vw]; exact inj.leftInvOn_invFunOn hw
    rw [lw]
    exact ⟨hw, vw.symm, ew⟩
  have l0 : l T₀ = J.force * Complex.I := by
    have vw : v T₀ = Φc (J.force * Complex.I) := by
      show value (G.run T₀) = _; rw [e1]; rfl
    show Function.invFunOn Φc X (v T₀) = _
    rw [vw]; exact inj.leftInvOn_invFunOn hF
  refine ⟨l, ?_, l0, fun t ht => ⟨(at_ t ht).1, (at_ t ht).2.2⟩⟩
  have vc : ContinuousOn v (Icc T₀ 1) := by
    intro t ht
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt : Tendsto G.run (𝓝[Icc T₀ 1] t) (𝓝 (G.run t)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run G).tendsto t).mono_left nhdsWithin_le_nhds
    have e : ∀ s ∈ Icc T₀ 1, G.run s = pt (v s) := fun s hs => by
      rw [(at_ s hs).2.2, ← (at_ s hs).2.1]
    rw [e t ht] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => e s hs)
  have Xc : IsClosed X :=
    (isClosed_Icc.preimage Complex.continuous_re).inter isClosed_closure
  obtain ⟨M, hM⟩ := hc.near
  intro t ht
  set C : Set ℂ := X ∩ {w | |w.im| ≤ |(v t).im| + 1 + M} with hC
  have Cc : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded
      (Xc.inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
      (isBounded_iff_forall_norm_le.2 ⟨J.modulus + (|(v t).im| + 1 + M), fun w hw => ?_⟩)
    have re : |w.re| ≤ J.modulus := by
      rw [abs_of_nonneg hw.1.1.1]; exact hw.1.1.2
    exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add re hw.2)
  refine Cc.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · have near : ∀ᶠ s in 𝓝[Icc T₀ 1] t, |(v s).im - (v t).im| < 1 := by
      have := (Complex.continuous_im.tendsto (v t)).comp (vc t ht)
      exact (Metric.tendsto_nhds.1 this 1 one_pos).mono fun s hs => by rwa [Real.dist_eq] at hs
    filter_upwards [near, self_mem_nhdsWithin] with s hs hsI
    refine ⟨(at_ s hsI).1, ?_⟩
    have a := hM _ (at_ s hsI).1.1
    rw [(at_ s hsI).2.1] at a
    show |(l s).im| ≤ |(v t).im| + 1 + M
    have h1 := abs_sub_abs_le_abs_sub (l s).im (v s).im
    have h2 := abs_sub_abs_le_abs_sub (v s).im (v t).im
    rw [abs_sub_comm] at a
    linarith
  · intro z hz hcl
    set H : Filter ℝ := comap l (𝓝 z) ⊓ 𝓝[Icc T₀ 1] t with hH
    have : H.NeBot := by
      have : (map l H).NeBot := by
        rw [hH, Filter.push_pull']
        exact hcl
      exact Filter.NeBot.of_map this
    have lz : Tendsto l H (𝓝 z) := tendsto_comap.mono_left inf_le_left
    have inX : ∀ᶠ s in H, s ∈ Icc T₀ 1 := (inf_le_right : H ≤ _) self_mem_nhdsWithin
    have lzX : Tendsto l H (𝓝[X] z) :=
      tendsto_nhdsWithin_iff.2 ⟨lz, inX.mono fun s hs => (at_ s hs).1⟩
    have a : Tendsto (fun s => Φc (l s)) H (𝓝 (Φc z)) :=
      ((hc.cont z hz.1.1).mono_left (nhdsWithin_mono _ fun w hw => hw.1)).comp lzX
    have b : Tendsto (fun s => Φc (l s)) H (𝓝 (v t)) :=
      ((vc t ht).mono_left (inf_le_right : H ≤ _)).congr' (inX.mono fun s hs => (at_ s hs).2.1.symm)
    exact inj hz.1 (at_ t ht).1 ((tendsto_nhds_unique a b).trans (at_ t ht).2.1.symm)

end Lift

open IGBlueprint N79_1Rul Set Filter Topology
open IGBlueprint.Root79Tail (Grown Closes Xset closedStrip Second)
open IGBlueprint.Lib.N79_1Dln (Up run_cont)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open scoped Real Classical

variable {I J : AnnularCut} {A B C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

theorem Rest.properI (R : Rest I J A B C T Φ Φc) : ProperLine (I.extendedLine B).pos := by
  obtain ⟨G, hG⟩ := R.ordI
  obtain ⟨h1, h2, h3, h4, -⟩ := hG.1 false
  exact Root79XCover.properLine_ext R.grown.markI h1 h2 h3 h4 (Root79TailDeep.lineFinite_of R.traceI)

theorem Rest.properJ (R : Rest I J A B C T Φ Φc) : ProperLine (J.extendedLine C).pos := by
  obtain ⟨G, hG⟩ := R.ordJ
  obtain ⟨h1, h2, h3, h4, -⟩ := hG.1 false
  exact Root79XCover.properLine_ext R.grown.markJ h1 h2 h3 h4 (Root79TailDeep.lineFinite_of R.traceJ)

/-- A point of the line in the open strip is a point of the curve. -/
theorem ext_strip {I : AnnularCut} {B : Curve} (h0 : (value B.start).re = 0) (h1 : (value B.finish).re = I.modulus) {t : ℝ}
    (h : (I.extendedLine B).pos t ∈ I.openStrip) : ∃ u ∈ Icc (0 : ℝ) 1, (I.extendedLine B).pos t = value (B.run u) := by
  have h' : (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + ((t - 1 : ℝ) : ℂ)) ∈ I.openStrip := h
  show ∃ u ∈ Icc (0 : ℝ) 1, (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + ((t - 1 : ℝ) : ℂ)) = value (B.run u)
  by_cases a : t < 0
  · rw [ite_eq_left a] at h'
    have h2 : 0 < (value B.start + (t : ℂ)).re := h'.1
    rw [Complex.add_re, h0, Complex.ofReal_re] at h2
    linarith
  rw [ite_eq_right a] at h' ⊢
  by_cases b : t ≤ 1
  · rw [ite_eq_left b]; exact ⟨t, ⟨not_lt.1 a, b⟩, rfl⟩
  · rw [ite_eq_right b] at h'
    have h2 : (value B.finish + ((t - 1 : ℝ) : ℂ)).re < I.modulus := h'.2
    rw [Complex.add_re, h1, Complex.ofReal_re] at h2
    linarith [not_le.1 b]

/-- The points of line 1 of `J` are read on line 1 of `I`. -/
theorem Rest.on (R : Rest I J A B C T Φ Φc) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Φc (value (C.run u)) ∈ range (I.extendedLine B).pos := by
  obtain ⟨T₀, hT, e⟩ := R.rest
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  have h1 : read Φc (C.run u) ∈ (C.map (read Φc)).trace := by
    rw [N61_3Fin.map_trace ((cont_lid R.closes mJ).mono R.traceJ)]
    exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [← e, N60_4Fin.part_tr B hT.1 hT.2.le le_rfl] at h1
  obtain ⟨t, ht, e1⟩ := h1
  have e2 : value (B.run t) = Φc (value (C.run u)) := by rw [e1]; rfl
  refine ⟨t, ?_⟩
  show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + ((t - 1 : ℝ) : ℂ)) = _
  rw [ite_eq_right (not_lt.2 (hT.1.trans ht.1)), ite_eq_left ht.2, e2]

theorem Rest.endsJ (R : Rest I J A B C T Φ Φc) : (value C.start).re = 0 ∧ (value C.finish).re = J.modulus := by
  obtain ⟨G, hG⟩ := R.ordJ
  obtain ⟨-, h2, ⟨z, hz, h3⟩, -⟩ := hG.1 false
  have h2' : C.start = J.start false := h2
  have h3' : pt z = C.finish := h3
  refine ⟨?_, ?_⟩
  · rw [h2']; show (((if false then J.force else J.driver : ℝ) : ℂ) * Complex.I).re = 0; simp
  · rw [← h3']; exact hz

/-- **The gap of `J`**, from `SideStep`. -/
theorem lane_of (hS : SideStep) (R : Rest I J A B C T Φ Φc) {w : ℂ} (hw : w ∈ J.openStrip) (hb : Φ w ∈ Root79Tail.between I B) :
    w ∈ J.gap C true := by
  have pI := R.properI
  have pJ := R.properJ
  have pI1 : ProperLine ((I.extendedLine B).translate 1).pos := N29_2.properLine_deck pI 1
  have pJ1 : ProperLine ((J.extendedLine C).translate 1).pos := N29_2.properLine_deck pJ 1
  have hb1 : Φ w ∈ upSet (I.extendedLine B).pos := hb.1
  have hb2 : Φ w ∈ downSet ((I.extendedLine B).translate 1).pos := hb.2
  have tr : ∀ f : ℝ → ℂ, (fun t => f t + ((fullTurn : ℝ) : ℂ) * Complex.I) = deck 1 ∘ f := fun f => by
    funext t; simp [deck]
  -- one turn back
  set w' : ℂ := deck (-1) w with hw'
  have ew : deck 1 w' = w := by simp [hw', deck]
  have hw'' : w' ∈ J.openStrip := by
    have : w'.re = w.re := by simp [hw', deck]
    exact ⟨this ▸ hw.1, this ▸ hw.2⟩
  have shift : Φ w = deck 1 (Φ w') := by
    have h1 := Root79Pass.shift_one R.grown R.closes w' hw'' 1
    rw [← ew]
    have h2 : deck 1 w' = w' + ((1 : ℤ) : ℂ) * N79_1RingEdge.τ := by unfold deck N79_1RingEdge.τ; push_cast; simp [fullTurn]
    rw [h2, h1]; unfold deck N79_1RingEdge.τ; push_cast; simp [fullTurn]
  have up : w ∉ upSet ((J.extendedLine C).translate 1).pos := fun h => by
    have h' : w ∈ upSet (deck 1 ∘ (J.extendedLine C).pos) := h
    rw [← tr, N29_1.upSet_translate] at h'
    obtain ⟨z, hz, ez⟩ := h'
    have hz' : z = w' := by
      have : z + ((fullTurn : ℝ) : ℂ) * Complex.I = w := ez
      rw [hw', ← this]; simp [deck]
    rw [hz'] at hz
    have h1 : Φ w' ∈ upSet (I.extendedLine B).pos := (hS I J A B C T Φ Φc R _ hw'').1 hz
    have h2 : Φ w ∈ upSet (deck 1 ∘ (I.extendedLine B).pos) := by
      rw [← tr, N29_1.upSet_translate, shift]
      exact ⟨_, h1, by show Φ w' + ((fullTurn : ℝ) : ℂ) * Complex.I = _; simp [deck]⟩
    exact Set.disjoint_left.1 (N29_5.disjoint_up_down pI1) h2 hb2
  have on : w ∉ range ((J.extendedLine C).translate 1).pos := by
    rintro ⟨t, ht⟩
    have ht' : deck 1 ((J.extendedLine C).pos t) = w := ht
    have h1 : (J.extendedLine C).pos t = w' := by rw [hw', ← ht']; simp [deck]
    obtain ⟨u, hu, h2⟩ := ext_strip R.endsJ.1 R.endsJ.2 (t := t) (by rw [h1]; exact hw'')
    obtain ⟨r, hr⟩ := R.on hu
    refine N29_5.notMem_of_mem_down pI1 hb2 ⟨r, ?_⟩
    show deck 1 ((I.extendedLine B).pos r) = Φ w
    rw [hr, ← h2, h1, R.closes.eq hw'', shift]
  have down : w ∈ downSet ((J.extendedLine C).translate 1).pos := by
    by_contra h
    exact on (N29_5Fin.mem_range_of_notMem pJ1 up h)
  exact ⟨(hS I J A B C T Φ Φc R w hw).2 hb1, down⟩

/-- **The rest of a landed line 2 of `I` is a landed curve in the closed gap of `J`.** -/
theorem landed_tail (hS : SideStep) (R : Rest I J A B C T Φ Φc) {G : Curve} (ho : I.ordered (B, G)) (hG : G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) :
    ∃ (H : Curve) (T₀ : ℝ) (θ : ℝ → ℝ), T₀ ∈ Ico (0 : ℝ) 1 ∧ Landed J C H ∧ InjOn (fun t => read Φc (H.run t)) (Icc 0 1) ∧ Up θ T₀ 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, read Φc (H.run u) = G.run (θ u)) ∧ G.part T₀ 1 = H.map (read Φc) ∧ G.run T₀ = read Φc (J.start true) := by
  obtain ⟨Gs, G0, G1, -, Gf, -⟩ := ho.1 true
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  have sec : Second I A G := ⟨Gs, G0, G1, Gf, hG, B, R.pre, ho⟩
  obtain ⟨T₀, hT, e0, l, lc, l0, hl⟩ := tail_in Root79XCover.xsideFin
    (Root79XCover.xcoverFin_of Root79Pass.passForce Root79Stays.staysImage Root79XCover.forceOnPiece) R.grown sec R.closes R.pre ho (Root79TailDeep.lineFinite_of R.traceI)
  have hl' : ∀ t ∈ Icc T₀ 1, l t ∈ closedStrip J.modulus ∧ G.run t = pt (Φc (l t)) := fun t ht => ⟨(hl t ht).1.1, (hl t ht).2⟩
  obtain ⟨-, Hs, H0, H1, Hf, Ht⟩ := Root79Back.isTail_of_lift R.grown R.closes Gs G1 Gf hT lc l0 hl'
  have d : 0 < 1 - T₀ := sub_pos.2 hT.2
  have am : ∀ s ∈ Icc (0 : ℝ) 1, T₀ + (1 - T₀) * s ∈ Icc T₀ 1 := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  set F : ℝ → Sph := fun s => pt (l (T₀ + (1 - T₀) * s)) with hF
  have Fc : ContinuousOn F (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (lc.comp (by fun_prop : Continuous fun s : ℝ => T₀ + (1 - T₀) * s).continuousOn am)
  have Fv : ∀ s ∈ Icc (0 : ℝ) 1, read Φc (F s) = G.run (T₀ + (1 - T₀) * s) := fun s hs => (hl' _ (am s hs)).2.symm
  have Gi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, G.run (T₀ + (1 - T₀) * s) = G.run (T₀ + (1 - T₀) * s') → s = s' := fun s hs s' hs' h => by
    have := Gs ⟨hT.1.trans (am s hs).1, (am s hs).2⟩ ⟨hT.1.trans (am s' hs').1, (am s' hs').2⟩ h
    exact mul_left_cancel₀ d.ne' (add_left_cancel this)
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked Fc
  have hmap : G.part T₀ 1 = (Curve.ofFun F).map (read Φc) := by
    have c1 : ContinuousOn (fun s => read Φc (F s)) (Icc 0 1) :=
      ((run_cont G).comp (by fun_prop : Continuous fun s : ℝ => T₀ + (1 - T₀) * s)).continuousOn.congr Fv
    rw [N62_7Fin.map_ofFun Fc c1]
    exact N1_2.ofFun_congr fun s hs => (Fv s hs).symm
  obtain ⟨θ, hθ, eθ⟩ := N79_1Dln.clock_of_tail (C := Curve.ofFun F) Gs (σ := 1) ⟨one_pos, le_rfl⟩ hT ((cont_lid R.closes mJ).mono Ht)
    (by rw [N60_4Fin.part_all]; exact hmap)
  rw [one_mul] at hθ
  refine ⟨Curve.ofFun F, T₀, θ, hT, ⟨Hs, H0, H1, Hf, Ht, ?_⟩, ?_, hθ, eθ, hmap, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj hr
    rw [hφ.run s hs]
    have h1 := (hl _ (am s hs)).1.2
    exact closure_mono (image_mono fun w hw => lane_of hS R hw.1 hw.2)
      (image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩)
  · intro r hr r' hr' h
    obtain ⟨s, hs, rfl⟩ := hφ.surj hr
    obtain ⟨s', hs', rfl⟩ := hφ.surj hr'
    have h' : read Φc ((Curve.ofFun F).run (φ s)) = read Φc ((Curve.ofFun F).run (φ s')) := h
    rw [hφ.run s hs, hφ.run s' hs', Fv s hs, Fv s' hs'] at h'
    rw [Gi s hs s' hs' h']
  · rw [e0]; rfl

end IGBlueprint.Lib.N79_1Dlv
