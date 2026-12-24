import IGBlueprint.Lib.N79_1SndJExtends
import IGBlueprint.Lib.N79_1SndStaysSide
import IGBlueprint.Lib.N79_1SndXOne
import IGBlueprint.Lib.N79_1SndStopParts
import IGBlueprint.Lib.N79_1DkwIns
import IGBlueprint.Lib.N79_1RulDone
import IGBlueprint.Lib.N79_1RulWtrThi
import IGBlueprint.Lib.N79_1RulCalTop
import IGBlueprint.Lib.N79_1RulNulTop
import IGBlueprint.Lib.N79_1RulFin
import IGBlueprint.Lib.N79_1RulMrk
import IGBlueprint.Lib.N79_1RulStyGeo
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.S27Common
import IGBlueprint.S28Graph

/-!
# 79.1: the second line's remainder from the four statements about contacts

`TailDeep`, `FollowsInside`, `RayCarriedRead`, `EdgeStart`, `EdgesNest` and `RaysNoBranch` are proved here or in the modules
imported; the statements about the contacts of the two lines stay as hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79TailDeep

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail IGBlueprint.Root79XCover
open MeasureTheory ProbabilityTheory Set Filter Topology Complex IGBlueprint.Lib.N79_1RingEdge
open scoped NNReal ENNReal Real Classical

section FiniteLine

open Metric IGBlueprint.Lib.N29_1

variable {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

/-- `injX` with the sidedness for a finite line 1 only. -/
theorem injX_fin (hs : XSideFin) (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {B G : Curve} (hB : A.Prefix B)
    (ho : I.ordered (B, G)) (hfin : LineFinite B) : InjOn Φc (Xset I J Φ B) := by
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have RD := read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1
  -- where a point goes
  have kind : ∀ w ∈ closedStrip J.modulus, (w.re = 0 ∧ (Φc w).re < I.modulus) ∨
      (w ∈ J.openStrip ∧ (Φc w).re < I.modulus) ∨ (w.re = J.modulus ∧ (Φc w).re = I.modulus) := by
    intro w hw
    rcases hw.2.lt_or_eq with h | h
    · have : (Φc w).re < I.modulus :=
        lt_of_le_of_ne (hc.maps w hw).2 fun e => h.ne ((hc.edge w hw).2 e)
      rcases hw.1.lt_or_eq with h0 | h0
      · exact Or.inr (Or.inl ⟨⟨h0, h⟩, this⟩)
      · exact Or.inl ⟨h0.symm, this⟩
    · exact Or.inr (Or.inr ⟨h, (hc.edge w hw).1 h⟩)
  have axis : ∀ w : ℂ, w.re = 0 → ((w.im : ℝ) : ℂ) * Complex.I = w := by
    intro w h
    apply Complex.ext <;> simp [h]
  intro w hw w' hw' e
  have mix : ∀ u v : ℂ, u.re = 0 → v ∈ J.openStrip → Φc u = Φc v → False := by
    intro u v hu hv h
    have := base_notimg g hc u.im
    rw [axis u hu, h, hc.eq hv] at this
    exact this ⟨v, hv, rfl⟩
  rcases kind w hw.1 with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩ <;>
    rcases kind w' hw'.1 with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩
  · have eq : Φc ((w.im : ℂ) * Complex.I) = Φc ((w'.im : ℂ) * Complex.I) := by rw [axis w a0, axis w' b0, e]
    have : w.im = w'.im := by
      by_cases hline : ∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc ((w.im : ℂ) * Complex.I)
      · obtain ⟨n, u, hu, h⟩ := hline
        exact hs I J A B T Φ Φc g hc hB G ho hfin _ _ (by rw [axis w a0]; exact hw) (by rw [axis w' b0]; exact hw') eq n u hu h
      · exact (base_inj g hc).2 _ _ eq fun n u hu h => hline ⟨n, u, hu, h⟩
    rw [← axis w a0, ← axis w' b0, this]
  · exact (mix w w' a0 b0 e).elim
  · rw [e] at a1; exact absurd b1 a1.ne
  · exact (mix w' w b0 a0 e.symm).elim
  · exact RD.injOn a0 b0 (by rw [← hc.eq a0, ← hc.eq b0, e])
  · rw [e] at a1; exact absurd b1 a1.ne
  · rw [← e] at b1; exact absurd a1 b1.ne
  · rw [← e] at b1; exact absurd a1 b1.ne
  · exact edge_inj g hc a0 b0 e

/-- `tail_at` with the sidedness for a finite line 1 only. -/
theorem tail_at_fin (hs : XSideFin) (hx : XCoverFin) {I J : AnnularCut} {A B G : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}
    (g : Grown I J A T Φ) (h2 : Second I A G) (hc : Closes I J Φ Φc) (hB : A.Prefix B) (ho : I.ordered (B, G))
    (hfin : LineFinite B) :
    ∃ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) ∧
      ∃ l : ℝ → ℂ, ContinuousOn l (Icc T₀ 1) ∧ l T₀ = J.force * Complex.I ∧
        ∀ t ∈ Icc T₀ 1, l t ∈ closedStrip J.modulus ∧ G.run t = pt (Φc (l t)) := by
  obtain ⟨hF, T₀, hT₀, e1, rest⟩ := hx I J A B G T Φ Φc g hc h2 hB ho hfin
  refine ⟨T₀, hT₀, e1, ?_⟩
  set X := Xset I J Φ B with hX
  have inj : InjOn Φc X := injX_fin hs g hc hB ho hfin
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
  refine ⟨l, ?_, l0, fun t ht => ⟨(at_ t ht).1.1, (at_ t ht).2.2⟩⟩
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

end FiniteLine

/-- A stopped line 2 which ends near enough to the outer edge has a rest which is a curve of the grown cut. -/
theorem tailDeep (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : TailDeep p := by
  have hO : IGBlueprint.Root79Transport.OrderedReceived p := IGBlueprint.Lib.N79_1.orderedReceived p hp hL
  have hS : StoppedContinues p := IGBlueprint.Root79StoppedParts.stoppedContinues_of_four p hp hL
    (IGBlueprint.Lib.N79_1RulWtr.thinStep_of_near IGBlueprint.Lib.N79_1RulCal.calNear)
    (IGBlueprint.Lib.N79_1RulNul.copyStep_of_meet IGBlueprint.Lib.N79_1.copyMeetStep)
    IGBlueprint.Lib.N79_1RulMrk.markStep
    (fun _ _ hp' hI s _ hQ => IGBlueprint.Lib.N79_1RulSty.line_off hp' hI s hQ)
  have hSI : StaysImage := IGBlueprint.Root79Stays.staysImage
  have hFP : ForceOnPiece := IGBlueprint.Root79XCover.forceOnPiece
  have hP : PocketLow := pocketLow_of (pocketBefore_of IGBlueprint.Root79Pass.passForce)
  intro I good s hsI K hK
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hsI
  have : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK lI.2.2.1, ae_given hK (hO I good),
    ae_given hK (hS I good)] with J hprob feq fgrow fpre ford fcon
  intro hm _ _ hsep
  have := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have houter : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  filter_upwards [fpre, ford, fcon] with h pre ord con
  intro A1 T hA1 hg Φ hΦ l0 _ Φc hc
  have grown : Grown I J A1 T Φ :=
    ⟨good.1, good.2.1, hm, hsep, houter, ⟨hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2.1⟩, hg.1, hg.2.1, hΦ⟩
  have mJ : 0 < J.modulus := hm.2.2.2.1
  obtain ⟨G0, hG0, hrec⟩ := l0
  obtain ⟨αc, -, -, α0, hre, -⟩ := line_facts I J A1 T good.1 grown.line grown.time grown.stub
  obtain ⟨um, hum, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (Complex.continuous_re.comp_continuousOn αc)
  set R : ℝ := (value ((A1.part 0 T).run um)).re with hR
  have hmaxR : ∀ u ∈ Icc (0 : ℝ) 1, (value ((A1.part 0 T).run u)).re ≤ R := fun u hu => hmax hu
  have R0 : 0 ≤ R := (hre um hum).1
  refine ⟨R, (hre um hum).2, fun A2 hA2 hpast => ?_⟩
  have A10 : A1.Prefix G0 := pre false A1 G0 hA1 hG0
  -- line 2 up to the outer edge
  have full : ∃ G : Curve, A2.Prefix G ∧ G.Simple ∧ G.start = I.start true ∧ G.finish ∈ I.oneEdge ∧
      G.firstTime I.oneEdge = 1 ∧ G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge ∧ I.ordered (G0, G) := by
    by_cases hC : ∃ C, I.graphAt p h true C
    · obtain ⟨C, hC⟩ := hC
      exact ⟨C, pre true A2 C hA2 hC, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1,
        ord G0 C hG0 hC (Or.inl hrec)⟩
    · exact con G0 A2 hG0 hrec hA2 (not_exists.1 hC)
  obtain ⟨G, A2G, Gs, Gst, Gf, Gfirst, Gtr, hord⟩ := full
  have second : Second I A1 G := ⟨Gs, Gst, Gf, Gfirst, Gtr, G0, A10, hord⟩
  obtain ⟨T₀, hT₀, eT, l, lc, l0, hl⟩ := tail_at_fin IGBlueprint.Root79XCover.xsideFin (xcoverFin_of IGBlueprint.Root79Pass.passForce hSI hFP) grown second hc A10 hord
    (lineFinite_of hG0.2.2.2.2.1)
  -- where the stopped line ends on `G`
  obtain ⟨σ, hσ, eσ⟩ := A2G
  have run2 : ∀ v ∈ unitInterval, A2.run v = G.run (σ * v) := fun v hv => by
    rw [← eσ, IGBlueprint.Lib.N1_1.part_run G hσ hv]
  have one : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have fin2 : A2.finish = G.run σ := by
    show A2.run 1 = _
    rw [run2 1 one, mul_one]
  obtain ⟨w, hw, ew⟩ : A2.finish ∈ I.strip := hA2.2.2.1
  have wR : R < w.re := hpast w ew.symm
  have vσ : value (G.run σ) = w := by rw [← fin2, ← ew]; rfl
  have past : T₀ < σ := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨u, hu, le⟩ := hP I J A1 G0 G T Φ Φc grown hc second A10 hord hG0.1 hG0.2.1 hG0.2.2.1 hG0.2.2.2.2.1
      T₀ hT₀ eT σ ⟨hσ.1, hle⟩
    rw [vσ] at le
    exact absurd (le.trans (hmaxR u hu)) (not_le.2 wR)
  have σ0 : 0 < σ := lt_of_le_of_lt hT₀.1 past
  have m01 : ∀ t ∈ Icc T₀ σ, t ∈ Icc T₀ 1 := fun t ht => ⟨ht.1, ht.2.trans hσ.2⟩
  have mI : ∀ t ∈ Icc T₀ σ, t ∈ unitInterval := fun t ht => ⟨hT₀.1.trans ht.1, ht.2.trans hσ.2⟩
  -- the rest of line 2 in the strip of `J`
  set d : ℝ := σ - T₀ with hd
  have d0 : 0 < d := sub_pos.2 past
  set af : ℝ → ℝ := fun u => T₀ + d * u with haf
  have afm : ∀ u ∈ unitInterval, af u ∈ Icc T₀ σ := fun u hu => by
    have a1 := mul_nonneg d0.le hu.1
    have a2 := mul_le_mul_of_nonneg_left hu.2 d0.le
    exact ⟨by simp only [haf]; linarith, by simp only [haf, hd] at a2 ⊢; linarith⟩
  have afc : Continuous af := by fun_prop
  set F : ℝ → Sph := fun u => pt (l (af u)) with hF
  have Fc : ContinuousOn F unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (lc.comp afc.continuousOn fun u hu => m01 _ (afm u hu))
  have Gat : ∀ u ∈ unitInterval, G.run (af u) = pt (Φc (l (af u))) := fun u hu => (hl _ (m01 _ (afm u hu))).2
  have Fi : InjOn F unitInterval := by
    intro a ha b hb e
    have e' : l (af a) = l (af b) := OnePoint.coe_injective e
    have e'' : G.run (af a) = G.run (af b) := by rw [Gat a ha, Gat b hb, e']
    have := Gs (mI _ (afm a ha)) (mI _ (afm b hb)) e''
    exact mul_left_cancel₀ d0.ne' (add_left_cancel this)
  obtain ⟨Hs, H0, H1, Htr, -⟩ := IGBlueprint.Lib.N79_1Lift.simple_ends Fc Fi
  set H := Curve.ofFun F with hH
  have af0 : af 0 = T₀ := by simp [haf]
  have af1 : af 1 = σ := by simp [haf, hd]
  -- the rest stays below the outer edge
  have inside : ∀ t ∈ Icc T₀ σ, (l t).re ∈ Ico 0 J.modulus := by
    intro t ht
    have cl := (hl t (m01 t ht)).1
    refine ⟨cl.1, lt_of_le_of_ne cl.2 fun e => ?_⟩
    have im : (Φc (l t)).re = I.modulus := (hc.edge _ cl).1 e
    have tv : t / σ ∈ unitInterval := ⟨div_nonneg (hT₀.1.trans ht.1) σ0.le, (div_le_one σ0).2 ht.2⟩
    have at2 : A2.run (t / σ) = pt (Φc (l t)) := by
      rw [run2 _ tv, mul_div_cancel₀ _ σ0.ne', (hl t (m01 t ht)).2]
    have mem : A2.run (t / σ) ∈ A2.trace := mem_image_of_mem _ tv
    rcases hA2.2.2.2.1 mem with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
    · have : v = Φc (l t) := OnePoint.coe_injective (ev.trans at2)
      rw [this] at hv
      exact hv.2.ne im
    · have : v = Φc (l t) := OnePoint.coe_injective (ev.trans at2)
      rw [this] at hv
      exact good.1.2.2.2.1.ne' (im.symm.trans hv)
  have Hstart : H.start = J.start true := by
    rw [H0]
    show pt (l (af 0)) = _
    rw [af0, l0]
    rfl
  have Hfin : H.finish ∈ J.strip := by
    rw [H1]
    show pt (l (af 1)) ∈ J.strip
    rw [af1]
    have ts : σ ∈ Icc T₀ σ := ⟨past.le, le_rfl⟩
    refine ⟨l σ, ⟨lt_of_le_of_ne (inside σ ts).1 fun e => ?_, (inside σ ts).2⟩, rfl⟩
    have ly : l σ = ((l σ).im : ℂ) * Complex.I := Complex.ext (by simp [← e]) (by simp)
    have img : Φc (l σ) = w := by
      have : G.run σ = pt (Φc (l σ)) := (hl σ (m01 σ ts)).2
      rw [← vσ, this]
      rfl
    have low : (Φc (l σ)).re ≤ R := by
      rw [ly]
      rcases base_low grown hc (l σ).im with h0 | ⟨u, hu, eu⟩
      · rw [h0]; exact R0
      · rw [eu]; exact hmaxR u hu
    rw [img] at low
    exact absurd low (not_le.2 wR)
  have Htrace : H.trace ⊆ J.strip ∪ J.base := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Htr hq
    have h := inside _ (afm u hu)
    rcases h.1.lt_or_eq with h0 | h0
    · exact Or.inl ⟨_, ⟨h0, h.2⟩, rfl⟩
    · exact Or.inr ⟨_, h0.symm, rfl⟩
  -- it is the end of the stopped line
  have τ0 : T₀ / σ ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hT₀.1 σ0.le, (div_lt_one σ0).2 past⟩
  have same : A2.part (T₀ / σ) 1 = H.map (fun q => pt (Φc (value q))) := by
    set rF : RawCurve := ⟨fun u => F u, Fc.comp_continuous continuous_subtype_val fun u => u.2⟩ with hrF
    have eH : H = Curve.ofRaw rF := by
      rw [hH]
      exact IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => rfl
    have KJ : IsCompact (range rF) := isCompact_range rF.continuous
    have cg : ContinuousOn (fun q => pt (Φc (value q))) (range rF) := by
      have rs : range rF ⊆ pt '' (l '' Icc T₀ σ) := by
        rintro _ ⟨u, rfl⟩
        exact ⟨_, ⟨_, afm u u.2, rfl⟩, rfl⟩
      have cv : ContinuousOn value (pt '' (l '' Icc T₀ σ)) := by
        rintro _ ⟨z, -, rfl⟩
        exact (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => value (pt z)) z from
          continuousAt_id)).continuousWithinAt
      refine (OnePoint.continuous_coe.comp_continuousOn (hc.cont.comp cv ?_)).mono rs
      rintro _ ⟨z, ⟨t, ht, rfl⟩, rfl⟩
      exact (hl t (m01 t ht)).1
    rw [eH, IGBlueprint.Lib.N4_5B.part_eq,
      IGBlueprint.Lib.N17_2Chart.map_ofRaw KJ (fun u => mem_range_self u) cg]
    refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
    show A2.run (T₀ / σ + (1 - T₀ / σ) * (u : ℝ)) = pt (Φc (value (pt (l (af u)))))
    have hv : T₀ / σ + (1 - T₀ / σ) * (u : ℝ) ∈ unitInterval := by
      have a1 := mul_nonneg (sub_pos.2 τ0.2).le u.2.1
      have a2 := mul_le_mul_of_nonneg_left u.2.2 (sub_pos.2 τ0.2).le
      exact ⟨add_nonneg τ0.1 a1, by linarith⟩
    have e : σ * (T₀ / σ + (1 - T₀ / σ) * (u : ℝ)) = af u := by
      simp only [haf, hd]
      field_simp
    rw [run2 _ hv, e, Gat u u.2]
    rfl
  exact ⟨H, ⟨T₀ / σ, τ0, same⟩, Hs, Hstart, Hfin, Htrace⟩

end IGBlueprint.Root79TailDeep

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport

theorem followsInside (p : PairParameters) : FollowsInside p := by
  intro hp I good Ω hΩ hsub
  filter_upwards [IGBlueprint.Lib.N79_1Dkw.followsInside_all (p := p) hp good.1 good.2.1] with h hh G hG t ht h1 h2
  obtain ⟨c, z, δ, η, ε, a, b, hc, hz, hδ, hη, hε, hzm, hsp, hball, ha, hat, htb, hb, hsubarc⟩ := hh G hG Ω hΩ t ht h1 h2
  exact ⟨c, z, δ, η, ε, a, b, ⟨hc, hz, hδ, hη, hε, hzm, hsp⟩, hball, ha, hat, htb, hb, hsubarc⟩

/-- the statement of the second line's remainder, for all good parameters -/
def SecondRemainderStep : Prop :=
  ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) → SecondRemainder p

/-- the statements still open, all about the contacts of the two lines -/
structure SecondOpen (p : PairParameters) : Prop where
  oldContact : OldContactStopped p
  lineContact : LineContactStopped p
  startFree : StartFreeStopped p
  startHit : StartHitStopped p

theorem secondRemainder_of_open (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (h : SecondOpen p) : SecondRemainder p :=
  have h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F :=
    ⟨(IGBlueprint.n28_3 p.q 0 0 hp.1 (IGBlueprint.Lib.N79_1.flow_zero hp.1)).2.2.1,
      (IGBlueprint.n28_3 p.q 0 0 hp.1 (IGBlueprint.Lib.N79_1.flow_zero hp.1)).2.2.2.1⟩
  IGBlueprint.Root79Back.secondRemainder_of_jextends p hL
    (jExtends_of_parts p hp hL (IGBlueprint.Root79TailDeep.tailDeep p hp hL) (followsInside p)
      (rayCarriedRead_of p hp hL h28.1) h.oldContact h.lineContact
      (raysNoBranch_of p hp h28 @IGBlueprint.n27_5) (edgesNest_of p hp) (edgeStart_of p hp) h.startFree h.startHit)

theorem secondRemainderStep_of_open
    (h : ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) → SecondOpen p) :
    SecondRemainderStep :=
  fun p hp hL => secondRemainder_of_open p hp hL (h p hp hL)

end IGBlueprint.Root79Line2

end
