import IGBlueprint.Lib.N79_1SndEnd
import TailRestDef

/-!
# 79.1: `TailRest`, over the build of group L

The argument is that of `tailDeep`, read for a fixed field instead of the conditional law.
-/

set_option autoImplicit false
noncomputable section

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail IGBlueprint.Root79XCover
open MeasureTheory ProbabilityTheory Set Filter Topology Complex IGBlueprint.Lib.N79_1RingEdge
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Line2

open IGBlueprint.Root79TailDeep

theorem tailRest_proved (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : TailRest p := by
  have hO : IGBlueprint.Root79Transport.OrderedReceived p := IGBlueprint.Lib.N79_1.orderedReceived p hp hL
  have hS : StoppedContinues p := IGBlueprint.Root79StoppedParts.stoppedContinues_of_four p hp hL
    (IGBlueprint.Lib.N79_1RulWtr.thinStep_of_near IGBlueprint.Lib.N79_1RulCal.calNear)
    (IGBlueprint.Lib.N79_1RulNul.copyStep_of_meet IGBlueprint.Lib.N79_1.copyMeetStep)
    IGBlueprint.Lib.N79_1RulMrk.markStep
    (fun _ _ hp' hI s _ hQ => IGBlueprint.Lib.N79_1RulSty.line_off hp' hI s hQ)
  have hSI : StaysImage := IGBlueprint.Root79Stays.staysImage
  have hFP : ForceOnPiece := IGBlueprint.Root79XCover.forceOnPiece
  have hP : PocketLow := pocketLow_of (pocketBefore_of IGBlueprint.Root79Pass.passForce)
  intro I good
  have lI := hL I good.1 good.2.1
  have mI : 0 < I.modulus := good.1.2.2.2.1
  have far : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus →
      ∃ A, I.lineBefore p h true A ∧ ∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1/((n:ℝ)+1) < I.modulus
    · filter_upwards [lI.2.1 true n hn] with h u _
      obtain ⟨A, hA, hw, -⟩ := u
      exact ⟨A, hA, hw⟩
    · exact ae_of_all _ fun h h' => absurd h' hn
  filter_upwards [lI.2.2.1, hO I good, hS I good, far] with h pre ord con far
  intro l0 J hm hsep houter A1 T Φ Φc hA1 hg hΦ hc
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
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (I.modulus - R) I.modulus from
    lt_min (sub_pos.2 (hre um hum).2) mI)
  obtain ⟨A2, hA2, w0, hAw, hwre⟩ := far n (hn.trans_le (min_le_right _ _))
  have hpast : ∀ w, A2.finish = pt w → R < w.re := fun w' e => by
    have : w' = w0 := OnePoint.coe_injective (e.symm.trans hAw)
    subst this
    have := hn.trans_le (min_le_left _ _)
    rw [hwre]; linarith
  suffices ∃ H, IsStoppedTail I J Φc A2 H from this.elim fun H hH => ⟨A2, H, hA2, hH⟩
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

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.tailRest_proved
