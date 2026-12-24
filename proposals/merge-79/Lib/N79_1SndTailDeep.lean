import IGBlueprint.Lib.N79_1SndXCover

/-!
# `TailDeep` (79.1) from named parts

A stopped line 2 which ends higher than the piece of line 1 which was grown has a rest which is a curve of the grown cut.
The bound is the largest height of that piece.  The lift comes from `tail_at`, for the graph line which orders line 2.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

end IGBlueprint.Root79Line2

namespace IGBlueprint.Root79TailDeep

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail IGBlueprint.Root79XCover
open MeasureTheory ProbabilityTheory Set Filter Topology Complex IGBlueprint.Lib.N79_1RingEdge
open scoped NNReal ENNReal Real Classical

/-- Part: a stopped line 2, when no line 2 reaches the outer edge, can be continued to the outer edge, ordered with line 1.
It holds trivially when line 2 almost surely reaches the outer edge. -/
def StoppedContinues (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ G0 A : Curve, I.graphAt p h false G0 → G0.finish ∈ I.receive false →
    I.lineBefore p h true A → (∀ C, ¬ I.graphAt p h true C) →
      ∃ G : Curve, A.Prefix G ∧ G.Simple ∧ G.start = I.start true ∧ G.finish ∈ I.oneEdge ∧ G.firstTime I.oneEdge = 1 ∧
        G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge ∧ I.ordered (G0, G)

/-- Part: before line 2 reaches the point of the force mark it stays no higher than the grown piece of line 1. -/
def PocketLow : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → B.Simple → B.start = I.start false → B.finish ∈ I.oneEdge →
    B.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge → ∀ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) →
      ∀ t ∈ Icc (0 : ℝ) T₀, ∃ u ∈ Icc (0 : ℝ) 1, (value (G.run t)).re ≤ (value ((A.part 0 T).run u)).re

/-- The inner edge of `J` is read on the old inner edge or on the grown piece. -/
theorem base_low {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) (y : ℝ) :
    (Φc (y * Complex.I)).re = 0 ∨
      ∃ u ∈ Icc (0 : ℝ) 1, (Φc (y * Complex.I)).re = (value ((A.part 0 T).run u)).re := by
  have hI := hg.markI
  have hJ := hg.markJ
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨-, -, -, -, hre, -, -, htr, -, -⟩ := line_facts I J A T hI hg.line hg.time hg.stub
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have zre : ((y : ℂ) * Complex.I).re = 0 := by simp
  have zmem : (y : ℂ) * Complex.I ∈ closedStrip J.modulus :=
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus by rw [zre]; exact ⟨le_rfl, mJ.le⟩
  have logv : J.logPoint (y * Complex.I) ∈ J.stub.trace := sJ.edge _ zre
  set z := Φc (y * Complex.I) with hz
  have zc := hc.maps _ zmem
  rw [← hz] at zc
  have zm : z.re ≠ I.modulus := fun e => by
    have := (hc.edge _ zmem).2 (by rw [← hz]; exact e)
    rw [zre] at this
    exact mJ.ne this
  have zlt : z.re < I.modulus := lt_of_le_of_ne zc.2 zm
  rcases zc.1.lt_or_eq with hpos | hzero
  swap
  · exact Or.inl hzero.symm
  have hzJ : I.logPoint z ∈ J.stub.trace := by rw [hz, hc.comm _ zmem]; exact logv
  have hznI : I.logPoint z ∉ I.stub.trace := fun h'' =>
    (sI.mem z ⟨hpos, zlt⟩).2 fun h3 => connectedComponentIn_subset _ _ h3 h''
  rw [htr] at hzJ
  rcases hzJ with h'' | ⟨u, hu, e2⟩
  · exact absurd h'' hznI
  have e3 : I.logPoint (α u) = I.logPoint z := e2
  rcases (hre u hu).1.lt_or_eq with hp | h00
  · obtain ⟨n, hn⟩ := (sI.inj (α u) ⟨hp, (hre u hu).2⟩ z ⟨hpos, zlt⟩).1 (congrArg value e3)
    refine Or.inr ⟨u, hu, ?_⟩
    rw [hn]
    simp [τ, hα]
  · exact absurd (e3 ▸ sI.edge _ h00.symm) hznI

/-- Part: before line 2 reaches the point of the force mark, it has not entered the region of `J`. -/
def PocketBefore : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → B.Simple → B.start = I.start false → B.finish ∈ I.oneEdge →
    B.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge → ∀ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) →
      ∀ t ∈ Ico (0 : ℝ) T₀, I.logPoint (value (G.run t)) ∉ J.region

/-- Every point of the strip of `I` above the grown piece is read in the region of `J`. -/
theorem high_region {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc)
    {R : ℝ} (R0 : 0 ≤ R) (Rm : R < I.modulus) (hR : ∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ≤ R)
    {z : ℂ} (hz : z.re ∈ Ioo R I.modulus) : I.logPoint z ∈ J.region := by
  have hI := hg.markI
  have hJ := hg.markJ
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨-, -, -, -, hre, -, -, htr, -, -⟩ := line_facts I J A T hI hg.line hg.time hg.stub
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  set S : Set ℂ := {w | w.re ∈ Ioo R I.modulus} with hS
  have Sc : IsPreconnected S := ((convex_Ioo R I.modulus).linear_preimage reLm).isPreconnected
  have sub : S ⊆ {w : ℂ | w.re ∈ Icc 0 I.modulus} := fun w hw => ⟨R0.trans hw.1.le, hw.2.le⟩
  set V := I.logPoint '' S with hV
  have Vc : IsPreconnected V := Sc.image _ (sI.cont.mono sub)
  have inI : ∀ w ∈ S, I.logPoint w ∈ I.region := fun w hw => sI.mem w ⟨lt_of_le_of_lt R0 hw.1, hw.2⟩
  have Vd : V ⊆ J.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h
    have old : I.logPoint w ∉ I.stub.trace := fun h'' =>
      (inI w hw).2 fun h3 => connectedComponentIn_subset _ _ h3 h''
    rw [htr] at h
    rcases h with h | ⟨u, hu, e⟩
    · exact old h
    have e' : I.logPoint (value ((A.part 0 T).run u)) = I.logPoint w := e
    rcases (hre u hu).1.lt_or_eq with hp | h00
    · obtain ⟨n, hn⟩ := (sI.inj _ ⟨hp, (hre u hu).2⟩ w ⟨lt_of_le_of_lt R0 hw.1, hw.2⟩).1 (congrArg value e')
      have : w.re = (value ((A.part 0 T).run u)).re := by
        rw [hn]
        simp [τ]
      exact absurd (this ▸ hR u hu) (not_le.2 hw.1)
    · exact old (e' ▸ sI.edge _ h00.symm)
  -- one point of the set comes from near the outer edge of `J`
  have meet : ∃ x ∈ strip J.modulus, Φ x ∈ S := by
    set w0 : ℂ := (J.modulus : ℂ) with hw0
    have w0m : w0 ∈ closedStrip J.modulus := by
      show w0.re ∈ Icc 0 J.modulus
      rw [hw0, ofReal_re]; exact ⟨mJ.le, le_rfl⟩
    have top : (Φc w0).re = I.modulus := (hc.edge _ w0m).1 (by rw [hw0, ofReal_re])
    obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (hc.cont w0 w0m) (I.modulus - R) (sub_pos.2 Rm)
    set e : ℝ := min (δ / 2) (J.modulus / 2) with he
    have e0 : 0 < e := lt_min (by linarith) (by linarith)
    have e1 : e ≤ δ / 2 := min_le_left _ _
    have e2 : e ≤ J.modulus / 2 := min_le_right _ _
    set x : ℂ := ((J.modulus - e : ℝ) : ℂ) with hx
    have xo : x ∈ strip J.modulus := by
      show x.re ∈ Ioo 0 J.modulus
      rw [hx, ofReal_re]; exact ⟨by linarith, by linarith⟩
    have xc : x ∈ closedStrip J.modulus := ⟨xo.1.le, xo.2.le⟩
    have dx : dist x w0 < δ := by
      have : x - w0 = ((-e : ℝ) : ℂ) := by rw [hx, hw0]; push_cast; ring
      rw [dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos e0]
      linarith
    have near := hδ xc dx
    have re : |(Φc x).re - I.modulus| < I.modulus - R := by
      rw [← top, ← Complex.sub_re]
      refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
      rw [← dist_eq_norm]
      rw [top]
      exact near
    have eq : Φc x = Φ x := hc.eq xo
    refine ⟨x, xo, ?_, (hg.reads.2.1 x xo).1.2⟩
    have := (abs_lt.1 re).1
    rw [← eq]
    linarith
  obtain ⟨x, xo, hxS⟩ := meet
  have q : J.logPoint x ∈ V := ⟨Φ x, hxS, (hg.reads.2.1 x xo).2⟩
  have qc : J.logPoint x ∈ connectedComponentIn J.stub.traceᶜ pole := not_not.1 (sJ.mem x xo).2
  have all : V ⊆ connectedComponentIn J.stub.traceᶜ pole := by
    have := Vc.subset_connectedComponentIn q Vd
    rwa [← connectedComponentIn_eq qc] at this
  have mem : I.logPoint z ∈ V := ⟨z, hz, rfl⟩
  refine ⟨?_, fun h => h (all mem)⟩
  rw [hg.outer]
  exact (inI z hz).1

theorem lineFinite_of {I : AnnularCut} {B : Curve} (h : B.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) : LineFinite B := by
  intro t ht
  rcases h ⟨t, ht, rfl⟩ with (⟨z, -, e⟩ | ⟨z, -, e⟩) | ⟨z, -, e⟩ <;> (rw [← e]; rfl)

/-- `PocketBefore` from `PassForce`: line 2 is simple, so it passes through the point only once. -/
theorem pocketBefore_of (h : PassForce) : PocketBefore := by
  intro I J A B G T Φ Φc hg hc h2 hB hord _ _ _ Btr T₀ hT₀ eT t ht
  obtain ⟨T₁, hT₁, e1, before⟩ := h I J A B G T Φ Φc hg hc h2 hB hord (lineFinite_of Btr)
  have : T₀ = T₁ := h2.simple ⟨hT₀.1, hT₀.2.le⟩ ⟨hT₁.1, hT₁.2.le⟩ (eT.trans e1.symm)
  subst this
  exact before t ht

/-- `PocketLow` from `PocketBefore`. -/
theorem pocketLow_of (hP : PocketBefore) : PocketLow := by
  intro I J A B G T Φ Φc hg hc h2 hB hord Bs Bst Bf Btr T₀ hT₀ eT t ht
  obtain ⟨αc, -, -, α0, hre, -⟩ := line_facts I J A T hg.markI hg.line hg.time hg.stub
  obtain ⟨um, hum, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (Complex.continuous_re.comp_continuousOn αc)
  set R : ℝ := (value ((A.part 0 T).run um)).re with hR
  have hmaxR : ∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ≤ R := fun u hu => hmax hu
  have R0 : 0 ≤ R := (hre um hum).1
  refine ⟨um, hum, ?_⟩
  rw [← hR]
  rcases ht.2.lt_or_eq with hlt | heq
  swap
  · rw [heq, eT]
    show (Φc (J.force * Complex.I)).re ≤ R
    rcases base_low hg hc J.force with h0 | ⟨u, hu, eu⟩
    · rw [h0]; exact R0
    · rw [eu]; exact hmaxR u hu
  by_contra hgt
  rw [not_le] at hgt
  have tI : t ∈ unitInterval := ⟨ht.1, ht.2.trans hT₀.2.le⟩
  have t1 : t < 1 := hlt.trans hT₀.2
  have lt : (value (G.run t)).re < I.modulus := by
    have mem : G.run t ∈ G.trace := mem_image_of_mem _ tI
    rcases h2.trace mem with (⟨v, hv, ev⟩ | ⟨v, hv, ev⟩) | h1
    · rw [← ev]; exact hv.2
    · rw [← ev]
      show v.re < I.modulus
      rw [hv]; exact hg.markI.2.2.2.1
    · have le : G.firstTime I.oneEdge ≤ t :=
        csInf_le ⟨0, fun x hx => by
          rcases hx with rfl | hx
          · exact zero_le_one
          · exact hx.1.1⟩ (mem_insert_of_mem _ ⟨tI, h1⟩)
      rw [h2.first] at le
      exact absurd le (not_le.2 t1)
  exact hP I J A B G T Φ Φc hg hc h2 hB hord Bs Bst Bf Btr T₀ hT₀ eT t ⟨ht.1, hlt⟩
    (high_region hg hc R0 (hre um hum).2 hmaxR ⟨hgt, lt⟩)

/-- What is left of `PassForce`: the point at which line 2 first enters the region of `J` is the point of the force mark,
where that point lies on a translate of the grown piece. -/
def EntryAtForce : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    (∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (J.force * Complex.I)) →
    ∀ T₀ ∈ Ico (0 : ℝ) 1, (∀ t ∈ Ico (0 : ℝ) T₀, I.logPoint (value (G.run t)) ∉ J.region) →
      T₀ ∈ closure {t ∈ Ico T₀ 1 | I.logPoint (value (G.run t)) ∈ J.region} →
      G.run T₀ = pt (Φc (J.force * Complex.I))

/-- Line 2 does enter the region of `J`, so it has a first such time. -/
theorem passForceOnPiece_of (h : EntryAtForce) : PassForceOnPiece := by
  intro I J A B G T Φ Φc hg hc h2 hB hord hfin hline
  obtain ⟨αc, -, -, -, hre, -⟩ := line_facts I J A T hg.markI hg.line hg.time hg.stub
  obtain ⟨um, hum, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (Complex.continuous_re.comp_continuousOn αc)
  set R : ℝ := (value ((A.part 0 T).run um)).re with hR
  have hmaxR : ∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ≤ R := fun u hu => hmax hu
  have R0 : 0 ≤ R := (hre um hum).1
  have Rm : R < I.modulus := (hre um hum).2
  have gfin : ∀ t ∈ Icc (0 : ℝ) 1, G.run t = pt (value (G.run t)) := lineFinite_of h2.trace
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have vc : ContinuousWithinAt (fun t => value (G.run t)) (Icc 0 1) 1 := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt : Tendsto G.run (𝓝[Icc 0 1] 1) (𝓝 (G.run 1)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run G).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [gfin 1 one] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => gfin s hs)
  have end_ : (value (G.run 1)).re = I.modulus := by
    obtain ⟨z, hz, e⟩ := h2.finish
    have e' : G.run 1 = pt z := e.symm
    rw [e']; exact hz
  set E : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ I.logPoint (value (G.run t)) ∈ J.region} with hE
  have Ene : E.Nonempty := by
    have near : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), R < (value (G.run t)).re :=
      (Complex.continuous_re.tendsto _ |>.comp vc).eventually_const_lt (by rw [end_]; exact Rm)
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhdsWithin_iff.1 near
    set t : ℝ := 1 - min (r / 2) (1 / 2) with ht
    have m0 : 0 < min (r / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
    have m1 : min (r / 2) (1 / 2 : ℝ) ≤ r / 2 := min_le_left _ _
    have m2 : min (r / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
    have t0 : 0 ≤ t := by rw [ht]; linarith
    have t1 : t < 1 := by rw [ht]; linarith
    have tI : t ∈ unitInterval := ⟨t0, t1.le⟩
    have high : R < (value (G.run t)).re := by
      refine hr ⟨?_, tI⟩
      rw [Metric.mem_ball, Real.dist_eq, ht, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have lt : (value (G.run t)).re < I.modulus := by
      have mem : G.run t ∈ G.trace := mem_image_of_mem _ tI
      rcases h2.trace mem with (⟨v, hv, ev⟩ | ⟨v, hv, ev⟩) | h1
      · rw [← ev]; exact hv.2
      · rw [← ev]
        show v.re < I.modulus
        rw [hv]; exact hg.markI.2.2.2.1
      · have le : G.firstTime I.oneEdge ≤ t :=
          csInf_le ⟨0, fun x hx => by
            rcases hx with rfl | hx
            · exact zero_le_one
            · exact hx.1.1⟩ (mem_insert_of_mem _ ⟨tI, h1⟩)
        rw [h2.first] at le
        exact absurd le (not_le.2 t1)
    exact ⟨t, ⟨t0, t1⟩, high_region hg hc R0 Rm hmaxR ⟨high, lt⟩⟩
  have Eb : BddBelow E := ⟨0, fun x hx => hx.1.1⟩
  set T₀ := sInf E with hT
  have T0 : 0 ≤ T₀ := le_csInf Ene fun x hx => hx.1.1
  have T1 : T₀ < 1 := by
    obtain ⟨x, hx⟩ := Ene
    exact (csInf_le Eb hx).trans_lt hx.1.2
  have before : ∀ t ∈ Ico (0 : ℝ) T₀, I.logPoint (value (G.run t)) ∉ J.region := fun t ht hm =>
    by
    have mem : t ∈ Ico (0 : ℝ) 1 ∧ I.logPoint (value (G.run t)) ∈ J.region := ⟨⟨ht.1, ht.2.trans T1⟩, hm⟩
    exact absurd (csInf_le Eb mem) (not_le.2 ht.2)
  have cl : T₀ ∈ closure {t ∈ Ico T₀ 1 | I.logPoint (value (G.run t)) ∈ J.region} := by
    have sub : E ⊆ {t ∈ Ico T₀ 1 | I.logPoint (value (G.run t)) ∈ J.region} := fun x hx => by
      have hx' : x ∈ Ico (0 : ℝ) 1 ∧ I.logPoint (value (G.run x)) ∈ J.region := hx
      exact ⟨⟨csInf_le Eb hx, hx'.1.2⟩, hx'.2⟩
    exact closure_mono sub (csInf_mem_closure Ene Eb)
  exact ⟨T₀, ⟨T0, T1⟩, h I J A B G T Φ Φc hg hc h2 hB hord hfin hline T₀ ⟨T0, T1⟩ before cl, before⟩

/-- **`TailDeep` from the parts.** -/
theorem tailDeep_of (p : PairParameters) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hO : OrderedReceived p) (hS : StoppedContinues p) (hs : XSide) (hE : EntryAtForce) (hSI : StaysImage)
    (hFR : ForceRead) : TailDeep p := by
  have hFP : ForceOnPiece := forceOnPiece_of hs hFR
  have hPF : PassForce := passForce_of (passForceOnPiece_of hE)
  have hP : PocketLow := pocketLow_of (pocketBefore_of hPF)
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
  obtain ⟨T₀, hT₀, eT, l, lc, l0, hl⟩ := tail_at hs (xcoverFin_of hPF hSI hFP) grown second hc A10 hord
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

