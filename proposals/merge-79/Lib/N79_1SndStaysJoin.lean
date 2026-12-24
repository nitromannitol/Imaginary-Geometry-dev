import IGBlueprint.Lib.N79_1SndStays

/-!
# The two open parts as plane topology

A point of the strip which is joined to the outer edge by a set missing the lifts of the grown piece is read in the new
region.  So it is enough to give such a set for the points of the two parts.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Stays

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open InteractingSLE.Foundations.Schoenflies InteractingSLE.Foundations.ThetaCurve
open scoped Real Classical
open IGBlueprint.Root79Pass

/-- `z` is joined to the outer edge of the strip by a set which meets no lift of the grown piece `B`. -/
def Joins (I : AnnularCut) (B : Curve) (z : ℂ) : Prop :=
  ∃ C : Set ℂ, IsPreconnected C ∧ z ∈ C ∧ C ⊆ strip I.modulus ∧
    (∀ w ∈ C, ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, w ≠ value (B.run u) + n * τ) ∧
    ∀ M < I.modulus, ∃ w ∈ C, M < w.re

/-- Such a point is read in the new region. -/
theorem joins_mem {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc)
    {z : ℂ} (h : Joins I (A.part 0 T) z) : I.logPoint z ∈ J.region := by
  have sI := strip_facts I g.markI
  have sJ := strip_facts J g.markJ
  have hr := g.reads
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨-, -, -, -, hre, -, -, htr, -, -⟩ := line_facts I J A T g.markI g.line g.time g.stub
  set B := A.part 0 T with hB
  obtain ⟨C, Cc, zC, Cs, Coff, Cedge⟩ := h
  set S : Set ℂ := {w | w ∈ strip I.modulus ∧ I.logPoint w ∈ J.region} with hS
  have so : IsOpen (strip I.modulus) := isOpen_Ioo.preimage Complex.continuous_re
  have Sopen : IsOpen S := by
    have ro : IsOpen J.region := g.markJ.2.2.2.2.1.1.2.1.1
    have c : ContinuousOn I.logPoint (strip I.modulus) :=
      sI.cont.mono fun w hw => ⟨hw.1.le, hw.2.le⟩
    exact c.isOpen_inter_preimage so ro
  have inS : ∀ w ∈ strip J.modulus, Φ w ∈ S := fun w hw => by
    have m := hr.2.1 w hw
    exact ⟨m.1, by rw [m.2]; exact sJ.mem w hw⟩
  have sub : strip J.modulus ⊆ closedStrip J.modulus := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have clJ : closure (strip J.modulus) ⊆ closedStrip J.modulus :=
    closure_minimal sub (isClosed_Icc.preimage Complex.continuous_re)
  have clJ' : closedStrip J.modulus ⊆ closure (strip J.modulus) := by
    intro w hw
    have e : strip J.modulus = re ⁻¹' Ioo 0 J.modulus := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo mJ.ne]
    exact hw
  -- the continuation commutes with the shift on the inner edge
  have per : ∀ (n : ℤ), ∀ w ∈ closedStrip J.modulus, Φc (w + n * τ) = Φc w + n * τ := by
    intro n
    have mv : ∀ w ∈ closedStrip J.modulus, w + n * τ ∈ closedStrip J.modulus := by
      intro w hw
      have : (w + n * τ).re = w.re := by simp [τ]
      show (w + n * τ).re ∈ Icc 0 J.modulus
      rw [this]; exact hw
    have e : EqOn (fun w => Φc (w + n * τ)) (fun w => Φc w + n * τ) (strip J.modulus) := by
      intro w hw
      show Φc (w + n * τ) = Φc w + n * τ
      rw [hc.eq (add_int_mem hw n), hc.eq hw, shift_one g hc w hw]
    exact e.of_subset_closure (hc.cont.comp (continuous_id.add continuous_const).continuousOn mv)
      (hc.cont.add continuousOn_const) sub clJ'
  -- the inner edge stays away from the outer edge
  obtain ⟨M1, M1lt, M1b⟩ : ∃ M1 < I.modulus, ∀ w : ℂ, w.re = 0 → (Φc w).re ≤ M1 := by
    have im : ∀ t : ℝ, (t : ℂ) * Complex.I ∈ closedStrip J.modulus := fun t => by
      have : ((t : ℂ) * Complex.I).re = 0 := by simp
      show ((t : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
      rw [this]; exact ⟨le_rfl, mJ.le⟩
    have c : ContinuousOn (fun t : ℝ => (Φc ((t : ℂ) * Complex.I)).re) (Icc 0 (2 * π)) :=
      Complex.continuous_re.comp_continuousOn
        (hc.cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn fun t _ => im t)
    obtain ⟨t0, -, max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by positivity)) c
    refine ⟨(Φc ((t0 : ℂ) * Complex.I)).re, ?_, ?_⟩
    · refine lt_of_le_of_ne (hc.maps _ (im t0)).2 fun e => ?_
      have h := (hc.edge _ (im t0)).2 e
      simp at h
      exact mJ.ne h
    · intro w w0
      set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
      have p2 : (0 : ℝ) < 2 * π := by positivity
      set s : ℝ := w.im - n * (2 * π) with hs
      have sm : s ∈ Icc 0 (2 * π) := by
        have h1 : (n : ℝ) * (2 * π) ≤ w.im := (le_div_iff₀ p2).1 (Int.floor_le _)
        have h2 : w.im < ((n : ℝ) + 1) * (2 * π) := (div_lt_iff₀ p2).1 (Int.lt_floor_add_one _)
        constructor <;> linarith
      have e : w = (s : ℂ) * Complex.I + n * τ := by
        apply Complex.ext
        · simp [w0, τ]
        · simp [hs, τ]
      have h := per n _ (im s)
      rw [← e] at h
      have : (Φc w).re = (Φc ((s : ℂ) * Complex.I)).re := by rw [h]; simp [τ]
      rw [this]
      exact max sm
  -- a connected set which misses the image of the inner edge and meets the read set is read
  have key : ∀ D : Set ℂ, IsPreconnected D → D ⊆ strip I.modulus →
      (∀ p ∈ D, ∀ w ∈ closedStrip J.modulus, w.re = 0 → Φc w ≠ p) → (D ∩ S).Nonempty → D ⊆ S := by
    intro D Dc Ds Dne ne
    refine Dc.subset_left_of_subset_union Sopen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun p hp => ?_) ne
    by_cases hcl : p ∈ closure S
    swap
    · exact Or.inr hcl
    left
    have Se : S ⊆ Φ '' strip J.modulus := by
      rintro q ⟨qo, qr⟩
      obtain ⟨w, hw, e⟩ := sJ.surj _ qr
      have m := hr.2.1 w hw
      have v : value (I.logPoint (Φ w)) = value (I.logPoint q) := by rw [m.2, e]
      obtain ⟨n, hn⟩ := (sI.inj (Φ w) m.1 q qo).1 v
      exact ⟨w + n * τ, add_int_mem hw n, by rw [shift_one g hc w hw, hn]⟩
    obtain ⟨q, qS, ql⟩ := mem_closure_iff_seq_limit.1 (closure_mono Se hcl)
    choose w ws we using qS
    have wq : (fun k => Φ (w k)) = q := funext we
    obtain ⟨M, hM⟩ := hc.near
    obtain ⟨K, hK⟩ := (Complex.continuous_im.tendsto p |>.comp ql).abs.bddAbove_range
    have bd : ∀ k, w k ∈ closedBall (0 : ℂ) (J.modulus + (K + M)) := by
      intro k
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
      · rw [abs_of_pos (ws k).1]; exact (ws k).2.le
      · have h1 : |(q k).im| ≤ K := hK ⟨k, rfl⟩
        have h2 := hM _ (sub (ws k))
        rw [hc.eq (ws k), we k] at h2
        have := abs_sub_abs_le_abs_sub (w k).im (q k).im
        rw [abs_sub_comm] at this
        linarith
    obtain ⟨w0, hw0, φ, φm, φl⟩ := tendsto_subseq_of_bounded isBounded_closedBall bd
    have w0c : w0 ∈ closedStrip J.modulus :=
      clJ (mem_closure_of_tendsto φl (Eventually.of_forall fun k => ws _))
    have lim : Tendsto (fun k => Φc (w (φ k))) atTop (𝓝 (Φc w0)) :=
      (hc.cont _ w0c).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨φl, Eventually.of_forall fun k => sub (ws _)⟩)
    have lim' : Tendsto (fun k => Φc (w (φ k))) atTop (𝓝 p) := by
      have : (fun k => Φc (w (φ k))) = q ∘ φ := funext fun k => by
        show Φc (w (φ k)) = q (φ k)
        rw [hc.eq (ws _), we]
      rw [this]
      exact ql.comp φm.tendsto_atTop
    have e : Φc w0 = p := tendsto_nhds_unique lim lim'
    have ps := Ds hp
    have n1 : w0.re ≠ J.modulus := fun h => by
      have := (hc.edge _ w0c).1 h
      rw [e] at this
      exact ps.2.ne this
    have n0 : w0.re ≠ 0 := fun h => Dne p hp w0 w0c h e
    have wi : w0 ∈ strip J.modulus := ⟨lt_of_le_of_ne w0c.1 n0.symm, lt_of_le_of_ne w0c.2 n1⟩
    rw [← e, hc.eq wi]
    exact inS _ wi
  -- the part of the strip next to the outer edge
  set H : Set ℂ := {w | w.re ∈ Ioo (max M1 0) I.modulus} with hH
  have Hs : H ⊆ strip I.modulus := fun w hw => ⟨(le_max_right _ _).trans_lt hw.1, hw.2⟩
  have m0 : max M1 0 < I.modulus := max_lt M1lt mI
  have HS : H ⊆ S := by
    refine key H ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected Hs ?_ ?_
    · intro p hp w _ w0 e
      have h := M1b w w0
      rw [e] at h
      exact absurd (h.trans (le_max_left _ 0)) (not_le.2 hp.1)
    · have xm : ((J.modulus : ℝ) : ℂ) ∈ closedStrip J.modulus := by
        show ((J.modulus : ℝ) : ℂ).re ∈ Icc 0 J.modulus
        rw [ofReal_re]; exact ⟨mJ.le, le_rfl⟩
      have re1 : (Φc (J.modulus : ℂ)).re = I.modulus := (hc.edge _ xm).1 (ofReal_re _)
      have ne : (𝓝[J.openStrip] ((J.modulus : ℝ) : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (clJ' xm)
      have ev : ∀ᶠ w in 𝓝[J.openStrip] ((J.modulus : ℝ) : ℂ), max M1 0 < (Φ w).re :=
        (Complex.continuous_re.tendsto _ |>.comp (closes_lim hc xm)).eventually
          (lt_mem_nhds (by rw [re1]; exact m0))
      obtain ⟨w, h1, h2⟩ := (ev.and eventually_mem_nhdsWithin).exists
      have s := inS w h2
      exact ⟨Φ w, ⟨h1, s.1.2⟩, s⟩
  have CS : C ⊆ S := by
    refine key C Cc Cs ?_ ?_
    · intro p hp w wc w0 e
      have ps := Cs hp
      have e1 : I.logPoint p = J.logPoint w := by rw [← e]; exact hc.comm w wc
      have h1 : I.logPoint p ∈ J.stub.trace := by rw [e1]; exact sJ.edge w w0
      have h2 : I.logPoint p ∈ I.region := sI.mem p ps
      have h3 : I.logPoint p ∉ I.stub.trace := fun h => h2.2 fun h' => connectedComponentIn_subset _ _ h' h
      rw [htr] at h1
      rcases h1 with h1 | ⟨u, hu, e2⟩
      · exact h3 h1
      have e2 : I.logPoint (value (B.run u)) = I.logPoint p := e2
      rcases (hre u hu).1.eq_or_lt with h0 | h0
      · exact h3 (e2 ▸ sI.edge _ h0.symm)
      · have us : value (B.run u) ∈ strip I.modulus := ⟨h0, (hre u hu).2⟩
        obtain ⟨n, hn⟩ := (sI.inj _ us p ps).1 (by rw [e2])
        exact Coff p hp u hu n hn
    · obtain ⟨w, wC, wM⟩ := Cedge _ m0
      exact ⟨w, wC, HS ⟨wM, (Cs wC).2⟩⟩
  exact (CS zC).2

/-- Conversely, a point of the strip which is read in the new region is so joined, so that nothing is lost. -/
theorem mem_joins {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc)
    {z : ℂ} (zs : z ∈ strip I.modulus) (zr : I.logPoint z ∈ J.region) : Joins I (A.part 0 T) z := by
  have sI := strip_facts I g.markI
  have hr := g.reads
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, htr, -, -⟩ := line_facts I J A T g.markI g.line g.time g.stub
  refine ⟨_, read_set g hc, ⟨zs, zr⟩, fun w hw => hw.1, fun w hw u hu n e => ?_, fun M hM => ?_⟩
  · have h1 : I.logPoint w ∈ J.stub.trace := by
      rw [htr]
      exact Or.inr ⟨u, hu, by rw [e, sI.per]⟩
    exact hw.2.2 fun h' => connectedComponentIn_subset _ _ h' h1
  · have xm : ((J.modulus : ℝ) : ℂ) ∈ closedStrip J.modulus := by
      show ((J.modulus : ℝ) : ℂ).re ∈ Icc 0 J.modulus
      rw [ofReal_re]; exact ⟨mJ.le, le_rfl⟩
    have re1 : (Φc (J.modulus : ℂ)).re = I.modulus := (hc.edge _ xm).1 (ofReal_re _)
    have ne : (𝓝[J.openStrip] ((J.modulus : ℝ) : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have e : J.openStrip = re ⁻¹' Ioo 0 J.modulus := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo mJ.ne]
      exact xm
    have ev : ∀ᶠ w in 𝓝[J.openStrip] ((J.modulus : ℝ) : ℂ), M < (Φ w).re :=
      (Complex.continuous_re.tendsto _ |>.comp (closes_lim hc xm)).eventually
        (lt_mem_nhds (by rw [re1]; exact hM))
    obtain ⟨w, h1, h2⟩ := (ev.and eventually_mem_nhdsWithin).exists
    have m := hr.2.1 w h2
    exact ⟨Φ w, ⟨m.1, by rw [m.2]; exact (strip_facts J g.markJ).mem w h2⟩, h1⟩

def NoPinchJoin : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    Φc (J.force * Complex.I) = I.force * Complex.I →
      ∀ z ∈ upSet (I.extendedLine B).pos, z ∈ downSet ((I.extendedLine B).translate 1).pos → z.re ∈ Ioo 0 I.modulus →
        Joins I (A.part 0 T) z

/-- Otherwise take two simple paths from the point `x` of the force mark, one going to `-i∞` below `a` or in the left
half plane below `x`, the other going to `+i∞` above `c` or in the left half plane above `x`.  Every point between the two
lines which is on the right of the path made of the two is read in the new region. -/
def RightOfCutJoin : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    Φc (J.force * Complex.I) ≠ I.force * Complex.I →
      ∀ (hm hp : ℝ → ℂ) (R : Set ℂ), Continuous hm → Continuous hp → InjOn hm (Iic 0) → InjOn hp (Iic 0) →
        hm 0 = Φc (J.force * Complex.I) → hp 0 = Φc (J.force * Complex.I) →
        (∀ t < (0 : ℝ), hm t ∈ downSet (I.extendedLine B).pos ∨
          ((hm t).re < 0 ∧ (hm t).im ≤ (Φc (J.force * Complex.I)).im ∧ (Φc (J.force * Complex.I)).im < I.force)) →
        (∀ t < (0 : ℝ), hp t ∈ upSet ((I.extendedLine B).translate 1).pos ∨
          ((hp t).re < 0 ∧ (Φc (J.force * Complex.I)).im ≤ (hp t).im ∧ I.force < (Φc (J.force * Complex.I)).im)) →
        (∃ C : ℝ, ∀ t ≤ (0 : ℝ), |(hm t).re| ≤ C ∧ |(hp t).re| ≤ C) →
        Tendsto (fun t => (hm t).im) atBot atBot → Tendsto (fun t => (hp t).im) atBot atTop →
        IsPreconnected R → (∀ t ≤ (0 : ℝ), hm t ∉ R ∧ hp t ∉ R) → (∃ C : ℝ, ∀ z : ℂ, C < z.re → z ∈ R) →
          ∀ z ∈ R, z ∈ upSet (I.extendedLine B).pos → z ∈ downSet ((I.extendedLine B).translate 1).pos →
            z.re ∈ Ioo 0 I.modulus → Joins I (A.part 0 T) z

theorem noPinch_of (h : NoPinchJoin) : NoPinch :=
  fun I J A B G T Φ Φc g hc h2 hB ho hfin hx z z1 z2 zs =>
    joins_mem g hc (h I J A B G T Φ Φc g hc h2 hB ho hfin hx z z1 z2 zs)

theorem rightOfCut_of (h : RightOfCutJoin) : RightOfCut :=
  by
  intro I J A B G T Φ Φc g hc h2 hB ho hfin hx hm hp R a b c d e f p q r s t u v w z z1 z2 z3 zs
  exact joins_mem g hc (h I J A B G T Φ Φc g hc h2 hB ho hfin hx hm hp R a b c d e f p q r s t u v w z z1 z2 z3 zs)

theorem staysImage_join (h1 : NoPinchJoin) (h2 : RightOfCutJoin) : StaysImage :=
  staysImage_of (noPinch_of h1) (rightOfCut_of h2)

end IGBlueprint.Root79Stays

#check @IGBlueprint.Root79Stays.staysImage_join
