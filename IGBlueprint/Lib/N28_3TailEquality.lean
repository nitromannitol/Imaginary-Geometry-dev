import IGBlueprint.Lib.N28_3BorelRank
import IGBlueprint.Lib.N29_1TailShare
import IGBlueprint.Lib.N29_1Capacity

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- Equality of the upper sides sufficiently far to the right gives
identical trace membership there by taking their local boundaries. -/
theorem trace_eq_far_right {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (hfg : tailUpperIncluded f g) (hgf : tailUpperIncluded g f) :
    ∃ R : ℝ, ∀ z : ℂ, R < z.re → (z ∈ range f ↔ z ∈ range g) := by
  obtain ⟨a,ha⟩ := hfg
  obtain ⟨b,hb⟩ := hgf
  let R := max a b
  have hEq (z : ℂ) (hz : R < z.re) : z ∈ upSet f ↔ z ∈ upSet g :=
    ⟨ha z ((le_max_left _ _).trans_lt hz),hb z ((le_max_right _ _).trans_lt hz)⟩
  have hsub {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
      (he : ∀ z : ℂ, R < z.re → (z ∈ upSet f ↔ z ∈ upSet g))
      (z : ℂ) (hz : R < z.re) (hzf : z ∈ range f) : z ∈ range g := by
    obtain ⟨hfU,hfD,hfd,hfc,-,-,-,-⟩ := hf.sides
    obtain ⟨hgU,hgD,hgd,hgc,-,-,-,-⟩ := hg.sides
    have hzU : z ∉ upSet f := by
      intro h
      have hzC : z ∈ (range f)ᶜ := hfc ▸ (show z ∈ upSet f ∪ downSet f from Or.inl h)
      exact hzC hzf
    have hzU' : z ∉ upSet g := fun h => hzU ((he z hz).2 h)
    have hzcl : z ∈ closure (upSet g) := by
      refine mem_closure_iff.2 fun V hV hzV => ?_
      let O := V ∩ {w : ℂ | R < w.re}
      have ho : IsOpen O := hV.inter (isOpen_lt continuous_const Complex.continuous_re)
      obtain ⟨y,hyO,hyU⟩ := mem_closure_iff.1 (hf.subset_closure_sides hzf).1 O ho ⟨hzV,hz⟩
      exact ⟨y,hyO.1,(he y hyO.2).1 hyU⟩
    have hzD' : z ∉ downSet g := fun h => Set.disjoint_left.1 (hgd.closure_left hgD) hzcl h
    by_contra hn
    have hmem : z ∈ upSet g ∪ downSet g := hgc ▸ (show z ∈ (range g)ᶜ from hn)
    exact hzD' (hmem.resolve_left hzU')
  exact ⟨R,fun z hz => ⟨hsub hf hg hEq z hz,hsub hg hf (fun y hy => (hEq y hy).symm) z hz⟩⟩

/-- The real part of a proper line is bounded above on every past
capacity half-line. -/
theorem exists_re_bound_head {f : ℝ → ℂ} (hf : ProperLine f) (t : ℝ) :
    ∃ M : ℝ, ∀ s ≤ t, (f s).re ≤ M := by
  obtain ⟨T,hT⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_le_atBot (0 : ℝ)))
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image
    ((Complex.continuous_re.comp hf.cont).continuousOn : ContinuousOn (Complex.re ∘ f) (Icc T t))
  refine ⟨max M 0,fun s hs => ?_⟩
  rcases le_or_gt s T with h | h
  · exact (hT s h).trans (le_max_right _ _)
  · exact (hM (mem_image_of_mem (Complex.re ∘ f) ⟨h.le,hs⟩)).trans (le_max_left _ _)

/-- The equality case of the far-right comparison gives an increasing
onto correspondence of entire forward capacity rays, including every
remaining visit. -/
theorem exists_forward_match_of_tailUpper_eq {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (hfg : tailUpperIncluded f g) (hgf : tailUpperIncluded g f) :
    ∃ (s t : ℝ) (R : ℝ → ℝ), StrictMonoOn R (Ici s) ∧ R s = t ∧ SurjOn R (Ici s) (Ici t) ∧
      ∀ u ∈ Ici s, f u = g (R u) := by
  obtain ⟨B,hB⟩ := trace_eq_far_right hf hg hfg hgf
  obtain ⟨s,hs⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop B))
  let R := Function.invFun g ∘ f
  have hMap : MapsTo f (Ici s) (range g) := fun u hu =>
    (hB _ (hs u hu)).1 (mem_range_self u)
  have hpos (u : ℝ) (hu : u ∈ Ici s) : g (R u) = f u := Function.invFun_eq (hMap hu)
  have hRcont : ContinuousOn R (Ici s) := (continuousOn_time hg).comp hf.cont.continuousOn hMap
  have hRinj : InjOn R (Ici s) := by
    intro u hu v hv he
    exact hf.inj ((hpos u hu).symm.trans ((congrArg g he).trans (hpos v hv)))
  have hmono : StrictMonoOn R (Ici s) := by
    intro u hu v hv huv
    obtain ⟨M,hM⟩ := exists_re_bound_head hg (R s)
    obtain ⟨k,hk,hMk⟩ := ((eventually_ge_atTop v).and (hf.hi.eventually (eventually_gt_atTop M))).exists
    have hsk : s ≤ k := hv.trans hk
    have hRsk : R s ≤ R k := by
      by_contra hn
      exact (not_le_of_gt hMk) (by change (f k).re ≤ M; rw [← hpos k hsk]; exact hM _ (le_of_lt (lt_of_not_ge hn)))
    have hI : Icc s k ⊆ Ici s := Icc_subset_Ici_self
    have hmono' := ContinuousOn.strictMonoOn_of_injOn_Icc hsk hRsk (hRcont.mono hI) (hRinj.mono hI)
    exact hmono' ⟨hu,huv.le.trans hk⟩ ⟨hv,hk⟩ huv
  exact ⟨s,R s,R,hmono,rfl,surjOn_forward_match hf hg hRcont hmono rfl hpos,fun u hu => (hpos u hu).symm⟩

/-- Equality in the Borel logarithmic rank implies the actual frozen
shared-tail relation of the compactified plane rays. -/
theorem sameTail_of_equal_upper_rank {e d : PlaneRay} {f g : ℝ → ℂ}
    (he : e.generated) (hd : d.generated) (hf : ProperLine f) (hg : ProperLine g)
    (hef : ∀ t, Complex.exp (f t) = e.η t) (hdg : ∀ t, Complex.exp (g t) = d.η t)
    (hfg : tailUpperIncluded f g) (hgf : tailUpperIncluded g f) : e.path.sameTail d.path := by
  have hte : Tendsto e.η atTop (Bornology.cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.1
    exact (Real.tendsto_exp_atTop.comp hf.hi).congr fun t => by change Real.exp (f t).re = ‖e.η t‖; rw [← hef t,Complex.norm_exp]
  have htd : Tendsto d.η atTop (Bornology.cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.1
    exact (Real.tendsto_exp_atTop.comp hg.hi).congr fun t => by change Real.exp (g t).re = ‖d.η t‖; rw [← hdg t,Complex.norm_exp]
  obtain ⟨s,t,R,hmono,h0,hsurj,hpos⟩ := exists_forward_match_of_tailUpper_eq hf hg hfg hgf
  have hs : e.η s ≠ 0 := hef s ▸ Complex.exp_ne_zero (f s)
  have ht : d.η t ≠ 0 := hdg t ▸ Complex.exp_ne_zero (g t)
  exact common_tail_of_forward_match he hd hte htd hs ht hmono h0 hsurj
    (fun r hr => by rw [← hef r,← hdg (R r),hpos r hr])

end IGBlueprint.Lib.N28_3
