import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N25_6TerminalRead
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N25_6TerminalWord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_4

/-- Equality of a complete simple crosscut with a reference prefix
gives the literal fresh-landing predicate at its receiving point. -/
theorem fresh_landing_of_simple_prefix {c d : Curve} {x : ℝ}
    (hc : c.Simple) (h0 : c.start=pt 0) (h1 : c.finish=realPt x)
    (hx : x≠0) (hH : c.openTrace⊆half) (hp : c.Prefix d) :
    FreshLanding d x := by
  obtain ⟨t,ht,he⟩:=hp
  have hscaled (u:unitInterval) : d.run (t*(u:ℝ))=c.run u := by
    have h:=congrArg Curve.rep he
    rw [N1_1.rep_part d ht] at h
    change d.run (N1_1.scaleI ⟨t,ht⟩ u)=c.run u
    rw [N1_2.run_eq_rep d (N1_1.scaleI ⟨t,ht⟩ u),N1_2.run_eq_rep c u]
    exact congrArg (fun p:RawCurve=>p u) h
  have hd0 : d.start=c.start:=by simpa [Curve.start] using hscaled 0
  have hdt : d.run t=realPt x:=by rw [←h1];simpa [Curve.finish] using hscaled 1
  have ht0 : 0<t := by
    refine lt_of_le_of_ne ht.1 (fun hh=>?_ )
    have hh' : realPt x=pt 0:=by rw [←hdt,←hh,←Curve.start,hd0,h0]
    exact hx (Complex.ofReal_injective (OnePoint.coe_injective hh'))
  have hOpen : d.run '' Ioo 0 t⊆half := by
    rintro _ ⟨v,hv,rfl⟩
    let u : unitInterval:=⟨v/t,(div_pos hv.1 ht0).le,(div_le_one ht0).2 hv.2.le⟩
    have heq:=hscaled u
    rw [show t*(u:ℝ)=v by dsimp [u];field_simp [ht0.ne']] at heq
    rw [heq]
    exact hH ⟨u,⟨div_pos hv.1 ht0,(div_lt_one ht0).2 hv.2⟩,rfl⟩
  refine ⟨0,t,le_rfl,ht0,ht.2,hdt,?_,he.symm ▸ hc,hOpen,?_⟩
  · rintro ⟨v,hv,hve⟩
    rcases hv.1.eq_or_lt with h|h
    · rw [←h,←Curve.start,hd0,h0] at hve
      exact hx (Complex.ofReal_injective (OnePoint.coe_injective hve.symm))
    · exact (N4_5B.realPt_mem_frontier x).2 (hve ▸ hOpen ⟨v,⟨h,hv.2⟩,rfl⟩)
  · refine Set.disjoint_left.2 ?_
    rintro y hy ⟨u,hu,rfl⟩
    have hu0 : u=0:=le_antisymm hu.2 hu.1
    rw [hu0,←Curve.start,hd0,h0] at hy
    exact (N4_5B.realPt_mem_frontier 0).2 (hOpen hy)

/-- Arbitrarily late matching proper prefixes already force a fresh
landing in the finite reference, since the canonical prefix operation
is continuous and the reference clock interval is compact. -/
theorem terminal_of_prefix_cuts {c d : Curve} (hc : c.Simple)
    (h0 : c.start=pt 0) (h1 : c.finish=realPt 1) (hH : c.openTrace⊆half)
    (hcuts : ∀ s∈Ioo (0:ℝ) 1,∃ t∈Ioo s 1,(c.part 0 t).Prefix d) :
    FreshLanding d 1 := by
  choose t ht hp using fun n=>hcuts (terminalFraction n) (terminalFraction_mem n)
  have hs : Tendsto terminalFraction atTop (𝓝 1) :=
    terminalFraction_tendsto.mono_right nhdsWithin_le_nhds
  have hT : Tendsto t atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds
    (fun n=>(ht n).1.le) (fun n=>(ht n).2.le)
  have hpre := prefix_limit hT hp
  rw [N1_1.part_zero_one] at hpre
  exact fresh_landing_of_simple_prefix hc h0 h1 one_ne_zero hH hpre

/-- Apply the fixed-target theorem on the actual field-graph path of
the finite reference word, carrying both exact terminal readings. -/
theorem terminal_reference_field {k hL hR a : ℝ} (hk : flowing k) :
    ∀ᵐ h∂(terminalWord k hL hR a).field k,
      FreshLanding (graphPath k (terminalWord k hL hR a) h) 1 →
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(a-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*a)/lam k-1 := by
  let w:=terminalWord k hL hR a
  have hw := terminalWord_ordered k hL hR a
  have hLaw:=hasLawOn_graphPath hk.1 hw
  have hTerm:=n4_3 k 1 w ⟨hk.1,hk.2.le⟩ hw
  have hread:=ae_of_ae_map hLaw.1 (hLaw.2.symm ▸ hTerm)
  filter_upwards [hread] with h hh hFresh
  exact terminalWord_transfer hk.1 (hh hFresh).2

end IGBlueprint.Lib.N25_6
