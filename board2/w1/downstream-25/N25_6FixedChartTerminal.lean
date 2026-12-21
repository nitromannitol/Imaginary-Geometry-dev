import IGBlueprint.Lib.N25_6TerminalCommonField
import IGBlueprint.Lib.N25_6CommonDescent
import IGBlueprint.Lib.N25_6TerminalPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N5_4

/-- A fixed genuine two-ended comparison, together with its compact
graph transfer, forces the exact reference terminal inequalities on
the proper conditional sample. The chart-success predicate can be
arbitrary because the whole proper sample has countable codes. -/
theorem fixed_chart_terminal {U A : Window} (hAU : A≤U)
    {μ : Measure (MaxPair U)} [IsProbabilityMeasure μ]
    (hc : ∀ᵐ x∂μ,∀ j,x.1 j∈planeCont)
    {k hL hR a : ℝ} (hk : flowing k)
    {C : Corridor} {m : ℂ→ℝ}
    (hm : (μ.map Prod.snd).map (restrictField A)=gffLaw A m)
    (hfit : C.fits A) (hcmp : C.comparison A k (terminalWord k hL hR a) m)
    {Success : MaxPair U→Prop}
    (hGraph : ∀ P : Measure (MaxPair U×HField),IsProbabilityMeasure P→
      P.map Prod.fst=μ→P.map Prod.snd≪(terminalWord k hL hR a).field k→
      (∀ᵐ x∂P,coordField C.obs C.f C.a (chi k) (restrictField A x.1.2)=
        restrictField C.obs x.2)→
      ∀ᵐ x∂P,Success x.1→FreshLanding (graphPath k (terminalWord k hL hR a) x.2) 1) :
    ∀ᵐ x∂μ,Success x→
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(a-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*a)/lam k-1 := by
  obtain ⟨P,hP,hP₁,hP₂,hRead⟩:=terminal_common_observation hAU hm hfit hcmp
  letI := hP
  have hG:=hGraph P hP hP₁ hP₂ hRead
  have hT:=ae_of_ae_map (μ:=P) measurable_snd.aemeasurable
    (hP₂.ae_le (terminal_reference_field (hL:=hL) (hR:=hR) (a:=a) hk))
  apply ae_maxPair_of_common hP₁ hc
  filter_upwards [hG,hT] with x hx hTx hxS
  exact hTx (hx hxS)

/-- Countably many fixed eligible charts cover the landing tails
for one fixed past. A chart-independent terminal read identifies
the common full-turn normalization on their success events. -/
theorem terminal_of_countable_charts {X : Type} [MeasurableSpace X] {μ : Measure X}
    (k hL hR : ℝ) {a : X→ℝ} {Success : ℕ→X→Prop} {c : ℕ→ℝ}
    {Land : X→Prop}
    (hCover : ∀ᵐ x∂μ,Land x→∃ n,Success n x)
    (hEq : ∀ᵐ x∂μ,∀ n,Success n x→a x=c n)
    (hTerm : ∀ n,∀ᵐ x∂μ,Success n x→
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(c n-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*c n)/lam k-1) :
    ∀ᵐ x∂μ,Land x→
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(a x-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*a x)/lam k-1 := by
  filter_upwards [hCover,hEq,ae_all_iff.2 hTerm] with x hC hE hT hx
  obtain ⟨n,hn⟩:=hC hx
  rw [hE n hn]
  exact hT n hn

end IGBlueprint.Lib.N25_6
