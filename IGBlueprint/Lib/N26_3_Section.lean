import IGBlueprint.Lib.N26_3_Types
import IGBlueprint.Lib.N2_3Restrict

/-! 26.3: the law of the field keeps the half-open period section in the plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem ae_section {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {p : Seed} {h : Ω → Fld b.U} (hfit : b.fits p) (hlaw : HasLawOn P h b.law) :
    ∀ᵐ ω ∂P, sectionOK b p.r (h ω) := by
  by_cases hU : b.U = ⊤
  swap
  · exact ae_of_all _ fun ω h' => absurd h' hU
  have hg : b.gauge = .turns p.r := hfit.2.2 hU
  have hr : 0 < p.r := by
    rcases hfit.1 with ⟨_, hne, _⟩ | ⟨_, _, hpl⟩
    · exact absurd hU hne
    · rw [hg] at hpl
      exact hpl
  have hne : (points b.U).Nonempty := hfit.2.1.nonempty
  have hlawae : ∀ᵐ g ∂b.law, g (unitTest b.U) ∈ Ico 0 p.r := by
    have hrep : ∀ x : ModField b.U p.r, x.rep (unitTest b.U) ∈ Ico 0 p.r := fun x => by
      have hx := (N25_2Pin.rep_spec hne hr x).2 hr.ne'
      rwa [abs_of_pos hr] at hx
    have htop : (points (⊤ : Window)).Nonempty := hU ▸ hne
    have hrepm : Measurable (fun h : WPField p.r => h.rep) := by
      intro s hs
      change MeasurableSet (reduceField p.r ⁻¹' ((fun h : WPField p.r => h.rep) ⁻¹' s))
      have e : reduceField p.r ⁻¹' ((fun h : WPField p.r => h.rep) ⁻¹' s) =
          N25_2Pin.canon (V := (⊤ : Window)) p.r ⁻¹' s := by
        ext g
        simp only [mem_preimage]
        rw [N25_2Pin.rep_reduce htop hr g]
      rw [e]
      exact N25_2Pin.measurable_canon p.r hs
    have hres : Measurable (restrictField (U := (⊤ : Window)) b.U) :=
      N2_3R.measurable_restrictField le_top
    have hF : Measurable (fun h : WPField p.r => (Gauge.turns p.r).localize b.U h.rep) :=
      (N25_2Pin.measurable_pin_turns hne hr).comp (hres.comp hrepm)
    have hS : MeasurableSet {g : Fld b.U | g (unitTest b.U) ∈ Ico 0 p.r} :=
      (LQGMetric.measurable_distOn_apply (unitTest b.U)) measurableSet_Ico
    have key : ∀ (μ : Measure (WPField p.r)) (F : WPField p.r → Fld b.U), Measurable F →
        (∀ a, F a (unitTest b.U) ∈ Ico 0 p.r) →
        ∀ᵐ g ∂μ.map F, g (unitTest b.U) ∈ Ico 0 p.r := by
      intro μ F hm hmem
      rw [ae_map_iff hm.aemeasurable hS]
      exact ae_of_all _ hmem
    unfold Background.law
    rw [if_pos hU, hg]
    unfold Gauge.planeLaw
    dsimp only
    exact key _ _ hF (fun h => hrep (reduceField p.r (restrictField b.U h.rep)))
  rw [← hlaw.2] at hlawae
  filter_upwards [ae_of_ae_map hlaw.1 hlawae] with ω hω _ using hω

end IGBlueprint.Lib.N26_3
