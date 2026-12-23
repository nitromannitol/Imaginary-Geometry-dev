import IGBlueprint.Lib.N19_3FinKidRead

/-!
# Node 19.3: the past of one word and the future of the other

`kidStep`: given an arc, the past of `w` is a chord in the gap of the arc and the future of its mate `v` at the reflected
arc is a chord in the reflected gap; in reflected charts their words are mates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.N19_1Rep
open IGBlueprint.Lib.N17_1Fin (gap_half)
open IGBlueprint.Lib.N17_3Fin (chart_spec)
open IGBlueprint.Lib.N16_1Fin (mob_dilation)

attribute [-instance] curveTopology

local notation "cl" => closure (half : Set Sph)

/-- A word read in one chart of a region can be read in any other chart with the same ends. -/
theorem to_other {K d : ℝ} {ρ : ℝ → ℝ} {D : Set ℝ} {f g : SphereMap} {U : Region} {x y : Sph} {v : Word} (hK : 0 < K)
    (hf : StripChart f U x y) (hg : StripChart g U x y) (hU : U ⊆ half) (h : Rd K d ρ D f v) :
    ∃ v', Rd K d ρ D g v' ∧ chordIn g K v' = chordIn f K v := by
  obtain ⟨β, hβ, he⟩ := N17_2Chart.stripChart_unique (fun h => not_pole_half (hU h)) hg hf
  have ht := N3_2.ae_trace hK h.fill.1.1
  have hdc : Continuous (dilation β) := N61_1.continuous_dilation hβ.ne'
  have hb := inv_pos.2 hβ
  have hid : EqOn ((f ∘ dilation β) ∘ dilation β⁻¹) f cl := fun z _ =>
    congrArg f (N16_1Fin.dilation_cancel hβ.ne' z)
  have hdc' : Continuous (dilation β⁻¹) := N61_1.continuous_dilation hb.ne'
  refine ⟨N61_1.wdil β⁻¹ v, (h.dil hβ).congr he.symm, ?_⟩
  rw [chordIn, chordIn, chord_dil hK h.fill.1.1 hb,
    inChart_congr (ae_inChart ht hdc'.continuousOn (mob_dilation hb).closed) he,
    inChart_comp ht hdc'.continuousOn (mob_dilation hb).closed
      (hf.1.1.2.comp hdc.continuousOn (mob_dilation hβ).closed), inChart_congr ht hid]

/-- **The past of `w` and the future of `v` have words which are mates, in reflected charts.** -/
theorem kidStep : KidStep := by
  intro K hK w v hM a ⟨p₀, q₀, hg, hfit⟩ ⟨p₁, q₁, hg', _⟩ μ ν _ hae hP ⟨v', hv', hν⟩
  have hK0 : 0 < K := by linarith
  have hl := hg.1.land
  have hl' := hg'.1.land
  have hpos := hg.1.pos hM.posL
  obtain ⟨C, hC⟩ := gaps_single hfit hpos
  have hCm : C ∈ gaps a := by rw [hC]; rfl
  obtain ⟨he, hle⟩ := gap_ends_one hl hpos hCm
  have hs : StripChart C.chart C.U pole (pt 0) := by have := chart_spec hCm.1; rwa [he, hle] at this
  have hU : C.U ⊆ half := gap_half hCm
  -- the past
  obtain ⟨u, hu, -, hlaw⟩ := hP.1 C hCm
  have hμ : μ = chordIn C.chart K u := by
    rw [← hlaw]
    refine Measure.map_id.symm.trans (Measure.map_congr ?_)
    filter_upwards [hae] with p hp
    exact (piece_all ⟨hl, hp.2.2.order⟩ hC).symm
  -- the future
  have hr := refl_strip hs hU
  rw [gap_mirror hl hl' hCm he, sm_zero, sm_pole] at hr
  obtain ⟨u', hu', hlaw'⟩ := to_other hK0 (gg_strip hl') hr (dom_half hl') hv'
  exact ⟨C.chart, C.U, u, u', hU, hs, mate_of_rd hK hM hu hu' hs hU, hμ, hν.trans hlaw'.symm⟩

end IGBlueprint.Lib.N19_3Fin
