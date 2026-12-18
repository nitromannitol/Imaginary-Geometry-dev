import IGBlueprint.Lib.N29_1RestartTruncated
import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.RMkStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint LQGMetric

abbrev ExteriorRecord := ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord

def reciprocalWordSet (ρ : ℝ) : Set CircleWord :=
  {a | a.data[1]? = none ∧ a.data[0]? ∈ (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ,1)})}

theorem measurableSet_reciprocalWordSet (ρ : ℝ) : MeasurableSet (reciprocalWordSet ρ) := by
  show MeasurableSet ((fun a : CircleWord => a.data[1]?) ⁻¹' {none} ∩
    (fun a : CircleWord => a.data[0]?) ⁻¹' (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ,1)}))
  refine ((RMk.measurable_getElem 1) ?_).inter ((RMk.measurable_getElem 0) ?_)
  · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, ?_, rfl⟩)
    exact measurable_snd (measurableSet_singleton _)

theorem eq_reciprocal_of_mem {ρ : ℝ} {a : CircleWord} (h : a ∈ reciprocalWordSet ρ) :
    a = CircleWord.reciprocal a.w (RMk.headV a) ρ := by
  obtain ⟨h1,⟨p,hp,h0⟩⟩ := h
  rcases a with ⟨w,l⟩
  rcases l with _ | ⟨p',_ | ⟨p'',l⟩⟩
  · simp at h0
  · simp only [List.getElem?_cons_zero,Option.some.injEq] at h0
    subst h0
    obtain ⟨v,ρ',k⟩ := p
    have hp' : (ρ',k) = (ρ,1) := hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
    rfl
  · simp at h1

/-- At a deterministic entrance cut the punctured quotient field has the
conditional marginal obtained from the absolute Dirichlet disk restart. -/
theorem entrance_disk_restart {p : Seed} (hp : p.good) (t : ℝ) :
    ∃ K : ExteriorRecord → Measure (ModField punctured p.r),
      Given (entrance p) (fun x => x.1.record p.ρ t) (fun x => x.1.rechart p t x.2) K ∧
      ∀ᵐ z ∂(entrance p).map (fun x => x.1.record p.ρ t),
        z.2.2 ∈ reciprocalWordSet p.ρ ∧
        GFF (gffLaw dWin (z.2.2.harmonic p.q p.C)) id (z.2.2.harmonic p.q p.C) ∧
        K z = (gffLaw dWin (z.2.2.harmonic p.q p.C)).map (reduceField p.r ∘ restrictField punctured) := by
  obtain ⟨L,hL,hG⟩ := (N24_5.isEntrance hp).2.2.2
  have hgiven := hG (fun _ => t) (N21_3.recordStop_const (entrance p) t)
  let K := fun z : ExteriorRecord => ((L z.2.2).map (diskReduction p.r)).map Prod.snd
  refine ⟨K,N29_2.given_comp_output hgiven measurable_snd,?_⟩
  have hm (a : CircleWord) : Measurable (diskReduction p.r : DiskPair → Radial × ModField punctured p.r) := by
    have hsub : punctured ≤ dWin := by
      change interior (D \ {0}) ⊆ interior D
      exact interior_mono diff_subset
    exact measurable_fst.prodMk (((show Measurable (reduceField (U := punctured) p.r) from fun _ h => h).comp
      (N25_2.measurable_restrictField hsub)).comp measurable_snd)
  have hseq : Measurable fun z : ExteriorRecord => z.2.2 := measurable_snd.comp measurable_snd
  let A := {z : ExteriorRecord | z.2.2 ∈ reciprocalWordSet p.ρ ∧
    RMk.headV z.2.2+fullTurn-z.2.2.w ∈ Icc 0 fullTurn}
  have hA : MeasurableSet A := ((measurableSet_reciprocalWordSet p.ρ).preimage hseq).inter
    (isClosed_Icc.measurableSet.preimage (((RMk.measurable_headV.comp hseq).add_const _).sub (RMk.measurable_cw.comp hseq)))
  have hAE : ∀ᵐ z ∂(entrance p).map (fun x => x.1.record p.ρ t), z ∈ A := by
    apply (ae_map_iff hgiven.1 hA).2
    filter_upwards [(N24_5.isEntrance hp).2.2.1] with x hx
    have hX := (hx.2 t).1.2.2.2 t le_rfl |>.1
    refine ⟨⟨rfl,⟨(x.1.v t,p.ρ,1),rfl,rfl⟩⟩,?_⟩
    change x.1.v t+fullTurn-x.1.w t ∈ Icc 0 fullTurn
    unfold PlaneRay.v
    exact ⟨by linarith [hX.2],by linarith [hX.1]⟩
  filter_upwards [hAE] with z hz
  have hz1 := eq_reciprocal_of_mem hz.1
  have ho : z.2.2.ordered := by
    rw [hz1]
    constructor
    · intro i j hij
      have h : i = j := @Subsingleton.elim (Fin 1) inferInstance i j
      rw [h]
    · intro i
      have h : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
      subst i
      change RMk.headV z.2.2 + 2*π*((1 : ℤ) : ℝ)-z.2.2.w ∈ _
      simpa [fullTurn] using hz.2
  have hD : points dWin = D := Metric.isOpen_ball.interior_eq
  have hAd : ZBAdmissible dWin := zbAdmissible_of_isBounded (by change Bornology.IsBounded (points dWin); rw [hD]; exact Metric.isBounded_ball)
  have hc : ContinuousOn (z.2.2.harmonic p.q p.C) (points dWin) := by
    rw [hD]
    exact (N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn
  refine ⟨hz.1,N25_2.gff_gffLaw hAd (hc.locallyIntegrableOn dWin.isOpen.measurableSet),?_⟩
  have hsub : punctured ≤ dWin := interior_mono diff_subset
  have hmap : Measurable (reduceField p.r ∘ (restrictField (U := dWin) punctured)) :=
    (show Measurable (reduceField (U := punctured) p.r) from fun _ h => h).comp (N25_2.measurable_restrictField hsub)
  have he := (hL.2 z.2.2 ho).1.2
  change (L z.2.2).map Prod.snd = _ at he
  dsimp only [K]
  rw [Measure.map_map measurable_snd (hm z.2.2),← he,Measure.map_map hmap measurable_snd]
  rfl

end IGBlueprint.Lib.N29_1
