import IGBlueprint.Lib.N7_4FinL

/-!
# Node 7.4: the joint law of the first and the second line

`PairLaw k s w e J`: the measure `J` on pairs of curves is carried by the good first chords and is described
in both orders of exposure. `disint`: integrals along a disintegration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Walk Cls Fit FRel Trav Last Facts EndMean shut realPt_inj realPt_mem
  mem_opp sign_opp sign_ne)
open IGBlueprint.Lib.N17_2Chart (aff)

/-- **Integrals along a disintegration.** -/
theorem disint {X Ω Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {ρ : Measure (X × Ω)}
    [IsFiniteMeasure ρ] {f : X × Ω → Z} (hf : Measurable f) {G : Set Z} (hG : MeasurableSet G)
    {Ψ : Z → ℝ≥0∞} (hΨ : AEMeasurable Ψ ((ρ.map f).restrict G)) :
    ∫⁻ z, Ψ z ∂(ρ.map f).restrict G =
      ∫⁻ x, ∫⁻ z, Ψ z ∂((ρ.condKernel x).map fun ω => f (x, ω)).restrict G ∂ρ.map Prod.fst := by
  obtain ⟨Φ, hΦ, hae⟩ := hΨ
  have h1 : ∀ᵐ p ∂ρ, f p ∈ G → Ψ (f p) = Φ (f p) :=
    ae_of_ae_map hf.aemeasurable ((ae_restrict_iff' hG).1 hae)
  have hρ : ρ = ρ.fst ⊗ₘ ρ.condKernel := (ρ.disintegrate ρ.condKernel).symm
  have h2 := h1
  rw [hρ] at h2
  have h3 := Measure.ae_ae_of_ae_compProd h2
  have hI : Measurable (G.indicator Φ) := hΦ.indicator hG
  rw [lintegral_congr_ae hae, ← lintegral_indicator hG, lintegral_map hI hf]
  conv_lhs => rw [hρ]
  refine (Measure.lintegral_compProd (hI.comp hf)).trans (lintegral_congr_ae ?_)
  filter_upwards [h3] with x hx
  have hfx : Measurable fun ω => f (x, ω) := hf.comp measurable_prodMk_left
  have h4 : ∀ᵐ z ∂((ρ.condKernel x).map fun ω => f (x, ω)).restrict G, Ψ z = Φ z :=
    (ae_restrict_iff' hG).2 (AeFactor.ae_map_of_ae (p := fun z => z ∈ G → Ψ z = Φ z) hfx hx)
  rw [lintegral_congr_ae h4, ← lintegral_indicator hG, lintegral_map hI hfx]
  rfl

variable {k : ℝ} {s : Side}

/-- The heights of the first line in the region beyond the second. -/
def hout (k : ℝ) (s : Side) (v : Word) (a : Stage) : ℝ → ℝ := fun y => rht k s v a y + -hh k s

/-- **The joint law of the first and the second line**, in both orders of exposure. -/
structure PairLaw (k : ℝ) (s : Side) (w : Word) (e : ℝ) (J : Measure (Curve × Curve)) : Prop where
  fin : IsFiniteMeasure J
  fst : ∃ J₁ : Curve → Measure Curve,
    (∀ Ψ : Curve × Curve → ℝ≥0∞, AEMeasurable Ψ J →
      ∫⁻ z, Ψ z ∂J = ∫⁻ c, ∫⁻ Y, Ψ (c, Y) ∂J₁ c ∂chordal k w) ∧
    ∀ᵐ c ∂chordal k w, (c ∉ Gd s → J₁ c = 0) ∧ (c ∈ Gd s → ∃ x₀, 0 ≤ s.sign * x₀ ∧
      (pk s c).chart (realPt x₀) = realPt e ∧
      J₁ c = (chordal k (wdOf k (hin k s w c) x₀)).map fun A => A.map ((pk s c).chart ∘ aff 1 x₀))
  snd : ∃ J₂ : Curve → Measure Curve, Measurable J₂ ∧ (∀ Y, J₂ Y univ ≤ 1) ∧
    (∀ Ψ : Curve × Curve → ℝ≥0∞, AEMeasurable Ψ J →
      ∫⁻ z, Ψ z ∂J = ∫⁻ Y, ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₂ Y ∂chordal k (oword k s w e)) ∧
    ∀ᵐ Y ∂chordal k (oword k s w e), J₂ Y = 0 ∨ ∃ a o, a.path = Y ∧ a ∈ N8_1Fin.Reg ∧ Fit s (oword k s w e) a ∧
      s.sign * o ≤ 0 ∧ rch s a (realPt o) = realPt (-e) ∧ (wdOf k (hout k s (oword k s w e) a) o).ready ∧
      J₂ Y = ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)).map
        fun m => m.map (aff 1 e ∘ rch s a ∘ aff 1 o)

/-- **The conditional law of the field beyond a stage.** -/
theorem ae_region (hk : ordinary k) {w : Word} (hw : w.ready) [IsFiniteMeasure (paired k w)] (s : Side) :
    ∀ᵐ c ∂chordal k w, ∃ a : Stage, a.path = c ∧ a ∈ N8_1Fin.Reg ∧ Facts w a ∧
      (∀ (D : Window) (m : ℂ → ℝ), EndMean k w a D m →
        LQGMetric.IsZBGFFProcess D (N4_5J.offProc D m) ((paired k w).condKernel c)) ∧
      (a.path.Simple → Disjoint a.path.trace s.opp.physicalRay → Fit s w a) := by
  obtain ⟨G, K₀, hG, hK, hmap, hae⟩ := N7_3Fin.region_law hk hw
  obtain ⟨K, hKm, hKe⟩ := N7_3Fin.exists_kernel_of_given hK
  have hfst := N15_6.paired_fst hk.1 hw.1
  have hc := N7_3Fin.cl_of_given hK (K := K) (ae_of_ae_map measurable_fst.aemeasurable hKe)
  have hd : paired k w = (paired k w).fst ⊗ₘ K := by
    refine Measure.ext fun A hA => ?_
    have h1 := hc.test (A.indicator 1) (measurable_one.indicator hA)
    rw [Measure.compProd_apply hA, Measure.fst, lintegral_map (Kernel.measurable_kernel_prodMk_left hA)
      measurable_fst, ← lintegral_indicator_one hA]
    refine h1.trans (lintegral_congr fun p => ?_)
    rw [show (fun c => A.indicator (1 : Curve × HField → ℝ≥0∞) (p.1, c)) =
      (Prod.mk p.1 ⁻¹' A).indicator 1 from rfl, lintegral_indicator_one (measurable_prodMk_left hA)]
  have hKc := eq_condKernel_of_measure_eq_compProd K hd
  have h3 := (N8_1Fin.ae_reg hk hw).and (ae_fit_off hk s hw)
  have hGm : Measurable fun p : Curve × HField => (G p.1, p.2) :=
    (hG.comp measurable_fst).prodMk measurable_snd
  have h2 : (chordal k w).map G = stageLaw k w := by
    rw [← hfst, Measure.map_map hG measurable_fst, ← N15_6.coupled_fst hk.1 hw.1, ← hmap,
      Measure.map_map measurable_fst hGm]
    rfl
  rw [← h2] at h3
  have h4 := ae_of_ae_map hG.aemeasurable h3
  rw [Measure.fst, hfst] at hKc
  rw [hfst] at hae hKe
  filter_upwards [hae, hKe, hKc, h4] with c h5 h6 h7 h8
  refine ⟨G c, h5.1, h8.1, h5.2.1, fun D m hD => ?_, h8.2⟩
  rw [← h7, ← h6]
  exact h5.2.2 D m hD

/-- The second line of a field, in the coordinate of the first. -/
def lin2 (k : ℝ) (s : Side) (w : Word) (e : ℝ) (h : HField) : Curve :=
  (graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))).map (aff 1 e)

theorem meas_lin2 (hk : 0 < k) (w : Word) (e : ℝ) : Measurable (lin2 k s w e) :=
  (N61_1.measurable_cmap (N17_2Chart.continuous_aff one_pos e)).comp
    ((meas_graph hk (N5_2.word_ordered _ _ _ _)).comp (measurable_up _ _))

/-- The joint law of the two lines on the good first chords. -/
def Jw (k : ℝ) (s : Side) (w : Word) (e : ℝ) : Measure (Curve × Curve) :=
  ((w.field k).map fun h => (graphPath k w h, lin2 k s w e h)).restrict (Prod.fst ⁻¹' Gd s)

theorem jw_fst (hk : 0 < k) {w : Word} (hw : w.ordered) (e : ℝ) :
    Jw k s w e = ((paired k w).map fun p => (p.1, lin2 k s w e p.2)).restrict (Prod.fst ⁻¹' Gd s) := by
  have h1 : Measurable fun h : HField => (graphPath k w h, h) := (meas_graph hk hw).prodMk measurable_id
  have h2 : Measurable fun p : Curve × HField => (p.1, lin2 k s w e p.2) :=
    measurable_fst.prodMk ((meas_lin2 hk w e).comp measurable_snd)
  unfold Jw
  rw [← graph_pair hk hw, Measure.map_map h2 h1]
  rfl

/-- The law of the second line, given a good first chord. -/
theorem inner_law (hk : ordinary k) (h41 : Local41 k) {w : Word} (hw : w.ready) {e : ℝ}
    (he : 0 < s.sign * e) (ho : (oword k s w e).ready) (hlow : Low k s w e) [IsFiniteMeasure (paired k w)] :
    ∀ᵐ c ∂chordal k w, c ∈ Gd s → ∃ x₀, 0 ≤ s.sign * x₀ ∧ (pk s c).chart (realPt x₀) = realPt e ∧
      ((paired k w).condKernel c).map (lin2 k s w e) =
        (chordal k (wdOf k (hin k s w c) x₀)).map fun A => A.map ((pk s c).chart ∘ aff 1 x₀) := by
  filter_upwards [ae_line' hk hw, inner_line hk h41 hw ho] with c hc hi hg
  have hq := side1_pk hc hg
  obtain ⟨x₀, hx, hx₀, hiR, hiC⟩ := inner_data hk he ho hlow hq
  obtain ⟨hm, hlaw, hY⟩ := hi hg.1 _ hq x₀ hx₀ hx hiR hiC
  refine ⟨x₀, hx.le, hx₀, ?_⟩
  have hE := emb_rel hq.emb x₀ e
  have hκ : ∀ p, aff 1 e (rel (pk s c).chart x₀ e p) = ((pk s c).chart ∘ aff 1 x₀) p := fun p => aff_undo e _
  have hcκ : ContinuousOn ((pk s c).chart ∘ aff 1 x₀) (closure half) :=
    hq.emb.cont.comp (N17_2Chart.continuous_aff one_pos _).continuousOn (N17_2Chart.mapsTo_aff one_pos _)
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  rw [show hin k s w c = fun y => (pk s c).pocketHeights w k y + hh k s from rfl, ← iword_eq hq.chord]
  have hL := ae_line' hk hiR
  have hAm : AEMeasurable (fun A : Curve => A.map ((pk s c).chart ∘ aff 1 x₀))
      (chordal k (iword hq.chord k s w x₀)) :=
    N17_2Chart.aemeasurable_map hcl hcκ (by filter_upwards [hL] with A hA using hA.sub)
  rw [← chordal_map hk.1 hiR.1, ← hlaw] at hAm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hAm (meas_graph hk.1 hiR.1).aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (hAm.comp_measurable (meas_graph hk.1 hiR.1)) hm.aemeasurable]
  have h1 := ae_line hk hiR
  rw [← hlaw] at h1
  refine Measure.map_congr ?_
  filter_upwards [hY, ae_of_ae_map hm.aemeasurable h1] with h hY h1
  show lin2 k s w e h = _
  unfold lin2
  rw [hY]
  refine (N17_2Chart.map_map hcl hcl h1.sub hE.cont hE.maps
    (N17_2Chart.continuous_aff one_pos e).continuousOn).trans ?_
  exact N17_2Chart.map_congr h1.sub fun p _ => hκ p

end IGBlueprint.Lib.N7_4Fin
