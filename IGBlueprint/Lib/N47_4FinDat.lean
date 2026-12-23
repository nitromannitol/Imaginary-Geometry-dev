import IGBlueprint.Lib.N47_4FinRec

/-!
# Node 47.4: the slit of a candidate as an observation of the field

`tip_dat`: the data of node 47.2 with the goodness of the skeleton. `exists_dat`: the same for the original field: the skeleton of the slit is a
function of one observation `X`, and given `X` the field at the tip has the law of its step data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N42_1Fin (Skel SSt Same Inv fib gfld gfld_live prob_law)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

variable {K : ℝ} {w : Word} {d : Candidate}

theorem tip_dat [StandardBorelSpace HField] [IsProbabilityMeasure (law0 d K w)] (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (_ : Nonempty C) (e : HField → C) (Φ : C → Skel) (γ : WordLog → C)
      (y : HField → HField) (W : HField → Curve × Curve) (p : C → Word × ℝ), Data K w d e Φ γ y W p ∧
        ∀ᵐ h ∂law0 d K w, SSt (dual K) ((d.profile K w).moved d.x) d.plan (Φ (e h)) := by
  have hk := dual_flowing hK
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hne : Nonempty C := ⟨e 0⟩
  have hG := slit_permits hK hw hd
  have hside : ∀ s : Side, ∀ᵐ h ∂law0 d K w, (run0 d K w h).state.done = false →
      ((run0 d K w h).stepMean (dual K)).permits (dual K) [foreverTurn s.θ s] :=
    fun s => hG.mono fun h h1 h2 => permits_mono (h1 h2) (side_sub s)
  have hW := (aem_walk hk (side_valid .left) hI (hside .left)).prodMk (aem_walk hk (side_valid .right) hI (hside .right))
  have hE := inv_live hI
  have hy := hI.mo.fld
  have hpm := hI.mo.w.prodMk hI.mo.last
  -- the word at the tip
  obtain ⟨p, hp, -, hpe⟩ := AeFactor.ae_factor (P := law0 d K w) hI.md hpm.measurable_mk (ψ := fun c => ((Φ c).w, (Φ c).l)) (by
    filter_upwards [hI.same, hpm.ae_eq_mk] with h a1 a2
    rw [← a2]
    exact Prod.ext a1.w a1.l)
  -- the end of the program
  classical
  obtain ⟨q, hq, hqe, -⟩ := AeFactor.ae_factor (P := law0 d K w) hI.md hI.mo.done.measurable_mk (ψ := fun c => (Φ c).done) (by
    filter_upwards [hI.same, hI.mo.done.ae_eq_mk] with h a1 a2
    rw [← a2]
    exact a1.done)
  have hml : NullMeasurableSet {c | (Φ c).done = false} ((law0 d K w).map e) := by
    refine ((hq (measurableSet_singleton false)).nullMeasurableSet (μ := (law0 d K w).map e)).congr ?_
    filter_upwards [hqe] with c a1
    refine propext ?_
    show q c = false ↔ (Φ c).done = false
    rw [a1]
  have hmt : NullMeasurableSet {h | (run0 d K w h).insideTip} (law0 d K w) := by
    have h1 := (aemeasurable_const (b := ())).prodMk hI.mo.past
    have h2 : AEMeasurable (fun h => ((run0 d K w h).state.past.finish, (run0 d K w h).log)) (law0 d K w) :=
      (N43_3Fin.measurable_finish.comp_aemeasurable hI.mo.past).prodMk hI.mo.log
    exact h2.nullMeasurableSet_preimage meas_tipSet
  have hyh : ∀ᵐ h ∂law0 d K w, (run0 d K w h).state.done = false → hy.mk _ h = (run0 d K w h).state.h := by
    filter_upwards [hy.ae_eq_mk] with h a1 a2
    rw [← a1]; exact gfld_live a2
  refine ⟨C, m1, m2, hne, e, Φ, γ, hy.mk _, hW.mk _, p, ⟨hI.md, hI.mγ, hy.measurable_mk, hW.measurable_mk, hp, hml, hmt, ?_, ?_⟩, hI.sst⟩
  · filter_upwards [hI.same, hI.read, hpe, hpm.ae_eq_mk, hyh, (ae_restrict_iff'₀ hE).1 hW.ae_eq_mk, hG] with h a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, by rw [← a3, ← a4], fun hl => ⟨a5 hl, (a6 hl).symm, a7 hl⟩⟩
  · have e1 := condDistrib_comp (μ := law0 d K w) hI.md.aemeasurable aemeasurable_id hy.measurable_mk
    have e1' := ae_of_ae_map hI.md.aemeasurable e1
    filter_upwards [e1', N21_1Pair.condDistrib_id_eq_condExpKernel (P := law0 d K w) hI.md, inv_fiber hk.1 hI, hI.same, hpe, hpm.ae_eq_mk,
      CondKernelAe.ae_ae_condExpKernel (m := observed e) hyh] with h a1 a2 a3 a4 a5 a6 a7 hl
    obtain ⟨b1, b2, b3, b4⟩ := a3 (a4.done.trans hl)
    simp only [Function.comp_id] at a1
    rw [a1, Kernel.map_apply _ hy.measurable_mk, a2, show tipB K (p (e h)) = (run0 d K w h).stepMean (dual K) by
      rw [← a5, ← a6]; rfl, ← b4]
    refine Measure.map_congr ?_
    filter_upwards [a7, b1] with h' c1 c2
    have c3 : (run0 d K w h').state.done = false := c2.done.trans hl
    rw [c1 c3, c2.h c3]; rfl

/-- The slit of a candidate as a function of one observation `X` of the field. -/
structure Dat (K : ℝ) (w : Word) (d : Candidate) {C : Type} [MeasurableSpace C] (X : HField → C) (Φ : C → Skel) (γ : WordLog → C)
    (W : HField → Curve × Curve) (p : C → Word × ℝ) : Prop where
  mX : Measurable X
  mγ : Measurable γ
  mW : Measurable W
  same : ∀ᵐ g ∂w.field K, Same (d.slit K w g) ((Φ (X g)).out (slitField d K g)) ∧ X g = γ (d.slit K w g).log ∧
    p (X g) = ((d.slit K w g).state.w, (d.slit K w g).state.last) ∧ ((d.slit K w g).state.done = false →
      W g = wks K ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h ∧ ((d.slit K w g).stepMean (dual K)).permits (dual K) tipPlan)
  sst : ∀ᵐ g ∂w.field K, SSt (dual K) ((d.profile K w).moved d.x) d.plan (Φ (X g))
  mt : NullMeasurableSet {g | d.available K w g} (w.field K)

/-- **The observation, with the law of the field at the tip in the fibres.** -/
theorem exists_dat [StandardBorelSpace HField] [Nonempty HField] [IsProbabilityMeasure (w.field K)] (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (_ : Nonempty C) (X : HField → C) (Φ : C → Skel) (γ : WordLog → C)
      (W : HField → Curve × Curve) (p : C → Word × ℝ), Dat K w d X Φ γ W p ∧
      ∀ᵐ g ∂w.field K, (Φ (X g)).done = false →
        (condDistrib id X (w.field K) (X g)).map (fun g' => (Φ (X g)).fld (slitField d K g')) = (tipB K (p (X g))).law := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hs, hsl⟩ := slit_law hK0 hw.1.1 d hd.1 hd.2.1
  have i4 : IsProbabilityMeasure (law0 d K w) := by
    show IsProbabilityMeasure ((d.profile K w).moved d.x).law
    rw [← hsl]; exact (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  obtain ⟨C, m1, m2, m3, e, Φ, γ, y, W, p, D, hsst⟩ := tip_dat (d := d) hK hw hd
  have hX : Measurable fun g => e (slitField d K g) := D.me.comp hs
  have hsame := slit_ae hK hw hd D.same
  refine ⟨C, m1, m2, m3, fun g => e (slitField d K g), Φ, γ, fun g => W (slitField d K g), p, ⟨hX, D.mγ, D.mW.comp hs, ?_, slit_ae hK hw hd hsst, ?_⟩, ?_⟩
  · filter_upwards [hsame] with g h1
    rw [slit_eq]
    exact ⟨h1.1, h1.2.1, h1.2.2.1, fun hl => (h1.2.2.2 hl).2⟩
  · have h1 := D.mt
    have e0 : law0 d K w = (w.field K).map (slitField d K) := hsl.symm
    rw [e0] at h1
    refine (h1.preimage ⟨hs, Measure.AbsolutelyContinuous.rfl⟩).congr (ae_of_all _ fun g => propext ?_)
    show (run0 d K w (slitField d K g)).insideTip ↔ (d.slit K w g).insideTip
    rw [slit_eq]
  · have e1 : condDistrib (fun g => y (slitField d K g)) (fun g => e (slitField d K g)) (w.field K) = condDistrib y e (law0 d K w) := by
      have h0 : (w.field K).map (fun g => (e (slitField d K g), y (slitField d K g))) = (law0 d K w).map fun h => (e h, y h) := by
        show _ = Measure.map _ ((d.profile K w).moved d.x).law
        rw [← hsl, Measure.map_map (D.me.prodMk D.my) hs]; rfl
      rw [condDistrib, condDistrib]
      have hc : ∀ (μ ν : Measure (C × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν], μ = ν → μ.condKernel = ν.condKernel := by
        rintro μ _ _ _ rfl; rfl
      exact hc _ _ h0
    have e2 := condDistrib_comp (μ := w.field K) (X := fun g => e (slitField d K g)) (Y := id) hX.aemeasurable aemeasurable_id (D.my.comp hs)
    have e3 := ae_of_ae_map hX.aemeasurable e2
    have h1 : ∀ᵐ g ∂w.field K, (Φ (e (slitField d K g))).done = false → y (slitField d K g) = (Φ (e (slitField d K g))).fld (slitField d K g) := by
      filter_upwards [hsame] with g h2 hl
      have h3 := h2.1.done.trans hl
      rw [(h2.2.2.2 h3).1]
      exact h2.1.h h3
    filter_upwards [e3, slit_ae hK hw hd D.law, fix_ae (P := w.field K) hX h1] with g a1 a2 a3 hl
    rw [← a2 hl, ← e1]
    have a4 : condDistrib (fun g => y (slitField d K g)) (fun g => e (slitField d K g)) (w.field K) (e (slitField d K g)) =
        ((condDistrib id (fun g => e (slitField d K g)) (w.field K)).map (y ∘ slitField d K)) (e (slitField d K g)) := a1
    rw [a4, Kernel.map_apply _ (D.my.comp hs)]
    refine Measure.map_congr ?_
    filter_upwards [a3] with g' b1
    have b2 := b1.2
    have b3 := b1.1
    show (Φ (e (slitField d K g))).fld (slitField d K g') = y (slitField d K g')
    rw [b2] at b3
    exact (b3 hl).symm

end IGBlueprint.Lib.N47_4Fin
