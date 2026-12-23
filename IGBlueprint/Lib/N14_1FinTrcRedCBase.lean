import IGBlueprint.Lib.N14_1FinTrcRedCDefs
import IGBlueprint.Lib.N77_3FinFac

/-!
# Node 11.4 for models without returns: general lemmas for the assembly of a stroke

* `lowD_good`, `lowD_law`, `lawL_chord`: the chord of the left curve in the picture of the lower window.
* `law_shift`: the law after the change to the upper picture; `complete_restrict`: the completed law of a tube as a restriction.
* `compProd_left`, `compProd_right`: restriction of the first and image of the second coordinate of a composition product.
* `measurableSet_recOK`, `topV_closed`, `w_topV`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Kernels -/

section
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem compProd_left (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ] {A : Set X} (hA : MeasurableSet A) :
    (μ ⊗ₘ κ).restrict (Prod.fst ⁻¹' A) = μ.restrict A ⊗ₘ κ := by
  ext S hS
  rw [Measure.restrict_apply hS, Measure.compProd_apply (hS.inter (measurable_fst hA)), Measure.compProd_apply hS,
    ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]; congr 1; ext y; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' A) = ∅ := by ext y; exact ⟨fun h => hx h.2, fun h => h.elim⟩
    rw [this, measure_empty]

theorem compProd_right (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ] {f : Y → Z} (hf : Measurable f) :
    (μ ⊗ₘ κ).map (fun p => (p.1, f p.2)) = μ ⊗ₘ κ.map f := by
  have hm : Measurable fun p : X × Y => (p.1, f p.2) := measurable_fst.prodMk (hf.comp measurable_snd)
  ext S hS
  rw [Measure.map_apply hm hS, Measure.compProd_apply (hm hS), Measure.compProd_apply hS]
  refine lintegral_congr fun x => ?_
  rw [Kernel.map_apply' _ hf _ (measurable_prodMk_left hS)]
  rfl

end

/-! ### The chord in the lower picture -/

theorem dl_homeo (h : ℝ) : ∃ Φ : Sph ≃ₜ Sph, ⇑Φ = dilation (Real.exp (-h)) := by
  have e : ∀ h p, N10_9Fin.dl (-h) (N10_9Fin.dl h p) = p := N10_9Fin.dl_neg
  refine ⟨⟨⟨N10_9Fin.dl h, N10_9Fin.dl (-h), e h, fun p => ?_⟩, N10_9Fin.dil_cont h, N10_9Fin.dil_cont (-h)⟩, rfl⟩
  have := e (-h) p; rwa [neg_neg] at this

theorem extended_dil {f : SphereMap} {U : Region} (h : ℝ) (hf : Extended f half U) :
    Extended (dilation (Real.exp (-h)) ∘ f) half (dilation (Real.exp (-h)) '' U) := by
  obtain ⟨Φ, hΦ⟩ := dl_homeo h
  rw [← hΦ]
  refine N77_3Fin.Sup.ext_post hf Φ fun w _ => ?_
  show DifferentiableAt ℂ _ w
  rw [hΦ]
  change DifferentiableAt ℂ (fun z : ℂ => ((Real.exp (-h) : ℝ) : ℂ) * z) w
  exact differentiableAt_id.const_mul _

variable {w : Word} {n : ℕ} {y : Curve} {k : ℝ}

theorem betweenL_good (hw : w.legal) (hy : Rgt y) :
    (⟨sw .left w (betweenChart (alongRay .left) y), betweenChart (alongRay .left) y⟩ : ChordData).good ∧
      (sw .left w (betweenChart (alongRay .left) y)).legal := by
  have hc := cfg_left hy
  obtain ⟨V, hV⟩ := hc.strip
  obtain ⟨hl, -⟩ := sw_spec (s := .left) hV hc.wall hw
  refine ⟨⟨N6_3Fin.ready_of_cum hl.1 fun s => hl.2 s 0 le_rfl, ?_, ?_⟩, hl⟩
  · show Extended _ half (_ '' half)
    rw [hV.1.1.1.2.2.1.image_eq]; exact hV.1.1
  · rintro _ ⟨p, hp, rfl⟩; exact hc.up hp

theorem dil_half (h : ℝ) {p : Sph} (hp : p ∈ half) : dilation (Real.exp (-h)) p ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hp
  refine ⟨((Real.exp (-h) : ℝ) : ℂ) * z, ?_, rfl⟩
  show 0 < (((Real.exp (-h) : ℝ) : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos (Real.exp_pos _) hz

theorem lowD_good (hw : w.legal) (hy : Rgt y) : (lowD w n y).good ∧ (lowD w n y).w.legal := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := betweenL_good hw hy
  refine ⟨⟨h1, ?_, ?_⟩, h4⟩
  · have := extended_dil (lev n .bottom) h2
    unfold ChordData.region at this ⊢
    rwa [← image_comp] at this
  · rintro _ ⟨p, hp, rfl⟩; exact dil_half _ (h3 ⟨p, hp, rfl⟩)

/-- The law of a chord after a dilation of the picture. -/
theorem law_dil (hk : ordinary k) {d : ChordData} (hd : d.good) (h : ℝ) :
    (d.law k).map (moveHeight h) = (⟨d.w, dilation (Real.exp (-h)) ∘ d.f⟩ : ChordData).law k := by
  have hs := N11_3Fin.ae_trace_half hk hd.1
  have hc := hd.2.1.2
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) := N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hc hs
  show ((chordal k d.w).map fun c => c.map d.f).map (moveHeight h) = (chordal k d.w).map fun c => c.map (dilation (Real.exp (-h)) ∘ d.f)
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_moveHeight h).aemeasurable hfm]
  refine Measure.map_congr ?_
  filter_upwards [hs] with c h1
  exact N17_2Chart.map_map (K := closure half) (L := univ) N11_1FinFin.half_compact isCompact_univ h1 hc
    (mapsTo_univ _ _) (N10_9Fin.dil_cont h).continuousOn

theorem lowD_law (hk : ordinary k) (hw : w.legal) (hy : Rgt y) : (lawL k w y).map (cen n .bottom) = (lowD w n y).law k :=
  law_dil hk (betweenL_good hw hy).1 _

/-- **The left curve given the right curve is a simple chord.** -/
theorem lawL_chord (hk : ordinary k) (hw : w.legal) (hy : Rgt y) : ∀ᵐ x ∂lawL k w y, halfChord x ∧ x.Simple := by
  obtain ⟨hg, hl⟩ := betweenL_good hw hy
  have hc := cfg_left hy
  have h1 := N11_3Fin.ae_ends hk hg hl
  have h2 : ∀ᵐ x ∂lawL k w y, x.trace ⊆ closure half := by
    have hs := N11_3Fin.ae_trace_half hk hg.1
    have hfm := N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hc.cont hs
    refine (ae_map_iff hfm (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [hs] with c h
    exact N17_2Comp.trace_map_subset N11_1FinFin.half_compact h hc.cont (hc.up.closure_of_continuousOn hc.cont) isClosed_closure
  filter_upwards [h1, h2, lawL_simple hk hw hy] with x a b c
  exact ⟨⟨a.1.trans hc.zero, a.2.trans hc.pole, b⟩, c⟩

/-! ### The completed law -/

theorem complete_restrict (hk : ordinary k) {d : ChordData} (hd : d.good) {T : Tube} (hT : T.valid) {q : Sph}
    (hq : d.goal = q) (hu : ∀ u ∈ closure half, d.f u = q → u = pole) :
    (d.law k).restrict {z | z.finish = q ∧ T.follows z} = T.complete d k := by
  have hs := N11_3Fin.ae_trace_half hk hd.1
  have hc := hd.2.1.2
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) := N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hc hs
  have hE : MeasurableSet {z : Curve | z.finish = q ∧ T.follows z} :=
    (N11_3Fin.meas_finish isClosed_singleton).inter (N11_3Fin.meas_follows hT)
  show ((chordal k d.w).map fun c => c.map d.f).restrict _ = ((chordal k d.w).restrict _).map fun c => c.map d.f
  rw [Measure.restrict_map_of_aemeasurable hfm hE]
  congr 1
  refine Measure.restrict_congr_set ?_
  filter_upwards [hs] with c h
  have h1 : (c.map d.f).finish = d.f c.finish := (N7_3Fin.map_facts h hc).2.1
  refine propext ⟨fun h2 => ⟨?_, h2.2⟩, fun h2 => ⟨?_, h2.2⟩⟩
  · exact hu _ (h ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (h1.symm.trans h2.1)
  · show (c.map d.f).finish = q
    rw [h1, h2.1]; exact hq

/-! ### Measurability -/

theorem topV_closed (n : ℕ) {E : EndBox} (hE : E.valid) : IsClosed (topV n E) :=
  (N11_3Fin.v_closed hE).preimage (continuous_anti.comp (N10_9Fin.dil_cont (2 * n)))

theorem measurableSet_hits {V : Set Sph} (hV : IsClosed V) : MeasurableSet (hits V) := by
  have e : hits V = {c : Curve | Disjoint c.trace V}ᶜ := by
    ext c; exact not_disjoint_iff_nonempty_inter.symm
  rw [e]; exact (N19_1Rep.meas_miss hV).compl

theorem measurable_restAfter {V : Set Sph} (hV : IsClosed V) : Measurable fun c : Curve => c.after (c.through V) :=
  N11_3Fin.meas_rest measurable_id hV

theorem measurable_tailR (n : ℕ) {V : Set Sph} (hV : IsClosed V) : Measurable (tailR n V) :=
  (measurable_moveHeight _).comp (measurable_restAfter hV)

theorem measurable_rec (n : ℕ) : Measurable fun p : Curve × Curve => unc n .bottom (p.1.join p.2) :=
  (measurable_unc n _).comp CurveMeas.measurable_join

theorem measurableSet_recOK (a σ : ℝ) (γ : End → Curve) {G : End → EndBox} (hG : ∀ e, (G e).valid) (n : ℕ) :
    MeasurableSet {p : Curve × Curve | RecOK a σ γ G n p.1 p.2} := by
  have hV := topV_closed n (hG .top)
  have fc : IsClosed EndBox.frame := N11_3Fin.frame_compact.isClosed
  have cl : ∀ e, ∀ S : Set ℂ, S ⊆ EndBox.frame → IsClosed S → IsClosed ((G e).F '' S) := fun e S h1 h2 =>
    (((N11_3Fin.frame_compact.of_isClosed_subset h2 h1)).image_of_continuousOn ((hG e).1.mono h1)).isClosed
  have hz : Measurable fun p : Curve × Curve => cen n .top (unc n .bottom (p.1.join p.2)) :=
    (measurable_cen n _).comp (measurable_rec n)
  have hF := (N11_3Fin.meas_fromW (hG .top)).comp hz
  have h2 : ∀ x : ℝ, IsClosed {z ∈ EndBox.frame | z.re ≤ x ∧ |z.im| ≤ 2} := fun x =>
    fc.inter ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have h3 : IsClosed {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2} :=
    fc.inter ((isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter
      (isClosed_Icc.preimage Complex.continuous_re))
  have m1 : MeasurableSet {m : Curve | m.through (topV n (G .top)) = m} := N11_3Fin.meas_first hV
  have m2 : MeasurableSet {m : Curve | m.finish ∈ topV n (G .top)} := N11_3Fin.meas_finish hV
  have m3 := N19_1Rep.meas_miss (cl .bottom _ (fun z hz => hz.1) (h2 (3 / 2)))
  have m4 := N19_1Rep.meas_miss (N11_3Fin.v_closed (hG .bottom))
  have m5 := measurableSet_in (isOpen_lrec σ a (turn .bottom (γ .bottom)) (G .bottom))
  have m6 := (N17_2Chart.isClosed_traceIn (cl .top _ (fun z hz => hz.1) h3)).measurableSet.preimage
    ((N11_3Fin.meas_crossing (hG .top)).comp hz)
  have m7 : MeasurableSet {c : Curve | (G .top).center c} :=
    (N11_3Fin.meas_start (N11_3Fin.w_closed (hG .top))).inter
      (N19_1Rep.meas_miss (cl .top _ (fun z hz => hz.1) (h2 (3 / 2))))
  have m8 := (N19_1Rep.meas_miss (N11_3Fin.v_closed (hG .top))).preimage hF
  have m9 := (measurableSet_in (isOpen_lrec σ a (turn .top (γ .top)) (G .top))).preimage hF
  convert (measurable_snd (m1.inter (m2.inter (m3.inter (m4.inter m5))))).inter (m6.inter ((m7.preimage hF).inter (m8.inter m9))) using 1
  ext p
  constructor
  · intro h
    have h : RecOK a σ γ G n p.1 p.2 := h
    exact ⟨⟨h.first, h.finish, h.inn, h.off, h.near⟩, h.mid', h.inn', h.off', h.near'⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end IGBlueprint.Lib.N14_1FinTrc
