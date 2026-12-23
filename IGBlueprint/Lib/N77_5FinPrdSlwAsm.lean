import IGBlueprint.Lib.N77_5FinPrdSlwUnq
import IGBlueprint.Lib.N77_5FinPrdSlwRel
import IGBlueprint.Lib.N77_5FinPrdSlwJnt

/-!
# 77.5, `SecondLaw`: the assembly from the statement for one second path

`FibreStep`: for one second path, the middle of the first path on the event that it runs in the component with both tips has, jointly with the
retained data, the null events of the chord without weights. `second_of`: with a measurable choice of the chart (`exists_tch`) and `pair_law`
this gives `SecondLaw`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice measurable_outS given_swap event_fst)

/-- **The statement for one second path.** -/
def FibreStep : Prop :=
  ∀ (p : PairParameters), p.good → ∀ (Y : Curve) (μ : Measure Curve) [IsProbabilityMeasure μ], pairComponents p Y μ → ∀ s t : ℝ,
    (∀ᵐ X ∂μ, Nice X Y ∧ (singleEnds X s t → (retainedPair X s t).1.finish ∉ Y.trace ∧ (outS (retainedPair X s t)).start ∉ Y.trace)) →
    AEMeasurable (fun X => retainedPair X s t) μ → NullMeasurableSet {X | singleEnds X s t} μ →
    ∀ N : Set (Data × Curve), MeasurableSet N →
      ((∀ᵐ X ∂μ, singleEnds X s t → ∀ G f, TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f →
          (mid (retainedPair X s t).1 (outS (retainedPair X s t)) X).openTrace ⊆ G →
            (retainedPair X s t, mid (retainedPair X s t).1 (outS (retainedPair X s t)) X) ∈ N) ↔
        ∀ᵐ X ∂μ, singleEnds X s t → ∀ G f, TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f →
          ∀ᵐ m ∂inChart f (chordal p.q .bare), (retainedPair X s t, m) ∈ N)

/-- The chord without weights in a chart which depends on a parameter. -/
def drawT {Z : Type} [MeasurableSpace Z] (μ : Measure Curve) [IsProbabilityMeasure μ] {G : Z → Maps} (hG : Measurable G) : Kernel Z Curve where
  toFun z := inChart (ext (G z)) μ
  measurable' := by
    have hm : Measurable fun y : Z × Curve => y.2.map (ext (G y.1)) :=
      image_meas.comp ((hG.comp measurable_fst).prodMk measurable_snd)
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : ∀ z, (inChart (ext (G z)) μ) s = μ (Prod.mk z ⁻¹' ((fun y : Z × Curve => y.2.map (ext (G y.1))) ⁻¹' s)) :=
      fun z => Measure.map_apply (hm.comp measurable_prodMk_left) hs
    simp only [h1]
    exact measurable_measure_prodMk_left (hm hs)

instance {Z : Type} [MeasurableSpace Z] {μ : Measure Curve} [IsProbabilityMeasure μ] {G : Z → Maps} (hG : Measurable G) :
    IsMarkovKernel (drawT μ hG) := ⟨fun z => by
  have hm : Measurable fun c : Curve => c.map (ext (G z)) := image_meas.comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩

/-- The three paths of the data and the second path. -/
def tri (u : Data × Curve) : Tri := ((u.1.1, outS u.1), u.2)

theorem tri_meas : Measurable tri :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_outS.comp measurable_fst)).prodMk measurable_snd

/-- The middle of the first path as a function of the data and the path. -/
def midV (u : Data × Curve) : Curve := mid u.1.1 (outS u.1) u.2

theorem midV_meas : Measurable midV := by
  let R := fun z : Curve × Sph × Sph => z.1.between z.2.1 z.2.2
  let Q := fun u : Data × Curve => (u.2, u.1.1.finish, (outS u.1).start)
  have hR : Measurable R := N14_1.measurable_between_points
  have h1 : Measurable fun u : Data × Curve => u.1.1.finish := N1_1.measurable_finish.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun u : Data × Curve => (outS u.1).start := N1_1.measurable_start.comp (measurable_outS.comp measurable_fst)
  have hQ : Measurable Q := measurable_snd.prodMk (h1.prodMk h2)
  change Measurable (R ∘ Q)
  exact hR.comp hQ

theorem tch_of {w : Data} {Y : Curve} {G : Region} {f : SphereMap} (hf : TipChart w.1 (outS w) Y G f) (hp : pole ∉ G) :
    ∃ g, (tri (w, Y), g) ∈ Tch := ⟨_, tip_tch (z := tri (w, Y)) hf hp⟩

theorem tch_to {w : Data} {Y : Curve} {g : Maps} (h : (tri (w, Y), g) ∈ Tch) : TipChart w.1 (outS w) Y (ext g '' half) (ext g) := by
  have h' := tch_tip (z := tri (w, Y)) (g := g) h
  exact h'

/-- Two charts for the same pair. -/
theorem same_chart {p : PairParameters} {X Y : Curve} {M : Measure Curve} {s t k : ℝ} {g : Maps} (hk : 0 < k) (b1 : pairComponents p Y M)
    (b2 : Nice X Y) (b3 : pole ∈ Y.trace)
    (b4 : singleEnds X s t → (retainedPair X s t).1.finish ∉ Y.trace ∧ (outS (retainedPair X s t)).start ∉ Y.trace) (b5 : singleEnds X s t)
    (b6 : (∃ g, (tri (retainedPair X s t, Y), g) ∈ Tch) → (tri (retainedPair X s t, Y), g) ∈ Tch) {G : Region} {f : SphereMap}
    (hf : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f) :
    (tri (retainedPair X s t, Y), g) ∈ Tch ∧ G = ext g '' half ∧ inChart f (chordal k .bare) = inChart (ext g) (chordal k .bare) := by
  obtain ⟨ι, _, L, hL⟩ := N77_5FinFst.exists_fam b1 b2.ord
  have c1 := b6 (tch_of hf (pole_notin b3 hf))
  have c2 := tch_to c1
  exact ⟨c1, tip_same hL b2 b3 b5 (b4 b5).1 (b4 b5).2 hf c2 hk⟩

/-- **`SecondLaw` from the statement for one second path.** -/
theorem second_of (H : FibreStep) : SecondLaw := by
  intro p hp P hP s t hR hT K _ hK _
  have := hP.1
  have hq := swap_good hp
  have hq0 : 0 < p.q := hp.1.1
  have hbare : IsProbabilityMeasure (chordal p.q .bare) := StageLaw.isProbabilityMeasure_chordal hq0 Sup.bare_ok.1
  have hgood := good_ae hp hP s t
  obtain ⟨W', hW', hWe⟩ := N77_5Second.aemeasurable_fst P (fun A => retainedPair A s t) hR
  obtain ⟨T', hT', hTe⟩ := event_fst (T := {A | singleEnds A s t}) hT
  have hWe' : ∀ᵐ x ∂P, retainedPair x.1 s t = W' x.1 := ae_of_ae_map measurable_fst.aemeasurable hWe
  obtain ⟨K₀, hK₀, hC₀⟩ := hP.2.2.2
  obtain ⟨K₁, m1, m2, m3, m4⟩ := given_borel hK₀
  have hC₁ : ∀ᵐ x ∂P, pairComponents p.swap x.2 (K₁ x.2) := by
    filter_upwards [m4, ae_of_ae_map measurable_snd.aemeasurable hC₀] with x h1 h2
    rw [h1]; exact h2
  let κ₁ : Kernel Curve Curve := ⟨K₁, m1⟩
  have : IsMarkovKernel κ₁ := ⟨m2⟩
  have : Nonempty Curve := ⟨Curve.const pole⟩
  have : Nonempty DirectedPair := ⟨(Curve.const pole, Curve.const pole)⟩
  set P' := P.map Prod.swap with hP'
  have : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hG : Given P' Prod.fst Prod.snd κ₁ := given_swap m1 m3
  have hPd : P' = P'.map Prod.fst ⊗ₘ κ₁ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, setLIntegral_map hA (κ₁.measurable_coe hB) measurable_fst]
    exact hG.2.2.2.2 A B hA hB
  have down : ∀ q : DirectedPair → Prop, (∀ᵐ x ∂P, q x) → ∀ᵐ Y ∂P'.map Prod.fst, ∀ᵐ X ∂κ₁ Y, q (X, Y) := by
    intro q hq
    refine Measure.ae_ae_of_ae_compProd (p := fun z : DirectedPair => q (z.2, z.1)) ?_
    rw [← hPd]
    have : P'.map Prod.swap = P := by
      rw [hP', Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
    exact ae_of_ae_map (f := Prod.swap) (p := q) measurable_swap.aemeasurable (by rw [this]; exact hq)
  have hK0 := hK
  have hQe : P.restrict {x | singleEnds x.1 s t} = P.restrict {x | x.1 ∈ T'} := Measure.restrict_congr_set (hTe.mono fun x h => propext h)
  have hWr : ∀ᵐ x ∂P.restrict {x : DirectedPair | x.1 ∈ T'}, retainedPair x.1 s t = W' x.1 := ae_restrict_of_ae hWe'
  have e1 : (P.restrict {x | singleEnds x.1 s t}).map (fun x => retainedPair x.1 s t) = (P.restrict {x | x.1 ∈ T'}).map fun x => W' x.1 := by
    rw [hQe]; exact Measure.map_congr hWr
  have e2 : (P.restrict {x | singleEnds x.1 s t}).map (fun x => (retainedPair x.1 s t, x)) =
      (P.restrict {x | x.1 ∈ T'}).map fun x => (W' x.1, x) := by
    rw [hQe]; exact Measure.map_congr (hWr.mono fun x h => by simp only [h])
  rw [e1, e2] at hK
  have e3 : P'.restrict {z | z.2 ∈ T'} = (P.restrict {x | x.1 ∈ T'}).map Prod.swap :=
    Measure.restrict_map measurable_swap (measurable_snd hT')
  have mW : Measurable fun z : DirectedPair => W' z.2 := hW'.comp measurable_snd
  have e4 : ((P'.restrict {z | z.2 ∈ T'}).map fun z => W' z.2) = (P.restrict {x | x.1 ∈ T'}).map fun x => W' x.1 := by
    rw [e3]; exact Measure.map_map mW measurable_swap
  have hK' : (((P'.restrict {z | z.2 ∈ T'}).map fun z => W' z.2) ⊗ₘ K.map Prod.swap) = (P'.restrict {z | z.2 ∈ T'}).map fun z => (W' z.2, z) := by
    rw [e4, Measure.compProd_map measurable_swap, hK, e3]
    have a1 : ((P.restrict {x : DirectedPair | x.1 ∈ T'}).map fun x => (W' x.1, x)).map (Prod.map id Prod.swap) =
        (P.restrict {x : DirectedPair | x.1 ∈ T'}).map fun x => (W' x.1, x.swap) :=
      Measure.map_map (by fun_prop) ((hW'.comp measurable_fst).prodMk measurable_id)
    have a2 : ((P.restrict {x : DirectedPair | x.1 ∈ T'}).map Prod.swap).map (fun z => (W' z.2, z)) =
        (P.restrict {x : DirectedPair | x.1 ∈ T'}).map fun x => (W' x.1, x.swap) := Measure.map_map (mW.prodMk measurable_id) measurable_swap
    exact a1.trans a2.symm
  have : IsMarkovKernel (K.map (Prod.swap : DirectedPair → DirectedPair)) := Kernel.IsMarkovKernel.map _ measurable_swap
  -- the chart
  have mt : Measurable fun x : DirectedPair => tri (W' x.1, x.2) := tri_meas.comp ((hW'.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨F, hF, hFa⟩ := exists_tch (P.map fun x : DirectedPair => tri (W' x.1, x.2))
  have hFa' : ∀ᵐ x ∂P, (∃ g, (tri (W' x.1, x.2), g) ∈ Tch) → (tri (W' x.1, x.2), F (tri (W' x.1, x.2))) ∈ Tch :=
    ae_of_ae_map (f := fun x : DirectedPair => tri (W' x.1, x.2)) mt.aemeasurable hFa
  have mF : Measurable fun u : Data × Curve => F (tri u) := hF.comp tri_meas
  have hC : MeasurableSet {u : Data × Curve | (tri u, F (tri u)) ∈ Tch} := (tri_meas.prodMk mF) tch_meas
  have hRm : MeasurableSet {v : (Data × Curve) × Curve | Inn (tri v.1) (F (tri v.1)) v.2} :=
    inn_meas (tri_meas.comp measurable_fst) (mF.comp measurable_fst) measurable_snd
  -- two charts for the same pair
  have same : ∀ {X Y : Curve} {M : Measure Curve}, pairComponents p.swap Y M → Nice X Y → pole ∈ Y.trace →
      (singleEnds X s t → (retainedPair X s t).1.finish ∉ Y.trace ∧ (outS (retainedPair X s t)).start ∉ Y.trace) → singleEnds X s t →
      ((∃ g, (tri (retainedPair X s t, Y), g) ∈ Tch) → (tri (retainedPair X s t, Y), F (tri (retainedPair X s t, Y))) ∈ Tch) →
      ∀ G f, TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f →
        (tri (retainedPair X s t, Y), F (tri (retainedPair X s t, Y))) ∈ Tch ∧ G = ext (F (tri (retainedPair X s t, Y))) '' half ∧
          inChart f (chordal p.q .bare) = inChart (ext (F (tri (retainedPair X s t, Y)))) (chordal p.q .bare) := by
    intro X Y M b1 b2 b3 b4 b5 b6 G f hf
    exact same_chart hq0 b1 b2 b3 b4 b5 b6 hf
  have hj := pair_law hG hW' hT' midV_meas (β := drawT (chordal p.q .bare) mF) hC hRm (fun N hN => ?_) hK'
  · rw [e4, ← e1] at hj
    have hfact := ae_fibre (μ := P.restrict {x | singleEnds x.1 s t}) (W := fun x : DirectedPair => retainedPair x.1 s t) hR.restrict hK0
      (Q := fun w x => w = retainedPair x.1 s t ∧ singleEnds x.1 s t ∧ pairComponents p.swap x.2 (K₁ x.2) ∧ (Nice x.1 x.2 ∧ pole ∈ x.2.trace ∧
        (singleEnds x.1 s t → (retainedPair x.1 s t).1.finish ∉ x.2.trace ∧ (outS (retainedPair x.1 s t)).start ∉ x.2.trace)) ∧
        ((∃ g, (tri (retainedPair x.1 s t, x.2), g) ∈ Tch) → (tri (retainedPair x.1 s t, x.2), F (tri (retainedPair x.1 s t, x.2))) ∈ Tch)) (by
        refine (ae_restrict_iff'₀ hT).2 ?_
        filter_upwards [hgood, hC₁, hWe', hFa'] with x b1 b2 b3 b4 hs
        exact ⟨rfl, hs, b2, b1, by rw [b3]; exact b4⟩)
    filter_upwards [hj, hfact] with w a1 a2 _
    rw [Kernel.map_apply _ measurable_swap] at a1
    obtain ⟨M, hM, hMs⟩ := a1
    have em : ((K w).map Prod.swap).map Prod.fst = (K w).map Prod.snd := Measure.map_map measurable_fst measurable_swap
    rw [em] at hMs
    refine ⟨M, N73_1Fin.given_pull (f := Prod.swap) measurable_swap.aemeasurable hM, ?_⟩
    have a3 := ae_down measurable_snd (p := fun Y => ∃ X, w = retainedPair X s t ∧ singleEnds X s t ∧ pairComponents p.swap Y (K₁ Y) ∧ (Nice X Y ∧
      pole ∈ Y.trace ∧ (singleEnds X s t → (retainedPair X s t).1.finish ∉ Y.trace ∧ (outS (retainedPair X s t)).start ∉ Y.trace)) ∧
        ((∃ g, (tri (retainedPair X s t, Y), g) ∈ Tch) → (tri (retainedPair X s t, Y), F (tri (retainedPair X s t, Y))) ∈ Tch))
      (a2.mono fun x hx => ⟨x.1, hx⟩)
    filter_upwards [hMs, a3] with Y b1 b2 G f hf
    obtain ⟨X, rfl, c2, c3, ⟨c4, c5, c6⟩, c7⟩ := b2
    obtain ⟨d1, d2, d3⟩ := same c3 c4 c5 c6 c2 c7 G f hf
    have d4 := b1 d1
    rw [d3, d2]
    have d5 : {m : Curve | m.openTrace ⊆ ext (F (tri (retainedPair X s t, Y))) '' half} =
        {m | ((retainedPair X s t, Y), m) ∈ {v : (Data × Curve) × Curve | Inn (tri v.1) (F (tri v.1)) v.2}} := by
      ext m; exact inn_iff d1
    rw [d5]; exact d4
  · have hcY : ∀ᵐ Y ∂P'.map Prod.fst, pairComponents p.swap Y (κ₁ Y) := by
      filter_upwards [down _ hC₁] with Y hY
      exact hY.exists.choose_spec
    filter_upwards [hcY, down _ hgood, down _ (hTe.and hWe'), down _ hFa'] with Y k2 k3 k4 k5
    have hNY : MeasurableSet {v : Data × Curve | ((v.1, Y), v.2) ∈ N} :=
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hN
    have fs := H p.swap hq Y (κ₁ Y) k2 s t (k3.mono fun X hX => ⟨hX.1, hX.2.2⟩) ⟨W', hW', k4.mono fun X hX => hX.2⟩
      (hT'.nullMeasurableSet.congr (k4.mono fun X hX => propext hX.1.symm)) _ hNY
    constructor
    · intro h
      have h1 := fs.1 (by
        filter_upwards [h, k3, k4, k5] with X a1 a2 a3 a4 hs G f hf hm
        have ret : retainedPair X s t = W' X := a3.2
        rw [← ret] at a1 a4
        obtain ⟨d1, d2, d3⟩ := same k2 a2.1 a2.2.1 a2.2.2 hs a4 G f hf
        exact a1 (a3.1.1 hs) d1 ((inn_iff d1).1 (d2 ▸ hm)))
      filter_upwards [h1, k4] with X a1 a3 hx hc
      have ret : retainedPair X s t = W' X := a3.2
      rw [← ret] at hc ⊢
      exact a1 (a3.1.2 hx) _ _ (tch_to hc)
    · intro h
      have h1 := fs.2 (by
        filter_upwards [h, k3, k4, k5] with X a1 a2 a3 a4 hs G f hf
        have ret : retainedPair X s t = W' X := a3.2
        rw [← ret] at a1 a4
        obtain ⟨d1, d2, d3⟩ := same k2 a2.1 a2.2.1 a2.2.2 hs a4 G f hf
        show ∀ᵐ m ∂inChart f (chordal p.q .bare), _
        rw [d3]
        exact a1 (a3.1.1 hs) d1)
      filter_upwards [h1, k4] with X a1 a3 hx hc hi
      have ret : retainedPair X s t = W' X := a3.2
      rw [← ret] at hc hi ⊢
      exact a1 (a3.1.2 hx) _ _ (tch_to hc) ((inn_iff hc).2 hi)

end IGBlueprint.Lib.N77_5FinPrd.Slw
