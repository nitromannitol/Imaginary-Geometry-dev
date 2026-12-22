import IGBlueprint.Lib.N27_3ShoreDecodeCore
import IGBlueprint.Lib.N5_2Y

/-! The reference graphs decode both lines of the chart field, given the law of
the active field under the record. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_3

open InteractingSLE LocalExt

/-- The read line starts at the origin and stays in the closed half plane. -/
theorem readPath_geom_ae {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ f ∂w.field k,
      (readPath k w f).start = pt 0 ∧ (readPath k w f).trace ⊆ closure half := by
  have h2 := N4_1.ae_paired_geom hk hw
  rw [paired_eq_map_graph hk hw] at h2
  have ha : AEMeasurable (fun f => (graphPath k w f, f)) (w.field k) :=
    ((N5_4.fieldGraph_graphPath hk hw).1.prodMk measurable_id).aemeasurable
  filter_upwards [readPath_ae hk hw, ae_of_ae_map ha h2] with f e h4
  rw [e]
  exact ⟨h4.1, h4.2⟩

/-- **The decoding piece of `shoreList`.** One curve from the origin in the closed
half plane is read by the reference graphs on every chart nest and on every plain
nest of the chart field. -/
theorem shore_decode_of_law {k : ℝ} (hk : 0 < k) (g : GatePair) (q : ℝ≥0)
    (F : Set Nest) (hF : F.Countable) (hv : ∀ N ∈ F, N.valid)
    (hlaw : ∀ᵐ h ∂g.steps.law, Alive k g q h →
      ∃ _ : IsProbabilityMeasure g.steps.law,
        (keyWord (shoreKey k g (recStage k g h) q)).ordered ∧
        (condDistrib (id : HField → HField) (shoreR k g q) g.steps.law (shoreR k g q h)).map
            (keyAct (shoreKey k g (recStage k g h) q)) =
          (keyWord (shoreKey k g (recStage k g h) q)).field k) :
    ∀ᵐ h ∂g.steps.law, Alive k g q h →
      let K := shoreKey k g (recStage k g h) q
      ∃ c : Curve, c.start = pt 0 ∧ c.trace ⊆ closure half ∧
        (∀ M ∈ F, ChartNest k g K M →
          refG k M ((chartLaunch K).localField M k (chartField K h)) =
            (chartLaunch K).segment M c) ∧
        ∀ N ∈ F, PlainNest k (chartWord K) N →
          refG k N (restrictField N.middle.inside (chartField K h)) = idSeg N c := by
  by_cases hne : ∃ᵐ h ∂g.steps.law, Alive k g q h
  swap
  · filter_upwards [not_frequently.1 hne] with h hh hA
    exact absurd hA hh
  have hprob : IsProbabilityMeasure g.steps.law := by
    obtain ⟨h, hA, hl⟩ := (hne.and_eventually hlaw).exists
    exact (hl hA).1
  choose GM hGMm hGM using fun M (hM : M ∈ F) => exists_chart_test (g := g) hk (hv M hM)
  choose GN hGNm hGN using fun N (hN : N ∈ F) => exists_plain_test (g := g) hk (hv N hN)
  have hΦ : Measurable fun p : BankCode × HField => chartField (keyDec k g p.1) p.2 :=
    Measurable.comp (g := fun x : ShoreKey k g × HField => chartField x.1 x.2)
      (f := fun p : BankCode × HField => (keyDec k g p.1, p.2))
      (measurable_chartField_joint (k := k) (g := g))
      (((measurable_keyDec k g).comp measurable_fst).prodMk measurable_snd)
  have h1 : ∀ᵐ h ∂g.steps.law, ∀ M (hM : M ∈ F),
      (∀ᵐ f ∂(condDistrib (id : HField → HField) (shoreR k g q) g.steps.law
          (shoreR k g q h)).map (fun h' => chartField (keyDec k g (shoreR k g q h)) h'),
        (shoreR k g q h, f) ∈ GM M hM) →
      (shoreR k g q h, chartField (keyDec k g (shoreR k g q h)) h) ∈ GM M hM := by
    refine (ae_ball_iff hF).2 fun M hM => ?_
    exact ae_of_ae_condDistrib g.steps.law (measurable_shoreR k g q) hΦ
      (P := fun p => p ∈ GM M hM) (hGMm M hM)
  have h2 : ∀ᵐ h ∂g.steps.law, ∀ N (hN : N ∈ F),
      (∀ᵐ f ∂(condDistrib (id : HField → HField) (shoreR k g q) g.steps.law
          (shoreR k g q h)).map (fun h' => chartField (keyDec k g (shoreR k g q h)) h'),
        (shoreR k g q h, f) ∈ GN N hN) →
      (shoreR k g q h, chartField (keyDec k g (shoreR k g q h)) h) ∈ GN N hN := by
    refine (ae_ball_iff hF).2 fun N hN => ?_
    exact ae_of_ae_condDistrib g.steps.law (measurable_shoreR k g q) hΦ
      (P := fun p => p ∈ GN N hN) (hGNm N hN)
  have h0 : ∀ᵐ h ∂g.steps.law,
      (∀ᵐ f ∂(condDistrib (id : HField → HField) (shoreR k g q) g.steps.law
          (shoreR k g q h)).map (fun h' => chartField (keyDec k g (shoreR k g q h)) h'),
        (readPath k (chartWord (keyDec k g (shoreR k g q h))) f).start = pt 0 ∧
          (readPath k (chartWord (keyDec k g (shoreR k g q h))) f).trace ⊆ closure half) →
      (readPath k (chartWord (keyDec k g (shoreR k g q h)))
          (chartField (keyDec k g (shoreR k g q h)) h)).start = pt 0 ∧
        (readPath k (chartWord (keyDec k g (shoreR k g q h)))
          (chartField (keyDec k g (shoreR k g q h)) h)).trace ⊆ closure half :=
    ae_of_ae_condDistrib g.steps.law (measurable_shoreR k g q) hΦ
      (P := fun p => (readPath k (chartWord (keyDec k g p.1)) p.2).start = pt 0 ∧
        (readPath k (chartWord (keyDec k g p.1)) p.2).trace ⊆ closure half)
      (measurableSet_curveGeom (measurable_readPath k
        (w := fun r : BankCode => chartWord (keyDec k g r))
        ((measurable_chartWord (k := k) (g := g)).comp (measurable_keyDec k g))))
  filter_upwards [hlaw, h0, h1, h2] with h hl h01 hM1 hN1 hA
  obtain ⟨_, _, hmap⟩ := hl hA
  intro K
  have hK : keyDec k g (shoreR k g q h) = K := keyDec_keyEnc k g K
  have hlawr : (condDistrib (id : HField → HField) (shoreR k g q) g.steps.law
      (shoreR k g q h)).map (fun h' => chartField (keyDec k g (shoreR k g q h)) h') =
        (chartWord K).field k := by
    have hT : Measurable (pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g) :
        HField → HField) := by
      rw [funext fun f => N42_1Translation.pullAdd_translate (keyShift K) (tilt k g) f]
      exact Exist.measurable_flowField _ _
    have e : (fun h' => chartField (keyDec k g (shoreR k g q h)) h') =
        (pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g) : HField → HField) ∘
          keyAct K := by
      rw [hK]
      rfl
    rw [e, ← Measure.map_map hT (measurable_keyAct K), hmap]
    exact chart_law hk K
  have hΦh : chartField (keyDec k g (shoreR k g q h)) h = chartField K h := by rw [hK]
  have hgeom : (readPath k (chartWord K) (chartField K h)).start = pt 0 ∧
      (readPath k (chartWord K) (chartField K h)).trace ⊆ closure half := by
    rw [hlawr, hK] at h01
    exact h01 (readPath_geom_ae hk (N5_2.word_ordered (chartSteps K) k (keyShift K) 0))
  refine ⟨readPath k (chartWord K) (chartField K h), hgeom.1, hgeom.2,
    fun M hM hC => ?_, fun N hN hP => ?_⟩
  · have ht := hGM M hM (shoreR k g q h)
    rw [hK] at ht
    obtain ⟨hae, himp⟩ := ht hC.2.2 hC.1 hC.2.1
    have h3 := hM1 M hM (by rw [hlawr]; exact hae)
    rw [hΦh] at h3
    exact himp _ h3
  · have ht := hGN N hN (shoreR k g q h)
    rw [hK] at ht
    obtain ⟨hae, himp⟩ := ht hP.1 hP.2
    have h3 := hN1 N hN (by rw [hlawr]; exact hae)
    rw [hΦh] at h3
    exact himp _ h3

end IGBlueprint.Lib.N27_3
