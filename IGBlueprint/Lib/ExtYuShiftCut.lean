import IGBlueprint.Lib.N3_2Closed
import IGBlueprint.Lib.N6_5FinFlips

/-!
# Lowering the weights by two: cancellation of the plain chord in a free pocket

* `sample_free`: beside a chord missing the positive ray, the resampling law with constants `0`, `0`
  is the plain chord transported into the single pocket;
* `cut_unique`: the law of a chord missing the positive ray is determined by the law of the plain
  chord drawn in its free pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYuShift

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_5Fin IGBlueprint.Lib.N3_2

variable {k b : ℝ} {c : Curve} {σ : Side}

theorem free_good (h : Free c) : Good c := ⟨h.1, h.2.1⟩

theorem free_thin (h : Free c) : Thin .right ∅ c := by
  intro q hq _ hm
  have h1 : Side.right.sign * (q : ℝ) ∈ Side.right.ray := by
    show 0 < Side.right.sign * (Side.right.sign * (q : ℝ))
    simpa [Side.sign] using hq
  exact Set.disjoint_left.1 h.2.2 hm h1

/-- The holder law sees the word only through its cumulative on the resampled side. -/
theorem holder_side {w w' : Word} {P : Measure Curve}
    (h : ∀ r, 0 ≤ r → w.cum σ r = w'.cum σ r) (H : HolderLaw k w σ b c P) :
    HolderLaw k w' σ b c P := by
  refine ⟨H.1, H.2.1, fun p hp hs => ?_, H.2.2.2⟩
  obtain ⟨v, hv, hl⟩ := H.2.2.1 p hp hs
  refine ⟨v, ⟨hv.1, hv.2.1, fun x hx => (hv.2.2 x hx).trans ?_⟩, hl⟩
  unfold Pocket.read
  rw [hs]
  exact h _ (abs_nonneg _)

theorem prob_plain (hk : 0 < k) : IsProbabilityMeasure (adjLaw k 0 0) :=
  StageLaw.isProbabilityMeasure_chordal hk (ordered_adj _ _)

/-- **The plain chord beside a chord missing the positive ray.** -/
theorem sample_free (hk : ordinary k) {v : Word} (hv : v.legal)
    (h0 : ∀ r, 0 ≤ r → v.cum .right r = 0) (hc : Free c) :
    sample k v 0 .right c = (adjLaw k 0 0).map fun y => joinRight (c, y) := by
  have h1 := sample_holder hk (free_good hc) hv (b := 0) (by norm_num) (free_thin hc)
  have h2 : HolderLaw k (YuWays.tildeWord (Word.adjacent 0 (0 + 2)) 0) .right 0 c
      (sample k v 0 .right c) := holder_side (fun r hr => by
    rw [h0 r hr, cum_add_root _ _ _ hr, cum_adjacent_side _ _ _ hr]
    simp [Side.select]) h1
  rw [right_draw hk.1 hc.1 hc.2.1 hc.2.2 hc.spec h2]
  refine (Measure.map_congr ?_).symm
  filter_upwards [good_adjacent hk (show (-2 : ℝ) < 0 by norm_num) (show (-2 : ℝ) < 0 by norm_num)]
    with y hy
  exact joinRight_eq hc.spec hy.2

variable {P P' Q : Measure Curve} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure Q] {κ κ' : Kernel Curve Curve} [IsMarkovKernel κ] [IsMarkovKernel κ']

theorem snd_join (h : ∀ᵐ c ∂P, κ c = Q.map fun y => joinRight (c, y)) :
    (P ⊗ₘ κ).snd = (P.prod Q).map joinRight := by
  ext s hs
  rw [Measure.snd_compProd, Measure.bind_apply hs κ.aemeasurable,
    Measure.map_apply measurable_joinRight hs, Measure.prod_apply (measurable_joinRight hs)]
  refine lintegral_congr_ae (h.mono fun c hc => ?_)
  show κ c s = _
  have hm : Measurable fun y => joinRight (c, y) :=
    measurable_joinRight.comp measurable_prodMk_left
  rw [hc, Measure.map_apply hm hs]
  rfl

theorem code_join (hP : ∀ᵐ c ∂P, Free c) (hQ : ∀ᵐ y ∂Q, Free y)
    (h : ∀ᵐ c ∂P, κ c = Q.map fun y => joinRight (c, y)) (hF : ∀ᵐ x ∂(P ⊗ₘ κ).snd, Free x) :
    (P ⊗ₘ κ).snd.map diskCode = N3_1.Law (P.map diskCode) (Q.map diskCode) := by
  rw [snd_join h] at hF ⊢
  refine law_of_code measurable_diskCode measurable_joinRight ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP,
    Measure.quasiMeasurePreserving_snd.ae hQ, ae_of_ae_map measurable_joinRight.aemeasurable hF]
    with x hx hy hr
  exact product_code hx hy hr

/-- **Cancellation of the inner chord.** -/
theorem cut_unique (hP : ∀ᵐ c ∂P, Free c) (hP' : ∀ᵐ c ∂P', Free c) (hQ : ∀ᵐ y ∂Q, Free y)
    (h : ∀ᵐ c ∂P, κ c = Q.map fun y => joinRight (c, y))
    (h' : ∀ᵐ c ∂P', κ' c = Q.map fun y => joinRight (c, y))
    (hF : ∀ᵐ x ∂(P ⊗ₘ κ).snd, Free x) (e : (P ⊗ₘ κ).snd = (P' ⊗ₘ κ').snd) : P = P' := by
  obtain ⟨D, hD, hd⟩ := exists_decode
  have i1 : ∀ μ : Measure Curve, IsProbabilityMeasure μ → IsProbabilityMeasure (μ.map diskCode) :=
    fun μ _ => (Measure.isProbabilityMeasure_map_iff measurable_diskCode.aemeasurable).2 inferInstance
  have := i1 P inferInstance
  have := i1 P' inferInstance
  have := i1 Q inferInstance
  have h1 : P.map diskCode = P'.map diskCode := by
    refine (cancel_law (P := P.map diskCode) (P' := P'.map diskCode) (Q := Q.map diskCode)
      (Q' := Q.map diskCode) ?_).2 rfl
    rw [← code_join hP hQ h hF, ← code_join hP' hQ h' (by rw [← e]; exact hF), e]
  have back : ∀ μ : Measure Curve, (∀ᵐ c ∂μ, Free c) → (μ.map diskCode).map D = μ := by
    intro μ hμ
    rw [Measure.map_map hD measurable_diskCode]
    exact (Measure.map_congr (g := id) (hμ.mono fun c hc => hd c hc)).trans Measure.map_id
  rw [← back P hP, h1, back P' hP']

/-- A legal word with a large constant cumulative on one side gives a chord missing this side. -/
theorem ae_miss (hk : ordinary k) {w : Word} (hw : w.legal) {a : ℝ} (ha : avoid k ≤ a)
    (h : ∀ r, 0 ≤ r → w.cum σ r = a) : ∀ᵐ c ∂chordal k w, Disjoint c.realTrace σ.ray := by
  refine N5_1Full.n5_1_full _ _ _ _ a hk (N5_2.ready_of_legal hw)
    ⟨N3_2.ray_open σ, ⟨⟨σ.sign, sign_mem σ⟩, (N4_5ZE.convex_ray σ).isPreconnected⟩, Subset.rfl,
      fun x _ => h _ (abs_nonneg _)⟩ ha

theorem ae_free (hk : ordinary k) {w : Word} (hw : w.legal) {a : ℝ} (ha : avoid k ≤ a)
    (h : ∀ r, 0 ≤ r → w.cum .right r = a) : ∀ᵐ c ∂chordal k w, Free c := by
  filter_upwards [legal_good hk hw, ae_miss hk hw ha h] with c h1 h2
  exact ⟨h1.1, h1.2, h2⟩

theorem ae_free_rev (hk : ordinary k) {w : Word} (hw : w.legal) {a : ℝ} (ha : avoid k ≤ a)
    (h : ∀ r, 0 ≤ r → w.cum .left r = a) : ∀ᵐ c ∂reverseLaw (chordal k w), Free c := by
  have := prob_chordal hk.1 hw
  refine AeFactor.ae_map_of_ae N17_2Rev.measurable_changeEnds ?_
  filter_upwards [legal_good hk hw, ae_miss hk hw ha h] with c h1 h2
  have h3 := good_changeEnds h1
  refine ⟨h3.1, h3.2, Set.disjoint_left.2 fun x hx hr => ?_⟩
  have hx0 : x ≠ 0 := abs_pos.1 (ray_eq .right hr).2
  refine Set.disjoint_left.1 h2 (show -x⁻¹ ∈ c.realTrace from (mem_changeEnds hx0).1 hx) ?_
  have := sym_exchange.sign x hx0 _ hr
  exact this

end IGBlueprint.Lib.ExtYuShift
