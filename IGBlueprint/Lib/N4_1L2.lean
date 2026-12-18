import IGBlueprint.Lib.N4_1Flat
import IGBlueprint.Lib.N4_1Mk

/-! # Node 4.1, L2 by route (b): local-field laws and a common graph

* **`experiment_equiv_of_local`**: matched launches have equivalent experiments once
  (b1) their local-field laws are equivalent and (b2) the graph of one launch
  (`agreement_graph_L3`) also reads the segment of the other.
* **`local_equiv_of_charts`** (b1): two half-plane fields read through flat charts of the same
  corridor are equivalent once their pulled-back means differ by a function vanishing at the
  contact segments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric IGBlueprint.Lib.N25_2

/-- The law of the local field of a launch. -/
def localLaw (N : Nest) (q : ℝ) (A : Launch) : Measure (Fld N.middle.inside) :=
  (A.word.field q).map (A.localField N q)

theorem experiment_eq_local {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {G : Fld N.middle.inside → Curve} (hGm : Measurable G)
    (hG : ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1) :
    A.experiment N q = (localLaw N q A).map fun T => (G T, T) := by
  have hlf := measurable_localField hN hA q
  unfold Launch.experiment localLaw
  rw [← paired_snd' hq hA.1.1, Measure.map_map hlf measurable_snd,
    Measure.map_map (show Measurable fun T => (G T, T) from hGm.prodMk measurable_id)
      (hlf.comp measurable_snd)]
  refine Measure.map_congr ?_
  filter_upwards [hG] with x hx
  show (A.segment N x.1, A.localField N q x.2) = (G (A.localField N q x.2), A.localField N q x.2)
  rw [hx]

/-- **L2 from (b1) and (b2).** -/
theorem experiment_equiv_of_local {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A B : Launch}
    (hA : A.valid N) (hB : B.valid N) (hL : Equivalent (localLaw N q A) (localLaw N q B))
    (hG : ∀ G : Fld N.middle.inside → Curve, Measurable G →
      (∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1) →
      ∀ᵐ x ∂paired q B.word, G (B.localField N q x.2) = B.segment N x.1) :
    Equivalent (A.experiment N q) (B.experiment N q) := by
  obtain ⟨G, hGm, hGA⟩ := agreement_graph_L3 hq hN hA
  rw [experiment_eq_local hq hN hA hGm hGA, experiment_eq_local hq hN hB hGm (hG G hGm hGA)]
  exact N25_2.equivalent_map (hGm.prodMk measurable_id) hL

/-- **(b1) for two flat charts of one corridor.** -/
theorem local_equiv_of_charts {O Ob : Window} {M₁ M₂ : ℂ → ℝ} {f₁ f₂ : ℂ → ℂ} {a₁ a₂ : ℂ → ℝ}
    {σ : ℝ} (hM₁ : InnerProductSpace.HarmonicOnNhd M₁ H)
    (hM₂ : InnerProductSpace.HarmonicOnNhd M₂ H)
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hd₁ : DifferentiableOn ℂ f₁ (points O)) (hi₁ : InjOn f₁ (points O))
    (hf₁ : MapsTo f₁ (points O) H) (hl₁ : Lift (points O) f₁ a₁) (hfl₁ : FlatAt O Ob f₁)
    (hd₂ : DifferentiableOn ℂ f₂ (points O)) (hi₂ : InjOn f₂ (points O))
    (hf₂ : MapsTo f₂ (points O) H) (hl₂ : Lift (points O) f₂ a₂) (hfl₂ : FlatAt O Ob f₂)
    (hlim : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto
        (fun z => (M₁ (f₁ z) - σ * a₁ z) - (M₂ (f₂ z) - σ * a₂ z)) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Equivalent ((gffLaw hWin M₁).map (coordField Ob f₁ a₁ σ))
      ((gffLaw hWin M₂).map (coordField Ob f₂ a₂ σ)) := by
  have e₁ := equivalent_pull_hWin (σ := σ) hM₁.continuousOn hOH hObO hObc hclO hne hd₁ hi₁ hf₁
    (fun z hz => (hl₁.2 z hz).1) hl₁.1 hfl₁
  have e₂ := equivalent_pull_hWin (σ := σ) hM₂.continuousOn hOH hObO hObc hclO hne hd₂ hi₂ hf₂
    (fun z hz => (hl₂.2 z hz).1) hl₂.1 hfl₂
  have hOo : IsOpen (points O) := O.isOpen
  have hs : ∀ {M : ℂ → ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd M H →
      DifferentiableOn ℂ f (points O) → MapsTo f (points O) H → Lift (points O) f a →
      InnerProductSpace.HarmonicOnNhd (fun z => M (f z) - σ * a z) (points O) := by
    intro M f a hM hd hf hl z hz
    exact (harmonicAt_comp (hM (f z) (hf hz)) (hd.analyticAt (hOo.mem_nhds hz))).sub
      ((harmonicOnNhd_lift hOo hd hl z hz).const_smul (c := σ))
  have hc : ∀ {M : ℂ → ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd M H →
      DifferentiableOn ℂ f (points O) → MapsTo f (points O) H → Lift (points O) f a →
      ContinuousOn (fun z => M (f z) - σ * a z) (points Ob) := fun hM hd hf hl =>
    ((hM.continuousOn.comp hd.continuousOn hf).sub (continuousOn_const.mul hl.1)).mono hObO
  have hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O ∧ ∀ t ∈ Ioo (x - r) (x + r), Tendsto
        (fun z => (M₁ (f₁ z) - σ * a₁ z) - (M₂ (f₂ z) - σ * a₂ z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨r₁, hr₁, hsub, -⟩ := hfl₁ x hx
    obtain ⟨r₂, hr₂, hl⟩ := hlim x hx
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz =>
      hsub ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩, fun t ht => hl t ⟨?_, ?_⟩⟩
    · linarith [ht.1, min_le_right r₁ r₂]
    · linarith [ht.2, min_le_right r₁ r₂]
  have e₃ := equivalent_ref_shift hOH hObO hObc hclO (hne.mono hObO)
    (hc hM₁ hd₁ hf₁ hl₁) (hc hM₂ hd₂ hf₂ hl₂)
    ((hs hM₁ hd₁ hf₁ hl₁).sub (hs hM₂ hd₂ hf₂ hl₂)) hloc
  exact equivalent_trans e₁ (equivalent_trans e₃ (equivalent_symm e₂))

end IGBlueprint.Lib.N4_1
