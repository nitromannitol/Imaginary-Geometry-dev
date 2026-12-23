import IGBlueprint.Lib.N29_9FinBack
import IGBlueprint.Lib.N29_8FinCnd

/-!
# Node 29.9: the conditional law of the second ray

`field_angle`: the fields of one lens seen with two angles differ by a constant. `middle_of`: let `J₀` be a joint law of
the second ray and the grounded field, for a fixed first and third ray. If the crossings of the second ray are the path
maps of the fields and the fields have the product law given the third ray, then the law of the second ray is a
`MiddleLaw`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Plane
  IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath Good StdAe ae_map_of_ae')

variable {p : Seed}

/-- **The fields of a lens seen with two angles.** -/
theorem field_angle {a : PlaneRay} {l : Lens} {θ : ℝ} (hc : Clean a)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (φ ψ : ℝ) (f : PlaneField) :
    l.field p φ f = shift (l.field p ψ f) (-((ψ - φ) * p.σ)) := by
  obtain ⟨hd, hb, -, -⟩ := hc.chart hl
  have hU : MapsTo l.project (points hWin) (points (⊤ : Window)) := fun _ _ => by rw [N29_1.points_top]; trivial
  have h0 : shift f 0 = f := N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring
  have h1 := N21_2Fin.pullAdd_shift hd hb.injOn hU (corr_cont hc.fine hl ψ) 0 ((ψ - φ) * p.σ) (g' := corr p l φ)
    (fun z _ => by unfold corr; ring) f
  rw [h0, zero_sub] at h1
  exact h1

/-- A map of a ray which is a measurable function of the ray and another variable is measurable up to null sets. -/
theorem aem_of_graph {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {J₀ : Measure (RayPath × Y)}
    [IsFiniteMeasure J₀] {s : RayPath → Ray} (hs : Measurable s) (hg : ∀ c n, s c n ∈ Good) {τ : Ray → Curve}
    {g : RayPath × Y → Curve} (hgm : Measurable g) (h : ∀ᵐ y ∂J₀, τ (s y.1) = g y) :
    AEMeasurable τ (J₀.map fun y => s y.1) := by
  have hsm : Measurable fun y : RayPath × Y => s y.1 := hs.comp measurable_fst
  obtain ⟨u, hu, hue⟩ := N26_1Fin.inj_factor (P := J₀) (N24_2Fin.stdAe_std J₀)
    (F := fun y : RayPath × Y => N28_2Fin.encR (s y.1)) (N28_2Fin.measurable_encR.comp hsm).aemeasurable
    (G := fun y => τ (s y.1)) (hgm.aemeasurable.congr (h.mono fun y hy => hy.symm)) (c := id) (d := id) measurable_id
    measurable_id (ae_of_all _ fun _ => rfl) (E := univ) (ae_of_all _ fun _ => mem_univ _) (fun y _ y' _ he => by
      have h1 := congrArg N28_2Fin.decR he
      rw [N28_2Fin.decR_encR (hg _), N28_2Fin.decR_encR (hg _)] at h1
      show τ _ = τ _
      rw [h1])
  refine ⟨u ∘ N28_2Fin.encR, hu.comp N28_2Fin.measurable_encR, ?_⟩
  have hst : StdAe (J₀.map fun y => s y.1) := by
    refine N27_1Fin.stdAe_nice ((ae_map_iff hsm.aemeasurable meas_goodSeq).2 (ae_of_all _ fun y => hg _))
  exact ae_map_of_ae' (p := fun r => τ r = u (N28_2Fin.encR r)) hsm (N24_2Fin.stdAe_std J₀) hst hue

theorem middle_of (hp : p.good) (θ : Fin 3 → ℝ) {Kf : Kernel (RayPath × RayPath) PlaneField} {Q : Kernel Curve HField}
    [IsMarkovKernel Q] {S : Set Curve} {z : RayPath × RayPath} (hc : Clean (rayDecode z.1))
    (hS : ∀ c ∈ S, RightTraversal p.q ((θ 2 - θ 1) * p.σ / lam p.q - 2) ((θ 1 - θ 0) * p.σ / lam p.q - 2) c
      ((Q c).map (path₂ p ((θ 1 - θ 0) * p.σ) ((θ 2 - θ 0) * p.σ))))
    (hT : ∀ (N : ℕ) (l : Fin N → Lens), (∀ i, (l i).based p (θ 0) (rayDecode z.1).sequence ∧ (l i).scaled) →
      Function.Injective (Lens.dom ∘ l) → Tuples p (θ 2) Kf Q S z l)
    {J₀ : Measure (RayPath × PlaneField)} [IsProbabilityMeasure J₀] (hJ : J₀.map Prod.snd = Kf z)
    {s : RayPath → Ray} (hs : Measurable s) (hg : ∀ c n, s c n ∈ Good)
    (hgr : ∀ᵐ y ∂J₀, ∀ l : Lens, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
      l.transit p (θ 1) (s y.1) =
        graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) y.2)) :
    MiddleLaw p θ ((rayDecode z.1).sequence, (rayDecode z.2).sequence) (J₀.map fun y => s y.1) := by
  set d₂ := (θ 1 - θ 0) * p.σ with hd₂
  set d₃ := (θ 2 - θ 0) * p.σ with hd₃
  have hdd : d₃ - d₂ = (θ 2 - θ 1) * p.σ := by rw [hd₂, hd₃]; ring
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hm2 := measurable_path₂ hp d₂ d₃
  have hsm : Measurable fun y : RayPath × PlaneField => s y.1 := hs.comp measurable_fst
  have hJp : IsProbabilityMeasure (J₀.map fun y => s y.1) :=
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have hfm : ∀ {l : Lens}, l.based p (θ 0) (rayDecode z.1).sequence → Measurable (l.field p (θ 2) : PlaneField → HField) :=
    fun hl => measurable_field hc hl.1 (θ 2)
  -- the crossings of the second ray as functions of the fields
  have h1 : ∀ᵐ y ∂J₀, ∀ l : Lens, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
      l.transit p (θ 1) (s y.1) = path₂ p d₂ d₃ (l.field p (θ 2) y.2) := by
    filter_upwards [hgr] with y hy l hl hls
    rw [hy l hl hls, field_angle hc hl.1 (θ 1) (θ 2), ← hdd]; rfl
  have hgm : ∀ {l : Lens}, l.based p (θ 0) (rayDecode z.1).sequence →
      Measurable fun y : RayPath × PlaneField => path₂ p d₂ d₃ (l.field p (θ 2) y.2) := fun hl =>
    hm2.comp ((hfm hl).comp measurable_snd)
  have hae : ∀ {l : Lens}, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
      AEMeasurable (l.transit p (θ 1)) (J₀.map fun y => s y.1) := fun hl hls =>
    aem_of_graph hs hg (hgm hl) (h1.mono fun y hy => hy _ hl hls)
  -- the joint law of finitely many crossings
  have h2 : ∀ (N : ℕ) (l : Fin N → Lens), (∀ i, (l i).based p (θ 0) (rayDecode z.1).sequence ∧ (l i).scaled) →
      Function.Injective (Lens.dom ∘ l) → (J₀.map fun y => s y.1).map (fun r i => (l i).transit p (θ 1) r) =
        Measure.pi fun i => (Q ((l i).transit p (θ 2) (rayDecode z.2).sequence)).map (path₂ p d₂ d₃) := by
    intro N l hl hinj
    have hF : Measurable fun (f : PlaneField) i => (l i).field p (θ 2) f := measurable_pi_iff.2 fun i => hfm (hl i).1
    have hpt : Measurable fun (g : Fin N → HField) i => path₂ p d₂ d₃ (g i) :=
      measurable_pi_iff.2 fun i => hm2.comp (measurable_pi_apply i)
    rw [AEMeasurable.map_map_of_aemeasurable (AEMeasurable.of_eval fun i => hae (hl i).1 (hl i).2) hsm.aemeasurable]
    have h3 : J₀.map ((fun r i => (l i).transit p (θ 1) r) ∘ fun y => s y.1) =
        J₀.map ((fun (g : Fin N → HField) i => path₂ p d₂ d₃ (g i)) ∘ (fun (f : PlaneField) i => (l i).field p (θ 2) f) ∘
          Prod.snd) :=
      Measure.map_congr (h1.mono fun y hy => funext fun i => hy (l i) (hl i).1 (hl i).2)
    rw [h3, ← Measure.map_map hpt (hF.comp measurable_snd), ← Measure.map_map hF measurable_snd, hJ, (hT N l hl hinj).1]
    exact Measure.pi_map_pi (f := fun _ => path₂ p d₂ d₃) fun _ => hm2.aemeasurable
  have h3 : ∀ l : Lens, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
      (J₀.map fun y => s y.1).map (l.transit p (θ 1)) =
        (Q (l.transit p (θ 2) (rayDecode z.2).sequence)).map (path₂ p d₂ d₃) := by
    intro l hl hls
    have h4 := h2 1 (fun _ => l) (fun _ => ⟨hl, hls⟩) fun i j _ => Subsingleton.elim i j
    have h5 := congrArg (Measure.map fun v : Fin 1 → Curve => v 0) h4
    have hQp : ∀ i : Fin 1, IsProbabilityMeasure
        ((Q (l.transit p (θ 2) (rayDecode z.2).sequence)).map (path₂ p d₂ d₃)) := fun _ =>
      (Measure.isProbabilityMeasure_map_iff hm2.aemeasurable).2 inferInstance
    rw [(measurePreserving_eval (fun _ : Fin 1 => (Q (l.transit p (θ 2) (rayDecode z.2).sequence)).map (path₂ p d₂ d₃))
      0).map_eq, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable
        (AEMeasurable.of_eval fun _ => hae hl hls)] at h5
    exact h5
  refine ⟨fun l hl => ?_, fun N l hl hinj => ?_⟩
  · rw [h3 l hl.1 hl.2]
    exact hS _ ((hT 1 (fun _ => l) (fun _ => hl) fun i j _ => Subsingleton.elim i j).2 0)
  · refine (iIndepFun_iff_map_fun_eq_pi_map fun i => hae (hl i).1 (hl i).2).2 ?_
    rw [h2 N l hl hinj]
    exact congrArg Measure.pi (funext fun i => (h3 _ (hl i).1 (hl i).2).symm)

end IGBlueprint.Lib.N29_9Fin
