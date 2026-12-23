import IGBlueprint.Lib.N78_KerFinLoc
import IGBlueprint.Lib.N27_6FinFbA
import IGBlueprint.Lib.N79_2Collar

/-!
# Node 78.1: the law of the flow ray depends measurably on the boundary mean

For one flow parameter there is ONE measurable reader `Ψ` from the field in `{Im w > -1}` to the coded ray, so that for
each proper mean `m` the ray under the maximal law is `Ψ` of the field (`exists_whole`). The field with the mean `m` is the
centred field plus `m`. So for a family of means `m ξ`, jointly measurable, the law of the ray is measurable in `ξ`
(`exists_family`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_KerFin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

/-- The coded sequence of stopped rays. -/
abbrev Codes := ℕ → RayPath

/-- The ray of a code. -/
def dec (s : Codes) : Ray := fun i => rayDecode (s i)

theorem measurable_dec : Measurable dec :=
  Measurable.of_eval fun i => measurable_rayDecode.comp (measurable_pi_apply i)

/-- **One reader of the whole ray for all proper means.** -/
theorem exists_whole {k : ℝ} (hk : flowing k) : ∃ Ψ : Fld W0 → Codes, Measurable Ψ ∧
    ∀ m : ℂ → ℝ, properData W0 m →
      (maximal (.flow k 0 0) W0 m).map Prod.fst = ((gffLaw W0 m).map Ψ).map dec := by
  have hp : (Seed.flow k 0 0).good := N25_6Fin.good_flow hk
  by_cases hne : ∃ m₀ : ℂ → ℝ, properData W0 m₀
  swap
  · exact ⟨fun _ => default, measurable_const, fun m hm => absurd ⟨m, hm⟩ hne⟩
  obtain ⟨m₀, hm₀⟩ := hne
  have hex := (exitLaws_of n22_1_of hp hm₀).ex
  choose O Φ hO hΦ hr using fun i => exists_reader hk (hex.1 i).1
  have hm (i : ℕ) : Measurable fun h : Fld W0 => Φ i (restrictField (O i) h) :=
    (hΦ i).comp (N25_2.measurable_restrictField (hO i))
  have hΨ : Measurable fun (h : Fld W0) (i : ℕ) => Φ i (restrictField (O i) h) := Measurable.of_eval hm
  refine ⟨_, hΨ, fun m hmp => ?_⟩
  have hE := exitLaws_of n22_1_of hp hmp
  have h1 : ∀ᵐ x ∂maximal (.flow k 0 0) W0 m, ∀ i, x.1 i = rayDecode (Φ i (restrictField (O i) x.2)) := by
    refine ae_all_iff.2 fun i => ?_
    have h2 := hE.max.2.2 i
    have h3 : ∀ᵐ y ∂exitJoint (.flow k 0 0) m (exhauster W0 i) W0, y.1 = rayDecode (Φ i (restrictField (O i) y.2)) := by
      have hg := ae_good (N27_5Fin.joint_pres hp hmp (hex.1 i).1)
      filter_upwards [hr i m hmp, hg] with y y1 y2
      rw [← y1, rayDecode_rayCode y2]
    rw [← h2.2] at h3
    exact ae_of_ae_map h2.1 h3
  rw [← N27_6Fin.max_snd hp hmp, Measure.map_map hΨ measurable_snd,
    Measure.map_map measurable_dec (hΨ.comp measurable_snd)]
  exact Measure.map_congr (h1.mono fun x hx => funext hx)

/-- A family of regular fields is measurable in the parameter. -/
theorem measurable_family {T : Type} [MeasurableSpace T] {U : Window} {m : T → ℂ → ℝ}
    (hm : Measurable fun y : T × ℂ => m y.1 y.2) (hl : ∀ t, LocallyIntegrableOn (m t) (points U)) :
    Measurable fun y : T × Fld U => y.2 + regular U (m y.1) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h1 : Measurable fun t : T => ∫ z, m t z * φ z := by
    have h2 : StronglyMeasurable fun y : T × ℂ => m y.1 y.2 * φ y.2 :=
      (hm.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact h2.integral_prod_right.measurable
  have h3 : (fun y : T × Fld U => (y.2 + regular U (m y.1)) φ) = fun y => y.2 φ + ∫ z, m y.1 z * φ z := by
    funext y
    show y.2 φ + regular U (m y.1) φ = _
    rw [N25_2.regular_apply (hl y.1)]
  rw [h3]
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add (h1.comp measurable_fst)

/-- **The law of the coded ray is a measurable function of the parameter of the mean.** -/
theorem exists_family {k : ℝ} (hk : flowing k) {T : Type} [MeasurableSpace T] {m : T → ℂ → ℝ}
    (hm : Measurable fun y : T × ℂ => m y.1 y.2) (hp : ∀ t, properData W0 (m t)) :
    ∃ G : T → Measure Codes, Measurable G ∧ (∀ t, IsProbabilityMeasure (G t)) ∧
      ∀ t, (maximal (.flow k 0 0) W0 (m t)).map Prod.fst = (G t).map dec := by
  obtain ⟨Ψ, hΨ, h⟩ := exists_whole hk
  have hl : ∀ t, LocallyIntegrableOn (m t) (points W0) := fun t => locallyIntegrableOn_of_proper (hp t)
  have hf := measurable_family hm hl
  by_cases hT : Nonempty T
  swap
  · exact ⟨fun _ => 0, measurable_const, fun t => absurd ⟨t⟩ hT, fun t => absurd ⟨t⟩ hT⟩
  obtain ⟨t₀⟩ := hT
  have hz : LQGMetric.ZBAdmissible W0 := (hp t₀).1.2
  have hP : IsProbabilityMeasure (gffLaw W0 fun _ => (0 : ℝ)) :=
    (N25_2.gff_gffLaw hz ((locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _)).1
  have hg : Measurable fun y : T × Fld W0 => Ψ (y.2 + regular W0 (m y.1)) := hΨ.comp hf
  refine ⟨fun t => (gffLaw W0 fun _ => 0).map fun w => Ψ (w + regular W0 (m t)), ?_, fun t => ?_, fun t => ?_⟩
  · have h1 : Measurable fun t : T => ((gffLaw W0 fun _ => (0 : ℝ)).map (Prod.mk t)).map
        fun y : T × Fld W0 => Ψ (y.2 + regular W0 (m y.1)) :=
      (Measure.measurable_map _ hg).comp Measurable.map_prodMk_left
    refine (congrArg Measurable (funext fun t => ?_)).mp h1
    exact Measure.map_map hg measurable_prodMk_left
  · exact (Measure.isProbabilityMeasure_map_iff (hg.comp measurable_prodMk_left).aemeasurable).2 hP
  · rw [h _ (hp t), ← N79_2.map_add_gffLaw_zero hz (hl t), Measure.map_map hΨ (N25_2.measurable_add_fld _)]
    rfl

end IGBlueprint.Lib.N78_KerFin
