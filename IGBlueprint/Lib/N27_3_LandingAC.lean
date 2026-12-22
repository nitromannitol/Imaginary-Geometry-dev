import IGBlueprint.Arrivals
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2FieldMeas
import IGBlueprint.Lib.N22_1MarkovCore

/-! A comparison on a corridor gives absolute continuity of the observed field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N4_6FieldCompose
open IGBlueprint.Lib.N4_6FieldRead IGBlueprint.Lib.N42_1WordField

theorem measurable_coordField {V W : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W))
    (hm : MapsTo f (points W) (points V)) (ha : ContinuousOn a (points W)) (σ : ℝ) :
    Measurable (fun h : Fld V => coordField W f a σ h) := by
  obtain ⟨Q, -, hQ, -, -⟩ := pullAdd_rule (b := fun z => -σ * a z) hd hi hm
    (continuousOn_const.mul ha)
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have h : (fun h : Fld V => coordField W f a σ h φ)
      = fun h => h (Q φ) + ∫ z, -σ * a z * φ z := funext fun h => hQ h φ
  rw [h]
  exact (LQGMetric.measurable_distOn_apply (Q φ)).add_const _

theorem landing_ac {U V : Window} (hv : V ≤ U) {C : Corridor} (hc : C.fits V)
    {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {m : ℂ → ℝ}
    (he : C.comparison V k (b.word k 0 0) m)
    {μ : Measure (Fld U)} {M : Fld U}
    (hl : μ.map (fun d => restrictField V (d + M)) = gffLaw V m) :
    μ.map (fun d => coordField C.obs C.f C.a (chi k) (d + M)) ≪
      b.law.map (restrictField C.obs) := by
  obtain ⟨-, -, -, -, -, -, hsub, -, -, -, hd, hi, hm, hl', -⟩ := hc
  have hdo := hd.mono hsub
  have hio := hi.mono hsub
  have hmo := hm.mono_left hsub
  have hao : ContinuousOn C.a (points C.obs) := hl'.1.mono hsub
  have hc1 := measurable_coordField hdo hio hmo hao (chi k)
  have hr : Measurable (fun d : Fld U => restrictField V (d + M)) :=
    (N25_2.measurable_restrictField hv).comp (N25_2.measurable_add_fld M)
  have h1 := he.1
  rw [initial_word_law hb hk, ← hl, Measure.map_map hc1 hr] at h1
  have he' : (fun d : Fld U => coordField C.obs C.f C.a (chi k) (d + M))
      = (coordField C.obs C.f C.a (chi k)) ∘ (fun d => restrictField V (d + M)) := by
    funext d
    show coordField C.obs C.f C.a (chi k) (d + M)
      = coordField C.obs C.f C.a (chi k) (restrictField V (d + M))
    unfold coordField
    have hb : ContinuousOn (fun z => -chi k * C.a z) (points C.obs) := continuousOn_const.mul hao
    have h0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points V) := continuousOn_const
    have hcomp := pullAdd_comp (U := U) (V := V) (W := C.obs) (f := id) (g := C.f)
      (a := fun _ => (0 : ℝ)) (b := fun z => -chi k * C.a z) differentiableOn_id
      (injOn_id (points V)) (show MapsTo id (points V) (points U) from hv) h0 hdo hio hmo hb
      (d + M)
    rw [← pullAdd_id_restrict hv (d + M), hcomp]
    exact pullAdd_congr_on _ (fun z _ => rfl) (fun z _ => (zero_add _).symm)
  rw [he']
  exact h1

end IGBlueprint.Lib.N27_3
