import IGBlueprint.Lib.N11_4Rdm2Fms
import MoT.S13FE
import MoT.SrfGroup

/-!
# 13.R1, part F: the laws of the fan and of the chord do not change under dilations

`Inv μ`: the law `μ` of a finite family of curves is invariant under every positive dilation. `inv_fan`, `inv_chord`.
Reason: a ray of the dilated field is the dilated ray (`N5_3.paired_dilation`; the word of a ray has its force points at `0`), and the law of the
field is invariant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec7.Dilation InteractingSLE.Sec7.Lemma725RefFull
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

/-- The law of a family of curves does not change under the dilations. -/
def Inv {n : ℕ} (μ : Measure (Fin n → Curve)) : Prop :=
  ∀ a : ℝ, 0 < a → μ.map (fun c i => (c i).map (atInfinity (mulChart (a : ℂ)))) = μ

theorem measurable_dilc {a : ℝ} (ha : 0 < a) : Measurable fun c : Curve => c.map (atInfinity (mulChart (a : ℂ))) :=
  N61_1.measurable_cmap (continuous_mulSph (Complex.ofReal_ne_zero.2 ha.ne'))

theorem measurable_dilcs {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Measurable fun (c : Fin n → Curve) i => (c i).map (atInfinity (mulChart (a : ℂ))) :=
  measurable_pi_iff.2 fun i => (measurable_dilc ha).comp (measurable_pi_apply i)

theorem inv_chord {k l r : ℝ} (hk : 0 < k) : Inv (oneCurve (adjLaw k l r)) := fun a ha => by
  have h1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  unfold oneCurve
  rw [Measure.map_map (measurable_dilcs ha) h1]
  have h2 : (adjLaw k l r).map (fun c => c.map (atInfinity (mulChart (a : ℂ)))) = adjLaw k l r := N16_1Fin.adj_dil hk ha
  conv_rhs => rw [← h2, Measure.map_map h1 (measurable_dilc ha)]
  rfl

variable {γ T x : ℝ}

/-- The field of a word at `0` and its graph under a dilation. -/
theorem word_dil {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {a : ℝ} (ha : 0 < a) (e : N61_1.wdil a w = w) :
    (w.field k).map (dilField ha) = w.field k ∧
      ∀ᵐ g ∂w.field k, graphPath k w (dilField ha g) = (graphPath k w g).map (atInfinity (mulChart (a : ℂ))) := by
  have key : (paired k w).map (fun x => (x.1.map (dilation a), dilField ha x.2)) = paired k w := by
    let c : ℝ≥0 := ⟨a⁻¹ ^ 2, sq_nonneg _⟩
    have hc : c ≠ 0 := fun h => (pow_pos (inv_pos.2 ha) 2).ne' (congrArg NNReal.toReal h)
    have hcl : (√(c : ℝ))⁻¹ = a := by
      rw [show (c : ℝ) = a⁻¹ ^ 2 from rfl, Real.sqrt_sq (inv_pos.2 ha).le, inv_inv]
    have h1 := N5_3.paired_dilation hk hw hc
    have gen : ∀ (b : ℝ) (hb : 0 < b), b = a → (paired k w).map (fun x => (x.1.map (dilation b), dilField hb x.2)) = paired k (N61_1.wdil b w) →
        (paired k w).map (fun x => (x.1.map (dilation a), dilField ha x.2)) = paired k (N61_1.wdil a w) := by
      intro b hb e h; subst e; exact h
    exact (gen _ _ hcl h1).trans (by rw [e])
  obtain ⟨hG, hg⟩ := N15_6.fieldGraph_graphPath hk hw
  have hm : Measurable fun x : Curve × HField => (x.1.map (dilation a), dilField ha x.2) :=
    (measurable_dilc ha).prodMap (measurable_dilField ha)
  constructor
  · rw [← N37_3.paired_snd hk hw]
    conv_rhs => rw [← key]
    rw [Measure.map_map (measurable_dilField ha) measurable_snd, Measure.map_map measurable_snd hm]
    rfl
  · rw [← N37_3.paired_snd hk hw]
    have hS : MeasurableSet {g | graphPath k w (dilField ha g) = (graphPath k w g).map (atInfinity (mulChart (a : ℂ)))} := by
      have : StandardBorelSpace Curve := N56_3Fin.borel_curve
      exact measurableSet_eq_fun (hG.comp (measurable_dilField ha)) ((measurable_dilc ha).comp hG)
    refine (ae_map_iff measurable_snd.aemeasurable hS).2 ?_
    have h2 : ∀ᵐ p ∂paired k w, graphPath k w (dilField ha p.2) = p.1.map (dilation a) := by
      have h3 := hg
      rw [← key] at h3
      exact ae_of_ae_map hm.aemeasurable h3
    filter_upwards [hg, h2] with p h3 h4
    exact h4.trans (by rw [h3]; rfl)

theorem wdil_ray (a T x : ℝ) : N61_1.wdil a (S13F.rayWord T x) = S13F.rayWord T x := N11_4Rdm2.wdil_adj _ _ _

theorem frame_dil {a : ℝ} (ha : 0 < a) (h : HField) : S13F.frame γ x (dilField ha h) = dilField ha (S13F.frame γ x h) := by
  refine DFunLike.ext _ _ fun φ => ?_
  unfold S13F.frame
  rw [N25_2Pin.shift_apply, dilField_apply, dilField_apply, N25_2Pin.shift_apply]
  congr 2
  exact (InteractingSLE.Chart.integral_pushTest (InteractingSLE.Chart.isConformal_dilation ha) φ).symm

theorem inv_fan (hγ : γ ∈ Ioo 0 2) {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) : Inv (fanLaw γ v) := fun a ha => by
  have hk := (S13F.flowing_sq hγ).1
  have hx := S13F.pos_mem hv
  rw [S13F.fanLaw_eq]
  set T := ∑ i, v i
  have hT : 0 < T := Finset.sum_pos (fun i _ => hv i) ⟨0, Finset.mem_univ _⟩
  have hD := measurable_dilField ha
  -- the field of the fan is invariant, seen in the frame of one ray
  have h1 : (fanData γ T).law.map (dilField ha) = (fanData γ T).law := by
    have hy : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have hf := S13F.frame_law hγ hy
    have hm := S13F.measurable_frame γ (T / 2)
    have hback : ∀ μ : Measure HField, (μ.map (S13F.frame γ (T / 2))).map (fun h => shift h (-((1 - T / 2) * lam (γ ^ 2)))) = μ := fun μ => by
      rw [Measure.map_map (S13F.measurable_shift _) hm]
      conv_rhs => rw [← Measure.map_id (μ := μ)]
      congr 1; funext h
      show shift (shift h _) _ = h
      rw [S13F.shift_shift, add_neg_cancel, S13F.shift_zero]
    refine (hback _).symm.trans (Eq.trans ?_ (hback _))
    congr 1
    rw [Measure.map_map hm hD, show S13F.frame γ (T / 2) ∘ dilField ha = dilField ha ∘ S13F.frame γ (T / 2) from funext (frame_dil ha), ← Measure.map_map hD hm, hf.2]
    exact (word_dil hk (S13F.rayWord_legal hy).1 ha (wdil_ray _ _ _)).1
  -- each ray of the dilated field is the dilated ray
  have h2 : ∀ᵐ h ∂(fanData γ T).law, ∀ i, S13F.ray γ T (S13F.pos v i) (dilField ha h) =
      (S13F.ray γ T (S13F.pos v i) h).map (atInfinity (mulChart (a : ℂ))) := by
    refine ae_all_iff.2 fun i => ?_
    have h3 := (word_dil hk (S13F.rayWord_legal (hx i)).1 ha (wdil_ray _ _ _)).2
    rw [← (S13F.frame_law hγ (hx i)).2] at h3
    filter_upwards [ae_of_ae_map (S13F.measurable_frame γ _).aemeasurable h3] with h h4
    rw [S13F.ray_eq hγ (hx i), S13F.ray_eq hγ (hx i), frame_dil ha]
    exact h4
  have hr : Measurable fun h i => S13F.ray γ T (S13F.pos v i) h := measurable_pi_iff.2 fun i => S13F.measurable_ray hγ (hx i)
  unfold S13F.raysLaw
  rw [Measure.map_map (measurable_dilcs ha) hr]
  conv_rhs => rw [← h1, Measure.map_map hr hD]
  exact Measure.map_congr (h2.mono fun h h3 => (funext h3).symm)

end MoT.S13R1
