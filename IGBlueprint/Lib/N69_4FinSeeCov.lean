import IGBlueprint.Lib.ExtWangWuLevelEqui
import IGBlueprint.Lib.ExtMillerWuGe
import IGBlueprint.Lib.N69_1FinTyp
import IGBlueprint.Lib.N69_1FinBk2

/-!
# Node 69.4, `SeedStep`: a graph which commutes with all dilations

`Eqv k v G E`: `G` reads the line of the word `v` from the field, commutes with every dilation on the set `E` of full measure, and a field of `E` is not in `E`
after a shift by a constant. `exists_eqv`: such a pair exists for a word with all marks at `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N61_1
open IGBlueprint.Lib.ExtWangWuLevel (exists_equivariant dilField_eq_pull paired_dil dilField_dilField)
open IGBlueprint.Lib.N69_1Fin (dilF exists_typ)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField dilField_apply)

theorem dilF_eq {c : ℝ} (hc : 0 < c) (g : HField) : dilF c g = dilField (inv_pos.2 hc) g := by
  rw [dilField_eq_pull]
  show pullAdd hWin (fun z => (c : ℂ) * z) (fun _ => 0) g = pullAdd hWin (fun z => z / ((c⁻¹ : ℝ) : ℂ)) (fun _ => 0) g
  congr 1
  funext z
  push_cast
  rw [div_inv_eq_mul, mul_comm]

theorem dilField_congr {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b) (g : HField) : dilField ha g = dilField hb g := by subst h; rfl

/-- The law of the field of a scale invariant word is scale invariant. -/
theorem field_dil {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) (hvd : ∀ c, wdil c v = v) {c : ℝ} (hc : 0 < c) :
    (v.field k).map (dilField hc) = v.field k := by
  have h := paired_dil hk hv hc
  rw [hvd] at h
  have hD : Measurable (fun p : Curve × HField => (p.1.map (dilation c), dilField hc p.2)) :=
    ((measurable_cmap (N17_2Rev.continuous_dilation hc)).comp measurable_fst).prodMk ((measurable_dilField _).comp measurable_snd)
  calc (v.field k).map (dilField hc) = ((paired k v).map Prod.snd).map (dilField hc) := by rw [N37_3.paired_snd hk hv]
    _ = (paired k v).map (Prod.snd ∘ fun p : Curve × HField => (p.1.map (dilation c), dilField hc p.2)) :=
      Measure.map_map (measurable_dilField _) measurable_snd
    _ = v.field k := by rw [← Measure.map_map measurable_snd hD, h, N37_3.paired_snd hk hv]

/-- **A graph of the word `v` which commutes with all dilations.** -/
structure Eqv (k : ℝ) (v : Word) (G : HField → Curve) (E : Set HField) : Prop where
  ae : ∀ᵐ g ∂v.field k, g ∈ E ∧ G g = graphPath k v g
  inv : ∀ g ∈ E, ∀ c, 0 < c → dilF c g ∈ E ∧ G (dilF c g) = (G g).map (dilation c⁻¹)
  typ : ∀ g c, g ∈ E → shift g c ∈ E → c = 0

theorem exists_eqv {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) (hvd : ∀ c, wdil c v = v) : ∃ G E, Eqv k v G E := by
  obtain ⟨G, E, h1, h2⟩ := exists_equivariant hk hv hvd
  have hm := N37_3.mean_spec k v
  obtain ⟨T, t1, t2, t3⟩ := exists_typ (m := v.mean k) hm.1
  have t2 : ∀ᵐ f ∂v.field k, f ∈ T := t2
  let Y : Set HField := {f | ∀ᵐ t ∂(volume : Measure ℝ), dilField (Real.exp_pos t) f ∈ T}
  have hP : IsProbabilityMeasure (v.field k) := N7_1F.isProb_word k v
  have hS : MeasurableSet {p : ℝ × HField | dilField (Real.exp_pos p.1) p.2 ∈ T} := ExtWangWuLevel.measurable_dilField_exp t1
  have hY : ∀ᵐ f ∂v.field k, f ∈ Y := (Measure.ae_ae_comm (p := fun (t : ℝ) (f : HField) => dilField (Real.exp_pos t) f ∈ T) hS).1
    (Eventually.of_forall fun t => by
      have h := t2
      rw [← field_dil hk hv hvd (Real.exp_pos t)] at h
      exact ae_of_ae_map (measurable_dilField _).aemeasurable h)
  refine ⟨G, E ∩ Y, ?_, fun g hg c hc => ?_, fun g c hg hg' => ?_⟩
  · filter_upwards [h1, hY] with g a b using ⟨⟨a.1, b⟩, a.2⟩
  · rw [dilF_eq hc]
    obtain ⟨a, b⟩ := h2 g hg.1 _ (inv_pos.2 hc)
    refine ⟨⟨a, ?_⟩, b⟩
    have h3 : ∀ᵐ t ∂(volume : Measure ℝ), dilField (Real.exp_pos (t + Real.log c⁻¹)) g ∈ T :=
      (measurePreserving_add_right volume (Real.log c⁻¹)).quasiMeasurePreserving.ae hg.2
    show ∀ᵐ t ∂(volume : Measure ℝ), dilField (Real.exp_pos t) (dilField (inv_pos.2 hc) g) ∈ T
    filter_upwards [h3] with t ht
    rw [dilField_dilField _ _ (mul_pos (Real.exp_pos t) (inv_pos.2 hc))]
    rwa [dilField_congr (Real.exp_pos (t + Real.log c⁻¹)) (mul_pos (Real.exp_pos t) (inv_pos.2 hc)) (by rw [Real.exp_add, Real.exp_log (inv_pos.2 hc)])] at ht
  · have h3 : ∀ᵐ t ∂(volume : Measure ℝ), dilField (Real.exp_pos t) g ∈ T := hg.2
    have h4 : ∀ᵐ t ∂(volume : Measure ℝ), dilField (Real.exp_pos t) (shift g c) ∈ T := hg'.2
    obtain ⟨t, a, b⟩ := (h3.and h4).exists
    rw [ExtMillerWu.dil_shift] at b
    exact t3 _ _ a b

end IGBlueprint.Lib.N69_4Fin
