import IGBlueprint.Lib.N21_2MeasureLimit
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N22_1

/-- A common sequence of collar tests determines the same Borel
regression reader for two Gaussian laws. The deterministic correction
for the difference of their means is retained in the reader. -/
theorem common_predictor_read {Ω Ξ Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace Y] {P : Measure Ω} {Q : Measure Ξ}
    {H : Ω→Y} {G : Ξ→Y} {f : ℕ→Y→ℝ} (hf : ∀ n,Measurable (f n))
    (a b : ℕ→ℝ) {X : Ω→ℝ} {Z : Ξ→ℝ} {d : ℝ}
    (hX : TendstoInMeasure P (fun n ω=>f n (H ω)-a n) atTop X)
    (hZ : TendstoInMeasure Q (fun n ω=>f n (G ω)-b n) atTop Z)
    (hd : Tendsto (fun n=>b n-a n) atTop (𝓝 d)) :
    ∃ r : Y→ℝ,Measurable r ∧
      (∀ᵐ ω∂P,r (H ω)=X ω) ∧ (∀ᵐ ω∂Q,r (G ω)=Z ω+d) := by
  obtain ⟨s,hs,hS⟩ := hX.exists_seq_tendsto_ae
  obtain ⟨t,ht,hT⟩ := (hZ.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  let q := s ∘ t
  let r (y : Y) := limUnder atTop (fun n=>f (q n) y-a (q n))
  have hr : Measurable r :=
    (StronglyMeasurable.limUnder fun n=>
      ((hf (q n)).sub_const (a (q n))).stronglyMeasurable).measurable
  refine ⟨r,hr,?_,?_⟩
  · filter_upwards [hS] with ω hω
    exact (hω.comp ht.tendsto_atTop).limUnder_eq
  · filter_upwards [hT] with ω hω
    have h := hω.add (hd.comp (hs.tendsto_atTop.comp ht.tendsto_atTop))
    apply Tendsto.limUnder_eq
    convert h using 1
    funext n
    change f (q n) (G ω)-a (q n)=
      (f (q n) (G ω)-b (q n))+(b (q n)-a (q n))
    ring

end IGBlueprint.Lib.N22_1
