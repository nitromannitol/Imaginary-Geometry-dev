import IGBlueprint.Lib.N22_1CommonPredictor
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N21_2NormalizeRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 LQGMetric

/-- A common sequence of test evaluations of fixed mass has a Borel
reader which also reads the unpinned real translate on every section
where its pinned predictor limit exists. -/
theorem common_shift_predictor_read {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {Y : Window} {H : Ω→Fld Y} {G : Ξ→Fld Y}
    (φ : ℕ→Test Y) (k : ℝ) (hφ : ∀ n,mass (φ n)=k)
    (a b : ℕ→ℝ) {X : Ω→ℝ} {Z : Ξ→ℝ} (m n : ℝ)
    (hX : TendstoInMeasure P (fun i ω=>H ω (φ i)-a i) atTop X)
    (hZ : TendstoInMeasure Q (fun i ω=>G ω (φ i)-b i) atTop Z)
    (hd : Tendsto (fun i=>b i-a i) atTop (𝓝 (n-m))) :
    ∃ r : Fld Y→ℝ,Measurable r ∧
      (∀ᵐ ω∂P,∀ c,r (shift (H ω) c)=X ω+m+k*c) ∧
      (∀ᵐ ω∂Q,r (G ω)=Z ω+n) := by
  obtain ⟨s,hs,hS⟩ := hX.exists_seq_tendsto_ae
  obtain ⟨t,ht,hT⟩ := (hZ.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  let q := s ∘ t
  let r (y : Fld Y) := limUnder atTop (fun i=>y (φ (q i))-a (q i))+m
  have hr : Measurable r := ((StronglyMeasurable.limUnder fun i=>
    ((measurable_distOn_apply (φ (q i))).sub_const (a (q i))).stronglyMeasurable).measurable).add_const _
  refine ⟨r,hr,?_,?_⟩
  · filter_upwards [hS] with ω hω
    intro c
    have h := (hω.comp ht.tendsto_atTop).add_const (k*c)
    have he : Tendsto (fun i=>shift (H ω) c (φ (q i))-a (q i)) atTop (𝓝 (X ω+k*c)) := by
      convert h using 1
      funext i
      rw [shift_apply_window,hφ]
      change H ω (φ (q i))+c*k-a (q i)=(H ω (φ (q i))-a (q i))+k*c
      ring
    dsimp [r]
    rw [he.limUnder_eq]
    ring
  · filter_upwards [hT] with ω hω
    have h := hω.add (hd.comp (hs.tendsto_atTop.comp ht.tendsto_atTop))
    have he : Tendsto (fun i=>G ω (φ (q i))-a (q i)) atTop (𝓝 (Z ω+(n-m))) := by
      convert h using 1
      funext i
      change G ω (φ (q i))-a (q i)=
        (G ω (φ (q i))-b (q i))+(b (q i)-a (q i))
      ring
    dsimp [r]
    rw [he.limUnder_eq]
    ring

end IGBlueprint.Lib.N22_1
