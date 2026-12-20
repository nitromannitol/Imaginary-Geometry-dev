import IGBlueprint.Lib.MathlibAll

/-! A measurable family of null envelopes for the images of a fixed null
set. Only measurability at fixed arguments and a pointwise Lipschitz bound
near the point of interest are required. No regularity is needed at other
samples. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N61_1

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem null_cover_step {N : Set ℝ} (hN : volume N = 0)
    (F : Ω → ℝ → ℝ) (hm : ∀ z, Measurable fun ω => F ω z)
    {δ : ℝ} (hδ : 0 < δ) (L : ℕ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ E : Set (Ω × ℝ), MeasurableSet E ∧
      (∀ ω, volume (Prod.mk ω ⁻¹' E) ≤ L * ε) ∧
      ∀ ω x, x ∈ N → (∀ z, dist z x < δ →
        dist (F ω z) (F ω x) ≤ L * dist z x) → (ω,F ω x) ∈ E := by
  obtain ⟨t,r,hcount,-,hr,hcover,hvol⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume hε (fun _ => Ioo 0 δ) N
      (fun x _ d hd => by
        obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hδ hd)
        exact ⟨u,⟨hu,hu'.trans_le (min_le_left _ _)⟩,hu,hu'.trans_le (min_le_right _ _)⟩)
  rw [hN,zero_add] at hvol
  haveI : Encodable t := hcount.toEncodable
  let S (z : t) := {p : Ω × ℝ | dist p.2 (F p.1 z) ≤ (L : ℝ) * r z}
  refine ⟨⋃ z : t, S z,MeasurableSet.iUnion fun z =>
    measurableSet_le (measurable_snd.dist ((hm z).comp measurable_fst)) measurable_const,?_,?_⟩
  · intro ω
    have he (z : t) : Prod.mk ω ⁻¹' S z = closedBall (F ω z) ((L : ℝ) * r z) := rfl
    rw [preimage_iUnion]
    refine (measure_iUnion_le _).trans ?_
    calc
      _ = ∑' z : t, (L : ℝ≥0∞) * volume (closedBall (z : ℝ) (r z)) := by
        refine tsum_congr fun z => ?_
        rw [he,Real.volume_closedBall,Real.volume_closedBall,
          mul_left_comm (2 : ℝ) (L : ℝ),ENNReal.ofReal_mul (Nat.cast_nonneg L),
          ENNReal.ofReal_natCast]
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; gcongr
  · intro ω x hx hF
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcover hx)
    have hzx : dist z x ≤ r z := by rw [dist_comm]; exact hxz
    refine mem_iUnion.mpr ⟨⟨z,hz⟩,?_⟩
    change dist (F ω x) (F ω z) ≤ (L : ℝ) * r z
    rw [dist_comm]
    exact (hF z (hzx.trans_lt (hr z hz).2)).trans
      (mul_le_mul_of_nonneg_left hzx (Nat.cast_nonneg L))

theorem measurable_null_envelope {N : Set ℝ} (hN : volume N = 0)
    (F : Ω → ℝ → ℝ) (hm : ∀ z, Measurable fun ω => F ω z) :
    ∃ E : Set (Ω × ℝ), MeasurableSet E ∧ (∀ ω, volume (Prod.mk ω ⁻¹' E) = 0) ∧
      ∀ ω x, x ∈ N → (∃ δ > 0, ∃ C : ℝ, ∀ z, dist z x < δ →
        dist (F ω z) (F ω x) ≤ C * dist z x) → (ω,F ω x) ∈ E := by
  let r (k : ℕ) := 1 / ((k : ℝ)+1)
  let e (n : ℕ) := ENNReal.ofReal (r n)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have he (n : ℕ) : e n ≠ 0 := (ENNReal.ofReal_pos.mpr (hr n)).ne'
  choose E hE hvol hmem using fun k L n : ℕ => null_cover_step hN F hm (hr k) L (he n)
  refine ⟨⋃ k : ℕ, ⋃ L : ℕ, ⋂ n : ℕ, E k L n, MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun L => MeasurableSet.iInter fun n => hE k L n,?_,?_⟩
  · intro ω
    simp only [preimage_iUnion,preimage_iInter]
    refine measure_iUnion_null fun k => measure_iUnion_null fun L => ?_
    have he0 : Tendsto e atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun n => (L : ℝ≥0∞) * e n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) he0
        (Or.inr (ENNReal.natCast_ne_top _))
    refine le_antisymm (ge_of_tendsto' ht fun n =>
      (measure_mono (iInter_subset _ n)).trans (hvol k L n ω)) bot_le
  · rintro ω x hx ⟨δ,hδ,C,h⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨L,hL⟩ := exists_nat_ge C
    refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨L,mem_iInter.mpr fun n =>
      hmem k L n ω x hx fun z hz => ?_⟩⟩
    exact (h z (hz.trans hk)).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)

end IGBlueprint.Lib.N61_1
