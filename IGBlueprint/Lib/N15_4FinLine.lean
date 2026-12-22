import IGBlueprint.Lib.N15_4FinHit
import IGBlueprint.Lib.N15_4FinTail
import IGBlueprint.Lib.N15_4FinOver
import IGBlueprint.Lib.N6_3FinNull

/-!
# Node 15.4: the line from the left root lands low when the holder does

* `LowHit J H₀ c`: the curve visits `J` with its part up to the visit of imaginary part `< H₀`;
* `ae_no_low`: if the line from `y` has no low visit of `J`, it cannot meet the holder before a
  low visit of `J` by the holder with its part up to the contact low;
* **`low_of_holder`**: if with positive probability the holder has a low visit of `J`, after which
  it has no point of `[-x₀, 0]`, then with positive probability the line from `-x₀` has one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin
  IGBlueprint.Lib.N6_3Fin

local notation "I" => unitInterval

/-- A visit of `J` with the part up to the visit of imaginary part `< H₀`. -/
def LowHit (J : Set ℝ) (H₀ : ℝ) (c : Curve) : Prop :=
  ∃ t ∈ I, c.run t ∈ realPt '' J ∧ ∀ v ∈ Icc 0 t, c.run v ∈ low H₀

section Line

variable {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {J : Set ℝ} {H₀ : ℝ}

include hk hb in
theorem ae_no_low {y : ℝ} (hl : (b.word k y 0).legal)
    (h0 : chordal k (b.word k y 0) {d | LowHit J H₀ (d.map (translate (y : ℂ)))} = 0) :
    ∀ᵐ ω ∂paired k (b.word k 0 0), N4_5I.Good ω.1 → ∀ T ∈ Ioo (0 : ℝ) 1,
      ω.1.run T ∈ realPt '' J → (∀ t ∈ Icc 0 T, ω.1.run t ∈ low H₀) →
      ∀ σ ∈ Ioo 0 T, ∀ τ ∈ I, ω.1.run σ = (rootLine k b y ω.2).run τ → ω.1.run σ ≠ realPt y →
        (∀ r ∈ Icc 0 τ, (rootLine k b y ω.2).run r ∈ low H₀) → False := by
  have := isProb_paired hk.1 b 0 0
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hlines⟩ := exists_lines hk hb y
  have hwo := N5_2.word_ordered b k y 0
  have hrd := IGBlueprint.Lib.N5_2Fin.ready_of_cum hwo fun s => hl.2 s 0 le_rfl
  have hgl := N15_6.hasLawOn_graphPath hk.1 hwo
  have h3 : ∀ᵐ d ∂chordal k (b.word k y 0), N4_5I.Good d ∧
      ¬LowHit J H₀ (d.map (translate (y : ℂ))) :=
    (N4_5I.C3a k _ ⟨hk.1, hk.2.le⟩ hrd hl).and (measure_eq_zero_iff_ae_notMem.1 h0)
  rw [← hgl.2] at h3
  have h4 := ae_of_ae_map hgl.1 h3
  rw [← shift_law hk.1 hb (paired_gff hk.1 hb) y] at h4
  have h5 := ae_of_ae_map ((measurable_shiftField y).comp measurable_snd).aemeasurable h4
  have hc := N5_2.continuous_translate (y : ℂ)
  filter_upwards [hlines, h5] with ω ⟨a1, a2, a3, a4, a5⟩ ⟨a6, a7⟩ hg T hT hTJ hTl σ hσ τ hτ he hne hlow
  have e1 : completedTrace (η₁ ω) (ζ₁ ω) = ω.1 := a3.symm
  have e2 : completedTrace (η₂ ω) (ζ₂ ω) = rootLine k b y ω.2 := a4.symm
  have hst : (rootLine k b y ω.2).start = realPt y := by
    show (Curve.map _ _).start = _
    rw [map_start_of hc]
    refine (congrArg (translate (y : ℂ)) a6.2.1).trans ?_
    show pt ((0 : ℂ) + (y : ℂ)) = pt (y : ℂ)
    rw [zero_add]
  have hfi : (rootLine k b y ω.2).finish = pole := by
    show (Curve.map _ _).finish = pole
    rw [map_finish_of hc]
    exact congrArg (translate (y : ℂ)) a6.2.2.1
  obtain ⟨t, ht, hte, htv⟩ := follow_contact a1 a2 a5 (by rw [e1]; exact hg.1)
    (by rw [e2]; exact hfi) hσ.1 hσ.2 hT.2 hτ (by rw [e1, e2]; exact he)
    (by rw [e2, hst, ← he]; exact hne) (S := low H₀) (by rw [e1]; exact hTl)
    (by rw [e2]; exact hlow)
  rw [e1, e2] at hte
  rw [e2] at htv
  have a8 : ¬LowHit J H₀ (rootLine k b y ω.2) := a7
  exact a8 ⟨t, ht, by rw [hte]; exact hTJ, htv⟩

open InteractingSLE.Certify2426 in
include hk hb in
/-- **The line from the left root lands low with positive probability.** -/
theorem low_of_holder (h41 : Local41 k) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hl : (b.word k (-x₀) 0).legal) (hr0 : (b.word k 0 0).ready) (hH : 0 < H₀) {F : Set ℂ}
    (hF : ∀ z ∈ F, z.im < H₀) (hxF : ((-x₀ : ℝ) : ℂ) ∉ F)
    (hpos : 0 < chordal k (b.word k 0 0) {c | N4_5I.Good c ∧ Past J F (Icc (-x₀) 0) c}) :
    0 < chordal k (b.word k (-x₀) 0)
      {d | LowHit J H₀ (d.map (translate ((-x₀ : ℝ) : ℂ)))} := by
  by_contra hn
  have h0 := nonpos_iff_eq_zero.1 (not_lt.1 hn)
  have hprob := isProb_paired hk.1 b 0 0
  have hwo := N5_2.word_ordered b k (-x₀) 0
  have hr : ∀ s, -2 < (b.word k (-x₀) 0).cum s 0 := fun s => hl.2 s 0 le_rfl
  obtain ⟨Φ⟩ := nonempty_fam h41 (IGBlueprint.Lib.N5_2Fin.ready_of_cum hwo hr)
  have hgood : ∀ᵐ ω ∂paired k (b.word k 0 0), Φ.good (shiftField (-x₀) ω.2) := by
    have h1 := Φ.ae_good hk.1 hwo
    rw [← shift_law hk.1 hb (paired_gff hk.1 hb) (-x₀)] at h1
    exact ae_of_ae_map ((measurable_shiftField (-x₀)).comp measurable_snd).aemeasurable h1
  have hno := ae_condKernel (ae_no_low hk hb hl h0)
  have hpock := completed_pocket ⟨hk.1, hk.2.le⟩ hr0
  refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  rw [← N15_6.paired_fst hk.1 (N5_2.word_ordered b k 0 0)]
  filter_upwards [hpock, ae_condKernel hgood, hno] with c h1 h2 h3 ⟨hc, T, hT, hTJ, hTF, hav⟩
  have hTlow : ∀ t ∈ Icc 0 T, c.run t ∈ low H₀ := fun t ht => image_mono hF (hTF t ht)
  have hxc : realPt (-x₀) ∉ c.trace := by
    rintro ⟨t, ht, he⟩
    rcases le_total t T with h | h
    · obtain ⟨z, hz, hze⟩ := hTF t ⟨ht.1, h⟩
      have e : z = ((-x₀ : ℝ) : ℂ) := OnePoint.coe_injective (hze.trans he)
      exact hxF (e ▸ hz)
    · exact hav t ⟨h, ht.2⟩ ⟨-x₀, ⟨le_rfl, by linarith⟩, he.symm⟩
  obtain ⟨p, hp, hside, hbase, hfT⟩ := exists_left hc hx₀ hav hxc
  obtain ⟨h, hA, τ, hτ, σ, hσ, he, hlow⟩ := pocket_near hk h41 hb hH hr Φ hc.1 hp hside hbase
    ⟨hT.1.le, hT.2.le⟩ hfT hTlow (h1 hc.2.2.1 p hp) h2 h3
  refine hA hc T hT hTJ hTlow σ ⟨hp.1.trans_lt hσ.1, hσ.2⟩ τ hτ he (fun h' => hxc ?_) hlow
  rw [← h']
  exact mem_image_of_mem _ ⟨hp.1.trans hσ.1.le, (hσ.2.trans hT.2).le⟩

end Line

end IGBlueprint.Lib.N15_4Fin
