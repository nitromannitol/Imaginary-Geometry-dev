import IGBlueprint.Lib.N71_2FinRdd
import IGBlueprint.Lib.N35_4FinRad

/-!
# Node 71.2: null tips of a whole radial path

`ae_radial_tips`: for a legal circle word with total force above `-2` and `4 < q`, off a null set of times
the tips of the radial path are in one null subset of the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N35_4FinSew (len len_pos len_le exists_len)
open IGBlueprint.Lib.N35_4FinRad (Fine)

/-- Off a null set of times the tips are in one null subset of the disk. -/
def RTips (r : Radial) : Prop :=
  ∃ (N : Set ℝ) (Z : Set ℂ), volume N = 0 ∧ Z ⊆ D ∧ volume Z = 0 ∧ ∀ t : ℝ≥0, (t : ℝ) ∉ N → r.tip t ∈ Z

theorem null_image_disk {f : ℂ → ℂ} {E : Set ℂ} (hf : DifferentiableOn ℂ f D) (hE : E ⊆ D) (h0 : volume E = 0) :
    volume (f '' E) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx => ((hf x (hE hx)).mono hE).restrictScalars ℝ) h0

theorem rtips_of {r : Radial} (hr : Fine r) (h : ∀ (s : ℚ) (n : ℕ), (r.rest (s:ℝ).toNNReal).valid ∧ SoftT (len n) (r.rest (s:ℝ).toNNReal)) :
    RTips r := by
  classical
  have hrl : ∀ s' : ℝ≥0, (r.rest s').life = ⊤ := fun s' => by
    change r.life-s' = ⊤
    rw [hr.life]; exact ENNReal.top_sub_coe
  let σ : ℚ → ℝ≥0 := fun s => (s:ℝ).toNNReal
  have hcs : ∀ s, Continuous (r.rest (σ s)).W := fun s => hr.cont.comp (continuous_const.add continuous_id)
  have key : ∀ i : ℚ × ℕ, ∃ (N : Set ℝ) (Z : Set ℂ), volume N = 0 ∧ Z ⊆ D ∧ volume Z = 0 ∧
      ((∀ v ≤ len i.2, |(r.rest (σ i.1)).W v-(r.rest (σ i.1)).W 0| ≤ π/16) →
        ∀ t ≤ len i.2, (t:ℝ) ∉ N → radialTip (r.rest (σ i.1)).W t ∈ Z) := fun i => by
    by_cases ho : ∀ v ≤ len i.2, |(r.rest (σ i.1)).W v-(r.rest (σ i.1)).W 0| ≤ π/16
    · obtain ⟨h1, h2⟩ := h i.1 i.2
      have hT : ((len i.2 : ℝ≥0) : ℝ≥0∞) < (r.rest (σ i.1)).life := by rw [hrl]; exact ENNReal.coe_lt_top
      obtain ⟨h4, h5⟩ := valid_window (hcs i.1) h1 hT
      obtain ⟨N, a1, a2, a3⟩ := dt_of_cov h4 h5 (h2 hT fun v => ho _ (min_le_left _ _))
      refine ⟨N, _, a1, ?_, a3, fun _ t ht hN => ⟨t, ⟨ht, hN⟩, rfl⟩⟩
      rintro _ ⟨t, ht, rfl⟩; exact a2 t ht.1 ht.2
    · exact ⟨∅, ∅, measure_empty, empty_subset _, measure_empty, fun h => absurd h ho⟩
  choose N Z hN hZD hZ ht using key
  have hgen : ∀ t, diskGenerated r.W t := fun t => hr.valid.2 t (hr.lt t)
  refine ⟨{0} ∪ ⋃ i : ℚ × ℕ, (fun t : ℝ => t - σ i.1) ⁻¹' N i, ⋃ i : ℚ × ℕ, radialInv r.W (σ i.1) '' Z i, ?_, ?_, ?_, fun t htN => ?_⟩
  · refine measure_union_null (measure_singleton _) (measure_iUnion_null fun i => ?_)
    rw [show (fun t : ℝ => t - σ i.1) = fun t : ℝ => t + (-(σ i.1 : ℝ)) from funext fun t => sub_eq_add_neg _ _,
      measure_preimage_add_right]
    exact hN i
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (hgen (σ i.1)).2.2.1.mapsTo (hZD i hz)
    rw [(hgen (σ i.1)).2.2.2.2.2] at h1
    exact (connectedComponentIn_subset _ _ h1).1
  · exact measure_iUnion_null fun i => null_image_disk (hgen (σ i.1)).2.1 (hZD i) (hZ i)
  have ht0 : 0 < t := pos_iff_ne_zero.2 fun h0 => htN (.inl (by rw [h0]; rfl))
  obtain ⟨δ,hδ,hosc⟩ := Metric.continuousAt_iff.1 (hr.cont.continuousAt (x := t)) (π/32) (by positivity)
  obtain ⟨n,hn⟩ := exists_len hδ
  have ht₁r : (0:ℝ) < t := by exact_mod_cast ht0
  obtain ⟨s,hs1,hs2⟩ := exists_rat_btwn (show max ((t:ℝ)-len n) 0 < t from
    max_lt (by linarith [NNReal.coe_pos.2 (len_pos n)]) ht₁r)
  have hs0 : (0:ℝ) < s := (le_max_right _ _).trans_lt hs1
  have hs3 : (t:ℝ)-len n < s := (le_max_left _ _).trans_lt hs1
  have hsc : (σ s:ℝ) = s := Real.coe_toNNReal _ hs0.le
  have hst : σ s < t := by rw [← NNReal.coe_lt_coe,hsc]; exact hs2
  have hadd : σ s+(t-σ s) = t := add_tsub_cancel_of_le hst.le
  have hlen : t-σ s ≤ len n := by
    rw [tsub_le_iff_right,← NNReal.coe_le_coe,NNReal.coe_add,hsc]
    linarith
  have hd (v : ℝ≥0) (hv' : v ≤ len n) : |r.W (σ s+v)-r.W t| < π/32 := by
    have h1 : (v:ℝ) ≤ len n := by exact_mod_cast hv'
    have := hosc (x := σ s+v) (by
      rw [NNReal.dist_eq,NNReal.coe_add,hsc,abs_lt]
      constructor <;> linarith [v.2])
    rwa [Real.dist_eq] at this
  have h1 := ht (s, n) (fun v hv' => by
    change |r.W (σ s+v)-r.W (σ s+0)| ≤ π/16
    have h1 := abs_lt.1 (hd v hv')
    have h2 := abs_lt.1 (hd 0 bot_le)
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]) (t-σ s) hlen (fun hh => htN (.inr (mem_iUnion.2 ⟨(s, n), by
      rw [NNReal.coe_sub hst.le] at hh; exact hh⟩)))
  refine mem_iUnion.2 ⟨(s, n), _, h1, ?_⟩
  have h2 := (h s n).1.2 (t-σ s) (by rw [hrl]; exact ENNReal.coe_lt_top)
  have h3 := radialTip_add hr.cont (hgen (σ s)).1 h2.1
  rw [hadd] at h3
  exact h3.symm

/-- **The tips of a radial path.** -/
theorem ae_radial_tips (hTip : TipStep.{0}) {q μ : ℝ} (hq4 : 4 < q) {a : CircleWord} (ha : a.legal) (hc : -2 < a.total) :
    ∀ᵐ r ∂radial q μ a, Fine r ∧ RTips r := by
  have hq : 0 < q := by linarith
  have hrest := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun n : ℕ =>
    ae_rest_tips (μ := μ) hTip hq4 ha.1 (N35_4FinRad.not_killed hq ha hc) (s:ℝ).toNNReal (len_pos n) (len_le n)
  filter_upwards [N35_4FinRad.ae_fine (μ := μ) hq ha hc,hrest] with r hr h
  exact ⟨hr, rtips_of hr fun s n => h s n (hr.lt _)⟩

end IGBlueprint.Lib.N71_2Fin
