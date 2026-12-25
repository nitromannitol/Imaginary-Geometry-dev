import MoT.S13R3A
import MoT.S13R1D

/-!
# 13.R1, part H: a regular chain is regular in all charts and for all labels

`area_readings_dl`, `length_readings_dl`: the rules of 3.1 for one field `h` give the same rules for `h` in a dilated chart. The limits exist because
the measure in the new chart is not zero; the rule for additions holds for every field whose limit exists (`S03A2.Rep.weyl`), the rule for charts because
charts compose. `reg_congr`: `RegChain` depends only on the chain of surfaces. `good_of_reg`: the normal form exists for a regular chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk13 MoT.S03A2
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

variable {γ a : ℝ} {h : HField}

theorem emb_mul {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] {c : K} (hc : c ≠ 0) :
    MeasurableEmbedding fun x : K => c * x := measurableEmbedding_mulLeft₀ hc

theorem pre_mul {K : Type} [Field K] {c : K} (hc : c ≠ 0) (S : Set K) : (fun x => c⁻¹ * x) ⁻¹' S = (fun x => c * x) '' S := by
  ext x
  constructor
  · exact fun hx => ⟨_, hx, mul_inv_cancel_left₀ hc x⟩
  · rintro ⟨y, hy, rfl⟩
    show c⁻¹ * (c * y) ∈ S
    rwa [inv_mul_cancel_left₀ hc]

/-! ## Area -/

/-- The area in the dilated chart, for all sets. -/
theorem area_all (H : AreaReadings γ h) (ha : 0 < a) (S : Set ℂ) : qArea γ (dl γ a h) S = qArea γ h ((fun z => (a : ℂ) * z) '' S) := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  rw [area_map H ha, show mulChart (a : ℂ)⁻¹ = fun z => (a : ℂ)⁻¹ * z from rfl, (emb_mul (inv_ne_zero h0)).map_apply, pre_mul h0]

theorem area_readings_dl (H : AreaReadings γ h) (ha : 0 < a) : AreaReadings γ (dl γ a h) := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hlim : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ (dl γ a h)) (qArea γ (dl γ a h)) := by
    have hne : qArea γ (dl γ a h) ≠ 0 := fun e => by
      have h1 := (area_dl H ha).1
      rw [e] at h1
      exact (area_pos H).ne' h1.symm
    by_cases hex : ∃ μ, QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ (dl γ a h)) μ
    · obtain ⟨μ, hμ⟩ := hex; exact qArea_eq hμ
    · exact absurd (dite_eq_right hex) hne
  refine ⟨hlim, ⟨fun x => ?_, fun B hB hO hne => ?_⟩, fun u hu => ?_, fun V ψ hψ B hB hm => ?_⟩
  · rw [area_all H ha, image_singleton]; exact H.diffuse.1 _
  · rw [area_all H ha]
    refine H.diffuse.2 _ ?_ ((Homeomorph.mulLeft₀ _ h0).isOpenMap _ hO) (hne.image _)
    rintro _ ⟨z, hz, rfl⟩; exact (conf_mul_half ha).maps (hB hz)
  · exact qArea_unique (Rep.weyl (areaS_fits γ hWin) (area_u hu) (area_rep γ _) (area_rep γ _) hlim)
  · have hc := (conf_mul_half ha).comp hψ
    rw [area_all H ha, image_image]
    show qArea γ (chg γ V ψ (chg γ hWin (mulChart (a : ℂ)) h)) B = _
    rw [chg_comp γ (conf_mul_half ha) hψ]
    exact H.chart V _ hc B hB hm

/-! ## Length -/

theorem qLenOn_compl (γ : ℝ) (I : Set ℝ) (h : HField) : qLenOn γ I h Iᶜ = 0 := by
  unfold qLenOn
  split_ifs with H
  · exact H.choose_spec.1
  · simp

theorem qLen_zero (γ : ℝ) (h : HField) : qLen γ h {0} = 0 := by
  have := qLenOn_compl γ {0}ᶜ h
  rwa [compl_compl] at this

theorem qLen_diff (γ : ℝ) (h : HField) (S : Set ℝ) : qLen γ h S = qLen γ h (S ∩ {0}ᶜ) := by
  refine le_antisymm ?_ (measure_mono inter_subset_left)
  calc qLen γ h S ≤ qLen γ h (S ∩ {0}ᶜ ∪ {0}) := measure_mono fun x hx => by
        by_cases h : x = 0
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
    _ ≤ _ := (measure_union_le _ _).trans (by rw [qLen_zero, add_zero])

theorem tendsto_mul_half (a x : ℝ) : Tendsto (mulChart (a : ℂ)) (𝓝[points hWin] (x : ℂ)) (𝓝 ((a * x : ℝ) : ℂ)) := by
  have h1 : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
  have h2 := (h1.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  rwa [show mulChart (a : ℂ) (x : ℂ) = ((a * x : ℝ) : ℂ) by rw [Complex.ofReal_mul]; rfl] at h2

/-- The length in the dilated chart, for all sets. -/
theorem len_all (H : LengthReadings γ h) (ha : 0 < a) (S : Set ℝ) : qLen γ (dl γ a h) S = qLen γ h ((fun x => a * x) '' S) := by
  have h1 : qLen γ (dl γ a h) = (qLen γ h).map fun x => a⁻¹ * x := by
    ext B hB
    have hB' : MeasurableSet (B ∩ {0}ᶜ) := hB.inter isOpen_compl_singleton.measurableSet
    rw [Measure.map_apply (measurable_const_mul _) hB, pre_mul ha.ne', qLen_diff, qLen_diff γ h (_ '' _)]
    have e : (fun x => a * x) '' B ∩ {0}ᶜ = (fun x => a * x) '' (B ∩ {0}ᶜ) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h0⟩
        exact ⟨y, ⟨hy, fun h => h0 (by rw [show y = 0 from h]; exact mul_zero a)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h0⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, mul_ne_zero ha.ne' h0⟩
    rw [e]
    exact H.chart (mulChart (a : ℂ)) (conf_mul_half ha) {0}ᶜ isOpen_compl_singleton (fun x => a * x)
      (fun x hx => ⟨mul_ne_zero ha.ne' hx, tendsto_mul_half a x⟩) _ inter_subset_right hB'
  rw [h1, (emb_mul (inv_ne_zero ha.ne')).map_apply, pre_mul ha.ne']

theorem flat_half : FlatEdge hWin {0}ᶜ := ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem length_readings_dl (H : LengthReadings γ h) (ha : 0 < a) : LengthReadings γ (dl γ a h) := by
  have hlim : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (dl γ a h)) (qLen γ (dl γ a h)) := by
    have hne : qLen γ (dl γ a h) ≠ 0 := fun e => by
      have h1 := len_all H ha {0}ᶜ
      rw [e] at h1
      refine (H.diffuse.2 ((fun x => a * x) '' {0}ᶜ) ?_ ((Homeomorph.mulLeft₀ _ ha.ne').isOpenMap _ isOpen_compl_singleton) ⟨a * 1, 1, one_ne_zero, rfl⟩).ne h1
      rintro _ ⟨z, hz, rfl⟩; exact mul_ne_zero ha.ne' hz
    by_cases hex : ∃ μ, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (dl γ a h)) μ
    · have : qLen γ (dl γ a h) = hex.choose := dite_eq_left hex
      rw [this]; exact hex.choose_spec
    · exact absurd (dite_eq_right hex) hne
  refine ⟨hlim, ⟨fun x => ?_, fun B hB hO hne => ?_⟩, fun u hu => ?_, fun ψ hψ I hI g hg B hB hm => ?_⟩
  · rw [len_all H ha, image_singleton]; exact H.diffuse.1 _
  · rw [len_all H ha]
    refine H.diffuse.2 _ ?_ ((Homeomorph.mulLeft₀ _ ha.ne').isOpenMap _ hO) (hne.image _)
    rintro _ ⟨z, hz, rfl⟩; exact mul_ne_zero ha.ne' (hB hz)
  · have hu' : ContinuousOn u (points hWin ∪ (edgeS γ).e '' {0}ᶜ) := by
      refine hu.mono ?_
      rintro z (hz | ⟨x, hx, rfl⟩)
      · have hz' : 0 < z.im := hz
        exact ⟨hz'.le, fun e => by rw [e] at hz'; simp at hz'⟩
      · exact ⟨(Complex.ofReal_im x).ge, Complex.ofReal_ne_zero.2 hx⟩
    have hr : ∀ h : HField, Rep (edgeS γ) volume h {0}ᶜ (lenSeq γ h) := fun h => by rw [← edgeSeq_half]; exact edge_rep γ h _
    have h1 := Rep.weyl (edgeS_fits γ flat_half) hu' (hr _) (hr _) hlim
    have hex : ∃ μ, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (dl γ a h + regular hWin u)) μ := ⟨_, h1⟩
    have h2 : qLen γ (dl γ a h + regular hWin u) = hex.choose := dite_eq_left hex
    rw [h2]
    exact Vg.unique isOpen_compl_singleton hex.choose_spec h1
  · have hc := (conf_mul_half ha).comp hψ
    rw [len_all H ha, image_image]
    show qLenOn γ I (chg γ hWin ψ (chg γ hWin (mulChart (a : ℂ)) h)) B = _
    rw [chg_comp γ (conf_mul_half ha) hψ]
    refine H.chart _ hc I hI (fun x => a * g x) (fun x hx => ⟨mul_ne_zero ha.ne' (hg x hx).1, ?_⟩) B hB hm
    have h1 : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
    have h2 := (h1.tendsto (g x : ℂ)).comp (hg x hx).2
    rwa [show mulChart (a : ℂ) (g x : ℂ) = ((a * g x : ℝ) : ℂ) by rw [Complex.ofReal_mul]; rfl] at h2

theorem bankLen_apply (h : HField) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bankLen γ h s B = qLen γ h ((fun x => s.sign * x) ⁻¹' B) := by
  unfold bankLen
  rw [Measure.restrict_apply hm, inter_eq_left.2 hB, Measure.map_apply (measurable_const_mul _) hm]

theorem bank_initial (H : LengthReadings γ h) (ha : 0 < a) (s : Side) (x : ℝ) :
    bankLen γ (dl γ a h) s (Ioc 0 x) = bankLen γ h s (Ioc 0 (a * x)) := by
  rw [bankLen_apply _ s (fun y hy => hy.1) measurableSet_Ioc, bankLen_apply _ s (fun y hy => hy.1) measurableSet_Ioc, len_all H ha]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    show 0 < s.sign * (a * z) ∧ s.sign * (a * z) ≤ a * x
    rw [mul_left_comm]
    exact ⟨mul_pos ha h1, mul_le_mul_of_nonneg_left h2 ha.le⟩
  · rintro ⟨h1, h2⟩
    refine ⟨a⁻¹ * y, ?_, mul_inv_cancel_left₀ ha.ne' y⟩
    show 0 < s.sign * (a⁻¹ * y) ∧ s.sign * (a⁻¹ * y) ≤ x
    rw [mul_left_comm]
    exact ⟨mul_pos (inv_pos.2 ha) h1, (inv_mul_le_iff₀ ha).2 h2⟩

/-! ## Chains -/

/-- **Regularity depends only on the chain of surfaces.** -/
theorem reg_congr {r r' : RawChain HField} (e : plainBeads γ r = plainBeads γ r') (hr : RegChain γ r') : RegChain γ r := by
  obtain ⟨f, h1, h2⟩ := S13R3.entries e
  have hat : ∀ i l h, r i = some (l, h) → ∃ (hi : (r i).isSome) (a : ℝ) (l' : ℝ) (h' : HField),
      0 < a ∧ r' (f ⟨i, hi⟩).1 = some (l', h') ∧ h = dl γ a h' := fun i l h hi => by
    have hs : (r i).isSome := by rw [hi]; rfl
    obtain ⟨a, ha, h3⟩ := h1 ⟨i, hs⟩
    obtain ⟨⟨l', h'⟩, h4⟩ := Option.isSome_iff_exists.1 (f ⟨i, hs⟩).2
    refine ⟨hs, a, l', h', ha, h4, ?_⟩
    have e1 : fieldAt r i = h := by simp [fieldAt, hi]
    have e2 : fieldAt r' (f ⟨i, hs⟩).1 = h' := by simp [fieldAt, h4]
    rw [← e1, ← e2]; exact h3
  obtain ⟨g, g1, g2, g3⟩ := S13R3.same_data e hr
  refine ⟨fun i j hi hj hl => ?_, fun i l h hi => ?_, fun i l h hi => ?_, fun i hi => ?_, fun i s hi => ?_⟩
  · have h3 := (h2 ⟨i, hi⟩ ⟨j, hj⟩).not.1 hl.not_lt
    have h4 := (h2 ⟨j, hj⟩ ⟨i, hi⟩).not.1 hl.not_gt
    have := hr.labels _ _ (f ⟨i, hi⟩).2 (f ⟨j, hj⟩).2 (le_antisymm (not_lt.1 h4) (not_lt.1 h3))
    exact congrArg Subtype.val (f.injective (Subtype.ext this))
  · obtain ⟨hs, a, l', h', ha, h4, rfl⟩ := hat i l h hi
    have h5 := hr.area _ _ _ h4
    exact ⟨area_readings_dl h5.1 ha, fun x => by rw [(area_dl h5.1 ha).2]; exact h5.2 _⟩
  · obtain ⟨hs, a, l', h', ha, h4, rfl⟩ := hat i l h hi
    have h5 := hr.length _ _ _ h4
    exact ⟨length_readings_dl h5.1 ha, fun s x => by rw [bank_initial h5.1 ha]; exact h5.2 _ _⟩
  · rw [S13R3.prefix_eq g g1 (fun h => qArea γ h univ) g2 ⟨i, hi⟩]
    exact hr.prefix_area _ (g ⟨i, hi⟩).2
  · have := S13R3.prefix_eq g g1 (fun h => bankTotal γ h s) (fun m => g3 m s) ⟨i, hi⟩
    exact this.trans_lt (hr.prefix_length _ s (g ⟨i, hi⟩).2)

theorem good_of_reg {r : RawChain HField} (hr : RegChain γ r) : IsGood γ r := by
  have hs : ∀ i, (r i).isSome → sz (ar γ) r i = qArea γ (fieldAt r i) univ ∧ 0 < sz (ar γ) r i := fun i hi => by
    obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
    have h1 := hr.area _ _ _ e
    have e1 : sz (ar γ) r i = ar γ h := by unfold sz; rw [e]; rfl
    have e2 : fieldAt r i = h := by simp [fieldAt, e]
    rw [e1, e2, ar_eq h1.1 h1.2]
    exact ⟨rfl, area_pos h1.1⟩
  refine ⟨hr.labels, fun i hi => (hs i hi).2, fun i hi => ?_⟩
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (hr.prefix_area i hi)
  by_cases hj : (r j).isSome
  · simp only [hj, true_and, (hs j hj).1, le_refl]
  · rw [sz_none hj]; simp

end MoT.S13R1
