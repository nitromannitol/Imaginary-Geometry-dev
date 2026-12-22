import IGBlueprint.Lib.N62_2FinClk

/-!
# Node 62.2: the frame at the right corner

`exists_left`: near the right corner there is an interval on which the chart is read on the left bank of a past of the ray, and where
the clock increases up to the corner.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Times)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm exists_frm)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {x : ℝ} {F : ℂ → ℂ} {l r a s₁ : ℝ} {τ : ℝ → ℝ}

theorem Crn.off_trace (h : Crn F z γ x l r) (hr : Lnd z γ x) {e : PlaneRay} {q : ℝ} (he : Fine e) (hR : Reads hWin z γ e q) :
    ∀ y ∈ QH, F y - z ∉ e.trace q := fun y hy hm => by
  rcases (hr.trace_iff he hR le_rfl).1 hm with h1 | ⟨t, ht, h1⟩
  · exact (h.off y hy).1 h1
  · exact (h.off y hy).2 t (hR.low (k := 0) (θ := 0) ht) h1

/-- The angles just to the right of a given one lie strictly between two starts, after a shift by periods. -/
theorem exists_sheet (y X : ℝ) : ∃ (m : ℤ) (δ : ℝ), 0 < δ ∧ ∀ u ∈ Ioo y (y + δ), u + 2 * π * m ∈ Ioo (-X) (2 * π - X) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h1 := sub_toIcoDiv_zsmul_mem_Ico hpi (-X) y
  set j := toIcoDiv hpi (-X) y
  rw [zsmul_eq_mul] at h1
  refine ⟨-j, -X + 2 * π - (y - j * (2 * π)), by linarith [h1.2], fun u hu => ?_⟩
  push_cast
  constructor <;> linarith [h1.1, hu.1, hu.2]

/-- **The frame on the left bank** near the right corner. -/
theorem exists_left {B : PlaneRay → ℝ → Prop} (hr : Lnd z γ x)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ B e q)
    (h : Crn F z γ x l r) (hC : Clock F z γ r a s₁ τ) :
    ∃ (q : ℚ) (e : PlaneRay) (t₀ b : ℝ) (gL ζ : ℂ → ℂ) (Z : ℝ → ℝ), Fine e ∧ Reads hWin z γ e q ∧ B e q ∧ a < t₀ ∧ t₀ < b ∧ b < r ∧
      Frm F z e q t₀ b gL ζ Z ∧ (∀ t ∈ Ioo t₀ b, Z t ∈ Lb e q) ∧ ∀ t ∈ Ioo t₀ b, τ t < q ∧ ∀ t' ∈ Ioo t r, τ t < τ t' := by
  obtain ⟨c, hc⟩ := exists_between hC.lt
  obtain ⟨t₀, h0, hmin⟩ := hC.last hr hc
  have h0' : t₀ ∈ Ioo a r := ⟨hc.1.trans_le h0.1, h0.2⟩
  obtain ⟨q, hq, hq1, -⟩ := hr.exists_rat (hC.mem t₀ h0').1 (hC.mem t₀ h0').1
  obtain ⟨e, he, hR, hB⟩ := hpl q hq
  -- an interval where the clock is below `q`
  have h1 : ∀ᶠ t in 𝓝 t₀, τ t < q ∧ t ∈ Ioo a r :=
    ((hC.cont.continuousAt (isOpen_Ioo.mem_nhds h0')).eventually (gt_mem_nhds hq1)).and (isOpen_Ioo.mem_nhds h0')
  obtain ⟨c₁, c₂, h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  obtain ⟨gL, ζ, Z, hf⟩ := exists_frm h.near he (h.off_trace hr he hR) (a := c₁) (b := c₂) fun t ht => by
    obtain ⟨h4, h5⟩ := h3 ht
    exact (hr.trace_iff he hR le_rfl).2 (Or.inr ⟨τ t, h4.le, hC.val t h5⟩)
  -- the sheet
  obtain ⟨m, δ, hδ, hsh⟩ := exists_sheet (Z t₀ + e.U q) (e.X q)
  have hev : ∀ᶠ t in 𝓝 t₀, Z t < Z t₀ + δ :=
    (hf.edge.cont.continuousAt (isOpen_Ioo.mem_nhds h2)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨c₃, c₄, h4, h5⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  obtain ⟨b₀, h6, h7⟩ := exists_between (lt_min h2.2 h4.2)
  have hb₀ : ∀ t ∈ Ioo t₀ b₀, t ∈ Ioo c₁ c₂ ∧ Z t + 2 * π * m + e.U q ∈ Ioo (-e.X q) (2 * π - e.X q) := fun t ht => by
    have a1 : t ∈ Ioo c₁ c₂ := ⟨h2.1.trans ht.1, ht.2.trans (h7.trans_le (min_le_left _ _))⟩
    have a2 : Z t < Z t₀ + δ := h5 ⟨h4.1.trans ht.1, ht.2.trans (h7.trans_le (min_le_right _ _))⟩
    have a3 := hf.edge.mono h2 a1 ht.1
    have a4 := hsh (Z t + e.U q) ⟨by linarith, by linarith⟩
    exact ⟨a1, by constructor <;> linarith [a4.1, a4.2]⟩
  have hf' := (hf.shift m).sub (a' := t₀) (b' := b₀) fun t ht => (hb₀ t ht).1
  set Z' : ℝ → ℝ := fun t => Z t + 2 * π * m with hZ'
  -- the tip is not met
  have htip : ∀ t ∈ Ioo t₀ b₀, Z' t + e.U q ≠ 0 := fun t ht h8 => by
    have h9 : Z' t = -e.U q := by linarith
    have h10 := hf'.value he ht (by rw [h9]; exact vis_tip he.gen he.ne q)
    rw [h9, Psi_tip, he.exp] at h10
    have h11 := (h3 (hb₀ t ht).1)
    have h12 := hC.uni t h11.2 q hq (by rw [hr.pos_plane he hR le_rfl, ← h10]; ring)
    exact h11.1.ne' h12
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hτ : ∀ t ∈ Ioo t₀ b₀, Z' t ∈ Rb e q ∪ Lb e q → τ t = T (Z' t) := fun t ht hm => by
    obtain ⟨m1, m2, m3⟩ := hT1 _ hm
    have h8 := hf'.value he ht m1
    rw [m2, he.exp] at h8
    refine (hC.uni t (h3 (hb₀ t ht).1).2 _ (hR.low (k := 0) (θ := 0) m3) ?_).symm
    rw [hr.pos_plane he hR m3, ← h8]; ring
  have hside : ∀ t ∈ Ioo t₀ b₀, Z' t ∈ Rb e q ∨ Z' t ∈ Lb e q := fun t ht => by
    have h8 := (hb₀ t ht).2
    rcases lt_or_gt_of_ne (htip t ht) with h9 | h9
    · exact Or.inr ⟨h8.1, h9⟩
    · exact Or.inl ⟨h9, h8.2⟩
  have hcont : ContinuousOn Z' (Ioo t₀ b₀) := hf'.edge.cont
  -- the whole interval lies on the left bank
  have hleft : ∀ t ∈ Ioo t₀ b₀, Z' t ∈ Lb e q := fun t ht => by
    refine (hside t ht).resolve_left fun hRb => ?_
    have h8 : ∀ u ∈ Ioo t₀ t, Z' u ∈ Rb e q := fun u hu => by
      have hu' : u ∈ Ioo t₀ b₀ := ⟨hu.1, hu.2.trans ht.2⟩
      refine (hside u hu').resolve_right fun hLb => ?_
      have h9 : ContinuousOn (fun u => Z' u + e.U q) (Icc u t) :=
        (hcont.mono fun v hv => ⟨hu.1.trans_le hv.1, hv.2.trans_lt ht.2⟩).add continuousOn_const
      obtain ⟨v, hv, h10⟩ := intermediate_value_Icc hu.2.le h9 (show (0 : ℝ) ∈ Icc _ _ from ⟨hLb.2.le, hRb.1.le⟩)
      exact htip v ⟨hu.1.trans_le hv.1, hv.2.trans_lt ht.2⟩ h10
    have h9 : ∀ u ∈ Ioo t₀ t, τ t < τ u := fun u hu => by
      have hu' : u ∈ Ioo t₀ b₀ := ⟨hu.1, hu.2.trans ht.2⟩
      rw [hτ u hu' (Or.inl (h8 u hu)), hτ t ht (Or.inl hRb)]
      exact hT2 (h8 u hu) hRb (hf'.edge.mono hu' ht hu.2)
    have h10 : Tendsto τ (𝓝[>] t₀) (𝓝 (τ t₀)) := (hC.cont.continuousAt (isOpen_Ioo.mem_nhds h0')).tendsto.mono_left nhdsWithin_le_nhds
    have h11 : τ t ≤ τ t₀ := ge_of_tendsto h10 (by filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu using (h9 u hu).le)
    exact absurd (hmin t ⟨ht.1, (h3 (hb₀ t ht).1).2.2⟩) (not_lt.2 h11)
  -- the final interval
  have hbr : b₀ < r := by
    by_contra hcon
    have h8 : max t₀ c < r := max_lt h0.2 hc.2
    have h9 : r ∈ Ioo c₁ c₂ ∨ c₂ ≤ r := by
      rcases lt_or_ge r c₂ with h | h
      · exact Or.inl ⟨h2.1.trans h0.2, h⟩
      · exact Or.inr h
    rcases h9 with h9 | h9
    · exact lt_irrefl _ (h3 h9).2.2
    · exact hcon (lt_of_lt_of_le (h7.trans_le (min_le_left _ _)) h9)
  obtain ⟨v, hv, hgap⟩ := hC.gap hr h0' hmin (b := b₀) ⟨h6, hbr⟩
  have h8 : ∀ᶠ t in 𝓝 t₀, τ t < v := (hC.cont.continuousAt (isOpen_Ioo.mem_nhds h0')).eventually (gt_mem_nhds hv)
  obtain ⟨c₅, c₆, h9, h10⟩ := mem_nhds_iff_exists_Ioo_subset.1 h8
  obtain ⟨b, h11, h12⟩ := exists_between (lt_min h6 h9.2)
  have hbb : b < b₀ := h12.trans_le (min_le_left _ _)
  have hsub : ∀ t ∈ Ioo t₀ b, t ∈ Ioo t₀ b₀ := fun t ht => ⟨ht.1, ht.2.trans hbb⟩
  refine ⟨q, e, t₀, b, _, _, Z', he, hR, hB, h0'.1, h11, hbb.trans hbr, hf'.sub hsub, fun t ht => hleft t (hsub t ht),
    fun t ht => ⟨(h3 (hb₀ t (hsub t ht)).1).1, fun t' ht' => ?_⟩⟩
  rcases lt_or_ge t' b₀ with h13 | h13
  · have h14 : t' ∈ Ioo t₀ b₀ := ⟨ht.1.trans ht'.1, h13⟩
    rw [hτ t (hsub t ht) (Or.inr (hleft t (hsub t ht))), hτ t' h14 (Or.inr (hleft t' h14))]
    exact hT3 (hleft t (hsub t ht)) (hleft t' h14) (hf'.edge.mono (hsub t ht) h14 ht'.1)
  · exact (h10 ⟨h9.1.trans ht.1, ht.2.trans (h12.trans_le (min_le_right _ _))⟩).trans (hgap t' ⟨h13, ht'.2⟩)

end IGBlueprint.Lib.N62_2Fin
