import IGBlueprint.Lib.N47_4FinAnn

/-!
# Node 47.4, the last cell: the change of the chart off a small half-disc

`Trans φ r`: `φ` maps the closed half-plane off the half-disc of radius `r` into the closed half-plane, real on the reals, with `∞ ↦ ∞`. If the radii go to `0` and
a point of modulus 1 stays on the circle, `φ` goes to the identity, with its divided differences (`Trans.near`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real
open InteractingSLE.R16 (IsRealBoundaryConformal)

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint

/-- A change of the chart off a half-disc. -/
structure Trans (φ : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  up : ∀ z ∈ H, r < ‖z‖ → φ z ∈ H
  real : ∀ x : ℝ, r < |x| → (φ x).im = 0
  nz : ∀ z ∈ Ann r, φ z ≠ 0
  cont : ContinuousOn φ (Ann r)
  hol : DifferentiableOn ℂ φ (H ∩ {z | r < ‖z‖})
  inj : InjOn φ (H ∩ {z | r < ‖z‖})
  far : Tendsto φ (cocompact ℂ ⊓ 𝓟 (closure H)) (cocompact ℂ)

theorem clH {z : ℂ} : z ∈ closure H ↔ 0 ≤ z.im := by
  rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
  rfl

/-- The inversion. -/
def Jn (z : ℂ) : ℂ := -z⁻¹

theorem Jn_Jn (z : ℂ) : Jn (Jn z) = z := by unfold Jn; rw [inv_neg, inv_inv, neg_neg]
theorem Jn_norm (z : ℂ) : ‖Jn z‖ = ‖z‖⁻¹ := by unfold Jn; rw [norm_neg, norm_inv]
theorem Jn_ne {z : ℂ} (h : z ≠ 0) : Jn z ≠ 0 := neg_ne_zero.2 (inv_ne_zero h)
theorem Jn_im (z : ℂ) : (Jn z).im = z.im / Complex.normSq z := by unfold Jn; rw [Complex.neg_im, Complex.inv_im]; ring
theorem Jn_H {z : ℂ} (h : z ∈ H) : Jn z ∈ H := by
  show 0 < (Jn z).im
  rw [Jn_im]
  have h1 : 0 < z.im := h
  exact div_pos h1 (Complex.normSq_pos.2 fun e => by rw [e] at h1; exact lt_irrefl _ h1)
theorem Jn_cl {z : ℂ} (h : z ∈ closure H) : Jn z ∈ closure H := by
  rw [clH] at h ⊢; rw [Jn_im]; exact div_nonneg h (Complex.normSq_nonneg z)
theorem Jn_cont : ContinuousOn Jn {0}ᶜ := (continuousOn_inv₀).neg

/-- The inverted map. -/
def Inv' (φ : ℂ → ℂ) (z : ℂ) : ℂ := if z = 0 then 0 else Jn (φ (Jn z))

theorem Trans.big {φ : ℂ → ℂ} {r : ℝ} (h : Trans φ r) {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < r⁻¹) : r < ‖Jn z‖ := by
  rw [Jn_norm]; exact (lt_inv_comm₀ h.pos (norm_pos_iff.2 h0)).2 hz

theorem Trans.boundary {φ : ℂ → ℂ} {r : ℝ} (h : Trans φ r) : IsRealBoundaryConformal (Inv' φ) 0 r⁻¹ := by
  have hH0 : ∀ {z : ℂ}, z ∈ H → z ≠ 0 := fun hz e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz
  have hb : ∀ {z : ℂ}, z ∈ ball ((0 : ℝ) : ℂ) r⁻¹ → ‖z‖ < r⁻¹ := fun hz => by simpa using hz
  have hmap : MapsTo Jn (H ∩ ball ((0 : ℝ) : ℂ) r⁻¹) (H ∩ {z | r < ‖z‖}) := fun z hz => ⟨Jn_H hz.1, h.big (hH0 hz.1) (hb hz.2)⟩
  have hdJ : DifferentiableOn ℂ Jn {0}ᶜ := (differentiableOn_inv).neg
  have hE : EqOn (Inv' φ) (Jn ∘ φ ∘ Jn) {0}ᶜ := fun z hz => ite_eq_right hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.congr ?_ (fun z hz => hE (hH0 hz.1))
    refine hdJ.comp (h.hol.comp (hdJ.mono fun z hz => hH0 hz.1) hmap) fun z hz => ?_
    exact hH0 (h.up _ (hmap hz).1 (hmap hz).2)
  · intro z hz
    have hzc : z ∈ closure H := clH.2 hz.1
    by_cases h0 : z = 0
    · subst h0
      rw [← continuousWithinAt_sdiff_self]
      have e0 : Inv' φ 0 = 0 := ite_eq_left rfl
      show Tendsto (Inv' φ) (𝓝[(QuantumZipper.Hbar ∩ ball ((0 : ℝ) : ℂ) r⁻¹) \ {0}] 0) (𝓝 (Inv' φ 0))
      rw [e0]
      have h1 : Tendsto Jn (𝓝[(QuantumZipper.Hbar ∩ ball ((0 : ℝ) : ℂ) r⁻¹) \ {0}] 0) (cocompact ℂ ⊓ 𝓟 (closure H)) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
        · rw [← Metric.cobounded_eq_cocompact]
          refine (tendsto_neg_cobounded.comp Filter.tendsto_inv₀_nhdsNE_zero).mono_left (nhdsWithin_mono _ fun w hw => hw.2)
        · filter_upwards [self_mem_nhdsWithin] with w hw using Jn_cl (clH.2 hw.1.1)
      have h2 : Tendsto Jn (cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact, ← neg_zero]
        exact Filter.tendsto_inv₀_cobounded.neg
      refine (h2.comp (h.far.comp h1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hE hw.2).symm
    · have h1 : ContinuousWithinAt (Jn ∘ φ ∘ Jn) (closure H ∩ {z | z ≠ 0 ∧ ‖z‖ < r⁻¹}) z := by
        refine ContinuousOn.continuousWithinAt ?_ ⟨hzc, h0, hb hz.2⟩
        refine Jn_cont.comp (h.cont.comp (Jn_cont.mono fun z hz => hz.2.1) fun z hz => ⟨Jn_cl hz.1, h.big hz.2.1 hz.2.2⟩) fun z hz => ?_
        exact h.nz _ ⟨Jn_cl hz.1, h.big hz.2.1 hz.2.2⟩
      have hU : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < r⁻¹} := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
      have h2 : ContinuousWithinAt (Inv' φ) (closure H ∩ {z | z ≠ 0 ∧ ‖z‖ < r⁻¹}) z := h1.congr (fun w hw => hE hw.2.1) (hE h0)
      refine (continuousWithinAt_inter (hU.mem_nhds ⟨h0, hb hz.2⟩)).1 h2 |>.mono fun w hw => clH.2 hw.1
  · intro z hz him
    by_cases h0 : z = 0
    · rw [h0]; show (Inv' φ 0).im = 0; rw [show Inv' φ 0 = 0 from ite_eq_left rfl]; rfl
    · rw [hE h0]
      show (Jn (φ (Jn z))).im = 0
      have hx : Jn z = ((Jn z).re : ℂ) := Complex.ext rfl (by rw [Jn_im, him, zero_div]; rfl)
      have h1 := h.big h0 (hb hz)
      rw [hx, Complex.norm_real, Real.norm_eq_abs] at h1
      rw [Jn_im, hx, h.real _ h1, zero_div]
  · intro z hz
    rw [hE (hH0 hz.1)]
    exact Jn_H (h.up _ (hmap hz).1 (hmap hz).2)
  · intro z hz w hw e
    rw [hE (hH0 hz.1), hE (hH0 hw.1)] at e
    have e1 : φ (Jn z) = φ (Jn w) := by have := congrArg Jn e; simpa only [Function.comp, Jn_Jn] using this
    have e2 := congrArg Jn (h.inj (hmap hz) (hmap hw) e1)
    rwa [Jn_Jn, Jn_Jn] at e2

/-- A quotient of three factors near `1`. -/
theorem ratio_near {A B A' B' : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hA : A ≠ 0) (hB : B ≠ 0) (h1 : ‖A' - A‖ ≤ δ * ‖A‖) (h2 : ‖B' - B‖ ≤ δ * ‖B‖)
    (h3 : ‖A' - B' - (A - B)‖ ≤ δ * ‖A - B‖) : ‖Jn A' - Jn B' - (Jn A - Jn B)‖ ≤ 8 * δ * ‖Jn A - Jn B‖ := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℂ, ‖a‖ ≤ δ ∧ A' = A * (1 + a) := ⟨(A' - A) / A, by
    rw [norm_div]; exact (div_le_iff₀ (norm_pos_iff.2 hA)).2 h1, by field_simp; ring⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℂ, ‖b‖ ≤ δ ∧ B' = B * (1 + b) := ⟨(B' - B) / B, by
    rw [norm_div]; exact (div_le_iff₀ (norm_pos_iff.2 hB)).2 h2, by field_simp; ring⟩
  have hlow : ∀ {a : ℂ}, ‖a‖ ≤ δ → 3 / 4 ≤ ‖1 + a‖ := fun {a} ha => by
    have := norm_sub_norm_le (1 : ℂ) (-a)
    rw [norm_neg, sub_neg_eq_add, norm_one] at this; linarith
  have ha0 : (1 + a) ≠ 0 := norm_pos_iff.1 (by linarith [hlow ha])
  have hb0 : (1 + b) ≠ 0 := norm_pos_iff.1 (by linarith [hlow hb])
  set c : ℂ := A * (1 + a) - B * (1 + b) - (A - B) with hc
  have e1 : Jn A - Jn B = (A - B) / (A * B) := by unfold Jn; field_simp; ring
  have e2 : Jn (A * (1 + a)) - Jn (B * (1 + b)) - (Jn A - Jn B) = (c - (A - B) * (a + b + a * b)) / (A * B * ((1 + a) * (1 + b))) := by
    unfold Jn; rw [hc]; field_simp; ring
  rw [e2, e1, norm_div, norm_div]
  have hAB : 0 < ‖A * B‖ := norm_pos_iff.2 (mul_ne_zero hA hB)
  have h5 : ‖c - (A - B) * (a + b + a * b)‖ ≤ 4 * δ * ‖A - B‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h6 : ‖a + b + a * b‖ ≤ 3 * δ := by
      refine (norm_add_le _ _).trans ?_
      have h7 := norm_add_le a b
      rw [norm_mul]
      have h8 : ‖a‖ * ‖b‖ ≤ 1 * δ := mul_le_mul (ha.trans (by linarith)) hb (norm_nonneg _) zero_le_one
      linarith
    have h9 := mul_le_mul_of_nonneg_left h6 (norm_nonneg (A - B))
    linarith
  have h6 : 1 / 2 ≤ ‖(1 + a) * (1 + b)‖ := by
    rw [norm_mul]
    have := mul_le_mul (hlow ha) (hlow hb) (by norm_num) (norm_nonneg _)
    linarith
  rw [norm_mul (A * B), div_le_iff₀ (mul_pos hAB (by linarith))]
  have e3 : 8 * δ * (‖A - B‖ / ‖A * B‖) * (‖A * B‖ * ‖(1 + a) * (1 + b)‖) = 8 * δ * ‖A - B‖ * ‖(1 + a) * (1 + b)‖ := by field_simp
  rw [e3]
  have h7 : 0 ≤ 8 * δ * ‖A - B‖ := by positivity
  have h8 := mul_le_mul_of_nonneg_left h6 h7
  linarith

/-- **The changes of the charts go to the identity.** -/
theorem Trans.near {φ : ℕ → ℂ → ℂ} {r : ℕ → ℝ} (h : ∀ n, Trans (φ n) (r n)) (hr : Tendsto r atTop (𝓝 0)) {z₀ : ℂ} (hz₀ : z₀ ∈ H) (h1 : ‖z₀‖ = 1)
    (h2 : ∀ n, ‖φ n z₀‖ = 1) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, r n < ρ ∧ ∀ z ∈ closure H, ∀ w ∈ closure H, ρ ≤ ‖z‖ → ρ ≤ ‖w‖ → ‖φ n w - φ n z - (w - z)‖ ≤ ε * ‖w - z‖ := by
  obtain ⟨δ, hδ, hδ4, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 8 * δ ≤ ε := ⟨min (1 / 4) (ε / 8), by positivity, min_le_left _ _, by
    linarith [min_le_right (1 / 4) (ε / 8)]⟩
  have hr' : Tendsto (fun n => (r n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall fun n => (h n).pos⟩)
  have hz00 : z₀ ≠ 0 := fun e => by rw [e] at hz₀; exact lt_irrefl (0 : ℝ) hz₀
  have hE : ∀ n, ∀ {z : ℂ}, z ≠ 0 → Inv' (φ n) z = Jn (φ n (Jn z)) := fun n z hz => ite_eq_right hz
  have hJ1 : Jn z₀ ∈ H ∧ ‖Jn z₀‖ = 1 := ⟨Jn_H hz₀, by rw [Jn_norm, h1, inv_one]⟩
  have h3 := near_id hr' (fun n => (h n).boundary) (fun n => ite_eq_left rfl) hJ1.1 hJ1.2 (fun n => by
    rw [hE n (Jn_ne hz00), Jn_Jn, Jn_norm, h2, inv_one]) (le_max_left 1 ρ⁻¹) hδ
  filter_upwards [h3, hr.eventually (gt_mem_nhds hρ)] with n h4 h5
  refine ⟨h5, fun z hz w hw hzρ hwρ => ?_⟩
  have hn0 : ∀ {z : ℂ}, ρ ≤ ‖z‖ → z ≠ 0 := fun hz => norm_pos_iff.1 (hρ.trans_le hz)
  have hR : ∀ {z : ℂ}, ρ ≤ ‖z‖ → ‖Jn z‖ ≤ max 1 ρ⁻¹ := fun hz => by
    rw [Jn_norm]; exact (inv_anti₀ hρ hz).trans (le_max_right _ _)
  have hb : ∀ {z : ℂ}, z ∈ closure H → Jn z ∈ QuantumZipper.Hbar := fun hz => clH.1 (Jn_cl hz)
  have h00 : (0 : ℂ) ∈ QuantumZipper.Hbar := show (0 : ℝ) ≤ (0 : ℂ).im by simp
  have e0 : Inv' (φ n) 0 = 0 := ite_eq_left rfl
  have key : ∀ {z : ℂ}, z ∈ closure H → ρ ≤ ‖z‖ → ‖Jn (φ n z) - Jn z‖ ≤ δ * ‖Jn z‖ := fun {z} hz hzρ => by
    have h6 := h4 0 h00 (Jn z) (hb hz) (by rw [norm_zero]; positivity) (hR hzρ)
    rwa [e0, sub_zero, sub_zero, hE n (Jn_ne (hn0 hzρ)), Jn_Jn] at h6
  have h7 := h4 (Jn z) (hb hz) (Jn w) (hb hw) (hR hzρ) (hR hwρ)
  rw [hE n (Jn_ne (hn0 hzρ)), hE n (Jn_ne (hn0 hwρ)), Jn_Jn, Jn_Jn] at h7
  have h8 := ratio_near hδ hδ4 (Jn_ne (hn0 hwρ)) (Jn_ne (hn0 hzρ)) (key hw hwρ) (key hz hzρ) h7
  rw [Jn_Jn, Jn_Jn, Jn_Jn, Jn_Jn] at h8
  exact h8.trans (mul_le_mul_of_nonneg_right hδε (norm_nonneg _))

/-- The points themselves. -/
theorem Trans.near_pt {φ : ℕ → ℂ → ℂ} {r : ℕ → ℝ} (h : ∀ n, Trans (φ n) (r n)) (hr : Tendsto r atTop (𝓝 0)) {z₀ : ℂ} (hz₀ : z₀ ∈ H) (h1 : ‖z₀‖ = 1)
    (h2 : ∀ n, ‖φ n z₀‖ = 1) {z : ℂ} (hz : z ∈ closure H) (hz0 : z ≠ 0) : Tendsto (fun n => φ n z) atTop (𝓝 z) := by
  have hr' : Tendsto (fun n => (r n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall fun n => (h n).pos⟩)
  have hz00 : z₀ ≠ 0 := fun e => by rw [e] at hz₀; exact lt_irrefl (0 : ℝ) hz₀
  have hE : ∀ n, ∀ {z : ℂ}, z ≠ 0 → Inv' (φ n) z = Jn (φ n (Jn z)) := fun n z hz => ite_eq_right hz
  have hJ1 : Jn z₀ ∈ H ∧ ‖Jn z₀‖ = 1 := ⟨Jn_H hz₀, by rw [Jn_norm, h1, inv_one]⟩
  have h5 : Tendsto (fun n => Jn (φ n z)) atTop (𝓝 (Jn z)) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    have h3 := near_id hr' (fun n => (h n).boundary) (fun n => ite_eq_left rfl) hJ1.1 hJ1.2 (fun n => by
      rw [hE n (Jn_ne hz00), Jn_Jn, Jn_norm, h2, inv_one]) (le_max_left 1 ‖Jn z‖) (show 0 < ε / (‖Jn z‖ + 1) by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h3
    refine ⟨N, fun n hn => ?_⟩
    have h6 := hN n hn.le 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp) (Jn z) (clH.1 (Jn_cl hz)) (by rw [norm_zero]; positivity) (le_max_right _ _)
    rw [show Inv' (φ n) 0 = 0 from ite_eq_left rfl, sub_zero, sub_zero, hE n (Jn_ne hz0), Jn_Jn] at h6
    rw [dist_eq_norm]
    refine h6.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (Jn z)]
  have h6 : Tendsto (fun n => Jn (Jn (φ n z))) atTop (𝓝 (Jn (Jn z))) :=
    ((Jn_cont.continuousAt (isOpen_ne.mem_nhds (Jn_ne hz0))).tendsto).comp h5
  simpa only [Jn_Jn] using h6

end IGBlueprint.Lib.N47_4Fin
