import MoT.S16C3BB
import MoT.S13OA
import MoT.Sk16C1

/-!
# Piece 16.C3a, part B: the beads of the slit cone have lengths which can be read in every chart

`Rd γ h`: the length of `h` is diffuse with full support, and follows every chart. It does not depend on the scale of the chart (`Rd.dil`), and almost
surely every bead of every list of the pieces of the slit cone has it (`ae_rd`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C3A

/-- What is used of `LengthReadings`: diffuse with full support, and the rule for charts. -/
structure Rd (γ : ℝ) (h : HField) : Prop where
  diffuse : diffuseSupport {0}ᶜ (qLen γ h)
  chart : ∀ ψ : ℂ → ℂ, Conf ψ hWin hWin → ∀ I : Set ℝ, IsOpen I → ∀ g : ℝ → ℝ,
    (∀ x ∈ I, g x ≠ 0 ∧ Tendsto ψ (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) →
    ∀ B ⊆ I, MeasurableSet B → qLenOn γ I (chg γ hWin ψ h) B = qLen γ h (g '' B)

theorem Rd.of {γ : ℝ} {h : HField} (H : LengthReadings γ h) : Rd γ h := ⟨H.diffuse, H.chart⟩

/-- The length in the chart `z ↦ a z`. -/
theorem Rd.map {γ : ℝ} {h : HField} (H : Rd γ h) {a : ℝ} (ha : 0 < a) (B : Set ℝ) :
    qLen γ (chg γ hWin (mulChart a) h) B = qLen γ h ((fun x => a * x) '' B) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha.ne')).toMeasurableEquiv
  have h1 : ∀ B : Set ℝ, e ⁻¹' B = (fun x => a * x) '' B := fun B => by
    ext x
    constructor
    · exact fun hx => ⟨a⁻¹ * x, hx, mul_inv_cancel_left₀ ha.ne' x⟩
    · rintro ⟨y, hy, rfl⟩; show a⁻¹ * (a * y) ∈ B; rwa [inv_mul_cancel_left₀ ha.ne']
  suffices h2 : qLen γ (chg γ hWin (mulChart a) h) = (qLen γ h).map e by rw [h2, e.map_apply, h1]
  ext B hB
  have h0 : ∀ B, qLen γ h B = qLen γ h (B ∩ {0}ᶜ) := fun B =>
    (measure_inter_conull (by rw [compl_compl]; exact H.diffuse.1 0)).symm
  have hz : qLen γ (chg γ hWin (mulChart a) h) {0} = 0 := by
    by_cases he : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (chg γ hWin (mulChart a) h)) ν
    · have e1 : qLen γ (chg γ hWin (mulChart a) h) = he.choose := dite_eq_left he
      rw [e1]; have := he.choose_spec.1; rwa [compl_compl] at this
    · have e1 : qLen γ (chg γ hWin (mulChart a) h) = 0 := dite_eq_right he
      rw [e1]; rfl
  rw [e.map_apply, h1, ← measure_inter_conull (s := B) (t := {0}ᶜ) (by rw [compl_compl]; exact hz)]
  refine (H.chart _ (conf_mul_half ha) {0}ᶜ isOpen_compl_singleton (fun x => a * x) (S16C3B.edgeChart_mul ha).2.2 _ inter_subset_right
    (hB.inter (measurableSet_singleton _).compl)).trans ?_
  rw [h0 ((fun x => a * x) '' B)]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, mul_ne_zero ha.ne' hy0⟩
  · rintro ⟨⟨y, hy, rfl⟩, h3⟩; exact ⟨y, ⟨hy, fun h4 => h3 (by show a * y = 0; rw [show y = 0 from h4, mul_zero])⟩, rfl⟩

theorem Rd.dil {γ : ℝ} {h : HField} (H : Rd γ h) {a : ℝ} (ha : 0 < a) : Rd γ (chg γ hWin (mulChart a) h) := by
  have hc : Continuous fun x : ℝ => a * x := continuous_const_mul _
  refine ⟨⟨fun x => ?_, fun B hB ho hne => ?_⟩, fun ψ hψ I hI g hg B hB hm => ?_⟩
  · rw [H.map ha, image_singleton]; exact H.diffuse.1 _
  · rw [H.map ha]
    refine H.diffuse.2 _ ?_ ((Homeomorph.mulLeft₀ a ha.ne').isOpenMap _ ho) (hne.image _)
    rintro _ ⟨x, hx, rfl⟩; exact mul_ne_zero ha.ne' (hB hx)
  · rw [H.map ha, chg_comp γ (conf_mul_half ha) hψ, ← image_comp]
    refine H.chart _ ((conf_mul_half ha).comp hψ) I hI (fun x => a * g x) (fun x hx => ⟨mul_ne_zero ha.ne' (hg x hx).1, ?_⟩) B hB hm
    have h1 : Continuous (mulChart a) := continuous_const.mul continuous_id
    have h2 := (h1.tendsto (g x : ℂ)).comp (hg x hx).2
    simpa [mulChart] using h2

/-- **The rule for one bank**: the chart `ψ` takes the bank `s` into the bank `s`, by `g`. -/
theorem Rd.bank {γ : ℝ} {h : HField} (H : Rd γ h) {ψ : ℂ → ℂ} (hψ : Conf ψ hWin hWin) {s : Side} {g : ℝ → ℝ}
    (hg : ∀ x > 0, 0 < g x ∧ Tendsto ψ (𝓝[points hWin] ((s.sign * x : ℝ) : ℂ)) (𝓝 ((s.sign * g x : ℝ) : ℂ)))
    (hd : ∃ t, diffuseSupport (Ioi 0) (bankLen γ (chg γ hWin ψ h) t)) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B)
    (hm' : MeasurableSet (g '' B)) : bankLen γ (chg γ hWin ψ h) s B = bankLen γ h s (g '' B) := by
  obtain ⟨t, ht⟩ := hd
  have hl : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (chg γ hWin ψ h)) (qLen γ (chg γ hWin ψ h)) := by
    by_cases he : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (chg γ hWin ψ h)) ν
    · obtain ⟨ν, hν⟩ := he; rw [S10.qLen_eq hν]; exact hν
    · have h0 : qLen γ (chg γ hWin ψ h) = 0 := dite_eq_right he
      have := ht.2 (Ioi 0) subset_rfl isOpen_Ioi nonempty_Ioi
      simp [bankLen, h0] at this
  have hr := QuantumZipper.E1.isVagueLimitOnR_restrict_open hl (S13O.isOpen_ray s) (S13O.ray_subset s)
  have e1 : qLenOn γ s.ray (chg γ hWin ψ h) = (qLen γ (chg γ hWin ψ h)).restrict s.ray := by
    have he : ∃ ν, QuantumZipper.IsVagueLimitOnR s.ray (lenSeq γ (chg γ hWin ψ h)) ν := ⟨_, hr⟩
    have h1 : qLenOn γ s.ray (chg γ hWin ψ h) = he.choose := dite_eq_left he
    rw [h1]
    exact QuantumZipper.LocalRule.isVagueLimitOnR_unique (S13O.isOpen_ray s) he.choose_spec hr
  have hb : (fun x => s.sign * x) '' B ⊆ s.ray := by
    rintro _ ⟨x, hx, rfl⟩
    show 0 < s.sign * (s.sign * x)
    rw [← mul_assoc, S16C3B.sign_sq, one_mul]; exact hB hx
  have hgB : g '' B ⊆ Ioi 0 := by rintro _ ⟨x, hx, rfl⟩; exact (hg x (hB hx)).1
  have hbm : MeasurableSet ((fun x => s.sign * x) '' B) :=
    (Homeomorph.mulLeft₀ s.sign (S16C3B.sign_ne s)).toMeasurableEquiv.measurableSet_image.2 hm
  rw [S13O.bankLen_apply γ _ s hB hm, S13O.bankLen_apply γ _ s hgB hm']
  have e2 : qLen γ (chg γ hWin ψ h) ((fun x => s.sign * x) '' B) = qLenOn γ s.ray (chg γ hWin ψ h) ((fun x => s.sign * x) '' B) := by
    rw [e1, Measure.restrict_apply hbm, inter_eq_left.2 hb]
  rw [e2, H.chart ψ hψ s.ray (S13O.isOpen_ray s) (fun x => s.sign * g (s.sign * x)) (fun x hx => ?_) _ hb hbm, ← image_comp, ← image_comp]
  · refine congrArg _ (image_congr fun x _ => ?_)
    show s.sign * g (s.sign * (s.sign * x)) = s.sign * g x
    rw [← mul_assoc s.sign s.sign x, S16C3B.sign_sq, one_mul]
  · obtain ⟨h1, h2⟩ := hg (s.sign * x) hx
    rw [← mul_assoc, S16C3B.sign_sq, one_mul] at h2
    exact ⟨mul_ne_zero (S16C3B.sign_ne s) h1.ne', h2⟩

/-- **Almost surely every bead of every list has such lengths.** -/
theorem ae_rd {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d → ∀ m, (d.out m).isSome → Rd γ (fieldAt d.out m) := by
  have h1 := Sk16.n16_C1 hγ hW
  have h2 := S16C3B.ae_wedge_rep hγ hW ((S16C3B.ae_clockChain hγ hW).mono fun _ h => h.2)
  rw [← h1.2] at h2
  filter_upwards [ae_of_ae_map h1.1 h2, (S08S1.slit_pieces hγ hW).1] with q ⟨r, hr, e⟩ b d hd m hm
  obtain ⟨φ, h3, -⟩ := S16C3B.sameBeads (e.trans (b.2 d hd))
  obtain ⟨n, hn⟩ := φ.surjective ⟨m, hm⟩
  obtain ⟨a, ha, h4⟩ := h3 n
  obtain ⟨⟨l, h⟩, e1⟩ := Option.isSome_iff_exists.1 n.2
  rw [hn] at h4
  rw [show fieldAt d.out m = _ from h4]
  refine Rd.dil ?_ ha
  rw [S16C3B.fieldAt_eq e1]
  exact .of (hr _ _ _ e1)

end MoT.S16C3A
