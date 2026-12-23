import IGBlueprint.Lib.N59_1FinRst
import IGBlueprint.Lib.N28_2P2Fam

/-!
# Node 67.1: the weights at the roots of two samples with one field

`opening_cross`: the fields of two samples agree through a coordinate change `P` which fixes the root, with an argument which vanishes at real points close to the root.
Then the weights at the roots agree. (`opening_eq` of 59.1 is the case of the coordinate change between two charts of one plane.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N59_2Fin (RH LocalRead isOpen_uh points_half)
open IGBlueprint.Lib.N62_8Fin (Reads)

theorem self_field (h : HField) (χ : ℝ) : coordField hWin (fun z => z) (fun _ => 0) χ h = h := by
  unfold coordField
  rw [N37_3.pullAdd_id le_rfl _ (fun z => by simp)]
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N2_3R.restrictField_apply le_rfl]
  congr 1
  exact DFunLike.coe_injective (N2_3.coe_asTest φ φ.tsupport_subset)

theorem opening_cross {k : ℝ} (hk : 0 < k) {P : ℂ → ℂ} {U : Set ℂ} {μ : ℂ → ℝ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hd : DifferentiableOn ℂ P U)
    (hP0 : P 0 = 0) (hp : 0 < (deriv P 0).re) (hs : ∀ z ∈ U, P (conj z) = conj (P z)) (hc : ∀ z ∈ U, conj z ∈ U) (hm : ∀ z ∈ U, z ∈ H → P z ∈ H)
    (hi : InjOn P U) (hμ : Lift (U ∩ H) P μ)
    (hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ p : ℝ, (p : ℂ) ∈ V ∧ Tendsto μ (𝓝[H] (p : ℂ)) (𝓝 0)) {w₁ w₂ : Word} {h₁ h₂ : HField}
    (r₁ : Reads k w₁ h₁) (r₂ : Reads k w₂ h₂)
    (hf : restrictField (upWin hU) h₁ = coordField (upWin hU) P μ (chi k) h₂) : N62_4.openingWord w₁ = N62_4.openingWord w₂ := by
  -- a disc around the root
  have hcd : ContinuousAt (deriv P) 0 := ((hd.deriv hU).continuousOn).continuousAt (hU.mem_nhds h0)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ U ∧ 0 < (deriv P z).re :=
    Filter.Eventually.and (hU.mem_nhds h0) ((Complex.continuous_re.continuousAt.comp hcd).eventually (lt_mem_nhds hp))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hb' : ∀ z ∈ ball ((0 : ℝ) : ℂ) δ, z ∈ U ∧ 0 < (deriv P z).re := fun z hz => hb z (by rwa [Complex.ofReal_zero] at hz)
  have hR : RH P 0 δ := ⟨hd.mono fun z hz => (hb' z hz).1, fun x hx => by
    have h1 := hs x (hb' _ hx).1
    rw [Complex.conj_ofReal] at h1
    exact Complex.conj_eq_iff_im.1 h1.symm⟩
  have hlow : ∀ z ∈ ball ((0 : ℝ) : ℂ) δ, z.im < 0 → (P z).im < 0 := fun z hz h => by
    have h1 := hm _ (hc z (hb' z hz).1) (show 0 < (conj z).im by rw [Complex.conj_im]; linarith)
    have h2 : 0 < (P (conj z)).im := h1
    rw [hs z (hb' z hz).1, Complex.conj_im] at h2; linarith
  obtain ⟨Ψ, r, ρ, hr, -, hg⟩ := N59_2Fin.exists_germ hδ hR hlow fun z hz => (hb' z hz).2
  have hval : (P ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hP0]; rfl
  -- the turn is zero
  set D := ball ((0 : ℝ) : ℂ) δ ∩ H with hD
  have hDU : D ⊆ U ∩ H := fun z hz => ⟨(hb' z hz.1).1, hz.2⟩
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hcg : ContinuousOn (fun z => Complex.arg (deriv P z)) (ball ((0 : ℝ) : ℂ) δ) := N59_2Fin.continuousOn_arg_deriv hR fun z hz => (hb' z hz).2
  have hlift : ∀ z ∈ D, ArgOf (μ z) (deriv P z) ∧ ArgOf (Complex.arg (deriv P z)) (deriv P z) := fun z hz =>
    ⟨hμ.2 z (hDU hz), N59_2Fin.argOf_principal fun h => by have := (hb' z hz.1).2; rw [h] at this; simp at this⟩
  obtain ⟨p, hpV, hp0⟩ := hG (ball ((0 : ℝ) : ℂ) δ) isOpen_ball (by rw [Complex.ofReal_zero]; exact mem_ball_self hδ)
  have := neBot_real p
  have hDp : ∀ᶠ z in 𝓝[H] (p : ℂ), z ∈ D := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hpV)] with z hz hz' using ⟨hz', hz⟩
  obtain ⟨z0, hz0⟩ := hDp.exists
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hlift z0 hz0).1 (hlift z0 hz0).2
  have key : ∀ z ∈ D, μ z = Complex.arg (deriv P z) + n * (2 * π) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const hDc (hμ.1.mono hDU) (hcg.mono inter_subset_left) hlift hz hz0
    rw [hn] at h4; linarith
  have hn0 : (n : ℝ) * (2 * π) = 0 := by
    have h4 : ContinuousAt (fun z => Complex.arg (deriv P z)) (p : ℂ) := hcg.continuousAt (isOpen_ball.mem_nhds hpV)
    have h5 := (h4.tendsto.mono_left (nhdsWithin_le_nhds (s := H))).add_const (n * (2 * π))
    simp only [N59_2Fin.arg_deriv_real hR (fun z hz => (hb' z hz).2) p hpV, zero_add] at h5
    exact tendsto_nhds_unique (h5.congr' (by filter_upwards [hDp] with z hz using (key z hz).symm)) hp0
  -- the heights
  obtain ⟨ε₁, hε₁, R₁⟩ := read_tip N28_2P2.plate_id (g := h₁) (by rwa [self_field])
  obtain ⟨ε₂, hε₂, R₂⟩ := read_tip N28_2P2.plate_id (g := h₂) (by rwa [self_field])
  obtain ⟨ε₃, hε₃, R₃⟩ := N59_2Fin.read_transfer (F' := P) (L' := μ) (by rw [hval]; exact R₂) hε₂ hg hr hδ n (fun z _ => rfl) fun z hz => by
    rw [zero_add]; exact key z hz
  set ε := min ε₃ δ with hε
  have hε0 : 0 < ε := lt_min hε₃ hδ
  have R₄ := R₃.shrink (min_le_left ε₃ δ)
  have hle : win (ball ((0 : ℝ) : ℂ) ε ∩ H) ≤ upWin hU := by
    intro z hz
    have h1 : z ∈ ball ((0 : ℝ) : ℂ) ε ∩ H := by rw [← points_half]; exact hz
    exact ⟨(hb' z (ball_subset_ball (min_le_right _ _) h1.1)).1, h1.2⟩
  have hle' : upWin hU ≤ hWin := fun z hz => hz.2
  have hff : coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) P μ (chi k) h₂ = coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) (fun z => z) (fun _ => 0) (chi k) h₁ := by
    have h1 := congrArg (restrictField (win (ball ((0 : ℝ) : ℂ) ε ∩ H))) hf
    rw [N21_2.restrictField_trans hle hle'] at h1
    unfold coordField at h1 ⊢
    have hcμ : ContinuousOn (fun z => -chi k * μ z) (points (upWin hU)) := continuousOn_const.mul hμ.1
    have h6 := N21_2.restrictField_pullAdd (U := hWin) hle (hd.mono fun z (hz : z ∈ U ∩ H) => hz.1) (hi.mono fun z (hz : z ∈ U ∩ H) => hz.1)
      (fun z (hz : z ∈ U ∩ H) => hm z hz.1 hz.2) hcμ h₂
    rw [h6] at h1
    rw [N37_3.pullAdd_id (hle.trans hle') _ (fun z => by simp)]
    exact h1.symm
  have hlam : 0 < lam k := N42_1Fin.lam_pos hk
  have R₅ : LocalRead (fun z => z) (fun _ => 0) 0 ε (chi k) h₁ fun s => s.sign * lam k * (1 + w₂.cum s 0) := by
    obtain ⟨-, -, -, h4⟩ := R₄
    obtain ⟨-, -, -, -⟩ := R₁
    refine ⟨injOn_id _, fun z hz => ?_, ⟨continuousOn_const, fun z hz => ?_⟩, fun s => ?_⟩
    · rw [points_half] at hz; exact hz.2
    · rw [points_half] at hz; exact N28_2P2.plate_id.lift.2 z hz.2
    · have h5 := h4 s
      rw [hff] at h5
      simpa only [hn0, mul_zero, sub_zero] using h5
  have fin : ∀ s : Side, w₁.cum s 0 = w₂.cum s 0 := fun s => by
    have h4 := N59_2Fin.read_unique hε₁ hε0 R₁ R₅ s
    have h5 : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hlam.ne'
    have := mul_left_cancel₀ h5 h4
    linarith
  unfold N62_4.openingWord
  rw [fin, fin]

end IGBlueprint.Lib.N67_1Fin
