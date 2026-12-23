import IGBlueprint.Lib.N27_4FinValid
import IGBlueprint.Lib.N27_4FinScene
import IGBlueprint.Lib.N27_4FinLand

/-!
# Node 27.4: one cap, read in the pocket

`read_field`: the field on a cap is the restricted reading of the pocket's field, also when the
field of the pocket was built with a field that agrees with the given one near the cap.
`cap_of_view`: a view with a small disc has a recorded cap whose segment is the first piece of the
strand.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N21_2Fin (IsPush exists_push)

theorem cap_le : hCap 2 ≤ hWin := N24_1Fin.hCap_le_hWin _

theorem mem_cap {z : ℂ} (hz : z ∈ points (hCap 2)) : z ∈ QuantumZipper.H ∧ ‖z‖ < 2 := by
  rw [N5_2Fin.points_hCap] at hz
  exact ⟨hz.1, by simpa using hz.2⟩

/-- Restricting a coordinate change. -/
theorem restrict_pull {F : ℂ → ℂ} {g : ℂ → ℝ} (hd : DifferentiableOn ℂ F (points hWin))
    (hi : InjOn F (points hWin)) (hm : MapsTo F (points hWin) (points hWin))
    (hg : ContinuousOn g (points hWin)) (k : HField) :
    restrictField (hCap 2) (pullAdd hWin F g k) = pullAdd (hCap 2) F g k := by
  have hs : points (hCap 2) ⊆ points hWin := cap_le
  refine N25_2Pin.fld_ext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := exists_push (hd.mono hs) (hi.mono hs) (hm.mono_left hs) φ
  have e : (asTest hWin φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (φ.tsupport_subset.trans cap_le)
  have hψ' : IsPush F hWin (asTest hWin φ) ψ := by
    rw [e]
    refine ⟨fun y hy => hψ.off y fun ⟨z, hz, h⟩ => hy ⟨z, hs hz, h⟩, fun z hz => ?_⟩
    by_cases h : z ∈ points (hCap 2)
    · exact hψ.val z h
    · rw [hψ.off _ fun ⟨y, hy, h1⟩ => h (hi (hs hy) hz h1 ▸ hy), zero_mul]
      exact (φ.zero_on_compl h).symm
  rw [N2_3R.restrictField_apply cap_le, hψ'.apply hd hi hm hg, hψ.apply (hd.mono hs) (hi.mono hs)
    (hm.mono_left hs) (hg.mono hs), e]

theorem read_field {W : ℂ → ℂ} {α : ℂ → ℝ} (hP : Plate W α) {c σ θ : ℝ} (hc : 0 < c) {V : Set ℂ}
    {h T : HField} (hT : ∀ φ : HTest, tsupport φ ⊆ V → T φ = 0)
    (hW : ∀ z ∈ QuantumZipper.H, ‖z‖ ≤ 2 * c → W z ∈ V) :
    coordField (hCap 2) (fun z => W (c * z)) (fun z => α (c * z)) σ (shift h θ) =
      restrictField (hCap 2) (pullAdd hWin (fun z => (c : ℂ) * z) (fun _ => 0)
        (coordField hWin W α σ (shift (h + T) θ))) := by
  have hs : points (hCap 2) ⊆ points hWin := cap_le
  have m1 : DifferentiableOn ℂ (fun z : ℂ => (c : ℂ) * z) (points hWin) :=
    (differentiable_id.const_mul _).differentiableOn
  have m2 : InjOn (fun z : ℂ => (c : ℂ) * z) (points hWin) := fun x _ y _ h =>
    mul_left_cancel₀ (by exact_mod_cast hc.ne') h
  have m3 : MapsTo (fun z : ℂ => (c : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
    show 0 < ((c : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hc hz
  have hα : ContinuousOn (fun z => -σ * α z) (points hWin) := continuousOn_const.mul hP.lift.1
  have hF : (W ∘ fun z : ℂ => (c : ℂ) * z) = fun z => W (c * z) := rfl
  have k1 := hP.hol.comp m1 m3
  have k2 := hP.inj.comp m2 m3
  have k3 : MapsTo (W ∘ fun z : ℂ => (c : ℂ) * z) (points hWin) (points hWin) := hP.up.comp m3
  have k4 : ContinuousOn (fun z => -σ * α (c * z) + 0) (points hWin) :=
    (hα.comp m1.continuousOn m3).add continuousOn_const
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp hP.hol hP.inj hP.up hα m1 m2 m3 continuousOn_const,
    restrict_pull k1 k2 k3 k4]
  simp only [add_zero]
  rw [hF]
  rw [hF] at k1 k2 k3
  simp only [add_zero] at k4
  refine N25_2Pin.fld_ext fun φ => ?_
  obtain ⟨ψ, hψ, hsup⟩ := exists_push (k1.mono hs) (k2.mono hs) (k3.mono_left hs) φ
  have h0 : T ψ = 0 := hT ψ fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hsup hy
    have hz' := mem_cap (φ.tsupport_subset hz)
    refine hW _ (m3 hz'.1) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    nlinarith [hz'.2]
  rw [hψ.apply (k1.mono hs) (k2.mono hs) (k3.mono_left hs) (k4.mono hs),
    hψ.apply (k1.mono hs) (k2.mono hs) (k3.mono_left hs) (k4.mono hs), N25_2Pin.shift_apply,
    N25_2Pin.shift_apply]
  show _ = h ψ + T ψ + _ + _
  rw [h0, add_zero]

variable {e : Side} {Γ Δ Γ' Δ' : ℝ≥0 → ℂ} {xb : ℝ} {W : ℂ → ℂ} {α : ℂ → ℝ} {s₁ t₁ S T : ℝ≥0}
  {κ : ℝ≥0 → ℝ≥0} {b : Stage} {f g : Passage} {ζ ξ : ℝ≥0∞} {τ σ : ℝ → ℝ≥0} {c ε : ℝ} {p : ℂ}

theorem cap_of_view (h : View e Γ Δ xb W α b.η s₁ t₁ κ) (hg : b.generated) (hΔ0 : Δ 0 = xb)
    (hΓi : Function.Injective Γ) (hΔi : Function.Injective Δ) (hΓu : ∀ s > 0, 0 < (Γ s).im)
    (hΔu : ∀ t > 0, 0 < (Δ t).im) (ha : Rides f Γ' ζ τ) (hb : Rides g Δ' ξ σ) (hS : (S : ℝ≥0∞) < ζ)
    (hT : (T : ℝ≥0∞) < ξ) (hΓ' : ∀ s ≤ S, Γ' s = Γ s) (hΔ' : ∀ t ≤ T, Δ' t = Δ t) (hc : 0 < c)
    (hball : ∀ z ∈ Hbar, ‖z‖ ≤ 2 * c → dist (W z) p ≤ ε) (hx : ε < dist (xb : ℂ) p)
    (hfS : ∀ s ≥ S, ε < dist (Γ s) p) (hfT : ∀ t ≥ T, ε < dist (Δ t) p) :
    ∃ R : RecordCap, R.chart.f = (fun z => W (c * z)) ∧ R.arg = (fun z => α (c * z)) ∧ R.valid e f g ∧
      R.segment g = (b.path.map (dilation c⁻¹)).through (outerCircle 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, f.pos s = g.pos t → Γ' (τ s) = Γ (τ s) →
        (∃ r, σ t = κ r ∧ ∀ r' ≤ r, ‖b.η r'‖ < c) → R.covers f g s t := by
  have hreal : ∀ Y : ℝ, ((e.sign * Y : ℝ) : ℂ) ∈ Hbar ∧ ‖((e.sign * Y : ℝ) : ℂ)‖ = |Y| := fun Y =>
    ⟨real_mem_Hbar _, by rw [Complex.norm_real, Real.norm_eq_abs, side_abs]⟩
  obtain ⟨V, hV0, hV⟩ := h.wedge.clock
  have hneg : ∀ u : ℝ, u ≤ 0 → ∃ s : ℝ≥0, s₁ ≤ s ∧ W ((e.sign * u : ℝ) : ℂ) = Γ s := fun u hu => by
    have hVu : V u ≤ 0 := by rw [← hV0]; exact V.monotone hu
    refine ⟨((s₁ : ℝ) + -V u).toNNReal, NNReal.le_toNNReal_of_coe_le (by linarith), ?_⟩
    rw [hV, rim_le hVu]
  have hcY : ∀ Y : ℝ, W ((e.sign * Y : ℝ) : ℂ) = xb → 2 * c < Y := fun Y hY => by
    by_contra hlt
    rcases le_or_gt Y 0 with h0 | h0
    · obtain ⟨s, hs, he⟩ := hneg Y h0
      have h1 := hΓu s (h.s1.trans_le hs)
      rw [← he, hY, Complex.ofReal_im] at h1
      exact lt_irrefl _ h1
    · have h1 := hball _ (hreal Y).1 (by rw [(hreal Y).2, abs_of_pos h0]; exact not_lt.1 hlt)
      rw [hY] at h1
      exact absurd h1 (not_le.2 hx)
  have hcS : W ((-(e.sign * (2 * c)) : ℝ) : ℂ) ∈ Γ '' Iio S := by
    have h1 : (-(e.sign * (2 * c)) : ℝ) = e.sign * (-(2 * c)) := by ring
    rw [h1]
    obtain ⟨s, -, he⟩ := hneg (-(2 * c)) (by linarith)
    have h2 := hball _ (hreal (-(2 * c))).1 (by rw [(hreal _).2, abs_neg, abs_of_pos (by linarith)])
    rw [he] at h2 ⊢
    exact ⟨s, not_le.1 fun h3 => absurd h2 (not_le.2 (hfS s h3)), rfl⟩
  have hcT : ∀ s, (∀ r < s, ‖b.η r‖ < c) → κ s ≤ T := fun s hs => by
    have h1 : ‖b.η s‖ ≤ 2 * c := by
      rcases eq_or_lt_of_le (bot_le : 0 ≤ s) with h0 | h0
      · rw [← h0]
        show ‖b.η 0‖ ≤ _
        rw [h.fut.zero, norm_zero]; linarith
      · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
        have h2 : ‖b.η s‖ ≤ c := by
          refine le_of_tendsto (h.fut.cont.norm.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio s))) ?_
          filter_upwards [self_mem_nhdsWithin] with r hr using (hs r hr).le
        linarith
    have h2 := hball _ (h.fut.up s) h1
    rw [h.fut.read] at h2
    exact (not_le.1 fun h3 => absurd h2 (not_le.2 (hfT _ h3))).le
  obtain ⟨R, e1, e2, e3, ⟨s, hs0, hs1, hs2, hs3⟩, e4⟩ := exists_cap h.wedge h.fut h.meet h.s1 h.t1 hΔ0 hΓi hΔi
    hΓu hΔu ha hb hS hT hΓ' hΔ' hc hcY hcS hcT
  exact ⟨R, e1, e2, e3, by rw [hs3, path_exit hg hc hs0 hs1 hs2], e4⟩

end IGBlueprint.Lib.N27_4Fin
