import IGBlueprint.Lib.N62_2FinCrn

/-!
# Node 62.1: the mean at a point of a flank

`value_at`: in a frame of the chart on the bank `d` of a past of the ray, the corrected mean tends to `∓λ - N (2πχ)`, where the integer
`N` is read from the secants to one later point of the same flank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times Loc)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm Near exists_disk local_arg local_lim)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {x : ℝ} {F : ℂ → ℂ} {l r a b q : ℝ} {τ : ℝ → ℝ} {k θ : ℝ} {Λ : ℂ × ℂ → ℝ} {S : Set ℂ} {m : ℂ → ℝ}
  {e : PlaneRay} {gL ζ : ℂ → ℂ} {Z T : ℝ → ℝ} {d : Side}

/-- **The mean at a point of a flank.** -/
theorem value_at (hk : flowing k) (hr : Lnd z γ x) (he : Fine e) (hR : Reads hWin z γ e q) (hB : Bnk k θ z S m e q)
    (h : Crn F z γ x l r) (hS : MapsTo F QH S) (hΛ : SecArg F Λ) (hf : Frm F z e q a b gL ζ Z) (hT : Times e q T)
    (hbk : ∀ t ∈ Ioo a b, Z t ∈ Bk d e q) (hτ : ∀ t ∈ Ioo a b, τ t = T (Z t) ∧ F t = N43_1Fin.pos hWin z γ (τ t))
    (hi : InjOn (fun t : ℝ => F t) (Ioo a b)) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) {N : ℤ}
    (hidx : ∀ n : ℤ, ∀ v ∈ Ioo a b, d.select (t₁ < v) (v < t₁) →
      Λ ((t₁ : ℂ), (v : ℂ)) = (Passage.ray hWin z γ k θ).arg (τ t₁) (τ v) - d.select 0 π + n * (2 * π) → n = N) :
    Tendsto (fun y => m (F y) + θ * chi k - chi k * Λ (y, y)) (𝓝[QH] (t₁ : ℂ))
      (𝓝 (d.select (-lam k) (lam k) - N * (2 * π * chi k))) := by
  obtain ⟨ρ, hLo⟩ := N27_1Fin.exists_loc (d := d) he hT (hbk t₁ ht₁)
  obtain ⟨δ, hD⟩ := exists_disk hf ht₁ hLo.rpos
  obtain ⟨n, hN⟩ := local_arg hΛ he hf hLo hD
  have hsub : ∀ t ∈ Ioo (t₁ - δ) (t₁ + δ), t ∈ Ioo a b := fun t ht => (hN.sub t ht).1
  have hle : ∀ t ∈ Ioo a b, τ t ≤ q := fun t ht => by
    rw [(hτ t ht).1]; exact (hT.val _ (N27_1Fin.bk_sub (hbk t ht))).2.2
  have hδ := hN.pos
  have h11 : t₁ ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  -- the integer
  have hnN : n = N := by
    obtain ⟨v, hv, hs⟩ : ∃ v ∈ Ioo (t₁ - δ) (t₁ + δ), d.select (t₁ < v) (v < t₁) := by
      cases d
      · exact ⟨t₁ + δ / 2, ⟨by linarith, by linarith⟩, show t₁ < t₁ + δ / 2 by linarith⟩
      · exact ⟨t₁ - δ / 2, ⟨by linarith, by linarith⟩, show t₁ - δ / 2 < t₁ by linarith⟩
    have hvb := hsub _ hv
    have hne : t₁ ≠ v := by
      cases d
      · exact (show t₁ < v from hs).ne
      · exact (show v < t₁ from hs).ne'
    have hlt : T (Z t₁) < T (Z v) := by
      cases d
      · exact hT.mono (hbk t₁ ht₁) (hbk v hvb) (hf.edge.mono ht₁ hvb hs)
      · exact hT.anti (hbk v hvb) (hbk t₁ ht₁) (hf.edge.mono hvb ht₁ hs)
    refine hidx n v hvb hs ?_
    rw [hN.pair t₁ h11 _ hv hne]
    have e1 : ∀ s, Z t₁ + (Z s - Z t₁) = Z s := fun s => by ring
    have h2 := hLo.arc he (hD.sub t₁ h11).2 (hD.sub _ hv).2 (by rw [e1, e1]; exact hlt)
    rw [e1, e1] at h2
    rw [(hτ t₁ ht₁).1, (hτ v hvb).1, IGBlueprint.Lib.N31_5Fin.Com.arg_reads (k := k) (θ := θ) hR he hlt
      (by rw [← (hτ v hvb).1]; exact hle v hvb), h2]
    cases d
    · have h4 : Z t₁ < Z v := hf.edge.mono ht₁ hvb hs
      rw [Complex.arg_ofReal_of_nonneg (by linarith)]
      show _ = _ - (0 : ℝ) + _
      ring
    · have h4 : Z v < Z t₁ := hf.edge.mono hvb ht₁ hs
      rw [Complex.arg_ofReal_of_neg (by linarith)]
      show _ = _ - π + _
      ring
  subst hnN
  -- the limits
  have h1 := local_lim hk he hf hN (d := d) hbk t₁ h11
  set R := δ / 2 with hRdef
  have hR0 : 0 < R := by positivity
  have hR1 : ∀ y ∈ Icc (-R) R, t₁ + y ∈ Ioo (t₁ - δ) (t₁ + δ) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcl : ∀ w ∈ closure (halfDisk R), 0 ≤ w.im ∧ ‖w‖ ≤ R := fun w hw => by
    have h2 : IsClosed ({w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | ‖w‖ ≤ R}) :=
      (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
    exact h2.closure_subset_iff.2 (fun v hv => ⟨(show 0 < v.im from hv.1).le, (mem_ball_zero_iff.1 hv.2).le⟩) hw
  have him : ∀ w : ℂ, ((t₁ : ℂ) + w).im = w.im := fun w => by simp
  have hcase : ∀ w ∈ closure (halfDisk R), ((t₁ : ℂ) + w) ∈ QH ∨ ∃ s ∈ Ioo (t₁ - δ) (t₁ + δ), (t₁ : ℂ) + w = (s : ℂ) := fun w hw => by
    obtain ⟨h2, h3⟩ := hcl w hw
    rcases h2.lt_or_eq with h4 | h4
    · exact Or.inl (show 0 < ((t₁ : ℂ) + w).im by rw [him]; exact h4)
    · refine Or.inr ⟨t₁ + w.re, hR1 _ (abs_le.1 ((Complex.abs_re_le_norm w).trans h3)), Complex.ext (by simp) (by simp [← h4])⟩
  have hreal : ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ), τ s ∈ Alive (around hWin z) γ ∧ F s = N43_1Fin.pos hWin z γ (τ s) :=
    fun s hs => ⟨hR.low (k := 0) (θ := 0) (hle s (hsub s hs)), (hτ s (hsub s hs)).2⟩
  have hch : N30_4Fin.Chart (fun w => F (t₁ + w)) R := by
    refine ⟨hR0, ?_, ?_, ?_⟩
    · exact h.near.cont.comp (by fun_prop) fun w hw => by show 0 ≤ ((t₁ : ℂ) + w).im; rw [him]; exact (hcl w hw).1
    · intro v hv w hw hvw
      have hvw' : F (t₁ + v) = F (t₁ + w) := hvw
      rcases hcase v hv with h2 | ⟨s, hs, h2⟩ <;> rcases hcase w hw with h3 | ⟨s', hs', h3⟩
      · exact add_left_cancel (h.near.inj h2 h3 hvw')
      · rw [h3, (hreal s' hs').2] at hvw'
        exact absurd hvw' ((h.off _ h2).2 _ (hreal s' hs').1)
      · rw [h2, (hreal s hs).2] at hvw'
        exact absurd hvw'.symm ((h.off _ h3).2 _ (hreal s hs).1)
      · rw [h2, h3] at hvw'
        have h4 := hi (hsub s hs) (hsub s' hs') hvw'
        exact add_left_cancel (h2.trans ((congrArg _ h4).trans h3.symm))
    · refine h.near.diff.comp (by fun_prop) fun w hw => ?_
      show 0 < ((t₁ : ℂ) + w).im
      rw [him]; exact hw.1
  have htr : ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ), F s - z ∈ e.trace q := fun s hs =>
    (hr.trace_iff he hR le_rfl).2 (Or.inr ⟨τ s, hle s (hsub s hs), (hreal s hs).2⟩)
  have hQ : ∀ w ∈ halfDisk R, (t₁ : ℂ) + w ∈ QH := fun w hw => by show 0 < ((t₁ : ℂ) + w).im; rw [him]; exact hw.1
  have h2 := hB _ R hch (fun y hy => by
      show F ((t₁ : ℂ) + (y : ℂ)) - z ∈ _
      rw [← Complex.ofReal_add]; exact htr _ (hR1 y ⟨hy.1.le, hy.2.le⟩)) (fun w hw => hS (hQ w hw))
      (fun w hw => N43_3Fin.Rst.maps_ext h.near (h.off_trace hr he hR) _ (hQ w hw)) 0 ⟨by linarith, hR0⟩
  have h3 : Tendsto (fun y : ℂ => y - t₁) (𝓝[QH] (t₁ : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - t₁) (𝓝 (t₁ : ℂ)) (𝓝 ((t₁ : ℂ) - t₁)) := (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact (by simpa using this : Tendsto (fun y : ℂ => y - t₁) (𝓝 (t₁ : ℂ)) (𝓝 ((0 : ℝ) : ℂ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show 0 < (y - t₁).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
  have h4 := (h2.comp h3).add h1
  rw [zero_add] at h4
  refine h4.congr fun y => ?_
  simp only [Function.comp_apply, add_sub_cancel]
  ring

end IGBlueprint.Lib.N62_1Fin
