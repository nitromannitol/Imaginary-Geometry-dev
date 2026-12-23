import IGBlueprint.Lib.N62_5FinSea
import IGBlueprint.Lib.N62_1FinVal

/-!
# Node 62.5: the mean on a bank

`bank_near`: near a point of an open bank the corrected mean has one limit, `±λ - n (2πχ)`. `bank_all`: a function with locally constant
limits at an interval has the same limit at all its points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm Near exists_disk local_arg local_lim)
open IGBlueprint.Lib.N59_2Fin (hf)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {x : ℝ} {c : Curve} {l r p : ℝ} {k θ : ℝ} {Λ : ℂ × ℂ → ℝ} {S : Set ℂ} {m : ℂ → ℝ}

/-- **The mean near a point of a bank.** -/
theorem bank_near (hk : flowing k) (h : Hyd z γ c x l r)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ Bnk k θ z S m e q)
    (hS : MapsTo (hf c) QH S) (hΛ : SecArg (hf c) Λ) (hB : Banked z γ c l r p) {s : Side}
    (hi : InjOn (fun t : ℝ => hf c t) (bankOf l r p s)) {t₁ : ℝ} (ht₁ : t₁ ∈ bankOf l r p s) :
    ∃ δ > 0, ∃ n : ℤ, ∀ t ∈ Ioo (t₁ - δ) (t₁ + δ),
      Tendsto (fun y => m (hf c y) + θ * chi k - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ))
        (𝓝 (s.select (lam k) (-lam k) - n * (2 * π * chi k))) := by
  have hr := h.lnd
  have hcrn := h.crn
  obtain ⟨q, hq, hall⟩ := hB s t₁ ht₁
  obtain ⟨e, he, hR, hBn⟩ := hpl q hq
  obtain ⟨a, b, gL, ζ, Z, hab, hsb, hfr, hbk⟩ := hall e he hR
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  obtain ⟨ρ, hLo⟩ := N27_1Fin.exists_loc (d := s.opp) he hT (hbk t₁ hab)
  obtain ⟨δ, hD⟩ := exists_disk hfr hab hLo.rpos
  obtain ⟨n, hN⟩ := local_arg hΛ he hfr hLo hD
  have hsub : ∀ t ∈ Ioo (t₁ - δ) (t₁ + δ), t ∈ Ioo a b := fun t ht => (hN.sub t ht).1
  have hδ := hN.pos
  have hreal : ∀ s ∈ Ioo a b, hf c s = z ∨ ∃ u ∈ Alive (around hWin z) γ, u ≤ q ∧ hf c s = N43_1Fin.pos hWin z γ u := fun t ht => by
    obtain ⟨m1, m2, m3⟩ := hT1 _ (N27_1Fin.bk_sub (hbk t ht))
    have h1 := hfr.value he ht m1
    rw [m2, he.exp] at h1
    exact Or.inr ⟨_, hR.low (k := 0) (θ := 0) m3, m3, by rw [hr.pos_plane he hR m3, ← h1]; ring⟩
  have hnot : ∀ w ∈ QH, ∀ s ∈ Ioo a b, hf c w ≠ hf c s := fun w hw s hs h0 => by
    rcases hreal s hs with h1 | ⟨u, hu, -, h1⟩
    · exact (hcrn.off w hw).1 (h0.trans h1)
    · exact (hcrn.off w hw).2 u hu (h0.trans h1)
  have htr : ∀ s ∈ Ioo a b, hf c s - z ∈ e.trace q := fun s hs => (hr.trace_iff he hR le_rfl).2 (by
    rcases hreal s hs with h1 | ⟨u, -, hu, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨u, hu, h1⟩)
  set F := hf c with hF
  refine ⟨δ / 4, by positivity, n, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the limits
  have h1 := local_lim hk he hfr hN (d := s.opp) hbk t ht'
  have e0 : s.opp.select (-lam k) (lam k) = s.select (lam k) (-lam k) := by cases s <;> rfl
  rw [e0] at h1
  set R := δ / 2 with hRdef
  have hR0 : 0 < R := by positivity
  have hR1 : ∀ y ∈ Icc (-R) R, t + y ∈ Ioo a b := fun y hy => hsub _ ⟨by linarith [hy.1, ht.1], by linarith [hy.2, ht.2]⟩
  have hcl : ∀ w ∈ closure (halfDisk R), 0 ≤ w.im ∧ ‖w‖ ≤ R := fun w hw => by
    have h2 : IsClosed ({w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | ‖w‖ ≤ R}) :=
      (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
    exact h2.closure_subset_iff.2 (fun v hv => ⟨(show 0 < v.im from hv.1).le, (mem_ball_zero_iff.1 hv.2).le⟩) hw
  have him : ∀ w : ℂ, ((t : ℂ) + w).im = w.im := fun w => by simp
  have hcase : ∀ w ∈ closure (halfDisk R), ((t : ℂ) + w) ∈ QH ∨ ∃ s ∈ Ioo a b, (t : ℂ) + w = (s : ℂ) := fun w hw => by
    obtain ⟨h2, h3⟩ := hcl w hw
    rcases h2.lt_or_eq with h4 | h4
    · exact Or.inl (show 0 < ((t : ℂ) + w).im by rw [him]; exact h4)
    · refine Or.inr ⟨t + w.re, hR1 _ (abs_le.1 ((Complex.abs_re_le_norm w).trans h3)), Complex.ext (by simp) (by simp [← h4])⟩
  have hch : N30_4Fin.Chart (fun w => F (t + w)) R := by
    refine ⟨hR0, ?_, ?_, ?_⟩
    · exact h.near.cont.comp (by fun_prop) fun w hw => by show 0 ≤ ((t : ℂ) + w).im; rw [him]; exact (hcl w hw).1
    · intro v hv w hw hvw
      have hvw' : F (t + v) = F (t + w) := hvw
      rcases hcase v hv with h2 | ⟨s, hs, h2⟩ <;> rcases hcase w hw with h3 | ⟨s', hs', h3⟩
      · exact add_left_cancel (h.near.inj h2 h3 hvw')
      · rw [h3] at hvw'; exact absurd hvw' (hnot _ h2 _ hs')
      · rw [h2] at hvw'; exact absurd hvw'.symm (hnot _ h3 _ hs)
      · rw [h2, h3] at hvw'
        have h4 := hi (hsb hs) (hsb hs') hvw'
        exact add_left_cancel (h2.trans ((congrArg _ h4).trans h3.symm))
    · refine h.near.diff.comp (by fun_prop) fun w hw => ?_
      show 0 < ((t : ℂ) + w).im
      rw [him]; exact hw.1
  have hQ : ∀ w ∈ halfDisk R, (t : ℂ) + w ∈ QH := fun w hw => by show 0 < ((t : ℂ) + w).im; rw [him]; exact hw.1
  have h2 := hBn _ R hch (fun y hy => by
      show F ((t : ℂ) + (y : ℂ)) - z ∈ _
      rw [← Complex.ofReal_add]; exact htr _ (hR1 y ⟨hy.1.le, hy.2.le⟩)) (fun w hw => hS (hQ w hw))
      (fun w hw => N43_3Fin.Rst.maps_ext h.near (hcrn.off_trace hr he hR) _ (hQ w hw)) 0 ⟨by linarith, hR0⟩
  have h3 : Tendsto (fun y : ℂ => y - t) (𝓝[QH] (t : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - t) (𝓝 (t : ℂ)) (𝓝 ((t : ℂ) - t)) := (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact (by simpa using this : Tendsto (fun y : ℂ => y - t) (𝓝 (t : ℂ)) (𝓝 ((0 : ℝ) : ℂ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show 0 < (y - t).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
  have h4 := (h2.comp h3).add h1
  rw [zero_add] at h4
  refine h4.congr fun y => ?_
  simp only [Function.comp_apply, add_sub_cancel]
  ring

/-- **One limit on an interval.** -/
theorem bank_all {u : ℂ → ℝ} {a b v₀ : ℝ} (hloc : ∀ t₁ ∈ Ioo a b, ∃ δ > 0, ∃ v, ∀ t ∈ Ioo (t₁ - δ) (t₁ + δ), Tendsto u (𝓝[QH] (t : ℂ)) (𝓝 v))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (h0 : Tendsto u (𝓝[QH] (t₀ : ℂ)) (𝓝 v₀)) :
    ∀ t ∈ Ioo a b, Tendsto u (𝓝[QH] (t : ℂ)) (𝓝 v₀) := by
  have hne : ∀ t : ℝ, (𝓝[QH] (t : ℂ)).NeBot := fun t => mem_closure_iff_nhdsWithin_neBot.1 (H_mem_closure (by simp))
  set A : Set ℝ := {t | t ∈ Ioo a b ∧ Tendsto u (𝓝[QH] (t : ℂ)) (𝓝 v₀)} with hA
  have key : ∀ t₁ ∈ Ioo a b, ∃ δ > 0, ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ), Tendsto u (𝓝[QH] (s : ℂ)) (𝓝 v₀) →
      ∀ t ∈ Ioo (t₁ - δ) (t₁ + δ), Tendsto u (𝓝[QH] (t : ℂ)) (𝓝 v₀) := fun t₁ ht₁ => by
    obtain ⟨δ, hδ, v, hv⟩ := hloc t₁ ht₁
    refine ⟨δ, hδ, fun s hs h1 t ht => ?_⟩
    have := hne s
    rw [tendsto_nhds_unique h1 (hv s hs)]
    exact hv t ht
  have hop : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro t₁ ⟨ht₁, h1⟩
    obtain ⟨δ, hδ, h2⟩ := key t₁ ht₁
    filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2, Ioo_mem_nhds (show t₁ - δ < t₁ by linarith) (show t₁ < t₁ + δ by linarith)] with t a1 a2
    exact ⟨a1, h2 t₁ ⟨by linarith, by linarith⟩ h1 t a2⟩
  have hall : Ioo a b ⊆ A := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hop ⟨t₀, ht₀, ht₀, h0⟩ ?_
    rintro t₁ ⟨h1, ht₁⟩
    obtain ⟨δ, hδ, h2⟩ := key t₁ ht₁
    obtain ⟨s, hs, hs'⟩ := mem_closure_iff_nhds.1 h1 _ (Ioo_mem_nhds (show t₁ - δ < t₁ by linarith) (show t₁ < t₁ + δ by linarith))
    exact ⟨ht₁, h2 s hs hs'.2 t₁ ⟨by linarith, by linarith⟩⟩
  exact fun t ht => (hall ht).2

end IGBlueprint.Lib.N62_5Fin
