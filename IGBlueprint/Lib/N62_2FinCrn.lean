import IGBlueprint.Lib.N62_2FinFrm

/-!
# Node 62.2: the value at the right corner

`corner`: just before the right corner the mean, corrected by the argument of the chart, tends to `-λ + j P`, where `j` is the
terminal index of the ray at its landing point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Times Loc)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm Near exists_disk local_arg local_lim)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {x : ℝ} {F : ℂ → ℂ} {l r a s₁ : ℝ} {τ : ℝ → ℝ} {k θ : ℝ} {Λ : ℂ × ℂ → ℝ} {S : Set ℂ} {m : ℂ → ℝ}

/-- The bank property of the mean in one frame, for charts whose values lie in the exterior. -/
def Bnk (k θ : ℝ) (z : ℂ) (S : Set ℂ) (m : ℂ → ℝ) (e : PlaneRay) (q : ℝ) : Prop :=
  ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) - z ∈ e.trace q) →
    MapsTo f (halfDisk R) S → (∀ w ∈ halfDisk R, f w - z ∈ e.exterior q) → ∀ y ∈ Ioo (-R) R,
      Tendsto (fun w => m (f w) - (e.extMean (.flow k 0 0) q (f w - z) - θ * chi k)) (𝓝[H] (y : ℂ)) (𝓝 0)

/-- **The integer at the right corner.** -/
theorem corner_index (hr : Lnd z γ x) (h : Crn F z γ x l r) (hΛ : SecArg F Λ) (hC : Clock F z γ r a s₁ τ)
    {j n : ℤ} {t v : ℝ} (ht : t ∈ Ioo a r)
    (hlog : ∃ s₀ < τ t, ∀ s ∈ Alive (around hWin z) γ, s₀ < s → ∀ s' ∈ Alive (around hWin z) γ, s₀ < s' →
      |(Ray.logPath (around hWin z) γ s' - Ray.logPath (around hWin z) γ s).im| < π)
    (hj : Tendsto ((Passage.ray hWin z γ k θ).arg (τ t)) (late (Alive (around hWin z) γ))
      (𝓝 (((x : ℂ) - N43_1Fin.pos hWin z γ (τ t)).arg + j * fullTurn)))
    (hmono : ∀ t' ∈ Ioo t r, τ t < τ t') (hv : v ∈ Ioo t r)
    (hn : Λ ((t : ℂ), (v : ℂ)) = (Passage.ray hWin z γ k θ).arg (τ t) (τ v) + n * (2 * π)) : n = -j := by
  have hpi := Real.pi_pos
  obtain ⟨s₀, hs, hlog⟩ := hlog
  have m1 := (hC.mem t ht).1
  have m2 := hC.val t ht
  obtain ⟨a1, a2⟩ := hr.arg_late (k := k) (θ := θ) hlog m1 hs
  have hin : ∀ t' ∈ Ioo t r, t' ∈ Ioo a r := fun t' ht' => ⟨ht.1.trans ht'.1, ht'.2⟩
  have hafter : ∀ t' ∈ Ioo t r, τ t' ∈ Alive (around hWin z) γ ∩ Ioi (τ t) ∧ F t' = N43_1Fin.pos hWin z γ (τ t') := fun t' ht' =>
    ⟨⟨(hC.mem t' (hin t' ht')).1, hmono t' ht'⟩, hC.val t' (hin t' ht')⟩
  have hFt : 0 < (F t).im := by rw [m2]; exact hr.path.maps m1
  have hFne : ∀ t' ∈ Ioo t r, F t' ≠ F t := fun t' ht' h0 => by
    have h1 := hC.uni t' (hin t' ht') _ m1 (by rw [← m2, h0])
    exact (hmono t' ht').ne h1
  have hTq : ∀ t' ∈ Ioo t r, ((t : ℂ), (t' : ℂ)) ∈ Tq F := fun t' ht' => Or.inr ⟨by simp, by simp, (hFne t' ht').symm⟩
  obtain ⟨i, hi⟩ := arg_const (isPreconnected_Ioo (a := t) (b := r)) (x := fun t' : ℝ => Λ ((t : ℂ), (t' : ℂ)))
    (y := fun t' => (Passage.ray hWin z γ k θ).arg (τ t) (τ t')) (z := fun t' : ℝ => dslope F t t')
    (hΛ.cont.comp (f := fun t' : ℝ => ((t : ℂ), (t' : ℂ))) (by fun_prop) hTq)
    (a1.comp (hC.cont.mono fun t' ht' => hin t' ht') fun t' ht' => (hafter t' ht').1) (fun t' ht' => hΛ.arg _ (hTq t' ht'))
    (fun t' ht' => by
      have h5 := a2 _ (hafter t' ht').1
      rw [← m2, ← (hafter t' ht').2] at h5
      have h0 : 0 < t' - t := sub_pos.2 ht'.1
      have h6 : ((t' - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have h7 := argOf_div h5 (argOf_principal h6)
      rw [Complex.arg_ofReal_of_nonneg h0.le, sub_zero] at h7
      have h8 : (t' : ℂ) ≠ t := fun h => h0.ne' (sub_eq_zero.2 (Complex.ofReal_injective h))
      rw [dslope_of_ne _ h8, slope_def_field, ← Complex.ofReal_sub]
      exact h7)
  have key : ∀ i i' : ℤ, ((i : ℝ) - i') * (2 * π) = 0 → i = i' := fun i i' h => by
    have h7 : (i : ℝ) = i' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by positivity))
    exact_mod_cast h7
  have hin' : i = n := key i n (by have := hi v hv; linarith)
  -- the limit at the corner
  have hnb : (𝓝[<] r).NeBot := inferInstance
  have hreal : (F r).im = 0 := by rw [h.atR]; simp
  have hne : F t ≠ F r := fun h0 => by rw [h0, hreal] at hFt; exact lt_irrefl _ hFt
  have hmem : ((t : ℂ), (r : ℂ)) ∈ Tq F := Or.inr ⟨by simp, by simp, hne⟩
  have hev : ∀ᶠ t' in 𝓝[<] r, t' ∈ Ioo t r := Ioo_mem_nhdsLT ht.2
  have l1 : Tendsto (fun t' : ℝ => Λ ((t : ℂ), (t' : ℂ))) (𝓝[<] r) (𝓝 (Λ ((t : ℂ), (r : ℂ)))) := by
    refine (hΛ.cont _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun t' : ℝ => ((t : ℂ), (t' : ℂ))).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with t' ht' using hTq t' ht'
  have l2 := (hj.comp hC.late).add_const ((i : ℝ) * (2 * π))
  have h5 := tendsto_nhds_unique l1 (l2.congr' (by filter_upwards [hev] with t' ht' using (hi t' ht').symm))
  rw [N43_3Fin.Rst.sec_symm hΛ hmem, N43_3Fin.Rst.sec_end h.near h.up hΛ hreal (by simp) hne, h.atR, ← m2, hin'] at h5
  have h6 : ((x : ℂ) - F t).arg = (F t - x).arg - π := by
    rw [← neg_sub (F t) (x : ℂ)]
    exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hFt)
  have h7 : ((t : ℂ) - (r : ℂ)).arg = π := by
    rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (sub_neg.2 ht.2)
  rw [h6, h7] at h5
  unfold fullTurn at h5
  exact key n (-j) (by push_cast; linarith)

/-- **The value just before the right corner.** -/
theorem corner (hk : flowing k) (hr : Lnd z γ x)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ Bnk k θ z S m e q)
    (h : Crn F z γ x l r) (hS : MapsTo F QH S) (hΛ : SecArg F Λ) {j : ℤ} (hj : (Passage.ray hWin z γ k θ).terminalIndex x j)
    {a₀ : ℝ} (ha₀ : a₀ < r) : ∃ c d, a₀ < c ∧ l < c ∧ c < d ∧ d < r ∧ ∀ t ∈ Ioo c d,
      Tendsto (fun y => m (F y) + θ * chi k - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ)) (𝓝 (-lam k + j * (2 * π * chi k))) := by
  have hP := hr.path
  have hpl' : Pl z γ := fun q hq => by obtain ⟨e, he, hR, -⟩ := hpl q hq; exact ⟨e, he, hR⟩
  obtain ⟨s₀, hs₀, hlog⟩ := hr.log_close
  obtain ⟨s₂, hs₂, hj2⟩ := (mem_late hP.ne).1 (show _ ∈ late (Alive (around hWin z) γ) from hj.2)
  have hs1 : max s₀ s₂ ∈ Alive (around hWin z) γ := by rcases max_choice s₀ s₂ with h | h <;> rw [h] <;> assumption
  obtain ⟨a, τ, haa, hla, hC⟩ := exists_clock hr hpl' h ha₀ hs1
  obtain ⟨q, e, t₀, b, gL, ζ, Z, he, hR, hB, hat, htb, hbr, hf, hL, hτ⟩ := exists_left hr hpl h hC
  obtain ⟨t₁, ht₁⟩ := exists_between htb
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  obtain ⟨ρ, hLo⟩ := N27_1Fin.exists_loc (d := .left) he hT (hL t₁ ht₁)
  obtain ⟨δ, hD⟩ := exists_disk hf ht₁ hLo.rpos
  obtain ⟨n, hN⟩ := local_arg hΛ he hf hLo hD
  have hsub : ∀ t ∈ Ioo (t₁ - δ) (t₁ + δ), t ∈ Ioo t₀ b := fun t ht => (hN.sub t ht).1
  have har : ∀ t ∈ Ioo t₀ b, t ∈ Ioo a r := fun t ht => ⟨hat.trans ht.1, ht.2.trans hbr⟩
  have hclk : ∀ t ∈ Ioo t₀ b, τ t = T (Z t) := fun t ht => by
    obtain ⟨m1, m2, m3⟩ := hT1 _ (Or.inr (hL t ht))
    have h1 := hf.value he ht m1
    rw [m2, he.exp] at h1
    refine (hC.uni t (har t ht) _ (hR.low (k := 0) (θ := 0) m3) ?_).symm
    rw [hr.pos_plane he hR m3, ← h1]; ring
  have hδ := hN.pos
  have h11 : t₁ ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  -- the integer
  have hnj : n = -j := by
    have hv : t₁ + δ / 2 ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
    have hvb := hsub _ hv
    have hlt : τ t₁ < τ (t₁ + δ / 2) := (hτ t₁ ht₁).2 _ ⟨by linarith, hvb.2.trans hbr⟩
    have m1 := (hC.mem t₁ (har t₁ ht₁))
    have m2 := hj2 ⟨m1.1, (le_max_right _ _).trans_lt m1.2⟩
    refine corner_index (k := k) (θ := θ) hr h hΛ hC (har t₁ ht₁) ⟨s₀, (le_max_left _ _).trans_lt m1.2, hlog⟩ ?_ (hτ t₁ ht₁).2
      (v := t₁ + δ / 2) ⟨by linarith, hvb.2.trans hbr⟩ ?_
    · have := m2.2
      rwa [N43_1Fin.ray_pos_eq hr.fine m1.1] at this
    · rw [hN.pair t₁ h11 _ hv (by linarith)]
      have e1 : ∀ s, Z t₁ + (Z s - Z t₁) = Z s := fun s => by ring
      have h2 := hLo.arc he (hD.sub t₁ h11).2 (hD.sub _ hv).2 (by rw [e1, e1, ← hclk t₁ ht₁, ← hclk _ hvb]; exact hlt)
      rw [e1, e1, ← hclk t₁ ht₁, ← hclk _ hvb] at h2
      rw [IGBlueprint.Lib.N31_5Fin.Com.arg_reads (k := k) (θ := θ) hR he hlt (hτ _ hvb).1.le, h2]
      have h4 : Z t₁ < Z (t₁ + δ / 2) := hf.edge.mono ht₁ hvb (by linarith)
      rw [Complex.arg_ofReal_of_nonneg (by linarith)]
      ring
  -- the limits
  refine ⟨t₁ - δ / 2, t₁ + δ / 2, ?_, ?_, by linarith, ?_, fun t ht => ?_⟩
  · exact haa.trans_lt (hat.trans (hsub (t₁ - δ / 2) ⟨by linarith, by linarith⟩).1)
  · exact hla.trans_lt (hat.trans (hsub (t₁ - δ / 2) ⟨by linarith, by linarith⟩).1)
  · exact (hsub (t₁ + δ / 2) ⟨by linarith, by linarith⟩).2.trans hbr
  have ht' : t ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := local_lim hk he hf hN (d := .left) hL t ht'
  obtain ⟨R, hR0, hR1⟩ : ∃ R > 0, ∀ y ∈ Icc (-R) R, t + y ∈ Ioo (t₁ - δ) (t₁ + δ) := by
    refine ⟨min (t - (t₁ - δ)) (t₁ + δ - t) / 2, by have := lt_min (sub_pos.2 ht'.1) (sub_pos.2 ht'.2); linarith, fun y hy => ?_⟩
    have h2 := lt_min (sub_pos.2 ht'.1) (sub_pos.2 ht'.2)
    have h3 := min_le_left (t - (t₁ - δ)) (t₁ + δ - t)
    have h4 := min_le_right (t - (t₁ - δ)) (t₁ + δ - t)
    constructor <;> linarith [hy.1, hy.2]
  have hcl : ∀ w ∈ closure (halfDisk R), 0 ≤ w.im ∧ ‖w‖ ≤ R := fun w hw => by
    have h2 : IsClosed ({w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | ‖w‖ ≤ R}) :=
      (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
    exact h2.closure_subset_iff.2 (fun v hv => ⟨(show 0 < v.im from hv.1).le, (mem_ball_zero_iff.1 hv.2).le⟩) hw
  have him : ∀ w : ℂ, ((t : ℂ) + w).im = w.im := fun w => by simp
  have hcase : ∀ w ∈ closure (halfDisk R), ((t : ℂ) + w) ∈ QH ∨ ∃ s ∈ Ioo (t₁ - δ) (t₁ + δ), (t : ℂ) + w = (s : ℂ) := fun w hw => by
    obtain ⟨h2, h3⟩ := hcl w hw
    rcases h2.lt_or_eq with h4 | h4
    · exact Or.inl (show 0 < ((t : ℂ) + w).im by rw [him]; exact h4)
    · refine Or.inr ⟨t + w.re, hR1 _ (abs_le.1 ((Complex.abs_re_le_norm w).trans h3)), Complex.ext (by simp) (by simp [← h4])⟩
  have hreal : ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ), τ s ∈ Alive (around hWin z) γ ∧ F s = N43_1Fin.pos hWin z γ (τ s) :=
    fun s hs => ⟨(hC.mem s (har s (hsub s hs))).1, hC.val s (har s (hsub s hs))⟩
  have hinj : ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ), ∀ s' ∈ Ioo (t₁ - δ) (t₁ + δ), F s = F s' → s = s' := by
    have h2 : ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ), ∀ s' ∈ Ioo (t₁ - δ) (t₁ + δ), s < s' → F s ≠ F s' := fun s hs s' hs' hlt h0 => by
      have h3 := (hτ s (hsub s hs)).2 s' ⟨hlt, (hsub s' hs').2.trans hbr⟩
      exact h3.ne (hC.uni s' (har s' (hsub s' hs')) _ (hreal s hs).1 (by rw [← (hreal s hs).2, h0]))
    intro s hs s' hs' h0
    rcases lt_trichotomy s s' with h3 | h3 | h3
    · exact absurd h0 (h2 s hs s' hs' h3)
    · exact h3
    · exact absurd h0.symm (h2 s' hs' s hs h3)
  have hch : N30_4Fin.Chart (fun w => F (t + w)) R := by
    refine ⟨hR0, ?_, ?_, ?_⟩
    · exact h.near.cont.comp (by fun_prop) fun w hw => by show 0 ≤ ((t : ℂ) + w).im; rw [him]; exact (hcl w hw).1
    · intro v hv w hw hvw
      have hvw' : F (t + v) = F (t + w) := hvw
      rcases hcase v hv with h2 | ⟨s, hs, h2⟩ <;> rcases hcase w hw with h3 | ⟨s', hs', h3⟩
      · exact add_left_cancel (h.near.inj h2 h3 hvw')
      · rw [h3, (hreal s' hs').2] at hvw'
        exact absurd hvw' ((h.off _ h2).2 _ (hreal s' hs').1)
      · rw [h2, (hreal s hs).2] at hvw'
        exact absurd hvw'.symm ((h.off _ h3).2 _ (hreal s hs).1)
      · rw [h2, h3] at hvw'
        have h4 := hinj s hs s' hs' hvw'
        exact add_left_cancel (h2.trans ((congrArg _ h4).trans h3.symm))
    · refine h.near.diff.comp (by fun_prop) fun w hw => ?_
      show 0 < ((t : ℂ) + w).im
      rw [him]; exact hw.1
  have htr : ∀ s ∈ Ioo (t₁ - δ) (t₁ + δ), F s - z ∈ e.trace q := fun s hs =>
    (hr.trace_iff he hR le_rfl).2 (Or.inr ⟨τ s, (hτ s (hsub s hs)).1.le, (hreal s hs).2⟩)
  have hQ : ∀ w ∈ halfDisk R, (t : ℂ) + w ∈ QH := fun w hw => by show 0 < ((t : ℂ) + w).im; rw [him]; exact hw.1
  have h2 := hB _ R hch (fun y hy => by
      show F ((t : ℂ) + (y : ℂ)) - z ∈ _
      rw [← Complex.ofReal_add]; exact htr _ (hR1 y ⟨hy.1.le, hy.2.le⟩)) (fun w hw => hS (hQ w hw))
      (fun w hw => N43_3Fin.Rst.maps_ext h.near (h.off_trace hr he hR) _ (hQ w hw)) 0 ⟨by linarith, hR0⟩
  have h3 : Tendsto (fun y : ℂ => y - t) (𝓝[QH] (t : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - t) (𝓝 (t : ℂ)) (𝓝 ((t : ℂ) - t)) := (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact (by simpa using this : Tendsto (fun y : ℂ => y - t) (𝓝 (t : ℂ)) (𝓝 ((0 : ℝ) : ℂ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show 0 < (y - t).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
  have h4 := (h2.comp h3).add h1
  have h5 : (0 : ℝ) + (Side.left.select (-lam k) (lam k) - n * (2 * π * chi k)) = -lam k + j * (2 * π * chi k) := by
    rw [hnj]; show 0 + (-lam k - _) = _; push_cast; ring
  rw [h5] at h4
  refine h4.congr fun y => ?_
  simp only [Function.comp_apply, add_sub_cancel]
  ring

end IGBlueprint.Lib.N62_2Fin
