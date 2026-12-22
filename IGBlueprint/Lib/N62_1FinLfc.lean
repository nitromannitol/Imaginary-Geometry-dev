import IGBlueprint.Lib.N62_1FinVal

/-!
# Node 62.1: the clock and the integer at the left corner

The mirror images of `N62_2FinClk` and of `N62_2Fin.corner_index`. `exists_clockL`: near the left corner `l` the point `F t` is `X (τ t)` with a
unique time, and `τ` is late at `l`. `ClockL.last`: a point before which the clock is larger. `index_left`: the integer of the secants.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {x : ℝ} {F : ℂ → ℂ} {l r b s₁ : ℝ} {τ : ℝ → ℝ} {k θ : ℝ} {Λ : ℂ × ℂ → ℝ}

/-- The clock on `(l, b)`, after the time `s₁`. -/
structure ClockL (F : ℂ → ℂ) (z : ℂ) (γ : Ray) (l b s₁ : ℝ) (τ : ℝ → ℝ) : Prop where
  lt : l < b
  mem : ∀ t ∈ Ioo l b, τ t ∈ Alive (around hWin z) γ ∧ s₁ < τ t
  val : ∀ t ∈ Ioo l b, F t = N43_1Fin.pos hWin z γ (τ t)
  uni : ∀ t ∈ Ioo l b, ∀ s ∈ Alive (around hWin z) γ, N43_1Fin.pos hWin z γ s = F t → s = τ t
  cont : ContinuousOn τ (Ioo l b)
  late : Tendsto τ (𝓝[>] l) (late (Alive (around hWin z) γ))

theorem exists_clockL (hr : Lnd z γ x) (hpl : Pl z γ) (h : Crn F z γ x l r) (hl : F l = x) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Alive (around hWin z) γ) : ∃ b τ, b ≤ r ∧ ClockL F z γ l b s₀ τ := by
  obtain ⟨s₂, hs₂, hi⟩ := hr.tail hpl
  have key : ∀ s ∈ Alive (around hWin z) γ, ∀ᶠ t : ℝ in 𝓝 l, F t ∉ {w | w = z ∨ ∃ t ≤ s, w = N43_1Fin.pos hWin z γ t} := fun s hs => by
    have h1 : Tendsto (fun t : ℝ => F t) (𝓝 l) (𝓝 (x : ℂ)) := by rw [← hl]; exact h.cont.tendsto l
    exact h1 ((hr.closed_past hpl hs).isOpen_compl.mem_nhds (hr.x_past hs))
  obtain ⟨a₁, b₁, hab, h1⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((key s₀ hs₀).and (key s₂ hs₂))
  set b := min r b₁ with hb
  have hlb : l < b := lt_min h.lt hab.2
  have hsub : ∀ t ∈ Ioo l b, t ∈ Ioo l r ∧ t ∈ Ioo a₁ b₁ := fun t ht =>
    ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, hab.1.trans ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hex : ∀ t ∈ Ioo l b, ∃ s ∈ Alive (around hWin z) γ, s₀ < s ∧ s₂ < s ∧ F t = N43_1Fin.pos hWin z γ s := fun t ht => by
    obtain ⟨b1, b2⟩ := h1 (hsub t ht).2
    rcases h.onT t (hsub t ht).1 with h2 | ⟨s, hs, h2⟩
    · exact absurd (Or.inl h2) b1
    · exact ⟨s, hs, not_le.1 fun h3 => b1 (Or.inr ⟨s, h3, h2⟩), not_le.1 fun h3 => b2 (Or.inr ⟨s, h3, h2⟩), h2⟩
  choose! τ t1 t2 t3 t4 using hex
  refine ⟨b, τ, min_le_left _ _, hlb, fun t ht => ⟨t1 t ht, t2 t ht⟩, t4,
    fun t ht s hs hst => hi (τ t) (t1 t ht) (t3 t ht) s hs (hst.trans (t4 t ht)), fun t ht => ?_, ?_⟩
  · refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
    have h2 := hr.near_time hpl (t1 t ht) (hi (τ t) (t1 t ht) (t3 t ht)) hε
    rw [← t4 t ht] at h2
    filter_upwards [h.cont.continuousAt.eventually h2, isOpen_Ioo.mem_nhds ht] with u hu hu'
    have h3 := hu (τ u) (t1 u hu') (t4 u hu')
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h3.1, h3.2]
  · intro S hS
    obtain ⟨s, hs, hsS⟩ := (mem_late hr.path.ne).1 hS
    show ∀ᶠ t in 𝓝[>] l, τ t ∈ S
    filter_upwards [(key s hs).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hlb] with t ht ht'
    exact hsS ⟨t1 t ht', not_le.1 fun h3 => ht (Or.inr ⟨τ t, h3, t4 t ht'⟩)⟩

theorem ClockL.big (hr : Lnd z γ x) (h : ClockL F z γ l b s₁ τ) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ) :
    ∃ ρ ∈ Ioo l b, ∀ t ∈ Ioo l ρ, s < τ t := by
  have h1 : ∀ᶠ t in 𝓝[>] l, s < τ t :=
    h.late ((mem_late hr.path.ne).2 ⟨s, hs, fun u hu => hu.2⟩)
  obtain ⟨ρ, h2, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h.lt).1 (h1.and (Ioo_mem_nhdsGT h.lt))
  obtain ⟨ρ', h4, h5⟩ := exists_between (show l < min ρ b from lt_min h2 h.lt)
  exact ⟨ρ', ⟨h4, h5.trans_le (min_le_right _ _)⟩, fun t ht => (h3 ⟨ht.1, ht.2.trans (h5.trans_le (min_le_left _ _))⟩).1⟩

/-- **The first point where the clock has a given value.** -/
theorem ClockL.last (hr : Lnd z γ x) (h : ClockL F z γ l b s₁ τ) {c : ℝ} (hc : c ∈ Ioo l b) :
    ∃ t₀ ∈ Ioc l c, ∀ t ∈ Ioo l t₀, τ t₀ < τ t := by
  obtain ⟨ρ, hρ, h1⟩ := h.big hr (h.mem c hc).1
  set ρ' := min c ρ with hρ'
  have h2 : ρ' ∈ Ioo l b := ⟨lt_min hc.1 hρ.1, (min_le_left _ _).trans_lt hc.2⟩
  have hsub : Icc ρ' c ⊆ Ioo l b := fun t ht => ⟨h2.1.trans_le ht.1, ht.2.trans_lt hc.2⟩
  have hK : IsCompact {t ∈ Icc ρ' c | τ t ≤ τ c} := by
    have h3 := (h.cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := τ c))
    exact isCompact_Icc.of_isClosed_subset h3 inter_subset_left
  obtain ⟨t₀, ⟨h3, h4⟩, h5⟩ := hK.exists_isLeast ⟨c, ⟨min_le_left _ _, le_rfl⟩, le_rfl⟩
  refine ⟨t₀, ⟨(hsub h3).1, h3.2⟩, fun t ht => h4.trans_lt ?_⟩
  rcases le_or_gt ρ' t with h6 | h6
  · exact not_le.1 fun h7 => absurd (h5 ⟨⟨h6, ht.2.le.trans h3.2⟩, h7⟩) (not_le.2 ht.2)
  · exact h1 t ⟨ht.1, h6.trans_le (min_le_right _ _)⟩

/-- **The integer at the left corner.** -/
theorem index_left (hr : Lnd z γ x) (h : Crn F z γ x l r) (hl : F l = x) (hΛ : SecArg F Λ) (hC : ClockL F z γ l b s₁ τ)
    {j n : ℤ} {t v : ℝ} (ht : t ∈ Ioo l b)
    (hlog : ∃ s₀ < τ t, ∀ s ∈ Alive (around hWin z) γ, s₀ < s → ∀ s' ∈ Alive (around hWin z) γ, s₀ < s' →
      |(Ray.logPath (around hWin z) γ s' - Ray.logPath (around hWin z) γ s).im| < π)
    (hj : Tendsto ((Passage.ray hWin z γ k θ).arg (τ t)) (late (Alive (around hWin z) γ))
      (𝓝 (((x : ℂ) - N43_1Fin.pos hWin z γ (τ t)).arg + j * fullTurn)))
    (hmono : ∀ t' ∈ Ioo l t, τ t < τ t') (hv : v ∈ Ioo l t)
    (hn : Λ ((t : ℂ), (v : ℂ)) = (Passage.ray hWin z γ k θ).arg (τ t) (τ v) - π + n * (2 * π)) : n = 1 - j := by
  have hpi := Real.pi_pos
  obtain ⟨s₀, hs, hlog⟩ := hlog
  have m1 := (hC.mem t ht).1
  have m2 := hC.val t ht
  obtain ⟨a1, a2⟩ := hr.arg_late (k := k) (θ := θ) hlog m1 hs
  have hin : ∀ t' ∈ Ioo l t, t' ∈ Ioo l b := fun t' ht' => ⟨ht'.1, ht'.2.trans ht.2⟩
  have hafter : ∀ t' ∈ Ioo l t, τ t' ∈ Alive (around hWin z) γ ∩ Ioi (τ t) ∧ F t' = N43_1Fin.pos hWin z γ (τ t') := fun t' ht' =>
    ⟨⟨(hC.mem t' (hin t' ht')).1, hmono t' ht'⟩, hC.val t' (hin t' ht')⟩
  have hFt : 0 < (F t).im := by rw [m2]; exact hr.path.maps m1
  have hFne : ∀ t' ∈ Ioo l t, F t' ≠ F t := fun t' ht' h0 => by
    have h1 := hC.uni t' (hin t' ht') _ m1 (by rw [← m2, h0])
    exact (hmono t' ht').ne h1
  have hTq : ∀ t' ∈ Ioo l t, ((t : ℂ), (t' : ℂ)) ∈ Tq F := fun t' ht' => Or.inr ⟨by simp, by simp, (hFne t' ht').symm⟩
  obtain ⟨i, hi⟩ := arg_const (isPreconnected_Ioo (a := l) (b := t)) (x := fun t' : ℝ => Λ ((t : ℂ), (t' : ℂ)))
    (y := fun t' => (Passage.ray hWin z γ k θ).arg (τ t) (τ t') - π) (z := fun t' : ℝ => dslope F t t')
    (hΛ.cont.comp (f := fun t' : ℝ => ((t : ℂ), (t' : ℂ))) (by fun_prop) hTq)
    ((a1.comp (hC.cont.mono fun t' ht' => hin t' ht') fun t' ht' => (hafter t' ht').1).sub continuousOn_const)
    (fun t' ht' => hΛ.arg _ (hTq t' ht'))
    (fun t' ht' => by
      have h5 := a2 _ (hafter t' ht').1
      rw [← m2, ← (hafter t' ht').2] at h5
      have h0 : t' - t < 0 := sub_neg.2 ht'.2
      have h6 : ((t' - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne
      have h7 := argOf_div h5 (argOf_principal h6)
      rw [Complex.arg_ofReal_of_neg h0] at h7
      have h8 : (t' : ℂ) ≠ t := fun h => h0.ne (sub_eq_zero.2 (Complex.ofReal_injective h))
      rw [dslope_of_ne _ h8, slope_def_field, ← Complex.ofReal_sub]
      exact h7)
  have key : ∀ i i' : ℤ, ((i : ℝ) - i') * (2 * π) = 0 → i = i' := fun i i' h => by
    have h7 : (i : ℝ) = i' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by positivity))
    exact_mod_cast h7
  have hin' : i = n := key i n (by have := hi v hv; linarith)
  -- the limit at the corner
  have hnb : (𝓝[>] l).NeBot := inferInstance
  have hreal : (F l).im = 0 := by rw [hl]; simp
  have hne : F t ≠ F l := fun h0 => by rw [h0, hreal] at hFt; exact lt_irrefl _ hFt
  have hmem : ((t : ℂ), (l : ℂ)) ∈ Tq F := Or.inr ⟨by simp, by simp, hne⟩
  have hev : ∀ᶠ t' in 𝓝[>] l, t' ∈ Ioo l t := Ioo_mem_nhdsGT ht.1
  have l1 : Tendsto (fun t' : ℝ => Λ ((t : ℂ), (t' : ℂ))) (𝓝[>] l) (𝓝 (Λ ((t : ℂ), (l : ℂ)))) := by
    refine (hΛ.cont _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun t' : ℝ => ((t : ℂ), (t' : ℂ))).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with t' ht' using hTq t' ht'
  have l2 := ((hj.comp hC.late).sub_const π).add_const ((i : ℝ) * (2 * π))
  have h5 := tendsto_nhds_unique l1 (l2.congr' (by filter_upwards [hev] with t' ht' using (hi t' ht').symm))
  rw [N43_3Fin.Rst.sec_symm hΛ hmem, N43_3Fin.Rst.sec_end h.near h.up hΛ hreal (by simp) hne, hl, ← m2, hin'] at h5
  have h6 : ((x : ℂ) - F t).arg = (F t - x).arg - π := by
    rw [← neg_sub (F t) (x : ℂ)]
    exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hFt)
  have h7 : ((t : ℂ) - (l : ℂ)).arg = 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (sub_pos.2 ht.1).le
  rw [h6, h7] at h5
  unfold fullTurn at h5
  exact key n (1 - j) (by push_cast; linarith)

end IGBlueprint.Lib.N62_1Fin
