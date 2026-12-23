import IGBlueprint.Lib.N72_6FinLclCod
import IGBlueprint.Lib.N65_4FinT8
import IGBlueprint.Lib.N65_4FinAsm

/-!
# Node 72.8: first exits of projected curves

`map_through`: the first piece of a projected curve is the projection of the first piece. `code_same`: two curves with a common start whose end has left the window have
the same exit code. `code_all`: the same for curves which are equal, or which start outside the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam)

variable {X Y : Curve} {Φ : SphereMap} {A : Set Sph}

/-- **The first piece of the projection.** -/
theorem map_through (hΦ : ContinuousOn Φ X.trace) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h1 : Φ (X.run τ) ∈ A ∨ τ = 1)
    (hmin : ∀ r ∈ Ico (0 : ℝ) τ, Φ (X.run r) ∉ A) : (X.map Φ).through A = (X.part 0 τ).map Φ := by
  have hc : ContinuousOn (Φ ∘ X.run) (Icc 0 1) := hΦ.comp (N17_2Window.continuous_run X).continuousOn fun u hu => ⟨u, hu, rfl⟩
  obtain ⟨φ, h⟩ := exists_clocked hc
  have hrun : ∀ u ∈ Icc (0:ℝ) 1, (X.map Φ).run (φ u) = Φ (X.run u) := h.run
  have hft : (X.map Φ).firstTime A = φ τ := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ?_) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    · rintro r (rfl | hr)
      exacts [zero_le_one, hr.1.1]
    · rcases h1 with h1 | rfl
      · exact Or.inr ⟨h.maps hτ, by rw [hrun τ hτ]; exact h1⟩
      · exact Or.inl h.one
    · rintro r (rfl | ⟨hr, hrA⟩)
      · exact (h.maps hτ).2
      · obtain ⟨u, hu, rfl⟩ := h.surj hr
        rw [hrun u hu] at hrA
        exact h.mono hτ hu (not_lt.1 fun h2 => hmin u ⟨hu.1, h2⟩ hrA)
  have hu : ∀ u ∈ Icc (0:ℝ) 1, τ * u ∈ Icc (0:ℝ) 1 ∧ τ * u ≤ τ := fun u hu =>
    ⟨⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans hτ.2⟩, mul_le_of_le_one_right hτ.1 hu.2⟩
  have h0 := h.maps hτ
  show (X.map Φ).part 0 ((X.map Φ).firstTime A) = _
  rw [hft, N60_4Fin.part_map le_rfl hτ.1 hτ.2 hΦ]
  show Curve.ofFun (fun u => (X.map Φ).run (0 + (φ τ - 0) * u)) = _
  have hg : ContinuousOn (fun u => (X.map Φ).run (0 + (φ τ - 0) * u)) (Icc 0 1) := ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  symm
  rcases h0.1.eq_or_lt with h2 | h2
  · refine N62_7Fin.ofFun_congr hg fun u hu' => ?_
    have h3 := hu u hu'
    have h4 : φ (τ * u) = 0 := le_antisymm (by rw [h2]; exact h.mono h3.1 hτ h3.2) (h.maps h3.1).1
    show (X.map Φ).run (0 + (φ τ - 0) * u) = Φ (X.run (0 + (τ - 0) * u))
    rw [← h2, zero_add, zero_add, sub_zero, sub_zero, zero_mul, ← h4, hrun _ h3.1]
  · refine ofFun_reparam (φ := fun u => φ (τ * u) / φ τ) hg ⟨fun a ha b hb hab => ?_, fun u hu' => ?_, fun v hv => ?_⟩ fun u hu' => ?_
    · exact (div_le_div_iff_of_pos_right h2).2 (h.mono (hu a ha).1 (hu b hb).1 (mul_le_mul_of_nonneg_left hab hτ.1))
    · exact ⟨div_nonneg (h.maps (hu u hu').1).1 h2.le, (div_le_one h2).2 (h.mono (hu u hu').1 hτ (hu u hu').2)⟩
    · have hv' : φ τ * v ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg h2.le hv.1, (mul_le_of_le_one_right h2.le hv.2).trans h0.2⟩
      obtain ⟨w, hw, e⟩ := intermediate_value_Icc hτ.1 (h.toClk.cont.mono (Icc_subset_Icc le_rfl hτ.2))
        (show φ τ * v ∈ Icc (φ 0) (φ τ) from ⟨by rw [h.zero]; exact hv'.1, mul_le_of_le_one_right h2.le hv.2⟩)
      have hτ0 : 0 < τ := hτ.1.lt_of_ne fun h3 => by rw [← h3, h.zero] at h2; exact lt_irrefl _ h2
      refine ⟨w / τ, ⟨div_nonneg hw.1 hτ0.le, (div_le_one hτ0).2 hw.2⟩, ?_⟩
      show φ (τ * (w / τ)) / φ τ = v
      rw [mul_div_cancel₀ _ hτ0.ne', e, mul_div_cancel_left₀ _ h2.ne']
    · show (X.map Φ).run (0 + (φ τ - 0) * (φ (τ * u) / φ τ)) = Φ (X.run (0 + (τ - 0) * u))
      rw [zero_add, zero_add, sub_zero, sub_zero, mul_div_cancel₀ _ h2.ne', hrun _ (hu u hu').1]

/-- **The first piece is known from a start** which reaches the closed set. -/
theorem start_through (hΦ : ContinuousOn Φ X.trace) (hA : IsClosed A) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (h : Φ (X.run t) ∈ A) :
    (X.map Φ).through A = ((X.part 0 t).map Φ).through A := by
  have htI : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  have hc : ContinuousOn (Φ ∘ X.run) (Icc 0 1) := hΦ.comp (N17_2Window.continuous_run X).continuousOn fun u hu => ⟨u, hu, rfl⟩
  obtain ⟨τ, hτ, hτA, hmin⟩ : ∃ τ ∈ Icc (0 : ℝ) t, Φ (X.run τ) ∈ A ∧ ∀ r ∈ Ico 0 τ, Φ (X.run r) ∉ A := by
    have hK : IsCompact (Icc (0 : ℝ) t ∩ (Φ ∘ X.run) ⁻¹' A) :=
      isCompact_Icc.of_isClosed_subset ((hc.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc hA) inter_subset_left
    obtain ⟨τ, h2, h3⟩ := hK.exists_isLeast ⟨t, ⟨ht.1.le, le_rfl⟩, h⟩
    exact ⟨τ, h2.1, h2.2, fun r hr h4 => absurd (h3 ⟨⟨hr.1, hr.2.le.trans h2.1.2⟩, h4⟩) (not_le.2 hr.2)⟩
  have hs : (X.part 0 t).trace ⊆ X.trace := by
    rw [N15_1.trace_part _ le_rfl ht.1.le ht.2]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)
  have hτ1 : τ / t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hτ.1 ht.1.le, (div_le_one ht.1).2 hτ.2⟩
  have hr : ∀ r ∈ Icc (0:ℝ) 1, (X.part 0 t).run r = X.run (t * r) := fun r hr => N48_3Fin.part_run X htI hr
  rw [map_through hΦ ⟨hτ.1, hτ.2.trans ht.2⟩ (.inl hτA) hmin, map_through (hΦ.mono hs) hτ1 (.inl ?_) fun r hr' h1 => ?_, N47_3Fin.part_part0 X htI hτ1,
    mul_div_cancel₀ _ ht.1.ne']
  · rw [hr _ hτ1, mul_div_cancel₀ _ ht.1.ne']; exact hτA
  · rw [hr r ⟨hr'.1, hr'.2.le.trans hτ1.2⟩] at h1
    exact hmin _ ⟨mul_nonneg ht.1.le hr'.1, by have := (lt_div_iff₀ ht.1).1 hr'.2; linarith⟩ h1

/-- **Two curves with a common start which has left the window** have the same first piece. -/
theorem code_same (hX : ContinuousOn Φ X.trace) (hY : ContinuousOn Φ Y.trace) (hA : IsClosed A) {t v : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1)
    (e : X.part 0 t = Y.part 0 v) (h : Φ (X.run t) ∈ A) : (X.map Φ).through A = (Y.map Φ).through A := by
  have hrun : X.run t = Y.run v := by
    have := congrArg Curve.finish e
    rwa [N60_4Fin.part_finish, N60_4Fin.part_finish] at this
  rw [start_through hX hA ht h, e, ← start_through hY hA hv (hrun ▸ h)]

/-- **Curves which start outside the window.** -/
theorem code_zero (hX : ContinuousOn Φ X.trace) (hY : ContinuousOn Φ Y.trace) (e : X.run 0 = Y.run 0) (h : Φ (X.run 0) ∈ A) :
    (X.map Φ).through A = (Y.map Φ).through A := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn : ∀ {Z : Curve}, ∀ r ∈ Ico (0:ℝ) 0, Φ (Z.run r) ∉ A := fun r hr => absurd hr.2 (not_lt.2 hr.1)
  rw [map_through hX h0 (.inl h) hn, map_through hY h0 (.inl (e ▸ h)) hn]
  refine congrArg (fun c : Curve => c.map Φ) ((N65_4Fin.head_iff h0 h0).2 fun r _ => ?_)
  rw [zero_mul, e]

end IGBlueprint.Lib.N72_8Fin
