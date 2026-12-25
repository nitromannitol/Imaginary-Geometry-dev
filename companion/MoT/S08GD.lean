import IGBlueprint.Lib.N80_1ZClkB
import MoT.S08GC
import MoT.S08CC

/-!
# Piece 8g, part D: the slit plane read in the current disk

One fixed ray `e` without repeats (`Free e`), an inward time `v`, the physical chart `Φ = rayChart e (-v)`. The outward map `e.inv v` is
continuous on the closed disk, and each boundary value belongs to at most two points of the circle: so the boundary values of
`F = Φ⁻¹ ∘ ψ` are read off from those of `ψ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (slit)
open scoped Real NNReal

namespace MoT.S08G
open Anc7 Anc8 MoT.S08C MoT.S08D
open IGBlueprint.Lib.N29_6Fin (off face Bank exists_bank inv_mem_trace Long)

/-- A good ray without repeats. -/
structure Free (e : PlaneRay) : Prop where
  ln : N37_4Fin.Ln e
  none : repeatTimes e.η = ∅

variable {e : PlaneRay}

namespace Free
variable (h : Free e)
include h

theorem gen : e.generated := h.ln.fine.gen
theorem ne (t : ℝ) : e.η t ≠ 0 := h.ln.fine.ne t

theorem inj : Function.Injective e.η := by
  have key : ∀ s t, s < t → e.η s ≠ e.η t := fun s t hst he => by
    have : t ∈ repeatTimes e.η := ⟨s, hst, he⟩
    rw [h.none] at this; exact this
  intro s t hst
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd hst (key s t h1)
  · exact h1
  · exact absurd hst.symm (key t s h1)

theorem X_mem (t : ℝ) : e.X t ∈ Ioo 0 (2 * π) := by
  have h1 := N29_6Fin.X_mem h.gen t
  have h2 : t ∉ repeatTimes e.η := by rw [h.none]; exact fun h => h
  rw [repeatTimes_eq h.ln, mem_ofPred_eq, not_or] at h2
  exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h2.1), lt_of_le_of_ne h1.2 h2.2⟩

theorem no_contact : contactPairs e.tipLog = ∅ := eq_empty_of_forall_notMem fun z hz => by
  have h4 : max z.1 z.2 ∈ repeatTimes e.η := by
    rw [← range_max h.ln h.ln.fine.cont h.ln.fine.exp]; exact ⟨⟨z, hz⟩, rfl⟩
  rw [h.none] at h4; exact h4

theorem exp_eq : (fun t => Complex.exp (e.tipLog t)) = e.η := funext h.ln.fine.exp

theorem exists_base : ∃ ψ g x₁ x₂, Base e.η ψ g x₁ x₂ := by
  have h1 := S08G.exists_base h.ln.fine.line h.ln.below h.no_contact (by rw [h.exp_eq]; exact h.inj)
  rwa [h.exp_eq] at h1

theorem slit_connected : IsConnected (slit e) := by
  rw [N29_7Fin.slit_eq h.ln.fine]; exact connected_of_empty h.ln.fine.line h.ln.below h.no_contact

end Free

theorem endNeg_neBot : endNeg.NeBot := by
  have h : Tendsto (fun t : ℝ => (t : ℂ) + Complex.I) atBot endNeg := tendsto_endNeg.2
    ⟨tendsto_id.congr fun t => by simp, Eventually.of_forall fun t => by rw [mem_S]; simp; linarith [Real.pi_gt_three]⟩
  exact h.neBot

theorem endPos_neBot : endPos.NeBot := by
  have h : Tendsto (fun t : ℝ => (t : ℂ) + Complex.I) atTop endPos := tendsto_endPos.2
    ⟨tendsto_id.congr fun t => by simp, Eventually.of_forall fun t => by rw [mem_S]; simp; linarith [Real.pi_gt_three]⟩
  exact h.neBot

theorem mem_slitPlane {y : ℂ} : y ∈ slitPlane e ↔ y⁻¹ ∈ slit e := by
  simp [slitPlane, slit]

section Cut
variable (h : Free e) {ψ : ℂ → ℂ} (c : SlitChart e ψ) (v : ℝ)
include h

theorem tip_mem {s : ℝ} (hs : v < s) : (e.inward v).tip (s - v).toNNReal ∈ D ∧
    e.inv v (pt ((e.inward v).tip (s - v).toNNReal)) = pt (e.η s) := by
  have h1 := N73_1Fin.chart_tip h.gen v (s - v).toNNReal
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hs.le), add_sub_cancel] at h1
  refine ⟨?_, h1⟩
  have h2 : (e.inward v).tip (s - v).toNNReal ∈ closure D :=
    RadSew.tip_mem_closure (N28_1Fin.inward_allGen h.gen v).cont ((N24_5.step_of_generated h.gen v _).1)
  rw [D, closure_ball _ one_ne_zero, ← ball_union_sphere] at h2
  refine h2.resolve_right fun h3 => ?_
  have h4 : (e.inward v).tip (s - v).toNNReal = cis (Complex.arg ((e.inward v).tip (s - v).toNNReal)) := by
    have := Complex.norm_mul_exp_arg_mul_I ((e.inward v).tip (s - v).toNNReal)
    rw [mem_sphere_zero_iff_norm.1 h3, Complex.ofReal_one, one_mul] at this
    exact this.symm
  obtain ⟨z, hz, he⟩ := inv_mem_trace h.gen v (Complex.arg ((e.inward v).tip (s - v).toNNReal))
  rw [cpt, ← h4, h1] at he
  rcases hz with h5 | ⟨r, hr, h5⟩
  · exact h.ne s ((OnePoint.coe_injective he).trans h5)
  · exact absurd (h.inj ((OnePoint.coe_injective he).trans h5.symm)) (ne_of_gt (lt_of_le_of_lt hr hs))

/-- A point of the plane is in the outward domain as soon as it is not drawn. -/
theorem mem_domain {z : ℂ} (hz : z ∉ e.trace v) : pt z ∈ e.domain v := by
  have hbij := (IGBlueprint.QClock.rd h.gen v).1.1.2.2.1
  by_cases h1 : z ∈ range e.η
  · obtain ⟨s, rfl⟩ := h1
    have hs : v < s := by
      by_contra! h2; exact hz (Or.inr ⟨s, h2, rfl⟩)
    obtain ⟨h3, h4⟩ := tip_mem h v hs
    rw [← h4]; exact hbij.mapsTo (mem_image_of_mem pt h3)
  · have hzs : z ∈ slit e := by
      rintro (h2 | h2)
      · exact hz (Or.inl h2)
      · exact h1 h2
    obtain ⟨ψ, g, x₁, x₂, b⟩ := h.exists_base
    have hsub : pt '' slit e ⊆ (pt '' e.trace v)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      rw [OnePoint.coe_injective he] at hy
      rcases hy with h2 | ⟨r, -, h2⟩
      · exact hx (Or.inl h2)
      · exact hx (Or.inr ⟨r, h2⟩)
    have hcl : pole ∈ closure (pt '' slit e) := by
      have := endNeg_neBot
      have h2 : Tendsto (fun z => pt (ψ z)⁻¹) endNeg (𝓝 pole) := by
        have h3 : Tendsto (fun z => (ψ z)⁻¹) endNeg (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact]
          refine tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨b.neg, ?_⟩)
          filter_upwards [mem_endNeg] with z hz using (b.bij.mapsTo hz).1
        exact OnePoint.tendsto_coe_infty.comp (by rwa [coclosedCompact_eq_cocompact])
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [mem_endNeg] with z hz using mem_image_of_mem pt (mem_slitPlane.1 (b.bij.mapsTo hz))
    have hpre : IsPreconnected (insert pole (pt '' slit e)) :=
      (h.slit_connected.isPreconnected.image pt OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset hcl subset_closure)
    refine hpre.subset_connectedComponentIn (mem_insert _ _) ?_ (mem_insert_of_mem _ (mem_image_of_mem pt hzs))
    refine insert_subset ?_ hsub
    rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty x hx

theorem notin_trace {ζ : ℂ} (hζ : ζ ∈ D) {z : ℂ} (hz : e.inv v (pt ζ) = pt z) : z ∉ e.trace v := fun h1 => by
  have h2 := (IGBlueprint.QClock.rd h.gen v).1.1.2.2.1.mapsTo (mem_image_of_mem pt hζ)
  rw [hz] at h2
  exact connectedComponentIn_subset _ _ h2 (mem_image_of_mem pt h1)

/-- The points of the circle: the force, the driving point, and the open banks. -/
theorem circle_cases {ζ : ℂ} (hζ : ζ ∈ circle) : ζ = cis (e.v v) ∨ ζ = cis (e.w v) ∨
    ∃ s : Side, ∃ x ∈ Ioo (0 : ℝ) 1, ζ = cis (off e v s x - e.U v) := by
  have hX := h.X_mem v
  have h2 : ζ = cis (Complex.arg ζ) := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rw [mem_sphere_zero_iff_norm.1 hζ, Complex.ofReal_one, one_mul] at this
    exact this.symm
  obtain ⟨p, hp, n, hn⟩ : ∃ p ∈ Ico (0 : ℝ) (2 * π), ∃ n : ℤ, Complex.arg ζ + e.U v = p + 2 * π * n := by
    refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg ζ + e.U v), by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg ζ + e.U v),
      toIcoDiv Real.two_pi_pos 0 (Complex.arg ζ + e.U v), ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (Complex.arg ζ + e.U v)
    rw [zsmul_eq_mul] at this; linarith
  have h3 : ζ = cis (p - e.U v) := by
    rw [h2, show Complex.arg ζ = p - e.U v + 2 * π * n by linarith, N28_1Fin.cis_add_turn]
  rcases lt_trichotomy p (2 * π - e.X v) with h4 | h4 | h4
  · rcases hp.1.eq_or_lt with h5 | h5
    · refine Or.inr (Or.inl ?_)
      rw [h3, ← h5, zero_sub, N29_6Fin.cis_w]
    · refine Or.inr (Or.inr ⟨.right, 1 - p / (2 * π - e.X v), ⟨?_, ?_⟩, ?_⟩)
      · rw [sub_pos, div_lt_one (h5.trans h4)]; exact h4
      · rw [sub_lt_self_iff]; exact div_pos h5 (h5.trans h4)
      · have h6 : 2 * π - e.X v ≠ 0 := (h5.trans h4).ne'
        rw [h3]; congr 2
        simp only [off, Side.select, reduceCtorEq, ite_false]; field_simp; ring
  · refine Or.inl ?_
    rw [h3, h4, show 2 * π - e.X v - e.U v = -e.U v + (-e.X v) + 2 * π * (1 : ℤ) by push_cast; ring, N28_1Fin.cis_add_turn,
      N29_6Fin.cis_add, ← N29_6Fin.cis_w, ← N29_6Fin.cis_add]
    rfl
  · refine Or.inr (Or.inr ⟨.left, (p - (2 * π - e.X v)) / e.X v, ⟨div_pos (sub_pos.2 h4) hX.1, ?_⟩, ?_⟩)
    · rw [div_lt_one hX.1]; linarith [hp.2]
    · have h6 := hX.1.ne'
      rw [h3]; congr 2
      simp only [off, Side.select, ite_true]; field_simp; ring

theorem inv_tip : e.inv v (pt (cis (e.w v))) = pt (e.η v) := (N24_5Ray.atTip_of_generated h.gen v).2

theorem long (s : Side) : Long e v s := by
  have hX := h.X_mem v
  cases s
  · exact hX.1
  · exact hX.2

/-- On an open bank the values are earlier points of the ray, each once. -/
theorem bank_time (s : Side) : ∃ T : ℝ → ℝ, InjOn T (Ioo 0 1) ∧ ∀ x ∈ Ioo (0 : ℝ) 1, T x < v ∧
    e.inv v (pt (cis (off e v s x - e.U v))) = pt (e.η (T x)) := by
  obtain ⟨T, hT⟩ := exists_bank h.ln.fine.good (long h v s)
  refine ⟨T, hT.mono.injOn, fun x hx => ⟨?_, hT.val x hx⟩⟩
  have h1 : (x + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (hT.mono hx h1 (by linarith [hx.2])).trans_le (hT.le _ h1)

theorem fiber_pole {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) (hq : e.inv v (pt ζ) = pole) : ζ = 0 := by
  have d := IGBlueprint.QClock.rd h.gen v
  rw [← ball_union_sphere] at hζ
  rcases hζ with h1 | h1
  · exact OnePoint.coe_injective (d.1.1.2.2.1.injOn (mem_image_of_mem pt h1) (mem_image_of_mem pt (mem_ball_self one_pos)) (hq.trans d.2.1.symm))
  · exfalso
    have hn : ∀ θ, e.inv v (pt (cis θ)) ≠ pole := fun θ h2 => by
      obtain ⟨z, -, hz⟩ := inv_mem_trace h.gen v θ
      exact OnePoint.coe_ne_infty z (hz.symm.trans h2)
    rcases circle_cases h v h1 with rfl | rfl | ⟨s, x, -, rfl⟩ <;> exact hn _ hq

theorem circle_trace {ζ : ℂ} (hζ : ζ ∈ circle) : ∃ z ∈ e.trace v, e.inv v (pt ζ) = pt z := by
  rcases circle_cases h v hζ with rfl | rfl | ⟨s, x, -, rfl⟩ <;> exact inv_mem_trace h.gen v _

theorem fiber_later {s : ℝ} (hs : v < s) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) (hq : e.inv v (pt ζ) = pt (e.η s)) :
    ζ = (e.inward v).tip (s - v).toNNReal := by
  obtain ⟨h1, h2⟩ := tip_mem h v hs
  rw [← ball_union_sphere] at hζ
  rcases hζ with h3 | h3
  · exact OnePoint.coe_injective ((IGBlueprint.QClock.rd h.gen v).1.1.2.2.1.injOn (mem_image_of_mem pt h3) (mem_image_of_mem pt h1) (hq.trans h2.symm))
  · exfalso
    obtain ⟨z, hz, he⟩ := circle_trace h v h3
    exact notin_trace h v h1 (h2.trans (hq.symm.trans he)) hz

theorem fiber_zero {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) (hq : e.inv v (pt ζ) = pt 0) : ζ = cis (e.v v) := by
  rw [← ball_union_sphere] at hζ
  rcases hζ with h3 | h3
  · exact absurd (mem_insert _ _) (notin_trace h v h3 hq)
  · rcases circle_cases h v h3 with h4 | rfl | ⟨s, x, hx, rfl⟩
    · exact h4
    · rw [inv_tip h v] at hq; exact absurd (OnePoint.coe_injective hq) (h.ne _)
    · obtain ⟨T, -, hT⟩ := bank_time h v s
      rw [(hT x hx).2] at hq; exact absurd (OnePoint.coe_injective hq) (h.ne _)

end Cut

end MoT.S08G
