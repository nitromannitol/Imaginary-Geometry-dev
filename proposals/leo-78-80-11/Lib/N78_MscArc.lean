import IGBlueprint.Lib.N78_TrlFinSed

/-! Node 78.1, the Markov step, `SideChartStep`: a boundary ray of a chart which runs on a line.
`path_arc`: a simple path on the arc of a line stays between its two ends. `ray_arc`: the same for the image of one real ray. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function Bornology
open scoped Real

namespace IGBlueprint.E3.Msc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- The closed arc of a line in the packed sphere. -/
def arcSet (f : ℝ → ℂ) : Set Sph := pt '' (lineArc f '' Icc 0 1)

theorem isClosed_arcSet {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (arcSet f) :=
  ((isCompact_Icc.image_of_continuousOn (lineArc_continuousOn hf)).image OnePoint.continuous_coe).isClosed

theorem path_arc {f : ℝ → ℂ} (hf : ProperLine f) {γ : ℝ → Sph} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ arcSet f) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, ∃ s₁ ∈ Icc (0 : ℝ) 1, γ 0 = pt (lineArc f s₀) ∧ γ 1 = pt (lineArc f s₁) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ uIcc s₀ s₁, γ t = pt (lineArc f s) := by
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ arcSet f := by
    intro t ht
    have h1 : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    have h2 := (h1.symm ▸ hc : ContinuousOn γ (closure (Ioo 0 1))).image_closure
    have h3 : γ '' Ioo 0 1 ⊆ arcSet f := by rintro _ ⟨u, hu, rfl⟩; exact h u hu
    exact closure_minimal h3 (isClosed_arcSet hf) (h2 ⟨t, h1.symm ▸ ht, rfl⟩)
  choose! S hS hSe using fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    show ∃ s ∈ Icc (0 : ℝ) 1, γ t = pt (lineArc f s) by
      obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hall t ht
      exact ⟨s, hs, e.symm⟩
  have hlc : ContinuousOn (fun s => pt (lineArc f s)) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hf)
  have hli : InjOn (fun s => pt (lineArc f s)) (Icc 0 1) := fun s hs t ht e =>
    lineArc_injOn hf hs ht (OnePoint.coe_injective e)
  have hSc : ContinuousOn S (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨Icc 0 1 ∩ γ ⁻¹' ((fun s => pt (lineArc f s)) '' (Icc 0 1 ∩ C)), hc.preimage_isClosed_of_isClosed isClosed_Icc
      ((isCompact_Icc.inter_right hC).image_of_continuousOn (hlc.mono inter_subset_left)).isClosed, ?_⟩
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, S t, ⟨hS t h2, h1⟩, (hSe t h2).symm⟩, h2⟩
    · rintro ⟨⟨h2, s, ⟨hs, hsC⟩, e⟩, -⟩
      have : s = S t := hli hs (hS t h2) (e.trans (hSe t h2))
      exact ⟨show S t ∈ C from this ▸ hsC, h2⟩
  have hSi : InjOn S (Icc 0 1) := fun s hs t ht e => hi hs ht (by rw [hSe s hs, hSe t ht, e])
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨S 0, hS 0 m0, S 1, hS 1 m1, hSe 0 m0, hSe 1 m1, fun t ht => ⟨S t, ?_, hSe t ht⟩⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hSc hSi with hm | hm
  · exact Icc_subset_uIcc ⟨hm.monotoneOn m0 ht ht.1, hm.monotoneOn ht m1 ht.2⟩
  · exact Icc_subset_uIcc' ⟨hm.antitoneOn ht m1 ht.2, hm.antitoneOn m0 ht ht.1⟩

/-- The closed ray of the side `e` as a path from `0` to the pole. -/
def rayPath (e : Side) (t : ℝ) : Sph := if t < 1 then realPt (e.sign * (t / (1 - t))) else pole

theorem rayPath_cont (e : Side) : ContinuousOn (rayPath e) (Icc 0 1) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · have h1 : ContinuousAt (fun t : ℝ => realPt (e.sign * (t / (1 - t)))) t := by
      have h2 : ContinuousAt (fun t : ℝ => ((e.sign * (t / (1 - t)) : ℝ) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)))
      exact OnePoint.continuous_coe.continuousAt.comp h2
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with u hu using (ite_eq_left hu).symm
  · have e1 : rayPath e 1 = pole := ite_eq_right (lt_irrefl _)
    have hlt : Tendsto (rayPath e) (𝓝[<] 1) (𝓝 pole) := by
      have h1 : Tendsto (fun t : ℝ => ((e.sign * (t / (1 - t)) : ℝ) : ℂ)) (𝓝[<] 1) (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        have h2 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
          have h3 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
              rw [sub_self] at this
              exact this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (mem_Iio.1 ht)
          have h4 := ((tendsto_id (α := ℝ) (x := 𝓝 1)).mono_left (nhdsWithin_le_nhds (s := Iio 1))).pos_mul_atTop zero_lt_one
            (tendsto_inv_nhdsGT_zero.comp h3)
          exact h4.congr fun t => by simp [div_eq_mul_inv]
        refine (tendsto_abs_atTop_atTop.comp h2).congr fun t => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        cases e <;> simp [Side.sign]
      refine (SeedM.tendsto_pt_cobounded (l := (𝓝[<] (1 : ℝ)).map fun t => e.sign * (t / (1 - t)))
        (by rw [tendsto_map'_iff]; exact h1)).comp tendsto_map |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (ite_eq_left ht).symm
    show Tendsto (rayPath e) (𝓝[Icc 0 1] 1) (𝓝 (rayPath e 1))
    rw [e1]
    have h5 : Tendsto (rayPath e) (𝓝[≤] 1) (𝓝 pole) := by
      rw [← Iio_insert, nhdsWithin_insert]
      exact tendsto_sup.2 ⟨by rw [tendsto_pure_left]; intro s hs; rw [e1]; exact mem_of_mem_nhds hs, hlt⟩
    exact h5.mono_left (nhdsWithin_mono _ Icc_subset_Iic_self)

theorem sign_sq (e : Side) : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]

theorem rayPath_inj (e : Side) : InjOn (rayPath e) (Icc 0 1) := by
  intro s hs t ht h
  have hp : ∀ x : ℝ, realPt x ≠ pole := fun x => OnePoint.coe_ne_infty _
  unfold rayPath at h
  split_ifs at h with h1 h2 h2
  · have h3 : e.sign * (s / (1 - s)) = e.sign * (t / (1 - t)) := Complex.ofReal_injective (OnePoint.coe_injective h)
    have h4 : s / (1 - s) = t / (1 - t) := mul_left_cancel₀ (fun h0 => by have := sign_sq e; simp [h0] at this) h3
    rw [div_eq_div_iff (by linarith) (by linarith)] at h4
    linarith
  · exact absurd h (hp _)
  · exact absurd h.symm (hp _)
  · linarith [hs.2, ht.2]

theorem rayPath_mem (e : Side) (t : ℝ) : rayPath e t ∈ closure half := by
  unfold rayPath
  split_ifs
  · exact N9_8.realPt_mem_closure_half _
  · exact N17_2Chart.pole_mem

/-- **A ray on a line.** The ends of the ray are on the line and the ray runs between them. -/
theorem ray_arc {f : ℝ → ℂ} (hf : ProperLine f) {c : SphereMap} (hc : ContinuousOn c (closure half))
    (hi : InjOn c (closure half)) (e : Side) (h : ∀ x ∈ e.ray, c (realPt x) ∈ arcSet f) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, ∃ s₁ ∈ Icc (0 : ℝ) 1, c (pt 0) = pt (lineArc f s₀) ∧ c pole = pt (lineArc f s₁) ∧
      ∀ x ∈ e.ray, ∃ s ∈ uIcc s₀ s₁, c (realPt x) = pt (lineArc f s) := by
  obtain ⟨s₀, h0, s₁, h1, e0, e1, hs⟩ := path_arc hf (γ := c ∘ rayPath e)
    (hc.comp (rayPath_cont e) fun t _ => rayPath_mem e t)
    (fun s hs t ht he => rayPath_inj e hs ht (hi (rayPath_mem e s) (rayPath_mem e t) he)) (fun t ht => by
      have h2 : rayPath e t = realPt (e.sign * (t / (1 - t))) := ite_eq_left ht.2
      show c (rayPath e t) ∈ _
      rw [h2]
      refine h _ ?_
      show 0 < e.sign * (e.sign * (t / (1 - t)))
      rw [← mul_assoc, sign_sq, one_mul]
      exact div_pos ht.1 (sub_pos.2 ht.2))
  have a0 : rayPath e 0 = pt 0 := by simp [rayPath, realPt]
  have a1 : rayPath e 1 = pole := ite_eq_right (lt_irrefl _)
  refine ⟨s₀, h0, s₁, h1, by rw [← e0, comp_apply, a0], by rw [← e1, comp_apply, a1], fun x hx => ?_⟩
  have hx' : 0 < e.sign * x := hx
  have hp : 0 < 1 + e.sign * x := by linarith
  have hlt : e.sign * x / (1 + e.sign * x) < 1 := (div_lt_one hp).2 (by linarith)
  obtain ⟨s, hs1, hs2⟩ := hs (e.sign * x / (1 + e.sign * x)) ⟨(div_pos hx' hp).le, hlt.le⟩
  refine ⟨s, hs1, ?_⟩
  rw [← hs2, comp_apply, rayPath, ite_eq_left hlt]
  congr 2
  have h3 : e.sign * x / (1 + e.sign * x) / (1 - e.sign * x / (1 + e.sign * x)) = e.sign * x := by
    field_simp; ring
  rw [h3, ← mul_assoc, sign_sq, one_mul]

end IGBlueprint.E3.Msc
end
