import IGBlueprint.Lib.N28_2P2bInlay
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N37_3MC

/-!
# Node 28.2, piece P2b: the clock of the segment

`rides_of`: the chord whose image is the path after the landing meets the image of the inner edge for the first time
inside its time interval, and up to this time the path is the image of the segment in the chart of the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P2b

variable {N : Nest} {B : ℂ → ℂ} {β : ℂ → ℝ} {W V : Set ℂ} {p : ℝ → ℂ} {τ : ℝ} {f χ : ℂ → ℂ} {c : Curve} {z : ℂ}

/-- The first time in a closed set is a hitting time if it is before the end. -/
theorem first_hit {E : Set Sph} (hE : IsClosed E) (h : c.firstTime E < 1) : c.run (c.firstTime E) ∈ E := by
  obtain ⟨t, ht, htA⟩ := (N37_3.firstTime_le_iff hE c (c.firstTime E)).1 le_rfl |>.resolve_left (not_le.2 h)
  have h1 : c.run t ∈ E := by rw [N1_2.run_eq_rep]; exact htA
  have h2 : c.firstTime E ≤ t := N4_1.firstTime_le t.2 h1
  rwa [le_antisymm h2 ht]

/-- A clock runs through every intermediate value. -/
theorem clock_value (hτ : τ < 1) {ρ : ℝ → ℝ} (h0 : ContinuousOn ρ (Ico τ 1)) (h2 : ρ τ = 0)
    (h4 : Tendsto ρ (𝓝[<] 1) (𝓝 1)) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) : ∃ τ' ∈ Ioo τ 1, ρ τ' = T := by
  have h5 : ∀ᶠ t in 𝓝[<] (1 : ℝ), T < ρ t ∧ t ∈ Ioo τ 1 :=
    (h4.eventually_const_lt hT.2).and (Ioo_mem_nhdsLT hτ)
  obtain ⟨t₁, h6, h7⟩ := h5.exists
  obtain ⟨τ', h8, h9⟩ := intermediate_value_Icc h7.1.le (h0.mono fun t ht => ⟨ht.1, ht.2.trans_lt h7.2⟩)
    (show T ∈ Icc (ρ τ) (ρ t₁) from ⟨h2 ▸ hT.1.le, h6.le⟩)
  refine ⟨τ', ⟨lt_of_le_of_ne h8.1 fun h => ?_, h8.2.trans_lt h7.2⟩, h9⟩
  rw [← h, h2] at h9
  exact hT.1.ne h9

/-- **The path rides on the segment.** -/
theorem rides_of (hN : N.valid) (hV : V ⊆ H) (hI : Inlay N V z B β) (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c)
    (hχ : ∀ y ∈ closure (points N.outer.inside), f (B y) = χ y) {s : Side} {m : ℝ} (hm : -2 < m) :
    ∃ τ' ∈ Ioo (0 : ℝ) 1, Rides N χ ((launchOf (.one s 0 m) B β).segment N c) p τ τ' := by
  have hA := inlay_valid hN hV hI (s := s) hm
  set A := launchOf (.one s 0 m) B β with hAd
  have hemb : ∀ w : ℂ, A.embed (pt w) = pt (B w) := fun w => rfl
  set K0 := closure (onSphere N.inner.inside) with hK0
  set K := closure (onSphere N.outer.inside) with hK
  set E := A.embed '' N.inner.edge.trace with hEd
  set T := c.firstTime E with hTd
  set J := InverseOn A.embed K with hJd
  have hKK : K0 ⊆ K := N4_1.closure_inner_subset hN
  have hedge : N.inner.edge.trace ⊆ K0 := by
    refine Subset.trans ?_ frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact subset_union_left
  have hJ : ∀ x ∈ K, J (A.embed x) = x := fun x hx => by
    have h1 := Classical.epsilon_spec (p := fun y => y ∈ K ∧ A.embed y = A.embed x) ⟨x, hx, rfl⟩
    exact hA.2.2.2.1 h1.1 hx h1.2
  have hEc : IsClosed E := N4_1.isClosed_E hN hA
  have hstart : c.run 0 = pt 0 := hB.chord.2.1
  have hsub : (c.through E).trace ⊆ A.embed '' K0 := N4_1.segment_trace_subset hN hA hstart hB.chord.2.2.2
  have hTI : T ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem c E
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, (c.through E).run r = c.run (T * r) := fun r hr => N1_1.part_run c hTI hr
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, c.run (T * r) ∈ A.embed '' K0 := fun r hr => hrun r hr ▸ hsub ⟨r, hr, rfl⟩
  -- the hitting time is an interior time
  have hT1 : T < 1 := by
    refine lt_of_le_of_ne hTI.2 fun h => ?_
    have h1 := hin 1 ⟨zero_le_one, le_rfl⟩
    rw [h, one_mul, show c.run 1 = pole from hB.chord.2.2.1] at h1
    exact hA.2.2.2.2.2.1 (image_mono hKK h1)
  have hhit : c.run T ∈ E := first_hit hEc hT1
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTI.1 fun h => ?_
    rw [← h, hstart, ← hA.2.1] at hhit
    obtain ⟨x, hx, hx'⟩ := hhit
    have h0 : realPt 0 ∈ K := N4_1.realPt_mem_closure hN.2.2.1 (Ioo_subset_Icc_self (zero_mem_Ioo hN.2.2.1))
    have h1 : x = realPt 0 := hA.2.2.2.1 (hKK (hedge hx)) h0 (by rw [hx']; simp [realPt])
    rw [h1] at hx
    rcases N4_1Chain.real_edge hN.1 hx with h2 | h2
    · exact hN.1.1.ne' h2
    · exact hN.1.2.1.ne h2
  -- the segment and its clock
  set F : ℝ → Sph := J ∘ (c.through E).run with hF
  have hFc : ContinuousOn F unitInterval :=
    (N4_1.continuousOn_inverseOn hN hA).comp (N17_2Window.continuous_run _).continuousOn fun r hr => hsub ⟨r, hr, rfl⟩
  have hFi : InjOn F unitInterval := fun r hr r' hr' he => by
    have h1 : J (c.run (T * r)) = J (c.run (T * r')) := by rw [← hrun r hr, ← hrun r' hr']; exact he
    obtain ⟨x, hx, hx'⟩ := hin r hr
    obtain ⟨y, hy, hy'⟩ := hin r' hr'
    rw [← hx', ← hy', hJ x (hKK hx), hJ y (hKK hy)] at h1
    have h2 : c.run (T * r) = c.run (T * r') := by rw [← hx', ← hy', h1]
    exact mul_left_cancel₀ hT0.ne' (hB.chord.1 (unitInterval.mul_mem hTI hr) (unitInterval.mul_mem hTI hr') h2)
  obtain ⟨φ, hφm, hφs, hφ⟩ := N5_2Fin.exists_clock hFc
  have hseg : A.segment N c = Curve.ofFun F := rfl
  have hφi : StrictMono φ := hφm.strictMono_of_injective fun a b h => by
    have h1 : F a = F b := by rw [← hφ a, ← hφ b, h]
    exact Subtype.ext (hFi a.2 b.2 h1)
  have hφc : Continuous φ := hφm.continuous_of_surjective hφs
  have hφ0 : φ 0 = 0 := by
    obtain ⟨a, ha⟩ := hφs 0
    exact le_antisymm ((hφm (show 0 ≤ a from bot_le)).trans ha.le) bot_le
  have hφ1 : φ 1 = 1 := by
    obtain ⟨a, ha⟩ := hφs 1
    exact le_antisymm le_top (ha.ge.trans (hφm (show a ≤ 1 from le_top)))
  have hFx : ∀ r ∈ Icc (0 : ℝ) 1, ∃ y ∈ closure (points N.inner.inside), F r = pt y ∧ c.run (T * r) = pt (B y) :=
    fun r hr => by
      obtain ⟨x, hx, hx'⟩ := hin r hr
      obtain ⟨y, hy, rfl⟩ := N4_1Chain.exists_pt hN.1 hx
      refine ⟨y, ?_, ?_, hx'.symm⟩
      · rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact hy
      · show J ((c.through E).run r) = _
        rw [hrun r hr, ← hx', hJ _ (hKK hx)]
  -- the end time
  obtain ⟨ρ, h0, h1, h2, h3, h4, h5⟩ := hB.clock
  obtain ⟨τ', hτ', hρ⟩ := clock_value hτ.2 h0 h2 h4 ⟨hT0, hT1⟩
  have hsubI : Icc τ τ' ⊆ Ico τ 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hτ'.2⟩
  have hτm : τ ∈ Icc τ τ' := ⟨le_rfl, hτ'.1.le⟩
  have hτ'm : τ' ∈ Icc τ τ' := ⟨hτ'.1.le, le_rfl⟩
  have hq : ∀ t ∈ Icc τ τ', ρ t / T ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h6 : 0 ≤ ρ t := h2 ▸ h1.monotoneOn (hsubI hτm) (hsubI ht) ht.1
    have h7 : ρ t ≤ T := hρ ▸ h1.monotoneOn (hsubI ht) (hsubI hτ'm) ht.2
    exact ⟨div_nonneg h6 hT0.le, (div_le_one hT0).2 h7⟩
  let g : ℝ → ℝ := fun t => φ (projIcc 0 1 zero_le_one (ρ t / T))
  have hg : ∀ t (ht : t ∈ Icc τ τ'), g t = φ ⟨ρ t / T, hq t ht⟩ := fun t ht => by
    show ((φ (projIcc 0 1 zero_le_one (ρ t / T)) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem zero_le_one (hq t ht)]
  refine ⟨τ', ⟨hτ.1.trans hτ'.1, hτ'.2⟩, ⟨hτ'.1, ⟨g, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact (continuous_subtype_val.comp (hφc.comp continuous_projIcc)).comp_continuousOn
      ((h0.mono hsubI).div_const T)
  · intro a ha b hb hab
    rw [hg a ha, hg b hb]
    exact hφi (show ρ a / T < ρ b / T from div_lt_div_of_pos_right (h1 (hsubI ha) (hsubI hb) hab) hT0)
  · rw [hg τ hτm]
    have : (⟨ρ τ / T, hq τ hτm⟩ : unitInterval) = 0 := Subtype.ext (by simp [h2])
    rw [this, hφ0]; rfl
  · rw [hg τ' hτ'm]
    have : (⟨ρ τ' / T, hq τ' hτ'm⟩ : unitInterval) = 1 := Subtype.ext (by simp [hρ, hT0.ne'])
    rw [this, hφ1]; rfl
  · intro t ht
    obtain ⟨y, hy, h6, h7⟩ := hFx _ (hq t ht)
    rw [mul_div_cancel₀ _ hT0.ne'] at h7
    rw [hseg, hg t ht, hφ ⟨ρ t / T, hq t ht⟩, h5 t (hsubI ht), h7]
    show f (B y) = χ (value (F (ρ t / T)))
    rw [h6]
    refine hχ y ?_
    have h8 : pt y ∈ K0 := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image] at hy; exact hy
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact hKK h8
  · intro r hr
    obtain ⟨a, ha⟩ := hφs ⟨r, hr⟩
    obtain ⟨y, hy, h6, -⟩ := hFx a a.2
    have h7 : (Curve.ofFun F).run r = F a := by rw [← hφ a, ha]
    rw [hseg, h7, h6]; exact hy
  · show (Curve.ofFun F).run 1 ∈ _
    have h6 : (Curve.ofFun F).run 1 = F 1 := by
      have := hφ 1
      rw [hφ1] at this; exact this
    have h7 : F 1 = J (c.run T) := by
      show J ((c.through E).run 1) = _
      rw [hrun 1 ⟨zero_le_one, le_rfl⟩, mul_one]
    obtain ⟨x, hx, hx'⟩ := hhit
    rw [h6, h7, ← hx', hJ x (hKK (hedge hx))]
    exact hx

end IGBlueprint.Lib.N28_2P2b
