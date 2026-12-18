import IGBlueprint.Lib.N29_1StationaryOrder

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

/-- The stationary one-sidedness theorem also applies when regularity, the absence
of reverse switches, and common translation have been shown almost everywhere.
On the discarded null set the sample is replaced by two parallel proper lines. -/
theorem ae_oneSided_of_stationary_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f b : Ω → ℝ → ℂ}
    (hf : ∀ᵐ ω ∂μ, ProperLine (f ω)) (hb : ∀ᵐ ω ∂μ, Continuous (b ω))
    (harc : ∀ᵐ ω ∂μ, ∀ u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hbm : Measurable (Function.uncurry b))
    (hdir : (∀ᵐ ω ∂μ, ∀ t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t) ∨
      (∀ᵐ ω ∂μ, ∀ t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (upSet (f ω)) (downSet (f ω)) t))
    {d : ℝ} (hd : d ≠ 0)
    (htrans : ∀ᵐ ω ∂μ, ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f (T ω)) = (fun z => z + w) '' range (f ω) ∧ ∀ s, b (T ω) s = b ω (s + c) + w) :
    ∀ᵐ ω ∂μ, range (b ω) ⊆ closure (upSet (f ω)) ∨ range (b ω) ⊆ closure (downSet (f ω)) := by
  classical
  let Good := fun ω => ProperLine (f ω) ∧ Continuous (b ω) ∧
    (∀ u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω)) ∧
    ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f (T ω)) = (fun z => z + w) '' range (f ω) ∧ ∀ s, b (T ω) s = b ω (s + c) + w
  -- The choice of forbidden switch is uniform before the conull set is formed.
  let Dir : Ω → Prop := if (∀ᵐ ω ∂μ, ∀ t, b ω t ∈ range (f ω) →
      ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t) then
    fun ω => ∀ t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t
    else fun ω => ∀ t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (upSet (f ω)) (downSet (f ω)) t
  have hDir : ∀ᵐ ω ∂μ, Dir ω := by
    by_cases h : (∀ᵐ ω ∂μ, ∀ t, b ω t ∈ range (f ω) →
      ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t)
    · unfold Dir
      rw [if_pos h]
      exact h
    · unfold Dir
      rw [if_neg h]
      exact hdir.resolve_left h
  have hgood : ∀ᵐ ω ∂μ, Good ω := hf.and (hb.and (harc.and htrans))
  let N := toMeasurable μ {ω | ¬ (Good ω ∧ Dir ω)}
  have hN0 : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 (hgood.and hDir)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : ∀ ω ∉ N, Good ω ∧ Dir ω := fun ω hw => by
    by_contra hn
    exact hw (subset_toMeasurable _ _ hn)
  let A := ⋂ n : ℕ, (T^[n]) ⁻¹' Nᶜ
  have hAm : MeasurableSet A := MeasurableSet.iInter fun n =>
    hNm.compl.preimage (hT.measurable.iterate n)
  have hAae : ∀ᵐ ω ∂μ, ω ∈ A := by
    have h : ∀ᵐ ω ∂μ, ω ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
    have he (n : ℕ) : ∀ᵐ ω ∂μ, T^[n] ω ∈ Nᶜ := by
      apply ae_of_ae_map (hT.measurable.iterate n).aemeasurable
      rw [(hT.iterate n).map_eq]
      exact h
    filter_upwards [ae_all_iff.2 he] with ω hω
    exact mem_iInter.2 hω
  have hTA : MapsTo T A A := by
    intro ω hω
    refine mem_iInter.2 fun n => ?_
    have hh := mem_iInter.1 hω (n+1)
    change T^[n+1] ω ∈ Nᶜ at hh
    change T^[n] (T ω) ∈ Nᶜ
    simpa only [Function.iterate_succ_apply] using hh
  have hGA : ∀ ω ∈ A, Good ω ∧ Dir ω := by
    intro ω hω
    have hh := mem_iInter.1 hω 0
    exact hN ω hh
  let f₀ : ℝ → ℂ := Complex.ofReal
  let b₀ : ℝ → ℂ := fun s => (s : ℂ) + Complex.I
  let f' : Ω → ℝ → ℂ := fun ω => if ω ∈ A then f ω else f₀
  let b' : Ω → ℝ → ℂ := fun ω => if ω ∈ A then b ω else b₀
  let T' : Ω → Ω := A.piecewise T id
  have hT'm : Measurable T' := hT.measurable.piecewise hAm measurable_id
  have hT'eq : T' =ᵐ[μ] T := hAae.mono fun ω h => Set.piecewise_eq_of_mem _ _ _ h
  have hT' : MeasurePreserving T' μ μ := ⟨hT'm, (Measure.map_congr hT'eq).trans hT.map_eq⟩
  have hf₀ : ProperLine f₀ := by
    refine ⟨Complex.continuous_ofReal, Complex.ofReal_injective, ?_, ?_⟩
    · change Tendsto (fun x : ℝ => ((x : ℂ)).re) atBot atBot
      rw [show (fun x : ℝ => ((x : ℂ)).re) = id from funext Complex.ofReal_re]
      exact tendsto_id
    · change Tendsto (fun x : ℝ => ((x : ℂ)).re) atTop atTop
      rw [show (fun x : ℝ => ((x : ℂ)).re) = id from funext Complex.ofReal_re]
      exact tendsto_id
  have hb₀ : Continuous b₀ := Complex.continuous_ofReal.add continuous_const
  have hnot (u : ℝ) : b₀ u ∉ range f₀ := by
    rintro ⟨v, hv⟩
    have he := congrArg Complex.im hv
    simp [b₀,f₀] at he
  have hf' (ω : Ω) : ProperLine (f' ω) := by
    by_cases h : ω ∈ A
    · simpa [f',h] using (hGA ω h).1.1
    · simp [f',h,hf₀]
  have hb' (ω : Ω) : Continuous (b' ω) := by
    by_cases h : ω ∈ A
    · simpa [b',h] using (hGA ω h).1.2.1
    · simp [b',h,hb₀]
  have harc' (ω : Ω) (u v : ℝ) (huv : u < v) : ¬ b' ω '' Icc u v ⊆ range (f' ω) := by
    by_cases h : ω ∈ A
    · simpa [f',b',h] using (hGA ω h).1.2.2.1 u v huv
    · simp only [f',b',h,if_false]
      exact fun h' => hnot u (h' (mem_image_of_mem _ ⟨le_rfl,huv.le⟩))
  have hfm' (q : ℚ) : Measurable (fun ω => f' ω q) := by
    have hm : Measurable (A.piecewise (fun ω => f ω q) (fun _ => f₀ q)) :=
      Measurable.piecewise hAm (hfm q) measurable_const
    convert hm using 1
    funext ω
    by_cases h : ω ∈ A <;> simp [f', Set.piecewise, h]
  have hbm' : Measurable (Function.uncurry b') := by
    have hm : Measurable (((Prod.fst : Ω × ℝ → Ω) ⁻¹' A).piecewise (Function.uncurry b) (b₀ ∘ Prod.snd)) :=
      Measurable.piecewise (hAm.preimage measurable_fst) hbm (hb₀.measurable.comp measurable_snd)
    convert hm using 1
    funext z
    by_cases h : z.1 ∈ A <;> simp [Function.uncurry, b', Set.piecewise, h]
  have hdir' : (∀ ω t, b' ω t ∈ range (f' ω) → ¬ Switches (b' ω) (downSet (f' ω)) (upSet (f' ω)) t) ∨
      (∀ ω t, b' ω t ∈ range (f' ω) → ¬ Switches (b' ω) (upSet (f' ω)) (downSet (f' ω)) t) := by
    by_cases h : (∀ᵐ ω ∂μ, ∀ t, b ω t ∈ range (f ω) →
      ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t)
    · left
      intro ω t
      by_cases hω : ω ∈ A
      · have hD := (hGA ω hω).2
        unfold Dir at hD
        rw [if_pos h] at hD
        simpa [f',b',hω] using hD t
      · simp only [b',f',hω,if_false]
        exact fun hh => (hnot t hh).elim
    · right
      intro ω t
      by_cases hω : ω ∈ A
      · have hD := (hGA ω hω).2
        unfold Dir at hD
        rw [if_neg h] at hD
        simpa [f',b',hω] using hD t
      · simp only [b',f',hω,if_false]
        exact fun hh => (hnot t hh).elim
  have htrans' (ω : Ω) : ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f' (T' ω)) = (fun z => z + w) '' range (f' ω) ∧
        ∀ s, b' (T' ω) s = b' ω (s+c) + w := by
    by_cases hω : ω ∈ A
    · have hh : T' ω = T ω := Set.piecewise_eq_of_mem _ _ _ hω
      have ht := hTA hω
      simpa [hh,f',b',hω,ht] using (hGA ω hω).1.2.2.2
    · have hh : T' ω = ω := Set.piecewise_eq_of_notMem _ _ _ hω
      simp only [hh,f',b',hω,if_false]
      refine ⟨(d : ℂ), -d, Complex.ofReal_re _, ?_, fun s => ?_⟩
      · ext z
        constructor
        · rintro ⟨r,rfl⟩
          exact ⟨((r-d : ℝ) : ℂ), ⟨r-d,rfl⟩, by push_cast; ring⟩
        · rintro ⟨_,⟨r,rfl⟩,rfl⟩
          exact ⟨r+d, by simp [f₀]⟩
      · simp [b₀]
        push_cast
        ring
  have ho := ae_oneSided_of_stationary hT' hf' hb' harc' hfm' hbm' hdir' hd htrans'
  filter_upwards [hAae,ho] with ω hω h
  simpa [f',b',hω] using h

end IGBlueprint.Lib.N29_1
