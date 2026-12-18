import IGBlueprint.Lib.N21_1PairOpenIntegrals

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Continuous angles and uniform bounds on the absolute cotangent
primitives close every exact open radial prefix through its terminal
clock, including both reciprocal conditions there. -/
theorem RawOpen.close {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawOpen q μ a B z R T) (hT : 0 < T)
    (hR : R.frozen a) (hB : Continuous B)
    (hbound : ∀ i : a.Idx, ∃ C : ℝ, ∀ t<T,
      (∫ r in (0:ℝ)..t, |Real.cot (R.gap a i r.toNNReal/2)|) ≤ C) :
    RawThrough q μ a B z R T := by
  have hgc (i : a.Idx) : Continuous (R.gap a i) := ((hR.2.1 _).add continuous_const).sub hR.1
  have hI (i : a.Idx) (t : ℝ≥0) (ht : t<T) :
      IntervalIntegrable (fun r : ℝ => Real.cot (R.gap a i r.toNNReal/2)) volume 0 t :=
    GapContraction.intervalIntegrable_cot (hgc i) ((h t ht t le_rfl).2.2.1 i).1
  have hnc (i : a.Idx) : noCollisionTime (R.gap a i) T := by
    obtain ⟨C,hC⟩ := hbound i
    exact RawOpen.noCollisionTime_of_abs_cot_bound hT h i (hI i) hC
  have hIc (i : a.Idx) : ContinuousOn (cotInt (R.gap a i)) (Icc 0 T) := by
    have hi := GapContraction.intervalIntegrable_cot (hgc i) (hnc i)
    have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le (show (0:ℝ) ≤ T from T.2)] at hc
    have he : MapsTo NNReal.toReal (Icc 0 T) (Icc 0 (T:ℝ)) := fun u hu =>
      ⟨u.2,NNReal.coe_le_coe.2 hu.2⟩
    exact hc.comp NNReal.continuous_coe.continuousOn he
  have hltFilter : NeBot (𝓝[<] T) := nhdsLT_neBot_of_exists_lt ⟨0,hT⟩
  letI : NeBot (𝓝[<] T) := hltFilter
  have hlt : ∀ᶠ t in 𝓝[<] T,t<T := self_mem_nhdsWithin
  have hordered : (R.atCut a T).ordered := by
    rw [ordered_cut_iff]
    refine ⟨fun i j hij => ?_,fun i => ⟨?_,?_⟩⟩
    · have hg₁ := (hgc i).continuousAt.tendsto.mono_left (show 𝓝[<] T ≤ 𝓝 T from nhdsWithin_le_nhds)
      have hg₂ := (hgc j).continuousAt.tendsto.mono_left (show 𝓝[<] T ≤ 𝓝 T from nhdsWithin_le_nhds)
      exact le_of_tendsto_of_tendsto hg₁ hg₂ (hlt.mono fun t ht =>
        ((ordered_cut_iff a R t).1 (h t ht t le_rfl).1).1 hij)
    · exact ge_of_tendsto ((hgc i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hlt.mono fun t ht => ((ordered_cut_iff a R t).1 (h t ht t le_rfl).1).2 i |>.1)
    · exact le_of_tendsto ((hgc i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hlt.mono fun t ht => ((ordered_cut_iff a R t).1 (h t ht t le_rfl).1).2 i |>.2)
  have hsubset : Iio T⊆Icc 0 T := fun t ht => ⟨bot_le,ht.le⟩
  have hprim (i : a.Idx) : Tendsto (cotInt (R.gap a i)) (𝓝[<] T) (𝓝 (cotInt (R.gap a i) T)) :=
    ((hIc i) T ⟨bot_le,le_rfl⟩).tendsto.mono_left (nhdsWithin_mono _ hsubset)
  have hf (i : a.Idx) : R.V i.val T=z.2 i+cotInt (R.gap a i) T := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hR.2.1 i.val).continuousAt.tendsto.mono_left (show 𝓝[<] T ≤ 𝓝 T from nhdsWithin_le_nhds))
      (tendsto_const_nhds.add (hprim i))
    exact hlt.mono fun t ht => ((h t ht t le_rfl).2.2.1 i).2
  have hw : R.W T=z.1+Real.sqrt q*B T+q*μ*T-(∑ i : a.Idx,a.ρ i*cotInt (R.gap a i) T)/2 := by
    have hs : Tendsto (fun t : ℝ≥0 => ∑ i : a.Idx,a.ρ i*cotInt (R.gap a i) t) (𝓝[<] T)
        (𝓝 (∑ i : a.Idx,a.ρ i*cotInt (R.gap a i) T)) :=
      tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul (hprim i)
    have hb := hB.continuousAt.tendsto.mono_left (show 𝓝[<] T ≤ 𝓝 T from nhdsWithin_le_nhds)
    have ht := NNReal.continuous_coe.continuousAt.tendsto.mono_left (show 𝓝[<] T ≤ 𝓝 T from nhdsWithin_le_nhds)
    apply tendsto_nhds_unique_of_eventuallyEq (hR.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul hb)).add (tendsto_const_nhds.mul ht)).sub
        (hs.div_const 2))
    exact hlt.mono fun t ht => (h t ht t le_rfl).2.2.2
  intro t ht
  rcases lt_or_eq_of_le ht with hlt|rfl
  · obtain ⟨ho,hk,hf,hw⟩ := h t hlt t le_rfl
    exact ⟨ho,fun _ => hk,hf,hw⟩
  · exact ⟨hordered,fun hbad => (lt_irrefl _ hbad).elim,fun i => ⟨hnc i,hf i⟩,hw⟩

end IGBlueprint.Lib.N21_1Pair
