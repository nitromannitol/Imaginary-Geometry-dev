import IGBlueprint.Lib.N28_2Flattening

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2

/-- A directed local flattening fills an actual real neighborhood
of its contact using any prescribed sufficiently short initial
and outgoing time interval. Thus a nearby flattened real point
is necessarily from that local arc. -/
theorem flattening_real_neighborhood {a : Passage} {u : ℝ} {F : Flattening}
    (ha : a.localArc u) (hF : F.straight a u) {ε : ℝ} (hε : 0<ε) :
    ∃ d>0,d<ε ∧
      (∀ v∈Icc (u-d) (u+d),(F.F (a.pos v)).im=0) ∧
      StrictMonoOn (fun v=>(F.F (a.pos v)).re) (Icc (u-d) (u+d)) ∧
      ∃ r>0,∀ z : ℂ,‖F.F z‖<r→(F.F z).im=0→z∈a.pos '' Icc (u-d) (u+d) := by
  obtain ⟨d₀,hd₀,_,hac,_,_⟩ := ha
  obtain ⟨_,h0,N,hN,hMono,hReal⟩ := hF
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.1 hN
  let d := min (min d₀ (δ/2)) (ε/2)
  have hd : 0<d := lt_min (lt_min hd₀ (half_pos hδ)) (half_pos hε)
  have hdε : d<ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hdd : d≤d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hdδ : d<δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  let J := Icc (u-d) (u+d)
  have hJN : J⊆N := by
    intro t ht
    apply hBall
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hJ : J⊆Icc (u-d₀) (u+d₀) := Icc_subset_Icc (by linarith) (by linarith)
  let g := fun t=>(F.F (a.pos t)).re
  have hgc : ContinuousOn g J := (Complex.continuous_re.comp F.F.continuous).comp_continuousOn (hac.mono hJ)
  have hu : u∈J := ⟨by linarith,by linarith⟩
  have hg0 : g u=0 := by simp [g,h0]
  have hgL : g (u-d)<0 := by
    rw [←hg0]
    exact hMono (hJN ⟨le_rfl,by linarith⟩) (hJN hu) (sub_lt_self _ hd)
  have hgR : 0<g (u+d) := by
    rw [←hg0]
    exact hMono (hJN hu) (hJN ⟨by linarith,le_rfl⟩) (lt_add_of_pos_right _ hd)
  let r := min (-g (u-d)) (g (u+d))
  have hr : 0<r := lt_min (neg_pos.2 hgL) hgR
  refine ⟨d,hd,hdε,fun v hv=>hReal v (hJN hv),hMono.mono hJN,r,hr,?_⟩
  intro z hz him
  have hRe : |(F.F z).re|<r := (Complex.abs_re_le_norm _).trans_lt hz
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (show u-d≤u+d by linarith) hgc
    (show (F.F z).re∈Icc (g (u-d)) (g (u+d)) from
      ⟨by linarith [(abs_lt.1 hRe).1,min_le_left (-g (u-d)) (g (u+d))],
        by linarith [(abs_lt.1 hRe).2,min_le_right (-g (u-d)) (g (u+d))]⟩)
  exact ⟨v,hv,F.F.injective (Complex.ext he ((hReal v (hJN hv)).trans him.symm))⟩

/-- A physical positive flattening preserves the real symmetric
pair phase on a conformal chart's distinct closure pairs. -/
theorem flattened_sector_pair {K : Set ℂ} {f : ℂ→ℂ} {L : ℂ→ℂ→ℝ}
    (hfc : ContinuousOn f K) (hfi : InjOn f K) (hL : PairLift K f L)
    {F : Flattening} (hF : PairLift univ F.F F.L) :
    PairLift K (F.F∘f) (fun z w=>L z w+F.L (f z) (f w)) := by
  refine ⟨hL.1.add (hF.1.comp ?_ ?_),?_⟩
  · exact (hfc.comp continuous_fst.continuousOn (fun q hq=>hq.1)).prodMk
      (hfc.comp continuous_snd.continuousOn (fun q hq=>hq.2.1))
  · exact fun q hq=>⟨mem_univ _,mem_univ _,hfi.ne hq.1 hq.2.1 hq.2.2⟩
  · intro z hz w hw hne
    exact ⟨N27_2.pair_comp hL hfi hF hw hz hne.symm,
      by rw [(hL.2 z hz w hw hne).2,(hF.2 _ (mem_univ _) _ (mem_univ _) (hfi.ne hz hw hne)).2]⟩

end IGBlueprint.Lib.N28_2
