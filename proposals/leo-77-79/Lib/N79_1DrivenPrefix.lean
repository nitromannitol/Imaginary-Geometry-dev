import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N27_1PrefixState

/-! # Block Q: a prefix of a driven line is driven

If a stub `e.prefixTo T` of a generated plane ray, joined with the image of a curve `B`, is again a prefix of `e`, then
the same holds for every prefix `A` of `B` whose image leaves the stub, at a time later than `T`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1Driven

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N47_2Fin (part_of)

/-- the parametrization of `e.prefixTo t` is continuous on the unit interval -/
theorem continuousOn_prefix {e : PlaneRay} (hg : e.generated) (t : ℝ) :
    ContinuousOn (fun r : ℝ => if r ≤ 0 then pt 0 else pt (e.η (t + Real.log r))) (Icc 0 1) := by
  obtain ⟨h0, -, hc, -⟩ := hg t
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · subst h
    have h1 : Tendsto (fun r : ℝ => pt (e.η (t + Real.log r))) (𝓝[>] 0) (𝓝 (pt 0)) :=
      (hpt.tendsto 0).comp (h0.comp
        (tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero))
    have h2 : ContinuousWithinAt (fun r : ℝ => if r ≤ 0 then pt 0 else pt (e.η (t + Real.log r)))
        (Ioi 0) 0 := by
      show Tendsto _ _ (𝓝 (if (0 : ℝ) ≤ 0 then pt 0 else _))
      rw [if_pos le_rfl]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [if_neg (not_le.2 hx)]
    refine (continuousWithinAt_Ioi_iff_Ici.1 h2).mono fun x hx => hx.1
  · have h1 : ContinuousWithinAt (fun r : ℝ => pt (e.η (t + Real.log r))) (Ioc 0 1) r := by
      refine hpt.continuousAt.comp_continuousWithinAt ?_
      refine (hc (t + Real.log r) ?_).comp (f := fun x => t + Real.log x)
        (continuousWithinAt_const.add (Real.continuousAt_log h.ne').continuousWithinAt) ?_
      · exact add_le_of_nonpos_right (Real.log_nonpos h.le hr.2)
      · intro x hx
        exact add_le_of_nonpos_right (Real.log_nonpos hx.1.le hx.2)
    have h2 : ContinuousWithinAt (fun r : ℝ => if r ≤ 0 then pt 0 else pt (e.η (t + Real.log r)))
        (Ioc 0 1) r :=
      h1.congr (fun x hx => if_neg (not_le.2 hx.1)) (if_neg (not_le.2 h))
    refine h2.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with x hx hx0
    exact ⟨hx0, hx.2⟩

/-- **A prefix of a driven curve is driven.** -/
theorem prefix_driven {e : PlaneRay} (hg : e.generated) {T t : ℝ} {Φ : Sph → Sph} {A B : Curve}
    (hAB : A.Prefix B) (hΦ : ContinuousOn Φ B.trace) (hS : (e.prefixTo T).finish = Φ B.start)
    (hP : (e.prefixTo T).join (B.map Φ) = e.prefixTo t) (hA : Φ A.finish ∉ (e.prefixTo T).trace) :
    ∃ t' > T, (e.prefixTo T).join (A.map Φ) = e.prefixTo t' := by
  obtain ⟨u, hu, rfl⟩ := hAB
  set S := e.prefixTo T with hSdef
  have hsub : (B.part 0 u).trace ⊆ B.trace := by
    rw [N60_4Fin.part_tr B le_rfl hu.1 hu.2]
    exact image_mono (Icc_subset_Icc_right hu.2)
  have hSM : S.finish = (B.map Φ).start := by
    rw [hS]; exact ((N7_4Fin.map_facts' hΦ).1).symm
  obtain ⟨θ, hθ, j1, j2⟩ := N60_4Fin.join_split hSM
  -- the image of the prefix is a prefix of the image
  have hF : ContinuousOn (fun s => Φ (B.run s)) (Icc 0 1) :=
    hΦ.comp (N60_4Fin.run_cont B).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_clocked hF
  have hM : (B.map Φ).part 0 (κ u) = (B.part 0 u).map Φ := by
    have h1 : (B.map Φ).part (κ 0) (κ u) = Curve.ofFun fun s => Φ (B.run (0 + (u - 0) * s)) :=
      part_of (d := B.map Φ) hu.1 (hκ.cont.mono (Icc_subset_Icc le_rfl hu.2))
        (hκ.mono.mono (Icc_subset_Icc le_rfl hu.2)) fun s hs => hκ.run s (Icc_subset_Icc le_rfl hu.2 hs)
    rw [hκ.zero] at h1
    rw [h1, N60_4Fin.part_map le_rfl hu.1 hu.2 hΦ]
  have hκu : κ u ∈ Icc (0 : ℝ) 1 := hκ.maps hu
  obtain ⟨κ', hκ'0, -, κs, -, hκ'⟩ := N60_4Fin.sub_part (S.join (B.map Φ)) θ 1
  obtain ⟨a, ha, hav⟩ := κs hκu
  set σ := θ + (1 - θ) * a with hσ
  have hθσ : θ ≤ σ := by
    have := mul_nonneg (sub_nonneg.2 hθ.2) ha.1
    linarith
  have hσ1 : σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 hθ.2)
    linarith
  have hAσ : (B.part 0 u).map Φ = (S.join (B.map Φ)).part θ σ := by
    have h1 := hκ' 0 a le_rfl ha.1 ha.2
    rw [hκ'0, hav, j2] at h1
    rw [← hM, h1, show θ + (1 - θ) * 0 = θ by ring]
  have hjoin : S.join ((B.part 0 u).map Φ) = (e.prefixTo t).part 0 σ := by
    have h1 := N60_4Fin.join_adj (S.join (B.map Φ)) hθ.1 hθσ
    rw [j1, ← hAσ] at h1
    rw [h1, hP]
  -- a part of a prefix of the ray is a prefix of the ray
  have hg' := continuousOn_prefix hg t
  obtain ⟨κ₂, hκ₂⟩ := exists_clocked hg'
  obtain ⟨w, hw, hwσ⟩ := hκ₂.surj ⟨hθ.1.trans hθσ, hσ1⟩
  have hpart : (e.prefixTo t).part 0 σ = Curve.ofFun fun s =>
      if 0 + (w - 0) * s ≤ 0 then pt 0 else pt (e.η (t + Real.log (0 + (w - 0) * s))) := by
    have h1 : (e.prefixTo t).part (κ₂ 0) (κ₂ w) = Curve.ofFun fun s =>
        (fun r : ℝ => if r ≤ 0 then pt 0 else pt (e.η (t + Real.log r))) (0 + (w - 0) * s) :=
      part_of (d := e.prefixTo t) hw.1 (hκ₂.cont.mono (Icc_subset_Icc le_rfl hw.2))
        (hκ₂.mono.mono (Icc_subset_Icc le_rfl hw.2)) fun s hs => hκ₂.run s (Icc_subset_Icc le_rfl hw.2 hs)
    rwa [hκ₂.zero, hwσ] at h1
  have hfin : (S.join ((B.part 0 u).map Φ)).finish = Φ (B.part 0 u).finish := by
    have hc : ContinuousOn Φ (B.part 0 u).trace := hΦ.mono hsub
    have h0 : S.finish = ((B.part 0 u).map Φ).start := by
      rw [hS]
      have h1 : ((B.part 0 u).map Φ).start = Φ (B.part 0 u).start := (N7_4Fin.map_facts' hc).1
      rw [h1, N1_1J.part_start]
      rfl
    rw [N31_6.finish_join h0]
    exact (N7_4Fin.map_facts' hc).2.1
  have h0S : pt 0 ∈ S.trace := by
    rw [hSdef, N27_1.PrefixState.trace_prefixTo hg]
    exact ⟨0, mem_insert _ _, rfl⟩
  rcases hw.1.eq_or_lt with hw0 | hw0
  · exfalso
    apply hA
    have h1 : (e.prefixTo t).part 0 σ = Curve.ofFun fun _ => pt 0 := by
      rw [hpart]
      congr 1
      funext s
      rw [if_pos]
      rw [← hw0]; simp
    have h2 : (Curve.ofFun fun _ : ℝ => pt 0).finish = pt 0 := by
      show (Curve.ofRaw _).finish = pt 0
      rw [N4_3Rep.finish_ofRaw]
      exact N1_2.ofFun_spec (f := fun _ : ℝ => pt 0) continuousOn_const 1
    rw [← hfin, hjoin, h1, h2]
    exact h0S
  have hpre : (e.prefixTo t).part 0 σ = e.prefixTo (t + Real.log w) := by
    rw [hpart]
    refine N1_2.ofFun_congr fun s hs => ?_
    have e1 : 0 + (w - 0) * s = w * s := by ring
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [e1, if_neg (not_le.2 (mul_pos hw0 h)), if_neg (not_le.2 h), Real.log_mul hw0.ne' h.ne', add_assoc]
  refine ⟨t + Real.log w, ?_, hjoin.trans hpre⟩
  by_contra hle
  apply hA
  rw [← hfin, hjoin, hpre, N27_1.PrefixState.finish_prefixTo hg, hSdef,
    N27_1.PrefixState.trace_prefixTo hg]
  exact ⟨_, mem_insert_of_mem _ ⟨_, not_lt.1 hle, rfl⟩, rfl⟩

end IGBlueprint.Lib.N79_1Driven
