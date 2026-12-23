import IGBlueprint.Lib.N5_3LiftGenuine

/-! A genuine finite segment only needs continuity and injectivity on that base and the
open half-plane, even when other points of the boundary may map to infinity. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_3LiftLocalBase

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftDivide IGBlueprint.Lib.N5_3LiftGenuine

/-- The divided-difference lift on a half-plane chart has limit zero at each distinct pair
in a genuine real segment. The proof restricts to a slightly wider vertical strip, avoiding
any assumption on the rest of the boundary. -/
theorem genuine_segment_dd_limit {f : ℂ → ℂ} {b : ℂ × ℂ → ℝ}
    (hf : DifferentiableOn ℂ f H) (hb : ContinuousOn b (H ×ˢ H))
    (hb' : ∀ p ∈ H ×ˢ H, ArgOf (b p) (dd f p.1 p.2))
    {l u v r : ℝ} (hlu : l < u) (hvr : v < r)
    (hc : ContinuousOn f (H ∪ (fun t : ℝ => (t : ℂ)) '' Icc l r))
    (hi : InjOn f (H ∪ (fun t : ℝ => (t : ℂ)) '' Icc l r))
    (hreal : ∀ t ∈ Icc u v, (f t).im = 0)
    (hm : StrictMonoOn (fun t : ℝ => (f t).re) (Icc u v))
    {x : ℝ} (hx : x ∈ Ioo u v)
    (hxL : Tendsto b (𝓝[H ×ˢ H] ((x : ℂ),(x : ℂ))) (𝓝 0))
    {s t : ℝ} (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) (hst : s < t) :
    Tendsto b (𝓝[H ×ˢ H] ((s : ℂ),(t : ℂ))) (𝓝 0) := by
  let V := {z : ℂ | l < z.re} ∩ {z : ℂ | z.re < r}
  let D := V ∩ H
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hV : Convex ℝ V := (convex_halfSpace_re_gt l).inter (convex_halfSpace_re_lt r)
  have hDo : IsOpen D := hVo.inter (isOpen_lt continuous_const continuous_im)
  have hD : Convex ℝ D := hV.inter InteractingSLE.convex_H
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hclD : closure D ⊆ H ∪ (fun t : ℝ => (t : ℂ)) '' Icc l r := by
    intro z hz
    have h1 : 0 ≤ z.im := by
      have h := closure_mono (show D ⊆ H from inter_subset_right) hz
      rw [hclH] at h
      exact h
    rcases h1.lt_or_eq with hh | hh
    · exact Or.inl hh
    · have hlo : l ≤ z.re := (isClosed_le continuous_const continuous_re).closure_subset
        ((closure_mono (show D ⊆ {z : ℂ | l ≤ z.re} from fun z hz => (show l < z.re from hz.1.1).le)) hz)
      have hhi : z.re ≤ r := (isClosed_le continuous_re continuous_const).closure_subset
        ((closure_mono (show D ⊆ {z : ℂ | z.re ≤ r} from fun z hz => (show z.re < r from hz.1.2).le)) hz)
      exact Or.inr ⟨z.re,⟨hlo,hhi⟩,Complex.ext (by simp) (by simpa using hh)⟩
  have hbase (w : ℝ) (hw : w ∈ Icc u v) : (w : ℂ) ∈ closure D := by
    have hwV : (w : ℂ) ∈ V := ⟨by simpa using hlu.trans_le hw.1, by simpa using hw.2.trans_lt hvr⟩
    have hwH : (w : ℂ) ∈ closure H := by rw [hclH]; simp
    exact hVo.inter_closure ⟨hwV,hwH⟩
  have hbaseV (w : ℝ) (hw : w ∈ Icc u v) : (w : ℂ) ∈ V :=
    ⟨by simpa using hlu.trans_le hw.1, by simpa using hw.2.trans_lt hvr⟩
  have hsub : D ×ˢ D ⊆ H ×ˢ H := fun _ hp => ⟨hp.1.2,hp.2.2⟩
  have hdd := genuine_real_base_lift_zero hD hDo (hf.mono inter_subset_right) (hc.mono hclD)
    (hi.mono hclD) (hb.mono hsub) (fun p hp => hb' p (hsub hp)) hbase hreal hm hx
    (hxL.mono_left (nhdsWithin_mono _ hsub)) s hs t ht hst
  have hn : (s : ℂ) ≠ (t : ℂ) := fun h => hst.ne (Complex.ofReal_injective h)
  have hfn : f (s : ℂ) ≠ f (t : ℂ) := fun h => hn (hi (hclD (hbase s hs)) (hclD (hbase t ht)) h)
  obtain ⟨A,-,hA⟩ := dd_boundary_limit hD hDo (hf.mono inter_subset_right) (hc.mono hclD)
    (hb.mono hsub) (fun p hp => hb' p (hsub hp)) (hbase s hs) (hbase t ht) hn hfn
  have hp : ((s : ℂ),(t : ℂ)) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hbase s hs,hbase t ht⟩
  have hAz : A = 0 := (extendFrom_eq hp hA).symm.trans hdd
  have hprod : D ×ˢ D = (V ×ˢ V) ∩ (H ×ˢ H) := by
    ext p
    simp only [D,mem_prod,mem_inter_iff]
    tauto
  rw [hAz,hprod,nhdsWithin_inter_of_mem (nhdsWithin_le_nhds ((hVo.prod hVo).mem_nhds ⟨hbaseV s hs,hbaseV t ht⟩))] at hA
  exact hA

end IGBlueprint.Lib.N5_3LiftLocalBase
