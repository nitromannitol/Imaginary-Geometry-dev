import IGBlueprint.Lib.N21_3ForcePatch
import IGBlueprint.Lib.N21_3InteriorDerivative
import IGBlueprint.Lib.N21_3CenterReal
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

private theorem constant_on_open_of_rat {f : ℝ → ℝ} (hf : Continuous f) {U : Set ℝ}
    (hU : IsOpen U) (h : ∀ q r : ℚ, (q:ℝ) ∈ U → (r:ℝ) ∈ U → f q=f r)
    {a b : ℝ} (ha : a∈U) (hb : b∈U) : f a=f b := by
  obtain ⟨q,_,_,hq⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  obtain ⟨r,_,_,hr⟩ := Real.exists_seq_rat_strictAnti_tendsto b
  have hqa := hf.continuousAt.tendsto.comp hq
  have hrb := hf.continuousAt.tendsto.comp hr
  apply tendsto_nhds_unique_of_eventuallyEq hqa hrb
  filter_upwards [hq.eventually (hU.mem_nhds ha),hr.eventually (hU.mem_nhds hb)] with n hn hm
  exact h (q n) (r n) hn hm

theorem relative_force_integral_of_endpoint {p : Seed} (hp : p.good) {e : PlaneRay} (base : ℝ)
    (hX : Continuous fun u : ℝ=>e.X (base+u))
    (hV : Continuous fun u : ℝ=>e.V (base+u))
    (hgap : ∀ u : ℝ,e.X (base+u)∈Icc 0 (2*π))
    {T : ℝ≥0} (hn : noCollisionTime (fun t=>e.X (base+t)) T)
    (hder : ∀ u∈Ioo 0 (T:ℝ),e.X (base+u)∈Ioo 0 (2*π)→
      HasDerivAt (fun v : ℝ=>e.V (base+v)) (Real.cot (e.X (base+u)/2)) u)
    {L : ℝ→ℝ} (hL : ∀ u≥0,L u-L 0=centerValue e p (base+u)-centerValue e p base)
    (hend : ∀ (q r : ℚ) (ζ : ℝ), ζ=1 ∨ ζ= -1 →
      let s := clipTime T q
      let t := clipTime T r
      s≤t →
      (∀ u∈Icc (s:ℝ) (t:ℝ),1-Real.cos (e.X (base+u))≤1 ∧ Real.sin (e.X (base+u))=ζ*|Real.sin (e.X (base+u))|) →
      Real.arccos (Real.cos (e.X (base+t)))-Real.arccos (Real.cos (e.X (base+s)))+ζ/cc p*(L t-L s)=
        ζ*((cc p+uu p)/cc p*(∫ u in (s:ℝ)..t,Real.cot (e.X (base+u)/2))+p.b/cc p*((t:ℝ)-s))) :
    ∀ t∈Icc (0:ℝ) (T:ℝ),e.V (base+t)-e.V base=∫ u in (0:ℝ)..t,Real.cot (e.X (base+u)/2) := by
  let g (u : ℝ) := Real.cot (e.X (base+u)/2)
  have hI : IntervalIntegrable g volume 0 T := by
    have hh := N21_1Pair.intervalIntegrable_cot_gap (X:=fun v=>e.X (base+v))
      (hX.comp NNReal.continuous_coe) hn
    refine hh.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    have h0 : 0≤u := by
      have hEq : uIoc (0:ℝ) (T:ℝ)=Ioc 0 (T:ℝ) := uIoc_of_le T.2
      rw [hEq] at hu
      exact hu.1.le
    simp [g,Real.coe_toNNReal _ h0]
  let H (u : ℝ) := e.V (base+u)-(∫ v in (0:ℝ)..u,g v)
  have hIc : ContinuousOn H (Icc 0 (T:ℝ)) := by
    have heq : uIcc (0:ℝ) (T:ℝ)=Icc 0 (T:ℝ) := uIcc_of_le T.2
    exact hV.continuousOn.sub (heq ▸ intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)
  let f (u : ℝ) := H (clipTime T u)
  have hf : Continuous f := hIc.comp_continuous ((NNReal.continuous_coe).comp (continuous_clipTime T)) (clipTime_mem T)
  have hseg {s t : ℝ} (hs : s∈Icc 0 (T:ℝ)) (ht : t∈Icc 0 (T:ℝ)) (hst : s≤t) :
      (∫ v in (0:ℝ)..t,g v)=(∫ v in (0:ℝ)..s,g v)+∫ v in s..t,g v := by
    have heq : uIcc (0:ℝ) (T:ℝ)=Icc 0 (T:ℝ) := uIcc_of_le T.2
    have hi (a b : ℝ) (ha : a∈Icc 0 (T:ℝ)) (hb : b∈Icc 0 (T:ℝ)) (hab : a≤b) : IntervalIntegrable g volume a b := by
      apply hI.mono_set
      rw [heq,uIcc_of_le hab]
      exact Icc_subset_Icc ha.1 hb.2
    exact (intervalIntegral.integral_add_adjacent_intervals (hi 0 s ⟨le_rfl,T.2⟩ hs hs.1) (hi s t hs ht hst)).symm
  have hintegral {s t : ℝ} (hs : s∈Icc 0 (T:ℝ)) (ht : t∈Icc 0 (T:ℝ)) (hst : s≤t)
      (hh : ∀ u∈Icc s t,e.X (base+u)∈Ioo 0 (2*π)) : H s=H t := by
    have heq : uIcc (0:ℝ) (T:ℝ)=Icc 0 (T:ℝ) := uIcc_of_le T.2
    have hi : IntervalIntegrable g volume s t := by
      apply hI.mono_set
      rw [heq,uIcc_of_le hst]
      exact Icc_subset_Icc hs.1 ht.2
    have heq' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hV.continuousOn
      (fun u hu=>hder u ⟨hs.1.trans_lt hu.1,hu.2.trans_le ht.2⟩ (hh u (Ioo_subset_Icc_self hu))) hi
    unfold H
    linarith only [heq',hseg hs ht hst]
  have hcenter (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      L t-L s=cc p*(e.U (base+t)-e.U (base+s))+uu p*(e.V (base+t)-e.V (base+s))+p.b*(t-s) := by
    have h1 := hL s hs
    have h2 := hL t ht
    simp only [centerValue_explicit] at h1 h2
    linarith
  have hendpoint (q r : ℚ) (hst : clipTime T q≤clipTime T r)
      (hbranch : (∀ u∈Icc ((clipTime T q):ℝ) ((clipTime T r):ℝ),e.X (base+u)≤π/2) ∨
        (∀ u∈Icc ((clipTime T q):ℝ) ((clipTime T r):ℝ),3*π/2≤e.X (base+u))) : f q=f r := by
    let s := clipTime T q
    let t := clipTime T r
    have hs := clipTime_mem T q
    have ht := clipTime_mem T r
    have hc : 0<cc p := cc_pos p hp.1
    have hd : 0<cc p+uu p := dd_pos p hp
    have hEq : e.X (base+t)-e.X (base+s)+(L t-L s)/cc p =
        (cc p+uu p)/cc p*(∫ u in (s:ℝ)..t,g u)+p.b/cc p*((t:ℝ)-s) := by
      rcases hbranch with hlo|hhi
      · have h := hend q r 1 (Or.inl rfl) hst (by
          intro u hu
          have hx := hlo u hu
          have h0 := (hgap u).1
          have hcos := Real.cos_nonneg_of_mem_Icc (x:=e.X (base+u)) ⟨by linarith [Real.pi_pos],hx⟩
          have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
          exact ⟨by linarith,by simp [abs_of_nonneg hsin]⟩)
        have hcos (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) := Real.arccos_cos (hgap u).1 (show e.X (base+u)≤π by linarith [hlo u hu,Real.pi_pos])
        dsimp [s,t] at *
        rw [hcos _ ⟨le_rfl,NNReal.coe_le_coe.2 hst⟩,hcos _ ⟨NNReal.coe_le_coe.2 hst,le_rfl⟩] at h
        simpa [g,div_eq_mul_inv,mul_comm] using h
      · have h := hend q r (-1) (Or.inr rfl) hst (by
          intro u hu
          have hx := hhi u hu
          have h2 := (hgap u).2
          have hcos := Real.cos_nonneg_of_mem_Icc (x:=2*π-e.X (base+u)) ⟨by linarith [Real.pi_pos],by linarith⟩
          have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x:=2*π-e.X (base+u)) (by linarith) (by linarith [Real.pi_pos])
          rw [Real.cos_two_pi_sub] at hcos
          rw [Real.sin_two_pi_sub] at hsin
          exact ⟨by linarith,by rw [abs_of_nonpos (by linarith : Real.sin (e.X (base+u))≤0)];ring⟩)
        have hcos (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : Real.arccos (Real.cos (e.X (base+u)))=2*π-e.X (base+u) := by
          rw [← Real.cos_two_pi_sub,Real.arccos_cos (by linarith [(hgap u).2]) (by linarith [hhi u hu,Real.pi_pos])]
        dsimp [s,t] at *
        rw [hcos _ ⟨le_rfl,NNReal.coe_le_coe.2 hst⟩,hcos _ ⟨NNReal.coe_le_coe.2 hst,le_rfl⟩] at h
        simp only [neg_mul,one_mul,neg_div] at h
        dsimp [g]
        linarith only [h,show (L (clipTime T r)-L (clipTime T q))/cc p=1/cc p*(L (clipTime T r)-L (clipTime T q)) by ring]
    have h := hcenter s t hs.1 ht.1
    have hrel (u : ℝ) : e.V (base+u)=e.U (base+u)+e.X (base+u) := rfl
    have hforce : e.V (base+t)-e.V (base+s)=∫ u in (s:ℝ)..t,g u := by
      field_simp [hc.ne'] at hEq
      rw [h,hrel t,hrel s] at hEq
      have hmul : (cc p+uu p)*(e.V (base+t)-e.V (base+s)-(∫ u in (s:ℝ)..t,g u))=0 := by
        rw [hrel t,hrel s]
        nlinarith only [hEq]
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hd.ne')
    change H s=H t
    unfold H
    linarith only [hforce,hseg hs ht (NNReal.coe_le_coe.2 hst)]
  have hlocal : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    let z : ℝ := clipTime T a
    have hz := clipTime_mem T a
    rcases lt_or_ge 0 (e.X (base+z)) with hlo|hlo
    · rcases lt_or_ge (e.X (base+z)) (2*π) with hhi|hhi
      · have hN := hX.continuousAt (x:=z) (Ioo_mem_nhds hlo hhi)
        obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hN
        have hclip := (NNReal.continuous_coe.comp (continuous_clipTime T)).continuousAt (x:=a)
        filter_upwards [hclip (Metric.ball_mem_nhds z hδ)] with b hb
        have hseg' (u v : ℝ) (hu : u∈Metric.ball z δ) (hv : v∈Metric.ball z δ)
            (w : ℝ) (hw : w∈Icc u v) : e.X (base+w)∈Ioo 0 (2*π) := by
          apply hball
          exact (convex_ball z δ).ordConnected.out hu hv hw
        rcases le_total ((clipTime T b):ℝ) z with hbz|hzb
        · exact hintegral (clipTime_mem T b) hz hbz (hseg' _ _ hb (Metric.mem_ball_self hδ))
        · exact (hintegral hz (clipTime_mem T b) hzb (hseg' _ _ (Metric.mem_ball_self hδ) hb)).symm
      · have hN := hX.continuousAt (x:=z) (Ioi_mem_nhds (show 3*π/2<e.X (base+z) by linarith [Real.pi_pos]))
        obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hN
        let U := (fun u : ℝ=>((clipTime T u):ℝ)) ⁻¹' Metric.ball z δ
        have hU : IsOpen U := Metric.isOpen_ball.preimage (NNReal.continuous_coe.comp (continuous_clipTime T))
        have ha : a∈U := Metric.mem_ball_self hδ
        filter_upwards [hU.mem_nhds ha] with b hb
        apply constant_on_open_of_rat hf hU _ hb ha
        intro q r hq hr
        have hh (q r : ℚ) (hq : (q:ℝ)∈U) (hr : (r:ℝ)∈U) (hst : clipTime T q≤clipTime T r) : f q=f r :=
          hendpoint q r hst (Or.inr fun u hu=>(hball ((convex_ball z δ).ordConnected.out hq hr hu)).le)
        exact (le_total (clipTime T q) (clipTime T r)).elim (hh q r hq hr) (fun h=>(hh r q hr hq h).symm)
    · have hN := hX.continuousAt (x:=z) (Iio_mem_nhds (show e.X (base+z)<π/2 by linarith [Real.pi_pos]))
      obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hN
      let U := (fun u : ℝ=>((clipTime T u):ℝ)) ⁻¹' Metric.ball z δ
      have hU : IsOpen U := Metric.isOpen_ball.preimage (NNReal.continuous_coe.comp (continuous_clipTime T))
      have ha : a∈U := Metric.mem_ball_self hδ
      filter_upwards [hU.mem_nhds ha] with b hb
      apply constant_on_open_of_rat hf hU _ hb ha
      intro q r hq hr
      have hh (q r : ℚ) (hq : (q:ℝ)∈U) (hr : (r:ℝ)∈U) (hst : clipTime T q≤clipTime T r) : f q=f r :=
        hendpoint q r hst (Or.inl fun u hu=>(hball ((convex_ball z δ).ordConnected.out hq hr hu)).le)
      exact (le_total (clipTime T q) (clipTime T r)).elim (hh q r hq hr) (fun h=>(hh r q hr hq h).symm)
  intro t ht
  have h := hlocal.apply_eq_of_preconnectedSpace t 0
  unfold f at h
  rw [clipTime_eq ht,clipTime_eq (T:=T) (u:=0) ⟨le_rfl,T.2⟩] at h
  simpa [H,g,sub_eq_iff_eq_add,eq_sub_iff_add_eq] using (show e.V (base+t)-e.V base=∫ u in (0:ℝ)..t,g u by
    simp [H] at h
    linarith)

end IGBlueprint.Lib.N22_1
