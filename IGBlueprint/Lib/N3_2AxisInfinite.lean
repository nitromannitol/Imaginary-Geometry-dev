import IGBlueprint.Lib.N3_2AxisClockGap
import IGBlueprint.Lib.N3_2RetargetHorizon

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Zhan.Retarget

/-- A finite new horizon would give positive original gaps all the way
to a finite original endpoint. This contradicts either definition of
the separation time, or the original continuation threshold. -/
theorem axis_horizon_top_of_global_extension {k ρ d : ℝ} (hd : 0<d)
    {w b : ℝ≥0  →  ℝ} {v : Fin 2  →  ℝ≥0  →  ℝ} {vL : Fin 0  →  ℝ≥0  →  ℝ} {ζ : ℝ≥0∞}
    (hp : IsSLEPathUpTo k (Fin.elim0 : Fin 0  →  ℝ) (![0,d] : Fin 2  →  ℝ)
      (Fin.elim0 : Fin 0  →  ℝ) (![ρ,k-6-ρ] : Fin 2  →  ℝ) w vL v b ζ)
    (hζ : 0<ζ)
    (hterminal : ∀ A : ℝ≥0,0<A  →  (A:ℝ≥0∞)=ζ  →
      ∃ a : ℝ,∃ r : Fin 2  →  ℝ,Tendsto w (𝓝[<] A) (𝓝 a) ∧
        (∀ i,Tendsto (v i) (𝓝[<] A) (𝓝 (r i))) ∧
        (r 0=a ∨ r 1=a))
    {w' l' r' : ℝ≥0  →  ℝ} (hw' : Continuous w') (hl' : Continuous l') (hr' : Continuous r')
    (h0 : l' 0<w' 0) (hpos : ∀ t : ℝ≥0,0<t  →  l' t<w' t ∧ w' t<r' t)
    (hag : ∀ u : ℝ≥0,(u:ℝ≥0∞)<newHorizon d w (v 1) (sepTime w (v 1) ζ)  →
      newW (j:=1) (m:=0) (![0,d] : Fin 2  →  ℝ) w v u=w' u ∧
      newVL (j:=1) (m:=0) (![0,d] : Fin 2  →  ℝ) w vL v 0 u=l' u ∧
      newVR (j:=1) (m:=0) (![0,d] : Fin 2  →  ℝ) w v 0 u=r' u) :
    newHorizon d w (v 1) (sepTime w (v 1) ζ)=⊤ := by
  let T := sepTime w (v 1) ζ
  have hT0 : 0<T := by
    have h := lt_sepTime_of_forall ((hp.continuousOn_vR 1).sub hp.continuousOn_w) (r:=0)
      (by simpa using hζ) (fun s hs=>by
        have he : s=0 := le_antisymm hs (zero_le)
        rw [he,hp.w_zero,hp.vR_zero 1]
        simpa using hd)
    simpa [T] using h
  have hTζ : T≤ζ := sepTime_le _ _ _
  have hD : LP.IsDistinctForceWord (Fin.elim0 : Fin 0  →  ℝ) (![0,d] : Fin 2  →  ℝ) := by
    refine ⟨⟨fun i=>i.elim0,fun i=>i.elim0,?_,?_⟩,fun i=>i.elim0,?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hd.le]
    · intro i; fin_cases i <;> simp [hd.le]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hd]
  have hdata := retargetData_of_isSLEPathUpTo (j:=1) (m:=0) (hp.mono hTζ) hD le_rfl
    (fun t ht=>lt_of_lt_sepTime ht)
  have hsep : SepUpTo w (v 1) T := hdata.sep
  let U := newHorizon d w (v 1) T
  by_contra hfin
  have hU : U≠⊤ := hfin
  let S := U.toNNReal
  have hS : (S:ℝ≥0∞)=U := ENNReal.coe_toNNReal hU
  obtain ⟨m,M,hm,hM,hbounds⟩ := axis_compact_old_target (S:=S) hw' hl' h0 (fun t ht=>(hpos t ht).1)
  let u := fun t : ℝ≥0 => (clk (rate d w (v 1)) t).toNNReal
  have hu (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) : (u t:ℝ≥0∞)<U := by
    rw [show (u t:ℝ≥0∞)=ENNReal.ofReal (clk (rate d w (v 1)) t) by
      dsimp [u]
      rw [←ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ ((hsep.isSep_of_lt ht).isRate hd |>.clk_nonneg ⟨t.2,le_rfl⟩)]]
    exact clk_lt_newHorizon hsep hd ht
  have huS (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) : u t≤S :=
    ENNReal.coe_le_coe.1 ((hu t ht).le.trans_eq hS.symm)
  have he (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) := axis_clock_gaps (vL:=vL) hd hsep ht
  have hH (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) :
      w' (u t)-l' (u t)=alpha d w (v 1) t/(v 1 t-w t) := by
    obtain ⟨hW,hL,hR⟩ := hag _ (hu t ht)
    simpa only [u,hW,hL] using (he t ht).1
  have hbd (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) :
      m≤alpha d w (v 1) t/gap w (v 1) t ∧ alpha d w (v 1) t/gap w (v 1) t≤M := by
    have hh := hbounds (u t) ⟨zero_le,huS t ht⟩
    rw [hH t ht] at hh
    simpa [gap] using hh
  obtain ⟨hTfin,a,A,ha,hgap⟩ := original_gap_compact_of_finite_retarget hd hm hM hT0 hsep hbd hU
  let Q := T.toNNReal
  have hQ : (Q:ℝ≥0∞)=T := ENNReal.coe_toNNReal hTfin
  have hQ0 : 0<Q := by
    have h : (0:ℝ≥0∞)<(Q:ℝ≥0∞) := hQ.symm ▸ hT0
    exact_mod_cast h
  have hgap' (t : ℝ≥0) (ht : t<Q) : a≤v 1 t-w t := by
    have ht' : (t:ℝ≥0∞)<T := by rw [←hQ]; exact_mod_cast ht
    simpa [gap] using (hgap t ht').1
  have hTζeq : T=ζ := by
    by_contra hne
    have hQζ : (Q:ℝ≥0∞)<ζ := hQ.trans_lt (lt_of_le_of_ne hTζ hne)
    have hcont := ((hp.continuousOn_vR 1).sub hp.continuousOn_w).continuousAt
      ((Coupling.isOpen_setOf_coe_lt ζ).mem_nhds hQζ)
    have hlim : Tendsto (fun t=>v 1 t-w t) (𝓝[<] Q) (𝓝 (v 1 Q-w Q)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    letI : NeBot (𝓝[<] Q) := nhdsLT_neBot_of_exists_lt ⟨0,hQ0⟩
    have hQgap := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht=>hgap' t ht)
    have hQlt := lt_sepTime_of_forall ((hp.continuousOn_vR 1).sub hp.continuousOn_w) hQζ
      (fun t ht=>by
        rcases ht.lt_or_eq with hlt|rfl
        · exact sub_pos.mp (ha.trans_le (hgap' t hlt))
        · exact sub_pos.mp (ha.trans_le hQgap))
    exact (not_lt_of_ge hQ.ge) hQlt
  -- The retained gap K stays uniformly positive in the compact terminal
  -- interval of the new clock, because that interval begins at u(Q/2)>0.
  let q : ℝ≥0 := Q/2
  have hq0 : 0<q := by dsimp [q]; positivity
  have hqQ : q<Q := by dsimp [q]; exact div_lt_self hQ0 (by norm_num)
  have hqT : (q:ℝ≥0∞)<T := by rw [←hQ]; exact_mod_cast hqQ
  have hrq := (hsep.isSep_of_lt hqT).isRate hd
  have hUq : 0<u q := by
    have hc := hrq.clk_lt (a:=0) (b:=q) ⟨le_rfl,q.2⟩ ⟨q.2,le_rfl⟩ hq0
    rw [clk_zero] at hc
    exact Real.toNNReal_pos.2 hc
  have hmono (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) (hqt : q≤t) : u q≤u t := by
    have hr := (hsep.isSep_of_lt ht).isRate hd
    rcases hqt.lt_or_eq with hlt|rfl
    · exact Real.toNNReal_mono (hr.clk_lt ⟨q.2,by exact_mod_cast hqt⟩ ⟨t.2,le_rfl⟩ (by exact_mod_cast hlt)).le
    · rfl
  have hnon : (Icc (u q) S).Nonempty := ⟨u q,le_rfl,huS q hqT⟩
  obtain ⟨j,hj,hmin⟩ := isCompact_Icc.exists_isMinOn hnon (hr'.sub hw').continuousOn
  obtain ⟨j',hj',hmax⟩ := isCompact_Icc.exists_isMaxOn hnon (hr'.sub hw').continuousOn
  let n := r' j-w' j
  let N := r' j'-w' j'
  have hn : 0<n := sub_pos.mpr (hpos j (hUq.trans_le hj.1)).2
  have hN : 0<N := sub_pos.mpr (hpos j' (hUq.trans_le hj'.1)).2
  have hfirst (t : ℝ≥0) (ht : t<Q) (hqt : q≤t) : a*n/(M+N)≤v 0 t-w t := by
    have ht' : (t:ℝ≥0∞)<T := by rw [←hQ]; exact_mod_cast ht
    have hD' : v 0 t<v 1 t := hdata.ltR 0 t ht'
    have hK : r' (u t)-w' (u t)=(w' (u t)-l' (u t))*(v 0 t-w t)/(v 1 t-v 0 t) := by
      obtain ⟨hW,hL,hR⟩ := hag _ (hu t ht')
      simpa only [u,hW,hL,hR] using (he t ht').2 hD'
    obtain ⟨hlo,hhi⟩ := hbounds (u t) ⟨zero_le,huS t ht'⟩
    have hklo := hmin ⟨hmono t ht' hqt,huS t ht'⟩
    have hkhi := hmax ⟨hmono t ht' hqt,huS t ht'⟩
    exact (original_axis_gaps_lower (sub_nonneg.mpr (hp.w_le_vR (ht'.trans_le hTζ) 0))
      (sub_pos.mpr hD') hm hn hlo hhi hklo hkhi (by linarith [hgap' t ht]) hK).1
  obtain ⟨a₀,r₀,hw,hv,hcol⟩ := hterminal Q hQ0 (hQ.trans hTζeq)
  letI : NeBot (𝓝[<] Q) := nhdsLT_neBot_of_exists_lt ⟨0,hQ0⟩
  have h1 := ge_of_tendsto ((hv 1).sub hw) (eventually_nhdsWithin_of_forall fun t ht=>hgap' t ht)
  have hqev : ∀ᶠ t : ℝ≥0 in 𝓝[<] Q,q≤t :=
    (le_mem_nhds hqQ).mono_of_le nhdsWithin_le_nhds
  have h2 := ge_of_tendsto ((hv 0).sub hw) (by filter_upwards [self_mem_nhdsWithin (a:=Q) (s:=Iio Q),hqev] with t ht hqt; exact hfirst t ht hqt)
  have hp' : 0<a*n/(M+N) := by positivity
  rcases hcol with h|h <;> linarith

end IGBlueprint.Lib.N3_2
