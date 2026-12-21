import IGBlueprint.Lib.N28_1BankWindow

/-! A finite adaptive rational partition with separated force at the
internal cuts. Zero collision occupation and gap continuity provide
such cuts in every open interval. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1BankMesh
open N23_1 RadSew N28_1BankState N28_1BankWindow

/-- There is a rational separated cut in every nonempty positive
interval, independently of whether a particular rational cut collides. -/
theorem exists_separated_rat {g : Angle} (hg : Continuous g) (hocc : ∀ t,noCollisionTime g t)
    {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    ∃ r : ℚ, (r:ℝ)∈Ioo a b ∧ g (r:ℝ).toNNReal∈Ioo 0 (2*π) := by
  let E := Ioo a b ∩ (fun t : ℝ=>g t.toNNReal) ⁻¹' Ioo (0:ℝ) (2*π)
  have hE : IsOpen E := isOpen_Ioo.inter (isOpen_Ioo.preimage (hg.comp continuous_real_toNNReal))
  have hb : 0≤b := ha.trans hab.le
  have he : E.Nonempty := by
    by_contra hn
    have hsub : Ioo a b⊆Icc (0:ℝ) (b.toNNReal:ℝ) := by rw [Real.coe_toNNReal _ hb];exact fun t ht=>⟨ha.trans ht.1.le,ht.2.le⟩
    have hpos : 0<(volume.restrict (Icc (0:ℝ) (b.toNNReal:ℝ))) (Ioo a b) := by
      rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.2 hsub]
      exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 hab)
    have hz : (volume.restrict (Icc (0:ℝ) (b.toNNReal:ℝ))) (Ioo a b)=0 :=
      measure_eq_zero_iff_ae_notMem.2 ((hocc b.toNNReal).1.mono fun t ht hin=>hn ⟨t,hin,ht⟩)
    exact hpos.ne' hz
  obtain ⟨v,⟨q,rfl⟩,hq⟩ := Rat.denseRange_cast.exists_mem_open hE he
  exact ⟨q,hq.1,hq.2⟩

/-- Local propagation of a property across all positive separated
rational cuts follows from one positive uniform step size, with zero
as the initial cut even if its gap is closed. -/
theorem propagate {g : Angle} (hg : Continuous g) (hocc : ∀ t,noCollisionTime g t)
    {P : ℝ≥0→Prop} (h0 : P 0) {δ T : ℝ} (hδ : 0<δ)
    (hstep : ∀ u v : ℚ, 0≤u→(u:ℝ)<v→(v:ℝ)≤T→(v:ℝ)-(u:ℝ)≤2*δ→
      g (v:ℝ).toNNReal∈Ioo 0 (2*π)→P (u:ℝ).toNNReal→P (v:ℝ).toNNReal) :
    ∀ r : ℚ,0<r→(r:ℝ)≤T → g (r:ℝ).toNNReal∈Ioo 0 (2*π)→P (r:ℝ).toNNReal := by
  have hmain (n : ℕ) : ∀ r : ℚ,0<r→(r:ℝ)≤T→(r:ℝ)≤n*δ→
      g (r:ℝ).toNNReal∈Ioo 0 (2*π)→P (r:ℝ).toNNReal := by
    induction n with
    | zero =>
      intro r hr hT hbound
      have hr' : (0:ℝ)<r := by exact_mod_cast hr
      norm_num at hbound
      exact (not_lt_of_ge hbound hr').elim
    | succ n ih =>
      intro r hr hT hbound hg'
      have hr' : (0:ℝ)<r := by exact_mod_cast hr
      by_cases hsmall : (r:ℝ)≤2*δ
      · exact hstep 0 r le_rfl (by simpa using hr') hT (by simpa using hsmall) hg' (by simpa using h0)
      have hn : 0<n := by
        by_contra! hn
        have he : n=0 := by omega
        subst n
        norm_num at hbound
        linarith
      have hn' : 0<(n:ℝ)*δ := mul_pos (by exact_mod_cast hn) hδ
      by_cases hprev : (r:ℝ)≤n*δ
      · exact ih r hr hT hprev hg'
      have hwin : max 0 ((r:ℝ)-2*δ)<(n:ℝ)*δ := by
        rw [max_lt_iff]
        constructor
        · exact hn'
        · push_cast at hbound
          linarith
      obtain ⟨q,hq,hqgap⟩ := exists_separated_rat hg hocc (le_max_left 0 ((r:ℝ)-2*δ)) hwin
      have hq0 : (0:ℝ)<q := (le_max_left _ _).trans_lt hq.1
      have hqr : (q:ℝ)<r := hq.2.trans (lt_of_not_ge hprev)
      have hqδ : (r:ℝ)-(q:ℝ)≤2*δ := by linarith [(le_max_right 0 ((r:ℝ)-2*δ)).trans_lt hq.1]
      exact hstep q r (by exact_mod_cast hq0.le) hqr hT hqδ hg'
        (ih q (by exact_mod_cast hq0) (hqr.le.trans hT) hq.2.le hqgap)
  intro r hr hT hg'
  obtain ⟨n,hn⟩ := exists_nat_gt ((r:ℝ)/δ)
  exact hmain n r hr hT ((div_lt_iff₀ hδ).1 hn).le hg'

/-- On any simple compact horizon, the original bank is retained at
every positive separated rational cut. All step geometry is read from
the same actual local windows. -/
theorem bank_at_rational {W g : Angle} (hW : Continuous W) (hg : Continuous g)
    (hgen : ∀ t,diskGenerated W t) (hocc : ∀ t,noCollisionTime g t)
    (hgap : ∀ t,g t∈Icc (0:ℝ) (2*π)) (hg0 : g 0=0)
    (hwin : LocalWindowFull W g) {T : ℝ≥0} (hSimple : InjOn (radialTip W) (Icc 0 T)) :
    ∀ r : ℚ,0<r→(r:ℝ)≤(T:ℝ) → g (r:ℝ).toNNReal∈Ioo 0 (2*π)→BankState W g (r:ℝ).toNNReal := by
  have hWu := isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (0:ℝ≥0) (T+1)) hW.continuousOn
  have hFu := isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (0:ℝ≥0) (T+1)) (hW.add hg).continuousOn
  obtain ⟨δ,hδ,hδW⟩ := Metric.uniformContinuousOn_iff.1 hWu (1/100) (by norm_num)
  obtain ⟨δ',hδ',hδF⟩ := Metric.uniformContinuousOn_iff.1 hFu (π/2) (by positivity)
  let C := max 1 |Real.cot (1/8)|
  have hC : 0<C := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left ..)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (2/δ) (2/δ')) (max 10000 (8*C)))
  have hnδ : 2/δ<(n:ℝ) := (le_max_left ..).trans_lt ((le_max_left ..).trans_lt hn)
  have hnδ' : 2/δ'<(n:ℝ) := (le_max_right ..).trans_lt ((le_max_left ..).trans_lt hn)
  have hnbig : (10000:ℝ)<n := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt hn)
  have hnC : 8*C<(n:ℝ) := (le_max_right ..).trans_lt ((le_max_right ..).trans_lt hn)
  have hnR : (0:ℝ)<n := by linarith
  let d : ℝ := 1/n
  let cap : ℝ := 2/n
  have hd : 0<d := by dsimp [d];positivity
  have hcap : 0<cap := by dsimp [cap];positivity
  have hcapδ : cap<δ := (div_lt_iff₀ hnR).2 (by have h := (div_lt_iff₀ hδ).1 hnδ; nlinarith)
  have hcapδ' : cap<δ' := (div_lt_iff₀ hnR).2 (by have h := (div_lt_iff₀ hδ').1 hnδ'; nlinarith)
  have hcap1 : cap<1 := (div_lt_iff₀ hnR).2 (by linarith)
  have hdsmall : d≤(1/100:ℝ)^2 := (div_le_iff₀ hnR).2 (by norm_num;linarith)
  have hTc : Real.cot (1/8)*cap≤1/4 := by
    dsimp [cap]
    rw [←mul_div_assoc,div_le_iff₀ hnR]
    have hh : Real.cot (1/8)≤C := (le_abs_self _).trans (le_max_right ..)
    linarith
  apply propagate hg hocc (P:=BankState W g) (δ:=d/2) (T:=(T:ℝ)) (bank_zero (hgen 0) hg0) (by positivity)
  intro u v hu huv hvT hstep hvG hbank
  let s := (u:ℝ).toNNReal
  let t := ((v:ℝ)-(u:ℝ)).toNNReal
  have hu' : (0:ℝ)≤u := by exact_mod_cast hu
  have hv' : (0:ℝ)≤v := hu'.trans huv.le
  have hs : (s:ℝ)=u := Real.coe_toNNReal _ hu'
  have ht : (t:ℝ)=(v:ℝ)-(u:ℝ) := Real.coe_toNNReal _ (sub_nonneg.2 huv.le)
  have hv : s+t=(v:ℝ).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add,hs,ht,Real.coe_toNNReal _ hv'];ring
  have hsT : s≤T := NNReal.coe_le_coe.1 (by rw [hs];exact huv.le.trans hvT)
  have hstT : s+t≤T := by rw [hv];exact NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ hv'];exact hvT)
  have htpos : 0<t := NNReal.coe_pos.1 (by rw [ht];exact sub_pos.2 huv)
  have htd : (t:ℝ)≤d := by rw [ht];linarith
  have htc : (t:ℝ)<cap := htd.trans_lt (by dsimp [cap,d];gcongr <;> norm_num)
  have hI (r : ℝ≥0) (hr : (r:ℝ)≤cap) : s+r∈Icc (0:ℝ≥0) (T+1) :=
    ⟨zero_le _,add_le_add hsT (NNReal.coe_le_coe.1 (hr.trans hcap1.le))⟩
  have hIs : s∈Icc (0:ℝ≥0) (T+1) := ⟨zero_le _,hsT.trans (le_add_right le_rfl)⟩
  have hosc (r : ℝ≥0) (hr : (r:ℝ)≤cap) : |W (s+r)-W s|≤1/100 := by
    have hdist : dist (s+r) s<δ := by
      rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
      exact hr.trans_lt hcapδ
    simpa only [Real.dist_eq] using (hδW (s+r) (hI r hr) s hIs hdist).le
  have hmotion : |W (s+t)+g (s+t)-(W s+g s)|<π/2 := by
    have hdist : dist (s+t) s<δ' := by
      rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
      exact htc.trans hcapδ'
    exact hδF (s+t) (hI t htc.le) s hIs hdist
  obtain ⟨pole,y,hy,hpole,hgeom,hread,hc⟩ := hwin u hu cap hcap hcap1 hTc
    (fun r hr=>(hosc r.toNNReal (by rw [Real.coe_toNNReal _ hr.1];exact hr.2)).trans (by norm_num))
  have hEndgap : g (s+t)∈Ioo (0:ℝ) (2*π) := by rw [hv];exact hvG
  have hNext := bank_step_of_small_window hbank hW (fun r _=>hgen r)
    (hSimple.mono (Icc_subset_Icc_right hstT)) htpos htc hgeom hread hc hy
    (k:=0) (by simpa using hpole) (hgap s) hEndgap (htd.trans hdsmall)
    (fun r hr=>hosc r ((NNReal.coe_le_coe.2 hr).trans htc.le)) hmotion
  rwa [hv] at hNext

end IGBlueprint.Lib.N28_1BankMesh

#print axioms IGBlueprint.Lib.N28_1BankMesh.exists_separated_rat
#print axioms IGBlueprint.Lib.N28_1BankMesh.propagate
#print axioms IGBlueprint.Lib.N28_1BankMesh.bank_at_rational
