import IGBlueprint.Lib.N21_3InteriorDerivative
import IGBlueprint.CompactExits

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 GapPath

theorem continuousOn_cut_of_coherent {e : PlaneRay} (hU : Continuous e.U)
    {T : ℝ} (hX : ∀ t≤T,e.X t∈Icc 0 fullTurn) (hco : e.coherentTo T) : ContinuousOn e.cut (Iic T) := by
  have hcut (s : ℝ) (hs : s≤T) : e.cut s∈Icc 0 fullTurn := by
    unfold PlaneRay.cut
    exact ⟨by linarith [(hX s hs).2],by linarith [(hX s hs).1]⟩
  intro t ht
  have htT : t≤T := ht
  have hup (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝[Iic T] t,e.cut s<e.cut t+η := by
    by_cases ht : e.cut t=fullTurn
    · exact (self_mem_nhdsWithin : Iic T ∈ 𝓝[Iic T] t).mono fun s hs=>by linarith [(hcut s hs).2]
    have hlt : e.cut t<min (e.cut t+η) fullTurn := lt_min (by linarith) (lt_of_le_of_ne (hcut t htT).2 ht)
    obtain ⟨x,hx1,hx2⟩ := exists_between hlt
    have hx : x∈Ioo 0 fullTurn := ⟨(hcut t htT).1.trans_lt hx1,hx2.trans_le (min_le_right _ _)⟩
    let ε := min (x-e.cut t) (e.cut t+η-x)
    have hε : 0<ε := lt_min (sub_pos.2 hx1) (sub_pos.2 (hx2.trans_le (min_le_left _ _)))
    obtain ⟨δ,hδ,g,hnear,hpath⟩ := exists_local_old_path hU t x hx hε
    have hwin : Ioo (t-δ) (t+δ)∈𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hwin, self_mem_nhdsWithin] with s hs hsT
    have ht' : t∈Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
    have hs' : s∈Icc (t-δ) (t+δ) := ⟨hs.1.le,hs.2.le⟩
    have hnear' (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : e.cut t<g u+e.U u ∧ g u+e.U u<e.cut t+η := by
      have hh := abs_lt.1 (hnear u hu)
      have h1 : ε≤x-e.cut t := min_le_left _ _
      have h2 : ε≤e.cut t+η-x := min_le_right _ _
      constructor <;> linarith [hh.1,hh.2]
    have hold (a b : ℝ) (ha : a∈Icc (t-δ) (t+δ)) (hb : b∈Icc (t-δ) (t+δ)) :
        e.oldPoint a b (g a+e.U a) (g b+e.U b) := by
      refine ⟨g,rfl,rfl,fun u hu=>?_⟩
      have hsub : Icc a b ⊆ Icc (t-δ) (t+δ) := Icc_subset_Icc ha.1 hb.2
      exact ⟨(hpath u (hsub hu)).1,(hpath u (hsub hu)).2.mono hsub⟩
    rcases lt_trichotomy s t with hst|rfl|hts
    · have hh := (hco s t hst htT _ _ (hold s t hs' ht')).1
      have hh' : e.cut s≤g s+e.U s := by
        by_contra! hh'
        exact (not_lt_of_ge (hnear' t ht').1.le) (hh hh')
      exact hh'.trans_lt (hnear' s hs').2
    · linarith
    · exact ((hco t s hts hsT _ _ (hold t s ht' hs')).2 (hnear' t ht').1).trans (hnear' s hs').2
  have hdown (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝[Iic T] t,e.cut t-η<e.cut s := by
    by_cases ht : e.cut t=0
    · exact (self_mem_nhdsWithin : Iic T ∈ 𝓝[Iic T] t).mono fun s hs=>by linarith [(hcut s hs).1]
    have hlt : max (e.cut t-η) 0<e.cut t := max_lt (by linarith) (lt_of_le_of_ne (hcut t htT).1 (Ne.symm ht))
    obtain ⟨x,hx1,hx2⟩ := exists_between hlt
    have hx : x∈Ioo 0 fullTurn := ⟨(le_max_right _ _).trans_lt hx1,hx2.trans_le (hcut t htT).2⟩
    let ε := min (e.cut t-x) (x-(e.cut t-η))
    have hε : 0<ε := lt_min (sub_pos.2 hx2) (sub_pos.2 ((le_max_left _ _).trans_lt hx1))
    obtain ⟨δ,hδ,g,hnear,hpath⟩ := exists_local_old_path hU t x hx hε
    have hwin : Ioo (t-δ) (t+δ)∈𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hwin, self_mem_nhdsWithin] with s hs hsT
    have ht' : t∈Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
    have hs' : s∈Icc (t-δ) (t+δ) := ⟨hs.1.le,hs.2.le⟩
    have hnear' (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : e.cut t-η<g u+e.U u ∧ g u+e.U u<e.cut t := by
      have hh := abs_lt.1 (hnear u hu)
      have h1 : ε≤e.cut t-x := min_le_left _ _
      have h2 : ε≤x-(e.cut t-η) := min_le_right _ _
      constructor <;> linarith [hh.1,hh.2]
    have hold (a b : ℝ) (ha : a∈Icc (t-δ) (t+δ)) (hb : b∈Icc (t-δ) (t+δ)) :
        e.oldPoint a b (g a+e.U a) (g b+e.U b) := by
      refine ⟨g,rfl,rfl,fun u hu=>?_⟩
      have hsub : Icc a b ⊆ Icc (t-δ) (t+δ) := Icc_subset_Icc ha.1 hb.2
      exact ⟨(hpath u (hsub hu)).1,(hpath u (hsub hu)).2.mono hsub⟩
    rcases lt_trichotomy s t with hst|rfl|hts
    · have hh := (hco s t hst htT _ _ (hold s t hs' ht')).2
      have hh' : g s+e.U s≤e.cut s := by
        by_contra! hh'
        exact (not_lt_of_ge (hnear' t ht').2.le) (hh hh')
      exact (hnear' s hs').1.trans_le hh'
    · linarith
    · exact (hnear' s hs').1.trans ((hco t s hts hsT _ _ (hold t s ht' hs')).1 (hnear' t ht').2)
  apply Metric.tendsto_nhds.2
  intro η hη
  filter_upwards [hup η hη,hdown η hη] with s hs1 hs2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith


theorem stopped_continuous_U {e : PlaneRay} {V : Window} (hs : e.stoppedAt V)
    (he : e.geometricTo (e.exitTime V)) : Continuous e.U := by
  have h : e.U = fun u=>e.U (min (e.exitTime V) u) := by
    funext u
    exact congrArg (fun a : PlaneRay=>a.U u) hs.2.2.symm
  rw [h]
  exact he.2.1.comp_continuous (continuous_const.min continuous_id) (fun u=>min_le_left _ _)

theorem stopped_continuous_X {e : PlaneRay} {V : Window} (hs : e.stoppedAt V)
    (he : e.admissibleTo (e.exitTime V)) : Continuous e.X := by
  have hc := continuousOn_cut_of_coherent (stopped_continuous_U hs he.1)
    (fun u hu=>(he.1.2.2.2 u hu).1) he.2
  have h : e.X = fun u=>fullTurn-e.cut (min (e.exitTime V) u) := by
    funext u
    have h' := congrArg (fun a : PlaneRay=>a.X u) hs.2.2.symm
    change e.X u=e.X (min (e.exitTime V) u) at h'
    rw [h']
    unfold PlaneRay.cut
    ring
  rw [h]
  exact continuous_const.sub (hc.comp_continuous (continuous_const.min continuous_id) (fun u=>min_le_left _ _))

theorem coherent_cut_short_window_to {e : PlaneRay} (hU : Continuous e.U) {cap : ℝ} (hco : e.coherentTo cap)
    (s : ℝ) {T ε : ℝ} (hT : 0≤T) (hcap : s+T≤cap) (hε : 0<ε) (hεπ : ε<π)
    (hx : e.cut s∈Icc (4*ε) (2*π-4*ε))
    (hw : ∀ v∈Icc 0 T,|e.U (s+v)-e.U s|≤ε)
    (hM : (Real.cot (ε/2)+π)*T≤ε) :
    ∀ v∈Icc 0 T,e.cut (s+v)=pathSol (sDrift ε 0) (e.cut s) (fun v=>e.U (s+v)-e.U s) v := by
  let b := sDrift ε 0
  let w (v : ℝ) := e.U (s+v)-e.U s
  let x := e.cut s
  let M := Real.cot (ε/2)+π
  have hM' (y : ℝ) : |b y|≤M := by simpa [b,M] using abs_sDrift_le (L:=0) le_rfl hε hεπ y
  have hM0 := (abs_nonneg _).trans (hM' 0)
  have hb : Admissible b := ⟨lipschitzWith_sDrift hε hεπ,⟨M,hM'⟩⟩
  have hwc : Continuous w := (hU.comp (continuous_const.add continuous_id)).sub continuous_const
  have hsol (z v : ℝ) (hv : v∈Icc 0 T) : |pathSol b z w v-z|≤2*ε := by
    have hI := (hb.1.choose_spec.continuous.comp_continuousOn (continuousOn_pathSol (x:=z) hb hwc hT)).intervalIntegrable_of_Icc (μ:=volume) hT
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=v) (C:=M) (f:=fun u=>b (pathSol b z w u)) (fun u hu=>by simpa [Real.norm_eq_abs] using hM' (pathSol b z w u))
    have hI' := hI.mono_set (by rw [uIcc_of_le hv.1,uIcc_of_le hT];exact Icc_subset_Icc_right hv.2)
    have hbound' : |∫ u in (0:ℝ)..v,b (pathSol b z w u)|≤M*v := by
      simpa [Real.norm_eq_abs,abs_of_nonneg hv.1] using hbound
    rw [pathSol_eq hb hwc hv.1,show z+w v+(∫ u in (0:ℝ)..v,b (pathSol b z w u))-z = w v+∫ u in (0:ℝ)..v,b (pathSol b z w u) by ring]
    have h1 := (mul_le_mul_of_nonneg_left hv.2 hM0).trans hM
    exact (abs_add_le _ _).trans (by linarith [hw v hv,hbound'])
  have hinside (z : ℝ) (hz : |z-x|<ε) (v : ℝ) (hv : v∈Icc 0 T) : pathSol b z w v∈Icc ε (2*π-ε) := by
    have hh := abs_le.1 (hsol z v hv)
    have hzz := abs_lt.1 hz
    exact ⟨by linarith [hx.1,hh.1,hzz.1],by linarith [hx.2,hh.2,hzz.2]⟩
  have hold (z : ℝ) (hz : |z-x|<ε) (v : ℝ) (hv : v∈Icc 0 T) : e.oldPoint s (s+v) z (pathSol b z w v) := by
    let g (u : ℝ) := uncSol b z w (u-s)-e.U s
    have he (u : ℝ) : g u+e.U u=pathSol b z w (u-s) := by unfold g pathSol w;rw [show s+(u-s)=u by ring];ring
    refine ⟨g,?_,?_,?_⟩
    · rw [he,sub_self,pathSol,uncSol_zero hb hwc];simp [w]
    · rw [he,show s+v-s=v by ring]
    · intro u hu
      have hu' : u-s∈Icc 0 T := ⟨by linarith [hu.1],by linarith [hu.2,hv.2]⟩
      have hi := hinside z hz (u-s) hu'
      have hde := uncSol_hasDerivWithinAt (x:=z) hb hwc hT (u-s) hu'
      have hsub : MapsTo (fun r : ℝ=>r-s) (Icc s (s+v)) (Icc 0 T) := fun r hr=>⟨by linarith [hr.1],by linarith [hr.2,hv.2]⟩
      have hder := (hde.comp u ((hasDerivAt_id u).sub_const s).hasDerivWithinAt hsub).sub_const (e.U s)
      refine ⟨?_,?_⟩
      · rw [he];exact ⟨hε.trans_le hi.1,by unfold fullTurn;linarith [hi.2]⟩
      · rw [he]
        simpa [Function.comp_def,g,b,sDrift_of_mem (L:=0) le_rfl hε hi] using hder
  have hcontract (z v : ℝ) (hv : v∈Icc 0 T) : |pathSol b z w v-pathSol b x w v|≤|z-x| := by
    have h := abs_sub_le_exp (b:=b) (w:=w) hb.1.choose_spec.continuous (κ:=0) le_rfl
      (continuousOn_pathSol (x:=z) hb hwc hT) (continuousOn_pathSol (x:=x) hb hwc hT)
      (fun t ht=>pathSol_eq hb hwc ht.1) (fun t ht=>pathSol_eq hb hwc ht.1)
      (fun t ht=>by
        rw [neg_zero,zero_mul]
        by_cases hle:pathSol b z w t≤pathSol b x w t
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (antitone_sDrift hε hεπ.le hle)) (sub_nonpos.2 hle)
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (antitone_sDrift hε hεπ.le (le_of_not_ge hle))) (sub_nonneg.2 (le_of_not_ge hle))) v hv
    simpa using h
  intro v hv
  rcases eq_or_lt_of_le hv.1 with heq|hpos
  · rw [← heq,add_zero,pathSol,uncSol_zero hb hwc];simp [w,x]
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let η := min (ε/2) (δ/2)
    have hη : 0<η := by unfold η;positivity
    have hηε : η<ε := by unfold η;linarith [min_le_left (ε/2) (δ/2)]
    have hz : |(x+η)-x|<ε := by rw [show x+η-x=η by ring,abs_of_pos hη];exact hηε
    have hcut := (hco s (s+v) (by linarith) (by linarith [hv.2]) _ _ (hold (x+η) hz v hv)).2 (by dsimp [x];linarith)
    have hh := abs_le.1 (hcontract (x+η) v hv)
    rw [show x+η-x=η by ring,abs_of_pos hη] at hh
    have hηδ : η≤δ := by unfold η;linarith [min_le_right (ε/2) (δ/2)]
    linarith [hh.2]
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let η := min (ε/2) (δ/2)
    have hη : 0<η := by unfold η;positivity
    have hηε : η<ε := by unfold η;linarith [min_le_left (ε/2) (δ/2)]
    have hz : |(x-η)-x|<ε := by rw [show x-η-x= -η by ring,abs_neg,abs_of_pos hη];exact hηε
    have hcut := (hco s (s+v) (by linarith) (by linarith [hv.2]) _ _ (hold (x-η) hz v hv)).1 (by dsimp [x];linarith)
    have hh := abs_le.1 (hcontract (x-η) v hv)
    rw [show x-η-x= -η by ring,abs_neg,abs_of_pos hη] at hh
    have hηδ : η≤δ := by unfold η;linarith [min_le_right (ε/2) (δ/2)]
    linarith [hh.1]

theorem hasDerivAt_force_before_exit {e : PlaneRay} {V : Window} (hs : e.stoppedAt V) (he : e.admissibleTo (e.exitTime V)) {t : ℝ} (htcap : t<e.exitTime V) (ht : e.X t∈Ioo 0 fullTurn) :
    HasDerivAt e.V (Real.cot (e.X t/2)) t := by
  have hU := stopped_continuous_U hs he.1
  have hX := stopped_continuous_X hs he
  have hcut : Continuous e.cut := continuous_const.sub hX
  have hx : e.cut t∈Ioo 0 (2*π) := by unfold PlaneRay.cut fullTurn at *;exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  let ε := min (e.cut t/8) ((2*π-e.cut t)/8)
  have hε : 0<ε := by unfold ε;exact lt_min (by linarith [hx.1]) (by linarith [hx.2])
  have hεx : 8*ε≤e.cut t := by unfold ε;linarith [min_le_left (e.cut t/8) ((2*π-e.cut t)/8)]
  have hεy : 8*ε≤2*π-e.cut t := by unfold ε;linarith [min_le_right (e.cut t/8) ((2*π-e.cut t)/8)]
  have hεπ : ε<π := by linarith [Real.pi_pos]
  let M := Real.cot (ε/2)+π
  have hMb (z : ℝ) : |sDrift ε 0 z|≤M := by simpa [M] using abs_sDrift_le (L:=0) le_rfl hε hεπ z
  have hM0 := (abs_nonneg _).trans (hMb 0)
  obtain ⟨r,hr,hUr⟩ := Metric.continuousAt_iff.1 (hU.continuousAt (x:=t)) (ε/2) (by positivity)
  obtain ⟨q,hq,hcutq⟩ := Metric.continuousAt_iff.1 (hcut.continuousAt (x:=t)) ε hε
  let δ := min (min (min (r/2) (q/2)) (ε/(2*(M+1)))) ((e.exitTime V-t)/2)
  have hδ : 0<δ := by unfold δ;exact lt_min (by positivity) (by linarith)
  have hδr : δ<r := by unfold δ;linarith [((min_le_left _ _ : δ≤min (min (r/2) (q/2)) (ε/(2*(M+1)))).trans (min_le_left _ _)).trans (min_le_left _ _)]
  have hδq : δ<q := by unfold δ;linarith [((min_le_left _ _ : δ≤min (min (r/2) (q/2)) (ε/(2*(M+1)))).trans (min_le_left _ _)).trans (min_le_right _ _)]
  have hδM : M*(2*δ)≤ε := by
    have hh : δ≤ε/(2*(M+1)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith
  let s := t-δ
  have hs : dist s t<q := by rw [Real.dist_eq,abs_lt];dsimp [s];constructor <;> linarith
  have hsx : e.cut s∈Icc (4*ε) (2*π-4*ε) := by
    have hh := abs_lt.1 (show |e.cut s-e.cut t|<ε by simpa [Real.dist_eq] using hcutq hs)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hosc (v : ℝ) (hv : v∈Icc 0 (2*δ)) : |e.U (s+v)-e.U s|≤ε := by
    have hs' : dist s t<r := by rw [Real.dist_eq,abs_lt];dsimp [s];constructor <;> linarith
    have hv' : dist (s+v) t<r := by rw [Real.dist_eq,abs_lt];dsimp [s];constructor <;> linarith [hv.1,hv.2]
    have hh : |e.U (s+v)-e.U t|<ε/2 := by simpa [Real.dist_eq] using hUr hv'
    have hh' : |e.U s-e.U t|<ε/2 := by simpa [Real.dist_eq] using hUr hs'
    have htri := abs_sub (e.U (s+v)-e.U t) (e.U s-e.U t)
    rw [show e.U (s+v)-e.U t-(e.U s-e.U t)=e.U (s+v)-e.U s by ring] at htri
    linarith
  have hcap : s+2*δ≤e.exitTime V := by
    have hh : δ≤(e.exitTime V-t)/2 := min_le_right _ _
    dsimp [s]
    linarith
  have hcutEq := coherent_cut_short_window_to hU he.2 s (T:=2*δ) (by positivity) hcap hε hεπ hsx hosc hδM
  let w (v : ℝ) := e.U (s+v)-e.U s
  let b := sDrift ε 0
  have hb : Admissible b := ⟨lipschitzWith_sDrift hε hεπ,⟨M,hMb⟩⟩
  have hwc : Continuous w := (hU.comp (continuous_const.add continuous_id)).sub continuous_const
  have hsub (u : ℝ) (hu : u∈Icc s (s+2*δ)) : u-s∈Icc 0 (2*δ) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hVeq (u : ℝ) (hu : u∈Icc s (s+2*δ)) : e.V u=fullTurn+e.U s-uncSol b (e.cut s) w (u-s) := by
    have hh := hcutEq (u-s) (hsub u hu)
    rw [show s+(u-s)=u by ring] at hh
    unfold pathSol at hh
    have hrel : e.V u=fullTurn+e.U u-e.cut u := by unfold PlaneRay.V PlaneRay.cut;ring
    rw [hrel,hh]
    simp only [← show b=sDrift ε 0 from rfl,← show w=(fun v=>e.U (s+v)-e.U s) from rfl,w,show s+(u-s)=u by ring]
    ring
  have ht' : t∈Icc s (s+2*δ) := ⟨by unfold s;linarith,by unfold s;linarith⟩
  have hv : t-s∈Ioo 0 (2*δ) := by unfold s;exact ⟨by linarith,by linarith⟩
  have hder := (uncSol_hasDerivWithinAt (x:=e.cut s) hb hwc (T:=2*δ) (by positivity) (t-s) (Ioo_subset_Icc_self hv)).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
  have hder' := (hasDerivAt_const t (fullTurn+e.U s)).sub (hder.comp t ((hasDerivAt_id t).sub_const s))
  have hh : ∀ᶠ u in 𝓝 t,e.V u=fullTurn+e.U s-uncSol b (e.cut s) w (u-s) := by
    filter_upwards [Icc_mem_nhds (show s<t by unfold s;linarith) (show t<s+2*δ by unfold s;linarith)] with u hu
    exact hVeq u hu
  have hfinal := hder'.congr_of_eventuallyEq hh
  have htcut := hcutEq (t-s) (hsub t ht')
  rw [show s+(t-s)=t by ring] at htcut
  change e.cut t=pathSol b (e.cut s) w (t-s) at htcut
  have hm : e.cut t∈Icc ε (2*π-ε) := ⟨by linarith,by linarith⟩
  have hcoteq : b (e.cut t)= -Real.cot (e.X t/2) := by
    rw [show b (e.cut t)=Real.cot (e.cut t/2) from sDrift_of_mem (L:=0) le_rfl hε hm]
    exact cot_half_two_pi_sub _
  simpa [htcut.symm,hcoteq] using hfinal

end IGBlueprint.Lib.N22_1
