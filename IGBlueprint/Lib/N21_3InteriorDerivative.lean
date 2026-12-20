import IGBlueprint.Lib.N21_3InteriorForce

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib GapPath

theorem hasDerivAt_force_of_interior {e : PlaneRay} (he : e.admissible) {t : ℝ} (ht : e.X t∈Ioo 0 fullTurn) :
    HasDerivAt e.V (Real.cot (e.X t/2)) t := by
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u=>
    ((he.2 (u+1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hco (T : ℝ) := (he.2 T).2
  have hcut : Continuous e.cut := continuous_cut_of_coherent hU (fun u=>((he.2 u).1.2.2.2 u le_rfl).1) hco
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
  let δ := min (min (r/2) (q/2)) (ε/(2*(M+1)))
  have hδ : 0<δ := by unfold δ;positivity
  have hδr : δ<r := by unfold δ;linarith [(min_le_left (min (r/2) (q/2)) (ε/(2*(M+1)))).trans (min_le_left _ _)]
  have hδq : δ<q := by unfold δ;linarith [(min_le_left (min (r/2) (q/2)) (ε/(2*(M+1)))).trans (min_le_right _ _)]
  have hδM : M*(2*δ)≤ε := by
    have hh : δ≤ε/(2*(M+1)) := min_le_right _ _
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
  have hcutEq := coherent_cut_short_window hU hco s (T:=2*δ) (by positivity) hε hεπ hsx hosc hδM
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

end IGBlueprint.Lib.N21_3
