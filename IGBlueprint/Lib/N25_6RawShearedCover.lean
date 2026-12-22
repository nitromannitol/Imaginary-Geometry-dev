import IGBlueprint.Lib.N25_6ClockedTerminalPrefix
import IGBlueprint.Lib.N5_4ShearedPrefix
import IGBlueprint.Lib.N5_4LaunchValid

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_4 N37_3Mu N4_3Rep

/-- A rational sheared cap cuts the raw finite-chart crosscut strictly
between any prescribed proper prefix and reception. The entire
initial arc stays in the corresponding closed cap. -/
theorem raw_sheared_prefix_cover {G : SphereMap} {V : Window} {d : ℝ} (hd : 0<d)
    (hG₀ : G (pt 0)=pt 0) (hGc : ContinuousOn G (closure half))
    (hGi : InjOn G (closure half)) (hGim : G '' closure half=pt '' closure (points V))
    (hG : SupercriticalConformalCovariance.IsConformalBijection (localCoord G) H (points V))
    (hGH : MapsTo G half half) {b : ℂ→ℝ} (hb : Lift H (localCoord G) b)
    (hReal : ∀ t∈Ioo (-d) d,G (realPt t)=realPt (localCoord G t).re)
    (hMono : StrictMonoOn (fun t:ℝ=>(localCoord G t).re) (Ioo (-d) d))
    (hSmall : ∀ t∈Ioo (-d) d,(localCoord G t).re∈Ioo (-(1/2)) (1/2))
    {w : Word} (hw : w.ready) {γ : ℝ→Sph}
    (hγ : ContinuousOn γ unitInterval) (hγi : InjOn γ unitInterval)
    (h0 : γ 0=pt 0) (h1 : γ 1=realPt 1)
    (hV : MapsTo γ (Ioo 0 1) (pt '' points V))
    (hH : MapsTo γ (Ioo 0 1) half)
    {a : ℝ} (ha : a∈Ioo 0 1) :
    ∃ p : ℚ×ℚ×ℕ×ℕ,GoodM (Ioo (-d) d) p.1 p.2.1 p.2.2.1∧
      ∃ t∈Ioo a 1,
        (∀ v∈Icc 0 t,γ v∈G '' closure (onSphere (pNest p).inner.inside))∧
        (∀ v∈Ico 0 t,γ v∉G '' (pNest p).inner.edge.trace)∧
        γ t∈G '' (pNest p).inner.edge.trace := by
  let c:=Curve.ofFun γ
  let P:=N5_2.rawOf γ
  have hPi : Function.Injective P := fun u v h=>Subtype.ext (hγi u.2 v.2
    (by rw [←N1_2.ofFun_spec hγ u,←N1_2.ofFun_spec hγ v];exact h))
  have hL:=N4_5B.clock_pos hPi
  have hc : c=Curve.ofRaw P:=N1_2.ofFun_eq_ofRaw (N1_2.ofFun_spec hγ)
  have hPhi : StrictMono (Phi P):=(Phi_mono P).strictMono_of_injective (N4_5B.Phi_inj hPi)
  have hrun (u : unitInterval) : c.run (Phi P u)=γ u:=by
    rw [hc,N4_5B.run_Phi hPi]
    exact N1_2.ofFun_spec hγ u
  let A : unitInterval:=⟨a,ha.1.le,ha.2.le⟩
  let s : ℝ:=Phi P A
  have hs0 : 0<s:=by
    rw [show (0:ℝ)=Phi P 0 from (congrArg Subtype.val (Phi_zero P hL)).symm]
    exact hPhi ha.1
  have hs1 : s<1:=by
    rw [show (1:ℝ)=Phi P 1 from (congrArg Subtype.val (Phi_one P hL)).symm]
    exact hPhi ha.2
  have hc0 : c.start=pt 0 := by
    rw [Curve.start,←show (Phi P 0:ℝ)=0 from congrArg Subtype.val (Phi_zero P hL),hrun]
    exact h0
  have hc1 : c.run 1=realPt 1 := by
    have e : (Phi P 1:ℝ)=1 := congrArg Subtype.val (Phi_one P hL)
    calc c.run 1 = c.run (Phi P 1:ℝ) := by rw [e]
      _ = realPt 1 := by rw [hrun]; exact h1
  have hcH : c.trace⊆closure half := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,hu⟩:=Phi_surj P hL (⟨v,hv⟩:unitInterval)
    rw [←show (Phi P u:ℝ)=v from congrArg Subtype.val hu,hrun]
    rcases u.2.1.eq_or_lt with hu0|hu0
    · rw [←hu0,h0];exact N1_1.pt_mem_cl (by simp)
    rcases u.2.2.eq_or_lt with hu1|hu1
    · rw [hu1,h1];exact N1_1.pt_mem_cl (by simp)
    exact subset_closure (hH ⟨hu0,hu1⟩)
  have hpre (v:ℝ) (hv:v∈Ioc 0 s) : c.run v∈pt '' points V := by
    obtain ⟨u,hu⟩:=Phi_surj P hL (⟨v, hv.1.le,hv.2.trans hs1.le⟩:unitInterval)
    have hu0 : 0<(u:ℝ):=by
      by_contra! h
      have h0u : u=0:=Subtype.ext (le_antisymm h u.2.1)
      rw [h0u,Phi_zero P hL] at hu
      exact hv.1.ne' (congrArg Subtype.val hu).symm
    have hu1 : (u:ℝ)<1:=by
      by_contra! h
      have h1u : u=1:=Subtype.ext (le_antisymm u.2.2 h)
      rw [h1u,Phi_one P hL] at hu
      have he : (1:ℝ)=v := congrArg Subtype.val hu
      linarith [hv.2,hs1]
    rw [←show (Phi P u:ℝ)=v from congrArg Subtype.val hu,hrun]
    exact hV ⟨hu0,hu1⟩
  obtain ⟨p,hp,hAvoid⟩ := exists_sheared_prefix hG₀ hGc hGi hGim hG hc0 hs0.le hd hpre hs1.le
  let N:=pNest p
  obtain ⟨hN,hFlat⟩ := pNest_valid hp
  let B : Launch:=⟨w,G,b⟩
  have hPole : pole∉G '' closure half:=by rw [hGim];rintro ⟨v,hv,he⟩;exact OnePoint.coe_ne_infty _ he
  have hB : B.valid N:=chart_launch_valid hN hw hGc hGi hG₀ hGH hPole hG.1 hb hFlat hReal hMono
  have hAfter : c.run 1∉G '' closure (onSphere N.inner.inside) := by
    rw [hc1]
    exact receiving_off_cap hN hFlat hGH hReal hSmall (by norm_num)
  obtain ⟨hτs,hτ1⟩:=cap_cut_between hN hB hc0 hcH hs0.le hs1 le_rfl hAvoid hAfter
  let E:=G '' N.inner.edge.trace
  let τ:=c.firstTime E
  have hτ0 : 0<τ:=hs0.trans hτs
  let T : unitInterval:=⟨τ,hτ0.le,hτ1.le⟩
  obtain ⟨t,ht⟩:=Phi_surj P hL T
  have hat : a<(t:ℝ):=by
    change A<t
    apply hPhi.lt_iff_lt.1
    change (Phi P A:ℝ)<(Phi P t:ℝ)
    rw [ht]
    exact hτs
  have ht1 : (t:ℝ)<1:=by
    change t<1
    apply hPhi.lt_iff_lt.1
    change (Phi P t:ℝ)<(Phi P 1:ℝ)
    rw [ht,Phi_one P hL]
    exact hτ1
  have hClosed : IsClosed E:=N4_1.isClosed_E hN hB
  have hHit : c.run τ∈E := by
    have h := (N37_3.firstTime_le_iff hClosed c τ).1 le_rfl
    rcases h with h|⟨u,hu,hE⟩
    · exact False.elim (hτ1.not_ge h)
    · have hge : τ≤u:=by
        unfold τ Curve.firstTime
        exact csInf_le ⟨0,by rintro _ (rfl|h);exact zero_le_one;exact h.1.1⟩
          (mem_insert_of_mem 1 ⟨u.2,by simpa [N1_2.run_eq_rep] using hE⟩)
      have he : (u:ℝ)=τ:=le_antisymm hu hge
      rw [←he,N1_2.run_eq_rep]
      exact hE
  have hBefore (u:ℝ) (hu:u∈Icc 0 τ) : c.run u∈G '' closure (onSphere N.inner.inside) := by
    have hsub:=N4_1.segment_trace_subset hN hB hc0 hcH
    change (c.part 0 τ).trace⊆_ at hsub
    rw [N15_1.trace_part c le_rfl hτ0.le hτ1.le] at hsub
    exact hsub ⟨u,hu,rfl⟩
  refine ⟨p,hp,t,⟨hat,ht1⟩,?_,?_,?_⟩
  · intro v hv
    let v' : unitInterval:=⟨v,hv.1,hv.2.trans t.2.2⟩
    rw [←hrun v']
    exact hBefore _ ⟨(Phi P v').2.1,by rw [←show (Phi P t:ℝ)=τ from congrArg Subtype.val ht];exact (Phi_mono P) hv.2⟩
  · intro v hv he
    let v' : unitInterval:=⟨v,hv.1,hv.2.le.trans t.2.2⟩
    have hlt : (Phi P v':ℝ)<τ:=by rw [←show (Phi P t:ℝ)=τ from congrArg Subtype.val ht];exact hPhi hv.2
    have hE : c.run (Phi P v')∈E := (hrun v').symm ▸ he
    have hle := (N37_3.firstTime_le_iff hClosed c (Phi P v')).2
      (Or.inr ⟨Phi P v',le_rfl,by simpa [N1_2.run_eq_rep] using hE⟩)
    exact hlt.not_ge hle
  · rw [←hrun t,ht]
    exact hHit

end IGBlueprint.Lib.N25_6
