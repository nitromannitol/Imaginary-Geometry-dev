import IGBlueprint.Lib.N25_6TerminalPrefix
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N1_1Join

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N4_3Rep

/-- A compact opening record parametrized linearly in absolute time
maps to the exact canonical finite-chart prefix. The fresh tail's
own time change is continuous and strictly increasing through every
proper compact prefix, even for infinite terminal time. -/
theorem mapped_tail_prefix_eq {γ : ℝ→Sph} (hγ : ContinuousOn γ unitInterval)
    (hi : InjOn γ unitInterval) {v : ℝ} (hv : v∈Ioo 0 1)
    {P : ℝ→Sph} (hP : ContinuousOn P unitInterval) {K : Set Sph} (hK : IsCompact K)
    (hPK : MapsTo P unitInterval K) {B : SphereMap} (hB : ContinuousOn B K)
    {clock : ℝ→ℝ} {s T : ℝ} (hT : 0<T) (hclock₀ : clock 0=s) (hclockT : clock v=s+T)
    (hc : ContinuousOn clock (Icc 0 v)) (hm : MonotoneOn clock (Icc 0 v))
    (he : ∀ u∈unitInterval,γ (v*u)=B (P ((clock (v*u)-s)/T))) :
    let c := Curve.ofFun γ
    let u := Phi (N5_2.rawOf γ) ⟨v,hv.1.le,hv.2.le⟩
    (Curve.ofFun P).map B=c.part 0 u := by
  intro c u
  have hraw : Function.Injective (N5_2.rawOf γ) := fun x y h=>Subtype.ext (hi x.2 y.2 (by rw [←N1_2.ofFun_spec hγ x,←N1_2.ofFun_spec hγ y];exact h))
  have hL := N4_5B.clock_pos hraw
  have hu0 : 0<(u:ℝ):=lt_of_le_of_ne u.2.1 (N4_5B.Phi_ne_zero hraw hv.1.ne').symm
  let φ (t:ℝ):=(clock (v*t)-s)/T
  have hvMap : MapsTo (fun t:ℝ=>v*t) unitInterval (Icc 0 v) :=
    fun t ht=>⟨mul_nonneg hv.1.le ht.1,mul_le_of_le_one_right hv.1.le ht.2⟩
  have hφMap : ∀ t∈unitInterval,φ t∈unitInterval := by
    intro t ht
    have h0:=hm (left_mem_Icc.2 hv.1.le) (hvMap ht) (hvMap ht).1
    have h1:=hm (hvMap ht) (right_mem_Icc.2 hv.1.le) (hvMap ht).2
    rw [hclock₀] at h0
    rw [hclockT] at h1
    exact ⟨div_nonneg (sub_nonneg.2 h0) hT.le,(div_le_one hT).2 (by linarith)⟩
  have hφC : ContinuousOn φ unitInterval := ((hc.comp (continuousOn_const.mul continuousOn_id) hvMap).sub continuousOn_const).div_const _
  have hφM : MonotoneOn φ unitInterval := fun x hx y hy hxy=>
    div_le_div_of_nonneg_right (sub_le_sub_right (hm (hvMap hx) (hvMap hy) (mul_le_mul_of_nonneg_left hxy hv.1.le)) _) hT.le
  have hφ0 : φ 0=0:=by simp [φ,hclock₀]
  have hφ1 : φ 1=1:=by dsimp [φ];rw [mul_one,hclockT,add_sub_cancel_left,div_self hT.ne']
  rw [N4_1.map_ofFun_closed hK hB hP hPK,N1_1J.part0_Phi hγ hL ⟨v,hv.1.le,hv.2.le⟩ hu0]
  have hcomp : Curve.ofFun (γ ∘ (fun t:ℝ=>v*t))=Curve.ofFun ((B∘P)∘φ) :=
    N1_2.ofFun_congr he
  exact (StrongMarkov.ofFun_comp' (hB.comp hP hPK) hφMap hφC hφM hφ0 hφ1).symm.trans hcomp.symm

/-- Canonical times of a raw fresh arc are strictly ordered, so arbitrarily
late matching raw prefixes are arbitrarily late canonical prefixes. -/
theorem terminal_of_raw_prefixes {γ : ℝ→Sph} (hγ : ContinuousOn γ unitInterval)
    (hi : InjOn γ unitInterval) (h0 : γ 0=pt 0) (h1 : γ 1=realPt 1)
    (hH : MapsTo γ (Ioo 0 1) half) {d : Curve}
    (hcuts : ∀ s∈Ioo (0:ℝ) 1,∃ t∈Ioo s 1,(Curve.ofFun (fun u=>γ (t*u))).Prefix d) :
    FreshLanding d 1 := by
  let p:=N5_2.rawOf γ
  have hp : Function.Injective p:=fun x y he=>Subtype.ext (hi x.2 y.2 (by rw [←N1_2.ofFun_spec hγ x,←N1_2.ofFun_spec hγ y];exact he))
  have hL:=N4_5B.clock_pos hp
  let c:=Curve.ofFun γ
  have hc : c=Curve.ofRaw p:=N1_2.ofFun_eq_ofRaw (N1_2.ofFun_spec hγ)
  have hSimple : c.Simple:=hc.symm ▸ N4_5B.simple_ofRaw hp
  have hstart : c.start=pt 0 := by
    rw [hc,Curve.start,←show (Phi p 0:ℝ)=0 from congrArg Subtype.val (Phi_zero p hL),N4_5B.run_Phi hp]
    exact (N1_2.ofFun_spec hγ 0).trans h0
  have hfinish : c.finish=realPt 1 := by
    rw [hc,Curve.finish,←show (Phi p 1:ℝ)=1 from congrArg Subtype.val (Phi_one p hL),N4_5B.run_Phi hp]
    exact ((N1_2.ofFun_spec hγ 1).trans h1).trans (by rw [show (Phi p 1:ℝ)=1 from congrArg Subtype.val (Phi_one p hL)])
  have hopen : c.openTrace⊆half := by
    rw [hc,N4_5B.openTrace_ofRaw hp]
    rintro _ ⟨u,hu,rfl⟩
    rw [show p u = γ (u:ℝ) from N1_2.ofFun_spec hγ u]
    exact hH hu
  apply terminal_of_prefix_cuts hSimple hstart hfinish hopen
  intro s hs
  let S : unitInterval:=⟨s,hs.1.le,hs.2.le⟩
  obtain ⟨u,hu⟩:=Phi_surj p hL S
  have hu0 : (0:ℝ)<u:=by
    refine lt_of_le_of_ne u.2.1 (fun h=>?_ )
    have he : u=0:=Subtype.ext h.symm
    rw [he,Phi_zero p hL] at hu
    exact hs.1.ne' (congrArg Subtype.val hu).symm
  have hu1 : (u:ℝ)<1:=by
    refine lt_of_le_of_ne u.2.2 (fun h=>?_ )
    have he : u=1:=Subtype.ext h
    rw [he,Phi_one p hL] at hu
    exact hs.2.ne (congrArg Subtype.val hu).symm
  obtain ⟨v,hv,hPre⟩:=hcuts u ⟨hu0,hu1⟩
  let V : unitInterval:=⟨v,hu0.le.trans hv.1.le,hv.2.le⟩
  have hstrict : StrictMono (Phi p):=(Phi_mono p).strictMono_of_injective (N4_5B.Phi_inj hp)
  have hUV : s<(Phi p V:ℝ):=by change (S:ℝ)<_;rw [←hu];exact hstrict hv.1
  have hV1 : (Phi p V:ℝ)<1:=by rw [←show (Phi p 1:ℝ)=1 from congrArg Subtype.val (Phi_one p hL)];exact hstrict hv.2
  refine ⟨Phi p V,⟨hUV,hV1⟩,?_⟩
  rw [N1_1J.part0_Phi hγ hL V (hs.1.trans hUV)]
  exact hPre

end IGBlueprint.Lib.N25_6
