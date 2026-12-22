import IGBlueprint.Lib.N59_2CommonIncomingLocal
import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N30_1CanonicalPartClock
import IGBlueprint.S59SideData

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function Complex
namespace IGBlueprint.Lib.N59_2
open N4_3Rep N4_5B N17_2Chart

/-- Actual common incoming canonical parts provide arbitrarily late
matching physical suffixes of the two original curves. -/
theorem matched_incoming_suffix_near {A B : Curve} {P : SphereMap}
    (ha : A.Simple) (hb : B.exposedTip) (hP : ContinuousOn P A.trace)
    (hloc : ∀ p∈A.openTrace,∃ U∈𝓝 p,InjOn P U)
    (hcommon : (A.map P).commonIncoming B 1 1)
    {U : Set Sph} (hU : IsOpen U) (hpU : A.finish∈U) :
    ∃ a∈Ico (0:ℝ) 1,∃ b∈Ico (0:ℝ) 1,
      P '' (A.run '' Icc a 1)=B.run '' Icc b 1 ∧ A.run '' Icc a 1⊆U := by
  let C := A.map P
  let r := N17_2Chart.comp P A.rep hP (fun u => rep_mem_trace A u)
  have hCr : C=Curve.ofRaw r := map_eq (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run A)) subset_rfl hP
  obtain ⟨_,_,α,hα,β,hβ,he,hop⟩ := hcommon
  let p := partP C α 1
  let q := partP B β 1
  have hpq : Curve.ofRaw p=Curve.ofRaw q := by rw [←part_eq C α 1,←part_eq B β 1]; exact he
  have hno : ∀ a b : unitInterval,a<b → ∃ t∈Icc a b,r t≠r a := map_raw_no_constant ha hP hloc
  have hpno : ∀ a b : unitInterval,a<b → ∃ t∈Icc a b,p t≠p a := by
    dsimp only [p]
    rw [hCr]
    exact N30_1CanonicalPartClock.partP_no_constant hno hα.1 hα.2 le_rfl
  obtain ⟨hp,hpmono⟩ := N30_1RawClock.strictMono_Phi_of_no_constant hpno
  have hqend : ∀ t : unitInterval,q t=q 1 → t=1 := by
    intro t ht
    have he : B.run (β+(1-β)*(t:ℝ))=B.finish := by
      change B.run (β+(1-β)*(t:ℝ))=B.run (β+(1-β)*(1:ℝ)) at ht
      rw [show β+(1-β)*(1:ℝ)=1 by ring] at ht
      exact ht
    have htB : β+(1-β)*(t:ℝ)∈B.times B.finish := ⟨⟨by nlinarith [mul_nonneg (sub_nonneg.2 hβ.2.le) t.property.1,hβ.1],by nlinarith [mul_nonneg (sub_nonneg.2 hβ.2.le) (sub_nonneg.2 t.property.2)]⟩,he⟩
    rw [hb.2.2.1] at htB
    have hEq : β+(1-β)*(t:ℝ)=1 := htB
    apply Subtype.ext
    have hprod : (1-β)*((t:ℝ)-1)=0 := by linear_combination hEq
    exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hβ.2.ne'))
  have hq : 0<Curve.clock q 1 := by
    rcases (clock_nonneg q 1).lt_or_eq with h|h
    · exact h
    · exact (zero_ne_one (hqend 0 ((N6_2.const_of_clock_one h.symm 1).symm))).elim
  obtain ⟨E,hE,hEi,hE0,hE1,hErun⟩ := map_clock_of_local_openTrace ha hP hloc
  let affA (t : unitInterval) : unitInterval := ⟨α+(1-α)*(t:ℝ),⟨by nlinarith [mul_nonneg (sub_nonneg.2 hα.2.le) t.property.1,hα.1],by nlinarith [mul_nonneg (sub_nonneg.2 hα.2.le) (sub_nonneg.2 t.property.2)]⟩⟩
  let affB (t : unitInterval) : unitInterval := ⟨β+(1-β)*(t:ℝ),⟨by nlinarith [mul_nonneg (sub_nonneg.2 hβ.2.le) t.property.1,hβ.1],by nlinarith [mul_nonneg (sub_nonneg.2 hβ.2.le) (sub_nonneg.2 t.property.2)]⟩⟩
  have hAc : Continuous affA := (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hBc : Continuous affB := (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hAm : StrictMono affA := by intro s t h; change α+(1-α)*(s:ℝ)<α+(1-α)*(t:ℝ); nlinarith [mul_pos (sub_pos.2 hα.2) (sub_pos.2 (show (s:ℝ)<t from h))]
  have hBm : StrictMono affB := by intro s t h; change β+(1-β)*(s:ℝ)<β+(1-β)*(t:ℝ); nlinarith [mul_pos (sub_pos.2 hβ.2) (sub_pos.2 (show (s:ℝ)<t from h))]
  have hA1 : affA 1=1 := by apply Subtype.ext; dsimp [affA]; ring
  have hB1 : affB 1=1 := by apply Subtype.ext; dsimp [affB]; ring
  let G := E.symm ∘ affA
  have hGc : Continuous G := E.symm.continuous.comp hAc
  have hGm : StrictMono G := hEi.comp hAm
  have hG1 : G 1=1 := by change E.symm (affA 1)=1; rw [hA1]; exact E.symm_apply_eq.mpr hE1.symm
  have hpg (t : unitInterval) : p t=(P ∘ A.run) (G t) := by
    change C.run (affA t)=P (A.run (E.symm (affA t)))
    have h := hErun (E.symm (affA t))
    simpa only [E.apply_symm_apply] using h
  have hqb (t : unitInterval) : q t=B.run (affB t) := rfl
  have hnear : ∀ᶠ t in 𝓝 (1:unitInterval),A.run (G t)∈U := by
    have hc : Continuous (fun t : unitInterval => A.run (G t)) := (N17_2Window.continuous_run A).comp (continuous_subtype_val.comp hGc)
    apply hc.continuousAt.eventually_mem
    rw [hG1]
    exact hU.mem_nhds hpU
  obtain ⟨δ,hδ,hδU⟩ := Metric.eventually_nhds_iff.1 hnear
  let a₀ : unitInterval := ⟨max 0 (1-δ/2),⟨le_max_left _ _,max_le (by norm_num) (by linarith)⟩⟩
  have ha₀ : a₀<1 := by change max 0 (1-δ/2)<1; exact max_lt (by norm_num) (by linarith)
  obtain ⟨s,t,hs,hs1,ht,ht1,hsuf⟩ := matched_raw_suffixes hpq hp hq hpmono hqend a₀ 0 ha₀ (by norm_num)
  have hAs := raw_suffix_reparam_image hGc hGm.monotone hG1 hpg s
  have hBs := raw_suffix_reparam_image hBc hBm.monotone hB1 hqb t
  have haI : (G s:ℝ)∈Ico 0 1 := ⟨(G s).property.1,by simpa [hG1] using hGm hs1⟩
  have hbI : (affB t:ℝ)∈Ico 0 1 := ⟨(affB t).property.1,by simpa [hB1] using hBm ht1⟩
  refine ⟨G s,haI,affB t,hbI,?_,?_⟩
  · rw [hAs,hBs] at hsuf
    rw [image_image P A.run]
    exact hsuf
  · rintro _ ⟨v,hv,rfl⟩
    let w : unitInterval := ⟨v,⟨(G s).property.1.trans hv.1,hv.2⟩⟩
    have hw : w∈Icc (G s) (G 1) := by rw [hG1]; exact hv
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show s≤(1:unitInterval) from s.property.2) hGc.continuousOn hw
    have hu0 : a₀<u := hs.trans_le hu.1
    have hd : dist u (1:unitInterval)<δ := by
      change dist (u:ℝ) 1<δ
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 u.property.2)]
      have h := (le_max_right 0 (1-δ/2)).trans_lt (show (a₀:ℝ)<u from hu0)
      linarith
    have h := hδU hd
    rwa [he] at h

end IGBlueprint.Lib.N59_2
