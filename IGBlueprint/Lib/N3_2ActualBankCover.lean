import IGBlueprint.Lib.N3_2VisitClockUnique
import IGBlueprint.Lib.N3_2BankCompactRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE Supp9B N5_3 Sec6 QuantumZipper
open Sec7.Lemma71C Sec7.Lemma71L
open InteractingSLE.Restart.DomainMarkov

/-- The active relative hull of the actual normalized branch is
covered by the marked physical union complement at exactly the
capacity-rule stop, in the same closed bank chart. -/
theorem actual_bank_component_cover {G : (ℚ≥0→ℂ)→Curve}
    (hG : ∀ R : ℝ≥0→ℂ,IsProperCurve R→G (pathCoord R)=completedTrace R ⊤)
    {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hR0 : (R 0).im=0) (hNo : Sec7.Lemma71I.NoCommonArc L R)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} {s : Side} {x : ℝ} (hx : x∈s.ray) (hp : N9_8.ispec c x p)
    (hPaste : Pasted c y p.side) (hthin : SideThin p.side y)
    {C : Chart} (hC : C.IsConformal) (hdom : C.dom=p.dom)
    (hfwd : EqOn C.1 (fun z=>value (InverseOn p.chart (closure half) (pt z))) p.dom)
    {q : ℝ≥0} :
    let Γ := fun u : ℝ=>properParam (p.branch y) u.toNNReal
    let τ := if q=0 then 0 else bankCutStop G s x q
      (fun i=>if i=0 then (⊤,pathCoord L) else (0,0)) (pathCoord R)
    let K := (range L∪R '' {t : ℝ≥0|(t:ℝ≥0∞)≤τ})∩QuantumZipper.H
    let V := C.2.1 '' (QuantumZipper.H\fwdHull (fun u : ℝ=>segDriver Γ u.toNNReal) q)
    (q:ℝ≥0∞)<capLife Γ→V⊆QuantumZipper.H\K ∧
      ∀ z∈V,connectedComponentIn (QuantumZipper.H\K) z⊆V := by
  intro Γ τ K V hql
  have hfollow := hPaste.2.2.2.1 p hp.1 rfl
  obtain ⟨hBs,hB0,hB1,hBsub,-⟩ := N6_6Branch.branch_geometry hp.1 hPaste.2.1 hfollow
  have hB : (p.branch y).Simple ∧ halfChord (p.branch y) := ⟨hBs,hB0,hB1,hBsub⟩
  have hseg := isSegCurve_of_properParam hB
    (branch_real_time_interior_empty hL hR hNo hc hPaste.2.1 hcL hyR hp.1 hfollow hthin)
  have hql' : ENNReal.ofReal (q:ℝ)<capLife Γ := by rw [ENNReal.ofReal_coe_nnreal];exact hql
  obtain ⟨hHull,-⟩ := hseg.fwdHull_segDriver_eq q.coe_nonneg hql'
  let U := capInv Γ q
  have hU : 0≤U := (hseg.capInv_spec q.coe_nonneg hql').1
  have hcF : c.finiteTrace=range L := by rw [hcL,completedTrace_eq_properChord hL,N15_1.chordOf_finiteTrace]
  have hcomp : ∃ z∈QuantumZipper.H\range L,(p.dom:Set ℂ)=connectedComponentIn (QuantumZipper.H\range L) z := by
    have h := hp.1.2.2.2.1
    rw [hcF] at h
    exact h
  have hCH : (p.dom:Set ℂ)⊆QuantumZipper.H := by
    obtain ⟨z,hz,he⟩:=hcomp
    rw [he];exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hψc : ContinuousOn C.1 (p.dom:Set ℂ) := by rw [←hdom];exact hC.differentiableOn_fwd.continuousOn
  have hψH : MapsTo C.1 (p.dom:Set ℂ) QuantumZipper.H := by rw [←hdom];exact fun z hz=>hC.fwd_mem hz
  have hψi : InjOn C.1 (p.dom:Set ℂ) := by rw [←hdom];exact hC.injOn_fwd
  have hArc : IsClosed (Γ '' Icc 0 U) := (isCompact_Icc.image_of_continuousOn (hseg.1.mono Icc_subset_Ici_self)).isClosed
  have hRimg : C.1 '' (R '' {t : ℝ≥0|(t:ℝ≥0∞)≤τ}∩(p.dom:Set ℂ))=Γ '' Icc 0 U∩QuantumZipper.H := by
    by_cases hq : q=0
    · subst q
      have hU0 : U=0 := by dsimp [U];rw [NNReal.coe_zero,←hseg.capClock_zero,hseg.capInv_eq le_rfl]
      have hΓ0 : Γ 0=0 := by dsimp [Γ];simpa using (properParam_proper hB).2
      have hleft : R 0∉(p.dom:Set ℂ) := fun h=>by have hh := hCH h;change 0<(R 0).im at hh;rw [hR0] at hh;exact lt_irrefl _ hh
      have he : {t : ℝ≥0|(t:ℝ≥0∞)≤τ}={0} := by ext t;simp [τ]
      rw [he,hU0,Icc_self,image_singleton,image_singleton,hΓ0]
      simp [hleft,QuantumZipper.H]
    · obtain ⟨κ,hκ,hstop⟩ := bankCutStop_actual hG hL hR hNo hc hcL hyR hx hp hPaste hthin
      obtain ⟨λ,hλ,hchart⟩ := actual_branch_visit_clock_with_image hL hR hNo hc hcL hyR hp.1 hPaste hthin
      have heq : EqOn κ λ (Ici 0) := visit_clock_eqOn (continuousOn_pocket_inverse hp.1) hseg.2.1 hκ hλ
      have hκU : 0≤κ U := hκ.2.2.1.trans (hκ.2.1.monotoneOn (mem_Ici.2 le_rfl) hU hU)
      have hτ : τ=ENNReal.ofReal (κ U) := by
        simp only [τ,hq,if_false]
        exact (hstop q (NNReal.coe_pos.2 (bot_lt_iff_ne_bot.2 hq))).2 hql'
      have hset : {t : ℝ≥0|(t:ℝ≥0∞)≤τ}=Icc 0 (λ U).toNNReal := by
        rw [hτ,heq hU,←ENNReal.ofReal_toNNReal]
        ext t;simp
      rw [hset,(hfwd.mono inter_subset_right).image_eq]
      exact physical_prefix_chart_image hp.1 hB hλ hchart hU
  have h := charted_prefix_component_cover hcomp hψc hψH hψi hArc hRimg
  have hV : V={z∈(p.dom:Set ℂ)|C.1 z∈QuantumZipper.H\fillH (Γ '' Icc 0 U)} := by
    dsimp only [V]
    rw [hHull]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨hdom ▸ hC.inv_mem_dom hw.1,by rw [hC.2.2 w hw.1];exact hw⟩
    · rintro ⟨hz,hw⟩
      exact ⟨C.1 z,hw,hC.inv_fwd (hdom.symm ▸ hz)⟩
  rw [hV]
  exact h

end IGBlueprint.Lib.N3_2
