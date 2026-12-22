import IGBlueprint.Lib.N28_1_BankOutcome
import IGBlueprint.Lib.N20_1InteriorLaw
import IGBlueprint.Lib.N21_3

/-! Reflection of the same one-force Brownian construction gives the
actual short-window geometry on both orientations of the radial path. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N28_1BankMirror
open N23_1 OneRad OneLaw OneUnique RadTransfer LbFin
open N20_2 N28_1BankOutcome N28_1BankMesh

/-- The mirrored driver and reflected gap have the actual cleared
window records, on one common conull event of the original law. -/
theorem ae_mirror_window {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2<ρ)
    (hx : x∈Icc 0 (2*π)) :
    ∀ᵐ r∂OneRadial q ρ μ w x,RationalWindowFull (fun t=>-r.W t) (fun t=>2*π-r.oneGap t) := by
  obtain ⟨P,hP,hB,hB0⟩ := exists_wiener
  letI := hP
  let B' : ℝ≥0→QuantumZipper.RS.CPath→ℝ := fun t f=>-canonBM0 t f
  let x' := 2*π-x
  have hx' : x'∈Icc 0 (2*π) := ⟨by dsimp [x'];linarith [hx.2],by dsimp [x'];linarith [hx.1]⟩
  have hBm := measurable_canonBM0
  have hBc := continuous_canonBM0
  have hB' : IsBrownianReal B' P := hB.neg
  have hBm' : ∀ t,Measurable (B' t) := fun t=>(hBm t).neg
  have hBc' : ∀ f,Continuous (B' · f) := fun f=>(hBc f).neg
  have hB0' : ∀ f,B' 0 f=0 := fun f=>by simp [B',canonBM0_zero]
  have hG1 : ∀ᵐ f∂P,f∈Gd q ρ μ x canonBM0 P := by
    rw [ae_iff];exact measure_compl_Gd hB hBm hBc hρ hx
  have hG2 : ∀ᵐ f∂P,f∈Gd q ρ (-μ) x' B' P := by
    rw [ae_iff];exact measure_compl_Gd hB' hBm' hBc' hρ hx'
  have hWin : ∀ᵐ f∂P,RationalWindowFull (radProc q ρ (-μ) (-w) x' B' f).W
      (radProc q ρ (-μ) (-w) x' B' f).oneGap := by
    have h := ae_radial_window_geometry_full (μ:=-μ) (w:=-w) hq hρ hx'
    rw [OneRadial,radial_eq_map hρ hx' hB' hBm' hBc' hB0'] at h
    have e : ∀ (r : Radial) (s : ℝ≥0),RadSew.shiftW r.oneGap s=fun t=>r.V 0 (s+t)-r.W (s+t) := fun _ _=>rfl
    have e' : ∀ (r : Radial) (s : ℝ≥0),r.W s+r.oneGap s=r.V 0 s := fun _ _=>add_sub_cancel _ _
    refine ae_of_ae_map (measurable_radProc hBm' hBc' hρ).aemeasurable (p:=fun r : Radial=>RationalWindowFull r.W r.oneGap) ?_
    filter_upwards [h] with r hr
    simp only [RationalWindowFull,e,e']
    exact hr
  apply ae_radial_of_ae hq.1 hρ hx hB hB0
  filter_upwards [hG1,hG2,hWin] with f hf1 hf2 hWin
  have g1 := goodGap_of_mem (P:=P) (μ:=μ) hBc hρ hf1
  have g2 := goodGap_of_mem (P:=P) (μ:=-μ) hBc' hρ hf2
  have g1' : GoodGap q ρ (-μ) x' (B' · f) (fun t=>2*π-gapPath q ρ μ x canonBM0 f t) := goodGap_reflect g1
  have e1 := gapEq_of_goodGap g1' (hB0' f)
  have e2 := gapEq_of_goodGap g2 (hB0' f)
  have hcon := GapContraction.gapContraction q ρ (-μ) hρ.le _ _ _ e1 e2
  have z1 := goodGap_zero g1' (hB0' f)
  have z2 := goodGap_zero g2 (hB0' f)
  have hGeq : gapPath q ρ (-μ) x' B' f=fun t=>2*π-gapPath q ρ μ x canonBM0 f t := by
    funext t
    have h := hcon 0 t bot_le
    rw [z1,z2,sub_self,abs_zero,mul_zero] at h
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 h)).symm
  rw [radProc_of_mem hf2,hGeq] at hWin
  rw [radProc_of_mem hf1]
  let G := gapPath q ρ μ x canonBM0 f
  have hW : (build (-w) x' (fun t=>2*π-G t)).W=fun t=>-(build w x G).W t := by
    funext t
    change -w+x'+cotInt (fun u=>2*π-G u) t-(2*π-G t)=-(w+x+cotInt G t-G t)
    rw [cotInt_reflect]
    dsimp [x'];ring
  have hg' : (build (-w) x' (fun t=>2*π-G t)).oneGap=fun t=>2*π-(build w x G).oneGap t := by
    funext t
    rw [N20_1G.oneGap_build,N20_1G.oneGap_build]
  change RationalWindowFull (build (-w) x' (fun t=>2*π-G t)).W
    (build (-w) x' (fun t=>2*π-G t)).oneGap at hWin
  rwa [hW,hg'] at hWin

/-- The exact initial gap of every ordinary one-force launch. -/
theorem ae_initial_gap {q ρ μ w x : ℝ} (hq : 0<q) (hρ : -2<ρ) (hx : x∈Icc 0 (2*π)) :
    ∀ᵐ r∂OneRadial q ρ μ w x,r.oneGap 0=x := by
  obtain ⟨P,hP,hB,hB0⟩ := exists_wiener
  letI := hP
  apply ae_radial_of_ae hq hρ hx hB hB0
  have hG : ∀ᵐ f∂P,f∈Gd q ρ μ x canonBM0 P := by
    rw [ae_iff];exact measure_compl_Gd hB measurable_canonBM0 continuous_canonBM0 hρ hx
  filter_upwards [hG] with f hf
  have hg := goodGap_of_mem (P:=P) (μ:=μ) continuous_canonBM0 hρ hf
  rw [radProc_of_mem hf,N20_1G.oneGap_build]
  exact goodGap_zero hg (canonBM0_zero f)

/-- At a rational separated horizon which is simple, the actual
one-force path with its force initially at an endpoint retains the
opposite bank, in the required orientation. -/
theorem ae_bank_outcome {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2<ρ)
    (hx : x=0∨x=2*π) :
    ∀ᵐ r∂OneRadial q ρ μ w x,∀ (t : ℚ),0<t→
      InjOn r.tip (Icc 0 (t:ℝ).toNNReal)→ r.oneGap (t:ℝ).toNNReal∈Ioo 0 (2*π)→
      BankOutcome r.W (if x=0 then .right else .left) (t:ℝ).toNNReal := by
  have hx' : x∈Icc 0 (2*π) := by rcases hx with rfl|rfl <;> constructor <;> linarith [Real.pi_pos]
  filter_upwards [N20_1G.good (μ:=μ) (w:=w) hq.1 hρ hx',N20_1.ae_force_regularity (μ:=μ) (w:=w) hq.1 hρ hx',
    ae_radial_window_geometry_full (μ:=μ) (w:=w) hq hρ hx',ae_mirror_window (μ:=μ) (w:=w) hq hρ hx',
    ae_initial_gap (μ:=μ) (w:=w) hq.1 hρ hx'] with r hr hforce hwin hmir h0
  have hg (t : ℝ≥0) := hr.2.1.2 t (by rw [hr.1];exact ENNReal.coe_lt_top)
  have hocc : ∀ t,noCollisionTime r.oneGap t := fun t=>(hforce.2.2 t).1
  have e : ∀ (r : Radial) (s : ℝ≥0),RadSew.shiftW r.oneGap s=fun t=>r.V 0 (s+t)-r.W (s+t) := fun _ _=>rfl
  have e' : ∀ (r : Radial) (s : ℝ≥0),r.W s+r.oneGap s=r.V 0 s := fun _ _=>add_sub_cancel _ _
  have hfull : RationalWindowFull r.W r.oneGap := by
    simp only [RationalWindowFull,e,e']
    exact hwin
  intro t ht hI hsep
  let T := (t:ℝ).toNNReal
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hT : (T:ℝ)=t := Real.coe_toNNReal _ ht'.le
  rcases hx with hx0|hx2
  · rw [if_pos hx0]
    exact right_outcome (hg T) (hg 0)
      (bank_at_rational hr.2.2.1 hforce.2.1 hg hocc hr.2.2.2 (h0.trans hx0) (hfull.local hr.2.2.1) hI t ht (by rw [hT]) hsep)
  · rw [if_neg (by rw [hx2];positivity : x≠0)]
    let V : Angle := fun u=>-r.W u
    let g : Angle := fun u=>2*π-r.oneGap u
    have hVc : Continuous V := hr.2.2.1.neg
    have hgc : Continuous g := continuous_const.sub hforce.2.1
    have hgen' (u : ℝ≥0) : diskGenerated V u := diskGenerated_neg hr.2.2.1 (fun v _=>hg v) le_rfl
    have hI' : InjOn (radialTip V) (Icc 0 T) := by
      intro u hu v hv he
      rw [N20_2.radialTip_neg (hg u) (hgen' u),N20_2.radialTip_neg (hg v) (hgen' v)] at he
      exact hI hu hv (Complex.conjCLE.injective he)
    have hgap' (u : ℝ≥0) : g u∈Icc 0 (2*π) := ⟨by dsimp [g];linarith [(hr.2.2.2 u).2],by dsimp [g];linarith [(hr.2.2.2 u).1]⟩
    have hg0 : g 0=0 := by simp [g,h0,hx2]
    have hsep' : g T∈Ioo 0 (2*π) := ⟨by dsimp [g];linarith [hsep.2],by dsimp [g];linarith [hsep.1]⟩
    have hb := bank_at_rational hVc hgc hgen' (fun u=>N21_3.noCollisionTime_reflect (hocc u)) hgap' hg0
      (hmir.local hVc) hI' t ht (by rw [hT]) hsep'
    exact left_outcome_of_reflection hr.2.2.1 (fun u _=>hg u) (right_outcome (hgen' T) (hgen' 0) hb)

end IGBlueprint.Lib.N28_1BankMirror
