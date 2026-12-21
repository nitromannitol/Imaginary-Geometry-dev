import IGBlueprint.Lib.N30_2ExteriorCutoff
import IGBlueprint.CompactExits
import IGBlueprint.Lib.N22_1PlaneSplit
import SupercriticalConformalCovariance.Markov.GeneralMarkov
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N22_1EnergyRange
import LQGMetric.Field.MarkovGermVer3F

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology Metric TopologicalSpace
namespace IGBlueprint.Lib.N22_1
open IGBlueprint LQGMetric

/-- The open region between two metric neighborhoods of a fixed
compact set is an actual collar window. -/
def collarWindow (K : Set ℂ) (a b : ℝ) : Window :=
  ⟨thickening b K\cthickening a K,isOpen_thickening.sdiff isClosed_cthickening⟩

theorem collarWindow_inside {K : Set ℂ} (hK : IsCompact K) {a b a' b' : ℝ}
    (ha : 0<a) (ha' : a'<a) (hb : b<b') (hb' : 0<b') :
    insideCompactly (collarWindow K a b) (collarWindow K a' b') := by
  have hcl : closure (points (collarWindow K a b))⊆cthickening b K∩(thickening a K)ᶜ := by
    apply closure_minimal _ (isClosed_cthickening.inter isOpen_thickening.isClosed_compl)
    intro z hz
    exact ⟨thickening_subset_cthickening _ _ hz.1,fun h=>hz.2 (thickening_subset_cthickening _ _ h)⟩
  refine ⟨hK.cthickening.of_isClosed_subset isClosed_closure (hcl.trans inter_subset_left),?_⟩
  intro z hz
  have hh := hcl hz
  exact ⟨cthickening_subset_thickening' hb' hb K hh.1,fun h=>hh.2 (cthickening_subset_thickening' ha ha' K h)⟩

theorem collarWindow_disjoint (K : Set ℂ) {a b c d : ℝ} (hbc : b≤c) :
    Disjoint (points (collarWindow K a b)) (points (collarWindow K c d)) := by
  apply Set.disjoint_left.2
  intro z hz hz'
  exact hz'.2 (thickening_subset_cthickening_of_le hbc K hz.1)

/-- The transition of two separated inner and outer smooth cutoffs
is supported entirely in an open collar. Their completed energy
multipliers split the subspace invisible on that collar. -/
theorem exists_collar_cutoffs {K : Set ℂ} (hK : IsCompact K)
    {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) :
    ∃ ψ θ : ℂ→ℝ,
      smooth ψ ∧ smooth θ ∧ HasCompactSupport ψ ∧
      HasCompactSupport (fderiv ℝ ψ) ∧ HasCompactSupport (fderiv ℝ θ) ∧
      (∀ z,0≤ψ z ∧ ψ z≤1) ∧ (∀ z,0≤θ z ∧ θ z≤1) ∧
      tsupport ψ⊆thickening b K ∧ tsupport θ⊆(cthickening c K)ᶜ ∧
      tsupport (fun z=>1-ψ z-θ z)⊆points (collarWindow K a d) ∧
      EqOn ψ 1 (cthickening a K) ∧ EqOn θ 1 (thickening d K)ᶜ := by
  let a' := (a+b)/2
  let c' := (c+d)/2
  have ha' : a<a' := by dsimp [a'];linarith
  have ha'b : a'<b := by dsimp [a'];linarith
  have hc' : c<c' := by dsimp [c'];linarith
  have hc'd : c'<d := by dsimp [c'];linarith
  let B : Window := ⟨thickening b K,isOpen_thickening⟩
  let D : Window := ⟨thickening d K,isOpen_thickening⟩
  obtain ⟨ψ,hψb,hψone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=B)
    (hK.cthickening (r:=a')) (cthickening_subset_thickening' (by linarith) ha'b K)
  obtain ⟨χ,hχb,hχone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=D)
    (hK.cthickening (r:=c')) (cthickening_subset_thickening' (by linarith) hc'd K)
  let θ (z : ℂ) := 1-χ z
  have hθs : smooth θ := contDiff_const.sub χ.contDiff
  have hθgrad : HasCompactSupport (fderiv ℝ θ) := by
    have he : fderiv ℝ θ=fun z=>-(fderiv ℝ (χ:ℂ→ℝ) z) := by
      funext z
      change fderiv ℝ (fun w=>1-χ w) z=_
      rw [fderiv_const_sub (1:ℝ)]
    rw [he]
    exact (χ.hasCompactSupport.fderiv (𝕜:=ℝ)).comp_left (g:=fun L : ℂ→L[ℝ]ℝ=>-L) (by simp)
  have hzθ : tsupport θ⊆(cthickening c K)ᶜ := by
    intro z hz hzC
    have hz' := cthickening_subset_thickening' (by linarith : 0<c') hc' K hzC
    have hnear : ∀ᶠ w in 𝓝 z,w∈thickening c' K := isOpen_thickening.mem_nhds hz'
    have hz0 : θ=ᶠ[𝓝 z] 0 := hnear.mono fun w hw=>by
      change 1-χ w=0
      rw [hχone (thickening_subset_cthickening _ _ hw)]
      simp
    exact (notMem_tsupport_iff_eventuallyEq.2 hz0) hz
  have he : (fun z=>1-ψ z-θ z)=(fun z=>χ z-ψ z) := by funext z;dsimp [θ];ring
  have hcut : tsupport (fun z=>1-ψ z-θ z)⊆points (collarWindow K a d) := by
    rw [he]
    intro z hz
    refine ⟨?_,?_⟩
    · have hs : tsupport (fun z=>χ z-ψ z)⊆tsupport χ∪tsupport ψ := by
        apply closure_minimal _ ((isClosed_tsupport χ).union (isClosed_tsupport ψ))
        intro w hw
        by_contra hn
        have h1 : w∉tsupport χ := fun h=>hn (Or.inl h)
        have h2 : w∉tsupport ψ := fun h=>hn (Or.inr h)
        exact hw (by simp [image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2])
      exact (union_subset χ.tsupport_subset (ψ.tsupport_subset.trans (thickening_mono (by linarith : b≤d) K))) (hs hz)
    · intro hza
      have hz' := cthickening_subset_thickening' (by linarith : 0<a') ha' K hza
      have hnear : ∀ᶠ w in 𝓝 z,w∈thickening a' K := isOpen_thickening.mem_nhds hz'
      have hzero : (fun z=>χ z-ψ z)=ᶠ[𝓝 z] 0 := by
        filter_upwards [hnear] with w hw
        have hw1 := thickening_subset_cthickening _ _ hw
        rw [hψone hw1,hχone ((cthickening_mono (by linarith : a'≤c') K) hw1)]
        simp
      exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hz
  refine ⟨ψ,θ,ψ.contDiff,hθs,ψ.hasCompactSupport,ψ.hasCompactSupport.fderiv (𝕜:=ℝ), hθgrad,
    hψb,fun z=>⟨sub_nonneg.2 (hχb z).2,sub_le_self _ (hχb z).1⟩,
    ψ.tsupport_subset,hzθ,hcut,fun z hz=>hψone ((cthickening_mono ha'.le K) hz),?_⟩
  intro z hz
  change 1-χ z=1
  rw [show χ z=0 from image_eq_zero_of_notMem_tsupport fun hs=>hz (χ.tsupport_subset hs),sub_zero]

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real Classical ENNReal
open LQGMetric LQGMetric.MarkovGerm
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2

/-- A test with its mass removed against the fixed pin. -/
def pinZeroTest (α : PlaneTest) (hα : mass α=1) (φ : PlaneTest) : TestC0 :=
  ⟨φ-mass φ • α,by
    change ∫ z,φ z-mass φ*α z=0
    rw [integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      ((α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport).const_mul _),integral_const_mul]
    change mass φ-mass φ*mass α=0
    rw [hα,mul_one,sub_self]⟩

/-- Pinning the plane field by a unit-mass test disjoint from an
arbitrary admissible domain makes its actual zero-boundary extension
independent of the entire pinned harmonic remainder. This includes
unbounded exterior domains. -/
theorem exists_pinned_plane_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {V : Window} (hV : ZBAdmissible V) (α : PlaneTest) (hα : mass α=1)
    (hαV : tsupport α⊆(closure (points V))ᶜ) :
    ∃ (Z R : Ω→PlaneField),
      Measurable Z ∧ Measurable R ∧
      IsWholePlaneGFF (fun ω=>shift (h ω) (-h ω α)) P ∧
      IsZeroBoundaryGFF V (fun ω=>restrictTo V (Z ω)) P ∧
      (∀ ω,restrictTo ⟨(closure (points V))ᶜ,isClosed_closure.isOpen_compl⟩ (Z ω)=0) ∧
      IndepFun Z R P ∧ (∀ᵐ ω∂P,HarmonicDist (R ω) (points V)) ∧
      ∀ ω,shift (h ω) (-h ω α)=Z ω+R ω := by
  obtain ⟨Z,M,hZm,hZae,hZsupp,hZg,hMm,hMh,hInd⟩ :=
    SupercriticalConformalCovariance.Markov.exists_joint_markov_general hh hV
  let V' : Opens ℂ := ⟨(closure (points V))ᶜ,isClosed_closure.isOpen_compl⟩
  let α' : Test V' := ⟨α,α.contDiff,α.hasCompactSupport,hαV⟩
  have hZ0 (ω : Ω) : Z ω α=0 := by
    have h := congrArg (fun T : Fld V'=>T α') (hZsupp ω)
    change Z ω (extC V' α')=0 at h
    have he : extC V' α'=α := by
      ext z
      rw [coe_extC]
      rfl
    rwa [he] at h
  let g (ω : Ω) := shift (h ω) (-h ω α)
  let R (ω : Ω) := g ω-Z ω
  have hg : Measurable g := by
    apply measurable_distOn_iff.2
    intro φ
    simp only [g,shift_apply_window]
    exact ((measurable_distOn_apply φ).comp hh.measurable).add
      (((measurable_distOn_apply α).comp hh.measurable).neg.mul_const _)
  have hRm : Measurable R := measurable_distOn_iff.2 fun φ=>
    ((measurable_distOn_apply φ).comp hg).sub ((measurable_distOn_apply φ).comp hZm)
  have hg0 (φ : TestC0) (ω : Ω) : g ω φ.1=h ω φ.1 := by
    simp only [g,shift_apply_window]
    change h ω φ.1+(-h ω α)*mass φ.1=_
    rw [show mass φ.1=0 from φ.2,mul_zero,add_zero]
  have hgG : IsWholePlaneGFF g P := by
    refine ⟨hg,?_,?_,?_⟩
    · rw [show (fun (φ : TestC0) ω=>g ω φ.1)=(fun φ ω=>h ω φ.1) from funext fun φ=>funext fun ω=>hg0 φ ω]
      exact hh.gaussian
    · intro φ
      simp_rw [hg0];exact hh.centered φ
    · intro φ ψ
      simp_rw [hg0];exact hh.covariance_eq φ ψ
  let L (f : TestC0→ℝ) (φ : PlaneTest) := f (pinZeroTest α hα φ)
  have hL : Measurable L := measurable_pi_iff.2 fun φ=>measurable_pi_apply _
  have he1 : L∘(fun ω (φ : TestC0)=>Z ω φ.1)=fun ω φ=>Z ω φ := by
    funext ω φ
    change Z ω (φ-mass φ • α)=Z ω φ
    rw [map_sub,map_smul,smul_eq_mul,hZ0,mul_zero,sub_zero]
  have he2 : L∘(fun ω (φ : TestC0)=>h ω φ.1-Z ω φ.1)=fun ω φ=>R ω φ := by
    funext ω φ
    change h ω (φ-mass φ • α)-Z ω (φ-mass φ • α)=g ω φ-Z ω φ
    rw [show g ω φ=h ω φ+(-h ω α)*mass φ from shift_apply_window _ _ _,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hZ0]
    ring
  have hZR' := hInd.comp hL hL
  rw [he1,he2] at hZR'
  have hZR : IndepFun Z R P := by
    rw [IndepFun_iff_Indep] at hZR' ⊢
    simp only [DistOn.measurableSpace,MeasurableSpace.comap_comp]
    exact hZR'
  have hRh : ∀ᵐ ω∂P,HarmonicDist (R ω) (points V) := by
    filter_upwards [hMh] with ω hω
    refine ⟨fun z=>M ω z-h ω α,fun z hz=>(hω.1 z hz).sub (InnerProductSpace.harmonicAt_const _),?_⟩
    intro φ hφ
    let φ' : Test V := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    have hTest := hω.2 φ'
    change (h ω-Z ω) (extC V φ')=∫ x,M ω x*φ' x at hTest
    have he : extC V φ'=φ := by ext z;rw [coe_extC];rfl
    rw [he] at hTest
    change h ω φ-Z ω φ=∫ x,M ω x*φ x at hTest
    change g ω φ-Z ω φ=_
    simp only [g,shift_apply_window]
    have hi : Integrable (fun z=>M ω z*φ z) := integrable_mul_test (continuousOn_of_harmonic hω.1) φ'
    rw [show h ω φ+(-h ω α)*mass φ-Z ω φ=(h ω φ-Z ω φ)-(h ω α)*mass φ by ring,hTest]
    unfold mass
    rw [←integral_const_mul,←integral_sub hi ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by ring
  refine ⟨Z,R,hZm,hRm,hgG,hZg,hZsupp,hZR,hRh,?_⟩
  intro ω
  change g ω=Z ω+(g ω-Z ω)
  abel

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Metric Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2MultiplierRiesz N30_2CompletedMultiplier
open LQGMetric.MarkovGermVer LQGMetric.Blueprint

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω→DistC}

/-- The whole-plane Cameron--Martin isometry commutes with the genuine
completed isometric subdomain inclusion. -/
theorem cmIso_inclEnergy (hh : IsWholePlaneGFF h P) {U A : Opens ℂ} (hAU : A≤U)
    (v : gradClosure A (zeroSpace A)) :
    cmIso hh U (inclEnergy hAU v)=cmIso hh A v := by
  refine (denseRange_gradLin A).induction_on v
    (isClosed_eq ((cmIso hh U).continuous.comp (inclEnergy hAU).continuous) (cmIso hh A).continuous) fun f=>?_
  rw [inclEnergy_gradLin,cmIso_gradLin,cmIso_gradLin]
  rfl

/-- A supported whole-plane energy pairs only with the values of a
mean-zero test on its own subdomain. -/
theorem cmIso_inner_pair_congr (hh : IsWholePlaneGFF h P) {A : Opens ℂ}
    (φ χ : TestC0) (he : EqOn φ.1 χ.1 (A:Set ℂ)) (v : gradClosure A (zeroSpace A)) :
    ⟪(memLp_pair hh φ).toLp _,cmIso hh A v⟫=⟪(memLp_pair hh χ).toLp _,cmIso hh A v⟫ := by
  refine (denseRange_gradLin A).induction_on v ?_ fun f=>?_
  · exact isClosed_eq (continuous_const.inner (cmIso hh A).continuous)
      (continuous_const.inner (cmIso hh A).continuous)
  · rw [real_inner_comm _ ((memLp_pair hh φ).toLp _),
      real_inner_comm _ ((memLp_pair hh χ).toLp _),inner_cmIso_gradLin,inner_cmIso_gradLin]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      by_cases hz : z∈(A:Set ℂ)
      · rw [he hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun hz'=>hz (f.2.2.2 hz')),mul_zero,mul_zero]

theorem cmIso_inner_pair_zero (hh : IsWholePlaneGFF h P) {A : Opens ℂ}
    (φ : TestC0) (he : EqOn φ.1 (fun _=>0) (A:Set ℂ)) (v : gradClosure A (zeroSpace A)) :
    ⟪(memLp_pair hh φ).toLp _,cmIso hh A v⟫=0 := by
  refine (denseRange_gradLin A).induction_on v
    (isClosed_eq (continuous_const.inner (cmIso hh A).continuous) continuous_const) fun f=>?_
  rw [real_inner_comm,inner_cmIso_gradLin]
  have hz (z : ℂ) : φ.1 z*f.1 z=0 := by
    by_cases hz : z∈(A:Set ℂ)
    · rw [he hz,zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun hz'=>hz (f.2.2.2 hz')),mul_zero]
  simp [hz]

/-- The plane subspace orthogonal to the observed collar splits into
inner and outer zero-boundary energies, and each component is itself
orthogonal to the observations. The thinner excluded collar makes
the already-proved unbounded germ-range theorem applicable. -/
theorem plane_collar_split (hh : IsNormalizedWPGFF h P)
    {V B C : Opens ℂ} (hVne : (V:Set ℂ).Nonempty)
    (hV : Disjoint (V:Set ℂ) (sphere (0:ℂ) 1)) (hBC : Disjoint (B:Set ℂ) (C:Set ℂ))
    {X Y : Set ℂ} {ε : ℝ} (hε : 0<ε)
    (hX : (nbhdO ε (V:Set ℂ)ᶜ : Set ℂ)⊆X) (hY : Disjoint (V:Set ℂ) Y)
    (α : PlaneTest) (hα : mass α=1) (hαX : tsupport α⊆X)
    (hαV : Disjoint (tsupport α) (V:Set ℂ))
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hψB : tsupport ψ⊆(B:Set ℂ)) (hθC : tsupport θ⊆(C:Set ℂ))
    (hψb : ∀ z,|ψ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Y)
    {w : Lp ℝ 2 P} (hw : w∈gaussSpace (pairProc h) (memLp_pair hh.1))
    (hwX : w∈(germSpan hh.1 X)ᗮ) :
    ∃ u : gradClosure (V⊓B : Opens ℂ) (zeroSpace (V⊓B : Opens ℂ)),
      ∃ v : gradClosure (V⊓C : Opens ℂ) (zeroSpace (V⊓C : Opens ℂ)),
      w=cmIso hh.1 (V⊓B) u+cmIso hh.1 (V⊓C) v ∧
      cmIso hh.1 (V⊓B) u∈(germSpan hh.1 X)ᗮ ∧
      cmIso hh.1 (V⊓C) v∈(germSpan hh.1 X)ᗮ := by
  let A := V⊓B
  let D := V⊓C
  obtain ⟨v₀,hv₀⟩ := gaussSpace_le_range_cmIso_top hh.1 (pair_mem_range_cmIso_top hh.1) hw
  have hIn : cmIso hh.1 ⊤ v₀∈Set.range (cmIso hh.1 V) := by
    apply mem_range_cmIso_of_orth_unbdd hh hV hε v₀
    intro u hu
    rw [hv₀]
    exact (Submodule.mem_orthogonal _ _).1 hwX _ (germSpan_mono hh.1 hX hu)
  obtain ⟨v₁,hv₁⟩ := hIn
  have hEq : cmIso hh.1 V v₁=w := hv₁.trans hv₀
  have hAdm := MarkovAdm.zbAdmissible_of_disjoint_sphere hV
  have hNull (φ : Test V) (hφ : tsupport φ⊆Y) : ⟪testVector φ,v₁⟫=0 := by
    have he : φ=0 := by
      ext z
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact Set.disjoint_left.1 hY (φ.tsupport_subset hz) (hφ hz)
    change energyDist hVne hAdm v₁ φ=0
    rw [he,map_zero]
  obtain ⟨u₀,hu₀,v₂,hv₂,he,_⟩ := energy_split_of_collar hVne hAdm
    hψ hθ hψK hθK zero_le_one zero_le_one hψb hθb hψB hθC hcut hNull
  have hSA : supportedEnergy V (B:Set ℂ)=supportedEnergy V (A:Set ℂ) := by
    unfold supportedEnergy
    have h : (V:Set ℂ)∩(B:Set ℂ)=(V:Set ℂ)∩(A:Set ℂ) := by ext z;simp [A,and_assoc]
    rw [h]
  have hSD : supportedEnergy V (C:Set ℂ)=supportedEnergy V (D:Set ℂ) := by
    unfold supportedEnergy
    have h : (V:Set ℂ)∩(C:Set ℂ)=(V:Set ℂ)∩(D:Set ℂ) := by ext z;simp [D,and_assoc]
    rw [h]
  rw [hSA,supportedEnergy_eq_range (inf_le_left : A≤V)] at hu₀
  rw [hSD,supportedEnergy_eq_range (inf_le_left : D≤V)] at hv₂
  obtain ⟨u,hu⟩ := hu₀
  obtain ⟨v,hv⟩ := hv₂
  have hsum : w=cmIso hh.1 A u+cmIso hh.1 D v := by
    rw [←hEq,he,←hu,←hv,map_add]
    change cmIso hh.1 V (inclEnergy (inf_le_left : A≤V) u)+cmIso hh.1 V (inclEnergy (inf_le_left : D≤V) v)=_
    rw [cmIso_inclEnergy hh.1,cmIso_inclEnergy hh.1]
  have honeψ : EqOn ψ (fun _=>1) (A:Set ℂ) := by
    intro z hz
    have hzV : z∈(V:Set ℂ) := hz.1
    have hzB : z∈(B:Set ℂ) := hz.2
    have hθz : θ z=0 := image_eq_zero_of_notMem_tsupport fun ht=>Set.disjoint_left.1 hBC hzB (hθC ht)
    have hχz : (fun w=>1-ψ w-θ w) z=0 := image_eq_zero_of_notMem_tsupport fun ht=>Set.disjoint_left.1 hY hzV (hcut ht)
    linarith
  have hzeroψ : EqOn ψ (fun _=>0) (D:Set ℂ) := fun z hz=>
    image_eq_zero_of_notMem_tsupport fun ht=>Set.disjoint_left.1 hBC (hψB ht) hz.2
  have hGen (φ : TestC0) (hφ : tsupport (φ.1:ℂ→ℝ)⊆X) :
      ⟪(memLp_pair hh.1 φ).toLp _,cmIso hh.1 A u⟫=0 := by
    let χ := pinZeroTest α hα (cutoffTest ψ hψ φ.1)
    have hχ : tsupport (χ.1:ℂ→ℝ)⊆X := by
      have hS : tsupport (χ.1:ℂ→ℝ)⊆tsupport (φ.1:ℂ→ℝ)∪tsupport α := by
        apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
        intro z hz
        by_contra hn
        have h1 : z∉tsupport (φ.1:ℂ→ℝ) := fun h=>hn (Or.inl h)
        have h2 : z∉tsupport α := fun h=>hn (Or.inr h)
        exact hz (by
          change ψ z*φ.1 z-mass (cutoffTest ψ hψ φ.1)*α z=0
          rw [image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2,mul_zero,mul_zero,sub_zero])
      exact hS.trans (union_subset hφ hαX)
    have hp := (Submodule.mem_orthogonal _ _).1 hwX _ (toLp_mem_germSpan hh.1 χ hχ)
    rw [hsum,inner_add_right] at hp
    have hχA : EqOn χ.1 φ.1 (A:Set ℂ) := by
      intro z hz
      change ψ z*φ.1 z-mass (cutoffTest ψ hψ φ.1)*α z=φ.1 z
      rw [honeψ hz,image_eq_zero_of_notMem_tsupport (fun ht=>Set.disjoint_left.1 hαV ht hz.1),mul_zero,sub_zero,one_mul]
    have hχD : EqOn χ.1 (fun _=>0) (D:Set ℂ) := by
      intro z hz
      change ψ z*φ.1 z-mass (cutoffTest ψ hψ φ.1)*α z=0
      rw [hzeroψ hz,image_eq_zero_of_notMem_tsupport (fun ht=>Set.disjoint_left.1 hαV ht hz.1),mul_zero,zero_mul,sub_zero]
    rwa [cmIso_inner_pair_congr hh.1 χ φ hχA,cmIso_inner_pair_zero hh.1 χ hχD,add_zero] at hp
  have hUorth : cmIso hh.1 A u∈(germSpan hh.1 X)ᗮ := by
    have hle : germSpan hh.1 X≤(ℝ ∙ cmIso hh.1 A u)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      rotate_left
      · exact Submodule.isClosed_orthogonal _
      apply Submodule.span_le.2
      rintro _ ⟨φ,hφ,rfl⟩
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).2 (hGen φ hφ)
    exact (Submodule.mem_orthogonal _ _).2 fun z hz=>(Submodule.mem_orthogonal_singleton_iff_inner_left).1 (hle hz)
  refine ⟨u,v,hsum,hUorth,?_⟩
  rw [show cmIso hh.1 D v=w-cmIso hh.1 A u by rw [hsum,add_sub_cancel_left]] 
  exact Submodule.sub_mem _ hwX hUorth

end IGBlueprint.Lib.N22_1
end
