import IGBlueprint.Lib.N22_1EnergyRange
import IGBlueprint.Lib.N22_1PinnedPlaneSplit
import LQGMetric.Field.MarkovGermVer3F

set_option autoImplicit false
noncomputable section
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
      change φ.1 z*f.1 z=χ.1 z*f.1 z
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
theorem plane_collar_split_of_range (hh : IsNormalizedWPGFF h P)
    {V B C : Opens ℂ} (hVne : (V:Set ℂ).Nonempty)
    (hAdm : ZBAdmissible V) (hBC : Disjoint (B:Set ℂ) (C:Set ℂ))
    {X Y : Set ℂ} {ε : ℝ} (hε : 0<ε)
    (hRange : ∀ v : gradClosure (⊤ : Opens ℂ) (zeroSpace (⊤ : Opens ℂ)),
      (∀ u∈germSpan hh.1 (nbhdO ε (V:Set ℂ)ᶜ),⟪u,cmIso hh.1 ⊤ v⟫=0) →
      cmIso hh.1 ⊤ v∈Set.range (cmIso hh.1 V))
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
    apply hRange v₀
    intro u hu
    rw [hv₀]
    exact (Submodule.mem_orthogonal _ _).1 hwX _ (germSpan_mono hh.1 hX hu)
  obtain ⟨v₁,hv₁⟩ := hIn
  have hEq : cmIso hh.1 V v₁=w := hv₁.trans hv₀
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
    have hχz : (fun w=>1-ψ w-θ w) z=0 := image_eq_zero_of_notMem_tsupport (f:=fun w=>1-ψ w-θ w) fun ht=>Set.disjoint_left.1 hY hzV (hcut ht)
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



/-- The original circle-normalized collar splitting is a special case
of the general range formulation. -/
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
      cmIso hh.1 (V⊓C) v∈(germSpan hh.1 X)ᗮ :=
  plane_collar_split_of_range hh hVne (MarkovAdm.zbAdmissible_of_disjoint_sphere hV)
    hBC hε (fun v hv=>mem_range_cmIso_of_orth_unbdd hh hV hε v hv)
    hX hY α hα hαX hαV hψ hθ hψK hθK hψB hθC hψb hθb hcut hw hwX

end IGBlueprint.Lib.N22_1
