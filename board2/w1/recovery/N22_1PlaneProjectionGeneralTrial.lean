import IGBlueprint.Lib.N22_1PlaneLocalProjection
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2MultiplierRiesz N30_2CompletedMultiplier LQGMetric.MarkovGermVer LQGMetric.Blueprint
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→DistC}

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




end IGBlueprint.Lib.N22_1
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
open InteractingSLE.GFF LQGMetric.Blueprint
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2MultiplierRiesz N30_2CompletedMultiplier

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω→PlaneField}

/-- The Gaussian pairing of a plane mean-zero test supported in a proper
common domain agrees with the actual local Dirichlet test pairing. -/
theorem cmIso_inner_localTest_trial (hh : IsWholePlaneGFF h P) {A : Window}
    (hA : ZBAdmissible A) (hAne : (points A).Nonempty) (φ : TestC0)
    (hφ : tsupport φ.1⊆points A) (v : gradClosure A (zeroSpace A)) :
    ⟪(memLp_pair hh φ).toLp _,cmIso hh A v⟫=⟪testVector (⟨φ.1,φ.1.contDiff,φ.1.hasCompactSupport,hφ⟩ : Test A),v⟫ := by
  let ψ : Test A := ⟨φ.1,φ.1.contDiff,φ.1.hasCompactSupport,hφ⟩
  refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (cmIso hh A).continuous) (continuous_const.inner continuous_id)
  · rw [real_inner_comm _ ((memLp_pair hh φ).toLp _),inner_cmIso_gradLin]
    change ∫ z,φ.1 z*f.1 z=⟪zbRiesz A ψ,gradFeat A f⟫
    rw [inner_zbRiesz_gradFeat hA (exists_pos_energy_zeroSpace_m7d A.isOpen hAne) ψ f.2]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by change φ.1 z*f.1 z=f.1 z*φ.1 z;ring

/-- For any Gaussian coordinate orthogonal to the outer side, its
plane collar residual is exactly the same projected supported energy
in a common proper interior. -/
theorem plane_local_residual_transport_of_range (hh : IsNormalizedWPGFF h P)
    {V B C A : Window} (hVne : (points V).Nonempty)
    (hAdm : ZBAdmissible V)
    (hBC : Disjoint (points B) (points C))
    (hA : ZBAdmissible A) (hAne : (points A).Nonempty) (hBA : B≤A)
    {X Y : Set ℂ} {ε : ℝ} (hε : 0<ε)
    (hXA : X⊆points A)
    (hRange : ∀ v : gradClosure (⊤ : Window) (zeroSpace (⊤ : Window)),
      (∀ u∈germSpan hh.1 (nbhdO ε (points V)ᶜ),⟪u,cmIso hh.1 ⊤ v⟫=0) →
      cmIso hh.1 ⊤ v∈Set.range (cmIso hh.1 V))
    (hX : (nbhdO ε (points V)ᶜ : Set ℂ)⊆X) (hY : Disjoint (points V) Y)
    (α : PlaneTest) (hα : mass α=1) (hαX : tsupport α⊆X)
    (hαV : Disjoint (tsupport α) (points V))
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆points C)
    (hψb : ∀ z,|ψ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Y)
    (f : Lp ℝ 2 P) (hf : f∈gaussSpace (pairProc h) (memLp_pair hh.1))
    (q : gradClosure A (zeroSpace A))
    (hpair : ∀ x : gradClosure A (zeroSpace A),⟪f,cmIso hh.1 A x⟫=⟪q,x⟫)
    (hOuter : ∀ v : gradClosure (V⊓C : Window) (zeroSpace (V⊓C : Window)),⟪f,cmIso hh.1 (V⊓C) v⟫=0) :
    let S := collarNull A X ⊓ supportedEnergy A (points B)
    let T := gaussSpace (pairProc h) (memLp_pair hh.1) ⊓ (germSpan hh.1 X)ᗮ
    letI : CompleteSpace ↥S := (isClosed_collarNull A X |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
    letI : CompleteSpace ↥T := ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)).completeSpace_coe
    T.starProjection f=cmIso hh.1 A (S.starProjection q) := by
  intro S T
  letI : CompleteSpace ↥S := (isClosed_collarNull A X |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  letI : CompleteSpace ↥T := ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)).completeSpace_coe
  have hIA : V⊓B≤A := inf_le_right.trans hBA
  have hIB : V⊓B≤B := inf_le_right
  have hαA : tsupport α⊆points A := hαX.trans hXA
  let αA : Test A := ⟨α,α.contDiff,α.hasCompactSupport,hαA⟩
  have hIncl (u : gradClosure (V⊓B : Window) (zeroSpace (V⊓B : Window))) :
      inclEnergy hIA u∈supportedEnergy A (points B) := by
    have hu : inclEnergy hIA u∈supportedEnergy A (points (V⊓B)) := by
      change inclEnergy hIA u∈supportedEnergy A ((V⊓B : Window):Set ℂ)
      rw [supportedEnergy_eq_range hIA]
      exact ⟨u,rfl⟩
    exact Submodule.topologicalClosure_mono (by rintro _ ⟨g,hg,rfl⟩;exact ⟨g,⟨hg.1,hg.2.1,hg.2.2.trans (inter_subset_inter_right _ hIB)⟩,rfl⟩) hu
  have hPin (u : gradClosure (V⊓B : Window) (zeroSpace (V⊓B : Window))) :
      ⟪testVector αA,inclEnergy hIA u⟫=0 := by
    have hS : Disjoint (tsupport αA) (points (V⊓B : Window)) := hαV.mono_right inf_le_left
    apply testVector_inner_supported_zero hAne hA αA hS
    change inclEnergy hIA u∈supportedEnergy A ((V⊓B : Window):Set ℂ)
    rw [supportedEnergy_eq_range hIA]
    exact ⟨u,rfl⟩
  have hLocal (u : gradClosure A (zeroSpace A)) (hu : u∈collarNull A X) :
      cmIso hh.1 A u∈(germSpan hh.1 X)ᗮ := by
    have hle : germSpan hh.1 X≤(ℝ ∙ cmIso hh.1 A u)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.2
        rintro _ ⟨φ,hφ,rfl⟩
        apply (Submodule.mem_orthogonal_singleton_iff_inner_left).2
        rw [cmIso_inner_localTest_trial hh.1 hA hAne φ (hφ.trans hXA)]
        exact (mem_collarNull.1 hu) _ hφ
      · exact Submodule.isClosed_orthogonal _
    exact (Submodule.mem_orthogonal _ _).2 fun z hz=>(Submodule.mem_orthogonal_singleton_iff_inner_left).1 (hle hz)
  refine projection_transport (cmIso hh.1 A) S T hpair ?_ ?_
  · intro x hx
    exact ⟨cmIso_mem_gaussSpace hh.1 A x,hLocal x hx.1⟩
  · intro y hy
    obtain ⟨u,v,hyuv,hu,hv⟩ := plane_collar_split_of_range hh hVne hAdm hBC hε hRange hX hY α hα hαX hαV
      hψ hθ hψK hθK hψB hθC hψb hθb hcut hy.1 hy.2
    let x := inclEnergy hIA u
    have hx : x∈S := by
      refine ⟨mem_collarNull.2 ?_,hIncl u⟩
      intro φ hφ
      let fφ : PlaneTest := LQGMetric.MarkovGerm.extC A φ
      let χ := pinZeroTest α hα fφ
      have hχ : tsupport χ.1⊆X := by
        have hφ' : tsupport fφ⊆X := by
          change tsupport (⇑(LQGMetric.MarkovGerm.extC A φ))⊆X
          rw [LQGMetric.MarkovGerm.coe_extC φ]
          exact hφ
        change tsupport (fun z=>fφ z-mass fφ*α z)⊆X
        apply (tsupport_sub (⇑fφ) (fun z=>mass fφ*α z)).trans
        exact union_subset hφ' ((tsupport_smul_subset_right (fun _ : ℂ=>mass fφ) (⇑α)).trans hαX)
      have hZ := (Submodule.mem_orthogonal _ _).1 hu _ (toLp_mem_germSpan hh.1 χ hχ)
      rw [←cmIso_inclEnergy hh.1 hIA u,cmIso_inner_localTest_trial hh.1 hA hAne χ (hχ.trans hXA)] at hZ
      let χA : Test A := ⟨χ.1,χ.1.contDiff,χ.1.hasCompactSupport,hχ.trans hXA⟩
      have he : χA=φ-mass fφ • αA := by
        ext z
        change fφ z-mass fφ*α z=φ z-mass fφ*α z
        rw [show fφ z=φ z from congrFun (LQGMetric.MarkovGerm.coe_extC φ) z]
      change ⟪testVector χA,x⟫=0 at hZ
      -- Pairing against a test is linear by the actual energy distribution.
      change energyDist hAne hA x χA=0 at hZ
      rw [he,map_sub,map_smul,smul_eq_mul] at hZ
      have hp := hPin u
      change energyDist hAne hA x αA=0 at hp
      rw [hp,mul_zero,sub_zero] at hZ
      exact hZ
    refine ⟨x,hx,cmIso hh.1 (V⊓C) v,?_,hOuter v,?_⟩
    · rw [cmIso_inclEnergy hh.1 hIA];exact hyuv
    · intro w
      -- Every supported common inner energy is orthogonal to the outer
      -- component, using the full plane energy inclusion.
      let D := V⊓C
      let A' : Window := A⊓B
      have hAB : points B=points A' := by ext z;exact ⟨fun hz=>⟨hBA hz,hz⟩,fun hz=>hz.2⟩
      have hw := w.2.2
      rw [hAB] at hw
      change w.1∈supportedEnergy A (A':Set ℂ) at hw
      rw [supportedEnergy_eq_range (inf_le_left : A'≤A)] at hw
      obtain ⟨w',hw'⟩ := hw
      change inclEnergy (inf_le_left : A'≤A) w'=w.1 at hw'
      rw [←hw',cmIso_inclEnergy hh.1]
      exact (real_inner_comm _ _).trans (cmIso_disjoint hh.1 (hBC.mono inter_subset_right inter_subset_right) w' v)



/-- The circle-normalized local transport follows from the general
collar-range argument. -/
theorem plane_local_residual_transport_trial (hh : IsNormalizedWPGFF h P)
    {V B C A : Window} (hVne : (points V).Nonempty)
    (hV : Disjoint (points V) (sphere (0:ℂ) 1))
    (hBC : Disjoint (points B) (points C))
    (hA : ZBAdmissible A) (hAne : (points A).Nonempty) (hBA : B≤A)
    {X Y : Set ℂ} {ε : ℝ} (hε : 0<ε)
    (hXA : X⊆points A)
    (hX : (nbhdO ε (points V)ᶜ : Set ℂ)⊆X) (hY : Disjoint (points V) Y)
    (α : PlaneTest) (hα : mass α=1) (hαX : tsupport α⊆X)
    (hαV : Disjoint (tsupport α) (points V))
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆points C)
    (hψb : ∀ z,|ψ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Y)
    (f : Lp ℝ 2 P) (hf : f∈gaussSpace (pairProc h) (memLp_pair hh.1))
    (q : gradClosure A (zeroSpace A))
    (hpair : ∀ x : gradClosure A (zeroSpace A),⟪f,cmIso hh.1 A x⟫=⟪q,x⟫)
    (hOuter : ∀ v : gradClosure (V⊓C : Window) (zeroSpace (V⊓C : Window)),⟪f,cmIso hh.1 (V⊓C) v⟫=0) :
    let S := collarNull A X ⊓ supportedEnergy A (points B)
    let T := gaussSpace (pairProc h) (memLp_pair hh.1) ⊓ (germSpan hh.1 X)ᗮ
    letI : CompleteSpace ↥S := (isClosed_collarNull A X |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
    letI : CompleteSpace ↥T := ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)).completeSpace_coe
    T.starProjection f=cmIso hh.1 A (S.starProjection q) :=
  plane_local_residual_transport_of_range hh hVne (MarkovAdm.zbAdmissible_of_disjoint_sphere hV)
    hBC hA hAne hBA hε hXA (fun v hv=>mem_range_cmIso_of_orth_unbdd hh hV hε v hv)
    hX hY α hα hαX hαV hψ hθ hψK hθK hψB hθC hψb hθb hcut f hf q hpair hOuter

end IGBlueprint.Lib.N22_1
