import IGBlueprint.Lib.N4_1PairFieldFlatAssembly
import IGBlueprint.Lib.N4_1PairedSealedGeometry
import IGBlueprint.Lib.N4_1PairedRecordHull
import IGBlueprint.Lib.N4_1PairedActiveCut
import IGBlueprint.Lib.N4_1ActualPairWindows

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 1200000 in
/-- The two actual conditional Gaussian laws on the middle observation
are equivalent once the tested mean difference has the zero-bank
harmonic profile in the common centered coordinate. -/
theorem actual_pair_observation_field_equiv {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {d : Curve} (hd : d.trace⊆closure (onSphere N.inner.inside))
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (hap : a.path=launchRecordMap N A d) (hbp : b.path=launchRecordMap N B d)
    (p₁ p₂ : Test N.middle.inside →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ)=against (u ∘ localCoord A.embed) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ)=against (u ∘ localCoord B.embed) φ)
    {μ ν : Measure (Fld N.middle.inside)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M₁ M₂ : Fld N.middle.inside) (δ : ℂ → ℝ)
    (C₁ C₂ : CoordJ → CoordJ → ℝ)
    (hC₁ : ∀ i j, C₁ i j=greenCov (H\(a.η '' Icc 0 s))
      (p₁ (comb N.middle.inside i)) (p₁ (comb N.middle.inside j)))
    (hC₂ : ∀ i j, C₂ i j=greenCov (H\(b.η '' Icc 0 t))
      (p₂ (comb N.middle.inside i)) (p₂ (comb N.middle.inside j)))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * M₁ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₁ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M₂ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₂ i j))
    (hInt : ∀ j : CoordJ, Integrable (fun z => δ z*comb N.middle.inside j z))
    (hmean : ∀ j : CoordJ, M₁ (comb N.middle.inside j)-M₂ (comb N.middle.inside j)=∫ z, δ z*comb N.middle.inside j z) :
    let f := localCoord A.embed
    let W := fun r : ℝ => a.W r.toNNReal
    let K := fwdHull W s
    let F := fwdMapInv W s
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let P := H∩F ⁻¹' (f '' points N.outer.inside)
    let S₀ := H∩F ⁻¹' (f '' points N.middle.inside)
    let m := δ ∘ i ∘ F
    (∀ z∈points N.middle.inside, f z∈K → δ z=0) →
    InnerProductSpace.HarmonicOnNhd m P →
    (∀ x : ℝ, (x:ℂ)∈closure S₀ → ∃ r>0, ∀ y∈Ioo (x-r) (x+r),
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) →
    Equivalent μ ν := by
  intro f W K F i P S₀ m hzero hMh hMlim
  let g := localCoord B.embed
  let W₂ := fun r : ℝ => b.W r.toNNReal
  let K₂ := fwdHull W₂ t
  let G₁ := fwdMap W s
  let G₂ := fwdMap W₂ t
  have hW : Continuous W := haw.comp continuous_real_toNNReal
  have hW₂ : Continuous W₂ := hbw.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W] using ha0
  have hW₂0 : W₂ 0=0 := by simpa [W₂] using hb0
  let DA₁ : Window := ⟨H\K,(isHPHull_fwdHull hW s.coe_nonneg).isOpen⟩
  let DA₂ : Window := ⟨H\K₂,(isHPHull_fwdHull hW₂ t.coe_nonneg).isOpen⟩
  have hG₁ : IsConformalBijection G₁ (points DA₁) H := Aux10.isConformalBijection_fwdMap hW hW0 s.coe_nonneg
  have hG₂ : IsConformalBijection G₂ (points DA₂) H := Aux10.isConformalBijection_fwdMap hW₂ hW₂0 t.coe_nonneg
  obtain ⟨hΓc,hΓ,htraceA,htraceB,hKA,hKB,hK₁,hK₂,hfill⟩ :=
    paired_record_hulls hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
  obtain ⟨F',hF',hFG,O,S,hO,hS,hOH,hSO,hSc,hclSO,hne,hidflat,J,hJd,hJi,hJm,hJflat,hJ⟩ :=
    actual_pair_windows hn ha hb hag haw hbw ha0 hb0 hs hal hK₁ hfill
  have hFe : EqOn F' F H := by
    intro y hy
    have hFy : F y∈points DA₁ := RS.fwdMapInv_mem_compl_fwdHull hW hW0 s.coe_nonneg hy
    have he : G₁ (F y)=y := RS.fwdMap_fwdMapInv hW hW0 s.coe_nonneg hy
    exact (congrArg F' he.symm).trans (hFG _ hFy)
  have hO' : points O=P := by
    ext z
    rw [hO]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F z∈f '' points N.outer.inside; rw [←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.outer.inside; rw [hFe hz.1]; exact hz.2
  have hS' : points S=S₀ := by
    ext z
    rw [hS]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F z∈f '' points N.middle.inside; rw [←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.middle.inside; rw [hFe hz.1]; exact hz.2
  have hact : ∀ z∈points N.middle.inside, f z∈points DA₁ ↔ g z∈points DA₂ := by
    intro z hz
    have hzO := middle_subset_outer hn hz
    exact and_congr (iff_of_true (embed_pt ha hzO).2 (embed_pt hb hzO).2)
      (not_congr (hfill z (subset_closure hzO)))
  have hDA₁ : points DA₁⊆H := inter_subset_left
  have hDA₂ : points DA₂⊆H := inter_subset_left
  obtain ⟨D,V₁,V₂,E₁,E₂,hf₁,hf₂,hfD₁,hfD₂,hE₁,hE₂,hg,hD,hcomm₁,hcomm₂,hact₁,hact₂⟩ :=
    paired_active_cut (DA₁:=DA₁) (DA₂:=DA₂) (S:=S) (F:=F') (G₁:=G₁) (G₂:=G₂) (J:=J) hn ha hb hDA₁ hDA₂
      hG₁ hG₂ hF' hFG hS hact (fun z hz h => (hJ z (middle_subset_outer hn hz) h).2)
  have hfill' : ∀ z∈closure (points N.outer.inside), f z∈fillH (f '' (value '' d.trace)) ↔
      g z∈fillH (g '' (value '' d.trace)) := by
    intro z hz
    rw [←hKA,←hKB]
    exact hfill z hz
  obtain ⟨hKo,hKH,hKM,hEA,hEB,hKimg₁,hKimg₂,hSplit₁,hSplit₂,hdis₁,hdis₂⟩ :=
    paired_sealed_geometry hn ha hb hΓc hΓ hfill'
  let L := points N.middle.inside∩f ⁻¹' (fillH (f '' (value '' d.trace))\(f '' (value '' d.trace)))
  let ψ := fun j => N2_3R.incl N.middle.inside hWin (comb N.middle.inside j)
  have hUH : N.middle.inside≤hWin := inside_le_hWin hn.2.1
  let L₁ := fillH (f '' (value '' d.trace))\(f '' (value '' d.trace))
  let L₂ := fillH (g '' (value '' d.trace))\(g '' (value '' d.trace))
  have hDAeq₁ : points DA₁=H\fillH (f '' (value '' d.trace)) := congrArg (fun k => H\k) hKA
  have hDAeq₂ : points DA₂=H\fillH (g '' (value '' d.trace)) := congrArg (fun k => H\k) hKB
  have hdisA : Disjoint (points DA₁) L₁ := by rw [hDAeq₁]; exact hdis₁
  have hdisB : Disjoint (points DA₂) L₂ := by rw [hDAeq₂]; exact hdis₂
  have hCμ (j k : CoordJ) : C₁ j k=greenCov (points DA₁) (p₁ (comb N.middle.inside j))
        (p₁ (comb N.middle.inside k))+greenCov L (ψ j) (ψ k) := by
    calc
      C₁ j k = greenCov (points DA₁∪L₁) (p₁ (comb N.middle.inside j)) (p₁ (comb N.middle.inside k)) := by
        rw [hC₁,htraceA,hDAeq₁]
        exact congrArg (fun U => greenCov U (p₁ (comb N.middle.inside j)) (p₁ (comb N.middle.inside k))) hSplit₁
      _ = _ := common_record_covariance (U:=N.middle.inside) (V:=V₁) (f:=f)
        (DA:=DA₁) (D:=L) (E:=L₁) hf₁ hUH hDA₁ hKo hEA hKM
        (fun z hz => hz.1.1) hKimg₁ hdisA p₁ hp₁ (comb N.middle.inside j) (comb N.middle.inside k)
  have hCν (j k : CoordJ) : C₂ j k=greenCov (points DA₂) (p₂ (comb N.middle.inside j))
        (p₂ (comb N.middle.inside k))+greenCov L (ψ j) (ψ k) := by
    calc
      C₂ j k = greenCov (points DA₂∪L₂) (p₂ (comb N.middle.inside j)) (p₂ (comb N.middle.inside k)) := by
        rw [hC₂,htraceB,hDAeq₂]
        exact congrArg (fun U => greenCov U (p₂ (comb N.middle.inside j)) (p₂ (comb N.middle.inside k))) hSplit₂
      _ = _ := common_record_covariance (U:=N.middle.inside) (V:=V₂) (f:=g)
        (DA:=DA₂) (D:=L) (E:=L₂) hf₂ hUH hDA₂ hKo hEB hKM
        (fun z hz => hz.1.1) hKimg₂ hdisB p₂ hp₂ (comb N.middle.inside j) (comb N.middle.inside k)
  have hread (φ : Test N.middle.inside) :
      (fun z => (points D).indicator (m ∘ (G₁ ∘ f)) z * φ z)=fun z => δ z*φ z := by
    funext z
    by_cases hz : z∈points N.middle.inside
    · by_cases hzD : z∈points D
      · have hza : f z∈points DA₁ := by
          have h := hE₁ (hfD₁.2.mapsTo hzD)
          exact h
        have hFg : F (G₁ (f z))=f z := RS.fwdMapInv_fwdMap hW hW0 s.coe_nonneg hza
        have hi : i (f z)=z := (launch_closed_outer_coordinate ha).2.leftInvOn_invFunOn
          (subset_closure (middle_subset_outer hn hz))
        rw [indicator_of_mem hzD]
        change δ (i (F (G₁ (f z))))*φ z=δ z*φ z
        rw [hFg,hi]
      · have hzK : f z∈K := by
          by_contra he
          exact hzD (hact₁ z hz ⟨(embed_pt ha (middle_subset_outer hn hz)).2,he⟩)
        simp [indicator_of_notMem hzD,hzero z hz hzK]
    · have hφ : φ z=0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      simp [hφ]
  refine equivalent_of_record_cut_flat_observations (O:=O) (Ob:=S) (S:=S) (DA₁:=DA₁) (DA₂:=DA₂) (D:=D) (g:=G₁ ∘ f) (j₁:=id) (j₂:=J) hf₁ hf₂ hfD₁ hfD₂ hE₁ hE₂ hDA₁ hDA₂
    hG₁ hG₂ hg le_rfl p₁ p₂ hp₁ hp₂ hOH hSO hSc hclSO hne
    differentiable_id.differentiableOn (injOn_id _) (fun z hz => hOH hz) hidflat
    hJd hJi hJm hJflat hcomm₁ hcomm₂ hact₁ hact₂ M₂ M₁ m
    (hO'.symm ▸ hMh) (fun x hx => hMlim x (hS' ▸ hx))
    (fun j => by rw [hread]; exact hInt j) (fun j => by rw [hread]; exact hmean j)
    hKo hKH ψ C₁ C₂ hCμ hCν hμ hν

/-- The testwise form follows from the countable observation-coordinate comparison. -/
theorem actual_pair_field_equiv {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {d : Curve} (hd : d.trace⊆closure (onSphere N.inner.inside))
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (hap : a.path=launchRecordMap N A d) (hbp : b.path=launchRecordMap N B d)
    (p₁ p₂ : Test N.middle.inside →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ)=against (u ∘ localCoord A.embed) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ)=against (u ∘ localCoord B.embed) φ)
    {μ ν : Measure (Fld N.middle.inside)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M₁ M₂ : Fld N.middle.inside) (δ : ℂ → ℝ)
    (C₁ C₂ : CoordJ → CoordJ → ℝ)
    (hC₁ : ∀ i j, C₁ i j=greenCov (H\(a.η '' Icc 0 s))
      (p₁ (comb N.middle.inside i)) (p₁ (comb N.middle.inside j)))
    (hC₂ : ∀ i j, C₂ i j=greenCov (H\(b.η '' Icc 0 t))
      (p₂ (comb N.middle.inside i)) (p₂ (comb N.middle.inside j)))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * M₁ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₁ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M₂ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₂ i j))
    (hInt : ∀ φ : Test N.middle.inside, Integrable (fun z => δ z*φ z))
    (hmean : ∀ φ : Test N.middle.inside, M₁ φ-M₂ φ=∫ z, δ z*φ z) :
    let f := localCoord A.embed
    let W := fun r : ℝ => a.W r.toNNReal
    let K := fwdHull W s
    let F := fwdMapInv W s
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let P := H∩F ⁻¹' (f '' points N.outer.inside)
    let S₀ := H∩F ⁻¹' (f '' points N.middle.inside)
    let m := δ ∘ i ∘ F
    (∀ z∈points N.middle.inside, f z∈K → δ z=0) →
    InnerProductSpace.HarmonicOnNhd m P →
    (∀ x : ℝ, (x:ℂ)∈closure S₀ → ∃ r>0, ∀ y∈Ioo (x-r) (x+r),
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) →
    Equivalent μ ν := by
  exact actual_pair_observation_field_equiv hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
    p₁ p₂ hp₁ hp₂ M₁ M₂ δ C₁ C₂ hC₁ hC₂ hμ hν (fun j => hInt (comb N.middle.inside j))
    (fun j => hmean (comb N.middle.inside j))

end IGBlueprint.Lib.N4_1
