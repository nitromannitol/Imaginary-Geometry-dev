import IGBlueprint.Lib.N3_2PrefixDensityCongr
import IGBlueprint.Lib.N3_2OriginalForceRead

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper A1RectMeas A1Patch

/-- A genuine protected rectangle on a product sample space has the
measurable two-time density required by the staircase construction.
Random-height measurability uses the actual seed read, and the own
time rounding uses the actual continuous column. -/
theorem protected_fieldMeas_single {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {H₁ H₂ : Set ℂ} {δ p q dd Tm k ρ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    {S : X→ℝ≥0} {T : Y→ℝ≥0} (hSm : Measurable S) (hTm : Measurable T)
    {W₁ V₁ P₁ : X→ℝ→ℝ} {W₂ V₂ P₂ : Y→ℝ→ℝ}
    (hW₁c : ∀ x,Continuous (W₁ x)) (hW₂c : ∀ y,Continuous (W₂ y))
    (hW₁m : ∀ t,Measurable (fun x=>W₁ x t)) (hW₂m : ∀ t,Measurable (fun y=>W₂ y t))
    (hW₂0 : ∀ y,W₂ y 0=p)
    (hV₁m : Measurable (Function.uncurry V₁)) (hV₂m : Measurable (Function.uncurry V₂))
    (hP₁m : Measurable (Function.uncurry P₁)) (hP₂m : Measurable (Function.uncurry P₂))
    (hJ₁ : ∀ s : ℝ,0≤s→Measurable ({x|s≤S x}.indicator fun x=>(deriv (fwdMap (W₁ x) s) p).re))
    (hJ₂ : ∀ u : X×Y→ℝ,Measurable u→(∀ ω,0≤u ω)→(∀ ω,u ω≤T ω.2)→
      Measurable (fun ω=>(deriv (fwdMap (W₂ ω.2) (u ω)) 0).re))
    (hSetup : ∀ x y,OneSeedViewSetup H₁ H₂ δ p q dd Tm (W₁ x) (W₂ y) (S x) (T y))
    (hV₁ : ∀ x,IsSeedCoordinate (W₁ x) (V₁ x) (S x))
    (hV₂ : ∀ y,IsSeedCoordinate (W₂ y) (V₂ y) (T y))
    (hord₁ : ∀ x u,u∈Icc 0 (S x:ℝ)→W₁ x u≤V₁ x u)
    (hord₂ : ∀ y u,u∈Icc 0 (T y:ℝ)→V₂ y u≤W₂ y u)
    (hsep₁ : ∀ x u,u∈Ioc 0 (S x:ℝ)→W₁ x u<V₁ x u)
    (hsep₂ : ∀ y u,u∈Ioc 0 (T y:ℝ)→V₂ y u<W₂ y u)
    (hP₁ : ∀ x u,u∈Icc 0 (S x:ℝ)→P₁ x u=originalTargetRead (W₁ x) p u)
    (hP₂ : ∀ y u,u∈Icc 0 (T y:ℝ)→P₂ y u=originalTargetRead (W₂ y) 0 u) :
    IsFieldMeas (fun ω : X×Y=>canonicalPrefixDensity k ρ p (W₁ ω.1) (W₂ ω.2)
      (V₁ ω.1) (V₂ ω.2) (P₁ ω.1) (P₂ ω.2)) (fun _ : Unit=>S) (fun _ : Unit=>T) := by
  have hp0 := hp.prot_pos.trans hp.prot_lt
  let N (ω : X×Y) := canonicalPrefixDensity k ρ p (W₁ ω.1) (W₂ ω.2)
    (V₁ ω.1) (V₂ ω.2) (P₁ ω.1) (P₂ ω.2)
  apply isFieldMeas_of_height
  · intro τ hτ hτ0 hτT s hs
    by_cases hsz : s=0
    · subst s
      have he : (fun ω : X×Y=>{ω| (0:ℝ)≤S ω.1}.indicator (fun ω=>N ω 0 (τ ω)) ω)=fun _=>1 := by
        funext ω
        rw [indicator_of_mem (show (0:ℝ)≤S ω.1 from (S ω.1).coe_nonneg)]
        exact (canonicalPrefixDensity_axes k ρ p (W₁ ω.1) (W₂ ω.2) (V₁ ω.1) (V₂ ω.2) (P₁ ω.1) (P₂ ω.2)).1 _
      rw [he];exact measurable_const
    have hsp := lt_of_le_of_ne hs (Ne.symm hsz)
    let E : Set (X×Y) := {ω|s≤S ω.1}
    let G : Set (X×Y) := E∩{ω|0<τ ω}
    have hE : MeasurableSet E := measurableSet_le measurable_const
      (NNReal.continuous_coe.measurable.comp (hSm.comp measurable_fst))
    have hG : MeasurableSet G := hE.inter (measurableSet_lt measurable_const hτ)
    let D (ω : X×Y) := W₁ ω.1
    let F (ω : X×Y) (u : ℝ) := W₂ ω.2 u-p
    let W (ω : X×Y) := frzDrv F p τ ω
    have hWstop (ω : X×Y) : W ω=A1Ref.stopDrv (W₂ ω.2) (τ ω) := by
      funext u
      simp [W,F,frzDrv,A1Ref.stopDrv]
    have hWprefix (ω : X×Y) : EqOn (W ω) (W₂ ω.2) (Icc 0 (τ ω)) := by
      rw [hWstop];exact A1Ref.stopDrv_eqOn _ _
    have hV₂' (ω : X×Y) : IsSeedCoordinate (W ω) (V₂ ω.2) (τ ω) := by
      rw [hWstop]
      exact seed_coordinate_stop (hV₂ ω.2) (hτ0 ω) (hτT ω)
    have hHull (ω : X×Y) : fwdHull (W ω) (τ ω)⊆H₂ := by
      have hh := QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn
        (by rw [hWstop];exact A1Ref.continuous_stopDrv (hW₂c ω.2).continuousOn (hτ0 ω))
        (hW₂c ω.2) (hτ0 ω) (hWprefix ω)
      rw [hh]
      exact ((fwdHull_mono).1 (hτT ω)).trans (hSetup ω.1 ω.2).K₂
    have hSetup' (ω : X×Y) (hω : ω∈G) :
        OneSeedViewSetup H₁ H₂ δ p q dd Tm (D ω) (W ω) (S ω.1) (τ ω) := by
      have h := hSetup ω.1 ω.2
      exact ⟨hp,h.cont₁,h.zero₁,h.pos₁,h.le₁,h.K₁,
        by rw [hWstop];exact A1Ref.continuous_stopDrv (hW₂c ω.2).continuousOn (hτ0 ω),
        by rw [hWprefix ω ⟨le_rfl,hτ0 ω⟩,hW₂0],hω.2,(hτT ω).trans h.le₂,hHull ω⟩
    have hP₁neq (ω : X×Y) (hω : ω∈G) :
        D ω s≠P₁ ω.1 s ∧ V₁ ω.1 s≠P₁ ω.1 s ∧ 0<(deriv (fwdMap (D ω) s) p).re := by
      obtain ⟨l,L,hl,hL,hPar⟩ := exists_original_factor_parameters hp.hull₁ hp.sep_pos
        (show 0<2*dd by positivity) (disjoint_ball_of_enclosure_source hp.sep_pos hp.sep hp.src)
        (hp.prot.mono_right subset_union_left) hp.prot_lt.ne' Tm
      have h := hSetup ω.1 ω.2
      obtain ⟨u,hu,hb⟩ := hPar h.cont₁ h.pos₁.le h.le₁
        (by rw [h.zero₁];exact h0) h.K₁ (hV₁ ω.1)
        (Or.inl ⟨by rw [h.zero₁];exact hp.prot_pos,hp.prot_lt⟩)
      have hx : s∈Icc (0:ℝ) (S ω.1) := ⟨hs,hω.1⟩
      have hh := hb s hx
      rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu hx,←hP₁ ω.1 s hx] at hh
      exact ⟨sub_ne_zero.1 (abs_pos.1 (hl.trans_le hh.1.1)),
        sub_ne_zero.1 (abs_pos.1 (hl.trans_le hh.2.1.1)),hl.trans_le hh.2.2.1⟩
    have hP₂neq (ω : X×Y) (hω : ω∈G) :
        W ω (τ ω)≠P₂ ω.2 (τ ω) ∧ V₂ ω.2 (τ ω)≠P₂ ω.2 (τ ω) ∧
          0<(deriv (fwdMap (W ω) (τ ω)) 0).re := by
      obtain ⟨l,L,hl,hL,hPar⟩ := exists_original_factor_parameters hp.hull₂ hp.sep_pos
        (show 0<2*dd by positivity) (disjoint_ball_of_enclosure_source hp.sep_pos
          (fun a ha z hz=>by rw [norm_sub_rev];exact hp.sep z hz a ha) h0)
        (hp.prot.mono_right subset_union_right) hp.prot_pos.ne' Tm
      have h := hSetup ω.1 ω.2
      obtain ⟨u,hu,hb⟩ := hPar h.cont₂ h.pos₂.le h.le₂
        (by rw [h.zero₂];exact hp.src) h.K₂ (hV₂ ω.2) (Or.inr ⟨hp.prot_pos,by rw [h.zero₂];exact hp.prot_lt⟩)
      have hy : τ ω∈Icc (0:ℝ) (T ω.2) := ⟨hτ0 ω,hτT ω⟩
      have hh := hb (τ ω) hy
      rw [←fwdMap_eq_of_isForwardSol h.cont₂ hu hy,←hP₂ ω.2 (τ ω) hy] at hh
      have he := fwdMap_eq_of_eqOn_Icc (hWprefix ω) le_rfl
      rw [hWprefix ω ⟨hτ0 ω,le_rfl⟩,he]
      exact ⟨sub_ne_zero.1 (abs_pos.1 (hl.trans_le hh.1.1)),
        sub_ne_zero.1 (abs_pos.1 (hl.trans_le hh.2.1.1)),hl.trans_le hh.2.2.1⟩
    have hJ₁' : Measurable (G.indicator fun ω=>(deriv (fwdMap (D ω) s) p).re) := by
      have hm := ((hJ₁ s hs).comp measurable_fst).indicator hG
      apply hm.congr
      intro ω
      by_cases hω : ω∈G
      · simp [hω,D,show s≤S ω.1 from hω.1]
      · simp [hω]
    have hJ₂' : Measurable (G.indicator fun ω=>(deriv (fwdMap (W ω) (τ ω)) 0).re) := by
      apply ((hJ₂ τ hτ hτ0 hτT).indicator hG).congr
      intro ω
      rw [fwdMap_eq_of_eqOn_Icc (hWprefix ω) le_rfl]
    have hV1 := (hV₁m.comp (measurable_fst.prodMk measurable_const)).indicator hG
    have hV2 := hV₂m.comp (measurable_snd.prodMk hτ)
    have hP1 := (hP₁m.comp (measurable_fst.prodMk measurable_const)).indicator hG
    have hP2 := (hP₂m.comp (measurable_snd.prodMk hτ)).indicator hG
    have hread := measurable_positive_random_height_density hk hk4 hρ hsp hG
      (fun ω=>hW₁c ω.1) (fun u=>(hW₁m u).comp measurable_fst)
      (fun ω=>(hW₂c ω.2).sub continuous_const) (fun u=>((hW₂m u).comp measurable_snd).sub_const p)
      (fun ω=>by dsimp [F];rw [hW₂0];ring) hτ hτ0 hSetup'
      (fun ω _=>hV₁ ω.1) (fun ω _=>hV₂' ω) (fun ω hω=>hω.1) (fun ω hω=>hω.2)
      (fun ω _ u hu=>hord₁ ω.1 u hu)
      (fun ω _ u hu=>by rw [hWprefix ω hu];exact hord₂ ω.2 u ⟨hu.1,hu.2.trans (hτT ω)⟩)
      (fun ω hω=>hsep₁ ω.1 s ⟨hsp,hω.1⟩)
      (fun ω hω=>by rw [hWprefix ω ⟨hτ0 ω,le_rfl⟩];exact hsep₂ ω.2 (τ ω) ⟨hω.2,hτT ω⟩)
      hV1 hV2 hP1 hP2 hJ₁' hJ₂' hP₁neq hP₂neq
    have hread' : Measurable (G.indicator fun ω=>N ω s (τ ω)) := by
      apply hread.congr
      intro ω
      by_cases hω : ω∈G
      · rw [indicator_of_mem hω,indicator_of_mem hω]
        exact canonicalPrefixDensity_congr hs (hτ0 ω) (fun _ _=>rfl) (hWprefix ω)
          rfl rfl rfl rfl
      · simp [hω]
    have hzero : MeasurableSet (E∩{ω|τ ω=0}) := hE.inter (measurableSet_eq_fun hτ measurable_const)
    apply (hread'.add (measurable_const.indicator hzero)).congr
    intro ω
    by_cases hω : ω∈E
    · by_cases ht : τ ω=0
      · have hh : ω∉G := fun h=>ht ▸ (lt_irrefl _ h.2)
        simp only [indicator_of_mem hω,indicator_of_notMem hh,indicator_of_mem
          (show ω∈E∩{ω|τ ω=0} from ⟨hω,ht⟩),zero_add,ht,N]
        exact (canonicalPrefixDensity_axes k ρ p (W₁ ω.1) (W₂ ω.2)
          (V₁ ω.1) (V₂ ω.2) (P₁ ω.1) (P₂ ω.2)).2 s |>.symm
      · have hGω : ω∈G := ⟨hω,lt_of_le_of_ne (hτ0 ω) (Ne.symm ht)⟩
        simp [hω,hGω,ht]
    · have hh : ω∉G := fun h=>hω h.1
      simp [hω,hh,E]
  · intro ω t ht
    have h := hSetup ω.1 ω.2
    apply (protected_prefix_column_continuous hk hk4 hρ h h0 (hV₁ ω.1) (hV₂ ω.2)
      (hord₁ ω.1) (hord₂ ω.2) (hsep₁ ω.1) (hsep₂ ω.2) ht).congr
    intro s hs
    exact canonicalPrefixDensity_congr hs.1 ht.1 (fun _ _=>rfl) (fun _ _=>rfl)
      rfl rfl (hP₁ ω.1 s hs) (hP₂ ω.2 t ht) |>.symm

end IGBlueprint.Lib.N3_2
