import IGBlueprint.Lib.N80_5FinJnExc2
import IGBlueprint.Lib.GaLines79

/-! # Node 80.5: `ExitField` from the coupled chain, the level cuts and the exterior uniqueness (3 of 8)

Taken over from the other group, `80.5/RootExitCoupled.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section

set_option autoImplicit false

section

set_option autoImplicit false

section

set_option autoImplicit false

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

theorem rayLift_of (p : PairParameters) (hp : p.good) (hCut : CutField p) : RayLift p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  obtain ⟨-, -, hμ, -⟩ := hs
  obtain ⟨hu1, -, -, -⟩ := hR
  have hev : Measurable (fun x : markedHistory M => x.1 0) := (measurable_pi_apply 0).comp measurable_fst
  have hGood : ∀ᵐ x ∂ R, (x.1 0).marked ∧ (x.1 0).outer = M := by
    have h1 : ∀ᵐ I ∂removeSelection p (μ 0), I.marked ∧ I.outer = M :=
      (withDensity_absolutelyContinuous _ _).ae_le ((hμ 0).2.mono fun I h => ⟨h.1, h.2.2.1⟩)
    have h2 : R.map (fun x : markedHistory M => x.1 0) = removeSelection p (μ 0) := (hu1 0).1
    rw [← h2] at h1
    exact ae_of_ae_map hev.aemeasurable h1
  have hsupp := ae_bind_fibre ζ L (hRL ▸ hGood)
  filter_upwards [hfib, hsupp] with c hc hgood
  obtain ⟨hprob, -, hcond, -⟩ := hc
  intro _ V a hV ha haP m J₀ hU hJ₀ hlaw
  have hPprob : IsProbabilityMeasure (L c) := hprob
  set P : Measure (markedHistory M) := L c with hPdef
  set W : Window := win (pt ⁻¹' (M.region \ {pt 0})) with hWdef
  -- the path, measurable version
  have hrayQ : Measurable rayQ := by
    have h1 : Measurable fun e : PlaneRay => (e.U, e.X, e.η,
        decide (Continuous e.U ∧ Continuous e.η), decide (Continuous e.X)) := comap_measurable _
    have h2 : Measurable fun e : PlaneRay => e.η := h1.snd.snd.fst
    exact Measurable.of_eval fun q => (measurable_pi_apply (q : ℝ)).comp h2
  have hrayA : AEMeasurable (fun x => rayQ (a x)) P := hrayQ.comp_aemeasurable ha
  set ξ : markedHistory M → (ℚ → ℂ) := hrayA.mk _ with hξdef
  have hξ : Measurable ξ := hrayA.measurable_mk
  have hξae : (fun x => rayQ (a x)) =ᵐ[P] ξ := hrayA.ae_eq_mk
  -- the path is a function of the longest cut
  set Fr : AnnularCut → (ℚ → ℂ) := fun I q =>
    (I.geometricRay).η (min (q : ℝ) (sInf {t | (I.geometricRay).η t ∉ points V})) with hFr
  have hpath : ∀ᵐ x ∂P, rayQ (a x) = Fr (x.1 0) ∧ Continuous (a x).η := by
    filter_upwards [haP, hgood] with x h1 h2
    obtain ⟨⟨hout, hin, hfix⟩, -, hagree, t, ht, htV⟩ := h1
    set T := (a x).exitTime V with hT
    set g := (x.1 0).geometricRay with hg
    have hleast : IsLeast {t | g.η t ∉ points V} T := by
      refine ⟨?_, fun u hu => ?_⟩
      · show g.η T ∉ points V
        rw [← hagree T le_rfl]; exact hout
      · by_contra h
        have h' : u < T := not_le.1 h
        exact hu (hagree u h'.le ▸ hin u h')
    have hsinf : sInf {t | g.η t ∉ points V} = T := hleast.csInf_eq
    have hfr : ∀ u, (a x).η u = g.η (min u T) := by
      intro u
      have h3 : (a x).η u = (a x).η (min T u) :=
        (congrArg (fun e : PlaneRay => e.η u) hfix).symm
      rw [h3, hagree _ (min_le_left _ _), min_comm]
    have hex : ∃ e : PlaneRay, e.geometricTo (x.1 0).time ∧ (x.1 0).stub = e.prefixTo (x.1 0).time := by
      obtain ⟨e, he1, he2, -⟩ := h2.1.2.2.2.2.2.2.2.1
      exact ⟨e, he1 _, he2⟩
    have hgeo : g.geometricTo (x.1 0).time := (Classical.epsilon_spec hex).1
    have hTt : T ≤ (x.1 0).time := le_trans (hleast.2 htV) ht
    refine ⟨funext fun q => ?_, ?_⟩
    · show (a x).η q = g.η (min (q : ℝ) (sInf {t | g.η t ∉ points V}))
      rw [hsinf]; exact hfr q
    · have h4 : Continuous fun u => g.η (min u T) :=
        hgeo.2.2.1.comp_continuous (continuous_id.min continuous_const)
          fun u => le_trans (min_le_right _ _) hTt
      exact (funext hfr : (a x).η = fun u => g.η (min u T)) ▸ h4
  -- conditional law given the longest cut
  have : StandardBorelSpace AnnularCut := cut_standard
  obtain ⟨K, hGiven, hK⟩ := hcond 0
  obtain ⟨hFm, -, hKm, hKp, hdis⟩ := hGiven
  set ν : Measure AnnularCut := P.map (fun x => x.1 0) with hνdef
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 inferInstance
  have : Nonempty (markedHistory M) := nonempty_of_isProbabilityMeasure P
  have hκex : ∃ κ : Kernel AnnularCut (markedHistory M), IsMarkovKernel κ ∧ ∀ᵐ I ∂ν, κ I = K I := by
    have hm' := hKm.measurable_mk
    have hS : MeasurableSet {I | hKm.mk K I univ = 1} :=
      ((Measure.measurable_coe MeasurableSet.univ).comp hm') (measurableSet_singleton 1)
    let κ : Kernel AnnularCut (markedHistory M) :=
      ⟨fun I => if hKm.mk K I univ = 1 then hKm.mk K I
        else Measure.dirac (Classical.arbitrary (markedHistory M)), Measurable.ite hS hm' measurable_const⟩
    have hκ : ∀ I, κ I = if hKm.mk K I univ = 1 then hKm.mk K I
        else Measure.dirac (Classical.arbitrary (markedHistory M)) := fun _ => rfl
    refine ⟨κ, ⟨fun I => ⟨?_⟩⟩, ?_⟩
    · rw [hκ]
      split_ifs with h
      · exact h
      · exact measure_univ
    · filter_upwards [hKm.ae_eq_mk, hKp] with I h1 h2
      have := h2
      rw [hκ, ← h1, if_pos measure_univ]
  obtain ⟨κ, hκM, hκK⟩ := hκex
  have hjoint : ν ⊗ₘ κ = P.map (fun x => (x.1 0, x)) := by
    have hpair : Measurable (fun x : markedHistory M => (x.1 0, x)) := hev.prodMk measurable_id
    have : IsProbabilityMeasure (P.map (fun x => (x.1 0, x))) :=
      (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
    refine (Measure.ext_prod fun {A B} hA hB => ?_).symm
    rw [Measure.map_apply hpair (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have h1 : (fun x : markedHistory M => (x.1 0, x)) ⁻¹' (A ×ˢ B) = {x | x.1 0 ∈ A ∧ id x ∈ B} := rfl
    rw [h1, hdis A B hA hB]
    have h2 : ∫⁻ I in A, κ I B ∂ν = ∫⁻ I in A, K I B ∂ν :=
      lintegral_congr_ae (ae_restrict_of_ae (hκK.mono fun I h => by simp only [h]))
    rw [h2]
    have h3 : AEMeasurable (fun I => K I B) ν := (Measure.measurable_coe hB).comp_aemeasurable hKm
    have h4 := h3.restrict (s := A)
    rw [hνdef, Measure.restrict_map hev hA] at h4
    rw [hνdef, Measure.restrict_map hev hA, lintegral_map' h4 hev.aemeasurable]
  have hpair : Measurable (fun x : markedHistory M => (x.1 0, x)) := hev.prodMk measurable_id
  have hbind : ∀ S : Set (markedHistory M), MeasurableSet S → P S = ∫⁻ I, κ I S ∂ν := by
    intro S hS
    have h1 := congrArg (fun m : Measure (AnnularCut × markedHistory M) => m (univ ×ˢ S)) hjoint
    rw [Measure.compProd_apply_prod MeasurableSet.univ hS, setLIntegral_univ,
      Measure.map_apply hpair (MeasurableSet.univ.prod hS)] at h1
    rw [h1]
    congr 1
    ext x
    simp
  have hfibre : ∀ Q : markedHistory M → Prop, (∀ᵐ x ∂P, Q x) → ∀ᵐ I ∂ν, ∀ᵐ x ∂κ I, Q x := by
    intro Q hQ
    obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
    rw [hbind N hN, lintegral_eq_zero_iff (κ.measurable_coe hN)] at h0
    filter_upwards [h0] with I hI
    exact ae_iff.2 (measure_mono_null hsub hI)
  have hsame : ∀ᵐ I ∂ν, ∀ᵐ x ∂κ I, x.1 0 = I := by
    have hS : MeasurableSet {z : AnnularCut × markedHistory M | z.2.1 0 = z.1} :=
      measurableSet_eq_fun (hev.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ z ∂ν ⊗ₘ κ, z.2.1 0 = z.1 := by
      rw [hjoint]
      exact (ae_map_iff hpair.aemeasurable hS).2 (ae_of_all _ fun _ => rfl)
    exact Measure.ae_ae_of_ae_compProd h1
  have hcut : ∀ᵐ I ∂ν, I.marked ∧ I.outer = M := by
    filter_upwards [hfibre _ hgood, hsame] with I h1 h2
    obtain ⟨x, h3, h4⟩ := (h1.and h2).exists
    exact h4 ▸ h3
  -- countably many tests
  set φ : (ℚ × ℚ) × ℚ → Test W := fun k => asTest W (qbump k) with hφ
  set Y : markedHistory M → ((ℚ × ℚ) × ℚ → ℝ) := fun x k => x.2 (φ k) with hY
  have hYm : Measurable Y :=
    Measurable.of_eval fun k => (N25_2.measurable_eval (φ k)).comp measurable_snd
  obtain ⟨em, hem⟩ := exists_measurableEmbedding_real ((ℚ × ℚ) × ℚ → ℝ)
  set Z : markedHistory M → ℝ := fun x => em (Y x) with hZ
  have hZm : Measurable Z := hem.measurable.comp hYm
  have hatom : ∀ B : Set ((ℚ → ℂ) × ℝ), MeasurableSet B → (∀ t, (Prod.mk t ⁻¹' B).Countable) →
      P {x | (ξ x, Z x) ∈ B} = 0 := by
    intro B hB hcount
    have hS : MeasurableSet {x | (ξ x, Z x) ∈ B} := (hξ.prodMk hZm) hB
    rw [hbind _ hS, lintegral_eq_zero_iff (κ.measurable_coe hS)]
    have hξF : ∀ᵐ x ∂P, ξ x = Fr (x.1 0) := by
      filter_upwards [hpath, hξae] with x h1 h2
      rw [← h2]; exact h1.1
    filter_upwards [hfibre _ hξF, hsame, hcut, hκK, hK] with I h1 h2 h3 h4 h5
    obtain ⟨hout, hne, hadm, hgff⟩ := hCut I h3.1
    have hsub : points I.window ⊆ points W := by
      refine interior_mono (preimage_mono fun w hw => ⟨?_, fun h0 => hout ?_⟩)
      · exact h3.2 ▸ hw.1
      · rw [mem_singleton_iff] at h0; exact h0 ▸ hw
    have hle : I.window ≤ W := hsub
    obtain ⟨k, hk, hkball⟩ := exists_ball _ I.window.isOpen hne
    obtain ⟨ψ, hψ, hψ0⟩ := qbump_test k hk I.window hkball
    set S : Set ℝ := (fun y : (ℚ × ℚ) × ℚ → ℝ => y k) '' (em ⁻¹' (Prod.mk (Fr I) ⁻¹' B)) with hSdef
    have hScount : S.Countable := ((hcount (Fr I)).preimage hem.injective).image _
    have hφψ : ∀ x : markedHistory M, x.2 (φ k) = restrictField I.window x.2 ψ := by
      intro x
      rw [N2_3R.restrictField_apply hle]
      show x.2 (asTest W (qbump k)) = x.2 (asTest W ψ)
      rw [show (qbump k) = (ψ : ℂ → ℝ) from funext fun z => (hψ z).symm]
    have hinc : ∀ᵐ x ∂κ I, (ξ x, Z x) ∈ B → restrictField I.window x.2 ψ ∈ S := by
      filter_upwards [h1, h2] with x h6 h7 h8
      rw [h6, h7] at h8
      exact ⟨Y x, h8, hφψ x⟩
    have h6 : HasLawOn (κ I) (fun x => restrictField I.window x.2) (I.gaussian p) := h4 ▸ h5
    have hmeasS : MeasurableSet ((fun h : Fld I.window => h ψ) ⁻¹' S) :=
      (N25_2.measurable_eval ψ) hScount.measurableSet
    have h7 : κ I ((fun x => restrictField I.window x.2) ⁻¹' ((fun h : Fld I.window => h ψ) ⁻¹' S)) = 0 := by
      refine le_antisymm ((Measure.le_map_apply h6.1 _).trans ?_) zero_le
      rw [h6.2]
      have h8 := Measure.map_apply (μ := I.gaussian p) (N25_2.measurable_eval ψ) hScount.measurableSet
      have h9 : (I.gaussian p).map (fun h : Fld I.window => h ψ) =
          gaussianReal (∫ z, I.physicalMean p z * ψ z) (greenCov (points I.window) ψ ψ).toNNReal :=
        N26_1Fin.gff_law hgff ψ
      rw [← h8, h9]
      have hv : (greenCov (points I.window) ψ ψ).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.2 (variance_pos hadm hne hψ0)).ne'
      have := nullSingletonClass_gaussianReal (μ := ∫ z, I.physicalMean p z * ψ z) hv
      exact le_of_eq (hScount.measure_zero _)
    show κ I {x | (ξ x, Z x) ∈ B} = 0
    refine le_antisymm (le_trans ?_ h7.le) zero_le
    exact measure_mono_ae (hinc.mono fun x h hx => h hx)
  -- the uniform variable and the realization
  obtain ⟨u, hu, hind⟩ := uniform_of_atomless P ξ Z hξ hZm hatom
  have hseed : (p.seed c).good := ⟨hp.1.1, rho_gt p hp⟩
  obtain ⟨J', hJ', Ω, mΩ, _, _, ν', _, _, Φ, g, hΦ, -, hprobν, hνJ, -, hwit⟩ :=
    N22_1.exists_proper_exit_full_witness (p.seed c) hseed hU hV
  have hJJ : J₀ = J' := (N22_1.local_exit_unique (p.seed c) hseed hU hV).unique hJ₀ hJ'
  have : IsProbabilityMeasure ν' := hprobν
  have hζm : Measurable fun ω => rayQ (Φ ω).1 := hrayQ.comp (measurable_fst.comp hΦ)
  have hlawζ : ν'.map (fun ω => rayQ (Φ ω).1) = P.map ξ := by
    have h1 : ν'.map (fun ω => rayQ (Φ ω).1) = (ν'.map Φ).map (fun y => rayQ y.1) := by
      rw [Measure.map_map (show Measurable (fun y : ExitPair (win (pt ⁻¹' M.region)) => rayQ y.1) from hrayQ.comp measurable_fst) hΦ]; rfl
    rw [h1, hνJ, ← hJJ, hlaw]
    exact Measure.map_congr hξae
  obtain ⟨f, hf, hfν, hfξ⟩ := realize P ξ u hξ hu hind ν' (fun ω => rayQ (Φ ω).1) hζm hlawζ
  have hfm : Measurable fun x => f (ξ x) (u x) := hf.comp (hξ.prodMk hu)
  set Gm : markedHistory M → ExitPair (win (pt ⁻¹' M.region)) := fun x => Φ (f (ξ x) (u x)) with hGm
  have hGmm : Measurable Gm := hΦ.comp hfm
  have hmap : P.map Gm = J₀ := by
    have h1 : P.map Gm = (P.map (fun x => f (ξ x) (u x))).map Φ := by
      rw [Measure.map_map hΦ hfm]; rfl
    rw [h1, hfν, hνJ, hJJ]
  refine ⟨Gm, hGmm.aemeasurable, ?_, hmap⟩
  have hcontG : ∀ᵐ x ∂P, Continuous (Gm x).1.η := by
    have h1 : ∀ᵐ ω ∂P.map (fun x => f (ξ x) (u x)), (Φ ω).1 ∈ N20_0.planeCont :=
      hfν.symm ▸ hwit.mono fun ω h => h.1
    exact (ae_of_ae_map hfm.aemeasurable h1).mono fun x h => h.1.2
  filter_upwards [hcontG, hpath, hξae, hfξ] with x h1 h2 h3 h4
  refine Continuous.ext_on Rat.denseRange_cast h1 h2.2 ?_
  rintro _ ⟨q, rfl⟩
  exact congrFun (h4.trans h3.symm) q

/-- `ExitField` from `ExteriorExit`, `ExteriorRayUnique` and `CutField`. -/
theorem exitField_of_parts (p : PairParameters) (hp : p.good) (hExt : ExteriorExit p)
    (hUniq : ExteriorRayUnique) (hCut : CutField p) : ExitField p :=
  exitField_of p hp hExt hUniq (rayLift_of p hp hCut)

end IGBlueprint.Root80_5

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib.N21_3 in
theorem continuousOn_cut_upto {e : PlaneRay} (hU : Continuous e.U) (T : ℝ)
    (hX : ∀ t,e.X t∈Icc 0 fullTurn) (hco : e.coherentTo T) : ContinuousOn e.cut (Iic T) := by
  have hcut (s : ℝ) : e.cut s∈Icc 0 fullTurn := by
    unfold PlaneRay.cut
    exact ⟨by linarith [(hX s).2],by linarith [(hX s).1]⟩
  intro t htT
  have hup (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝[Iic T] t,e.cut s<e.cut t+η := by
    by_cases ht : e.cut t=fullTurn
    · exact Eventually.of_forall fun s=>by linarith [(hcut s).2]
    have hlt : e.cut t < min (e.cut t+η) fullTurn := lt_min (by linarith) (lt_of_le_of_ne (hcut t).2 ht)
    obtain ⟨x,hx1,hx2⟩ := exists_between hlt
    have hx : x∈Ioo 0 fullTurn := ⟨(hcut t).1.trans_lt hx1,hx2.trans_le (min_le_right _ _)⟩
    let ε := min (x-e.cut t) (e.cut t+η-x)
    have hε : 0<ε := lt_min (sub_pos.2 hx1) (sub_pos.2 (hx2.trans_le (min_le_left _ _)))
    obtain ⟨δ,hδ,g,hnear,hpath⟩ := exists_local_old_path hU t x hx hε
    have hwin : Ioo (t-δ) (t+δ)∈𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hwin, self_mem_nhdsWithin] with s hs hsT
    have ht' : t∈Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
    have hs' : s∈Icc (t-δ) (t+δ) := ⟨hs.1.le,hs.2.le⟩
    have hnear' (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : e.cut t<g u+e.U u ∧ g u+e.U u<e.cut t+η := by
      have hh := abs_lt.1 (hnear u hu)
      have h1 : ε≤x-e.cut t := min_le_left _ _
      have h2 : ε≤e.cut t+η-x := min_le_right _ _
      constructor <;> linarith [hh.1,hh.2]
    have hold (a b : ℝ) (ha : a∈Icc (t-δ) (t+δ)) (hb : b∈Icc (t-δ) (t+δ)) :
        e.oldPoint a b (g a+e.U a) (g b+e.U b) := by
      refine ⟨g,rfl,rfl,fun u hu=>?_⟩
      have hsub : Icc a b ⊆ Icc (t-δ) (t+δ) := Icc_subset_Icc ha.1 hb.2
      exact ⟨(hpath u (hsub hu)).1,(hpath u (hsub hu)).2.mono hsub⟩
    rcases lt_trichotomy s t with hst|rfl|hts
    · have hh := (hco s t hst htT _ _ (hold s t hs' ht')).1
      have hh' : e.cut s≤g s+e.U s := by
        by_contra! hh'
        exact (not_lt_of_ge (hnear' t ht').1.le) (hh hh')
      exact hh'.trans_lt (hnear' s hs').2
    · linarith
    · exact ((hco t s hts hsT _ _ (hold t s ht' hs')).2 (hnear' t ht').1).trans (hnear' s hs').2
  have hdown (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝[Iic T] t,e.cut t-η<e.cut s := by
    by_cases ht : e.cut t=0
    · exact Eventually.of_forall fun s=>by linarith [(hcut s).1]
    have hlt : max (e.cut t-η) 0<e.cut t := max_lt (by linarith) (lt_of_le_of_ne (hcut t).1 (Ne.symm ht))
    obtain ⟨x,hx1,hx2⟩ := exists_between hlt
    have hx : x∈Ioo 0 fullTurn := ⟨(le_max_right _ _).trans_lt hx1,hx2.trans_le (hcut t).2⟩
    let ε := min (e.cut t-x) (x-(e.cut t-η))
    have hε : 0<ε := lt_min (sub_pos.2 hx2) (sub_pos.2 ((le_max_left _ _).trans_lt hx1))
    obtain ⟨δ,hδ,g,hnear,hpath⟩ := exists_local_old_path hU t x hx hε
    have hwin : Ioo (t-δ) (t+δ)∈𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hwin, self_mem_nhdsWithin] with s hs hsT
    have ht' : t∈Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
    have hs' : s∈Icc (t-δ) (t+δ) := ⟨hs.1.le,hs.2.le⟩
    have hnear' (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : e.cut t-η<g u+e.U u ∧ g u+e.U u<e.cut t := by
      have hh := abs_lt.1 (hnear u hu)
      have h1 : ε≤e.cut t-x := min_le_left _ _
      have h2 : ε≤x-(e.cut t-η) := min_le_right _ _
      constructor <;> linarith [hh.1,hh.2]
    have hold (a b : ℝ) (ha : a∈Icc (t-δ) (t+δ)) (hb : b∈Icc (t-δ) (t+δ)) :
        e.oldPoint a b (g a+e.U a) (g b+e.U b) := by
      refine ⟨g,rfl,rfl,fun u hu=>?_⟩
      have hsub : Icc a b ⊆ Icc (t-δ) (t+δ) := Icc_subset_Icc ha.1 hb.2
      exact ⟨(hpath u (hsub hu)).1,(hpath u (hsub hu)).2.mono hsub⟩
    rcases lt_trichotomy s t with hst|rfl|hts
    · have hh := (hco s t hst htT _ _ (hold s t hs' ht')).2
      have hh' : g s+e.U s≤e.cut s := by
        by_contra! hh'
        exact (not_lt_of_ge (hnear' t ht').2.le) (hh hh')
      exact (hnear' s hs').1.trans_le hh'
    · linarith
    · exact (hnear' s hs').1.trans ((hco t s hts hsT _ _ (hold t s ht' hs')).1 (hnear' t ht').2)
  apply Metric.tendsto_nhds.2
  intro η hη
  filter_upwards [hup η hη,hdown η hη] with s hs1 hs2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- A path stopped at its exit, admissible up to then, is continuous in all three coordinates. -/
theorem stopped_mem_planeCont {r : PlaneRay} {V : Window} (hs : r.stoppedAt V)
    (ha : r.admissibleTo (r.exitTime V)) : r ∈ N20_0.planeCont := by
  set T := r.exitTime V with hT
  have hr : r.absolute T = r := hs.2.2
  have hmin : Continuous fun x : ℝ => min T x := continuous_const.min continuous_id
  have hfU : (fun x => r.U (min T x)) = r.U := congrArg PlaneRay.U hr
  have hfX : (fun x => r.X (min T x)) = r.X := congrArg PlaneRay.X hr
  have hfη : (fun x => r.η (min T x)) = r.η := congrArg PlaneRay.η hr
  have hU : Continuous r.U := hfU ▸ ha.1.2.1.comp_continuous hmin fun x => min_le_left T x
  have hη : Continuous r.η := hfη ▸ ha.1.2.2.1.comp_continuous hmin fun x => min_le_left T x
  have hX (u : ℝ) : r.X u ∈ Icc 0 fullTurn := by
    rw [← congrFun hfX u]
    exact (ha.1.2.2.2 _ (min_le_left T u)).1
  have hc : Continuous fun x => r.cut (min T x) :=
    (continuousOn_cut_upto hU T hX ha.2).comp_continuous hmin fun x => min_le_left T x
  have h : r.X = fun x => fullTurn - r.cut (min T x) := by
    funext x
    unfold PlaneRay.cut
    rw [← congrFun hfX x]
    ring
  exact ⟨⟨hU, hη⟩, h ▸ continuous_const.sub hc⟩

theorem pathDescent_of (p : PairParameters) : PathDescent p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [hfib] with c hc
  intro _ V a hV ha haP
  have hprob : IsProbabilityMeasure (L c) := hc.1
  have : StandardBorelSpace AnnularCut := cut_standard
  have : StandardBorelSpace (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) :=
    LQGMetric.standardBorelSpace_distOn _
  have : Nonempty (markedHistory M) := nonempty_of_isProbabilityMeasure (L c)
  have : StandardBorelSpace (markedHistory M) :=
    inferInstanceAs (StandardBorelSpace ((ℕ → AnnularCut) × Fld (win (pt ⁻¹' (M.region \ {pt 0})))))
  exact N27_1.RayMarginal.ae_map_ray_pred ha
    (haP.mono fun x h => stopped_mem_planeCont h.1 ⟨h.2.1.1, h.2.1.2.1⟩)
    (B := fun r => r.stoppedAt V ∧ r.admissibleTo (r.exitTime V) ∧
      ((p.seed c).ρ = 0 → r.passiveTo (r.exitTime V)))
    (haP.mono fun x h => ⟨h.1, ⟨h.2.1.1, h.2.1.2.1⟩, fun _ => h.2.1.2⟩)

theorem exteriorExit_of (p : PairParameters) (hF : FieldExtend p) (hD : PathDescent p)
    (hE : ExteriorMarkov p) : ExteriorExit p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h1 := hF M hM hm s μ hs R hR ζ ⟨hζ.1, hζ.2.1⟩ L hL hRL hfib
  have h2 := hE M hM hm s μ hs R hR ζ ⟨hζ.1, hζ.2.1⟩ L hL hRL hfib
  have h3 := hD M hM hm s μ hs R hR ζ ⟨hζ.1, hζ.2.1⟩ L hL hRL hfib
  filter_upwards [h1, h2, h3] with c hc1 hc2 hc3
  intro hlaw V a hV ha haP
  obtain ⟨m, H, hU, hH, hG, hres⟩ := hc1 hlaw
  have hpair : AEMeasurable (fun x => (a x, H x)) (L c) := ha.prodMk hH.aemeasurable
  set J := (L c).map (fun x => (a x, H x)) with hJdef
  have hsnd : J.map Prod.snd = (L c).map H := by
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
    rfl
  have hfst : J.map Prod.fst = (L c).map a := by
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
    rfl
  have hm' : LocallyIntegrableOn m (points (win (pt ⁻¹' M.region))) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hU.2.2.2.2 z hz).1.continuousAt.continuousWithinAt)
      (win (pt ⁻¹' M.region)).isOpen.measurableSet
  have hP : IsProbabilityMeasure (L c) := hG.1
  have hGJ : GFF J Prod.snd m :=
    N22_1Fin.gff_map hm' hG ((Measure.isProbabilityMeasure_map_iff hpair).2 hP) measurable_snd hsnd
  have hrayQ : Measurable rayQ :=
    Measurable.of_eval fun r => N22_1Fin.measurable_rayη (r : ℝ)
  refine ⟨m, J, hU, ⟨hGJ, ?_, fun τ hτ => hc2 hlaw V a hV ha haP m H hU hH hG hres τ hτ⟩, ?_⟩
  · have h4 := hc3 hlaw V a hV ha haP
    rw [← hfst] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  · show J.map (rayQ ∘ Prod.fst) = _
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable (hrayQ.comp measurable_fst).aemeasurable hpair]
    rfl

theorem exitField_of_three (p : PairParameters) (hp : p.good) (hF : FieldExtend p)
    (hE : ExteriorMarkov p) (hUniq : ExteriorRayUnique) (hCut : CutField p) : ExitField p :=
  exitField_of_parts p hp (exteriorExit_of p hF (pathDescent_of p) hE) hUniq hCut

end IGBlueprint.Root80_5

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

theorem steps_props (l : List (ℝ × ℝ)) :
    Measurable (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) ∧
    (∀ x : ℝ, |(l.map fun m => if m.1 ≤ x then m.2 else 0).sum| ≤ (l.map fun m => |m.2|).sum) ∧
    ∀ y : ℝ, (∀ m ∈ l, m.1 ≠ y) →
      ContinuousAt (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) y := by
  induction l with
  | nil => exact ⟨by simp, by simp, fun y _ => by simpa using continuousAt_const⟩
  | cons a l ih =>
    refine ⟨?_, fun x => ?_, fun y hy => ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact (Measurable.ite (measurableSet_Ici : MeasurableSet (Ici a.1)) measurable_const
        measurable_const).add ih.1
    · simp only [List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih.2.1 x))
      split_ifs <;> simp
    · simp only [List.map_cons, List.sum_cons]
      refine ContinuousAt.add ?_ (ih.2.2 y fun m hm => hy m (List.mem_cons_of_mem _ hm))
      rcases lt_or_gt_of_ne (hy a List.mem_cons_self) with h | h
      · refine (continuousAt_const (y := a.2)).congr ?_
        filter_upwards [Ioi_mem_nhds h] with x hx
        rw [if_pos (le_of_lt hx)]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds h] with x hx
        rw [if_neg (not_le.2 hx)]

theorem harmonic_diskMean (p : PairParameters) (M : OuterObservation) :
    InnerProductSpace.HarmonicOnNhd (M.diskMean p) D := by
  obtain ⟨hm, hb, hc⟩ := steps_props M.jumps
  set T : ℝ := fullTurn with hT
  set f : ℝ → ℝ := fun y => M.boundary.value y + AnnularCut.γ p * max 0 (min y T) with hf
  have hfm : Measurable f :=
    Measurable.add hm (measurable_const.mul (measurable_const.max (measurable_id.min measurable_const)))
  have hfb : ∀ y, |f y| ≤ (M.jumps.map fun m => |m.2|).sum + |AnnularCut.γ p| * max 0 T := by
    intro y
    refine (abs_add_le _ _).trans (add_le_add (hb y) ?_)
    rw [abs_mul, abs_of_nonneg (le_max_left 0 (min y T))]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_right _ _)) (abs_nonneg _)
  obtain ⟨h, hh, hhb, hht⟩ := IGBlueprint.Fill.exists_bounded_harmonic f hfm _ hfb
  have hex : ∃ h : ℂ → ℝ, Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto h (𝓝[D] (cis y))
        (𝓝 (M.boundary.value y + AnnularCut.γ p*y)) := by
    refine ⟨h, ?_, ⟨_, fun z hz => hhb z (IGBlueprint.Fill.D_ball ▸ hz)⟩, fun y hy hyc => ?_⟩
    · show InnerProductSpace.HarmonicOnNhd h D
      rw [IGBlueprint.Fill.D_ball]
      exact hh
    have hfy : ContinuousAt f y := by
      refine ContinuousAt.add (hc y fun m hmj e => hyc ?_)
        (continuousAt_const.mul (continuousAt_const.max (continuousAt_id.min continuousAt_const)))
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hmj, e⟩)
    have hfv : f y = M.boundary.value y + AnnularCut.γ p * y := by
      simp only [hf]
      rw [min_eq_left (le_of_lt hy.2), max_eq_right (le_of_lt hy.1)]
    have h1 := hht y hy hfy
    rw [hfv, ← IGBlueprint.Fill.D_ball] at h1
    exact h1
  exact (Classical.epsilon_spec hex).1

theorem fieldExtend_of (p : PairParameters) : FieldExtend p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [hfib] with c hc hlaw
  have hprob : IsProbabilityMeasure (L c) := hc.1
  set T : Set Sph := M.paths.1.trace ∪ M.paths.2.trace with hT
  have h1 : pole ∈ M.paths.1.trace := ⟨1, unitInterval.one_mem, hM.1⟩
  have hcl : ∀ a : Curve, IsClosed a.trace := fun a => by
    have e : a.trace = range a.rep := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [e]
    exact (isCompact_range a.rep.continuous).isClosed
  have hTc : IsClosed T := (hcl _).union (hcl _)
  have hreg : M.region = connectedComponentIn Tᶜ (pt 0) := rfl
  have hUo : IsOpen (pt ⁻¹' M.region) := by
    rw [hreg]
    exact hTc.isOpen_compl.connectedComponentIn.preimage OnePoint.continuous_coe
  have hpt : ∀ y ∈ M.region, pt (value y) = y := by
    intro y hy
    have hne : y ≠ pole := fun e => by
      rw [hreg] at hy
      exact connectedComponentIn_subset _ _ hy (e ▸ Or.inl h1)
    revert hne
    induction y using OnePoint.rec with
    | infty => exact fun hne => (hne rfl).elim
    | coe z => exact fun _ => rfl
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, -⟩ := hM.2.2.2.1
  set F : ℂ → ℂ := localCoord M.diskChart with hF
  have hdisc : ∀ z ∈ D, pt z ∈ disc := fun z hz => mem_image_of_mem pt hz
  have hchart : ∀ z ∈ D, pt (F z) = M.diskChart (pt z) := fun z hz =>
    hpt _ (hbij.mapsTo (hdisc z hz))
  have hFb : BijOn F D (pt ⁻¹' M.region) := by
    refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun u hu => ?_⟩
    · show pt (F z) ∈ M.region
      rw [hchart z hz]
      exact hbij.mapsTo (hdisc z hz)
    · have e' : M.diskChart (pt z) = M.diskChart (pt w) := by
        rw [← hchart z hz, ← hchart w hw, e]
      exact OnePoint.coe_eq_coe.1 (hbij.injOn (hdisc z hz) (hdisc w hw) e')
    · obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hbij.surjOn (show pt u ∈ M.region from hu)
      refine ⟨z, hz, ?_⟩
      show value (M.diskChart (pt z)) = u
      rw [hq]
      rfl
  have hFd : DifferentiableOn ℂ F D := by
    intro z hz
    refine (hdiff z (hdisc z hz) fun e => ?_).differentiableWithinAt
    have h := hbij.mapsTo (hdisc z hz)
    rw [e, hreg] at h
    exact connectedComponentIn_subset _ _ h (Or.inl h1)
  have hF0 : F 0 = 0 := by
    show value (M.diskChart (pt 0)) = 0
    rw [hM.2.2.1]
    rfl
  have hU0 : pt ⁻¹' (M.region \ {pt 0}) = (pt ⁻¹' M.region) \ {0} := by
    ext z
    exact and_congr_right fun _ => not_congr OnePoint.coe_eq_coe
  obtain ⟨m, H, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    IGBlueprint.Fill.field_core (P := L c) hU0 hUo hFd hFb hF0 (harmonic_diskMean p M) c
      (fun x : markedHistory M => x.2) hlaw
  exact ⟨m, H, ⟨g1, g2, g3, g4, g5⟩, g6, g7, g8⟩

end IGBlueprint.Root80_5

open IGBlueprint.Lib.N79_2

section File_w2_Cylinder

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2

open scoped Real

namespace IGBlueprint

namespace AnnularCut

end AnnularCut

end IGBlueprint

end

end File_w2_Cylinder

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

end IGBlueprint.QLines

namespace IGBlueprint.Root80_5

open MeasureTheory Set Topology

theorem cutField_of (p : PairParameters) : CutField p := by
  intro I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, -, -, hreg, hO, -, hpole, -⟩ := IGBlueprint.QLines.cut_data hI hg hs
  have h0 : pt 0 ∉ I.region := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact fun h' => h'.2 h
  have hopen : IsOpen (pt ⁻¹' I.region) := by
    have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
    rw [hreg]
    exact (hO.inter hdom).preimage OnePoint.continuous_coe
  have hne : (points I.window).Nonempty := by
    have hw : ((Real.exp (-(I.modulus / 2)) : ℝ) : ℂ) ∈ ringSet I.modulus := by
      have hn : ‖((Real.exp (-(I.modulus / 2)) : ℝ) : ℂ)‖ = Real.exp (-(I.modulus / 2)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine ⟨?_, ?_⟩
      · rw [hn]; exact Real.exp_lt_exp.2 (by linarith)
      · rw [hn, Real.exp_lt_one_iff]; linarith
    have h := hF.1.2.2.1.mapsTo (mem_image_of_mem pt hw)
    have hz : I.map (pt ((Real.exp (-(I.modulus / 2)) : ℝ) : ℂ)) ∈ I.region := hreg ▸ h
    obtain ⟨z, hz'⟩ := OnePoint.ne_infty_iff_exists.1
      (show I.map (pt ((Real.exp (-(I.modulus / 2)) : ℝ) : ℂ)) ≠ pole from
        fun hp => hpole (hp ▸ h.1))
    refine ⟨z, ?_⟩
    have h' : z ∈ pt ⁻¹' I.region := by
      show pt z ∈ I.region
      exact Set.mem_of_eq_of_mem hz' hz
    exact interior_maximal subset_rfl hopen h'
  have hadm := IGBlueprint.QLines.cut_window_admissible hI
  have hc : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (IGBlueprint.QLines.physicalMean_harmonic p hI z hz).1.continuousAt.continuousWithinAt
  exact ⟨h0, hne, hadm, IGBlueprint.Lib.N25_2.gff_gffLaw hadm
    (hc.locallyIntegrableOn I.window.isOpen.measurableSet)⟩

/-- `ExitField` from the exterior Markov property and the exterior uniqueness. -/
theorem exitField_of_two (p : PairParameters) (hp : p.good) (hE : ExteriorMarkov p)
    (hUniq : ExteriorRayUnique) : ExitField p :=
  exitField_of_three p hp (fieldExtend_of p) hE hUniq (cutField_of p)

end IGBlueprint.Root80_5

noncomputable section

section Levels

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib LQGMetric

open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root80_5

/-- Limit of conditional expectations: the values on an event of the small σ-algebra pass from the
larger σ-algebras to the small one. -/
theorem condExp_eq_of_limit {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P]
    (G : MeasurableSpace Ω) (Gn : ℕ → MeasurableSpace Ω) (hG : G ≤ mΩ) (hGn : ∀ n, Gn n ≤ mΩ)
    (hle : ∀ n, G ≤ Gn n) (f g : Ω → ℂ) (gn : ℕ → Ω → ℂ) (hf : Integrable f P) (C : ℝ)
    (hfC : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) (E B : Set Ω) (hB : MeasurableSet[G] B)
    (hEB : ∀ᵐ ω ∂P, ω ∈ E ↔ ω ∈ B) (hg : AEStronglyMeasurable[G] g P) (En : ℕ → Set Ω)
    (hn : ∀ n, ∀ᵐ ω ∂P, ω ∈ En n → P[f | Gn n] ω = gn n ω)
    (hE : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop, ω ∈ En n)
    (hlim : ∀ᵐ ω ∂P, ω ∈ E → Tendsto (fun n => gn n ω) atTop (𝓝 (g ω))) :
    ∀ᵐ ω ∂P, ω ∈ E → P[f | G] ω = g ω := by
  have hBm : MeasurableSet[mΩ] B := hG B hB
  have key : ∀ᵐ ω ∂P, ω ∈ B → Tendsto (fun n => P[f | Gn n] ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ae_all_iff.2 hn, hE, hlim, hEB] with ω h1 h2 h3 h4 hω
    have hωE := h4.2 hω
    refine (h3 hωE).congr' ?_
    filter_upwards [h2 hωE] with n hω' using (h1 n hω').symm
  have hbd : ∀ n, ∀ᵐ ω ∂P, ‖P[f | Gn n] ω‖ ≤ C := fun n => ae_bdd_norm_condExp_of_ae_bdd_norm hfC
  have hgC : ∀ᵐ ω ∂P, ω ∈ B → ‖g ω‖ ≤ C := by
    filter_upwards [key, ae_all_iff.2 hbd] with ω h1 h2 hω
    exact le_of_tendsto (h1 hω).norm (Eventually.of_forall h2)
  have hgB : Integrable (B.indicator g) P := by
    refine Integrable.of_bound ((hg.mono hG).indicator hBm) (max C 0) ?_
    filter_upwards [hgC] with ω h
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]; exact (h hω).trans (le_max_left _ _)
    · rw [indicator_of_notMem hω, norm_zero]; exact le_max_right _ _
  have hint : ∀ A, MeasurableSet[G] A → ∫ ω in A, B.indicator g ω ∂P = ∫ ω in A, B.indicator f ω ∂P := by
    intro A hA
    have hAB : MeasurableSet[G] (A ∩ B) := hA.inter hB
    have hABm : MeasurableSet[mΩ] (A ∩ B) := hG _ hAB
    rw [setIntegral_indicator hBm, setIntegral_indicator hBm]
    have h1 : ∀ n, ∫ ω in A ∩ B, P[f | Gn n] ω ∂P = ∫ ω in A ∩ B, f ω ∂P := fun n =>
      setIntegral_condExp (hGn n) hf (hle n _ hAB)
    have h2 : Tendsto (fun n => ∫ ω in A ∩ B, P[f | Gn n] ω ∂P) atTop (𝓝 (∫ ω in A ∩ B, g ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => integrable_condExp.aestronglyMeasurable.restrict) (integrable_const C)
        (fun n => ae_restrict_of_ae (hbd n)) ?_
      filter_upwards [ae_restrict_of_ae key, ae_restrict_mem hABm] with ω h hω using h hω.2
    simp only [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  have hmain : B.indicator g =ᵐ[P] P[B.indicator f | G] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG (hf.indicator hBm)
      (fun s _ _ => hgB.integrableOn) (fun s hs _ => hint s hs) ?_
    obtain ⟨g', hg', hgg'⟩ := hg
    refine ⟨B.indicator g', hg'.indicator hB, ?_⟩
    filter_upwards [hgg'] with ω h
    simp only [indicator_apply, h]
  filter_upwards [hmain, condExp_indicator hf hB, hEB] with ω h1 h2 h3 hω
  have hωB := h3.1 hω
  rw [h2, indicator_of_mem hωB, indicator_of_mem hωB] at h1
  exact h1.symm

/-- Integral against a measure which is a mixture of probability measures. -/
theorem integral_of_mixture {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (K : Y → Measure X) (hK : AEMeasurable K μ)
    (ν : Measure X) [IsFiniteMeasure ν] (h : ∀ S, MeasurableSet S → ν S = ∫⁻ y, K y S ∂μ)
    (f : X → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂ν = ∫ y, ∫ x, f x ∂K y ∂μ := by
  set η : Kernel Y X := ⟨hK.mk K, hK.measurable_mk⟩ with hη
  have hb : ν = (η ∘ₖ Kernel.const Unit μ) () := by
    ext S hS
    rw [h S hS, Kernel.comp_apply' _ _ _ hS, Kernel.const_apply]
    exact lintegral_congr_ae (hK.ae_eq_mk.mono fun y hy => by
      show K y S = hK.mk K y S
      rw [← hy])
  have hi : Integrable f ((η ∘ₖ Kernel.const Unit μ) ()) :=
    hb ▸ Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  rw [hb, Kernel.integral_comp hi, Kernel.const_apply]
  exact integral_congr_ae (hK.ae_eq_mk.mono fun y hy => by
    show ∫ x, f x ∂hK.mk K y = ∫ x, f x ∂K y
    rw [← hy])

/-- A disintegration over an observable: the law is the mixture, and each property which holds almost
surely holds on almost every fibre, where moreover the observable has its value. -/
theorem fibre_facts {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure X) (F : X → Y) (hF : Measurable F) (κ : Y → Measure X) (h : Given P F id κ) :
    (∀ S, MeasurableSet S → P S = ∫⁻ y, κ y S ∂P.map F) ∧
    (∀ Q : X → Prop, (∀ᵐ x ∂P, Q x) → ∀ᵐ y ∂P.map F, ∀ᵐ x ∂κ y, Q x ∧ F x = y) := by
  obtain ⟨-, -, hκ, -, hdis⟩ := h
  have hco : ∀ B : Set X, MeasurableSet B → AEMeasurable (fun y => κ y B) (P.map F) :=
    fun B hB => (Measure.measurable_coe hB).comp_aemeasurable hκ
  have hset : ∀ (A : Set Y) (B : Set X), MeasurableSet A → MeasurableSet B →
      P {x | F x ∈ A ∧ x ∈ B} = ∫⁻ y in A, κ y B ∂P.map F := by
    intro A B hA hB
    have h1 := hdis A B hA hB
    simp only [id_eq] at h1
    rw [h1, Measure.restrict_map hF hA, lintegral_map' _ hF.aemeasurable]
    rw [← Measure.restrict_map hF hA]
    exact (hco B hB).restrict
  have hmix : ∀ S, MeasurableSet S → P S = ∫⁻ y, κ y S ∂P.map F := by
    intro S hS
    have h1 := hset univ S .univ hS
    simpa using h1
  refine ⟨hmix, fun Q hQ => ?_⟩
  have hQ' : ∀ᵐ y ∂P.map F, ∀ᵐ x ∂κ y, Q x := by
    obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
    rw [hmix N hN, lintegral_eq_zero_iff' (hco N hN)] at h0
    filter_upwards [h0] with y hy
    exact ae_iff.2 (measure_mono_null hsub hy)
  obtain ⟨S, hSm, hS⟩ := exists_seq_separating Y MeasurableSet.empty univ
  have hzero : ∀ A : Set Y, MeasurableSet A → ∀ᵐ y ∂P.map F, y ∈ A → κ y (F ⁻¹' Aᶜ) = 0 := by
    intro A hA
    have h1 := hset A (F ⁻¹' Aᶜ) hA (hF hA.compl)
    have h2 : {x | F x ∈ A ∧ x ∈ F ⁻¹' Aᶜ} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx.2 hx.1
    rw [h2, measure_empty] at h1
    exact (setLIntegral_eq_zero_iff' hA (hco _ (hF hA.compl)).restrict).1 h1.symm
  have h1 : ∀ᵐ y ∂P.map F, ∀ n, (y ∈ S n → κ y (F ⁻¹' (S n)ᶜ) = 0) ∧
      (y ∈ (S n)ᶜ → κ y (F ⁻¹' (S n)ᶜᶜ) = 0) :=
    ae_all_iff.2 fun n => (hzero _ (hSm n)).and (hzero _ (hSm n).compl)
  filter_upwards [hQ', h1] with y hy h2
  have h3 : ∀ᵐ x ∂κ y, ∀ n, F x ∈ S n ↔ y ∈ S n := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hyn : y ∈ S n
    · have h4 : ∀ᵐ x ∂κ y, F x ∈ S n := by
        rw [ae_iff]
        exact (h2 n).1 hyn
      exact h4.mono fun x hx => iff_of_true hx hyn
    · have h4 : ∀ᵐ x ∂κ y, F x ∉ S n := by
        rw [ae_iff]
        have h5 := (h2 n).2 hyn
        rw [compl_compl] at h5
        simp only [not_not]
        exact h5
      exact h4.mono fun x hx => iff_of_false hx hyn
  filter_upwards [hy, h3] with x hx h4
  exact ⟨hx, hS _ (mem_univ _) _ (mem_univ _) h4⟩

/-- The characteristic function of a free field on an admissible window. -/
theorem integral_cis_gffLaw_window {U : Window} (hU : LQGMetric.ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (χ : Test U) :
    0 ≤ greenCov (points U) χ χ ∧
      ∫ h, cis (h χ) ∂gffLaw U m = charGaussian (∫ z, m z * χ z) (greenCov (points U) χ χ) := by
  obtain ⟨hP, -, hX⟩ := IGBlueprint.Lib.N25_2.gff_gffLaw hU hm
  set P := gffLaw U m with hPdef
  set c := ∫ z, m z * χ z with hc0
  have hG : HasGaussianLaw (fun h : Fld U => h χ - c) P := hX.gaussian.hasGaussianLaw_eval χ
  have hmeas : AEMeasurable (fun h : Fld U => h χ - c) P := (hX.measurable χ).aemeasurable
  have hmap := hG.map_eq_gaussianReal
  have hc : ∫ h, (h χ - c) ∂P = 0 := hX.centered χ
  have hvar : Var[fun h => h χ - c; P] = greenCov (points U) χ χ := by
    rw [← covariance_self hmeas]
    exact hX.covariance_eq χ χ
  refine ⟨hvar ▸ variance_nonneg _ _, ?_⟩
  have e1 : ∫ h, cis (h χ - c) ∂P = charFun (P.map fun h => h χ - c) 1 := by
    rw [charFun_apply_real, integral_map hmeas (by fun_prop)]
    simp [cis]
  have e2 : ∀ h : Fld U, cis (h χ) = cis (h χ - c) * cis c := by
    intro h
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e2]
  rw [integral_mul_const, e1, hmap, charFun_gaussianReal, hc,
    Real.coe_toNNReal _ (variance_nonneg _ _)]
  simp only [hvar]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The events which, on the fibre of `i`, are known to `F i`. -/
def indexSigma {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Countable ι] (P : Measure Ω)
    (F : ι → MeasurableSpace Ω) (lam : Ω → ι)
    (hl : ∀ i, Known P (F i) {x | lam x = i}) : MeasurableSpace Ω where
  MeasurableSet' S := MeasurableSet[mΩ] S ∧ ∀ i, Known P (F i) (S ∩ {x | lam x = i})
  measurableSet_empty := ⟨MeasurableSet.empty, fun i => ⟨∅, @MeasurableSet.empty Ω (F i),
    ae_of_all _ fun x => by simp⟩⟩
  measurableSet_compl S hS := by
    refine ⟨hS.1.compl, fun i => ?_⟩
    obtain ⟨B, hB, hBae⟩ := hS.2 i
    obtain ⟨L, hL, hLae⟩ := hl i
    refine ⟨L \ B, hL.diff hB, ?_⟩
    filter_upwards [hBae, hLae] with x h1 h2
    simp only [mem_inter_iff, mem_setOf_eq] at h1 h2
    simp only [mem_inter_iff, mem_compl_iff, mem_diff, mem_setOf_eq, ← h1, ← h2]
    tauto
  measurableSet_iUnion S hS := by
    refine ⟨MeasurableSet.iUnion fun n => (hS n).1, fun i => ?_⟩
    have h0 : ∀ n, ∃ B : Set Ω, MeasurableSet[F i] B ∧
        ∀ᵐ x ∂P, x ∈ S n ∩ {x | lam x = i} ↔ x ∈ B := fun n => (hS n).2 i
    choose B hB hBae using h0
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, ?_⟩
    filter_upwards [ae_all_iff.2 hBae] with x hx
    simp only [mem_inter_iff, mem_iUnion, mem_setOf_eq] at hx ⊢
    constructor
    · rintro ⟨⟨n, hn⟩, h⟩
      exact ⟨n, (hx n).1 ⟨hn, h⟩⟩
    · rintro ⟨n, hn⟩
      have h := (hx n).2 hn
      exact ⟨⟨n, h.1⟩, h.2⟩

/-- Conditional expectation given a σ-algebra stopped at a random index. The index takes countably
many values; before it is known to be `i`, the σ-algebra `F i` is known. -/
theorem condExp_random_index {Ω ι : Type} (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    [Countable ι] [Nonempty ι]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℂ) (hf : Integrable f P)
    (F : ι → MeasurableSpace Ω) (hF : ∀ i, F i ≤ mΩ) (W : ι → Set Ω)
    (hW : ∀ i, MeasurableSet[F i] (W i)) (Φ : ι → Ω → ℂ)
    (hΦm : ∀ i, AEStronglyMeasurable[F i] (Φ i) P) (hΦb : ∀ i, ∀ᵐ x ∂P, x ∈ W i → ‖Φ i x‖ ≤ 1)
    (hmk : ∀ i (B : Set Ω), MeasurableSet[F i] B →
      ∫ x in B ∩ W i, f x ∂P = ∫ x in B ∩ W i, Φ i x ∂P)
    (lam : Ω → ι) (hG : G ≤ mΩ)
    (had : ∀ i (S : Set Ω), MeasurableSet[G] S → Known P (F i) (S ∩ {x | lam x = i})) :
    ∃ Gm : MeasurableSpace Ω, G ≤ Gm ∧ Gm ≤ mΩ ∧
      ∀ᵐ x ∂P, x ∈ W (lam x) → P[f | Gm] x = Φ (lam x) x := by
  have hl : ∀ i, Known P (F i) {x | lam x = i} := fun i => by
    simpa using had i univ (@MeasurableSet.univ Ω G)
  have hGmdef : ∀ S, MeasurableSet[indexSigma P F lam hl] S ↔
      MeasurableSet[mΩ] S ∧ ∀ i, Known P (F i) (S ∩ {x | lam x = i}) := fun S => Iff.rfl
  have hGmle : indexSigma P F lam hl ≤ mΩ := fun S hS => ((hGmdef S).1 hS).1
  have hGGm : G ≤ indexSigma P F lam hl := fun S hS => (hGmdef S).2 ⟨hG S hS, fun i => had i S hS⟩
  refine ⟨indexSigma P F lam hl, hGGm, hGmle, ?_⟩
  -- measurable versions of the events `lam = i` and of the values
  have h0 : ∀ i, ∃ L : Set Ω, MeasurableSet[F i] L ∧ ∀ᵐ x ∂P, x ∈ {x | lam x = i} ↔ x ∈ L := hl
  choose L hLm hLae using h0
  set D : ι → Set Ω := fun i => L i ∩ W i with hD
  have hDF : ∀ i, MeasurableSet[F i] (D i) := fun i => (hLm i).inter (hW i)
  have hDm : ∀ i, MeasurableSet[mΩ] (D i) := fun i => hF i _ (hDF i)
  set Φ' : ι → Ω → ℂ := fun i => (hΦm i).mk (Φ i) with hΦ'
  have hΦ'F : ∀ i, Measurable[F i] (Φ' i) := fun i => (hΦm i).stronglyMeasurable_mk.measurable
  have hΦ'm : ∀ i, Measurable[mΩ] (Φ' i) := fun i => (hΦ'F i).mono (hF i) le_rfl
  have hΦ'ae : ∀ i, ∀ᵐ x ∂P, Φ i x = Φ' i x := fun i => (hΦm i).ae_eq_mk
  have hDlam : ∀ᵐ x ∂P, ∀ i, x ∈ D i ↔ lam x = i ∧ x ∈ W i := by
    filter_upwards [ae_all_iff.2 hLae] with x hx i
    have h1 : lam x = i ↔ x ∈ L i := hx i
    rw [h1]
    exact Iff.rfl
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  set E : Set Ω := ⋃ i, D i with hE
  have hEm : MeasurableSet[mΩ] E := MeasurableSet.iUnion hDm
  have hex : ∀ x, ∃ n, x ∈ D (e n) ∨ x ∉ E := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨n, rfl⟩ := he i
      exact ⟨n, Or.inl hi⟩
    · exact ⟨0, Or.inr hx⟩
  set g : Ω → ℂ := fun x => (D (e (Nat.find (hex x)))).indicator (Φ' (e (Nat.find (hex x)))) x
    with hg
  have hgm : Measurable[mΩ] g :=
    Measurable.find (f := fun n => (D (e n)).indicator (Φ' (e n)))
      (p := fun n x => x ∈ D (e n) ∨ x ∉ E)
      (fun n => (hΦ'm _).indicator (hDm _)) (fun n => (hDm _).union hEm.compl) hex
  have hgval : ∀ᵐ x ∂P, x ∈ E → x ∈ W (lam x) ∧ x ∈ D (lam x) ∧ g x = Φ' (lam x) x := by
    filter_upwards [hDlam] with x hx hxE
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxE
    have h1 := (hx i).1 hi
    have h2 : x ∈ W (lam x) := h1.1 ▸ h1.2
    have h3 : x ∈ D (lam x) := h1.1.symm ▸ hi
    refine ⟨h2, h3, ?_⟩
    have h4 : x ∈ D (e (Nat.find (hex x))) :=
      (Nat.find_spec (hex x)).resolve_right (not_not.2 hxE)
    have h5 := ((hx _).1 h4).1
    show (D (e (Nat.find (hex x)))).indicator (Φ' (e (Nat.find (hex x)))) x = Φ' (lam x) x
    rw [indicator_of_mem h4, ← h5]
  have hg0 : ∀ x, x ∉ E → g x = 0 := by
    intro x hx
    exact indicator_of_notMem (fun h => hx (mem_iUnion.2 ⟨_, h⟩)) _
  have hWE : ∀ᵐ x ∂P, x ∈ W (lam x) ↔ x ∈ E := by
    filter_upwards [hDlam, hgval] with x h1 h2
    exact ⟨fun h => mem_iUnion.2 ⟨lam x, (h1 _).2 ⟨rfl, h⟩⟩, fun h => (h2 h).1⟩
  have hgC : ∀ᵐ x ∂P, ‖g x‖ ≤ 1 := by
    filter_upwards [hgval, ae_all_iff.2 hΦb, ae_all_iff.2 hΦ'ae] with x h1 h2 h3
    by_cases hx : x ∈ E
    · obtain ⟨h4, -, h5⟩ := h1 hx
      rw [h5, ← h3]
      exact h2 _ h4
    · rw [hg0 x hx, norm_zero]
      exact zero_le_one
  have hgi : Integrable g P := Integrable.of_bound hgm.aestronglyMeasurable 1 hgC
  -- on the fibre of `i`, `g` is read from `F i`
  have hgfib : ∀ i, ∀ᵐ x ∂P, lam x = i → g x = (W i).indicator (Φ' i) x := by
    intro i
    filter_upwards [hDlam, hgval] with x h1 h2 hl
    by_cases hx : x ∈ W i
    · have h3 : x ∈ D i := (h1 i).2 ⟨hl, hx⟩
      rw [indicator_of_mem hx, (h2 (mem_iUnion.2 ⟨i, h3⟩)).2.2, hl]
    · rw [indicator_of_notMem hx]
      refine hg0 x fun hxE => hx ?_
      have h3 := (h2 hxE).1
      rwa [hl] at h3
  have hgGm : Measurable[indexSigma P F lam hl] g := by
    intro T hT
    refine (hGmdef _).2 ⟨hgm hT, fun i => ?_⟩
    refine ⟨((W i).indicator (Φ' i)) ⁻¹' T ∩ L i,
      (((hΦ'F i).indicator (hW i)) hT).inter (hLm i), ?_⟩
    filter_upwards [hgfib i, hLae i] with x h1 h2
    have h3 : lam x = i ↔ x ∈ L i := h2
    show (g x ∈ T ∧ lam x = i) ↔ ((W i).indicator (Φ' i) x ∈ T ∧ x ∈ L i)
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨h1 h5 ▸ h4, h3.1 h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨(h1 (h3.2 h5)).symm ▸ h4, h3.2 h5⟩
  have hEGm : MeasurableSet[indexSigma P F lam hl] E := by
    refine (hGmdef _).2 ⟨hEm, fun i => ?_⟩
    refine ⟨D i, hDF i, ?_⟩
    filter_upwards [hDlam, hgval] with x h1 h2
    show (x ∈ E ∧ lam x = i) ↔ x ∈ D i
    constructor
    · rintro ⟨h3, h4⟩
      exact (h1 i).2 ⟨h4, h4 ▸ (h2 h3).1⟩
    · intro h3
      exact ⟨mem_iUnion.2 ⟨i, h3⟩, ((h1 i).1 h3).1⟩
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) D) := by
    intro i j hij
    refine measure_mono_null (t := {x | ¬ ∀ i, x ∈ D i ↔ lam x = i ∧ x ∈ W i}) (fun x hx => ?_)
      (ae_iff.1 hDlam)
    intro h
    exact hij (((h i).1 hx.1).1.symm.trans ((h j).1 hx.2).1)
  have hint : ∀ S, MeasurableSet[indexSigma P F lam hl] S →
      ∫ x in S, g x ∂P = ∫ x in S, E.indicator f x ∂P := by
    intro S hS
    obtain ⟨hSm, hSk⟩ := (hGmdef S).1 hS
    have hgE : g = E.indicator g := by
      funext x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hg0 x hx]
    conv_lhs => rw [hgE]
    rw [setIntegral_indicator hEm, setIntegral_indicator hEm]
    have hSE : S ∩ E = ⋃ i, S ∩ D i := by rw [hE, inter_iUnion]
    have hd : Pairwise (Function.onFun (AEDisjoint P) fun i => S ∩ D i) := fun i j hij =>
      (hdisj hij).mono inter_subset_right inter_subset_right
    have hn : ∀ i, NullMeasurableSet (S ∩ D i) P := fun i => (hSm.inter (hDm i)).nullMeasurableSet
    rw [hSE, integral_iUnion_ae hn hd hgi.integrableOn, integral_iUnion_ae hn hd hf.integrableOn]
    refine tsum_congr fun i => ?_
    obtain ⟨B, hB, hBae⟩ := hSk i
    have hset : (S ∩ D i : Set Ω) =ᵐ[P] (B ∩ W i : Set Ω) := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [hBae, hDlam] with x h1 h2
      have h3 : (x ∈ S ∧ lam x = i) ↔ x ∈ B := h1
      show (x ∈ S ∧ x ∈ D i) ↔ (x ∈ B ∧ x ∈ W i)
      rw [h2 i, ← h3, and_assoc]
    have hgΦ : ∫ x in S ∩ D i, g x ∂P = ∫ x in S ∩ D i, Φ i x ∂P := by
      refine setIntegral_congr_ae (hSm.inter (hDm i)) ?_
      filter_upwards [hDlam, hgval, hΦ'ae i] with x h1 h2 h3 hx
      have h4 := (h1 i).1 hx.2
      rw [(h2 (mem_iUnion.2 ⟨i, hx.2⟩)).2.2, h4.1, h3]
    rw [hgΦ, setIntegral_congr_set hset, setIntegral_congr_set hset]
    exact (hmk i B hB).symm
  have hmain : g =ᵐ[P] P[E.indicator f | indexSigma P F lam hl] :=
    ae_eq_condExp_of_forall_setIntegral_eq hGmle (hf.indicator hEm)
      (fun s _ _ => hgi.integrableOn) (fun s hs _ => hint s hs)
      (hgGm.stronglyMeasurable.aestronglyMeasurable)
  filter_upwards [hmain, condExp_indicator hf hEGm, hWE, hgval, ae_all_iff.2 hΦ'ae]
    with x h1 h2 h3 h4 h5 hx
  have hxE := h3.1 hx
  rw [h2, indicator_of_mem hxE] at h1
  rw [← h1, (h4 hxE).2.2, h5]

/-! ## Level cuts -/

theorem norm_levelChar_le (p : PairParameters) (c : ℝ) {J : AnnularCut} (hJ : J.marked) {U : Window}
    (φ : Test U) (h : tsupport φ ⊆ points J.window) : ‖levelChar p c φ J‖ ≤ 1 := by
  set ψ : Test J.window := ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩ with hψ
  have hadm := IGBlueprint.QLines.cut_window_admissible hJ
  have hmc : ContinuousOn (J.physicalMean p) (points J.window) := fun z hz =>
    (IGBlueprint.QLines.physicalMean_harmonic p hJ z hz).1.continuousAt.continuousWithinAt
  have h0 : 0 ≤ levelCov φ J :=
    (integral_cis_gffLaw_window hadm (hmc.locallyIntegrableOn (μ := volume)
      J.window.isOpen.measurableSet) ψ).1
  have h1 : ‖levelChar p c φ J‖ = Real.exp (-(levelCov φ J) / 2) := by
    unfold levelChar charGaussian
    rw [Complex.norm_exp]
    congr 1
    simp
    ring
  rw [h1, Real.exp_le_one_iff]
  linarith

end IGBlueprint.Root80_5

end Levels

end

end

end

end

end
