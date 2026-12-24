import IGBlueprint.Lib.N17_2Window
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N78_StubBanks
import IGBlueprint.Lib.N24_5RayCore
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-! Node 78.1, the stub as a hull (lem:singlestub, lem:annobserver). The disc coordinate of the stub
with its holes is a continuum with locally connected frontier and connected complement in the disc,
    so
the ring map exists; a single tip of the line is new. Together with `N78_StubBanks` this gives the
marked cut of a stub. -/

noncomputable section

namespace IGBlueprint.Lib.N78_StubHull
open IGBlueprint IGBlueprint.Lib Set Metric Complex Filter Topology
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N78_CutMap IGBlueprint.Lib.N78_RingMap

/-- The complement of a component of the complement of a closed connected set is connected. -/
theorem compl_component {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] {T : Set X} (hT : IsClosed T) (hTc : IsPreconnected T) (hne : T.Nonempty)
    (p : X) : IsPreconnected (connectedComponentIn Tᶜ p)ᶜ := by
  obtain ⟨t, ht⟩ := hne
  set C := connectedComponentIn Tᶜ p with hC
  have hTC : T ⊆ Cᶜ := fun x hx hxC => connectedComponentIn_subset _ _ hxC hx
  refine isPreconnected_of_forall t fun x hx => ?_
  by_cases hxT : x ∈ T
  · exact ⟨T, hTC, ht, hxT, hTc⟩
  set D := connectedComponentIn Tᶜ x with hD
  have hxD : x ∈ D := mem_connectedComponentIn hxT
  have hDo : IsOpen D := hT.isOpen_compl.connectedComponentIn
  have hDC : D ⊆ Cᶜ := fun y hyD hyC => by
    apply hx
    have h1 : connectedComponentIn Tᶜ y = D := (connectedComponentIn_eq hyD).symm
    have h2 : connectedComponentIn Tᶜ y = C := (connectedComponentIn_eq hyC).symm
    rw [← h2, h1]
    exact hxD
  obtain ⟨y, hyD, hyT⟩ : (closure D ∩ T).Nonempty := by
    by_contra h
    have hsub : closure D ⊆ Tᶜ := fun z hz hzT => h ⟨z, hz, hzT⟩
    have hcl : closure D ⊆ D :=
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure hxD) hsub
    have hclopen : IsClopen D := ⟨closure_subset_iff_isClosed.1 hcl, hDo⟩
    have htD : t ∈ D := by rw [hclopen.eq_univ ⟨x, hxD⟩]; trivial
    exact connectedComponentIn_subset _ _ htD ht
  have hD' : IsPreconnected (insert y D) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hyD subset_closure)
  refine ⟨T ∪ insert y D, union_subset hTC (insert_subset (hTC hyT) hDC), Or.inl ht,
    Or.inr (mem_insert_of_mem _ hxD), ?_⟩
  exact hTc.union y hyT (mem_insert _ _) hD'

/-- The points with modulus in an interval of positive numbers form a connected set. -/
theorem preconnected_norm {S : Set ℝ} (hS : IsPreconnected S) (h0 : S ⊆ Ioi 0) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ S} := by
  have e : {z : ℂ | ‖z‖ ∈ S}
      = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) '' S ×ˢ univ := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, a⟩, ⟨hr, -⟩, rfl⟩
      show ‖(r : ℂ) * Complex.exp ((a : ℂ) * I)‖ ∈ S
      rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h0 hr),
        Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [e]
  exact (hS.prod isPreconnected_univ).image _ (by fun_prop)

/-- **E1a.** The stub with its holes, in the outer disk coordinate, satisfies the hypotheses of the
ring uniformization. -/
theorem stub_hull {M : OuterObservation} (hM : M.good) {S : Curve} (h0 : S.start = pt 0)
    (hne : S.finish ≠ pt 0) (hF : stubFill S ⊆ M.region) :
    IsCompact (chartSet M S) ∧ IsConnected (chartSet M S) ∧ (chartSet M S).Nontrivial ∧
      chartSet M S ⊆ ball (0 : ℂ) 1 ∧ IsConnected (ball (0 : ℂ) 1 \ chartSet M S) ∧
      LocallyConnectedSpace (frontier (chartSet M S)) := by
  set T := S.trace with hT
  have hTcpt : IsCompact T := isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run S)
  have hTc : IsPreconnected T := isPreconnected_Icc.image _
      (IGBlueprint.Lib.N17_2Window.continuous_run S).continuousOn
  have hTne : T.Nonempty := ⟨_, 0, unitInterval.zero_mem, rfl⟩
  set C := connectedComponentIn Tᶜ pole with hC
  have hfill : stubFill S = Cᶜ := rfl
  have hTfill : T ⊆ stubFill S := fun x hx h => connectedComponentIn_subset _ _ h hx
  have hpf : pole ∉ stubFill S := fun h => pole_notMem_region hM (hF h)
  have hpT : pole ∉ T := fun h => hpf (hTfill h)
  have hCo : IsOpen C := hTcpt.isClosed.isOpen_compl.connectedComponentIn
  -- the plane pictures
  set k : ℂ → ℂ := fun u => value (M.diskChart (pt u)) with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := fun u hu =>
    ((chart_extended hM).1.2.2.2.2 u (mem_image_of_mem _ hu)
      (chart_ne hM hu)).differentiableWithinAt
  have hkpt : ∀ u ∈ ball (0:ℂ) 1, pt (k u) = M.diskChart (pt u) := fun u hu =>
    pt_value (chart_ne hM hu)
  have hki : InjOn k (ball 0 1) := fun x hx y hy e => by
    refine chart_inj hM hx hy ?_
    show M.diskChart (pt x) = M.diskChart (pt y)
    rw [← hkpt x hx, ← hkpt y hy, e]
  set Fc : Set ℂ := pt ⁻¹' stubFill S with hFc
  set Tc : Set ℂ := pt ⁻¹' T with hTcd
  have himg : ∀ A : Set Sph, pole ∉ A → pt '' (pt ⁻¹' A) = A := by
    intro A hA
    rw [image_preimage_eq_iff]
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hA
    | coe z => exact ⟨z, rfl⟩
  have hcpt : ∀ A : Set Sph, IsCompact A → pole ∉ A → IsCompact (pt ⁻¹' A) := by
    intro A hA hp
    rw [OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff]
    exact (himg A hp).symm ▸ hA
  have hfillc : IsCompact (stubFill S) := (isClosed_stubFill S).isCompact
  have hFccpt : IsCompact Fc := hcpt _ hfillc hpf
  have hTccpt : IsCompact Tc := hcpt _ hTcpt hpT
  have hFW : Fc ⊆ k '' ball 0 1 := by
    intro w hw
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := (chart_extended hM).1.2.2.1.surjOn (hF hw)
    exact ⟨u, hu, congrArg value e⟩
  have hTF : Tc ⊆ Fc := preimage_mono hTfill
  set g := Function.invFunOn k (ball 0 1) with hg
  have hgc : ContinuousOn g (k '' ball 0 1) := continuousOn_invFunOn isOpen_ball hkd hki
  have hgm : ∀ w ∈ k '' ball 0 1, g w ∈ ball (0:ℂ) 1 ∧ k (g w) = w := fun w hw =>
    ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have hgk : ∀ u ∈ ball (0:ℂ) 1, g (k u) = u := fun u hu => hki.leftInvOn_invFunOn hu
  have hK : ∀ u, u ∈ chartSet M S ↔ u ∈ ball (0:ℂ) 1 ∧ k u ∈ Fc := by
    intro u
    refine and_congr_right fun hu => ?_
    show M.diskChart (pt u) ∈ stubFill S ↔ pt (k u) ∈ stubFill S
    rw [hkpt u hu]
  have hKim : chartSet M S = g '' Fc := by
    ext u
    rw [hK]
    constructor
    · rintro ⟨hu, hf⟩
      exact ⟨k u, hf, hgk u hu⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hgm w (hFW hw)).1, (hgm w (hFW hw)).2.symm ▸ hw⟩
  have hsub : chartSet M S ⊆ ball (0:ℂ) 1 := fun u hu => hu.1
  have hKcpt : IsCompact (chartSet M S) := hKim ▸ hFccpt.image_of_continuousOn (hgc.mono hFW)
  -- the two points
  have h0T : pt 0 ∈ T := h0 ▸ ⟨0, unitInterval.zero_mem, rfl⟩
  have h1T : S.finish ∈ T := ⟨1, unitInterval.one_mem, rfl⟩
  have hfp : S.finish ≠ pole := fun h => hpT (h ▸ h1T)
  have h0c : (0:ℂ) ∈ Tc := h0T
  have h1c : value S.finish ∈ Tc := by
    show pt (value S.finish) ∈ T
    rw [pt_value hfp]; exact h1T
  have hnt : (chartSet M S).Nontrivial := by
    rw [hKim]
    refine ⟨_, mem_image_of_mem g (hTF h0c), _, mem_image_of_mem g (hTF h1c), fun e => hne ?_⟩
    have := congrArg k e
    rw [(hgm _ (hFW (hTF h0c))).2, (hgm _ (hFW (hTF h1c))).2] at this
    rw [← pt_value hfp, ← this]
  have hFcc : IsPreconnected Fc := by
    have h1 : IsPreconnected (stubFill S) :=
      compl_component hTcpt.isClosed hTc hTne pole
    rw [← himg _ hpf] at h1
    exact OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 h1
  have hKc : IsConnected (chartSet M S) :=
    ⟨hnt.nonempty, hKim ▸ hFcc.image _ (hgc.mono hFW)⟩
  -- a collar
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ : ∃ r ∈ Ioo (0:ℝ) 1, chartSet M S ⊆ closedBall 0 r := by
    obtain ⟨x, hx, hmax⟩ := hKcpt.exists_isMaxOn hnt.nonempty continuous_norm.continuousOn
    have hx1 := mem_ball_zero_iff.1 (hsub hx)
    refine ⟨(‖x‖ + 1) / 2, ⟨by positivity, by linarith⟩, fun y hy => ?_⟩
    have : ‖y‖ ≤ ‖x‖ := hmax hy
    exact mem_closedBall_zero_iff.2 (by linarith)
  set A : Set ℂ := {z | ‖z‖ ∈ Ioo r 1} with hA
  have hAc : IsPreconnected A := preconnected_norm isPreconnected_Ioo fun x hx => hr0.trans hx.1
  have hAsub : A ⊆ ball 0 1 \ chartSet M S := fun z hz =>
    ⟨mem_ball_zero_iff.2 hz.2, fun h => (mem_closedBall_zero_iff.1 (hr h)).not_gt hz.1⟩
  have hAne : A.Nonempty := by
    refine ⟨(((r+1)/2 : ℝ) : ℂ), ?_⟩
    show ‖(((r+1)/2 : ℝ) : ℂ)‖ ∈ Ioo r 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hopen : IsOpen (ball (0:ℂ) 1 \ chartSet M S) := isOpen_ball.sdiff hKcpt.isClosed
  -- every component of the complement in the disc reaches the collar
  have hreach : ∀ u ∈ ball (0:ℂ) 1 \ chartSet M S,
      (connectedComponentIn (ball 0 1 \ chartSet M S) u ∩ A).Nonempty := by
    intro u hu
    set V := connectedComponentIn (ball 0 1 \ chartSet M S) u with hV
    by_contra hVA
    have huV : u ∈ V := mem_connectedComponentIn hu
    have hVs : V ⊆ ball 0 1 \ chartSet M S := connectedComponentIn_subset _ _
    have hVr : V ⊆ closedBall 0 r := fun z hz => by
      refine mem_closedBall_zero_iff.2 (not_lt.1 fun h => hVA ⟨z, hz, h, ?_⟩)
      exact mem_ball_zero_iff.1 (hVs hz).1
    have hcV : closure V ⊆ ball 0 1 :=
      (closure_minimal hVr isClosed_closedBall).trans (closedBall_subset_ball hr1)
    have hVo : IsOpen V := hopen.connectedComponentIn
    set U : Set Sph := pt '' (k '' V) with hU
    have hUo : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_image isOpen_ball hkd hki hVo (hVs.trans diff_subset))
    have hUc : IsClosed (pt '' (k '' closure V)) := by
      have hVc : IsCompact (closure V) :=
        (isCompact_closedBall (0:ℂ) r).of_isClosed_subset isClosed_closure
          (closure_minimal hVr isClosed_closedBall)
      exact ((hVc.image_of_continuousOn (hkd.continuousOn.mono hcV)).image
        OnePoint.continuous_coe).isClosed
    have hCU : C ⊆ U := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo ?_ ?_
      · refine ⟨pt (k u), ?_, mem_image_of_mem _ (mem_image_of_mem _ huV)⟩
        by_contra h
        exact (hVs huV).2 ((hK u).2 ⟨(hVs huV).1, h⟩)
      · rintro x ⟨hx, hxC⟩
        have : x ∈ pt '' (k '' closure V) :=
          closure_minimal (image_mono (image_mono subset_closure)) hUc hx
        obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := this
        have hyK : y ∉ chartSet M S := fun h => ((hK y).1 h).2 hxC
        refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
        have hy' : y ∈ ball 0 1 \ chartSet M S := ⟨hcV hy, hyK⟩
        -- components of an open set are closed in it
        obtain ⟨z, hzW, hzV⟩ := mem_closure_iff.1 hy
          (connectedComponentIn (ball 0 1 \ chartSet M S) y) hopen.connectedComponentIn
          (mem_connectedComponentIn hy')
        have e1 := connectedComponentIn_eq hzW
        have e2 := connectedComponentIn_eq hzV
        rw [hV, e2, ← e1]
        exact mem_connectedComponentIn hy'
    obtain ⟨w, -, e⟩ := hCU (mem_connectedComponentIn hpT)
    exact OnePoint.coe_ne_infty w e
  have hDc : IsPreconnected (ball (0:ℂ) 1 \ chartSet M S) := by
    obtain ⟨a, ha⟩ := hAne
    refine isPreconnected_of_forall a fun u hu => ?_
    obtain ⟨z, hzV, hzA⟩ := hreach u hu
    refine ⟨connectedComponentIn (ball 0 1 \ chartSet M S) u ∪ A,
      union_subset (connectedComponentIn_subset _ _) hAsub, Or.inr ha,
      Or.inl (mem_connectedComponentIn hu), ?_⟩
    exact isPreconnected_connectedComponentIn.union z hzV hzA hAc
  refine ⟨hKcpt, hKc, hnt, hsub, ⟨hAne.mono hAsub, hDc⟩, ?_⟩
  -- the frontier: Torhorst for the curve in the disc coordinate
  let γ : unitInterval → ℂ := fun t => value (S.run t)
  have hrun : ∀ t : unitInterval, S.run t ∈ T := fun t => ⟨t, t.2, rfl⟩
  have hpγ : ∀ t : unitInterval, pt (γ t) = S.run t := fun t =>
    pt_value fun h => hpT (h ▸ hrun t)
  have hγ : Continuous γ := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    refine ((IGBlueprint.Lib.N17_2Window.continuous_run S).comp continuous_subtype_val).congr fun t
        => (hpγ t).symm
  have hγT : ∀ t, γ t ∈ Tc := fun t => by
    show pt (γ t) ∈ T
    rw [hpγ]; exact hrun t
  have hγr : range γ = Tc := by
    refine Subset.antisymm (range_subset_iff.2 hγT) fun w hw => ?_
    obtain ⟨t, ht, e⟩ := (show pt w ∈ T from hw)
    exact ⟨⟨t, ht⟩, OnePoint.coe_injective ((hpγ ⟨t, ht⟩).trans e)⟩
  let η : unitInterval → ℂ := fun t => g (γ t)
  have hη : Continuous η :=
    hgc.comp_continuous hγ fun t => hFW (hTF (hγT t))
  set C' := range η with hC'
  have hC'g : C' = g '' Tc := by rw [← hγr, ← range_comp]; rfl
  have hC'c : IsCompact C' := isCompact_range hη
  have hC'n : IsConnected C' := isConnected_range hη
  have hC'l : LocallyConnectedSpace C' := by
    haveI : LocallyConnectedSpace unitInterval := by
      haveI := (convex_Icc (0:ℝ) 1).locPathConnectedSpace
      infer_instance
    have hq : IsQuotientMap (rangeFactorization η) :=
      IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
        (hη.subtype_mk _)
    exact hq.locallyConnectedSpace
  have hC'K : C' ⊆ chartSet M S := by
    rw [hC'g, hKim]; exact image_mono hTF
  have h2K : (2:ℂ) ∉ chartSet M S := fun h => by
    have := mem_ball_zero_iff.1 (hsub h)
    norm_num at this
  have h2C : (2:ℂ) ∉ C' := fun h => h2K (hC'K h)
  have hco : connectedComponentIn C'ᶜ 2 = (chartSet M S)ᶜ := by
    refine Subset.antisymm ?_ ?_
    · have hKo : IsOpen (chartSet M S \ C') := by
        rw [isOpen_iff_mem_nhds]
        rintro u ⟨huK, huC⟩
        obtain ⟨hu, huF⟩ := (hK u).1 huK
        have hkT : k u ∉ Tc := fun h => huC (hC'g ▸ ⟨k u, h, hgk u hu⟩)
        set E := connectedComponentIn Tcᶜ (k u) with hE
        have hEo : IsOpen E := hTccpt.isClosed.isOpen_compl.connectedComponentIn
        have hkE : k u ∈ E := mem_connectedComponentIn hkT
        have hEF : E ⊆ Fc := by
          intro w hw hwC
          apply huF
          have hEc : IsPreconnected (pt '' E) :=
            isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
          have hET : pt '' E ⊆ Tᶜ := by
            rintro _ ⟨z, hz, rfl⟩
            exact connectedComponentIn_subset Tcᶜ _ hz
          have h1 := hEc.subset_connectedComponentIn (mem_image_of_mem _ hw) hET
          have h2 : C = connectedComponentIn Tᶜ (pt w) := connectedComponentIn_eq hwC
          show pt (k u) ∈ C
          rw [h2]
          exact h1 (mem_image_of_mem _ hkE)
        have hN : ball (0:ℂ) 1 ∩ k ⁻¹' E ∈ 𝓝 u :=
          (hkd.continuousOn.isOpen_inter_preimage isOpen_ball hEo).mem_nhds ⟨hu, hkE⟩
        refine mem_of_superset hN fun y hy => ⟨(hK y).2 ⟨hy.1, hEF hy.2⟩, fun h => ?_⟩
        rw [hC'g] at h
        obtain ⟨t, ht, e⟩ := h
        have : k y = t := by rw [← e]; exact (hgm t (hFW (hTF ht))).2
        exact connectedComponentIn_subset Tcᶜ _ hy.2 (this ▸ ht)
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        hKcpt.isClosed.isOpen_compl hKo (disjoint_compl_left.mono_right diff_subset)
        (fun x hx => ?_) ⟨2, mem_connectedComponentIn h2C, h2K⟩
      have hxC : x ∉ C' := connectedComponentIn_subset _ _ hx
      by_cases h : x ∈ chartSet M S
      · exact Or.inr ⟨h, hxC⟩
      · exact Or.inl h
    · have hO : IsPreconnected {z : ℂ | ‖z‖ ∈ Ioi r} :=
        preconnected_norm isPreconnected_Ioi fun x hx => hr0.trans hx
      have hOK : {z : ℂ | ‖z‖ ∈ Ioi r} ⊆ (chartSet M S)ᶜ := fun z hz h =>
        (mem_closedBall_zero_iff.1 (hr h)).not_gt hz
      have e : (chartSet M S)ᶜ = (ball 0 1 \ chartSet M S) ∪ {z : ℂ | ‖z‖ ∈ Ioi r} := by
        refine Subset.antisymm (fun z hz => ?_) (union_subset (fun z hz => hz.2) hOK)
        by_cases h : ‖z‖ < 1
        · exact Or.inl ⟨mem_ball_zero_iff.2 h, hz⟩
        · exact Or.inr (hr1.trans_le (not_lt.1 h))
      have hKcc : IsPreconnected (chartSet M S)ᶜ := by
        rw [e]
        obtain ⟨a, ha⟩ := hAne
        exact hDc.union a (hAsub ha) ha.1 hO
      exact hKcc.subset_connectedComponentIn h2K (compl_subset_compl.2 hC'K)
  rw [← frontier_compl, ← hco]
  exact (InteractingSLE.isLocallyConnected_frontier_of_peano hC'c hC'n hC'l h2C).2.2

/-- **E1e.** A tip of a transient ray which the line visits once is new, when the ray has its banks
there. -/
theorem tip_new {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) {s c : ℝ}
    (hc : e.path.times (pt (e.η s)) = {c}) (hb : e.banksAt s) :
    e.η s ≠ 0 ∧ e.η s ∉ e.η '' Iio s := by
  set P := N24_5Ray.rawPath hg ht with hP
  have hpath : e.path = Curve.ofRaw P := N24_5Ray.path_eq_ofRaw hg ht
  have hP0 : P 0 = pt 0 := N24_5Ray.pathFun_zero e
  have hP1 : P 1 = pole := by
    show N24_5Ray.pathFun e 1 = pole
    unfold N24_5Ray.pathFun
    rw [if_neg (by norm_num), if_neg (by norm_num)]
  have hsig : ∀ u : ℝ, P ⟨N24_5Ray.sig u, N24_5Ray.sig_mem u⟩ = pt (e.η u) := fun u =>
    N24_5Ray.pathFun_sig e u
  have hL : 0 < Curve.clock P 1 := by
    refine N14_2.clock_of_distinct ?_
    rw [hP0, hP1]; exact OnePoint.coe_ne_infty 0
  have hmem : ∀ t : unitInterval, P t = pt (e.η s) → (Phi P t : ℝ) = c := by
    intro t h
    have : (Phi P t : ℝ) ∈ e.path.times (pt (e.η s)) := by
      refine ⟨(Phi P t).2, ?_⟩
      rw [hpath, N1_2.run_eq_rep, N1_1.rep_ofRaw_Phi hL]
      exact h
    rwa [hc] at this
  -- a stretch ending at `s` on which the ray rests contradicts the banks
  have hrest : ∀ u < s, ¬ ∀ v ∈ Ioo u s, e.η v = e.η s := by
    intro u hu h
    have hR : ∀ v ∈ Ioo u s, v < s ∧ ∃ w < v, e.η w = e.η v := by
      intro v hv
      have hw : (u + v) / 2 ∈ Ioo u s := ⟨by linarith [hv.1], by linarith [hv.1, hv.2]⟩
      exact ⟨hv.2, (u + v) / 2, by linarith [hv.1], (h _ hw).trans (h v hv).symm⟩
    obtain ⟨-, hbank⟩ := hb
    rcases hbank with ⟨hR0, -⟩ | ⟨v0, -, -, hv0, -⟩
    · have hm : (u + s) / 2 ∈ Ioo u s := ⟨by linarith, by linarith⟩
      have := hR _ hm
      exact (eq_empty_iff_forall_notMem.1 hR0 _) this
    · have hv0s : v0 < s := hv0.1.1
      have hm : (max u v0 + s) / 2 ∈ Ioo u s := by
        have := max_lt hu hv0s
        exact ⟨by linarith [le_max_left u v0], by linarith⟩
      have h1 := hv0.2 (hR _ hm)
      linarith [le_max_right u v0, max_lt hu hv0s]
  have key : ∀ (a : unitInterval) (u : ℝ), u < s → P a = pt (e.η s) →
      (a : ℝ) ≤ N24_5Ray.sig u → (∀ v ∈ Ioo u s, N24_5Ray.sig v ∈ Icc (a:ℝ) (N24_5Ray.sig s)) →
      False := by
    intro a u hu ha hau hI
    refine hrest u hu fun v hv => ?_
    set b : unitInterval := ⟨N24_5Ray.sig s, N24_5Ray.sig_mem s⟩ with hb'
    have hab : a ≤ b := hau.trans (N24_5Ray.sig_strictMono hu).le
    have hPhi : Phi P a = Phi P b :=
      Subtype.ext ((hmem a ha).trans (hmem b (hsig s)).symm)
    have := N1_1.const_of_Phi_eq hL hab hPhi
      (t := ⟨N24_5Ray.sig v, N24_5Ray.sig_mem v⟩) (hI v hv)
    rw [hsig, ha] at this
    exact OnePoint.coe_injective this
  constructor
  · intro h0
    refine key 0 (s - 1) (by linarith) (by rw [hP0, h0]) (N24_5Ray.sig_mem _).1 fun v hv => ?_
    exact ⟨(N24_5Ray.sig_mem v).1, (N24_5Ray.sig_strictMono hv.2).le⟩
  · rintro ⟨u, hu, h⟩
    refine key ⟨N24_5Ray.sig u, N24_5Ray.sig_mem u⟩ u hu (by rw [hsig, h]) le_rfl fun v hv => ?_
    exact ⟨(N24_5Ray.sig_strictMono hv.1).le, (N24_5Ray.sig_strictMono hv.2).le⟩

/-- **E1.** The marked cut of a stub with a single tip, inside a good outer observation. -/
theorem cut_of_stub (A : Curve) (hg : stubGeometry A)
    (htop : Tendsto (coordinateRay A).η atTop (Bornology.cobounded ℂ)) (s : ℝ)
    (hst : singleTip A s) (M : OuterObservation) (hM : M.good)
    (hF : (connectedComponentIn (orderedPrefix A s).traceᶜ pole)ᶜ ⊆ M.region) :
    ∃ I : AnnularCut, I.outer = M ∧ I.stub = orderedPrefix A s ∧ I.time = s ∧ I.marked ∧
      I.separated ∧ I.stubMark ∧ I.driver ∈ Ico 0 fullTurn := by
  set e := coordinateRay A with he
  obtain ⟨hpath, hgen, -, -, -, -, -, hbanks⟩ := hg
  have hb : e.banksAt s := hbanks s hst
  have hc : e.path.times (pt (e.η s)) = {e.capTime A s} := by rw [hpath]; exact hst
  obtain ⟨h0, h1⟩ := tip_new hgen htop hc hb
  have hFF : stubFill (e.prefixTo s) ⊆ M.region := hF
  have hstart : (e.prefixTo s).start = pt 0 := by
    obtain ⟨p, hp, hv⟩ := N23_1.prefix_raw_values hgen s
    rw [hp, start_ofRaw]
    have := hv 0
    simpa [N24_5Ray.arcFun] using this
  have hfin : (e.prefixTo s).finish = pt (e.η s) :=
    IGBlueprint.Lib.N43_2Fin.finish_prefixTo (hgen s)
  have hne : (e.prefixTo s).finish ≠ pt 0 := by
    rw [hfin]; exact fun h => h0 (OnePoint.coe_injective h)
  obtain ⟨hK, hKc, hnt, hsub, hD, hl⟩ := stub_hull hM hstart hne hFF
  obtain ⟨L, hL, f, f1, f2, f3, f4, f5, f6⟩ :=
    ring_uniformization (chartSet M (e.prefixTo s)) hK hKc hsub hnt hD hl
  have hR : RingData (chartSet M (e.prefixTo s)) L f := ⟨hL, f1, f2, f3, f4, f5, f6⟩
  obtain ⟨d, φ, hI⟩ := N78_StubBanks.exists_cut hM hgen hb h0 h1 hFF hR
  exact ⟨⟨M, e.prefixTo s, s, L, d, φ⟩, rfl, rfl, rfl, hI⟩

end IGBlueprint.Lib.N78_StubHull
