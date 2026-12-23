import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr11

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 11714 to 15164. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_CutStopModulus
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines Real
open scoped Topology

def RefOrdered (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → (refWord p I).ordered

def RefLineS (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r)

/-- PART 1 from the two statements about the radial reference -/
theorem lineAt_of_ref (p : PairParameters) (hp : p.good) (hO : RefOrdered p) (hR : RefLineS p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    LineAt p I x := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxw : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (hO I hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  have hfin : IsFiniteMeasure (radial p.q 0 (refWord p I)) := by
    obtain ⟨E, F, X, B, hsde, -, hmap⟩ :=
      IGBlueprint.Lib.N21_2Fin.radialLaw_recip (q := p.q) (μ := 0) hρ hxw
    have := hsde.1
    change IsFiniteMeasure (radial p.q 0 (CircleWord.reciprocal ((refRay I).w I.time) (refForce I) p.ρ))
    rw [← hmap]
    infer_instance
  refine ⟨hfin, ?_⟩
  obtain ⟨G, -, hG⟩ := hR I hI hs ht x hx
  have h1 : ∀ᵐ r ∂radial p.q 0 (refWord p I), r.life = ⊤ ∧ Continuous r.W :=
    (IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hxw).mono fun r h => ⟨h.1, h.2.1⟩
  have h2 : ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W :=
    IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1.1 hρ hxw
  filter_upwards [hG, h1, h2] with r hr hlife hgen
  obtain ⟨-, hstart, -, -, hlev, -, ⟨e, -, hg, hst, t, htt, hj⟩, τ, hτ, Pt, hc, hinj, hPu, hcov, hcont, hA⟩ := hr
  have hA' : G r = arcOf Pt τ := hA
  obtain ⟨-, has, haf, -⟩ := arc_facts hc hinj hτ le_rfl
  refine ⟨τ, hτ, ?_, Pt, hc, hinj, ?_, ?_, hPu, hcov, hcont, hlife.2, fun u _ => ?_, ?_⟩
  · rw [hlife.1]; exact ENNReal.coe_lt_top
  · rw [hA', has] at hstart
    exact OnePoint.coe_injective hstart
  · rw [hA', haf] at hlev
    obtain ⟨z, hz, hze⟩ := hlev
    rw [← OnePoint.coe_injective hze]
    exact hz
  · have h := hgen.gen 0 u
    have e0 : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun v => by
      simp [IGBlueprint.Lib.RadSew.shiftW]
    rwa [e0] at h
  · rw [← hA']
    exact ⟨e, hg, hst, t, htt, hj⟩

end IGBlueprint.CutRoute

/-! ### A cut is a standard Borel space -/
namespace IGBlueprint.CutRoute
open IGBlueprint

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation :=
  Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace OuterObservation := outer_standard

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut :=
  Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem cutStop_of_ref (p : PairParameters) (hp : p.good) (hO : RefOrdered p) (hL : RefLineS p)
    (hM : ∀ I : AnnularCut, I.marked → I.separated → ModulusAlong I)
    (hR : ∀ I : AnnularCut, I.marked → I.separated → ReachAll I)
    (hA : GrowthAnalytic) : CutStop p :=
  haveI := cut_standard
  cutStop_of_parts p (fun I hI hs x hx => lineAt_of_ref p hp hO hL I hI hs x hx) hM hR hA

end IGBlueprint.CutRoute

end

/-! ### ModulusAlong: part End -/
section

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

section

namespace IGBlueprint.Lib.GrownTip
open IGBlueprint
open IGBlueprint.Lib.N30_1FinKoebe (Ann)
open IGBlueprint.Lib.GrownRing (cAnn subset_closure_ann)
open IGBlueprint.Lib.RingGrowth (fill outer)

/-- `exists_tip` at a time up to the end of the line: the ray's own later points stand in for the line. -/
theorem exists_tip_end {m a T t' t'' : ℝ} {M : ℂ → Sph} {S O : Set Sph} {α : ℝ → ℂ} {g : ℂ → ℂ} {e : PlaneRay}
    (hm : 0 < m) (ha0 : 0 < a) (ha1 : a < 1)
    (hMc : ContinuousOn M (cAnn (Real.exp (-m)))) (hMi : InjOn M (Ann (Real.exp (-m)) 1))
    (hMd : DifferentiableOn ℂ (fun y => value (M y)) (Ann (Real.exp (-m)) 1))
    (hO : IsOpen O) (hpO : pole ∉ O) (hOc : IsPreconnected Oᶜ) (h0S : pt 0 ∈ S) (hSO : S ⊆ O)
    (hMS : ∀ y ∈ Ann (Real.exp (-m)) 1, M y ∉ S) (hMO : MapsTo M (Ann (Real.exp (-m)) 1) O)
    (hsurj : ∀ p ∈ O, p ∈ connectedComponentIn Sᶜ pole → p ∈ M '' Ann (Real.exp (-m)) 1)
    (hin : ∀ y : ℂ, ‖y‖ = Real.exp (-m) → M y ∈ S) (hout : ∀ y : ℂ, ‖y‖ = 1 → M y ∉ O)
    (hαc : ContinuousOn α (Icc 0 1)) (hαre : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re ∈ Ico 0 m) (hαi : InjOn α (Icc 0 1))
    (hT : T ∈ Ioc (0 : ℝ) 1) (hre : 0 < (α T).re)
    (hend : pt (e.η t') = M (Complex.exp (α T - m)))
    (hHc : IsCompact (fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T)))
    (hHs : fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T) ⊆ ball 0 1)
    (hgc : ContinuousOn g (cAnn a)) (hgd : DifferentiableOn ℂ g (Ann a 1))
    (hgb : BijOn g (Ann a 1)
      (ball 0 1 \ fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T)))
    (hge : BijOn g (sphere 0 1) (sphere 0 1)) (he : e.generated) (htt : t' < t'')
    (hZ : pt '' e.trace t' = S ∪ (fun u => M (Complex.exp (α u - m))) '' Icc 0 T) :
    ∃ z0 : ℂ, ‖z0‖ = a ∧ g z0 = Complex.exp (α T - m) ∧
      Tendsto (fun z => value (InverseOn (e.inv t') disc (M (g z)))) (𝓝[Ann a 1] z0) (𝓝 (cis (e.w t'))) := by
  set q := Real.exp (-m) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  set β : ℝ → ℂ := fun u => Complex.exp (α u - m) with hβ
  set L : ℝ → Sph := fun u => M (β u) with hL
  set K0T : Set ℂ := closedBall 0 q ∪ β '' Icc 0 T with hK0T
  set H : Set ℂ := fill (ball 0 1) K0T with hH
  set Z : Set Sph := pt '' e.trace t' with hZdef
  set U : Region := connectedComponentIn Zᶜ pole with hU
  have hTsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2⟩
  have hnorm : ∀ u, ‖β u‖ = Real.exp ((α u).re - m) := by
    intro u
    rw [hβ]
    show ‖Complex.exp (α u - m)‖ = _
    rw [Complex.norm_exp]
    simp
  have hβc : ContinuousOn β (Icc 0 1) := Complex.continuous_exp.comp_continuousOn (hαc.sub continuousOn_const)
  have hβcl : ∀ u ∈ Icc (0 : ℝ) 1, β u ∈ cAnn q := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [hnorm, hq]; exact Real.exp_le_exp.2 (by linarith [(hαre u hu).1])
    · rw [hnorm, Real.exp_le_one_iff]; linarith [(hαre u hu).2]
  have hβlt : ∀ u ∈ Icc (0 : ℝ) 1, β u ∈ ball (0 : ℂ) 1 := by
    intro u hu
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff]
    linarith [(hαre u hu).2]
  have hβring : ∀ u ∈ Icc (0 : ℝ) 1, L u ∉ S → β u ∈ Ann q 1 := by
    intro u hu hS
    refine ⟨?_, mem_ball_zero_iff.1 (hβlt u hu)⟩
    rcases (hβcl u hu).1.lt_or_eq with h | h
    · exact h
    · exact absurd (hin _ h.symm) hS
  have hLO : ∀ u ∈ Icc (0 : ℝ) 1, L u ∈ O := by
    intro u hu
    by_cases hS : L u ∈ S
    · exact hSO hS
    · exact hMO (hβring u hu hS)
  have hLc : ContinuousOn L (Icc 0 1) := hMc.comp hβc hβcl
  have hZO : Z ⊆ O := by
    rw [hZ]
    rintro p (hp | ⟨u, hu, rfl⟩)
    · exact hSO hp
    · exact hLO u (hTsub hu)
  have hZc : IsClosed Z := by
    have h1 : (e.prefixTo t').trace = Z := Lib.N23_1.prefix_trace_eq he t'
    rw [← h1]
    exact (Lib.N19_2.isCompact_trace (e.prefixTo t')).isClosed
  have hSZ : S ⊆ Z := by rw [hZ]; exact subset_union_left
  have hLZ : ∀ u ∈ Icc (0 : ℝ) T, L u ∈ Z := fun u hu => by
    rw [hZ]; exact Or.inr ⟨u, hu, rfl⟩
  have hpZ : pole ∉ Z := fun h => hpO (hZO h)
  have hUZ : Disjoint U Z := disjoint_left.2 fun p hp => connectedComponentIn_subset _ _ hp
  have hpU : pole ∈ U := mem_connectedComponentIn hpZ
  -- the hull
  have hK0H : K0T ∩ ball 0 1 ⊆ H := fun x hx => ⟨hx.2, fun h => h.1.2 hx.1⟩
  have hgring : MapsTo g (Ann a 1) (Ann q 1) := by
    intro z hz
    have h1 := hgb.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK0H ⟨Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)), h1.1⟩)
  have hgcl : MapsTo g (cAnn a) (cAnn q) := by
    intro z hz
    have h1 := hgring.closure_of_continuousOn (hgc.mono (closure_ann_sub a)) (subset_closure_ann ha0 ha1 hz)
    exact closure_ann_sub q h1
  -- conditions of the corner lemma
  have hmc : ContinuousOn (fun z => M (g z)) (cAnn a) := hMc.comp hgc hgcl
  have hmi : InjOn (fun z => M (g z)) (Ann a 1) := hMi.comp hgb.injOn hgring
  have hmp : ∀ z ∈ Ann a 1, M (g z) ≠ pole := fun z hz h => hpO (h ▸ hMO (hgring hz))
  have hmd : DifferentiableOn ℂ (fun z => value (M (g z))) (Ann a 1) := hMd.comp hgd hgring
  have hin' : ∀ z : ℂ, ‖z‖ = a → M (g z) ∈ Z := by
    intro z hz
    obtain ⟨h1, h2⟩ := inner_to_hull ha0 ha1 hHc hgc hgd hgb hge hz
    have h3 : g z ∈ K0T := by
      by_contra h3
      have hW : g z ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHs h1, h3⟩
      have hK0Tc : IsClosed K0T := by
        refine isClosed_closedBall.union ?_
        exact (isCompact_Icc.image_of_continuousOn (hβc.mono hTsub)).isClosed
      have hVo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) (g z)) :=
        (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      obtain ⟨w, hwV, hwH⟩ := mem_closure_iff.1 h2 _ hVo (mem_connectedComponentIn hW)
      exact hwH.2 (comp_sub_fill hW h1 hwV)
    have h4 := (hgcl ⟨hz.ge, hz.le.trans ha1.le⟩).1
    rcases h3 with h | ⟨u, hu, h⟩
    · exact hSZ (hin _ (le_antisymm (mem_closedBall_zero_iff.1 h) h4))
    · rw [← h]; exact hLZ u hu
  have hout' : ∀ z : ℂ, ‖z‖ = 1 → M (g z) ∈ Oᶜ := fun z hz =>
    hout _ (mem_sphere_zero_iff_norm.1 (hge.mapsTo (mem_sphere_zero_iff_norm.2 hz)))
  have hmU : MapsTo (fun z => M (g z)) (Ann a 1) U := by
    obtain ⟨z1, hz1⟩ : ∃ z1 : ℂ, ‖z1‖ = 1 := ⟨1, norm_one⟩
    set p := M (g z1) with hp
    have hpO' : p ∉ O := hout' z1 hz1
    have hpZ' : p ∉ Z := fun h => hpO' (hZO h)
    set W := connectedComponentIn Zᶜ p with hW
    have hWo : IsOpen W := hZc.isOpen_compl.connectedComponentIn
    have hz1c : z1 ∈ cAnn a := ⟨ha1.le.trans hz1.ge, hz1.le⟩
    have himg : IsPreconnected ((fun z => M (g z)) '' Ann a 1) :=
      (Lib.RingGrowth.isPreconnected_ann ha0.le).image _
        (hmc.mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have himgZ : (fun z => M (g z)) '' Ann a 1 ⊆ Zᶜ := by
      rintro _ ⟨z, hz, rfl⟩ h
      rw [hZ] at h
      have hr := hgring hz
      rcases h with h | ⟨u, hu, h⟩
      · exact hMS _ hr h
      · have h' : L u = M (g z) := h
        have h1 : β u ∈ Ann q 1 := hβring u (hTsub hu) (by rw [h']; exact hMS _ hr)
        have h2 : β u = g z := hMi h1 hr h'
        exact (hgb.mapsTo hz).2 (h2 ▸ hK0H ⟨Or.inr ⟨u, hu, rfl⟩, hβlt u (hTsub hu)⟩)
    have hmeet : (W ∩ (fun z => M (g z)) '' Ann a 1).Nonempty := by
      have hcl : p ∈ closure ((fun z => M (g z)) '' Ann a 1) := by
        have h1 : ContinuousWithinAt (fun z => M (g z)) (Ann a 1) z1 :=
          (hmc z1 hz1c).mono fun z hz => ⟨hz.1.le, hz.2.le⟩
        exact h1.mem_closure_image (subset_closure_ann ha0 ha1 hz1c)
      exact mem_closure_iff.1 hcl W hWo (mem_connectedComponentIn hpZ')
    have himgW : (fun z => M (g z)) '' Ann a 1 ⊆ W := by
      obtain ⟨w, hwW, hwI⟩ := hmeet
      rw [hW, connectedComponentIn_eq hwW]
      exact himg.subset_connectedComponentIn hwI himgZ
    have hOW : Oᶜ ⊆ W := hOc.subset_connectedComponentIn hpO' (compl_subset_compl.2 hZO)
    have hWU : W = U := connectedComponentIn_eq (hOW hpO)
    intro z hz
    rw [← hWU]
    exact himgW (mem_image_of_mem _ hz)
  have hrest : U \ (fun z => M (g z)) '' Ann a 1 ⊆ Oᶜ := by
    rintro p ⟨hpUm, hpn⟩ hpOm
    have hUS : U ⊆ connectedComponentIn Sᶜ pole :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hpU
        fun w hw h => (connectedComponentIn_subset _ _ hw) (hSZ h)
    obtain ⟨y, hy, hyp⟩ := hsurj p hpOm (hUS hpUm)
    have hyH : y ∉ H := by
      intro hyH
      have hyK : y ∉ K0T := by
        rintro (h | ⟨u, hu, h⟩)
        · exact absurd hy.1 (not_lt.2 (mem_closedBall_zero_iff.1 h))
        · have h' : L u = p := by rw [← hyp, ← h]
          exact (connectedComponentIn_subset _ _ hpUm) (h' ▸ hLZ u hu)
      have hyW : y ∈ ball (0 : ℂ) 1 \ K0T := ⟨mem_ball_zero_iff.2 hy.2, hyK⟩
      have hK0Tc : IsClosed K0T := by
        refine isClosed_closedBall.union ?_
        exact (isCompact_Icc.image_of_continuousOn (hβc.mono hTsub)).isClosed
      set V := connectedComponentIn (ball (0 : ℂ) 1 \ K0T) y with hV
      have hVo : IsOpen V := (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      have hVH : V ⊆ H := comp_sub_fill hyW hyH
      have hcVH : closure V ⊆ H := closure_minimal hVH hHc.isClosed
      have hVring : V ⊆ Ann q 1 := by
        intro x hx
        have h1 := connectedComponentIn_subset _ _ hx
        refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
        by_contra h
        exact h1.2 (Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)))
      have hcVcl : closure V ⊆ cAnn q := closure_minimal (fun x hx => ⟨(hVring hx).1.le, (hVring hx).2.le⟩)
        (isClosed_cAnn q)
      have hcVc : IsCompact (closure V) := hHc.of_isClosed_subset isClosed_closure hcVH
      have hfr : ∀ x ∈ closure V, x ∉ V → x ∈ K0T := by
        intro x hx hxV
        by_contra h
        have hxW : x ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHs (hcVH hx), h⟩
        have hxo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) x) :=
          (isOpen_ball.sdiff hK0Tc).connectedComponentIn
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _ hxo (mem_connectedComponentIn hxW)
        apply hxV
        rw [hV, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
        exact mem_connectedComponentIn hxW
      set E : Set Sph := M '' V with hE
      have hEo : IsOpen E := by
        have h1 : E = pt '' ((fun y => value (M y)) '' V) := by
          rw [image_image]
          exact image_congr fun x hx => (pt_value (fun h => hpO (h ▸ hMO (hVring hx)))).symm
        rw [h1]
        refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (open_of_inj hq0 hq1 hMd ?_ V hVring hVo)
        intro x hx z hz h
        refine hMi hx hz ?_
        rw [← pt_value (fun h => hpO (h ▸ hMO hx)), ← pt_value (fun h => hpO (h ▸ hMO hz))]
        exact congrArg pt h
      have hEc : closure E ⊆ M '' closure V :=
        closure_minimal (image_mono subset_closure)
          (hcVc.image_of_continuousOn (hMc.mono hcVcl)).isClosed
      have hUE : U ⊆ E := by
        refine IsPreconnected.subset_left_of_subset_union (u := E) (v := (closure E)ᶜ) hEo
          isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
          ⟨p, hpUm, ⟨y, mem_connectedComponentIn hyW, hyp⟩⟩ isPreconnected_connectedComponentIn
        intro x hx
        by_cases hxc : x ∈ closure E
        · obtain ⟨w, hw, rfl⟩ := hEc hxc
          by_cases hwV : w ∈ V
          · exact Or.inl ⟨w, hwV, rfl⟩
          exfalso
          refine (connectedComponentIn_subset _ _ hx) ?_
          rcases hfr w hw hwV with h | ⟨u, hu, h⟩
          · exact hSZ (hin _ (le_antisymm (mem_closedBall_zero_iff.1 h) (hcVcl hw).1))
          · rw [← h]; exact hLZ u hu
        · exact Or.inr hxc
      obtain ⟨w, hw, h⟩ := hUE hpU
      exact hpO (h ▸ hMO (hVring hw))
    obtain ⟨z, hz, e'⟩ := hgb.surjOn ⟨mem_ball_zero_iff.2 hy.2, hyH⟩
    exact hpn ⟨z, hz, by show M (g z) = p; rw [e']; exact hyp⟩
  -- the ray
  have hat : ∀ s, e.atTip s := fun s => ((he s).2.2.2 s le_rfl).2.1
  have h0tr : ∀ s, (0 : ℂ) ∈ e.trace s := fun s => mem_insert _ _
  have hmono : ∀ s1 s2, s1 ≤ s2 → e.trace s1 ⊆ e.trace s2 := fun s1 s2 h =>
    insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  have hstrict : ∀ s1 s2 : ℝ, s1 < s2 → e.trace s1 ≠ e.trace s2 := by
    intro s1 s2 h heq
    have h1 := (hat s1).1
    have h2 := (hat s2).1
    rw [heq] at h1
    have := Lib.N24_5Ray.exp_le_of_reciprocalDisk (h0tr s2) h1 h2
    have := Real.exp_le_exp.1 this
    linarith
  have htip : e.inv t' (cpt (e.w t')) ∈ Z := by
    rw [(hat t').2]
    exact mem_image_of_mem pt (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl)))
  have hv : Extended (e.inv t') disc U := (hat t').1.1
  obtain ⟨z0, hz0, hm0, hlim, hseq⟩ := Lib.GrownDriver.exists_corner a (e.w t') (fun z => M (g z)) (e.inv t') U Z Oᶜ
    ha0 ha1 hmc hmi hmU hmp hmd hv hUZ hO.isClosed_compl (disjoint_compl_left.mono_right hZO) hin' hout'
    hrest htip
  refine ⟨z0, hz0, ?_, hlim⟩
  -- the line stops at `T`; the ray goes on, and its later points off the old trace stand in for the line
  have hβ1 : β T ∈ Ann q 1 := by
    refine ⟨?_, mem_ball_zero_iff.1 (hβlt T hTI)⟩
    rw [hnorm, hq]
    exact Real.exp_lt_exp.2 (by linarith)
  have hηc : ContinuousOn e.η (Iic t'') := (he t'').2.2.1
  have hηt : ContinuousAt e.η t' := hηc.continuousAt (Iic_mem_nhds htt)
  have hptc : ContinuousAt (fun v => pt (e.η v)) t' := OnePoint.continuous_coe.continuousAt.comp hηt
  have h1O : pt (e.η t') ∈ O := by rw [hend]; exact hLO T hTI
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff.1 (hptc.eventually (hO.mem_nhds h1O))
  have hsex : ∀ n : ℕ, ∃ s, t' < s ∧ s ≤ t'' ∧ s ≤ t' + 1 / ((n : ℝ) + 1) ∧ pt (e.η s) ∈ O ∧ e.η s ∉ e.trace t' := by
    intro n
    set r := min t'' (min (t' + 1 / ((n : ℝ) + 1)) (t' + δ / 2)) with hr
    have h1 : t' < r := lt_min htt (lt_min (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) (by linarith))
    obtain ⟨s, hs, hsZ⟩ : ∃ s ∈ Ioc t' r, e.η s ∉ e.trace t' := by
      by_contra hcon
      refine hstrict t' r h1 (Subset.antisymm (hmono _ _ h1.le) fun w hw => ?_)
      rcases mem_insert_iff.1 hw with rfl | ⟨v, hv', rfl⟩
      · exact h0tr t'
      rcases le_or_gt v t' with h | h
      · exact mem_insert_of_mem _ (mem_image_of_mem _ h)
      · by_contra hw'
        exact hcon ⟨v, ⟨h, hv'⟩, hw'⟩
    refine ⟨s, hs.1, hs.2.trans (min_le_left _ _), hs.2.trans ((min_le_right _ _).trans (min_le_left _ _)), hδO ?_, hsZ⟩
    have h2 : s ≤ t' + δ / 2 := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
    linarith
  choose s hst hs1 hs4 hsO hsZ using hsex
  have hpZ : ∀ n, pt (e.η (s n)) ∉ Z := fun n ⟨w, hw, h⟩ => hsZ n (OnePoint.coe_injective h ▸ hw)
  have hsT : Tendsto s atTop (𝓝 t') := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => t') (h := fun n : ℕ => t' + 1 / ((n : ℝ) + 1))
      tendsto_const_nhds ?_ (fun n => (hst n).le) hs4
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t'
  -- their disc coordinates
  set r : Radial := e.inward t' with hr
  obtain ⟨hWc, hrv, hrl⟩ := Lib.N27_1.MapBack.inward_good_at he t'
  set tn : ℕ → ℝ≥0 := fun n => (s n - t').toNNReal with htn
  have htn' : ∀ n, t' + (tn n : ℝ) = s n := by
    intro n
    rw [htn]
    simp only
    rw [Real.coe_toNNReal _ (by linarith [hst n])]
    ring
  set y : ℕ → ℂ := fun n => r.tip (tn n) with hy
  have hstep : ∀ n, e.inv t' (pt (y n)) = pt (e.η (s n)) := by
    intro n
    have h1 := (((he t'').2.2.2 t' htt.le).2.2.2 (tn n) (by rw [htn']; exact hs1 n)).2.1
    rw [htn'] at h1
    exact h1
  have hytend : Tendsto y atTop (𝓝 (cis (e.w t'))) := by
    have h0 : r.tip 0 = cis (e.w t') := by
      rw [Lib.N27_1.CapTrap.tip_zero hrv hrl]
      congr 1
      show e.w t' - (e.U (t' + ((0 : ℝ≥0) : ℝ)) - e.U t') = e.w t'
      rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]
    have hcont : ContinuousOn r.tip {t : ℝ≥0 | t' + t ≤ t''} := ((he t'').2.2.2 t' htt.le).2.2.1
    have htn0 : Tendsto tn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => s n - t') atTop (𝓝 0) := by
        simpa using hsT.sub_const t'
      have h2 := (continuous_real_toNNReal.tendsto 0).comp h1
      rwa [Real.toNNReal_zero] at h2
    rw [← h0]
    have h0m : (0 : ℝ≥0) ∈ {t : ℝ≥0 | t' + t ≤ t''} := by
      show t' + ((0 : ℝ≥0) : ℝ) ≤ t''
      rw [NNReal.coe_zero, add_zero]; exact htt.le
    refine (hcont 0 h0m).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htn0, Eventually.of_forall fun n => ?_⟩)
    show t' + (tn n : ℝ) ≤ t''
    rw [htn']; exact hs1 n
  have hyball : ∀ n, y n ∈ ball (0 : ℂ) 1 := by
    intro n
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (Lib.N27_1.MapBack.tip_norm_le_one hrv hrl _) fun h => hpZ n ?_
    have h1 : pt (y n) ∈ unitCircle := mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h)
    have h2 := Lib.ArcNonconstancy.mapsTo_frontier hv h1
    rw [hstep n] at h2
    by_contra h3
    have hxo : IsOpen (connectedComponentIn Zᶜ (pt (e.η (s n)))) := hZc.isOpen_compl.connectedComponentIn
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h2.1 _ hxo (mem_connectedComponentIn h3)
    apply h2.2
    rw [hv.1.2.1.1.interior_eq, hU, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
    exact mem_connectedComponentIn h3
  have hzex : ∀ n, ∃ z ∈ Ann a 1, M (g z) = pt (e.η (s n)) := by
    intro n
    have hdisc : pt (y n) ∈ disc := mem_image_of_mem pt (hyball n)
    have h1 : pt (e.η (s n)) ∈ U := by rw [← hstep n]; exact hv.1.2.2.1.mapsTo hdisc
    by_contra h
    exact hrest ⟨h1, fun ⟨z, hz, e'⟩ => h ⟨z, hz, e'⟩⟩ (hsO n)
  choose z hz hzm using hzex
  have hGz : ∀ n, value (InverseOn (e.inv t') disc (M (g (z n)))) = y n := by
    intro n
    have hdisc : pt (y n) ∈ disc := mem_image_of_mem pt (hyball n)
    have hex' : ∃ x, x ∈ disc ∧ e.inv t' x = M (g (z n)) := ⟨pt (y n), hdisc, by rw [hzm n]; exact hstep n⟩
    have h1 := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ e.inv t' x = M (g (z n))) hex'
    have h2 : InverseOn (e.inv t') disc (M (g (z n))) = pt (y n) :=
      hv.1.2.2.1.injOn h1.1 hdisc (h1.2.trans (by rw [hzm n, hstep n]))
    rw [h2]
    rfl
  have hzt : Tendsto z atTop (𝓝 z0) := hseq z hz (hytend.congr fun n => (hGz n).symm)
  have hz0c : z0 ∈ cAnn a := ⟨hz0.ge, hz0.le.trans ha1.le⟩
  have h1 : Tendsto (fun n => g (z n)) atTop (𝓝 (g z0)) :=
    (hgc z0 hz0c).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hzt, Eventually.of_forall fun n => ⟨(hz n).1.le, (hz n).2.le⟩⟩)
  -- the ring map of the old cut is open, so its preimages converge
  have h2 : Tendsto (fun n => g (z n)) atTop (𝓝 (β T)) := by
    rw [_root_.tendsto_nhds]
    intro V hVo hVm
    set V' : Set ℂ := V ∩ Ann q 1 with hV'
    have hV'o : IsOpen V' := hVo.inter
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    have hV'r : V' ⊆ Ann q 1 := inter_subset_right
    have hEo : IsOpen (M '' V') := by
      have h3 : M '' V' = pt '' ((fun y => value (M y)) '' V') := by
        rw [image_image]
        exact image_congr fun x hx => (pt_value (fun h => hpO (h ▸ hMO (hV'r hx)))).symm
      rw [h3]
      refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (open_of_inj hq0 hq1 hMd ?_ V' hV'r hV'o)
      intro x hx w hw h
      refine hMi hx hw ?_
      rw [← pt_value (fun h => hpO (h ▸ hMO hx)), ← pt_value (fun h => hpO (h ▸ hMO hw))]
      exact congrArg pt h
    have hpT : Tendsto (fun n => pt (e.η (s n))) atTop (𝓝 (M (β T))) := by
      have h3 := hptc.tendsto.comp hsT
      rwa [hend] at h3
    have hmem : M (β T) ∈ M '' V' := mem_image_of_mem M ⟨hVm, hβ1⟩
    refine (hpT.eventually (hEo.mem_nhds hmem)).mono fun n hn => ?_
    obtain ⟨w, hw, h⟩ := hn
    have : w = g (z n) := hMi (hV'r hw) (hgring (hz n)) (h.trans (hzm n).symm)
    show g (z n) ∈ V
    rw [← this]
    exact hw.1
  exact tendsto_nhds_unique h1 h2

end IGBlueprint.Lib.GrownTip

end

end

end

end Part_CutStopModulus

end
