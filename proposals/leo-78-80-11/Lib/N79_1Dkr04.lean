import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1Dkr01
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr03

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 5292 to 5944. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_FullFromStopped

section RemainderPart
set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical
set_option autoImplicit false

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section RootPart
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ## `Remainder` of 79.1 from the reference coupling: the pieces and the theorem (x2) -/
namespace IGBlueprint.RefRoot
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.QLines IGBlueprint.CutRoute
  IGBlueprint.Root79Transport IGBlueprint.Root79Remainder
open scoped NNReal ENNReal Real Classical

theorem remainder_ref (p : PairParameters) (hp : p.good) (hg : GrowSome p) (hn : Nested p) (hks : KernelShift p)
    (hstop : CutStop p) (hj : CutJ p) (hcr : CutRef p) (hro : RefOrdered p) (hrl : RefLineS p) (hrf : RefFollowsS p)
    (hce : CollarEq p) (hrc : RefChartS p) : Remainder p := by
  intro I good s hs K hK
  haveI : Nonempty AnnularCut := ⟨I⟩
  have hI := good.1
  have hsep := good.2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have htip : TipRead I := hI.2.2.2.2.2.2.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := by
    letI : Nonempty AnnularCut := ⟨I⟩
    exact Classical.epsilon_spec (hg I good.1 good.2.1 s hs)
  have hfiber := fiber p I good s hs K hK grows
  have hnest := ae_given hK (hn I good.1 good.2.1)
  have ht := IGBlueprint.Piece.thin p hp
  have hrho : -2 < p.ρ := minus_two p hp
  obtain ⟨F, hFd⟩ : ∃ F, F = I.unselectedGrowth p s := ⟨_, rfl⟩
  rw [← hFd] at grows hK hfiber hnest ⊢
  set γ := I.gaussian p with hγ
  have hγp : IsProbabilityMeasure γ := (hce I hI hsep htip (I.modulus / 2) ⟨by linarith, by linarith⟩).1
  have ha : (refWord p I).ordered := hro I hI hsep htip
  obtain ⟨τ, hτ⟩ := hstop I hI hsep s hs
  obtain ⟨G, W, hG, hW, hGW⟩ := hj I hI hsep s hs τ hτ
  obtain ⟨hWA, ⟨M1, hStub⟩, hRest⟩ := hcr I hI hsep s hs τ hτ G W hG hW hGW
  obtain ⟨L, hL, hLs⟩ := hks
  set μ : Measure DiskPair := L (refWord p I) with hμ
  have hμp : IsProbabilityMeasure μ := hL.1.2 _ ha
  have hc := hL.2 (refWord p I) ha
  simp only [zero_div] at hc
  obtain ⟨hcpl, -, Mm, -, hstrong⟩ := hc
  have hfst : μ.map Prod.fst = radial p.q 0 (refWord p I) := hcpl.1
  have hsnd : μ.map Prod.snd = refLaw p I := hcpl.2
  have radae : ∀ {Q : Radial → Prop}, (∀ᵐ r ∂radial p.q 0 (refWord p I), Q r) → ∀ᵐ y ∂μ, Q y.1 := by
    intro Q h
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hk : ¬(refWord p I).killed := not_killed_reciprocal _ _ _ hrho
  have live := IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := 0) hp.1.1 ha hk
  have ylive : ∀ᵐ y ∂μ, Paths y.1 ∧ (τ y.1 : ℝ≥0∞) < y.1.life ∧ (y.1.atCut (refWord p I) (τ y.1)).ordered := by
    filter_upwards [radae live, radae hτ.2] with y h1 h2
    exact ⟨h1.1, h2.1, h1.2.2 _ h2.1.le⟩
  have hst := hstrong τ hτ.1
  have hres : μ.restrict {x : DiskPair | (τ x.1 : ℝ≥0∞) < x.1.life} = μ :=
    Measure.restrict_eq_self_of_ae_mem (ylive.mono fun y h => h.2.1)
  obtain ⟨-, -, hgiven⟩ := hst
  set H : DiskPair → StateRec := fun y => y.1.record (refWord p I) (τ y.1) with hH
  set A : DiskPair → DiskPair := fun y => afterT p I (τ y.1) y.1 y.2 with hA
  have hgiven' : Given μ H A (fun z => L z.2.2) := by
    have h := hgiven
    rw [hres] at h
    exact h
  obtain ⟨κH, hκHm, hκH, hjH⟩ := given_joint μ H A _ hgiven'
  have hHm : AEMeasurable H μ := hgiven'.1
  have hAm : AEMeasurable A μ := hgiven'.2.1
  set J : DiskPair → AnnularCut := fun y => G (H y) with hJdef
  have hJae : AEMeasurable J μ := hG.comp_aemeasurable hHm
  have yG : ∀ᵐ y ∂μ, CutAt I s y.1 (τ y.1) (J y) ∧
      ((J y).separated → ∃ n : ℤ, refWord p (J y) = shiftWord n (W (J y))) := radae hGW
  have yW : ∀ᵐ y ∂μ, (J y).separated → ∃ m : ℤ, refWord p (J y) = shiftWord m (H y).2.2 := radae hWA
  set N : StateRec → ℤ := fun h => ⌊(h.2.2.w - (W (G h)).w) / (2 * π) + 1 / 2⌋ with hN
  have hNm : Measurable N := by
    have h1 : Measurable fun h : StateRec => h.2.2.w := measurable_w.comp measurable_snd.snd
    have h2 : Measurable fun h : StateRec => (W (G h)).w := measurable_w.comp (hW.comp hG)
    exact Int.measurable_floor.comp (((h1.sub h2).div_const _).add_const _)
  set Y : DiskPair → DiskPair := fun y => shiftPair p (-(N (H y))) (A y) with hY
  have hYm : AEMeasurable Y μ :=
    (measurable_shiftPairZ p).comp_aemeasurable ((hNm.neg.comp_aemeasurable hHm).prodMk hAm)
  have yN : ∀ᵐ y ∂μ, (J y).separated → ∀ n : ℤ, refWord p (J y) = shiftWord n (W (J y)) →
      refWord p (J y) = shiftWord (n - N (H y)) (H y).2.2 ∧ W (J y) = shiftWord (-(N (H y))) (H y).2.2 := by
    filter_upwards [yW] with y hy hsp n hn'
    obtain ⟨m, hm'⟩ := hy hsp
    have e : W (J y) = shiftWord (m - n) (H y).2.2 := by
      have h := congrArg (shiftWord (-n)) (hn'.symm.trans hm')
      rw [shiftWord_add, shiftWord_add, neg_add_cancel, shiftWord_zero] at h
      rw [h, neg_add_eq_sub]
    have hN' : N (H y) = n - m := by
      have ew : (W (J y)).w = (H y).2.2.w + turn (m - n) := by rw [e]; rfl
      have h1 : ((H y).2.2.w - (W (J y)).w) / (2 * π) = ((n - m : ℤ) : ℝ) := by
        rw [ew, div_eq_iff Real.two_pi_pos.ne']
        unfold turn; push_cast; ring
      show ⌊((H y).2.2.w - (W (J y)).w) / (2 * π) + 1 / 2⌋ = n - m
      rw [h1, Int.floor_eq_iff]
      constructor <;> linarith
    refine ⟨?_, ?_⟩
    · rw [hm', hN', show n - (n - m) = m by ring]
    · rw [e, hN', show -(n - m) = m - n by ring]
  have Hrec : ∀ y : DiskPair, (H y).2.2 = CircleWord.reciprocal (y.1.W (τ y.1)) (y.1.V 0 (τ y.1)) p.ρ :=
    fun y => atCut_reciprocal _ _ _ _ _
  -- the Markov versions of the two kernels
  obtain ⟨L1, hL1, hL1e⟩ := hL.1.1
  set Mk : CircleWord → Measure DiskPair := fun c => if L1 c univ = 1 then L1 c else Measure.dirac pair0 with hMk
  have hMkm : Measurable Mk :=
    Measurable.ite (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hL1) measurable_const)
      hL1 measurable_const
  have hMkp : ∀ c, IsProbabilityMeasure (Mk c) := fun c => by
    show IsProbabilityMeasure (if L1 c univ = 1 then L1 c else Measure.dirac pair0)
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  have hMke : ∀ c : CircleWord, c.ordered → Mk c = L c := by
    intro c hc
    have h1 : L1 c = L c := hL1e hc
    have h2 : IsProbabilityMeasure (L c) := hL.1.2 c hc
    show (if L1 c univ = 1 then L1 c else Measure.dirac pair0) = L c
    rw [h1, if_pos h2.measure_univ]
  set κJ : Kernel AnnularCut Code :=
    ⟨fun j => (Mk (W j)).map enc, (Measure.measurable_map enc measurable_enc).comp (hMkm.comp hW)⟩ with hκJ
  have hκJm : IsMarkovKernel κJ := ⟨fun j => by
    have := hMkp (W j)
    show IsProbabilityMeasure ((Mk (W j)).map enc)
    infer_instance⟩
  have hSm : MeasurableSet {j : AnnularCut | j.separated} := measurableSet_separated
  set τA : Measure AnnularCut := μ.map J with hτA
  -- the reference pair dominates the pair (grown cut, shifted rest)
  have hjointref : ∀ t : Set (AnnularCut × Code), MeasurableSet t → (τA ⊗ₘ κJ) t = 0 →
      μ {y | (J y).separated ∧ (J y, enc (Y y)) ∈ t} = 0 := by
    intro t htm h0
    have h1 : ∀ᵐ j ∂τA, κJ j (Prod.mk j ⁻¹' t) = 0 := by
      rw [Measure.compProd_apply htm,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left htm)] at h0
      exact h0
    have h2 : ∀ᵐ y ∂μ, κJ (J y) (Prod.mk (J y) ⁻¹' t) = 0 := ae_of_ae_map hJae h1
    set T : Set (StateRec × DiskPair) :=
      {q | (G q.1).separated ∧ (G q.1, enc (shiftPair p (-(N q.1)) q.2)) ∈ t} with hT
    have Tm : MeasurableSet T := by
      have h3 : Measurable fun q : StateRec × DiskPair => (G q.1, enc (shiftPair p (-(N q.1)) q.2)) :=
        (hG.comp measurable_fst).prodMk (measurable_enc.comp
          ((measurable_shiftPairZ p).comp (((hNm.comp measurable_fst).neg).prodMk measurable_snd)))
      exact ((hG.comp measurable_fst) hSm).inter (h3 htm)
    have h4 : {y | (J y).separated ∧ (J y, enc (Y y)) ∈ t} = (fun y => (H y, A y)) ⁻¹' T := rfl
    have h5 : ∀ᵐ y ∂μ, κH (H y) (Prod.mk (H y) ⁻¹' T) = 0 := by
      filter_upwards [h2, ae_of_ae_map hHm hκH, ylive, yG, yN] with y hy2 hyκ hyl hyG hyN
      by_cases hsp : (J y).separated
      · obtain ⟨n, hn'⟩ := hyG.2 hsp
        have hW' := (hyN hsp n hn').2
        have hcord : (H y).2.2.ordered := hyl.2.2
        have hWord : (W (J y)).ordered := by
          rw [hW', Hrec y, shiftWord_reciprocal]
          exact ordered_turn _ _ _ _ (by rw [← Hrec y]; exact hcord)
        have hLW : L (W (J y)) = (L (H y).2.2).map (shiftPair p (-(N (H y)))) := by
          rw [hW', Hrec y, shiftWord_reciprocal]
          exact hLs _ _ (by rw [← Hrec y]; exact hcord) _
        have e : Prod.mk (H y) ⁻¹' T = shiftPair p (-(N (H y))) ⁻¹' (enc ⁻¹' (Prod.mk (J y) ⁻¹' t)) := by
          ext z
          exact ⟨fun h => h.2, fun h => ⟨hsp, h⟩⟩
        have h6 : κJ (J y) (Prod.mk (J y) ⁻¹' t) = L (W (J y)) (enc ⁻¹' (Prod.mk (J y) ⁻¹' t)) := by
          show (Mk (W (J y))).map enc _ = _
          rw [Measure.map_apply measurable_enc (measurable_prodMk_left htm), hMke _ hWord]
        rw [hyκ, e, ← Measure.map_apply (measurable_shiftPair p _) (measurable_enc (measurable_prodMk_left htm)),
          ← hLW, ← h6]
        exact hy2
      · have e : Prod.mk (H y) ⁻¹' T = ∅ := by
          ext z
          exact ⟨fun h => absurd h.1 hsp, fun h => h.elim⟩
        rw [e, measure_empty]
    rw [h4, ← Measure.map_apply_of_aemeasurable (hHm.prodMk hAm) Tm, hjH, Measure.compProd_apply Tm,
      lintegral_map' (Kernel.measurable_kernel_prodMk_left Tm).aemeasurable hHm,
      lintegral_congr_ae h5, lintegral_zero]
  -- measurable versions
  set J' := hJae.mk J with hJ'
  have hJ'm : Measurable J' := hJae.measurable_mk
  have hJJ : J =ᵐ[μ] J' := hJae.ae_eq_mk
  set Yk := hYm.mk Y with hYk
  have hYkm : Measurable Yk := hYm.measurable_mk
  have hYY : Y =ᵐ[μ] Yk := hYm.ae_eq_mk
  set g : Code → Code := fun z => enc (Yk (dec z)) with hgdef
  have hgm : Measurable g := measurable_enc.comp (hYkm.comp measurable_dec)
  have hFae : AEMeasurable F γ := grows.1
  set Fm := hFae.mk F with hFm
  have hFmm : Measurable Fm := hFae.measurable_mk
  have hFF : F =ᵐ[γ] Fm := hFae.ae_eq_mk
  obtain ⟨Kk, hKkm, hKke, hjF⟩ := given_joint γ F id K hK
  have hmapF : γ.map Fm = γ.map F := (Measure.map_congr hFF).symm
  have hjoint : γ.map (fun ω => (Fm ω, ω)) = (γ.map Fm) ⊗ₘ Kk := by
    have e : γ.map (fun ω => (Fm ω, ω)) = γ.map (fun ω => (F ω, id ω)) :=
      Measure.map_congr (hFF.mono fun ω h => Prod.ext h.symm rfl)
    rw [e, hmapF]; exact hjF
  have hfibF : ∀ᵐ a ∂γ.map Fm, ∀ᵐ ω ∂Kk a, Fm ω = a := by
    rw [hmapF]
    have h1 := fiber_given (hK : Given γ F id K)
    have h2 := ae_given hK hFF
    filter_upwards [h1, h2, hKke] with a e1 e2 e3
    rw [e3]
    filter_upwards [e1, e2] with ω w1 w2
    rw [← w2]; exact w1
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have : Nonempty (Fld I.window) := ⟨0⟩
  have : Nonempty Code := ⟨enc pair0⟩
  have : IsProbabilityMeasure (μ.map enc) := inferInstance
  -- the three facts on a line of the old cut chosen in `grownIn`
  set Qlev : ℕ → Fld I.window → Prop := fun M h => ∃ A0 : Curve, I.lineBefore p h false A0 ∧
    I.growthCut A0 s (F h) ∧ ∀ w : ℂ, w.re = xl I.modulus M → I.logPoint w ∉ (I.logPoint ∘ value) '' A0.trace
    with hQlev
  have lev : ∀ᵐ h ∂γ, ∃ N0 : ℕ, ∀ M ≥ N0, Qlev M h := by
    filter_upwards [grows.2.1] with h gi
    obtain ⟨A0, hl, hg0⟩ := gi
    obtain ⟨N0, hN0⟩ := exit I I A0 hI hI rfl hl.2.2.2.1
    exact ⟨N0, fun M hM => ⟨A0, hl, hg0, (hN0 M hM).2⟩⟩
  -- the transfer, for each pair of levels
  have key : ∀ n : ℕ, 1 / ((n : ℝ) + 1) < s → ∃ M2 : ℕ, ∀ M ≥ M2, 1 / ((M : ℝ) + 1) < I.modulus →
      ∀ᵐ a ∂γ.map Fm, a.marked → a.modulus = s → a.separated → ∀ᵐ h ∂Kk a, Qlev M h →
        ∃ (C : Curve) (σ : ℝ) (B : Curve), I.lineBefore p h false C ∧ IGBlueprint.QGrow.Driven I C ∧
          C.finish ∈ IGBlueprint.QLines.level (xl I.modulus M) ∧ σ ∈ Ioo (0 : ℝ) 1 ∧ a.stub = I.stub.join (phys I (C.part 0 σ)) ∧
          a.lineBefore p (restrictField a.window h) false B ∧ B.finish ∈ IGBlueprint.QLines.level (xl s n) ∧
          (phys a B).Prefix (phys I (C.part σ 1)) := by
    intro n hns
    obtain ⟨M0, hM0⟩ := hRest n hns
    refine ⟨max M1 M0, fun M hM hMm => ?_⟩
    have hM1 : M ≥ M1 := le_trans (le_max_left _ _) hM
    have hMM0 : M ≥ M0 := le_trans (le_max_right _ _) hM
    obtain ⟨hfield, hgeom⟩ := hM0 M hMM0
    have hxpos : 0 < 1 / ((M : ℝ) + 1) := by positivity
    set x := xl I.modulus M with hx
    have hxI : x ∈ Ioo 0 I.modulus := by
      rw [hx]; unfold xl; constructor <;> linarith
    have hx' : mid I x ∈ Ioo 0 I.modulus := by
      unfold mid; constructor <;> linarith [hxI.1, hxI.2]
    obtain ⟨-, hle, hac⟩ := hce I hI hsep htip _ hx'
    have hf : Measurable (restrictField (collar I (mid I x)) : Fld I.window → Fld (collar I (mid I x))) :=
      IGBlueprint.Lib.N2_3R.measurable_restrictField hle
    have : StandardBorelSpace (Fld (collar I (mid I x))) := LQGMetric.standardBorelSpace_distOn _
    obtain ⟨d1, d2, d3, d4⟩ := hrc I hI hsep htip _ hx'
    have hTm : Measurable (toCollar p I (mid I x)) := IGBlueprint.Lib.N27_1.measurable_pullAdd_fixed d1 d2 d3 d4
    have hcm : Measurable fun z : Code => toCollar p I (mid I x) z.2 := hTm.comp measurable_snd
    have hac' : γ.map (restrictField (collar I (mid I x))) ≪
        (μ.map enc).map (fun z : Code => toCollar p I (mid I x) z.2) := by
      have e : (μ.map enc).map (fun z : Code => toCollar p I (mid I x) z.2) =
          (refLaw p I).map (toCollar p I (mid I x)) := by
        rw [Measure.map_map hcm measurable_enc, ← hsnd, Measure.map_map hTm measurable_snd]
        rfl
      rw [e]; exact hac
    obtain ⟨Pc, hPcp, hPc1, hPc2, hPcc⟩ := couple γ _ hf (μ.map enc) _ hcm hac'
    have push : ∀ {Q : DiskPair → Prop}, (∀ᵐ y ∂μ, Q y) → ∀ᵐ v ∂Pc, Q (dec v.2) := by
      intro Q hQ
      have h1 : ∀ᵐ z ∂μ.map enc, Q (dec z) :=
        ae_code enc dec measurable_enc measurable_dec (ylive.mono fun y h => dec_enc h.1) hQ
      exact ae_of_ae_map measurable_snd.aemeasurable (hPc2.ae_le h1)
    have pushγ : ∀ {Q : Fld I.window → Prop}, (∀ᵐ h ∂γ, Q h) → ∀ᵐ v ∂Pc, Q v.1 := by
      intro Q hQ
      rw [← hPc1] at hQ
      exact ae_of_ae_map measurable_fst.aemeasurable hQ
    set Δ : Set (Fld I.window × Code) := {v | Fm v.1 = J' (dec v.2)} with hΔ
    have Δm : MeasurableSet Δ :=
      measurableSet_eq_fun (hFmm.comp measurable_fst) (hJ'm.comp (measurable_dec.comp measurable_snd))
    set ψ := Pc.condKernel with hψ
    have hdis : γ ⊗ₘ ψ = Pc := by
      have h1 : Pc.fst = γ := hPc1
      rw [← h1]; exact Pc.disintegrate Pc.condKernel
    set D : Set (Fld I.window) := {h | ψ h (Prod.mk h ⁻¹' Δᶜ) = 0} with hD
    have Dm : MeasurableSet D := (Kernel.measurable_kernel_prodMk_left Δm.compl) (measurableSet_singleton 0)
    have hDΔ : Pc {v | v.1 ∈ D ∧ v ∉ Δ} = 0 := by
      have m1 : MeasurableSet {v : Fld I.window × Code | v.1 ∈ D ∧ v ∉ Δ} := (measurable_fst Dm).inter Δm.compl
      have h1 : (γ ⊗ₘ ψ) {v | v.1 ∈ D ∧ v ∉ Δ} = 0 := by
        rw [Measure.compProd_apply m1]
        refine (lintegral_congr fun h => ?_).trans lintegral_zero
        by_cases hh : h ∈ D
        · exact measure_mono_null (fun z hz => hz.2) hh
        · have e : Prod.mk h ⁻¹' {v : Fld I.window × Code | v.1 ∈ D ∧ v ∉ Δ} = ∅ := by
            ext z
            exact ⟨fun hz => absurd hz.1 hh, fun hz => hz.elim⟩
          rw [e, measure_empty]
      rwa [hdis] at h1
    -- the facts on the coupled space
    have sΔ : ∀ᵐ v ∂Pc, Qlev M v.1 → v ∈ Δ := by
      obtain ⟨Gl, -, hGl⟩ := hrl I hI hsep htip x hxI
      filter_upwards [push (radae hGl), push (hrf I hI hsep htip x hxI L hL), push yG, push (radae (hStub M hM1)),
        push hJJ, hPcc, pushγ (hn I hI hsep), pushγ hFF] with v r1 r2 r3 r4 r5 r6 r7 r8 hQv
      obtain ⟨A0, hl0, hg0, hlev⟩ := hQv
      set C := Gl (dec v.2).1 with hC
      have hfol : I.follows p v.1 false C := r2 C r1 v.1 r6
      have hlC : I.lineBefore p v.1 false C := ⟨r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1, hfol⟩
      have hDC : IGBlueprint.QGrow.Driven I C := by
        obtain ⟨e, -, he1, he2, t, htt, he3⟩ := r1.2.2.2.2.2.2.1
        exact ⟨e, he1, he2, t, htt, he3⟩
      obtain ⟨-, -, co, cm, cmod, ctime, cstr, -, -⟩ := r3.1
      obtain ⟨σ, hσ, hstub, hgr⟩ := r4 C r1
      have hJC : I.growthCut C s (J (dec v.2)) := ⟨co, cm, cmod, ctime, cstr, σ, hσ, hstub, hgr⟩
      have hpre : A0.Prefix C := by
        rcases r7 A0 C hl0 hlC with h | h
        · exact h
        · obtain ⟨t, htt, he⟩ := h
          obtain ⟨w, hwre, hw⟩ := r1.2.2.2.2.1
          exfalso
          refine hlev w hwre ⟨C.finish, ?_, ?_⟩
          · rw [← he, IGBlueprint.Lib.N47_3Fin.run_part_one]
            exact ⟨t, htt, rfl⟩
          · rw [← hw]; rfl
      have d0 : IGBlueprint.QGrow.LineData I A0 := ⟨hl0.1, hl0.2.1, hl0.2.2.1, hl0.2.2.2.1⟩
      have dC : IGBlueprint.QGrow.LineData I C := ⟨hlC.1, hlC.2.1, hlC.2.2.1, hlC.2.2.2.1⟩
      have e : F v.1 = J (dec v.2) :=
        IGBlueprint.QGrow.growth_det_prefix I (F v.1) (J (dec v.2)) s A0 C hI hsep d0 dC hDC hpre hg0 hJC
      show Fm v.1 = J' (dec v.2)
      rw [← r8, ← r5]; exact e
    have lift : ∀ᵐ h ∂γ, Qlev M h → h ∈ D := by
      have h1 : ∀ᵐ v ∂γ ⊗ₘ ψ, Qlev M v.1 → v ∈ Δ := by rw [hdis]; exact sΔ
      filter_upwards [Measure.ae_ae_of_ae_compProd h1] with h hh hQh
      exact ae_iff.1 (hh.mono fun z hz => hz hQh)
    set R : Fld I.window → Code → Prop := fun h z => (h ∈ D → (h, z) ∈ Δ) ∧ ((h, z) ∈ Δ → (Fm h).separated →
      ∃ (C : Curve) (σ : ℝ) (m : ℤ), I.lineBefore p h false C ∧ IGBlueprint.QGrow.Driven I C ∧
        C.finish ∈ IGBlueprint.QLines.level x ∧ σ ∈ Ioo (0 : ℝ) 1 ∧ (Fm h).stub = I.stub.join (phys I (C.part 0 σ)) ∧
        refWord p (Fm h) = shiftWord m (W (Fm h)) ∧
        restrictField (collar (Fm h) (mid (Fm h) (xl s n))) (restrictField (Fm h).window h) =
          toCollar p (Fm h) (mid (Fm h) (xl s n)) (shiftPair p m (dec (g z))).2 ∧
        ∀ B : Curve, RefLine (Fm h) (xl s n) (shiftPair p m (dec (g z))).1 B →
          (phys (Fm h) B).Prefix (phys I (C.part σ 1))) with hR
    have hRae : ∀ᵐ v ∂Pc, R v.1 v.2 := by
      obtain ⟨Gl, -, hGl⟩ := hrl I hI hsep htip x hxI
      have h0 : ∀ᵐ v ∂Pc, v.1 ∈ D → v ∈ Δ := by
        rw [ae_iff]
        refine measure_mono_null (fun v hv => ?_) hDΔ
        simp only [mem_setOf_eq, Classical.not_imp] at hv
        exact hv
      filter_upwards [h0, push (radae hGl), push (hrf I hI hsep htip x hxI L hL), push yG, push yN,
        push (radae (hStub M hM1)), push (hfield L hL), push (radae hgeom), push hJJ, push hYY, push ylive, hPcc,
        pushγ hFF] with v r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
      refine ⟨r0, fun hΔv hsp => ?_⟩
      set y := dec v.2 with hy
      have eF : Fm v.1 = J y := by rw [r8]; exact hΔv
      rw [eF] at hsp ⊢
      set C := Gl y.1 with hC
      have hfol : I.follows p v.1 false C := r2 C r1 v.1 r11
      have hlC : I.lineBefore p v.1 false C := ⟨r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1, hfol⟩
      have hDC : IGBlueprint.QGrow.Driven I C := by
        obtain ⟨e, -, he1, he2, t, htt, he3⟩ := r1.2.2.2.2.2.2.1
        exact ⟨e, he1, he2, t, htt, he3⟩
      obtain ⟨σ, hσ, hstub, -⟩ := r5 C r1
      obtain ⟨nW, hnW⟩ := r3.2 hsp
      have hm1 := (r4 hsp nW hnW).1
      have hgz : dec (g v.2) = Y y := by
        have h1 : g v.2 = enc (Y y) := by
          show enc (Yk (dec v.2)) = enc (Y y)
          rw [← hy, ← r9]
        rw [h1]
        exact dec_enc (paths_shift _ (paths_rest r10.1 _))
      have hsh : shiftPair p nW (dec (g v.2)) = shiftPair p (nW - N (H y)) (A y) := by
        rw [hgz]
        show shiftPair p nW (shiftPair p (-(N (H y))) (A y)) = _
        rw [shiftPair_add, ← sub_eq_add_neg]
      refine ⟨C, σ, nW, hlC, hDC, r1.2.2.2.2.1, hσ, hstub, hnW, ?_, ?_⟩
      · rw [hsh]
        exact r6 hsp _ hm1 v.1 r11
      · intro B hB
        rw [hsh] at hB
        exact r7 hsp _ hm1 C B r1 hB σ hσ hstub
    set E : AnnularCut → Set Code := fun a => {z | a.marked → a.modulus = s → a.separated → ∀ m : ℤ,
      refWord p a = shiftWord m (W a) → ∃ B : Curve, RefLine a (xl s n) (shiftPair p m (dec z)).1 B ∧
        ∀ h' : Fld a.window, restrictField (collar a (mid a (xl s n))) h' =
          toCollar p a (mid a (xl s n)) (shiftPair p m (dec z)).2 → a.follows p h' false B} with hE
    have hEae : ∀ᵐ a ∂γ.map Fm, a ∈ {j : AnnularCut | j.separated} → ∀ᵐ z ∂κJ a, z ∈ E a := by
      refine Eventually.of_forall fun a _ => ?_
      by_cases hc : a.marked ∧ a.modulus = s ∧ a.separated
      swap
      · exact Eventually.of_forall fun z h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
      obtain ⟨am, amod, asep⟩ := hc
      have h1 : ∀ᵐ z ∂κJ a, ∀ m : ℤ, refWord p a = shiftWord m (W a) →
          ∃ B : Curve, RefLine a (xl s n) (shiftPair p m (dec z)).1 B ∧
            ∀ h' : Fld a.window, restrictField (collar a (mid a (xl s n))) h' =
              toCollar p a (mid a (xl s n)) (shiftPair p m (dec z)).2 → a.follows p h' false B := by
        refine ae_all_iff.2 fun m => ?_
        by_cases hw : refWord p a = shiftWord m (W a)
        swap
        · exact Eventually.of_forall fun z h => absurd h hw
        have atip : TipRead a := am.2.2.2.2.2.2.2.1
        have haw : (refWord p a).ordered := hro a am asep atip
        have eW : W a = shiftWord (-m) (refWord p a) := by
          rw [hw, shiftWord_add, neg_add_cancel, shiftWord_zero]
        have hrec : refWord p a = CircleWord.reciprocal ((refRay a).w a.time) (refForce a) p.ρ := rfl
        have hWo : (W a).ordered := by
          rw [eW, hrec, shiftWord_reciprocal]
          exact ordered_turn _ _ _ _ haw
        have hLW : L (W a) = (L (refWord p a)).map (shiftPair p (-m)) := by
          rw [eW, hrec, shiftWord_reciprocal]
          exact hLs _ _ haw _
        have hback : (L (W a)).map (shiftPair p m) = L (refWord p a) := by
          rw [hLW, Measure.map_map (measurable_shiftPair p _) (measurable_shiftPair p _)]
          have e : shiftPair p m ∘ shiftPair p (-m) = id := by
            funext y
            show shiftPair p m (shiftPair p (-m) y) = y
            rw [shiftPair_add, add_neg_cancel, shiftPair_zero]
          rw [e, Measure.map_id]
        have hxa : xl s n ∈ Ioo 0 a.modulus := by
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          rw [amod]; unfold xl; constructor <;> linarith
        obtain ⟨Ga, -, hGa⟩ := hrl a am asep atip _ hxa
        have hca := hL.2 (refWord p a) haw
        simp only [zero_div] at hca
        have hfa : (L (refWord p a)).map Prod.fst = radial p.q 0 (refWord p a) := hca.1.1
        have q1 : ∀ᵐ y ∂L (refWord p a), RefLine a (xl s n) y.1 (Ga y.1) := by
          rw [← hfa] at hGa
          exact ae_of_ae_map measurable_fst.aemeasurable hGa
        have q2 : ∀ᵐ y ∂L (refWord p a), ∃ B : Curve, RefLine a (xl s n) y.1 B ∧
            ∀ h' : Fld a.window, restrictField (collar a (mid a (xl s n))) h' =
              toCollar p a (mid a (xl s n)) y.2 → a.follows p h' false B := by
          filter_upwards [q1, hrf a am asep atip _ hxa L hL] with y y1 y2
          exact ⟨Ga y.1, y1, y2 _ y1⟩
        rw [← hback] at q2
        have q3 := ae_of_ae_map (measurable_shiftPair p m).aemeasurable q2
        have hcW := hL.2 (W a) hWo
        simp only [zero_div] at hcW
        have hfW : (L (W a)).map Prod.fst = radial p.q 0 (W a) := hcW.1.1
        have hkW : ¬(W a).killed := by
          rw [eW, hrec, shiftWord_reciprocal]
          exact not_killed_reciprocal _ _ _ hrho
        have hpW : ∀ᵐ y ∂L (W a), Paths y.1 := by
          have h2 := IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := 0) hp.1.1 hWo hkW
          rw [← hfW] at h2
          exact (ae_of_ae_map measurable_fst.aemeasurable h2).mono fun y h => h.1
        have q4 := ae_code enc dec measurable_enc measurable_dec (hpW.mono fun y h => dec_enc h) q3
        have e : κJ a = (L (W a)).map enc := by
          show (Mk (W a)).map enc = _
          rw [hMke _ hWo]
        rw [e]
        exact q4.mono fun z hz _ => hz
      exact h1.mono fun z hz _ _ _ => hz
    have hacPc : ∀ t : Set (AnnularCut × Code), MeasurableSet t → (τA ⊗ₘ κJ) t = 0 →
        Pc {v | v.1 ∈ D ∧ Fm v.1 ∈ {j : AnnularCut | j.separated} ∧ (Fm v.1, g v.2) ∈ t} = 0 := by
      intro t htm h0
      have m2 : MeasurableSet {z : Code | (J' (dec z)).separated ∧ (J' (dec z), g z) ∈ t} := by
        have h1 : Measurable fun z : Code => (J' (dec z), g z) := (hJ'm.comp measurable_dec).prodMk hgm
        exact (((hJ'm.comp measurable_dec) hSm)).inter (h1 htm)
      have h2 : (μ.map enc) {z | (J' (dec z)).separated ∧ (J' (dec z), g z) ∈ t} = 0 := by
        rw [Measure.map_apply measurable_enc m2]
        have h3 := hjointref t htm h0
        refine measure_mono_null_ae ?_ h3
        filter_upwards [ylive, hJJ, hYY] with y y1 y2 y3 hy
        have hy' : (J' (dec (enc y))).separated ∧ (J' (dec (enc y)), g (enc y)) ∈ t := hy
        have eg : g (enc y) = enc (Y y) := by
          show enc (Yk (dec (enc y))) = enc (Y y)
          rw [dec_enc y1.1, ← y3]
        rw [dec_enc y1.1, ← y2, eg] at hy'
        exact hy'
      have h4 : Pc (Prod.snd ⁻¹' {z : Code | (J' (dec z)).separated ∧ (J' (dec z), g z) ∈ t}) = 0 := by
        have := hPc2 h2
        rwa [Measure.map_apply measurable_snd m2] at this
      refine measure_mono_null (fun v hv => ?_) (measure_union_null h4 hDΔ)
      by_cases hv' : v ∈ Δ
      · left
        have e : Fm v.1 = J' (dec v.2) := hv'
        have h5 := hv.2
        rw [e] at h5
        exact h5
      · exact Or.inr ⟨hv.1, hv'⟩
    have fp := fibre_pick γ Fm hFmm Kk hjoint Pc hPc1 g hgm D Dm τA κJ {j : AnnularCut | j.separated} hSm hacPc
      R hRae hfibF E hEae
    have liftK : ∀ᵐ a ∂γ.map Fm, ∀ᵐ h ∂Kk a, Qlev M h → h ∈ D := by
      rw [hmapF]
      filter_upwards [ae_given hK lift, hKke] with a h1 h2
      rw [h2]; exact h1
    filter_upwards [fp, liftK] with a h1 h2
    intro am amod asep
    filter_upwards [h1 asep, h2] with h k1 k2 hQh
    have hhD := k2 hQh
    obtain ⟨z, hzE, hFa, hRz⟩ := k1 hhD
    have hsp : (Fm h).separated := by rw [hFa]; exact asep
    obtain ⟨C, σ, m, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hRz.2 (hRz.1 hhD) hsp
    rw [hFa] at c5 c6
    obtain ⟨B, b1, b2⟩ := hzE am amod asep m c6
    have c7' : restrictField (collar a (mid a (xl s n))) (restrictField a.window h) =
        toCollar p a (mid a (xl s n)) (shiftPair p m (dec (g z))).2 := by
      subst hFa; exact c7
    have c8' : (phys a B).Prefix (phys I (C.part σ 1)) := by
      subst hFa; exact c8 B b1
    have hfol := b2 _ c7'
    exact ⟨C, σ, B, c1, c2, c3, c4, c5, ⟨b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1, hfol⟩, b1.2.2.2.2.1, c8'⟩
  -- assembly
  choose M2f hM2f using key
  have all : ∀ᵐ a ∂γ.map Fm, ∀ n : ℕ, ∀ hns : 1 / ((n : ℝ) + 1) < s, ∀ M : ℕ,
      M ≥ M2f n hns → 1 / ((M : ℝ) + 1) < I.modulus →
      a.marked → a.modulus = s → a.separated → ∀ᵐ h ∂Kk a, Qlev M h →
        ∃ (C : Curve) (σ : ℝ) (B : Curve), I.lineBefore p h false C ∧ IGBlueprint.QGrow.Driven I C ∧
          C.finish ∈ IGBlueprint.QLines.level (xl I.modulus M) ∧ σ ∈ Ioo (0 : ℝ) 1 ∧ a.stub = I.stub.join (phys I (C.part 0 σ)) ∧
          a.lineBefore p (restrictField a.window h) false B ∧ B.finish ∈ IGBlueprint.QLines.level (xl s n) ∧
          (phys a B).Prefix (phys I (C.part σ 1)) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hns : 1 / ((n : ℝ) + 1) < s
    swap
    · exact Eventually.of_forall fun a h => absurd h hns
    have h1 : ∀ᵐ a ∂γ.map Fm, ∀ M : ℕ, M ≥ M2f n hns → 1 / ((M : ℝ) + 1) < I.modulus →
        a.marked → a.modulus = s → a.separated → ∀ᵐ h ∂Kk a, Qlev M h →
          ∃ (C : Curve) (σ : ℝ) (B : Curve), I.lineBefore p h false C ∧ IGBlueprint.QGrow.Driven I C ∧
            C.finish ∈ IGBlueprint.QLines.level (xl I.modulus M) ∧ σ ∈ Ioo (0 : ℝ) 1 ∧ a.stub = I.stub.join (phys I (C.part 0 σ)) ∧
            a.lineBefore p (restrictField a.window h) false B ∧ B.finish ∈ IGBlueprint.QLines.level (xl s n) ∧
            (phys a B).Prefix (phys I (C.part σ 1)) := by
      refine ae_all_iff.2 fun M => ?_
      by_cases hM : M ≥ M2f n hns ∧ 1 / ((M : ℝ) + 1) < I.modulus
      swap
      · exact Eventually.of_forall fun a h1 h2 => absurd ⟨h1, h2⟩ hM
      exact (hM2f n hns M hM.1 hM.2).mono fun a ha _ _ => ha
    exact h1.mono fun a ha _ => ha
  have small : ∀ d : ℝ, 0 < d → ∃ N0 : ℕ, ∀ M ≥ N0, 1 / ((M : ℝ) + 1) < d := by
    intro d hd
    obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hd
    refine ⟨N0, fun M hM => lt_of_le_of_lt ?_ hN0⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hM 1)
  have levK : ∀ᵐ a ∂γ.map F, ∀ᵐ h ∂K a, ∃ N0 : ℕ, ∀ M ≥ N0, Qlev M h := ae_given hK lev
  rw [hmapF] at all hfibF
  filter_upwards [hfiber, hnest, levK, all, hKke] with a fib nest lv al eK
  intro hJm hJs hlaw hsp
  have thinJ : ∀ᵐ h ∂K a, ∀ B, a.lineBefore p (restrictField a.window h) false B →
      interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ a.base} = ∅ := by
    have h1 := ht a hJm hsp
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  have alh : ∀ᵐ h ∂K a, ∀ n : ℕ, ∀ hns : 1 / ((n : ℝ) + 1) < s, ∀ M : ℕ,
      M ≥ M2f n hns → 1 / ((M : ℝ) + 1) < I.modulus → Qlev M h →
        ∃ (C : Curve) (σ : ℝ) (B : Curve), I.lineBefore p h false C ∧ IGBlueprint.QGrow.Driven I C ∧
          C.finish ∈ IGBlueprint.QLines.level (xl I.modulus M) ∧ σ ∈ Ioo (0 : ℝ) 1 ∧ a.stub = I.stub.join (phys I (C.part 0 σ)) ∧
          a.lineBefore p (restrictField a.window h) false B ∧ B.finish ∈ IGBlueprint.QLines.level (xl s n) ∧
          (phys a B).Prefix (phys I (C.part σ 1)) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hns : 1 / ((n : ℝ) + 1) < s
    swap
    · exact Eventually.of_forall fun h c => absurd c hns
    have h1 : ∀ᵐ h ∂K a, ∀ M : ℕ, M ≥ M2f n hns → 1 / ((M : ℝ) + 1) < I.modulus → Qlev M h →
        ∃ (C : Curve) (σ : ℝ) (B : Curve), I.lineBefore p h false C ∧ IGBlueprint.QGrow.Driven I C ∧
          C.finish ∈ IGBlueprint.QLines.level (xl I.modulus M) ∧ σ ∈ Ioo (0 : ℝ) 1 ∧ a.stub = I.stub.join (phys I (C.part 0 σ)) ∧
          a.lineBefore p (restrictField a.window h) false B ∧ B.finish ∈ IGBlueprint.QLines.level (xl s n) ∧
          (phys a B).Prefix (phys I (C.part σ 1)) := by
      refine ae_all_iff.2 fun M => ?_
      by_cases hM : M ≥ M2f n hns ∧ 1 / ((M : ℝ) + 1) < I.modulus
      swap
      · exact Eventually.of_forall fun h c1 c2 => absurd ⟨c1, c2⟩ hM
      have h2 := al n hns M hM.1 hM.2 hJm hJs hsp
      rw [eK] at h2
      exact h2.mono fun h x _ _ => x
    exact h1.mono fun h x _ => x
  filter_upwards [fib, nest, lv, alh, thinJ] with h gi nh lvh kh th
  intro A T hA gA T₁ hT₁
  have ho : a.outer = I.outer := by
    obtain ⟨A0, -, o, -⟩ := gi
    exact o
  obtain ⟨NJ, hNJ⟩ := exit I a A hI hJm ho hA.2.2.2.1
  obtain ⟨NA, hNA⟩ := exit I I A hI hI rfl hA.2.2.2.1
  obtain ⟨Nx, hNx⟩ := small I.modulus hm
  obtain ⟨Nh, hNh⟩ := lvh
  have hns : 1 / ((NJ : ℝ) + 1) < s := hJs ▸ (hNJ NJ le_rfl).1
  set M := max (M2f NJ hns) (max NA (max Nx Nh)) with hMdef
  have m1 : M ≥ M2f NJ hns := le_max_left _ _
  have m2 : M ≥ NA := le_trans (le_max_left _ _) (le_max_right _ _)
  have m3 : M ≥ Nx := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have m4 : M ≥ Nh := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨C, σ, B, hC, hDC, hCx, hσ, hstub, hB, hBx, hpre⟩ := kh NJ hns M m1 (hNx M m3) (hNh M m4)
  have hAC : A.Prefix C := by
    rcases nh A C hA hC with h1 | h1
    · exact h1
    · obtain ⟨t, htt, he⟩ := h1
      obtain ⟨w, hwre, hw⟩ := hCx
      exfalso
      refine (hNA M m2).2 w hwre ⟨C.finish, ?_, ?_⟩
      · rw [← he, IGBlueprint.Lib.N47_3Fin.run_part_one]
        exact ⟨t, htt, rfl⟩
      · rw [← hw]; rfl
  have dA : IGBlueprint.QGrow.LineData I A := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  have dC : IGBlueprint.QGrow.LineData I C := ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1⟩
  obtain ⟨T2, hT2, hsh⟩ := shorten I A C dA dC hAC T gA.1
  have hstub2 : a.stub = I.stub.join (phys I (C.part 0 T2)) := by rw [← hsh]; exact gA.2.1
  have eσ : T2 = σ := by
    rcases lt_trichotomy T2 σ with h1 | h1 | h1
    · have := IGBlueprint.QGrow.modulus_falls I a a C _ _ hI dC hDC hT2.1 h1 hσ.2 hJm hJm ho ho hstub2 hstub
      exact absurd this (lt_irrefl _)
    · exact h1
    · have := IGBlueprint.QGrow.modulus_falls I a a C _ _ hI dC hDC hσ.1 h1 hT2.2 hJm hJm ho ho hstub hstub2
      exact absurd this (lt_irrefl _)
  rw [eσ] at hsh
  obtain ⟨w, hwre, hw⟩ := hBx
  have hwm : w.re ∈ Ioo 0 a.modulus := by
    have h1 : 0 < 1 / ((NJ : ℝ) + 1) := by positivity
    have h2 : w.re = s - 1 / ((NJ : ℝ) + 1) := hwre
    rw [hJs, h2]; constructor <;> linarith
  have hBw : B.finish = pt w := hw.symm
  have affm : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo (fun s => a + (b - a) * s) (Icc (0:ℝ) 1) (Icc 0 1) := by
    intro a b h0 hab h1 s hs
    exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have Cc := chart_line I hI C hC.2.2.2.1
  set Hc : ℝ → Sph := fun x => I.logPoint (value (C.run (σ + (1 - σ) * x))) with hHcd
  have hHc : ContinuousOn Hc (Icc 0 1) :=
    chart_run I hI C hC.2.2.2.1 (fun x => σ + (1 - σ) * x) (by fun_prop) (affm σ 1 hσ.1.le hσ.2.le le_rfl)
  have hEH : phys I (C.part σ 1) = Curve.ofFun Hc :=
    IGBlueprint.Lib.N60_4Fin.part_map (A := C) (Φ := I.logPoint ∘ value) hσ.1.le hσ.2.le le_rfl Cc
  rw [hEH] at hpre
  obtain ⟨y, hy, he⟩ := prefix_ofFun a hJm B hB.2.1 hB.2.2.2.1 w hBw hwm hHc hpre
  set u := σ + (1 - σ) * y with hu
  have s1 : 0 < 1 - σ := by linarith [hσ.2]
  have hσu : σ < u := by rw [hu]; nlinarith [hy.1]
  have hu1 : u ≤ 1 := by rw [hu]; nlinarith [hy.2]
  have hu0 : 0 < u := hσ.1.trans hσu
  have huI : u ∈ unitInterval := ⟨hu0.le, hu1⟩
  have hpm : phys I (C.part σ u) = phys a B := by
    rw [he]
    refine (IGBlueprint.Lib.N60_4Fin.part_map (A := C) (Φ := I.logPoint ∘ value) hσ.1.le hσu.le hu1 Cc).trans ?_
    refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
    show I.logPoint (value (C.run _)) = I.logPoint (value (C.run _))
    congr 3; rw [hu]; ring
  have hCu : I.logPoint (value (C.run u)) = a.logPoint w := by
    have h1 : (phys a B).finish = a.logPoint w := by
      rw [phys_finish a hJm B hB.2.2.2.1, hBw]; rfl
    have h2 : (phys I (C.part σ u)).finish = I.logPoint (value (C.run u)) := by
      have e : phys I (C.part σ u) = Curve.ofFun fun x => I.logPoint (value (C.run (σ + (u - σ) * x))) :=
        IGBlueprint.Lib.N60_4Fin.part_map (A := C) (Φ := I.logPoint ∘ value) hσ.1.le hσu.le hu1 Cc
      rw [e, ofFun_finish (chart_run I hI C hC.2.2.2.1 (fun x => σ + (u - σ) * x) (by fun_prop)
        (affm σ u hσ.1.le hσu.le hu1))]
      congr 3; ring
    rw [← h2, hpm, h1]
  set C' := C.part 0 u with hC'
  set σ' := σ / u with hσ'
  have hσ'1 : σ' < 1 := (div_lt_one hu0).2 hσu
  have hσ'0 : 0 < σ' := div_pos hσ.1 hu0
  have hmul : u * σ' = σ := by rw [hσ']; field_simp
  have e1 : C'.part 0 σ' = C.part 0 σ := by
    rw [hC', IGBlueprint.Lib.N1_1.part_part C huI ⟨hσ'0.le, hσ'1.le⟩, hmul]
  have e2 : C'.part σ' 1 = C.part σ u := by
    rw [hC', part_of_prefix C huI hσ'0.le hσ'1.le le_rfl, hmul, mul_one]
  have hC'l : I.lineBefore p h false C' := by
    refine ⟨IGBlueprint.Lib.N4_5B.simple_part hC.1 le_rfl hu0 hu1, ?_, ?_, ?_,
      follows_prefix p I h false C hC.2.2.2.2 hu0 hu1⟩
    · rw [hC', IGBlueprint.Lib.N47_3Fin.run_part_zero]; exact hC.2.1
    · have h1 : C'.finish = C.run u := by rw [hC', IGBlueprint.Lib.N47_3Fin.run_part_one]
      have h2 : C.run u ∈ I.strip ∪ I.base := hC.2.2.2.1 ⟨u, huI, rfl⟩
      rw [h1]
      rcases h2 with h2 | h2
      · exact h2
      · exfalso
        obtain ⟨z, hz, hzu⟩ := h2
        have hz0 : z.re = 0 := hz
        have h3 : I.logPoint z ∈ I.stub.trace := (IGBlueprint.QGrow.strip_facts I hI).edge z hz0
        have h4 : I.logPoint z = a.logPoint w := by
          rw [← hCu, ← hzu]; rfl
        obtain ⟨-, -, -, -, -, -, -, h8, -, -⟩ := IGBlueprint.QGrow.line_facts I a C σ hI dC hσ hstub
        refine region_off_stub a hJm w hwm ?_
        rw [h8, ← h4]
        exact Or.inl h3
    · rw [hC', IGBlueprint.Lib.N47_3Fin.trace_part C le_rfl hu0.le hu1]
      refine Set.Subset.trans (image_mono (Icc_subset_Icc le_rfl hu1)) ?_
      rw [← IGBlueprint.Lib.N6_4.trace_eq_run]
      exact hC.2.2.2.1
  have hphys : phys I (C'.part σ' 1) = phys a B := by
    rw [e2]; exact hpm
  have hC'A : C'.part 0 σ' = A.part 0 T := by rw [e1]; exact hsh.symm
  have hcmp : A.Prefix C' ∨ C'.Prefix A := by
    obtain ⟨τ0, hτ0, hτe⟩ := hAC
    rcases le_or_gt τ0 u with h1 | h1
    · have h2 : τ0 / u ∈ unitInterval := ⟨div_nonneg hτ0.1 hu0.le, (div_le_one hu0).2 h1⟩
      refine Or.inl ⟨τ0 / u, h2, ?_⟩
      rw [hC', IGBlueprint.Lib.N1_1.part_part C huI h2, mul_div_cancel₀ τ0 hu0.ne', hτe]
    · have h0 : 0 < τ0 := hu0.trans h1
      have h2 : u / τ0 ∈ unitInterval := ⟨div_nonneg hu0.le h0.le, (div_le_one h0).2 h1.le⟩
      refine Or.inr ⟨u / τ0, h2, ?_⟩
      rw [← hτe, IGBlueprint.Lib.N1_1.part_part C hτ0 h2, mul_div_cancel₀ u h0.ne', hC']
  have hexit : a.logPoint w ∉ (I.logPoint ∘ value) '' A.trace :=
    (hNJ NJ le_rfl).2 w (by rw [hJs]; exact hwre)
  exact step p I a hI hJm ho h A B C' T σ' hA hC'l hB (th B hB) gA.1 ⟨hσ'0, hσ'1⟩ hC'A hphys hcmp w hBw hexit T₁ hT₁

end IGBlueprint.RefRoot

end RootPart

end

end

end

end RemainderPart

end Part_FullFromStopped

end
