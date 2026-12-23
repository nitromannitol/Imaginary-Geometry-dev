import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfGrn
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N81_2FinGmkB
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr13
import IGBlueprint.Lib.N79_1Dkr14

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 16130 to 16541. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. One change: the call of `piece_region` without `hD`. -/

/-! ### from Line1.lean -/
section

section Part_CutStopModulus
set_option autoImplicit false

/-! ### ModulusAlong: part ModulusEnd -/
section

/-! PART `ModulusAlong` of CutStop (node 79.1): along a driven line the modulus of the grown cut falls
strictly and continuously, and the cut grown up to `v` has modulus `s` exactly when `m v = s`. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.CutRoute
open IGBlueprint

/-- `ModulusAlong` up to the whole line, `v = 1` included, and at every value `s`. -/
def ModulusAlongWhole (I : AnnularCut) : Prop := ∀ A : Curve, LineData I A → Driven I A →
  ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ StrictAntiOn m (Icc 0 1) ∧ m 0 = I.modulus ∧
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ s : ℝ, ((∃ J, Grown I (A.part 0 v) s J) ↔ m v = s)

open IGBlueprint.QGrown in
/-- The cut grown up to the time `T`, from a ring map of the hull at that time (`grown_exists` at a given time). -/
theorem grown_at (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (A : Curve) (hA : IGBlueprint.QGrown.LineData I A)
    (hD : IGBlueprint.QGrown.Driven I A) (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1) (s : ℝ) (hs : 0 < s) (f : ℂ → ℂ)
    (hf : RingMap (hullAt I A T) s f) : ∃ J, Grown I (A.part 0 T) s J := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨g, hg⟩ := piece_ring I A T s f hI hA hT hf
  have hq0 : 0 < q I := Real.exp_pos _
  have hqK : closedBall 0 (q I) ⊆ hullAt I A T := by
    intro z hz
    have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
    exact ⟨closedBall_subset_ball hq1 hz, fun h => h.1.2 (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := piece_lift I _ s g hm hs hqK hg
  obtain ⟨t', ht', hray, hpre, hfin⟩ := piece_stub I A T hI hA hD hT
  obtain ⟨e, he, h', t'', ht'', h''⟩ := hray
  obtain ⟨d, htip, hread⟩ := piece_driver I A T s t' t'' g Φ e hI hA hT hs hg hΦ he ht' h' ht'' h''
  obtain ⟨F, hF, harm⟩ := piece_arms I A T s g Φ hI hsep hA hD hT hs hg hΦ e t' d he h' htip hread
  set J : AnnularCut := ⟨I.outer, stubAfter I (A.part 0 T), t', s, d, F⟩ with hJ
  obtain ⟨hfill, hcpt, hreg⟩ := piece_region I J A T hI hA hT rfl rfl
  obtain ⟨hext, hval, hpole⟩ := piece_map I J _ g hI rfl hs hqK (hull_at I A T hI hA hT).compact (hull_at I A T hI hA hT).sub hg hreg
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs]
  -- the new logarithmic point is the old one after `Φ`
  have hlog : ∀ w ∈ cStrip s, J.logPoint w = I.logPoint (Φ w) := by
    intro w hw
    have hmem : Complex.exp (w - (s : ℂ)) ∈ cAnn (Real.exp (-s)) := by
      have h1 : w.re ∈ Icc 0 s := hw
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        simp; linarith [h1.1]
      · rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp; linarith [h1.2]
    show J.map (pt (Complex.exp (w - (s : ℂ)))) = I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))
    rw [hΦ.eq w hw]
    exact hval _ hmem
  have hopen : J.openStrip ⊆ cStrip s := fun w (hw : w.re ∈ Ioo 0 s) => ⟨hw.1.le, hw.2.le⟩
  have hd : (d : ℂ) * Complex.I ∈ cStrip s := by
    show ((d : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have hsS : (s : ℂ) ∈ cStrip s := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.le]
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => hΦ.strip w hw
  have hlim : ∀ z ∈ cStrip s, Tendsto Φ (𝓝[J.openStrip] z) (𝓝 (Φ z)) := fun z hz =>
    (hΦ.cont z hz).mono hopen
  have hlimI : Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
    rw [← hΦ.out]
    exact hlim _ hsS
  have hfits : J.fits := by
    have hIf : I.fits := hI.2.2.2.2.2.2.2.2
    have hdl : ∀ w ∈ J.openStrip, J.diskLog w = I.diskLog (Φ w) := by
      intro w hw
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) = _
      rw [hlog w (hopen hw)]
      rfl
    have hev : ∀ z : ℂ, J.diskLog =ᶠ[𝓝[J.openStrip] z] (I.diskLog ∘ Φ) :=
      fun z => eventually_nhdsWithin_of_forall hdl
    refine ⟨(hIf.1.comp hlimI).congr' (hev _).symm, hpole, fun y hy => ?_⟩
    obtain ⟨y', hy', e⟩ := hΦ.edge y hy
    obtain ⟨a, ha, hta⟩ := hIf.2.2 y' hy'
    refine ⟨a, ha, ?_⟩
    have hmemS : (s : ℂ) + y * Complex.I ∈ cStrip s := by
      show ((s : ℂ) + y * Complex.I).re ∈ Icc 0 s
      simp [hs.le]
    have h1 : Tendsto Φ (𝓝[J.openStrip] ((s : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
      rw [← e]
      exact hlim _ hmemS
    exact (hta.comp h1).congr' (hev _).symm
  have hJm : J.marked := by
    have hreads : J.readsTip e := by
      refine hread.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ∈ J.openStrip) => ?_)
      show value (e.j t' (I.logPoint (Φ w))) = value (e.j t' (J.logPoint w))
      rw [hlog w (hopen hw)]
    refine ⟨hI.1, hfill, hcpt, hs, hext, ?_, hF, ⟨e, he, h', hreads⟩, hfits⟩
    show J.logPoint ((d : ℂ) * Complex.I) = (stubAfter I (A.part 0 T)).finish
    rw [hlog _ hd, htip, hfin]
  refine ⟨J, rfl, hJm, rfl, ht', hpre, rfl, Φ, hΦ.cont.mono hopen, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => ⟨hmaps hw, (hlog w (hopen hw)).symm⟩
  · show Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝 (I.modulus : ℂ))
    rw [← hΦ.out]
    exact hlim _ hsS
  · show Tendsto Φ (𝓝[J.openStrip] ((d : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish))
    rw [← htip]
    exact hlim _ hd
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.1 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.2 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]

open IGBlueprint.QGrown in
/-- `grown_at` at a time up to the end of the line. -/
theorem grown_at_end (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (A : Curve) (hA : IGBlueprint.QGrown.LineData I A)
    (hD : IGBlueprint.QGrown.Driven I A) (T : ℝ) (hT : T ∈ Ioc (0 : ℝ) 1) (hα0 : 0 < (value (A.run T)).re) (s : ℝ) (hs : 0 < s) (f : ℂ → ℂ)
    (hf : RingMap (hullAt I A T) s f) (hHT : Hull (hullAt I A T)) : ∃ J, Grown I (A.part 0 T) s J := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hH : Hull (hullAt I A T) := hHT
  obtain ⟨g, hg⟩ := IGBlueprint.QGrown.piece_ring_end I A T s f hI hA hT hH hf
  have hq0 : 0 < q I := Real.exp_pos _
  have hqK : closedBall 0 (q I) ⊆ hullAt I A T := by
    intro z hz
    have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
    exact ⟨closedBall_subset_ball hq1 hz, fun h => h.1.2 (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := piece_lift I _ s g hm hs hqK hg
  obtain ⟨t', ht', hray, hpre, hfin⟩ := IGBlueprint.QGrown.piece_stub_end I A T hI hA hD hT
  obtain ⟨e, he, h'⟩ := hray
  have hend0 : pt (e.η t') = I.map (pt (Complex.exp (value (A.run T) - I.modulus))) := by
    have h1 := congrArg Curve.finish h'
    rw [Lib.N27_1.PrefixState.finish_prefixTo he t', hfin, Lib.N31_6.finish_part] at h1
    exact h1.symm
  obtain ⟨d, htip, hread⟩ := IGBlueprint.QGrown.piece_driver_end I A T s t' (t' + 1) g Φ e hI hA hT hH hs hg hΦ he ht' h' (lt_add_one t') hα0 hend0
  obtain ⟨F, hF, harm⟩ := IGBlueprint.QGrown.piece_arms_end I A T s g Φ hI hsep hA hD hT hH hs hg hΦ e t' d he h' htip hread
  set J : AnnularCut := ⟨I.outer, stubAfter I (A.part 0 T), t', s, d, F⟩ with hJ
  obtain ⟨hfill, hcpt, hreg⟩ := IGBlueprint.QGrown.piece_region_end I J A T hI hA hD hT rfl rfl
  obtain ⟨hext, hval, hpole⟩ := piece_map I J _ g hI rfl hs hqK hH.compact hH.sub hg hreg
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs]
  -- the new logarithmic point is the old one after `Φ`
  have hlog : ∀ w ∈ cStrip s, J.logPoint w = I.logPoint (Φ w) := by
    intro w hw
    have hmem : Complex.exp (w - (s : ℂ)) ∈ cAnn (Real.exp (-s)) := by
      have h1 : w.re ∈ Icc 0 s := hw
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        simp; linarith [h1.1]
      · rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp; linarith [h1.2]
    show J.map (pt (Complex.exp (w - (s : ℂ)))) = I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))
    rw [hΦ.eq w hw]
    exact hval _ hmem
  have hopen : J.openStrip ⊆ cStrip s := fun w (hw : w.re ∈ Ioo 0 s) => ⟨hw.1.le, hw.2.le⟩
  have hd : (d : ℂ) * Complex.I ∈ cStrip s := by
    show ((d : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have hsS : (s : ℂ) ∈ cStrip s := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.le]
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => hΦ.strip w hw
  have hlim : ∀ z ∈ cStrip s, Tendsto Φ (𝓝[J.openStrip] z) (𝓝 (Φ z)) := fun z hz =>
    (hΦ.cont z hz).mono hopen
  have hlimI : Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
    rw [← hΦ.out]
    exact hlim _ hsS
  have hfits : J.fits := by
    have hIf : I.fits := hI.2.2.2.2.2.2.2.2
    have hdl : ∀ w ∈ J.openStrip, J.diskLog w = I.diskLog (Φ w) := by
      intro w hw
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) = _
      rw [hlog w (hopen hw)]
      rfl
    have hev : ∀ z : ℂ, J.diskLog =ᶠ[𝓝[J.openStrip] z] (I.diskLog ∘ Φ) :=
      fun z => eventually_nhdsWithin_of_forall hdl
    refine ⟨(hIf.1.comp hlimI).congr' (hev _).symm, hpole, fun y hy => ?_⟩
    obtain ⟨y', hy', e⟩ := hΦ.edge y hy
    obtain ⟨a, ha, hta⟩ := hIf.2.2 y' hy'
    refine ⟨a, ha, ?_⟩
    have hmemS : (s : ℂ) + y * Complex.I ∈ cStrip s := by
      show ((s : ℂ) + y * Complex.I).re ∈ Icc 0 s
      simp [hs.le]
    have h1 : Tendsto Φ (𝓝[J.openStrip] ((s : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
      rw [← e]
      exact hlim _ hmemS
    exact (hta.comp h1).congr' (hev _).symm
  have hJm : J.marked := by
    have hreads : J.readsTip e := by
      refine hread.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ∈ J.openStrip) => ?_)
      show value (e.j t' (I.logPoint (Φ w))) = value (e.j t' (J.logPoint w))
      rw [hlog w (hopen hw)]
    refine ⟨hI.1, hfill, hcpt, hs, hext, ?_, hF, ⟨e, he, h', hreads⟩, hfits⟩
    show J.logPoint ((d : ℂ) * Complex.I) = (stubAfter I (A.part 0 T)).finish
    rw [hlog _ hd, htip, hfin]
  refine ⟨J, rfl, hJm, rfl, ht', hpre, rfl, Φ, hΦ.cont.mono hopen, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => ⟨hmaps hw, (hlog w (hopen hw)).symm⟩
  · show Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝 (I.modulus : ℂ))
    rw [← hΦ.out]
    exact hlim _ hsS
  · show Tendsto Φ (𝓝[J.openStrip] ((d : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish))
    rw [← htip]
    exact hlim _ hd
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.1 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.2 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]

theorem modulusAlongWhole (I : AnnularCut) (hI : I.marked) (hsep : I.separated) : ModulusAlongWhole I := by
  intro A hA hD
  have hm : 0 < I.modulus := hI.2.2.2.1
  set q : ℝ := IGBlueprint.QGrown.q I with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, IGBlueprint.QGrown.q, Real.exp_lt_one_iff]; linarith
  set L : ℝ → ℂ := IGBlueprint.QGrown.lineProj I A with hL
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖L t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [hL, IGBlueprint.QGrown.lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn L (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (IGBlueprint.QGrown.continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : L 0 ∈ closedBall (0 : ℂ) q := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q
    simp [hq, IGBlueprint.QGrown.q]
  set K0 : Set ℂ := closedBall 0 q with hK0
  set K : ℝ → Set ℂ := fun t => IGBlueprint.QGrown.hullAt I A t with hKdef
  have hK0c : IsConnected K0 := (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : K0.Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q : ℂ), ?_, ?_⟩
    · rw [hK0, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  -- the line at double speed, so that the hull facts also hold at the end of the line
  set γ : ℝ → ℂ := fun u => L (min (2 * u) 1) with hγ
  set K' : ℝ → Set ℂ := fun u => IGBlueprint.Lib.RingGrowth.fill (ball 0 1) (K0 ∪ γ '' Icc 0 u) with hK'
  have hpar : ∀ u ∈ Ico (0 : ℝ) 1, min (2 * u) 1 ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨le_min (by linarith [hu.1]) zero_le_one, min_le_right _ _⟩
  have hγc : ContinuousOn γ (Ico 0 1) :=
    hcont.comp (Continuous.continuousOn (by fun_prop)) hpar
  have hγm : MapsTo γ (Ico 0 1) (ball 0 1) := fun u hu => hball _ (hpar u hu)
  have hγ0 : γ 0 ∈ K0 := by
    have : γ 0 = L 0 := by simp [hγ]
    rw [this]
    exact h0
  obtain ⟨hHull, hmono, hpocket, hright⟩ := goalFill K0 γ K' (isCompact_closedBall _ _) hK0c hK0n
    (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le) hγc hγm hγ0 (fun t => rfl)
  have hKK : ∀ t ∈ Icc (0 : ℝ) 1, K' (t / 2) = K t := by
    intro t ht
    have : γ '' Icc 0 (t / 2) = L '' Icc 0 t := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨2 * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        show L (2 * u) = L (min (2 * u) 1)
        rw [min_eq_left (by linarith [hu.2, ht.2])]
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v / 2, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
        show L (min (2 * (v / 2)) 1) = L v
        rw [mul_div_cancel₀ v two_ne_zero, min_eq_left (hv.2.trans ht.2)]
    show IGBlueprint.Lib.RingGrowth.fill (ball 0 1) (K0 ∪ γ '' Icc 0 (t / 2))
      = IGBlueprint.Lib.RingGrowth.fill (ball 0 1) (K0 ∪ L '' Icc 0 t)
    rw [this]
  have half : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hH : ∀ t ∈ Icc (0 : ℝ) 1, Hull (K t) := fun t ht => by
    rw [← hKK t ht]
    exact (hHull _ (half t ht)).1
  have hKm : MonotoneOn K (Icc 0 1) := fun a ha b hb hab => by
    rw [← hKK a ha, ← hKK b hb]
    exact hmono (half a ha) (half b hb) (by linarith)
  have hex : ∀ t, ∃ m f, t ∈ Icc (0 : ℝ) 1 → RingMap (K t) m f := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨m, f, h⟩ := goalMap (K t) (hH t ht)
      exact ⟨m, f, fun _ => h⟩
    · exact ⟨0, id, fun h => absurd h ht⟩
  choose m f hmf using hex
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hanti : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → m b ≤ m a := fun a ha b hb hab =>
    modulus_le (hH a ha) (hmf a ha) (hmf b hb) (hKm ha hb hab)
  have hm0 : m 0 = I.modulus := by
    have hK00 : K 0 = K0 := by
      have : K0 ∪ L '' Icc (0 : ℝ) 0 = K0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem h0]
      show IGBlueprint.Lib.RingGrowth.fill (ball 0 1) (K0 ∪ L '' Icc 0 0) = K0
      rw [this]
      exact IGBlueprint.QGrown.fill_disc hq0 hq1
    have h1 : RingMap (K 0) (m 0) (f 0) := hmf 0 h00
    have h2 : RingMap (K 0) I.modulus id := by rw [hK00]; exact IGBlueprint.QGrown.ringMap_id hm
    exact le_antisymm (modulus_le (hH 0 h00) h2 h1 Subset.rfl) (modulus_le (hH 0 h00) h1 h2 Subset.rfl)
  have hmc : ContinuousOn m (Icc 0 1) := by
    intro t ht
    have hleft : ContinuousWithinAt m (Icc 0 1 ∩ Iio t) t := by
      rcases ht.1.lt_or_eq with h | h
      · have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
        have hpk : ∀ V : Set ℂ, IsOpen V → IsPreconnected V → V ⊆ ball 0 1 → (V \ K t).Nonempty →
            (∀ s ∈ Ico 0 t, Disjoint V (K s)) → Disjoint V (K t) := by
          intro V hV hVc hVs hne hd
          rw [← hKK t ht] at hne ⊢
          refine hpocket (t / 2) ⟨by linarith, by linarith [ht.2]⟩ V hV hVc hVs hne fun s hs => ?_
          have h2s : 2 * s ∈ Ico 0 t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have e := hKK (2 * s) ⟨h2s.1, h2s.2.le.trans ht.2⟩
          rw [mul_div_cancel_left₀ s two_ne_zero] at e
          rw [e]
          exact hd _ h2s
        have := goalLeft K 0 t h (fun u hu => hH u (hsub hu)) (hKm.mono hsub) hpk
          m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) 1 ∩ Iio t = ∅ := by
          rw [← h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.1) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hr : ContinuousWithinAt m (Icc 0 1 ∩ Ioi t) t := by
      rcases ht.2.lt_or_eq with h | h
      · have hsub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1
        have hrt : ∀ C : Set ℂ, IsCompact C → C ⊆ ball 0 1 \ K t → ∀ᶠ s in 𝓝[>] t, Disjoint C (K s) := by
          intro C hC hCs
          rw [← hKK t ht] at hCs
          have h1 := hright (t / 2) ⟨by linarith [ht.1], by linarith⟩ C hC hCs
          have htd : Tendsto (fun s : ℝ => s / 2) (𝓝[>] t) (𝓝[>] (t / 2)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s (hs : t < s) => ?_⟩
            · exact ((continuous_id.div_const (2 : ℝ)).tendsto t).mono_left nhdsWithin_le_nhds
            · show t / 2 < s / 2
              linarith
          have hlt : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t 1 := Ioo_mem_nhdsGT h
          filter_upwards [htd.eventually h1, hlt] with s hs hs1
          rwa [hKK s ⟨ht.1.trans hs1.1.le, hs1.2.le⟩] at hs
        have := goalRight K t 1 h (fun u hu => hH u (hsub hu)) (hKm.mono hsub) hrt m f
          (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) 1 ∩ Ioi t = ∅ := by
          rw [h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.2) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hself : ContinuousWithinAt m {t} t := continuousWithinAt_singleton
    refine ((hleft.union hr).union hself).mono fun u hu => ?_
    rcases lt_trichotomy u t with h | h | h
    · exact Or.inl (Or.inl ⟨hu, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hu, h⟩)
  have hI01 : ∀ v ∈ Ioo (0 : ℝ) 1, v ∈ Icc (0 : ℝ) 1 := fun v hv => Ioo_subset_Icc_self hv
  have hgrown : ∀ v ∈ Ioo (0 : ℝ) 1, ∃ J, Grown I (A.part 0 v) (m v) J := fun v hv =>
    grown_at I hI hsep A hA hD v hv (m v) (hmf v (hI01 v hv)).pos (f v) (hmf v (hI01 v hv))
  have hgrown1 : ∀ v ∈ Ioc (0 : ℝ) 1, ∃ J, Grown I (A.part 0 v) (m v) J := by
    intro v hv
    rcases hv.2.lt_or_eq with h | h
    · exact hgrown v ⟨hv.1, h⟩
    · subst h
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hα0 : 0 < (value (A.run 1)).re := by
        obtain ⟨w, hw, ew⟩ := hA.2.2.1
        have : value (A.run 1) = w := by
          show value A.finish = w
          rw [← ew]; rfl
        rw [this]; exact hw.1
      exact grown_at_end I hI hsep A hA hD 1 hv hα0 (m 1) (hmf 1 h1).pos (f 1) (hmf 1 h1) (hH 1 h1)
  have hfall : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u < v → m v < m u := by
    intro u hu v hv huv
    obtain ⟨J, hJ⟩ := hgrown u hu
    obtain ⟨J', hJ'⟩ := hgrown v hv
    have := IGBlueprint.QGrow.modulus_falls I J J' A u v hI hA hD hu.1 huv hv.2 hJ.2.1 hJ'.2.1
      hJ.1 hJ'.1 hJ.2.2.2.2.2.1 hJ'.2.2.2.2.2.1
    rwa [hJ.2.2.1, hJ'.2.2.1] at this
  refine ⟨m, hmc, ?_, hm0, fun v hv s => ?_⟩
  · intro a ha b hb hab
    have hu : (2 * a + b) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    have hv : (a + 2 * b) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    calc m b ≤ m ((a + 2 * b) / 3) := hanti _ (hI01 _ hv) b hb (by linarith)
      _ < m ((2 * a + b) / 3) := hfall _ hu _ hv (by linarith)
      _ ≤ m a := hanti a ha _ (hI01 _ hu) (by linarith)
  · constructor
    · rintro ⟨J, hJ⟩
      obtain ⟨J', hJ'⟩ := hgrown1 v hv
      have := IGBlueprint.Root79Transport.same_modulus hJ'.2.1 hJ.2.1 (hJ'.1.trans hJ.1.symm)
        (hJ'.2.2.2.2.2.1.trans hJ.2.2.2.2.2.1.symm)
      rwa [hJ'.2.2.1, hJ.2.2.1] at this
    · rintro rfl
      exact hgrown1 v hv

end IGBlueprint.CutRoute

end

end

end Part_CutStopModulus

end
