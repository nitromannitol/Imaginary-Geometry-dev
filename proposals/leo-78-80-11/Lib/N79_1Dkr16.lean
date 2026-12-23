import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfGrn
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N81_2FinGmkB
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr12
import IGBlueprint.Lib.N79_1Dkr15

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 16550 to 17189. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. One change: the call of `piece_region` without `hD`. -/

/-! ### from Line1.lean -/
section

section Part_CutStopModulus
set_option autoImplicit false

namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines
open Set

/-- PART 3 of the root. -/
theorem modulusAlong (I : AnnularCut) (hI : I.marked) (hsep : I.separated) : ModulusAlong I := by
  intro A hA hD
  obtain ⟨m, hc, ha, h0, h⟩ := modulusAlongWhole I hI hsep A hA hD
  exact ⟨m, hc, ha, h0, fun v hv s _ => h v (Ioo_subset_Ioc_self hv) s⟩

/-- `cutStop_of_ref` with PART 3 supplied. -/
theorem cutStop_of_ref_reach (p : PairParameters) (hp : p.good) (hO : RefOrdered p) (hL : RefLineS p)
    (hR : ∀ I : AnnularCut, I.marked → I.separated → ReachAll I) (hA : GrowthAnalytic) : CutStop p :=
  cutStop_of_ref p hp hO hL (fun I hI hs => modulusAlong I hI hs) hR hA

end IGBlueprint.CutRoute

end Part_CutStopModulus

section Part_CutStopReach
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### A cut is a standard Borel space -/
namespace IGBlueprint.CutRoute
open IGBlueprint

instance : StandardBorelSpace OuterObservation := outer_standard

end IGBlueprint.CutRoute

/-! ### The grown cut (PART 4) -/
section ReachProof

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.QGrown
open IGBlueprint

lemma modulus_reach (I : AnnularCut) (hm : 0 < I.modulus) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus) :
    ∃ x < I.modulus, ∀ A : Curve, LineData I A → Driven I A → (∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) →
      ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, RingMap (hullAt I A T) s f := by
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  -- a radius beyond which the modulus is below `s`
  set δ : ℝ := min (1 / 4) (Real.exp (-(2 * π ^ 2 / s) - 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  set x : ℝ := I.modulus + Real.log (1 - δ / 2) with hx
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hx0 : x < I.modulus := by
    have : Real.log (1 - δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
    rw [hx]; linarith
  refine ⟨x, hx0, fun A hA hD hreach => ?_⟩
  obtain ⟨t₀, ht₀, hxt⟩ := hreach
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  -- the time near the end
  have hend : ∃ t₁ ∈ Ioo (0 : ℝ) 1, 1 - δ < ‖lineProj I A t₁‖ := by
    have h1 : 1 - δ < ‖lineProj I A t₀‖ := by
      rw [hnorm]
      have : Real.log (1 - δ / 2) ≤ (value (A.run t₀)).re - I.modulus := by rw [hx] at hxt; linarith
      have := Real.exp_le_exp.2 this
      rw [Real.exp_log (by linarith)] at this
      linarith
    have hc : ContinuousOn (fun t => ‖lineProj I A t‖) (Icc 0 1) := hcont.norm
    have hmem : t₀ ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht₀
    have hne : (𝓝[Ioo (0 : ℝ) 1] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have htd : Tendsto (fun t => ‖lineProj I A t‖) (𝓝[Ioo (0 : ℝ) 1] t₀) (𝓝 ‖lineProj I A t₀‖) :=
      (hc t₀ ht₀).mono Ioo_subset_Icc_self
    obtain ⟨t₁, h2, h3⟩ := ((htd.eventually_const_lt h1).and self_mem_nhdsWithin).exists
    exact ⟨t₁, h3, h2⟩
  obtain ⟨t₁, ht₁, hbig⟩ := hend
  -- the hulls
  set K0 : Set ℂ := closedBall 0 (q I) with hK0
  set K : ℝ → Set ℂ := fun t => hullAt I A t with hKdef
  have hK0c : IsConnected K0 := (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : K0.Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [hK0, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, hmono, hpocket, hright⟩ := goalFill K0 (lineProj I A) K (isCompact_closedBall _ _) hK0c hK0n
    (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le) (hcont.mono Ico_subset_Icc_self)
    (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  have hsubI : Icc (0 : ℝ) t₁ ⊆ Ico 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hex : ∀ t, ∃ m f, t ∈ Icc (0 : ℝ) t₁ → RingMap (K t) m f := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) t₁
    · obtain ⟨m, f, h⟩ := goalMap (K t) (hHull t (hsubI ht)).1
      exact ⟨m, f, fun _ => h⟩
    · exact ⟨0, id, fun h => absurd h ht⟩
  choose m f hmf using hex
  have hm0 : m 0 = I.modulus := by
    have hK00 : K 0 = K0 := by
      have : K0 ∪ lineProj I A '' Icc (0 : ℝ) 0 = K0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem h0]
      show Lib.RingGrowth.fill (ball 0 1) (K0 ∪ lineProj I A '' Icc 0 0) = K0
      rw [this]
      exact fill_disc hq0 hq1
    have h1 : RingMap (K 0) (m 0) (f 0) := hmf 0 ⟨le_rfl, ht₁.1.le⟩
    have h2 : RingMap (K 0) I.modulus id := by rw [hK00]; exact ringMap_id hm
    have hH : Hull (K 0) := (hHull 0 ⟨le_rfl, zero_lt_one⟩).1
    exact le_antisymm (modulus_le hH h2 h1 Subset.rfl) (modulus_le hH h1 h2 Subset.rfl)
  have hm1 : m t₁ < s := by
    have hmem : lineProj I A t₁ ∈ K t₁ := (hHull t₁ ⟨ht₁.1.le, ht₁.2⟩).2
    have h1 : RingMap (K t₁) (m t₁) (f t₁) := hmf t₁ ⟨ht₁.1.le, le_rfl⟩
    have hlt1 : ‖lineProj I A t₁‖ < 1 := mem_ball_zero_iff.1 (hball t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
    have h2 := goalLength (K t₁) (m t₁) (f t₁) (hHull t₁ ⟨ht₁.1.le, ht₁.2⟩).1 h1 _ hmem (by linarith)
    have h3 : 2 * π ^ 2 / s < Real.log (1 / (2 * (1 - ‖lineProj I A t₁‖))) := by
      have h4 : 2 * (1 - ‖lineProj I A t₁‖) < Real.exp (-(2 * π ^ 2 / s)) := by
        have h5 : δ ≤ Real.exp (-(2 * π ^ 2 / s) - 1) / 2 := min_le_right _ _
        have h6 : Real.exp (-(2 * π ^ 2 / s) - 1) < Real.exp (-(2 * π ^ 2 / s)) := Real.exp_lt_exp.2 (by linarith)
        linarith
      have h7 : 0 < 2 * (1 - ‖lineProj I A t₁‖) := by linarith
      have h8 := Real.log_lt_log h7 h4
      rw [Real.log_exp] at h8
      rw [one_div, Real.log_inv]
      linarith
    have h9 : 0 < 2 * π ^ 2 / s := div_pos (by positivity) hs.1
    by_contra hcon
    have h10 : s * (2 * π ^ 2 / s) < m t₁ * Real.log (1 / (2 * (1 - ‖lineProj I A t₁‖))) :=
      mul_lt_mul' (not_lt.1 hcon) h3 h9.le h1.pos
    rw [mul_div_cancel₀ _ hs.1.ne'] at h10
    linarith
  have hmc : ContinuousOn m (Icc 0 t₁) := by
    intro t ht
    have hleft : ContinuousWithinAt m (Icc 0 t₁ ∩ Iio t) t := by
      rcases ht.1.lt_or_eq with h | h
      · have hsub : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht.2
        have := goalLeft K 0 t h (fun u hu => (hHull u (hsubI (hsub hu))).1)
          (hmono.mono (hsub.trans hsubI))
          (fun V hV hVc hVs hne hd => hpocket t ⟨h, ht.2.trans_lt ht₁.2⟩ V hV hVc hVs hne hd)
          m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) t₁ ∩ Iio t = ∅ := by
          rw [← h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.1) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hr : ContinuousWithinAt m (Icc 0 t₁ ∩ Ioi t) t := by
      rcases ht.2.lt_or_eq with h | h
      · have hsub : Icc t t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left ht.1
        have := goalRight K t t₁ h (fun u hu => (hHull u (hsubI (hsub hu))).1)
          (hmono.mono (hsub.trans hsubI)) (hright t (hsubI ht)) m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) t₁ ∩ Ioi t = ∅ := by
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
  have hiv : s ∈ Ioo (m t₁) (m 0) := ⟨hm1, by rw [hm0]; exact hs.2⟩
  obtain ⟨T, hT, hTs⟩ := intermediate_value_Ioo' ht₁.1.le hmc hiv
  refine ⟨T, ⟨hT.1, hT.2.trans ht₁.2⟩, f T, ?_⟩
  have := hmf T ⟨hT.1.le, hT.2.le⟩
  rwa [hTs] at this

/-! ### one line -/
theorem reach_grown (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus) :
    ∃ x ∈ Ioo 0 I.modulus, ∀ A : Curve, LineData I A → Driven I A →
      (∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) → ∃ T ∈ Ioo (0 : ℝ) 1, ∃ J : AnnularCut,
        J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧ I.stub.StrictPrefix J.stub ∧
          J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) ∧ I.grownAlong (A.part 0 T) J := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨x0, hx0, H⟩ := modulus_reach I hm s hs
  refine ⟨max x0 (I.modulus / 2), ⟨lt_of_lt_of_le (half_pos hm) (le_max_right _ _),
    max_lt hx0 (half_lt_self hm)⟩, fun A hA hD hreach => ?_⟩
  obtain ⟨t, ht, hxt⟩ := hreach
  obtain ⟨T, hT, f, hf⟩ := H A hA hD ⟨t, ht, (le_max_left _ _).trans hxt⟩
  obtain ⟨g, hg⟩ := piece_ring I A T s f hI hA hT hf
  have hq0 : 0 < q I := Real.exp_pos _
  have hqK : closedBall 0 (q I) ⊆ hullAt I A T := by
    intro z hz
    have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
    exact ⟨closedBall_subset_ball hq1 hz, fun h => h.1.2 (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := piece_lift I _ s g hm hs.1 hqK hg
  obtain ⟨t', ht', hray, hpre, hfin⟩ := piece_stub I A T hI hA hD hT
  obtain ⟨e, he, h', t'', ht'', h''⟩ := hray
  obtain ⟨d, htip, hread⟩ := piece_driver I A T s t' t'' g Φ e hI hA hT hs.1 hg hΦ he ht' h' ht'' h''
  obtain ⟨F, hF, harm⟩ := piece_arms I A T s g Φ hI hsep hA hD hT hs.1 hg hΦ e t' d he h' htip hread
  set J : AnnularCut := ⟨I.outer, stubAfter I (A.part 0 T), t', s, d, F⟩ with hJ
  obtain ⟨hfill, hcpt, hreg⟩ := piece_region I J A T hI hA hT rfl rfl
  obtain ⟨hext, hval, hpole⟩ := piece_map I J _ g hI rfl hs.1 hqK (hull_at I A T hI hA hT).compact (hull_at I A T hI hA hT).sub hg hreg
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs.1]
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
    simp [hs.1.le]
  have hsS : (s : ℂ) ∈ cStrip s := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.1.le]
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
      simp [hs.1.le]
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
    refine ⟨hI.1, hfill, hcpt, hs.1, hext, ?_, hF, ⟨e, he, h', hreads⟩, hfits⟩
    show J.logPoint ((d : ℂ) * Complex.I) = (stubAfter I (A.part 0 T)).finish
    rw [hlog _ hd, htip, hfin]
  refine ⟨T, hT, J, rfl, hJm, rfl, ht', hpre, rfl, Φ, hΦ.cont.mono hopen, ?_, ?_, ?_, ?_, ?_⟩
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
    simp [hs.1.le]
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.2 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]

end IGBlueprint.QGrown

end

end ReachProof

namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines

/-- PART 4 -/
theorem reachAll_marked (I : AnnularCut) (hI : I.marked) (hsep : I.separated) : ReachAll I := by
  intro s hs
  obtain ⟨x, hx, H⟩ := IGBlueprint.QGrown.reach_grown I hI hsep s hs
  refine ⟨x, hx, fun A hA hD hreach => ?_⟩
  obtain ⟨T, hT, J, hJ⟩ := H A hA hD hreach
  exact ⟨T, hT, J, hJ⟩

end IGBlueprint.CutRoute

end

end Part_CutStopReach

section Part_CutStub

section
attribute [-instance] IGBlueprint.curveTopology
open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

/-! # Node 79.1: the reference line

The line of the radial reference of a cut: the radial tip, lifted and read back in the strip of the cut by the
inverse of the exterior chart, up to its first visit of the level `x`. It is a simple curve from the driver's point,
it depends measurably on the radial path, and joined after the stub it is a piece of the reference ray. The chart,
the ray `a` of the stub and the glued rays `b r` enter as hypotheses. -/
namespace IGBlueprint.Lib.N79_1RefCurve79
open IGBlueprint
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
local notation "I₁" => unitInterval

/-- The curve of the path `F` mapped by `f` is the curve of `f ∘ F`, and its run is a reparametrization. -/
theorem map_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I₁) {f : Sph → Sph} {K : Set Sph} (hf : ContinuousOn f K)
    (hFK : MapsTo F I₁ K) :
    ∃ φ : ℝ → ℝ, MapsTo φ I₁ I₁ ∧ ContinuousOn φ I₁ ∧ MonotoneOn φ I₁ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ s ∈ I₁, ((Curve.ofFun F).map f).run (φ s) = f (F s) := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := N11_1FinFin.clock_exists hF
  have hrun : ContinuousOn (Curve.ofFun F).run I₁ := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : Set.domRestrict I₁ (Curve.ofFun F).run = (Curve.ofFun F).rep := by
      funext u
      exact dif_pos u.2
    rw [e]
    exact (Curve.ofFun F).rep.continuous
  have hrunK : MapsTo (Curve.ofFun F).run I₁ K := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := h5 t ht
    rw [h6 s hs]
    exact hFK hs
  have hfr : ContinuousOn (f ∘ (Curve.ofFun F).run) I₁ := hf.comp hrun hrunK
  have e : (Curve.ofFun F).map f = Curve.ofFun (f ∘ F) := by
    change Curve.ofFun (f ∘ (Curve.ofFun F).run) = _
    rw [← N5_2.ofFun_comp hfr h3 h2 h1 h4 h4']
    exact N5_2.ofFun_congr fun s hs => congrArg f (h6 s hs)
  obtain ⟨ψ, g1, g2, g3, g4, g4', -, g6⟩ :=
    N11_1FinFin.clock_exists (hf.comp hF hFK : ContinuousOn (f ∘ F) I₁)
  exact ⟨ψ, g3, g2, g1, g4, g4', fun s hs => by rw [e]; exact g6 s hs⟩

/-- The path of a prefix of a generated ray is continuous. -/
theorem prefix_cont {a : PlaneRay} (ha : a.generated) (T : ℝ) :
    ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (a.η (T + Real.log t))) I₁ := by
  set g : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (a.η (T + Real.log t)) with hg
  have he : ∀ t : ℝ, 0 < t → pt (a.η (T + Real.log t)) = g t := fun t ht => (if_neg (not_le.2 ht)).symm
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h0
  · refine ContinuousWithinAt.mono (continuousWithinAt_Ioi_iff_Ici.1 ?_) Icc_subset_Ici_self
    have h1 : Tendsto (fun s => T + Real.log s) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero
    have h2 : Tendsto (fun s => pt (a.η (T + Real.log s))) (𝓝[>] 0) (𝓝 (pt 0)) :=
      (OnePoint.continuous_coe.tendsto _).comp ((ha T).1.comp h1)
    have e : g 0 = pt 0 := if_pos le_rfl
    change Tendsto g (𝓝[>] 0) (𝓝 (g 0))
    rw [e]
    exact h2.congr' (eventually_nhdsWithin_of_forall he)
  · have hm : MapsTo (fun s => T + Real.log s) (I₁ ∩ Ioi 0) (Iic T) := fun s hs => by
      have := Real.log_nonpos hs.1.1 hs.1.2
      show T + Real.log s ≤ T
      linarith
    have h1 : ContinuousOn (fun s => pt (a.η (T + Real.log s))) (I₁ ∩ Ioi 0) :=
      OnePoint.continuous_coe.comp_continuousOn ((ha T).2.2.1.comp
        (continuousOn_const.add (Real.continuousOn_log.mono fun s hs => ne_of_gt hs.2)) hm)
    have h2 : ContinuousWithinAt g (I₁ ∩ Ioi 0) t :=
      (h1.congr fun s hs => (he s hs.2).symm) t ⟨ht, h0⟩
    exact (continuousWithinAt_inter (Ioi_mem_nhds h0)).1 h2

end IGBlueprint.Lib.N79_1RefCurve79

end

end Part_CutStub

end
