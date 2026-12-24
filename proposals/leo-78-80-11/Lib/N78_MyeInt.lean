import IGBlueprint.Lib.N78_MyeSel
import IGBlueprint.Lib.N78_MyeUni
import IGBlueprint.Lib.N78_MhsAsm

/-!
# Node 78.1, the means: the held means of a success are locally integrable

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansFlow.lean`), text and names unchanged, in the name space of this prefix. (l. 1415 to 1864). Changes: the open leaves are read from
`Leaves`; `obs_good` in place of `goodOn_of_trueData`; `Meets`, `misses_at'`, `no_lift` are those of `N78_MhsAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

variable (H : Leaves) (p : PairParameters) (P : Measure DirectedPair)

include H in
/-- The moving law for a true decoration with a measurable field. -/
theorem moving_of_true (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ) (J : Measure DirectedPair)
    (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∃ ρ κ, MovingLaw p (S.R δ u D) j ρ κ := by
  obtain ⟨ρ0, κ, hρ, hκ, hκm, hlaw, hflow⟩ := H.cross p P hp hP u hu δ hm hf ht J hJ e S D hae j
  obtain ⟨h, hh, hha, hfree⟩ := H.free p P hp hP u hu δ hm hf ht J hJ e S D hae j
  have : IsFiniteMeasure (S.R δ u D) := by unfold Source.R; infer_instance
  obtain ⟨ρ, h'⟩ := movingLaw_of_cross p (S.R δ u D) j ρ0 κ hκ hκm hlaw hflow h hh hha hfree
  exact ⟨ρ, κ, h'⟩

include H in
/-- The success laws of a true decoration have moving laws. The field of the decoration does not enter a moving law, so
it can be taken to be zero. -/
theorem moving_exists (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∃ ρ κ, MovingLaw p (S.R δ u D) j ρ κ := by
  classical
  set δ0 : Decor := ⟨δ.dec, fun _ => 0⟩ with hδ0
  set g : OuterTrial → OuterTrial := fun x => if x.test = true then withField 0 x else x with hg
  have hgm : Measurable g :=
    Measurable.ite measurableSet_trial_test (measurable_withField measurable_const measurable_id) measurable_id
  have htr : S.trial δ0 u D = g ∘ S.trial δ u D := by
    funext ω
    change trialMap e δ0 u D (S.X ω) (S.Γ ω) (S.U ω) = g (trialMap e δ u D (S.X ω) (S.Γ ω) (S.U ω))
    unfold trialMap
    by_cases h : Succeeds e δ u D (S.X ω) (S.Γ ω)
    · have h0 : Succeeds e δ0 u D (S.X ω) (S.Γ ω) := h
      rw [dif_pos h, dif_pos h0]
      rfl
    · have h0 : ¬ Succeeds e δ0 u D (S.X ω) (S.Γ ω) := h
      rw [dif_neg h, dif_neg h0]
      rfl
  have hae0 : AEMeasurable (S.trial δ0 u D) S.μ := htr ▸ hgm.comp_aemeasurable hae
  obtain ⟨ρ, κ, hρ, hκ, hκm, hlaw, hflow⟩ :=
    moving_of_true H p P hp hP u hu δ0 hm measurable_const ht J hJ e S D hae0 j
  refine ⟨ρ, κ, hρ, hκ, hκm, fun A B hA hB => ?_, hflow⟩
  rw [← hlaw A B hA hB]
  have hR : S.R δ0 u D = (S.R δ u D).map g := by
    unfold Source.R
    rw [htr, AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hae]
  have hE : MeasurableSet {x : OuterTrial | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} :=
    (((measurable_seenOf j) hA).inter (((measurable_pr (!j)).comp measurable_trial_crossing) hB)).inter
      measurableSet_trial_test
  rw [hR, Measure.map_apply hgm hE]
  congr 1
  ext x
  by_cases h : x.test = true
  · have e1 : g x = withField 0 x := if_pos h
    rw [mem_preimage, e1]
    rfl
  · have e1 : g x = x := if_neg h
    rw [mem_preimage, e1]
/-- A property of the two crossings which the moving law gives almost surely holds on success. -/
theorem ae_of_moving (R : Measure OuterTrial) [IsFiniteMeasure R] (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p R j ρ κ)
    (N : Set ((AnnularCut × Curve) × Curve)) (hN : MeasurableSet N)
    (h : ∀ᵐ z ∂ρ, ∀ᵐ B ∂(κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!j)), ((z.1, z.2.2), B) ∉ N) :
    ∀ᵐ x ∂onSuccess R, ((x.data, pr x.crossing j), pr x.crossing (!j)) ∉ N := by
  have := hML.1
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hk := hML.2.2.1
  set k := hk.mk _ with hkdef
  have hkm : Measurable fun z : Seen => k (z.1, z.2.2) := hk.measurable_mk.comp hproj
  let K : Kernel Seen Curve :=
    ⟨fun z => if k (z.1, z.2.2) univ ≤ 1 then k (z.1, z.2.2) else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hkm) measurable_const)
        hkm measurable_const⟩
  have : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, fun z => by
    change (if k (z.1, z.2.2) univ ≤ 1 then k (z.1, z.2.2) else 0) univ ≤ 1
    split_ifs with h1
    · exact h1
    · simp⟩⟩
  have hKe : ∀ᵐ z ∂ρ, K z = (κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!j)) := by
    filter_upwards [ae_of_ae_map hproj.aemeasurable hk.ae_eq_mk] with z hz
    change (if k (z.1, z.2.2) univ ≤ 1 then k (z.1, z.2.2) else 0) = _
    have := hML.2.1 (z.1, z.2.2)
    have hz' : (κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!j)) = k (z.1, z.2.2) := hz
    rw [← hz', if_pos]
    exact (Measure.restrict_apply_le _ _).trans prob_le_one
  have hmap : Measurable fun x : OuterTrial => (seenOf j x, pr x.crossing (!j)) :=
    (measurable_seenOf j).prodMk ((measurable_pr (!j)).comp measurable_trial_crossing)
  have hμ : (onSuccess R).map (fun x => (seenOf j x, pr x.crossing (!j))) = ρ ⊗ₘ K := by
    have : IsFiniteMeasure (onSuccess R) := by unfold onSuccess; infer_instance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hmap (hA.prod hB), Measure.compProd_apply_prod hA hB, onSuccess,
      Measure.restrict_apply (hmap (hA.prod hB))]
    refine (hML.2.2.2.1 A B hA hB).trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae hKe] with z hz
    rw [hz, Measure.restrict_apply hB]
  have hm' : Measurable fun q : Seen × Curve => ((q.1.1, q.1.2.2), q.2) :=
    (hproj.comp measurable_fst).prodMk measurable_snd
  have h' : ∀ᵐ q ∂ρ ⊗ₘ K, ((q.1.1, q.1.2.2), q.2) ∉ N := by
    refine (Measure.ae_compProd_iff (hm' hN.compl)).2 ?_
    filter_upwards [h, hKe] with z h1 h2
    rw [h2]
    exact h1
  rw [← hμ] at h'
  exact ae_of_ae_map hmap.aemeasurable h'


include H in
/-- The held means of a success are locally integrable. -/
theorem held_locallyIntegrable (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j)) := by
  have hfin : IsFiniteMeasure (S.R δ u D) := by
    unfold Source.R
    infer_instance
  have := cut_standardQ
  choose ρ κ hML using fun i => moving_exists H p P hp hP u hu δ hm ht J hJ e S D hae i
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hsel : ∀ i : Bool, ∃ s : AnnularCut × Curve → ℂ, Measurable s ∧
      ∃ b : Set (AnnularCut × Curve), MeasurableSet b ∧
        ∀ᵐ w ∂(ρ i).map (fun z => (z.1, z.2.2)), w.1.marked → HeldPath w.1 w.2 (!i) →
          (w ∈ b ↔ ¬ LocallyIntegrable (heldValue p w.1 w.2 (!i))) ∧
            ((∃ η > 0, ∀ z ∈ badStrip w.1 (heldValue p w.1 w.2 (!i)), z.re ≤ w.1.modulus - η) →
              s w = lowest (badStrip w.1 (heldValue p w.1 w.2 (!i)))) := by
    intro i
    have := (hML i).1
    exact bad_measurable p hp (!i) _
  choose s hs b hb hsb using hsel
  have htup : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
    comap_measurable _
  have hmod : Measurable fun I : AnnularCut => I.modulus := htup.snd.snd.snd.fst
  set c : Bool → Set (AnnularCut × Curve) := fun i =>
    {w | (s i w).re ∈ Ico 0 w.1.modulus ∧ ∀ (n : ℤ) (e : Bool), pt (deck n (s i w)) ≠ w.1.start e} with hc
  have hdeck : ∀ (i : Bool) (n : ℤ), Measurable fun w => deck n (s i w) := fun i n =>
    (hs i).add_const _
  have hcm : ∀ i, MeasurableSet (c i) := by
    intro i
    have hre : Measurable fun w => (s i w).re := Complex.measurable_re.comp (hs i)
    have h1 : MeasurableSet {w : AnnularCut × Curve | (s i w).re ∈ Ico 0 w.1.modulus} :=
      (measurableSet_le measurable_const hre).inter (measurableSet_lt hre (hmod.comp measurable_fst))
    have h2 : MeasurableSet {w : AnnularCut × Curve | ∀ (n : ℤ) (e : Bool),
        pt (deck n (s i w)) ≠ w.1.start e} := by
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun e => ?_
      have h : Measurable fun I : AnnularCut => ((if e then I.force else I.driver : ℝ) : ℂ) * Complex.I := by
        cases e
        · exact (Complex.measurable_ofReal.comp htup.snd.snd.snd.snd.fst).mul_const _
        · exact (Complex.measurable_ofReal.comp htup.snd.snd.snd.snd.snd).mul_const _
      have e1 : {w : AnnularCut × Curve | pt (deck n (s i w)) ≠ w.1.start e} =
          {w | deck n (s i w) = ((if e then w.1.force else w.1.driver : ℝ) : ℂ) * Complex.I}ᶜ :=
        Set.ext fun w => not_congr OnePoint.coe_eq_coe
      rw [e1]
      exact (measurableSet_eq_fun (hdeck i n) (h.comp measurable_fst)).compl
    exact h1.inter h2
  set N : Bool → Set ((AnnularCut × Curve) × Curve) := fun i =>
    {q | q.1 ∈ b i ∧ q.1 ∈ c i ∧ ∃ n : ℤ, pt (deck n (s i q.1)) ∈ q.2.trace ∧
      ¬ Meets q.1.1 q.1.2 (!i) (deck n (s i q.1))} with hN
  have hNm : ∀ i, MeasurableSet (N i) := by
    intro i
    have htup : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
      comap_measurable _
    have hdr : Measurable fun w : AnnularCut × Curve => w.1.driver := htup.snd.snd.snd.snd.fst.comp measurable_fst
    have h1 : ∀ n : ℤ, MeasurableSet {q : (AnnularCut × Curve) × Curve | pt (deck n (s i q.1)) ∈ q.2.trace} :=
      fun n => (measurable_id.prodMk measurable_snd) (IGBlueprint.Lib.N15_3.measurableSet_mem_trace
        (X := (AnnularCut × Curve) × Curve) (g := fun q => pt (deck n (s i q.1)))
        (OnePoint.continuous_coe.measurable.comp ((hdeck i n).comp measurable_fst)))
    have h2 : ∀ t : AnnularCut × Curve → ℂ, Measurable t →
        MeasurableSet {w : AnnularCut × Curve | pt (t w) ∈ w.2.trace} :=
      fun t ht => (measurable_id.prodMk measurable_snd)
        (IGBlueprint.Lib.N15_3.measurableSet_mem_trace (X := AnnularCut × Curve) (g := fun w => pt (t w))
          (OnePoint.continuous_coe.measurable.comp ht))
    have h3 : ∀ n : ℤ, MeasurableSet {w : AnnularCut × Curve | Meets w.1 w.2 (!i) (deck n (s i w))} := fun n => by
      have a := h2 _ (hdeck i n)
      have b := h2 _ ((hdeck i n).sub_const ((if (!i) then 1 else -1) * (fullTurn * Complex.I)))
      have c : MeasurableSet {w : AnnularCut × Curve | (deck n (s i w)).re = 0} :=
        measurableSet_eq_fun (Complex.measurable_re.comp (hdeck i n)) measurable_const
      have d : MeasurableSet {w : AnnularCut × Curve |
          (deck n (s i w)).im ∈ Ioo w.1.driver (w.1.driver + fullTurn)} :=
        (measurableSet_lt hdr (Complex.measurable_im.comp (hdeck i n))).inter
          (measurableSet_lt (Complex.measurable_im.comp (hdeck i n)) (hdr.add_const _))
      exact (a.inter b).union (c.inter ((MeasurableSet.const _).inter (d.inter (a.union b))))
    have h4 : MeasurableSet {q : (AnnularCut × Curve) × Curve | ∃ n : ℤ, pt (deck n (s i q.1)) ∈ q.2.trace ∧
        ¬ Meets q.1.1 q.1.2 (!i) (deck n (s i q.1))} := by
      simp only [setOf_exists]
      exact MeasurableSet.iUnion fun n => (h1 n).inter (measurable_fst (h3 n)).compl
    exact (measurable_fst (hb i)).inter ((measurable_fst (hcm i)).inter h4)
  have key : ∀ i : Bool, ∀ᵐ x ∂onSuccess (S.R δ u D), x.data.marked ∧ HeldPath x.data (pr x.crossing i) (!i) ∧
      (((x.data, pr x.crossing i) ∈ b i ↔
          ¬ LocallyIntegrable (heldValue p x.data (pr x.crossing i) (!i))) ∧
        ((∃ η > 0, ∀ z ∈ badStrip x.data (heldValue p x.data (pr x.crossing i) (!i)), z.re ≤ x.data.modulus - η) →
          s i (x.data, pr x.crossing i) =
            lowest (badStrip x.data (heldValue p x.data (pr x.crossing i) (!i))))) ∧
      ((x.data, pr x.crossing i), pr x.crossing (!i)) ∉ N i := by
    intro i
    have := (hML i).1
    set g : Seen → ℝ≥0∞ := fun z => κ i (z.1, z.2.2) (Tests z.1 z.2.2 (!i)) with hg
    have hgm : AEMeasurable g (ρ i) := by
      have h := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable (hML i).2.2.1
      refine (h.comp_measurable hproj).congr (Eventually.of_forall fun z => ?_)
      simp [hg, Function.comp]
    have hseen : (onSuccess (S.R δ u D)).map (seenOf i) = (ρ i).withDensity g := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply (measurable_seenOf i) hA, withDensity_apply _ hA, onSuccess,
        Measure.restrict_apply ((measurable_seenOf i) hA)]
      have h := (hML i).2.2.2.1 A univ hA MeasurableSet.univ
      simp only [mem_univ, and_true, univ_inter] at h
      exact h
    have hQ := H.seen p P hp hP u hu δ hm ht J hJ e S D hae i
    have hQ' : ∀ᵐ z ∂ρ i, g z ≠ 0 → z.1.marked ∧ HeldPath z.1 z.2.2 (!i) ∧ heldCross z.1 i z.2.1 = z.2.2 :=
      (ae_withDensity_iff' hgm).1 (hseen ▸ hQ)
    have hN' : ∀ᵐ x ∂onSuccess (S.R δ u D), ((x.data, pr x.crossing i), pr x.crossing (!i)) ∉ N i := by
      refine ae_of_moving p (S.R δ u D) i (ρ i) (κ i) (hML i) (N i) (hNm i) ?_
      filter_upwards [hQ', ae_of_ae_map hproj.aemeasurable (hML i).2.2.2.2] with z h1 h2
      by_cases hz : g z = 0
      · rw [Measure.restrict_eq_zero.2 hz, ae_zero]
        exact eventually_bot
      obtain ⟨hI, hA, -⟩ := h1 hz
      have hF : FlowPart z.1 p z.2.2 (!i) (κ i (z.1, z.2.2)) := h2 (pos_iff_ne_zero.2 hz)
      have := (hML i).2.1 (z.1, z.2.2)
      refine ae_restrict_of_ae ?_
      by_cases hwc : (z.1, z.2.2) ∈ c i
      · have hmiss : ∀ n : ℤ, ∀ᵐ B ∂κ i (z.1, z.2.2), pt (deck n (s i (z.1, z.2.2))) ∈ B.trace →
            Meets z.1 z.2.2 (!i) (deck n (s i (z.1, z.2.2))) := fun n =>
          misses_at' p hp z.1 hI (!i) z.2.2 hA _ hF _ (by simpa [deck] using hwc.1) (hwc.2 n (!i))
        filter_upwards [ae_all_iff.2 hmiss] with B hB h
        obtain ⟨-, -, n, h3, h4⟩ := h
        exact h4 (hB n h3)
      · exact Eventually.of_forall fun B h => hwc h.2.1
    have hdata : ∀ᵐ x ∂onSuccess (S.R δ u D), x.data.marked ∧ HeldPath x.data (pr x.crossing i) (!i) :=
      (ae_of_ae_map (measurable_seenOf i).aemeasurable hQ).mono fun _ h => ⟨h.1, h.2.1⟩
    have hac : (onSuccess (S.R δ u D)).map (fun x => (x.data, pr x.crossing i)) ≪
        (ρ i).map (fun z => (z.1, z.2.2)) := by
      have h1 : (onSuccess (S.R δ u D)).map (fun x => (x.data, pr x.crossing i)) =
          ((onSuccess (S.R δ u D)).map (seenOf i)).map (fun z => (z.1, z.2.2)) := by
        rw [Measure.map_map hproj (measurable_seenOf i)]
        rfl
      rw [h1, hseen]
      exact (withDensity_absolutelyContinuous _ _).map hproj
    have hsel' := ae_of_ae_map (measurable_trial_data.prodMk
      ((measurable_pr i).comp measurable_trial_crossing)).aemeasurable (hac.ae_le (hsb i))
    filter_upwards [hdata, hsel', hN'] with x h1 h2 h3
    exact ⟨h1.1, h1.2, h2 h1.1 h1.2, h3⟩
  have htest : MeasurableSet {x : OuterTrial | x.test = true} := by
    have h : Measurable fun x : OuterTrial =>
        (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  have back : ∀ Q : OuterTrial → Prop, (∀ᵐ x ∂onSuccess (S.R δ u D), Q x) →
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Q (S.trial δ u D ω) := fun Q hQ =>
    ae_of_ae_map hae ((ae_restrict_iff' htest).1 hQ)
  have key' := back _ (ae_all_iff.2 key)
  filter_upwards [key',     ae_all_iff.2 fun i => H.diff p P hp hP u hu δ hm ht J hJ e S D i,
    held_ends p P hp hP u hu δ hm ht J hJ e S D] with ω hQ hdiff hends htst
  have hQ := hQ htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (N78_MxpB.obs_good hS) hS).1
  have hpole : pole ∉ (S.trial δ u D ω).crossing.1.trace ∧ pole ∉ (S.trial δ u D ω).crossing.2.trace :=
    N78_MxpB.trial_pole e δ u D _ _ (S.U ω) hS
  have hdiff := fun i => hdiff i htst
  have hends := hends htst
  set x := S.trial δ u D ω with hx
  have hpl : ∀ i : Bool, pole ∉ (pr x.crossing i).trace := fun i => by
    cases i
    exacts [hpole.1, hpole.2]
  by_contra h
  obtain ⟨he, -, hmem, -, -⟩ := bad_point p hp x hsucc hpl hdiff hends j h
  have hall := bad_point p hp x hsucc hpl hdiff hends j h
  set w := lowest (badStrip x.data (heldValue p x.data (pr x.crossing j) (!j))) with hw
  have h' : ¬ LocallyIntegrable (heldValue p x.data (pr x.crossing (!j)) j) := by
    intro h'
    refine h ?_
    have e : heldValue p x.data (pr x.crossing j) (!j) = heldValue p x.data (pr x.crossing (!j)) j +
        fun y => heldValue p x.data (pr x.crossing j) (!j) y - heldValue p x.data (pr x.crossing (!j)) j y := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact h'.add (hdiff j)
  have both : ∀ i : Bool, lowest (badStrip x.data (heldValue p x.data (pr x.crossing i) (!i))) = w ∧
      ¬ LocallyIntegrable (heldValue p x.data (pr x.crossing i) (!i)) := by
    intro i
    rcases Bool.eq_or_eq_not i j with rfl | rfl
    · exact ⟨rfl, h⟩
    · rw [Bool.not_not]
      exact ⟨he.symm, h'⟩
  have step : ∀ (i : Bool) (n : ℤ), pt (deck n w) ∈ (pr x.crossing (!i)).trace →
      Meets x.data (pr x.crossing i) (!i) (deck n w) := by
    intro i n hn
    obtain ⟨-, -, ⟨hbw, hsw⟩, hNx⟩ := hQ i
    have hsi : s i (x.data, pr x.crossing i) = w :=
      (hsw (bad_point p hp x hsucc hpl hdiff hends i (both i).2).2.2.2.2).trans (both i).1
    have hcx : (x.data, pr x.crossing i) ∈ c i := by
      refine ⟨?_, fun m e => ?_⟩
      · rw [hsi]
        exact hall.2.1
      · rw [hsi]
        exact hall.2.2.2.1 m e
    by_contra hcon
    exact hNx ⟨hbw.2 (both i).2, hcx, n, by rw [hsi]; exact hn, by rw [hsi]; exact hcon⟩
  obtain ⟨k, hk⟩ := hmem false
  exact no_lift x.data hsucc.2.1 x.crossing hsucc.2.2.2.2.2.2.1.1 w (fun m => hall.2.2.2.1 m false)
    (step true) (step false) k hk

include H in
/-- The held data of a success. -/
theorem held_success (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (heldOf j), z.1 = z.2.1.outer ∧ z.2.1.marked ∧ z.2.1.stubMark ∧
      z.2.2 ∈ properCurves ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
      z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region ∧
      LocallyIntegrable (heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j)) := by
  set T := hae.mk (S.trial δ u D) with hT
  have hTm : Measurable T := hae.measurable_mk
  have heq : S.trial δ u D =ᵐ[S.μ] T := hae.ae_eq_mk
  have hbit : Measurable fun x : OuterTrial => x.test := by
    have h : Measurable fun x : OuterTrial =>
        (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd
  have htest : MeasurableSet {x : OuterTrial | x.test = true} := hbit (measurableSet_singleton true)
  have e1 : (onSuccess (S.R δ u D)).map (heldOf j) =
      (S.μ.restrict (T ⁻¹' {x | x.test = true})).map (heldOf j ∘ T) := by
    unfold onSuccess Source.R
    rw [Measure.map_congr heq, Measure.restrict_map hTm htest, Measure.map_map (measurable_heldOf j) hTm]
  have hseen : ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      heldCross (S.trial δ u D ω).data j (pr (S.trial δ u D ω).full j) = pr (S.trial δ u D ω).crossing j := by
    have h := H.seen p P hp hP u hu δ hm ht J hJ e S D hae j
    have h2 : ∀ᵐ x ∂onSuccess (S.R δ u D), heldCross (seenOf j x).1 j (seenOf j x).2.1 = (seenOf j x).2.2 :=
      (ae_of_ae_map (measurable_seenOf j).aemeasurable h).mono fun _ h => h.2.2
    exact ae_of_ae_map hae ((ae_restrict_iff' htest).1 h2)
  rw [e1]
  have := held_standard
  refine ae_map_of_ae _ _ ((measurable_heldOf j).comp hTm) _ ?_
  have hsT : MeasurableSet (T ⁻¹' {x : OuterTrial | x.test = true}) := hTm htest
  rw [ae_restrict_iff' hsT]
  filter_upwards [heq,     N78_MxpB.held_trace p P hp hP u hu δ hm ht J hJ e S D j,
    held_locallyIntegrable H p P hp hP u hu δ hm ht J hJ e S D hae j, hseen] with ω hω htr hint hsee hω'
  have htst : (S.trial δ u D ω).test = true := by rw [hω]; exact hω'
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (N78_MxpB.obs_good hS) hS).1
  have htr := htr htst
  have hint := hint htst
  have hsee := hsee htst
  simp only [Function.comp_apply, ← hω]
  set x := S.trial δ u D ω with hx
  obtain ⟨ho, hmk, -, hsm, -, -, hcr, hl0, hl1, -⟩ := hsucc
  have hfull : x.full = S.X ω := by
    rw [hx]
    unfold Source.trial trialMap
    split_ifs <;> rfl
  have hprop : pr x.full j ∈ properCurves := by
    rw [hfull]
    cases j
    · exact hS.1.1
    · exact hS.1.2.1
  show x.observation = x.data.outer ∧ x.data.marked ∧ x.data.stubMark ∧ pr x.full j ∈ properCurves ∧
    HeldCross x.data j (pr x.full j) (heldCross x.data j (pr x.full j)) ∧
    (pr x.full j).trace ∩ x.data.region =
      inRegion x.data (heldCross x.data j (pr x.full j)) ∩ x.data.region ∧
    LocallyIntegrable (heldValue p x.data (heldCross x.data j (pr x.full j)) (!j))
  have hex : ∃ A, HeldCross x.data j (pr x.full j) A := by
    cases j
    · exact ⟨x.crossing.1, ⟨x.crossing.2, hcr.1⟩, hl0⟩
    · exact ⟨x.crossing.2, ⟨x.crossing.1, hcr.1⟩, hl1⟩
  have hA : HeldCross x.data j (pr x.full j) (heldCross x.data j (pr x.full j)) := Classical.epsilon_spec hex
  exact ⟨ho, hmk, hsm, hprop, hA, hsee ▸ htr, hsee ▸ hint⟩

end IGBlueprint.Lib.N78_Mye
