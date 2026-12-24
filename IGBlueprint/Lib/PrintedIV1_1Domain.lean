import IGBlueprint.Lib.PrintedIV1_1
import IGBlueprint.S28Graph
import IGBlueprint.S37Two
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N24_3FinSrc
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N27_3K1Pull
import IGBlueprint.Lib.N27_4_ShiftLaw
import IGBlueprint.Lib.N30_2FinB1Move

/-!
# Theorem 1.1 of Imaginary Geometry IV: the flow line in a domain

For a Greenian window `U` which is not the plane, a harmonic function `m` on it and a point `z`
of `U` there is a joint law of the flow lines from `z` and the free field on `U` with boundary
values `m`, and it has the properties of the flow line.  The law is built in the window seen
from `z` and moved back.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-! ## The definitions -/

/-- A closed random set is local for a field: given the set and the harmonic function it
determines, the field is a zero boundary free field off the set plus that function. -/
def LocalSet {Ω : Type} [mΩ : MeasurableSpace Ω] {U : Window} (P : Measure Ω) (h : Ω → Fld U)
    (K : Ω → Set ℂ) : Prop :=
  ∃ (G : MeasurableSpace Ω) (M : Ω → Fld U), G ≤ mΩ ∧
    letI := mΩ
    (∀ V : Set ℂ, IsOpen V → Known P G {ω | (K ω ∩ V).Nonempty}) ∧
    (∀ᵐ ω ∂P, HarmonicDist (M ω) (points U \ K ω)) ∧
    GreenGiven P G h M (fun ω => points U \ K ω)

/-- The field of `U` seen from the seed `z`. -/
def seenFromIn (U : Window) (z : ℂ) (x : Ray × Fld U) : MaxPair (around U z) :=
  (x.1, moveField (around U z) z 0 x.2)

/-- `J` is the law of the flow lines from `z` with the field of `U`. -/
def DomainAt (p : Seed) (U : Window) (m : ℂ → ℝ) (z : ℂ) (J : Measure (Ray × Fld U)) : Prop :=
  AEMeasurable (seenFromIn U z) J ∧
  Maximal p (around U z) (fun w => m (w+z)) (exhauster (around U z)) (J.map (seenFromIn U z))

/-! ## Transport of conditional expectations and known events -/

theorem condExp_comap_comp {Ω Ω' E : Type*} {G : MeasurableSpace Ω'} [mΩ : MeasurableSpace Ω]
    [mΩ' : MeasurableSpace Ω'] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → Ω'} (hf : Measurable f)
    (hG : G ≤ mΩ') {g : Ω' → E} (hg : Integrable g (P.map f)) :
    P[g ∘ f|G.comap f] =ᵐ[P] (P.map f)[g|G] ∘ f := by
  have hGf : G.comap f ≤ mΩ := (MeasurableSpace.comap_mono hG).trans hf.comap_le
  have hk : Integrable ((P.map f)[g|G] ∘ f) P := integrable_condExp.comp_measurable hf
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hGf (hg.comp_measurable hf)
    (fun _ _ _ => hk.integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨t, ht, rfl⟩ := hs
    have ht' : MeasurableSet t := hG _ ht
    have h1 := setIntegral_map (μ := P) ht' (integrable_condExp (m := G) (μ := P.map f)
      (f := g)).aestronglyMeasurable hf.aemeasurable
    have h2 := setIntegral_map (μ := P) ht' hg.aestronglyMeasurable hf.aemeasurable
    simp only [Function.comp_apply]
    rw [← h1, setIntegral_condExp hG hg ht, h2]
  · exact (stronglyMeasurable_condExp.comp_measurable (comap_measurable f)).aestronglyMeasurable

theorem known_comap_comp {Ω Ω' : Type} {G : MeasurableSpace Ω'} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {f : Ω → Ω'} (hf : AEMeasurable f P) {A : Set Ω'}
    (h : Known (P.map f) G A) : Known P (G.comap f) (f ⁻¹' A) := by
  obtain ⟨B, hB, hAB⟩ := h
  exact ⟨f ⁻¹' B, ⟨B, hB, rfl⟩, ae_of_ae_map (p := fun y => y ∈ A ↔ y ∈ B) hf hAB⟩

/-! ## Moving the field -/

/-- The field seen from `z`, and back. -/
def fieldFrom (U : Window) (z : ℂ) : Fld (around U z) ≃ᵐ Fld U where
  toFun := moveField U (-z) 0
  invFun := moveField (around U z) z 0
  left_inv h := by
    have := Lib.N28_2Fin.move_forth (U := U) (z := z) (c := 0) h
    simpa only [neg_zero] using this
  right_inv h := by
    have := Lib.N28_2Fin.move_back_self (U := U) (z := z) (c := 0) h
    simpa only [neg_zero] using this
  measurable_toFun := by
    show Measurable (moveField U (-z) 0 : Fld (around U z) → Fld U)
    have := Lib.N27_3K1.measurable_back (U := U) (z := z) (c := 0)
    simpa only [neg_zero] using this
  measurable_invFun := Lib.N28_2Fin.measurable_moveField Lib.N28_2Fin.around_maps

def pairFrom (U : Window) (z : ℂ) : MaxPair (around U z) ≃ᵐ (Ray × Fld U) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ray) (fieldFrom U z)

theorem coe_pairFrom_symm (U : Window) (z : ℂ) : ⇑(pairFrom U z).symm = seenFromIn U z := rfl

theorem seen_pairFrom (U : Window) (z : ℂ) (x : MaxPair (around U z)) :
    seenFromIn U z (pairFrom U z x) = x := (pairFrom U z).symm_apply_apply x

theorem back_eq {U : Window} {z : ℂ} (N : Fld (around U z)) (φ : Test U) :
    moveField U (-z) 0 N φ = N (Lib.N28_2Fin.bk (-z) Lib.N28_2Fin.maps_around φ) := by
  have := Lib.N27_3K1.back_apply (U := U) (z := z) (c := 0) N φ
  simpa only [neg_zero, zero_mul, add_zero] using this

theorem forth_back_test {U : Window} {z : ℂ} (h : Fld U) (φ : Test U) :
    moveField (around U z) z 0 h (Lib.N28_2Fin.bk (-z) Lib.N28_2Fin.maps_around φ) = h φ := by
  have h1 := (fieldFrom U z).apply_symm_apply h
  have h2 := back_eq (U := U) (z := z) (moveField (around U z) z 0 h) φ
  rw [show moveField U (-z) 0 (moveField (around U z) z 0 h) = h from h1] at h2
  exact h2.symm

theorem forth_shift {U : Window} {z : ℂ} (h : Fld U) (c : ℝ) :
    moveField (around U z) z 0 (shift h c) = shift (moveField (around U z) z 0 h) c := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N21_2Fin.shift_apply,
    Lib.N28_2Fin.moveField_apply Lib.N28_2Fin.around_maps,
    Lib.N28_2Fin.moveField_apply Lib.N28_2Fin.around_maps, Lib.N21_2Fin.shift_apply,
    Lib.N28_2Fin.mass_bk]
  ring

theorem measurable_reduceField (U : Window) (r : ℝ) :
    Measurable (reduceField r : Fld U → ModField U r) := fun _ h => h

/-- Translation of the field modulo `r`. -/
def redFrom (U : Window) (z : ℂ) (r : ℝ) : ModField U r → ModField (around U z) r :=
  Quot.lift (fun k => reduceField r (moveField (around U z) z 0 k)) fun h k ⟨j, hj⟩ =>
    Quot.sound ⟨j, by rw [hj, forth_shift]⟩

theorem measurable_redFrom (U : Window) (z : ℂ) (r : ℝ) :
    Measurable (redFrom U z r) := by
  intro s hs
  show MeasurableSet (reduceField (U := U) r ⁻¹' (redFrom U z r ⁻¹' s))
  exact ((measurable_reduceField (around U z) r).comp
    (fieldFrom U z).measurable_invFun) hs

/-- The Green form in the two windows. -/
theorem green_from {U : Window} {z : ℂ} {T : Set ℂ} (hT : IsClosed T) (φ : Test U) :
    greenCov (points U \ (· + z) '' T) φ φ =
      greenCov (points (around U z) \ T)
        (Lib.N28_2Fin.bk (-z) Lib.N28_2Fin.maps_around φ)
        (Lib.N28_2Fin.bk (-z) Lib.N28_2Fin.maps_around φ) := by
  set ψ := Lib.N28_2Fin.bk (-z) (Lib.N28_2Fin.maps_around (U := U) (z := z)) φ with hψ
  have hb : BijOn (fun w : ℂ => w + z) (points (around U z)) (points U) :=
    ⟨fun w hw => Lib.N28_2Fin.around_maps w hw, fun a _ b _ h => add_right_cancel h, fun w hw =>
      ⟨w + -z, Lib.N28_2Fin.maps_around w hw, by ring⟩⟩
  have hd : ∀ w : ℂ, deriv (fun w : ℂ => w + z) w = 1 := fun w => by simp
  have hp : Lib.N21_2Fin.IsPush (fun w : ℂ => w + z) (around U z) ψ φ := by
    refine ⟨fun y hy => ?_, fun w _ => ?_⟩
    · rw [hb.image_eq] at hy
      exact image_eq_zero_of_notMem_tsupport fun h => hy (φ.tsupport_subset h)
    · rw [hd, norm_one, one_pow, mul_one, hψ, Lib.N28_2Fin.bk_apply, sub_neg_eq_add]
  exact Lib.N24_3Fin.green_push (by fun_prop) hb ((Homeomorph.addRight z).isClosedMap _ hT) hT
    (fun w _ => ⟨fun ⟨a, ha, e⟩ => by rwa [← add_right_cancel e], fun h => ⟨w, h, rfl⟩⟩) hp hp

/-! ## The stopped trace -/

/-- The trace up to `t`, seen from `-z`, meets an open set. -/
theorem trace_meets_iff {e : PlaneRay} (hc : Continuous e.η) (t : ℝ) (z : ℂ) {V : Set ℂ}
    (hV : IsOpen V) :
    ((· + z) '' e.trace t ∩ V).Nonempty ↔
      z ∈ V ∨ ∃ q : ℚ, e.η (min t (q : ℝ)) + z ∈ V := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hV'⟩
    rcases hw with rfl | ⟨s, hs, rfl⟩
    · exact Or.inl (by simpa using hV')
    · have ho : IsOpen {u : ℝ | e.η (min t u) + z ∈ V} :=
        hV.preimage ((hc.comp (continuous_const.min continuous_id)).add continuous_const)
      have hne : {u : ℝ | e.η (min t u) + z ∈ V}.Nonempty :=
        ⟨s, by simpa only [mem_ofPred_eq, min_eq_right (mem_Iic.1 hs)] using hV'⟩
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho hne
      exact Or.inr ⟨q, hq⟩
  · rintro (h | ⟨q, hq⟩)
    · exact ⟨z, ⟨0, mem_insert _ _, zero_add z⟩, h⟩
    · exact ⟨_, ⟨_, mem_insert_of_mem _ ⟨_, min_le_left t (q : ℝ), rfl⟩, rfl⟩, hq⟩

/-- Before the exit from a window the trace stays in its closure. -/
theorem trace_sub_closure {p : Seed} {V : Window} {e : PlaneRay} (h : Lib.N22_1Fin.Adm p V e)
    (h0 : (0 : ℂ) ∈ points V) {t : ℝ} (ht : t ≤ e.exitTime V) :
    e.trace t ⊆ closure (points V) := by
  have hc : Continuous e.η := h.good.2.1
  rintro w (rfl | ⟨s, hs, rfl⟩)
  · exact subset_closure h0
  · have h1 : s ∈ closure (Iio (e.exitTime V)) := by
      rw [closure_Iio]; exact (mem_Iic.1 hs).trans ht
    have h2 := image_closure_subset_closure_image (s := Iio (e.exitTime V)) hc ⟨s, h1, rfl⟩
    refine closure_mono ?_ h2
    rintro _ ⟨u, hu, rfl⟩
    exact h.leaves.2 u hu

/-! ## The local set -/

theorem local_of_exit {p : Seed} {U : Window} {z : ℂ} {m' : ℂ → ℝ} {V : Window}
    (hU : properData (around U z) m') (hV : exitWindow V (around U z))
    {J0 : Measure (MaxPair (around U z))} [IsProbabilityMeasure J0] {i : ℕ}
    (hlaw : HasLawOn J0 (fun x => (x.1 i, x.2)) (exitJoint p m' V (around U z)))
    (hex : ExitPrescription p m' V (exitJoint p m' V (around U z)))
    {τ : PlaneRay → ℝ} (hτ : exitStop V (exitJoint p m' V (around U z)) τ) :
    LocalSet (J0.map (pairFrom U z)) Prod.snd
      (fun x => (fun w => w+z) '' (x.1 i).trace (τ (x.1 i))) := by
  set JV := exitJoint p m' V (around U z) with hJV
  set J := J0.map (pairFrom U z) with hJ
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (pairFrom U z).measurable.aemeasurable).2 inferInstance
  set f : Ray × Fld U → ExitPair (around U z) :=
    fun ω => (ω.1 i, moveField (around U z) z 0 ω.2) with hfdef
  have hf : Measurable f :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((Lib.N28_2Fin.measurable_moveField (c := 0) Lib.N28_2Fin.around_maps).comp measurable_snd)
  have hfJ : J.map f = JV := by
    rw [hJ, Measure.map_map hf (pairFrom U z).measurable]
    refine (Measure.map_congr (ae_of_all _ fun x => ?_)).trans hlaw.2
    have h1 := congrArg Prod.snd (seen_pairFrom U z x)
    show ((pairFrom U z x).1 i, moveField (around U z) z 0 (pairFrom U z x).2) = (x.1 i, x.2)
    exact Prod.ext rfl h1
  have : IsProbabilityMeasure JV := hfJ ▸
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  obtain ⟨M, hM, hG⟩ := hex.2.2 τ hτ
  set H : ExitPair (around U z) → ℝ × PlaneRay :=
    fun y => (τ y.1, y.1.absolute (τ y.1)) with hHdef
  have hadm : ∀ᵐ y ∂JV, Lib.N22_1Fin.Adm p V y.1 := Lib.N22_1Fin.ae_adm hex
  have hτm : AEMeasurable (fun y : ExitPair (around U z) => τ y.1) JV :=
    hτ.1.1.comp_measurable measurable_fst
  have hH : AEMeasurable H JV := by
    refine hτm.prodMk (Lib.N22_1.aemeasurable_absolute measurable_fst ?_ hτm)
    filter_upwards [hadm] with y hy
    exact ⟨⟨hy.good.1, hy.good.2.1⟩, hy.good.2.2⟩
  -- the stopped trace before the exit
  have htr : ∀ᵐ y ∂JV, IsCompact (y.1.trace (τ y.1)) ∧
      y.1.trace (τ y.1) ⊆ points (around U z) := by
    filter_upwards [hadm, hτ.2] with y hy hle
    exact ⟨Lib.N25_1.isCompact_trace_of_cont hy.good.2.1 hy.tendsto _,
      (trace_sub_closure hy hV.1 hle).trans hV.2.2.2⟩
  obtain ⟨hMm, hMk, hMc⟩ := hG
  have hG0 : readSigma JV H ≤ (inferInstance : MeasurableSpace (ExitPair (around U z))) :=
    Lib.N21_3.readSigma_le JV H
  refine ⟨(readSigma JV H).comap f, fun ω => moveField U (-z) 0 (M (f ω)),
    (MeasurableSpace.comap_mono hG0).trans hf.comap_le, fun W hW => ?_, ?_, ?_, ?_, ?_⟩
  · have hE : Known JV (readSigma JV H)
        {y | ((· + z) '' y.1.trace (τ y.1) ∩ W).Nonempty} := by
      set C : Set (ℝ × PlaneRay) := {r | z ∈ W ∨ ∃ q : ℚ, r.2.η (q : ℝ) + z ∈ W} with hCdef
      have hC : MeasurableSet C := by
        have h1 : ∀ q : ℚ, MeasurableSet {r : ℝ × PlaneRay | r.2.η (q : ℝ) + z ∈ W} := fun q =>
          ((Lib.N21_3.measurable_ηG measurable_snd (q : ℝ)).add_const z) hW.measurableSet
        have h2 : C = {_r | z ∈ W} ∪ ⋃ q : ℚ, {r | r.2.η (q : ℝ) + z ∈ W} := by
          ext r; simp [hCdef]
        rw [h2]
        exact (MeasurableSet.const _).union (.iUnion h1)
      have hB : ∀ᵐ y ∂JV, y ∈ hH.mk H ⁻¹' C ↔ H y ∈ C := by
        filter_upwards [hH.ae_eq_mk] with y hy
        show hH.mk H y ∈ C ↔ _
        rw [hy]
      refine ⟨hH.mk H ⁻¹' C, Lib.N22_1Fin.mem_readSigma.2 ⟨hH.measurable_mk hC, C, hC, hB⟩, ?_⟩
      filter_upwards [hB, hadm] with y hy hy'
      rw [hy]
      exact trace_meets_iff hy'.good.2.1 (τ y.1) z hW
    have hE' : Known (J.map f) (readSigma JV H)
        {y | ((· + z) '' y.1.trace (τ y.1) ∩ W).Nonempty} := by rwa [hfJ]
    exact known_comap_comp hf.aemeasurable hE'
  · have h1 : ∀ᵐ y ∂JV, HarmonicDist (moveField U (-z) 0 (M y))
        (points U \ (· + z) '' y.1.trace (τ y.1)) := by
      filter_upwards [hM, htr] with y hy ht
      let D : Window := ⟨points (around U z) \ y.1.trace (τ y.1),
        (around U z).isOpen.sdiff ht.1.isClosed⟩
      have h2 : HarmonicDist (M y) (points (around U z) \ y.1.trace (τ y.1)) :=
        Lib.N22_1.grounded_represents_harmonic (D := D) p (τ y.1) hU.1.2 sdiff_subset rfl
          hU.2.2.2.2 ht.1 ht.2 hy
      have h3 := Lib.N30_2FinB1.harmonic_back (c := 0) h2
      simpa only [neg_zero] using h3
    rw [← hfJ] at h1
    exact ae_of_ae_map hf.aemeasurable h1
  · rw [← hfJ] at hMm
    exact (fieldFrom U z).measurable.comp_aemeasurable (hMm.comp_measurable hf)
  · intro B hB
    have h1 := hMk _ ((fieldFrom U z).measurable hB)
    have h1' : Known (J.map f) (readSigma JV H) (M ⁻¹' (fieldFrom U z ⁻¹' B)) := by rwa [hfJ]
    exact known_comap_comp hf.aemeasurable h1'
  · intro φ
    set ψ := Lib.N28_2Fin.bk (-z) (Lib.N28_2Fin.maps_around (U := U) (z := z)) φ with hψ
    set g : ExitPair (around U z) → ℂ := fun y => cis (y.2 ψ) with hg
    have hgm : Measurable g := Lib.N22_1Fin.measurable_test measurable_snd ψ
    have hgi : Integrable g (J.map f) := by
      rw [hfJ]
      exact Lib.N22_1Fin.integrable_test measurable_snd ψ
    have h1 := condExp_comap_comp (P := J) hf hG0 (g := g) hgi
    have h2 : (fun ω : Ray × Fld U => cis (ω.2 φ)) = g ∘ f := by
      funext ω
      show _ = cis (moveField (around U z) z 0 ω.2 ψ)
      rw [hψ, forth_back_test]
    rw [h2]
    refine h1.trans ?_
    rw [hfJ]
    have h3 := hMc ψ
    rw [← hfJ] at h3 htr
    have h4 := ae_of_ae_map hf.aemeasurable h3
    have h5 := ae_of_ae_map hf.aemeasurable htr
    rw [hfJ] at h4
    filter_upwards [h4, h5] with ω h4 h5
    show _ = charGaussian (moveField U (-z) 0 (M (f ω)) φ)
      (greenCov (points U \ (· + z) '' (ω.1 i).trace (τ (ω.1 i))) φ φ)
    rw [Function.comp_apply, h4, back_eq, green_from (z := z) (T := (ω.1 i).trace (τ (ω.1 i)))
      h5.1.isClosed φ]

/-! ## The theorem -/

theorem flowLine_domain (k α β : ℝ) (hk : flowing k) (ha : -chi k < α)
    (U : Window) (m : ℂ → ℝ) (z : ℂ) (hG : Greenian U) (hU : U ≠ ⊤) (hc : IsConnected (points U))
    (hm : Harmonic (points U) m) (hz : z ∈ points U) :
    let p := Seed.flow k α β
    let D := around U z
    let m' := fun w => m (w+z)
    ∃ J : Measure (Ray × Fld U), DomainAt p U m z J ∧ GFF J Prod.snd m ∧
      Exhausts D (exhauster D) ∧
      (∀ V, exitWindow V D → ExitPrescription p m' V (exitJoint p m' V D) ∧
        ∀ J'' : Measure (ExitPair D), ExitPrescription p m' V J'' → J'' = exitJoint p m' V D) ∧
      (∀ J', DomainAt p U m z J' → J' = J) ∧
      (∀ i τ, exitStop (exhauster D i) (exitJoint p m' (exhauster D i) D) τ →
        posterior (exitJoint p m' (exhauster D i) D) τ ∧
        LocalSet J Prod.snd (fun x => (fun w => w+z) '' (x.1 i).trace (τ (x.1 i)))) ∧
      (∀ᵐ x ∂J, (∀ i, let t := (x.1 i).exitTime (exhauster D i)
          (x.1 i).ordinaryTo t ∧ dichotomyTo p (x.1 i) t) ∧ Ray.escapes D 0 x.1) ∧
      Recovers J (fun x => reduceField p.r x.2) (fun x => Ray.code D x.1) := by
  intro p D m'
  obtain ⟨hp, -, -, -, h28⟩ := n28_3 k α β hk ha
  have hD : properData D m' := by
    have h := Lib.N30_2Around.properData_around (m := m) (z := z) 0 hG hU hc hm hz
    simpa only [add_zero] using h
  have hq : p.q < 4 := hk.2
  obtain ⟨hloc, hexh, hmax, -⟩ := n22_1 p D m' hp hD
  have hE : Exhausts D (exhauster D) := Classical.epsilon_spec hexh
  obtain ⟨J0, hJ0, huniq⟩ := hmax _ hE
  have hmaxeq : maximal p D m' = J0 := huniq _ (Classical.epsilon_spec (hmax _ hE).exists)
  have hprob : IsProbabilityMeasure J0 := hJ0.1
  have hex : ∀ V, exitWindow V D → ExitPrescription p m' V (exitJoint p m' V D) := fun V hV =>
    Classical.epsilon_spec (hloc V hV).1.exists
  have hlaw : ∀ i, HasLawOn J0 (fun x => (x.1 i, x.2)) (exitJoint p m' (exhauster D i) D) :=
    fun i => hJ0.2.2 i
  set J := J0.map (pairFrom U z) with hJ
  have hseen : J.map (seenFromIn U z) = J0 := by
    rw [← coe_pairFrom_symm]
    exact (pairFrom U z).map_symm_map
  have haeJ : ∀ q : Ray × Fld U → Prop, (∀ᵐ x ∂J0, q (pairFrom U z x)) → ∀ᵐ ω ∂J, q ω :=
    fun q h => (pairFrom U z).measurableEmbedding.ae_map_iff.2 h
  refine ⟨J, ⟨?_, by rw [hseen]; exact hJ0⟩, ?_, hE, fun V hV => ⟨hex V hV, fun K hK =>
    (hloc V hV).1.unique hK (hex V hV)⟩, fun J' hJ' => ?_, fun i τ hτ => ?_, ?_, ?_⟩
  · rw [← coe_pairFrom_symm]
    exact (pairFrom U z).symm.measurable.aemeasurable
  · have hmc : ContinuousOn m (points U) := fun w hw =>
      (hm w hw).1.continuousAt.continuousWithinAt
    have hml : LocallyIntegrableOn m (points U) := hmc.locallyIntegrableOn U.isOpen.measurableSet
    have hm'l : LocallyIntegrableOn m' (points D) := Lib.N22_1Fin.locallyIntegrableOn_of_proper hD
    have hV := (hex _ (hE.1 0).1).1
    have hpm : Measurable fun x : MaxPair D => (x.1 0, x.2) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
    have hsnd : (exitJoint p m' (exhauster D 0) D).map Prod.snd = J0.map Prod.snd := by
      rw [← (hlaw 0).2, Measure.map_map measurable_snd hpm]
      rfl
    have h0 : J0.map Prod.snd = gffLaw D m' := by
      rw [← hsnd]
      exact Lib.N27_4.link_gff_law hD.1.2 hm'l hV
    have h1 : (gffLaw U m).map (moveField D z 0) = gffLaw D m' := by
      have h := Lib.N28_2Fin.moveField_law (z := z) (c := 0) hG hmc
      simpa only [add_zero] using h
    have h2 : J.map Prod.snd = gffLaw U m := by
      have e : J.map Prod.snd = (J0.map Prod.snd).map (fieldFrom U z) := by
        rw [hJ, Measure.map_map measurable_snd (pairFrom U z).measurable,
          Measure.map_map (fieldFrom U z).measurable measurable_snd]
        rfl
      rw [e, h0, ← h1]
      exact (fieldFrom U z).map_map_symm
    refine Lib.N22_1Fin.gff_map hml (Lib.N25_2.gff_gffLaw hG.2 hml)
      ((Measure.isProbabilityMeasure_map_iff (pairFrom U z).measurable.aemeasurable).2 hprob)
      measurable_snd ?_
    rw [h2, Measure.map_id]
  · have h1 : J'.map (seenFromIn U z) = J0 := huniq _ hJ'.2
    rw [← coe_pairFrom_symm] at h1
    rw [hJ, ← h1]
    exact ((pairFrom U z).map_map_symm).symm
  · have hVi := (hE.1 i).1
    exact ⟨(hloc _ hVi).2.1 τ hτ, local_of_exit hD hVi (hlaw i) (hex _ hVi) hτ⟩
  · refine haeJ _ ?_
    have hord : ∀ᵐ x ∂J0, ∀ i, (x.1 i).ordinaryTo ((x.1 i).exitTime (exhauster D i)) := by
      refine ae_all_iff.2 fun i => ?_
      have h := (n23_1 p hp hq).2.1 D (exhauster D i) m' hD (hE.1 i).1
      rw [← (hlaw i).2] at h
      exact ae_of_ae_map (hlaw i).1 h
    have hdi := dichotomyMaximal p D m' hp hq hD (exhauster D) hE J0 hJ0
    have hesc := n37_1 p D m' hk hp hD
    rw [hmaxeq] at hesc
    filter_upwards [hord, hdi, hesc] with x h1 h2 h3
    exact ⟨fun i => ⟨h1 i, h2 i⟩, h3⟩
  · have h := (h28 D m' hD).1
    unfold ProperGraph at h
    rw [hmaxeq] at h
    obtain ⟨-, F, hF, hFJ⟩ := h
    have hred : Measurable fun x : Ray × Fld U => reduceField p.r x.2 :=
      (measurable_reduceField U p.r).comp measurable_snd
    refine ⟨hred.aemeasurable,
      F ∘ redFrom U z p.r, hF.comp (measurable_redFrom U z p.r), haeJ _ ?_⟩
    filter_upwards [hFJ] with x hx
    have h1 := congrArg Prod.snd (seen_pairFrom U z x)
    show F (reduceField p.r (moveField (around U z) z 0 (pairFrom U z x).2)) = Ray.code D x.1
    rw [show moveField (around U z) z 0 (pairFrom U z x).2 = x.2 from h1]
    exact hx

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.flowLine_domain
