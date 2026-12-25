import IGBlueprint.Lib.PrintedIV1_1
import IGBlueprint.Lib.N34_3_PlaneShift
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N21_3Markless
import IGBlueprint.Lib.N22_1PlaneSplit
import IGBlueprint.S20
import IGBlueprint.S21Entrance
import IGBlueprint.S28Graph
import IGBlueprint.S56Circle

/-!
# Theorems 1.1, 1.4 and 1.6 of arXiv 1302.4738 in the whole plane

**Uniqueness is narrower than in print.** It is uniqueness among couplings whose path is an
admissible, normalised capacity trace with coherent marks (`PlanePrescription`). The paper speaks
of a random path.

The path is stored from `0`; the path from `z` is `η + z`. No crossing is part of `ordinaryTo`.

This file states Theorem 1.6 **in part**: the whole plane only. For a proper domain see `counter_domain`:
there the law of the field given the path is stated as a mixture and not as one Gaussian law. For `κ′ = 6`,
`α = -2χ`, `β = 0` in the disk a pairing of the field is not normal given the path (`n26_5`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib
open IGBlueprint.Lib.N34_3 (moveRed moveField_zero_apply mass_tpush measurable_moveRed
  wpField_map_moveRed)

/-- The same for the whole-plane field modulo `r`. `K` is a local set of `h`: there is a random
distribution `M`, harmonic off `K`, in some record `G` which also sees `K`, such that given `G` the
field is `M` plus a zero-boundary field off `K`. -/
def LocalSetMod {Ω : Type} [mΩ : MeasurableSpace Ω] {r : ℝ} (P : Measure Ω) (h : Ω → WPField r)
    (K : Ω → Set ℂ) : Prop :=
  ∃ (G : MeasurableSpace Ω) (M : Ω → PlaneField), G ≤ mΩ ∧
    letI := mΩ
    (∀ V : Set ℂ, IsOpen V → Known P G {ω | (K ω ∩ V).Nonempty}) ∧
    (∀ᵐ ω ∂P, HarmonicDist (M ω) (K ω)ᶜ) ∧
    ModGreenGiven P G h M (fun ω => (K ω)ᶜ)

/-- The ray is stored with its start at `0`; the field seen from the start `z`. -/
def seenFrom (p : Seed) (z : ℂ) (x : PlanePair p) : PlanePair p := (x.1, moveRed p.r z x.2)

/-- A coupling of the whole-plane field and the flow line from `z`. -/
def PlaneAt (p : Seed) (z : ℂ) (J : Measure (PlanePair p)) : Prop :=
  AEMeasurable (seenFrom p z) J ∧ PlanePrescription p (J.map (seenFrom p z))

/-- The change of sign of the whole-plane field modulo `r`. -/
def negRed (r : ℝ) (q : WPField r) : WPField r := reduceField r (-q.rep)

def flip (p : Seed) (x : PlanePair p) : PlanePair p := (x.1, negRed p.r x.2)

/-- A coupling of the whole-plane field `h` and the counterflow line from `z`: the seed reads
`-h`. -/
def CounterAt (p : Seed) (z : ℂ) (J : Measure (PlanePair p)) : Prop :=
  AEMeasurable (flip p) J ∧ PlaneAt p z (J.map (flip p))

/-! ## Translation and change of sign of the field modulo `r` -/

private theorem tpush_apply (w : ℂ) (φ : Test ⊤) (y : ℂ) : PlaneTurn.tpush w φ y = φ (y - w) := by
  have h := PlaneTurn.tpush_add w φ (y - w)
  rwa [sub_add_cancel] at h

private theorem tpush_cancel (w : ℂ) (φ : Test ⊤) :
    PlaneTurn.tpush (-w) (PlaneTurn.tpush w φ) = φ := by
  ext y
  rw [tpush_apply, tpush_apply]
  congr 1
  ring

private theorem moveRed_moveRed {r : ℝ} (hr : 0 < r) (w : ℂ) (q : WPField r) :
    moveRed r w (moveRed r (-w) q) = q := by
  set g := moveField ⊤ (-w) 0 q.rep with hg
  set j : ℤ := -⌊g (unitTest ⊤) / r⌋ with hj
  have h1 : (moveRed r (-w) q).rep = shift g (j * r) := by
    change (reduceField r g).rep = _
    rw [N21_2.rep_reduce hr]
    simp [N21_2.canon, hj]
  have h2 : moveField ⊤ w 0 (shift g (j * r)) = shift q.rep (j * r) := by
    refine DFunLike.ext _ _ fun φ => ?_
    rw [moveField_zero_apply, N21_2.shift_apply, N21_2.shift_apply, hg, moveField_zero_apply,
      tpush_cancel, mass_tpush]
  change reduceField r (moveField ⊤ w 0 (moveRed r (-w) q).rep) = q
  rw [h1, h2]
  exact ((Quot.sound ⟨j, rfl⟩ :
    reduceField r q.rep = reduceField r (shift q.rep (j * r))).symm).trans
    (N21_2.reduce_rep hr q)

private theorem measurable_negRed {r : ℝ} (hr : 0 < r) : Measurable (negRed r) := by
  have hneg : Measurable fun g : Fld ⊤ => -g :=
    LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => (LQGMetric.GFFInv.measurable_pair φ).neg
  exact (N21_2.measurable_reduce r).comp (hneg.comp (N21_2.measurable_rep hr))

private theorem negRed_negRed {r : ℝ} (hr : 0 < r) (q : WPField r) : negRed r (negRed r q) = q := by
  set j : ℤ := -⌊(-q.rep) (unitTest ⊤) / r⌋ with hj
  have h1 : (negRed r q).rep = shift (-q.rep) (j * r) := by
    change (reduceField r (-q.rep)).rep = _
    rw [N21_2.rep_reduce hr]
    simp [N21_2.canon, hj]
  have h2 : -shift (-q.rep) (j * r) = shift q.rep ((-j : ℤ) * r) := by
    refine DFunLike.ext _ _ fun φ => ?_
    change -(shift (-q.rep) (j * r) φ) = shift q.rep ((-j : ℤ) * r) φ
    rw [N21_2.shift_apply, N21_2.shift_apply]
    change -(-(q.rep φ) + j * r * mass φ) = q.rep φ + ((-j : ℤ) : ℝ) * r * mass φ
    push_cast
    ring
  change reduceField r (-(negRed r q).rep) = q
  rw [h1, h2]
  exact ((Quot.sound ⟨-j, rfl⟩ :
    reduceField r q.rep = reduceField r (shift q.rep ((-j : ℤ) * r))).symm).trans
    (N21_2.reduce_rep hr q)

private theorem character_negRed {r : ℝ} (hr : 0 < r) {φ : Test ⊤} (hφ : resonant r φ)
    (q : WPField r) : (negRed r q).character φ = starRingEnd ℂ (q.character φ) := by
  rw [negRed, N21_2.character_reduce hr hφ]
  change cis (-(q.rep φ)) = starRingEnd ℂ (cis (q.rep φ))
  rw [cis, cis, ← Complex.exp_conj]
  simp

private theorem wpField_map_negRed {r : ℝ} (hr : 0 < r) :
    (wpField r).map (negRed r) = wpField r := by
  have hW : IsWPField (wpField r) := Classical.epsilon_spec (N21_2.exists_isWPField hr)
  have := hW.1
  have hm := measurable_negRed hr
  refine N21_2.isWPField_unique hr
    ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun φ hφ => ?_⟩ hW
  rw [integral_map hm.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  simp only [character_negRed hr hφ]
  rw [integral_conj, hW.2 _ hφ]
  split_ifs
  · rw [charGaussian, ← Complex.exp_conj]
    simp [map_ofNat]
  · exact map_zero _

/-! ## Conditional expectations and events under a change of variables -/

private theorem condExp_comap_transport {Ω Ω' E : Type} [mΩ : MeasurableSpace Ω]
    (m : MeasurableSpace Ω') [mΩ' : MeasurableSpace Ω'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Ω'} (hS : Measurable S)
    (hm : m ≤ mΩ') {f k : Ω' → E} (hf : Integrable f (μ.map S))
    (h : condExp m (μ.map S) f =ᵐ[μ.map S] k) :
    condExp (m.comap S) μ (f ∘ S) =ᵐ[μ] k ∘ S := by
  have hle : m.comap S ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hS.comap_le
  have hint : Integrable ((condExp m (μ.map S) f) ∘ S) μ :=
    integrable_condExp.comp_measurable hS
  have hsm : StronglyMeasurable[m.comap S] ((condExp m (μ.map S) f) ∘ S) :=
    stronglyMeasurable_condExp.comp_measurable (comap_measurable S)
  have e : (condExp m (μ.map S) f) ∘ S =ᵐ[μ] condExp (m.comap S) μ (f ∘ S) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle (hf.comp_measurable hS)
      (fun _ _ _ => hint.integrableOn) (fun s hs _ => ?_) hsm.aestronglyMeasurable
    obtain ⟨t, ht, rfl⟩ := hs
    change ∫ x in S ⁻¹' t, (condExp m (μ.map S) f) (S x) ∂μ = ∫ x in S ⁻¹' t, f (S x) ∂μ
    rw [← setIntegral_map (hm _ ht)
        (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable hS.aemeasurable,
      ← setIntegral_map (hm _ ht) hf.aestronglyMeasurable hS.aemeasurable]
    exact setIntegral_condExp hm hf ht
  exact e.symm.trans (ae_of_ae_map hS.aemeasurable h)

private theorem known_comap_transport {Ω Ω' : Type} [MeasurableSpace Ω] {m : MeasurableSpace Ω'}
    [MeasurableSpace Ω'] {μ : Measure Ω} {S : Ω → Ω'} (hS : Measurable S) {A : Set Ω'}
    (h : Known (μ.map S) m A) : Known μ (m.comap S) (S ⁻¹' A) := by
  obtain ⟨B, hB, hAB⟩ := h
  exact ⟨S ⁻¹' B, ⟨B, hB, rfl⟩, ae_of_ae_map hS.aemeasurable hAB⟩

/-! ## Which open sets the stopped trace meets -/

private theorem hit_iff {η : ℝ → ℂ} (hη : ∀ T, ContinuousOn η (Iic T)) (t : ℝ) {V : Set ℂ}
    (hV : IsOpen V) (z : ℂ) :
    ((fun w => w + z) '' insert 0 (η '' Iic t) ∩ V).Nonempty ↔
      z ∈ V ∨ ∃ q : ℚ, η (min (q : ℝ) t) + z ∈ V := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hw⟩
    rcases hv with rfl | ⟨s, hs, rfl⟩
    · exact Or.inl (by simpa using hw)
    · right
      have h1 : (fun u => η u + z) ⁻¹' V ∈ 𝓝[Iic t] s :=
        ((hη t).add continuousOn_const s hs) (hV.mem_nhds hw)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self s hδ)
      have hqt : (q : ℝ) ≤ t := hq2.le.trans hs
      refine ⟨q, ?_⟩
      rw [min_eq_left hqt]
      refine hball ⟨?_, hqt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  · rintro (h | ⟨q, h⟩)
    · exact ⟨0 + z, ⟨0, mem_insert _ _, rfl⟩, by rwa [zero_add]⟩
    · exact ⟨_, ⟨_, mem_insert_of_mem _ ⟨_, min_le_right (q : ℝ) t, rfl⟩, rfl⟩, h⟩

private theorem continuous_of_Iic {X : Type} [TopologicalSpace X] {f : ℝ → X}
    (h : ∀ T, ContinuousOn f (Iic T)) : Continuous f :=
  continuous_iff_continuousAt.2 fun t => (h (t + 1)).continuousAt (Iic_mem_nhds (by linarith))

/-- Under the law of the ray, its paths are continuous and leave `0`. -/
private theorem ae_path {p : Seed} (hp : p.good) :
    ∀ᵐ a ∂p.rayLaw, (∀ T, ContinuousOn a.η (Iic T)) ∧ Tendsto a.η atBot (𝓝 0) ∧
      a ∈ N20_0.planeCont := by
  filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1] with a ha
  exact ⟨fun T => (ha.1 T).2.2.1, (ha.1 0).1,
    ⟨continuous_of_Iic fun T => (ha.1 T).2.1, continuous_of_Iic fun T => (ha.1 T).2.2.1⟩, ha.2.1⟩

/-- The events "the trace stopped at `τ` meets `V - z`" are known from the record of the ray. -/
private theorem known_hit {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hfst : J.map Prod.fst = p.rayLaw) {τ : PlaneRay → ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) (z : ℂ) {V : Set ℂ} (hV : IsOpen V) :
    Known J (readSigma J fun x : PlanePair p => x.1.record p.ρ (τ x.1))
      {y | ((fun w => w + z) '' y.1.trace (τ y.1) ∩ V).Nonempty} := by
  set H := fun x : PlanePair p => x.1.record p.ρ (τ x.1) with hHdef
  have hpath := ae_path hp
  have hH : AEMeasurable H J := by
    have hg := N20_0.aemeasurable_plane_record (hpath.mono fun a ha => ha.2.2) hτ.1 p.ρ
    rw [← hfst] at hg
    exact hg.comp_measurable measurable_fst
  set C := {r : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord | z ∈ V ∨ ∃ q : ℚ, (r.2.1 q).2.2 + z ∈ V}
  have hC : MeasurableSet C := by
    have e : C = {_r | z ∈ V} ∪ ⋃ q : ℚ, {r | (r.2.1 q).2.2 + z ∈ V} := by
      ext r
      simp [C]
    rw [e]
    refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun q => ?_)
    exact (((measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply (q : ℝ)).comp
      (measurable_fst.comp measurable_snd)))).add_const z) hV.measurableSet)
  have hiff : ∀ᵐ y ∂J, (y ∈ hH.mk H ⁻¹' C ↔ H y ∈ C) := by
    filter_upwards [hH.ae_eq_mk] with y hy
    rw [mem_preimage, ← hy]
  have hB : MeasurableSet[readSigma J H] (hH.mk H ⁻¹' C) :=
    MeasurableSpace.measurableSet_generateFrom ⟨hH.measurable_mk hC, H ⁻¹' C, ⟨C, hC, rfl⟩, hiff⟩
  refine ⟨_, hB, ?_⟩
  have hc : ∀ᵐ y ∂J, ∀ T, ContinuousOn y.1.η (Iic T) := by
    refine ae_of_ae_map (p := fun a : PlaneRay => ∀ T, ContinuousOn a.η (Iic T))
      measurable_fst.aemeasurable ?_
    rw [hfst]
    exact hpath.mono fun a ha => ha.1
  filter_upwards [hiff, hc] with y h1 h2
  rw [h1]
  exact hit_iff h2 (τ y.1) hV z

/-! ## Translation of the conditional law -/

private theorem represents_move {g : ℂ → ℝ} {A B : Set ℂ} {M : Fld ⊤} (z : ℂ)
    (hAB : ∀ y, y + z ∈ B → y ∈ A) (h : Represents M A g) :
    Represents (moveField ⊤ (-z) 0 M) B (fun w => g (w + -z)) := by
  intro φ hφ
  have e : ∀ y, PlaneTurn.tpush (-z) φ y = φ (y + z) := fun y => by
    rw [tpush_apply, sub_neg_eq_add]
  have hs : tsupport (PlaneTurn.tpush (-z) φ) ⊆ A := by
    intro y hy
    refine hAB y (hφ ?_)
    have e' : (PlaneTurn.tpush (-z) φ : ℂ → ℝ) = (φ : ℂ → ℝ) ∘ (fun y => y + z) := funext e
    rw [e'] at hy
    exact tsupport_comp_subset_preimage _
      (continuous_id.add continuous_const : Continuous fun w : ℂ => w + z) hy
  rw [moveField_zero_apply, h _ hs, ← integral_add_right_eq_self (fun w => g (w + -z) * φ w) z]
  simp only [e, add_neg_cancel_right]

private theorem greenCov_move (z : ℂ) {A : Set ℂ} (hA : IsOpen A) (φ : Test ⊤) :
    greenCov ((fun w => w + -z) ⁻¹' A) φ φ
      = greenCov A (PlaneTurn.tpush (-z) φ) (PlaneTurn.tpush (-z) φ) := by
  have hB : IsOpen ((fun w => w + -z) ⁻¹' A) := hA.preimage (continuous_id.add continuous_const)
  have hg : SupercriticalConformalCovariance.IsConformalBijection (fun w => w + z) A
      ((fun w => w + -z) ⁻¹' A) := by
    refine ⟨(differentiable_id.add_const z).differentiableOn, fun w hw => ?_,
      fun _ _ _ _ h => add_right_cancel h, fun w hw => ⟨w + -z, hw, by ring⟩⟩
    change w + z + -z ∈ A
    rwa [add_neg_cancel_right]
  have h := N21_1Pair.covariance_conformal_subdomain (U := ⊤) (V := ⊤) (O := ⟨A, hA⟩)
    (Q := ⟨_, hB⟩) (PlaneTurn.bij_translate z) (fun w _ => by
      rw [N24_5.coe_top_window]
      exact mem_univ w) hg (PlaneTurn.tpush (-z) φ) (PlaneTurn.tpush (-z) φ)
  have e : PlaneTurn.tpush z (PlaneTurn.tpush (-z) φ) = φ := by
    have := tpush_cancel (-z) φ
    rwa [neg_neg] at this
  change greenCov _ (PlaneTurn.tpush z (PlaneTurn.tpush (-z) φ))
    (PlaneTurn.tpush z (PlaneTurn.tpush (-z) φ)) = _ at h
  rwa [e] at h

/-- The stopped trace of the ray seen from `z` is a local set of the translated coupling. -/
private theorem local_move {p : Seed} (hp : p.good) (z : ℂ) {J₀ J : Measure (PlanePair p)}
    (hfst : J₀.map Prod.fst = p.rayLaw) (hP : PlanePrescription p J₀) (hJ : IsProbabilityMeasure J)
    (hS : Measurable (seenFrom p z)) (hJS : J.map (seenFrom p z) = J₀) (τ : PlaneRay → ℝ)
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    LocalSetMod J Prod.snd (fun x => (fun w => w + z) '' x.1.trace (τ x.1)) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨M₀, hM₀, hG⟩ := hP.2.2.2 τ (by rw [hfst]; exact hτ)
  set H := fun x : PlanePair p => x.1.record p.ρ (τ x.1) with hH
  have hle₀ : readSigma J₀ H ≤ (inferInstance : MeasurableSpace (PlanePair p)) :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hmv : Measurable (moveField (U := ⊤) ⊤ (-z) 0) :=
    N25_1.measurable_moveField (-z) 0 fun _ _ => by
      change _ ∈ ((⊤ : Window) : Set ℂ)
      rw [N24_5.coe_top_window]
      exact mem_univ _
  have hcl : ∀ᵐ x ∂J, IsClosed (x.1.trace (τ x.1)) := by
    have h1 : ∀ᵐ x ∂J₀, IsClosed (x.1.trace (τ x.1)) := by
      have h2 : ∀ᵐ a ∂p.rayLaw, ∀ t, IsClosed (a.trace t) :=
        (ae_path hp).mono fun a ha t => N21_3.isClosed_trace a t ha.2.1 (ha.1 t)
      rw [← hfst] at h2
      exact (ae_of_ae_map measurable_fst.aemeasurable h2).mono fun x hx => hx _
    rw [← hJS] at h1
    exact ae_of_ae_map (p := fun y : PlanePair p => IsClosed (y.1.trace (τ y.1))) hS.aemeasurable h1
  have hcompl : ∀ x : PlanePair p, ((fun w => w + z) '' x.1.trace (τ x.1))ᶜ
      = (fun w => w + -z) ⁻¹' (x.1.trace (τ x.1))ᶜ := fun x => by
    rw [image_add_right, preimage_compl]
  refine ⟨(readSigma J₀ H).comap (seenFrom p z),
    fun x => moveField ⊤ (-z) 0 (M₀ (seenFrom p z x)),
    (MeasurableSpace.comap_mono hle₀).trans hS.comap_le, fun V hV => ?_, ?_, ?_, fun B hB => ?_,
    fun φ hφ => ?_⟩
  · refine known_comap_transport hS (μ := J) (m := readSigma J₀ H) (A := {y |
      ((fun w => w + z) '' y.1.trace (τ y.1) ∩ V).Nonempty}) ?_
    rw [hJS]
    exact known_hit hp hfst hτ z hV
  · rw [← hJS] at hM₀
    filter_upwards [ae_of_ae_map hS.aemeasurable hM₀] with x hx
    obtain ⟨hb, n, hrep⟩ := hx
    refine ⟨fun w => x.1.mean p (τ x.1) (w + -z) + n * p.r, fun w hw => ?_, ?_⟩
    · have hw' : w + -z ∈ x.1.outside (τ x.1) := by
        rw [hcompl] at hw
        exact hw
      exact N25_2.harmonicAt_comp_add (g := fun y => x.1.mean p (τ x.1) y + n * p.r)
        ((hb.1 _ hw').add (InnerProductSpace.harmonicAt_const _))
    · refine represents_move (g := fun y => x.1.mean p (τ x.1) y + n * p.r) z (fun y hy => ?_) hrep
      exact fun h => hy ⟨y, h, rfl⟩
  · have h := hG.1
    rw [← hJS] at h
    exact hmv.comp_aemeasurable (h.comp_measurable hS)
  · refine known_comap_transport hS (μ := J) (m := readSigma J₀ H)
      (A := M₀ ⁻¹' (moveField (U := ⊤) ⊤ (-z) 0 ⁻¹' B)) ?_
    rw [hJS]
    exact hG.2.1 _ (hmv hB)
  · set ψ := PlaneTurn.tpush (-z) φ with hψdef
    have hψ : resonant p.r ψ := by
      unfold resonant at hφ ⊢
      rwa [hψdef, mass_tpush]
    have hchar : ∀ x : PlanePair p, (seenFrom p z x).2.character ψ = x.2.character φ := fun x => by
      change (reduceField p.r (moveField ⊤ z 0 x.2.rep)).character ψ = cis (x.2.rep φ)
      rw [N21_2.character_reduce hr hψ, moveField_zero_apply]
      have e : PlaneTurn.tpush z ψ = φ := by
        have := tpush_cancel (-z) φ
        rwa [neg_neg] at this
      rw [e]
    have := hP.1
    have hf : Integrable (fun y : PlanePair p => y.2.character ψ) (J.map (seenFrom p z)) := by
      rw [hJS]
      refine Integrable.of_bound ((N21_2.measurable_character hr hψ).comp
        measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
      change ‖cis (y.2.rep ψ)‖ ≤ 1
      rw [cis, Complex.norm_exp_ofReal_mul_I]
    have h0 := hG.2.2 ψ hψ
    have h1 := condExp_comap_transport (readSigma J₀ H) hS (μ := J) hle₀ hf
      (k := fun y => charGaussian (M₀ y ψ) (greenCov (y.1.outside (τ y.1)) ψ ψ))
      (by rw [hJS]; exact h0)
    have e1 : (fun y : PlanePair p => y.2.character ψ) ∘ seenFrom p z
        = fun x => x.2.character φ := funext hchar
    rw [e1] at h1
    refine h1.trans ?_
    filter_upwards [hcl] with x hx
    change charGaussian (M₀ (seenFrom p z x) ψ) (greenCov (x.1.trace (τ x.1))ᶜ ψ ψ)
      = charGaussian (moveField ⊤ (-z) 0 (M₀ (seenFrom p z x)) φ)
        (greenCov ((fun w => w + z) '' x.1.trace (τ x.1))ᶜ φ φ)
    rw [moveField_zero_apply, hcompl, greenCov_move z hx.isOpen_compl]

/-! ## The whole-plane coupling for one seed -/

private theorem plane_coupling (p : Seed) (hp : p.good) (z : ℂ) :
    ∃ J : Measure (PlanePair p), PlaneAt p z J ∧
      J.map Prod.snd = wpField p.r ∧
      J.map Prod.fst = p.rayLaw ∧ PlaneLaw p.q p.ρ p.μ p.rayLaw ∧
      (∀ J', PlaneAt p z J' → J'.map (markless p) = J.map (markless p)) ∧
      (∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
        LocalSetMod J Prod.snd (fun x => (fun w => w+z) '' x.1.trace (τ x.1))) ∧
      (PlaneGraph p → Recovers J Prod.snd (PlaneRay.path ∘ Prod.fst)) := by
  have hr := N21_2.seed_r_pos hp
  have hK : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  set J₀ := entrance p with hJ₀
  have hfst : J₀.map Prod.fst = p.rayLaw := hK.1.1
  have hsnd : J₀.map Prod.snd = wpField p.r := hK.1.2
  have hP : PlanePrescription p J₀ := hK.2.1
  have := hP.1
  set S := seenFrom p z with hSdef
  set T : PlanePair p → PlanePair p := fun x => (x.1, moveRed p.r (-z) x.2) with hTdef
  have hS : Measurable S := measurable_fst.prodMk ((measurable_moveRed hr z).comp measurable_snd)
  have hT : Measurable T :=
    measurable_fst.prodMk ((measurable_moveRed hr (-z)).comp measurable_snd)
  have hST : S ∘ T = id := funext fun y => Prod.ext rfl (moveRed_moveRed hr z _)
  have hTS : T ∘ S = id := funext fun x => Prod.ext rfl (by
    have := moveRed_moveRed hr (-z) x.2
    rwa [neg_neg] at this)
  set J := J₀.map T with hJdef
  have hJS : J.map S = J₀ := by rw [hJdef, Measure.map_map hS hT, hST, Measure.map_id]
  have hJprob : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hml := N21_3Fin.measurable_markless p
  refine ⟨J, ⟨hS.aemeasurable, ?_⟩, ?_, ?_, ?_, fun J' hJ' => ?_, fun τ hτ => ?_, fun hg => ?_⟩
  · rw [← hSdef, hJS]
    exact hP
  · rw [hJdef, Measure.map_map measurable_snd hT]
    change J₀.map (moveRed p.r (-z) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_moveRed hr (-z)) measurable_snd, hsnd,
      wpField_map_moveRed hr]
  · rw [hJdef, Measure.map_map measurable_fst hT]
    exact hfst
  · exact Classical.epsilon_spec (n20_0 p.q p.ρ p.μ hp.1 hp.2).2.2.2.2.1.exists
  · have h : (J'.map S).map (markless p) = J₀.map (markless p) := (n21_3 p hp _ hJ'.2).1
    have e1 : (J'.map S).map T = J' := by
      rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hJ'.1, hTS, Measure.map_id]
    have hcomm : markless p ∘ T = T ∘ markless p := rfl
    calc J'.map (markless p) = ((J'.map S).map T).map (markless p) := by rw [e1]
      _ = ((J'.map S).map (markless p)).map T := by
          rw [Measure.map_map hml hT, hcomm, ← Measure.map_map hT hml]
      _ = (J₀.map (markless p)).map T := by rw [h]
      _ = J.map (markless p) := by
          rw [hJdef, Measure.map_map hT hml, ← hcomm, ← Measure.map_map hml hT]
  · exact local_move hp z hfst hP hJprob hS hJS τ hτ
  · obtain ⟨_, f, hf, he⟩ := hg
    refine ⟨measurable_snd.aemeasurable, f ∘ moveRed p.r z, hf.comp (measurable_moveRed hr z), ?_⟩
    rw [← hJ₀, ← hJS] at he
    exact ae_of_ae_map hS.aemeasurable he

/-! ## The theorems -/

/-- Theorems 1.1 and 1.4 in the whole plane. Uniqueness: of the law of (path without marks, field),
among couplings whose path is an admissible, normalised capacity trace with coherent marks. -/
theorem flowLine_plane (k α β : ℝ) (hk : flowing k) (ha : -chi k < α) (z : ℂ) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧
    ∃ J : Measure (PlanePair p), PlaneAt p z J ∧
      J.map Prod.snd = wpField p.r ∧
      J.map Prod.fst = p.rayLaw ∧ PlaneLaw p.q p.ρ p.μ p.rayLaw ∧
      (∀ J', PlaneAt p z J' → J'.map (markless p) = J.map (markless p)) ∧
      (∀ᵐ x ∂J, ∀ t, x.1.ordinaryTo t ∧ dichotomyTo p x.1 t) ∧
      (∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
        LocalSetMod J Prod.snd (fun x => (fun w => w+z) '' x.1.trace (τ x.1))) ∧
      Recovers J Prod.snd (PlaneRay.path ∘ Prod.fst) := by
  intro p
  obtain ⟨hp, hr, hg, -⟩ := n28_3 k α β hk ha
  obtain ⟨J, h1, h2, h3, h4, h5, h6, h7⟩ := plane_coupling p hp z
  refine ⟨hp, hr, J, h1, h2, h3, h4, h5, ?_, h6, h7 hg⟩
  have hq : p.q < 4 := hk.2
  have hae : ∀ᵐ e ∂p.rayLaw, ∀ t, e.ordinaryTo t ∧ dichotomyTo p e t := by
    filter_upwards [(n23_1 p hp hq).1, dichotomyPlane p hp hq] with e h1 h2 t
    exact ⟨h1 t, h2 t⟩
  rw [← h3] at hae
  exact ae_of_ae_map measurable_fst.aemeasurable hae

/-- Theorem 1.6: the counterflow seed is the flow seed of the other sign, run on `-h`. -/
theorem counter_eq_flow (K α β : ℝ) : Seed.counter K α β = Seed.flow K (-α) (-β) := by
  simp only [Seed.counter, Seed.flow]
  congr 1
  ring

private theorem counter_good {K α β : ℝ} (hK : 4 < K) (ha : α < chi K) :
    (Seed.counter K α β).good := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (by linarith)
  have h1 : chi K * Real.sqrt K = 2 - K / 2 := by
    change (2 / Real.sqrt K - Real.sqrt K / 2) * Real.sqrt K = _
    rw [sub_mul, div_mul_cancel₀ _ hs.ne', div_mul_eq_mul_div, hsq]
  have h2 : α * Real.sqrt K < 2 - K / 2 := h1 ▸ mul_lt_mul_of_pos_right ha hs
  have h3 : fullTurn * α / lam K = 2 * (α * Real.sqrt K) := by
    change 2 * Real.pi * α / (Real.pi / Real.sqrt K) = _
    field_simp
  refine ⟨show 0 < K by linarith, show -2 < 2 - K - fullTurn * α / lam K from ?_⟩
  rw [h3]
  linarith

/-- Theorem 1.6, **in part**: the whole plane only; for a proper domain see `counter_domain`. Uniqueness
is narrowed as in `flowLine_plane`. For `β ≠ 0` the law clause says more than print. -/
theorem counter_plane (K α β : ℝ) (hK : 4 < K) (ha : α < chi K) (z : ℂ) :
    let p := Seed.counter K α β
    p.good ∧ ∃ J : Measure (PlanePair p), CounterAt p z J ∧
      J.map Prod.snd = wpField p.r ∧ J.map Prod.fst = p.rayLaw ∧ PlaneLaw p.q p.ρ p.μ p.rayLaw ∧
      (∀ J', CounterAt p z J' → J'.map (markless p) = J.map (markless p)) ∧
      (α ≤ -3*chi (dual K)/2 → Recovers J Prod.snd (PlaneRay.path ∘ Prod.fst)) := by
  intro p
  have hp : p.good := counter_good hK ha
  have hr := N21_2.seed_r_pos hp
  obtain ⟨Jz, h1, h2, h3, h4, h5, -, h7⟩ := plane_coupling p hp z
  have hF : Measurable (flip p) :=
    measurable_fst.prodMk ((measurable_negRed hr).comp measurable_snd)
  have hFF : flip p ∘ flip p = id := funext fun x => Prod.ext rfl (negRed_negRed hr x.2)
  have hml := N21_3Fin.measurable_markless p
  have hcomm : markless p ∘ flip p = flip p ∘ markless p := rfl
  set J := Jz.map (flip p) with hJ
  have hback : J.map (flip p) = Jz := by rw [hJ, Measure.map_map hF hF, hFF, Measure.map_id]
  refine ⟨hp, J, ⟨hF.aemeasurable, hback.symm ▸ h1⟩, ?_, ?_, h4, fun J' hJ' => ?_, fun hα => ?_⟩
  · rw [hJ, Measure.map_map measurable_snd hF]
    change Jz.map (negRed p.r ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_negRed hr) measurable_snd, h2, wpField_map_negRed hr]
  · rw [hJ, Measure.map_map measurable_fst hF]
    exact h3
  · have h := h5 _ hJ'.2
    have e1 : (J'.map (flip p)).map (flip p) = J' := by
      rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hJ'.1, hFF, Measure.map_id]
    calc J'.map (markless p) = ((J'.map (flip p)).map (flip p)).map (markless p) := by rw [e1]
      _ = ((J'.map (flip p)).map (markless p)).map (flip p) := by
          rw [Measure.map_map hml hF, hcomm, ← Measure.map_map hF hml]
      _ = (Jz.map (markless p)).map (flip p) := by rw [h]
      _ = J.map (markless p) := by
          rw [hJ, Measure.map_map hF hml, ← hcomm, ← Measure.map_map hml hF]
  · obtain ⟨-, -, -, -, hg, -⟩ := n56_5 K α β hK hα
    obtain ⟨-, f, hf, he⟩ := h7 hg
    refine ⟨measurable_snd.aemeasurable, f ∘ negRed p.r, hf.comp (measurable_negRed hr), ?_⟩
    rw [← hback] at he
    exact ae_of_ae_map hF.aemeasurable he

end IGBlueprint.PrintedIV
