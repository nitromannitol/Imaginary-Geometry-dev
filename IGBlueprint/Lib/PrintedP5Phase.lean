import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.PrintedP5PlaneGraph
import IGBlueprint.Lib.PrintedP5PlaneJoint
import IGBlueprint.Lib.N29_16Fin
import IGBlueprint.Lib.PrintedP5StopRead
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N79_1FspShf

/-!
# IG IV, Theorem 1.7, whole plane: what one line and two lines have in common

Write `P0 = 2πχ` and `r = 2π(χ+α)`, let `h` be the field modulo `r`, `ζ` the phase, and
`g = modField P0 h ζ` the field `h + ζ` modulo `P0`. The statements on lines of `h` follow from the
core for `g` with: one map for all angles (`exists_phase_line`), the law of `g` (`modField_law`), the
character of `h` given less than `g` (`condExp_modField`), and the constant on the lines
(`exists_constants`, `offOuter_shift`, `offLine_const`, `charGaussian_const`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5.PhaseCommon

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_16Fin

/-- The field `h + z`, known modulo `P0`, as a field: the chosen representative. -/
def modField (P0 : ℝ) (h : Fld ⊤) (z : ℝ) : Fld ⊤ := (reduceField P0 (shift h z)).rep

/-- The only background in the whole plane which fits `p` is the plane modulo `r`. -/
theorem plane_of_top {b : Background} {p : Seed} (hb : b.fits p) (hU : b.U = ⊤) : b = Background.plane p.r := by
  obtain ⟨hv, -, hgauge⟩ := hb
  have hg := hgauge hU
  clear hgauge
  rcases hv with ⟨-, hne, -⟩ | ⟨-, hm, -⟩
  · exact absurd hU hne
  · obtain ⟨U, m, g⟩ := b
    simp only at hU hm hg
    subst hU hm hg
    rfl

/-! ### The lines -/

/-- A line of `h + z` modulo `2πχ` at the angle `v` is a line of `h` at the angle `v + z`. -/
theorem continuation_modField {p : Seed} (hp : p.good) (hk : p.q < 4) {a : OffRay} {u : ℂ} {v z : ℝ} {h : Fld ⊤} :
    a.continuation p u v (modField (period p.q) h z) ↔ a.continuation p u (v + z) h := by
  have hf := flowing_of hp hk
  have hP : 0 < period p.q := Lib.N29_16Fin.period_pos hf
  obtain ⟨j, hj⟩ : ∃ j : ℤ, modField (period p.q) h z = shift h (z + j * period p.q) := by
    refine ⟨-⌊(shift h z : Fld ⊤) (unitTest ⊤) / period p.q⌋, ?_⟩
    unfold modField
    rw [N21_2.rep_reduce hP]
    unfold N21_2.canon
    rw [shift_shift_plane]
  have e : z + (j : ℝ) * period p.q + v = v + z + j * (sd p.q).r := by
    rw [N34_4.flow_r_period hf.1]
    ring
  rw [hj, ← Lib.N29_16Fin.cont_shift, shift_shift_plane, Lib.N29_16Fin.cont_shift, e]
  exact Lib.N29_16Fin.cont_period j

private lemma measurable_modField {P0 : ℝ} (hP0 : 0 < P0) :
    Measurable fun q : Fld ⊤ × ℝ => modField P0 q.1 q.2 :=
  (N21_2.measurable_rep hP0).comp ((N21_2.measurable_reduce P0).comp measurable_shift_pair)

private lemma planeP_rep {p : Seed} (hp : p.good) (hk : p.q < 4) :
    (Background.plane (period p.q)).law =
      ((wpField (period p.q)).map fun y => y.rep : Measure (Fld ⊤)) := by
  have hf := flowing_of hp hk
  have h := planeP_law hf
  rwa [show (sd p.q).r = period p.q from N34_4.flow_r_period hf.1] at h

private lemma planeR_rep {p : Seed} (hp : p.good) :
    (Background.plane p.r).law = ((wpField p.r).map fun y => y.rep : Measure (Fld ⊤)) :=
  Lib.N28_3.plane_background_law hp

/-- The law of the field `h + c` modulo `P0` charges no set which the field modulo `P0` does not charge. -/
private lemma null_shift {P0 r : ℝ} (hP0 : 0 < P0) (hr : 0 < r) {μ : Measure ℝ} (hμ : HaarPhases P0 r μ)
    {N : Set (WPField P0)} (hN : MeasurableSet N) (h0 : wpField P0 N = 0) (c : ℝ) :
    ((wpField r).map fun y => y.rep) {g | reduceField P0 (shift g c) ∈ N} = 0 := by
  have hwr : IsWPField (wpField r) := Classical.epsilon_spec (N21_2.exists_isWPField hr)
  have := hwr.1
  have := hμ.1
  have hrep : Measurable fun y : WPField r => y.rep := N21_2.measurable_rep hr
  set ν : Measure (Fld ⊤) := (wpField r).map fun y => y.rep with hν
  have : IsProbabilityMeasure ν := by
    rw [hν]
    exact (Measure.isProbabilityMeasure_map_iff hrep.aemeasurable).2 inferInstance
  have hXm : Measurable fun q : Fld ⊤ × ℝ => reduceField P0 (shift q.1 q.2) :=
    (N21_2.measurable_reduce P0).comp measurable_shift_pair
  have hlaw : (ν.prod μ).map (fun q => reduceField P0 (shift q.1 q.2)) = wpField P0 := by
    refine (mix hP0 hr hμ (ν.prod μ) Prod.fst Prod.snd measurable_fst.aemeasurable ?_
      measurable_snd.aemeasurable ?_ (indepFun_prod measurable_id measurable_id)).2.1
    · show (ν.prod μ).fst = _
      rw [Measure.fst_prod]
    · show (ν.prod μ).snd = _
      rw [Measure.snd_prod]
  set A : ℝ → ℝ≥0∞ := fun z => ν {g | reduceField P0 (shift g z) ∈ N} with hA
  have hAm : Measurable A := measurable_measure_prodMk_right (hXm hN)
  have h1 : ∀ᵐ z ∂μ, A z = 0 := by
    have h2 : (ν.prod μ) ((fun q : Fld ⊤ × ℝ => reduceField P0 (shift q.1 q.2)) ⁻¹' N) = 0 := by
      rw [← Measure.map_apply hXm hN, hlaw, h0]
    rw [Measure.prod_apply_symm (hXm hN), lintegral_eq_zero_iff (measurable_measure_prodMk_right (hXm hN))] at h2
    exact h2
  have hper : ∀ (x : ℝ) (n : ℤ), A (x + n * P0) = A x := by
    intro x n
    refine congrArg ν (Set.ext fun g => ?_)
    show reduceField P0 (shift g (x + n * P0)) ∈ N ↔ reduceField P0 (shift g x) ∈ N
    rw [← shift_shift_plane, reduceField_shift_int]
  have h3 : ∀ k : ℤ, ∀ᵐ z ∂μ, A (z + k * r) = 0 := by
    intro k
    have ham : modHeight P0 (k * r) ∈ generatedPhases P0 r := modHeight_mem_phases hP0 k
    have hm : Measurable fun v => modHeight P0 (v + modHeight P0 (k * r)) := by
      unfold modHeight
      fun_prop
    have h4 : ∀ᵐ z ∂μ.map (fun v => modHeight P0 (v + modHeight P0 (k * r))), A z = 0 := by
      rw [hμ.2.2 _ ham]
      exact h1
    filter_upwards [ae_of_ae_map hm.aemeasurable h4] with z hz
    obtain ⟨m, hm'⟩ := Lib.N29_16Fin.modHeight_spec P0 (k * r)
    obtain ⟨n, hn⟩ := Lib.N29_16Fin.modHeight_spec P0 (z + modHeight P0 (k * r))
    have e : modHeight P0 (z + modHeight P0 (k * r)) = z + k * r + ((m + n : ℤ) : ℝ) * P0 := by
      rw [hn, hm']
      push_cast
      ring
    rwa [e, hper] at hz
  obtain ⟨z0, hz0⟩ := (ae_all_iff.2 h3).exists
  set T : Fld ⊤ → Fld ⊤ := fun g => (reduceField r (shift g (c - z0))).rep with hT
  have hsm : Measurable fun g : Fld ⊤ => shift g (c - z0) :=
    measurable_shift_pair.comp (measurable_id.prodMk measurable_const)
  have hTm : Measurable T := hrep.comp ((N21_2.measurable_reduce r).comp hsm)
  have hTν : ν.map T = ν := by
    set S : WPField r → WPField r := fun y => reduceField r (shift y.rep (c - z0)) with hS
    have hSm : Measurable S := (N21_2.measurable_reduce r).comp (hsm.comp hrep)
    have hSlaw : (wpField r).map S = wpField r := by
      refine N21_2.isWPField_unique hr ⟨(Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 inferInstance,
        fun ψ hψ => ?_⟩ hwr
      rw [integral_map hSm.aemeasurable (N21_2.measurable_character hr hψ).aestronglyMeasurable]
      have h1 : (fun y => (S y).character ψ) = fun y => cis ((c - z0) * mass ψ) * y.character ψ := by
        funext y
        rw [hS]
        dsimp only
        rw [N21_2.character_reduce hr hψ, N21_2.shift_apply, cis_add, mul_comm]
        rfl
      rw [h1, integral_const_mul, hwr.2 ψ hψ]
      split_ifs with h2
      · rw [h2, mul_zero]
        unfold cis
        simp
      · rw [mul_zero]
    have h1 : ν.map T = ((wpField r).map S).map fun y => y.rep := by
      rw [hν, Measure.map_map hTm hrep, Measure.map_map hrep hSm]
      rfl
    rw [h1, hSlaw]
  set j : Fld ⊤ → ℤ := fun g => -⌊(shift g (c - z0) : Fld ⊤) (unitTest ⊤) / r⌋ with hj
  have hTg : ∀ g, T g = shift g (c - z0 + j g * r) := by
    intro g
    rw [hT]
    dsimp only
    rw [N21_2.rep_reduce hr]
    unfold N21_2.canon
    rw [shift_shift_plane]
  have hsub : {g : Fld ⊤ | reduceField P0 (shift g c) ∈ N}
      ⊆ ⋃ k : ℤ, T ⁻¹' {g | reduceField P0 (shift g (z0 + k * r)) ∈ N} := by
    intro g hg
    refine mem_iUnion.2 ⟨-j g, ?_⟩
    show reduceField P0 (shift (T g) (z0 + ((-j g : ℤ) : ℝ) * r)) ∈ N
    have e : c - z0 + j g * r + (z0 + ((-j g : ℤ) : ℝ) * r) = c := by
      push_cast
      ring
    rw [hTg, shift_shift_plane, e]
    exact hg
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  have hm : MeasurableSet {g : Fld ⊤ | reduceField P0 (shift g (z0 + k * r)) ∈ N} :=
    ((N21_2.measurable_reduce P0).comp
      (measurable_shift_pair.comp (measurable_id.prodMk measurable_const))) hN
  rw [(MeasurePreserving.mk hTm hTν).measure_preimage hm.nullMeasurableSet]
  exact hz0 k

/-- **One map for all angles, which at the random angle is the given line of the core.** -/
theorem exists_phase_line {p : Seed} (hp : p.good) (hk : p.q < 4) {u : ℂ} {v : ℝ} {μ : Measure ℝ}
    (hμ : HaarPhases (period p.q) p.r μ) {Fc : Fld ⊤ → OffRay}
    (hF : OffGraph (Background.plane (period p.q)) p u v Fc) :
    ∃ F : Fld ⊤ × ℝ → OffRay, Measurable F ∧
      (∀ v' : ℝ, OffGraph (Background.plane p.r) p u v' (fun h => F (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld ⊤) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h (Background.plane p.r).law → HasLawOn P ζ μ → IndepFun h ζ P →
          ∀ᵐ x ∂P, F (h x, v + ζ x) = Fc (modField (period p.q) (h x) (ζ x)) := by
  have hf := flowing_of hp hk
  have hP : 0 < period p.q := Lib.N29_16Fin.period_pos hf
  have hr : 0 < p.r := Lib.N29_12Fin.r_pos hp
  have hm : Measurable fun x : Fld ⊤ × ℝ => Fc (modField (period p.q) x.1 (x.2 - v)) :=
    hF.1.comp ((measurable_modField hP).comp (measurable_fst.prodMk (measurable_snd.sub_const v)))
  refine ⟨fun x => Fc (modField (period p.q) x.1 (x.2 - v)), hm, fun v' => ?_, ?_⟩
  · refine ⟨hm.comp (measurable_id.prodMk measurable_const), ?_⟩
    have hc : Measurable fun h : Fld ⊤ => modField (period p.q) h (v' - v) :=
      (measurable_modField hP).comp (measurable_id.prodMk measurable_const)
    have hac : ((wpField p.r).map fun y => y.rep : Measure (Fld ⊤)).map
        (fun h => modField (period p.q) h (v' - v))
        ≪ ((wpField (period p.q)).map fun y => y.rep : Measure (Fld ⊤)) := by
      refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
      have hrep : Measurable fun y : WPField (period p.q) => y.rep := N21_2.measurable_rep hP
      rw [Measure.map_apply hrep hS] at h0
      rw [Measure.map_apply hc hS]
      exact null_shift hP hr hμ (hrep hS) h0 (v' - v)
    have h1 : ∀ᵐ f ∂((wpField (period p.q)).map fun y => y.rep : Measure (Fld ⊤)),
        (Fc f).continuation p u v f ∧ ∀ a : OffRay, a.continuation p u v f → (Fc f).same a := by
      rw [← planeP_rep hp hk]
      exact hF.2
    have h2 := ae_of_ae_map hc.aemeasurable (hac.ae_le h1)
    rw [← planeR_rep hp] at h2
    filter_upwards [h2] with h hh
    have e : ∀ a : OffRay, a.continuation p u v (modField (period p.q) h (v' - v)) ↔
        a.continuation p u v' h := fun a => by
      have h3 := continuation_modField hp hk (a := a) (u := u) (v := v) (z := v' - v) (h := h)
      rwa [add_sub_cancel] at h3
    exact ⟨(e _).1 hh.1, fun a ha => hh.2 a ((e a).2 ha)⟩
  · intro Ω _ P h ζ _ _ _ _
    refine ae_of_all _ fun x => ?_
    show Fc (modField (period p.q) (h x) (v + ζ x - v)) = _
    rw [add_sub_cancel_left]

/-! ### The law -/

section Law

variable {p : Seed} {μ : Measure ℝ} {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → Fld ⊤} {ζ : Ω → ℝ}

/-- The field `h + ζ` modulo `2πχ` has the law of the plane field modulo `2πχ`. -/
theorem modField_law (hp : p.good) (hk : p.q < 4) (hμ : HaarPhases (period p.q) p.r μ)
    (hh : HasLawOn P h (Background.plane p.r).law) (hζ : HasLawOn P ζ μ) (hi : IndepFun h ζ P) :
    HasLawOn P (fun x => modField (period p.q) (h x) (ζ x)) (Background.plane (period p.q)).law := by
  have hf := flowing_of hp hk
  have hP : 0 < period p.q := Lib.N29_16Fin.period_pos hf
  have hr : 0 < p.r := Lib.N29_12Fin.r_pos hp
  obtain ⟨hae, hmap, -⟩ := mix hP hr hμ P h ζ hh.1 (hh.2.trans (planeR_rep hp)) hζ.1 hζ.2 hi
  have hrep : Measurable fun y : WPField (period p.q) => y.rep := N21_2.measurable_rep hP
  refine ⟨hrep.comp_aemeasurable hae, ?_⟩
  refine Eq.trans ?_ (planeP_rep hp hk).symm
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable hrep.aemeasurable hae]
  rfl

/-- **The character of `h` given less than `h + ζ` modulo `2πχ`.** For a test resonant for both periods it is the
one of `h + ζ`, for a test resonant for `r` alone it is zero. -/
theorem condExp_modField (hp : p.good) (hk : p.q < 4) (hμ : HaarPhases (period p.q) p.r μ)
    (hh : HasLawOn P h (Background.plane p.r).law) (hζ : HasLawOn P ζ μ) (hi : IndepFun h ζ P)
    (hm : m ≤ readSigma P fun x => modField (period p.q) (h x) (ζ x))
    {φ : Test ⊤} (hφ : resonant p.r φ) :
    (resonant (period p.q) φ → condExp m P (fun x => cis (h x φ)) =ᵐ[P]
      condExp m P fun x => cis (modField (period p.q) (h x) (ζ x) φ)) ∧
    (¬resonant (period p.q) φ → condExp m P (fun x => cis (h x φ)) =ᵐ[P] 0) := by
  have hf := flowing_of hp hk
  have hP : 0 < period p.q := Lib.N29_16Fin.period_pos hf
  have hr : 0 < p.r := Lib.N29_12Fin.r_pos hp
  obtain ⟨hae, -, hset⟩ := mix hP hr hμ P h ζ hh.1 (hh.2.trans (planeR_rep hp)) hζ.1 hζ.2 hi
  constructor
  · intro hres
    refine condExp_congr_ae ?_
    filter_upwards [character_joint hP hμ P ζ hζ.1 hζ.2 h hφ hres] with x hx
    have e : reduceField (period p.q) (modField (period p.q) (h x) (ζ x))
        = reduceField (period p.q) (shift (h x) (ζ x)) := N21_2.reduce_rep hP _
    rw [hx, ← e, N21_2.character_reduce hP hres]
  · intro hnres
    have hm0 : m ≤ mΩ := hm.trans (Lib.N21_3.readSigma_le P _)
    have hint : Integrable (fun x => cis (h x φ)) P := by
      have h1 : AEMeasurable (fun x => h x φ) P :=
        (LQGMetric.GFFInv.measurable_pair φ).comp_aemeasurable hh.1
      have h2 : Measurable fun t : ℝ => cis t := by
        unfold cis
        fun_prop
      refine Integrable.of_bound (C := 1) (h2.comp_aemeasurable h1).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      unfold cis
      exact (Complex.norm_exp_ofReal_mul_I _).le
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm0 hint (g := 0) (fun s _ _ => integrableOn_zero)
      (fun s hs _ => ?_) aestronglyMeasurable_zero).symm
    simp only [Pi.zero_apply, integral_zero]
    obtain ⟨C, hC, hCs⟩ := Lib.N21_2FinK.known_iff.1 (Lib.N21_3.known_of_readSigma P _ (hm s hs))
    have hs' : s =ᵐ[P] (fun x => reduceField (period p.q) (shift (h x) (ζ x))) ⁻¹'
        ((fun y : WPField (period p.q) => y.rep) ⁻¹' C) := eventuallyEq_set.2 hCs
    rw [setIntegral_congr_set hs', hset φ hφ _ (N21_2.measurable_rep hP hC), ite_eq_right hnres]

end Law

/-- A record which is almost surely a function of `G` tells less than `G`. -/
theorem readSigma_le_of_law {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure X} {G : Ω → X} (hG : HasLawOn P G Q) {D : X → Y} (hD : AEMeasurable D Q)
    {H : Ω → Y} (h : ∀ᵐ x ∂P, H x = D (G x)) : readSigma P H ≤ readSigma P G := by
  refine MeasurableSpace.generateFrom_le fun A hA =>
    MeasurableSpace.measurableSet_generateFrom ⟨hA.1, ?_⟩
  obtain ⟨C, hC, hCA⟩ := Lib.N21_2FinK.known_iff.1 hA.2
  have e : ∀ᵐ x ∂P, D (G x) = hD.mk D (G x) :=
    ae_of_ae_map hG.1 (by rw [hG.2]; exact hD.ae_eq_mk)
  refine Lib.N21_2FinK.known_iff.2 ⟨hD.mk D ⁻¹' C, hD.measurable_mk hC, ?_⟩
  filter_upwards [hCA, h, e] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-! ### The constant on the lines -/

/-- **The law of the constant**: the invariant law of the multiples of `2πχ` modulo `r`. -/
theorem exists_constants {p : Seed} (hp : p.good) :
    ∃ κ : Measure ℝ, IsProbabilityMeasure κ ∧ (∀ᵐ c ∂κ, c ∈ offPhases p) ∧
      ∀ φ : Test (⊤ : Window), resonant p.r φ →
        ∫ c, cis (c * mass φ) ∂κ = if resonant (period p.q) φ then 1 else 0 := by
  have hr : 0 < p.r := Lib.N29_12Fin.r_pos hp
  obtain ⟨κ, hκ, -⟩ := Lib.N29_16Fin.exists_unique_haar hr (period p.q)
  have := hκ.1
  refine ⟨κ, hκ.1, ?_, fun φ hφ => ?_⟩
  · filter_upwards [hκ.2.1] with c hc
    refine closure_mono ?_ hc.2
    rintro _ ⟨n, rfl⟩
    refine ⟨n, -⌊(n : ℝ) * period p.q / p.r⌋, ?_⟩
    unfold modHeight
    push_cast
    ring
  · split_ifs with hP
    · have h1 : (fun c => cis (c * mass φ)) =ᵐ[κ] fun _ => (1 : ℂ) :=
        hκ.2.1.mono fun c hc => cis_phase hP hφ hc
      rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
    · exact integral_cis_phase_eq_zero hr hφ hP hκ

/-- In the whole plane a constant changes nothing at the outer boundary. -/
theorem offOuter_shift {m : ℂ → ℝ} {K : Set ℂ} {M : Fld ⊤} (h : offOuter ⊤ m K M) (c : ℝ) :
    offOuter ⊤ m K (shift M c) := by
  exact ⟨Lib.N30_2Ker.harmonicDist_shift h.1 c, fun hne => absurd rfl hne⟩

/-- A constant added to the mean is added to the constant on the line. -/
theorem offLine_const {U : Window} {p : Seed} {a : OffRay} {J : Set ℝ} {v c₀ : ℝ} {K : Set ℂ} {M : Fld U}
    (hK : IsClosed K) (hM : HarmonicDist M (points U \ K)) (h : offLine p a J v c₀ K M) (c : ℝ) :
    offLine p a J v (c₀ + c) K (shift M c) := by
  have hA : IsOpen (points U \ K) := U.isOpen.sdiff hK
  refine StopRead.offLine_shift h (Lib.N79_1Fsp.hvalue_shift hA diff_subset hM c).2 (i := 0) ?_
  push_cast
  ring

/-- The character of the mean with a constant added. -/
theorem charGaussian_const (M : Fld ⊤) (φ : Test ⊤) (c s : ℝ) :
    charGaussian (shift M c φ) s = charGaussian (M φ) s * cis (c * mass φ) := by
  unfold charGaussian cis
  rw [N21_2.shift_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.PrintedP5.PhaseCommon
