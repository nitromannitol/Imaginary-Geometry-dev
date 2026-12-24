import IGBlueprint.Lib.N78_SexOpnRet
import IGBlueprint.Lib.N77_5RayMeas
import IGBlueprint.Lib.N78_TipSingle

/-!
# 78.1, `OpenPointStep`: from the plane ray to the paths of a pair

`ae_ray_fst`: a property of the capacity path which holds almost surely for every plane ray holds for the first path of a pair with the ordered
resampling property; `ae_ray_rev`: also for its reversal. The law of the pair is read from node 77.1, a hypothesis here, as in `N78_TipSingle`,
whose proof is followed.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_SexOpn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_5RayMeas

theorem rayη_path {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) : ⇑(rayη e.path) = e.η :=
  (Classical.choose_spec N77_5RayCode.exists_measurable_capRay).2 e hg ht

theorem ae_ray_field {p : Seed} (hp : p.good) (hq : p.q < 4) (θ : ℝ) {N : Set C(ℝ, ℂ)}
    (h : ∀ᵐ e ∂p.rayLaw, ∀ f : C(ℝ, ℂ), ⇑f = e.η → f ∈ N) :
    ∀ᵐ h ∂wpField p.r, (sheets p θ (originRay p θ h.rep).sequence 0).packedLine.map expPacked
          = N24_5.pathM (planeVersion p (h.raise (θ * p.σ))) ∧
        rayη ((sheets p θ (originRay p θ h.rep).sequence 0).packedLine.map expPacked) ∈ N := by
  have hR : ∀ᵐ e ∂p.rayLaw, N29_7Fin.Fine e ∧ ∀ f : C(ℝ, ℂ), ⇑f = e.η → f ∈ N := by
    filter_upwards [N29_7Fin.ae_fine hp hq, h] with e h1 h2 using ⟨h1, h2⟩
  filter_upwards [N78_TipSingle.ae_version hp hq (θ * p.σ) hR] with h hh
  obtain ⟨hf, hN⟩ := hh
  set e := planeVersion p (h.raise (θ * p.σ)) with he
  obtain ⟨i, hi⟩ : ∃ i : ℤ, originRay p θ h.rep = e.addIndex i := ⟨_, rfl⟩
  have hf' : N29_7Fin.Fine (originRay p θ h.rep) := by
    rw [hi]
    exact hf.addIndex i
  have hη : (originRay p θ h.rep).η = e.η := by
    rw [hi]
    rfl
  set e' := originRay p θ h.rep with he'
  set a := sheets p θ e'.sequence 0 with ha
  have hpos : a.pos = e'.tipLog := by
    rw [ha, (N29_7Fin.sheet_line hf' p θ 0).2.1]
    funext t
    simp [deck]
  have hl : ProperLine a.pos := by
    rw [hpos]
    exact hf'.line
  have hexp (t : ℝ) : e.η t = Complex.exp (a.pos (OrderIso.refl ℝ t)) := by
    rw [hpos, ← hη]
    exact (exp_tipLog (hf'.log.tip t) (hf'.log.ne t)).symm
  have ht : Tendsto e.η atTop (Bornology.cobounded ℂ) := hf.log.infty
  have hpath : e.path = a.packedLine.map expPacked :=
    path_of_line hl hf.good.gen ht (OrderIso.refl ℝ) hexp
  rw [← hpath]
  exact ⟨N24_5.path_eq_pathM (N24_5.mem_regSet hf.good.gen ht), hN _ (rayη_path hf.good.gen ht)⟩

/-- **The first path.** -/
theorem ae_ray_fst {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P)
    (h771 : ProbKernelOn univ (canonicalPair p) ∧ ∀ P, OrderedResampling p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)) {N : Set C(ℝ, ℂ)}
    (hN : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → NullMeasurableSet N μ)
    (h : ∀ s : Seed, s.good → s.q < 4 → ∀ᵐ e ∂s.rayLaw, ∀ f : C(ℝ, ℂ), ⇑f = e.η → f ∈ N) :
    ∀ᵐ x ∂P, rayη x.1 ∈ N := by
  have hP' : OrderedResampling' p P := hP
  have hProb := hP'.1
  obtain ⟨η, ⟨hη, hbind⟩, -⟩ := (h771.2 P).1 hP
  have hKm : Measurable (canonicalPair p) := by
    obtain ⟨L, hL, hLK⟩ := h771.1.1
    rwa [show canonicalPair p = L from funext fun β => (hLK (mem_univ β)).symm]
  have hKp (β : ℝ) : IsProbabilityMeasure (canonicalPair p β) := h771.1.2 β (mem_univ β)
  have happ {S : Set DirectedPair} (hS : MeasurableSet S) :
      P S = ∫⁻ β, canonicalPair p β S ∂η := by
    conv_lhs => rw [hbind]
    exact Measure.bind_apply hS hKm.aemeasurable
  set G : Set DirectedPair := {x | rayη x.1 ∈ N} with hG
  have hrm : Measurable fun x : DirectedPair => rayη x.1 := measurable_rayη.comp measurable_fst
  have hGn (Q : Measure DirectedPair) [IsFiniteMeasure Q] : NullMeasurableSet G Q :=
    (hN (Q.map fun x => rayη x.1) inferInstance).preimage (hrm.measurePreserving Q).quasiMeasurePreserving
  have hzero (β : ℝ) : canonicalPair p β Gᶜ = 0 := by
    have := hKp β
    have hn : NullMeasurableSet G (canonicalPair p β) := hGn _
    have hs : (p.seed β).good ∧ (p.seed β).q < 4 := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      refine ⟨⟨h1, ?_⟩, h2⟩
      have hl : 0 < lam p.q := by
        unfold lam
        exact div_pos Real.pi_pos (Real.sqrt_pos.2 h1)
      have : 0 < p.r / lam p.q := div_pos (h3.trans h4) hl
      have e : (p.seed β).ρ = p.r / lam p.q - 2 := by
        change p.left + p.right + 2 = _
        unfold PairParameters.left PairParameters.right
        ring
      rw [e]
      linarith
    have hray := h _ hs.1 hs.2
    have hf := ae_ray_field hs.1 hs.2 0 hray
    unfold canonicalPair at this hn ⊢
    dsimp only at this hn ⊢
    set g : WPField (p.seed β).r → DirectedPair := fun h =>
      ((sheets (p.seed β) 0 (originRay (p.seed β) 0 h.rep).sequence 0).packedLine.map expPacked,
        (sheets (p.seed β) (p.d / (p.seed β).σ)
          (originRay (p.seed β) (p.d / (p.seed β).σ) h.rep).sequence 0).packedLine.map expPacked)
      with hg
    have hf' := ae_ray_field hs.1 hs.2 (p.d / (p.seed β).σ) hray
    have hV := (N40_2Rep.planeVersion_spec hs.1 hs.2).1
    have hm (c : ℝ) : Measurable fun h : WPField (p.seed β).r =>
        N24_5.pathM (planeVersion (p.seed β) (h.raise c)) :=
      N24_5.measurable_pathM.comp
        (hV.comp (N29_1.measurable_modField_raise (N21_2.seed_r_pos hs.1) c))
    have hgm : AEMeasurable g (wpField (p.seed β).r) := by
      refine ((hm (0 * (p.seed β).σ)).prodMk
        (hm (p.d / (p.seed β).σ * (p.seed β).σ))).aemeasurable.congr ?_
      filter_upwards [hf, hf'] with h h1 h2
      exact Prod.ext h1.1.symm h2.1.symm
    rw [Measure.map_apply₀ hgm hn.compl]
    exact ae_iff.1 (hf.mono fun h hh => hh.2)
  obtain ⟨S, hSG, hSm, hSe⟩ := (hGn P).compl.exists_measurable_subset_ae_eq
  refine ae_iff.2 ?_
  change P Gᶜ = 0
  rw [← measure_congr hSe, happ hSm]
  exact (lintegral_congr fun β => measure_mono_null hSG (hzero β)).trans lintegral_zero

/-- **The reversal of the first path.** -/
theorem ae_ray_rev {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P)
    (h771 : ∀ p : PairParameters, p.good → ProbKernelOn univ (canonicalPair p) ∧ ∀ P, OrderedResampling p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)) {N : Set C(ℝ, ℂ)}
    (hN : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → NullMeasurableSet N μ)
    (h : ∀ s : Seed, s.good → s.q < 4 → ∀ᵐ e ∂s.rayLaw, ∀ f : C(ℝ, ℂ), ⇑f = e.η → f ∈ N) :
    ∀ᵐ x ∂P, rayη (invertedReverse x.1) ∈ N := by
  have hrev : OrderedResampling p.swap (P.map directedReverse) := resampling_rev hp hP
  exact ae_of_ae_map meas_dir.aemeasurable (ae_ray_fst (good_swap hp) hrev (h771 _ (good_swap hp)) hN h)

end IGBlueprint.Lib.N78_SexOpn
