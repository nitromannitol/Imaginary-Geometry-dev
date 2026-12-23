import IGBlueprint.Lib.N78_TipOnce
import IGBlueprint.Lib.N29_6Fin
import IGBlueprint.Lib.N29_7FinBanks
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N77_2FinMea
import IGBlueprint.Lib.N77_2FinUnq
import IGBlueprint.Lib.N77_2FinPrc

/-!
# Node 78.1: `singleTip` at a fixed capacity, for a pair with the ordered resampling property

`ae_tip_once` is moved from the plane ray to the two paths of a pair. The law of the pair is read
from
node 77.1 (a mixture of the canonical pairs), which is a hypothesis here. The first path of a
canonical
pair is the path of the ray from the origin; the second path is reached by the reversal of node
77.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_TipSingle

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N77_2Fin

/-- An almost sure property of the plane ray holds for the version read from the field. -/
theorem ae_version {p : Seed} (hp : p.good) (hq : p.q < 4) (c : ℝ) {R : PlaneRay → Prop}
    (hR : ∀ᵐ e ∂p.rayLaw, R e) : ∀ᵐ h ∂wpField p.r, R (planeVersion p (h.raise c)) := by
  have hr := N21_2.seed_r_pos hp
  have hV := N40_2Rep.planeVersion_spec hp hq
  rw [← N24_5.Closed.map_fst_entrance hp] at hR
  have h2 := ae_of_ae_map measurable_fst.aemeasurable hR
  rw [N29_2Closed.entrance_eq_map hp hV] at h2
  have h3 := ae_of_ae_map (hV.1.prodMk measurable_id).aemeasurable h2
  rw [← N29_1.wpField_map_raise hp c] at h3
  exact ae_of_ae_map (N29_1.measurable_modField_raise hr c).aemeasurable h3

/-- The tip of a banked transient ray which is visited once is visited once by its path. -/
theorem singleTip_of_once {e : PlaneRay} {A : Curve} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hb : ∀ t, (∀ u < t, e.η u ≠ e.η t) → e.banksAt t) (hA : e.path = A) {s : ℝ} (hne : e.η s ≠ 0)
    (h1 : ∀ u, e.η u = e.η s → u = s) : singleTip A s := by
  have hB : Banked e := ⟨hg, ht, hb⟩
  obtain ⟨hEg, hEt, hEp, -⟩ := hB.chosen hA
  have hη : (coordinateRay' A).η = e.η := eta_unique hEg hg hEt ht (hEp.trans hA.symm)
  obtain ⟨κ, hκ⟩ := exists_kap hEg hEt
  have hc : capTime' (coordinateRay' A) A s = κ s := by
    have := hκ.capTime_eq s
    rwa [hEp] at this
  have hrun (u : ℝ) : A.run (κ u) = pt (e.η u) := by
    have := hκ.run u
    rwa [hEp, hη] at this
  change A.times (pt ((coordinateRay' A).η s)) = {capTime' (coordinateRay' A) A s}
  rw [hc, hη]
  refine Subset.antisymm (fun y hy => ?_)
    (singleton_subset_iff.2 ⟨⟨(hκ.mem s).1.le, (hκ.mem s).2.le⟩, hrun s⟩)
  obtain ⟨⟨hy0, hy1⟩, hy2⟩ := hy
  have h0 : y ≠ 0 := by
    intro h
    have h2 := hκ.run0
    rw [hEp] at h2
    rw [h, h2] at hy2
    exact hne (OnePoint.coe_injective hy2).symm
  have h1' : y ≠ 1 := by
    intro h
    have h2 := hκ.run1
    rw [hEp] at h2
    rw [h, h2] at hy2
    exact OnePoint.coe_ne_infty _ hy2.symm
  obtain ⟨u, hu⟩ := hκ.onto y ⟨lt_of_le_of_ne hy0 h0.symm, lt_of_le_of_ne hy1 h1'⟩
  rw [← hu, hrun] at hy2
  rw [mem_singleton_iff, ← hu, h1 u (OnePoint.coe_injective hy2)]

/-- The path read from the ray from the origin is the path of the version, and it visits its tip
at a fixed capacity once. -/
theorem ae_singleTip_field {p : Seed} (hp : p.good) (hq : p.q < 4) (θ τ : ℝ) :
    ∀ᵐ h ∂wpField p.r,
      (sheets p θ (originRay p θ h.rep).sequence 0).packedLine.map expPacked
          = N24_5.pathM (planeVersion p (h.raise (θ * p.σ))) ∧
        singleTip ((sheets p θ (originRay p θ h.rep).sequence 0).packedLine.map expPacked) τ := by
  have hR : ∀ᵐ e ∂p.rayLaw, N29_7Fin.Fine e ∧ (∀ t, e.freshTip t → e.banksAt t) ∧
      (e.η τ ≠ 0 ∧ ∀ u, e.η u = e.η τ → u = τ) := by
    filter_upwards [N29_7Fin.ae_fine hp hq, N29_6Fin.ae_banksAt hp hq,
      N78_TipOnce.ae_tip_once p hp hq τ] with e h1 h2 h3 using ⟨h1, h2, h3.2⟩
  filter_upwards [ae_version hp hq (θ * p.σ) hR] with h hh
  obtain ⟨hf, hb, hne, h1⟩ := hh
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
  refine ⟨?_, singleTip_of_once hf.good.gen ht (fun t ht' => hb t ?_) hpath hne h1⟩
  · rw [← hpath]
    exact N24_5.path_eq_pathM (N24_5.mem_regSet hf.good.gen ht)
  exact ⟨hf.good.ne t, fun ⟨u, hu, h2⟩ => ht' u hu h2⟩

/-- The first path of a resampling pair is the exponential of a cut line. -/
theorem ae_lined {p : PairParameters} {P : Measure DirectedPair} (h : OrderedResampling' p P) :
    ∀ᵐ A ∂P.map Prod.fst, Lined A := by
  have := h.1
  obtain ⟨K, hK, hR⟩ := h.2.2.1
  filter_upwards [hR, hK.2.2.2.1] with A hA hM
  obtain ⟨B, hB⟩ := partner hA
  exact ⟨_, (cuts_of_ordered hB).1, hB.1⟩

/-- **The first path.** At a fixed capacity its tip is visited once. -/
theorem ae_singleTip_fst {p : PairParameters} {P : Measure DirectedPair} (hp : p.good)
    (hP : OrderedResampling p P)
    (h771 : ProbKernelOn univ (canonicalPair p) ∧ ∀ P, OrderedResampling p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)) (τ : ℝ) :
    ∀ᵐ x ∂P, singleTip x.1 τ := by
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
  set G : Set DirectedPair := {x | singleTip x.1 τ} with hG
  have hGn : NullMeasurableSet G P := by
    have := null_single (μ := P.map Prod.fst) (ae_lined hP') (τ := fun _ => τ) measurable_const
    exact this.preimage (measurable_fst.measurePreserving P).quasiMeasurePreserving
  set M := toMeasurable (P.map Prod.fst) {A : Curve | ¬ Lined A} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hβlin : ∀ᵐ β ∂η, canonicalPair p β (Prod.fst ⁻¹' M) = 0 := by
    have hM0 : P (Prod.fst ⁻¹' M) = 0 := by
      rw [← Measure.map_apply measurable_fst hMm, hM, measure_toMeasurable]
      exact ae_iff.1 (ae_lined hP')
    rw [happ (measurable_fst hMm)] at hM0
    have hmeas : Measurable fun β => canonicalPair p β (Prod.fst ⁻¹' M) :=
      (Measure.measurable_coe (measurable_fst hMm)).comp hKm
    exact (lintegral_eq_zero_iff hmeas).1 hM0
  have hzero : ∀ᵐ β ∂η, canonicalPair p β Gᶜ = 0 := by
    filter_upwards [hβlin] with β hβ
    have := hKp β
    have hL : ∀ᵐ A ∂(canonicalPair p β).map Prod.fst, Lined A := by
      refine ae_iff.2 (measure_mono_null (subset_toMeasurable (P.map Prod.fst) _) ?_)
      rw [← hM, Measure.map_apply measurable_fst hMm]
      exact hβ
    have hn : NullMeasurableSet G (canonicalPair p β) :=
      (null_single (μ := (canonicalPair p β).map Prod.fst) hL (τ := fun _ => τ)
        measurable_const).preimage (measurable_fst.measurePreserving _).quasiMeasurePreserving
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
    have hf := ae_singleTip_field hs.1 hs.2 0 τ
    unfold canonicalPair at this hn ⊢
    dsimp only at this hn ⊢
    set g : WPField (p.seed β).r → DirectedPair := fun h =>
      ((sheets (p.seed β) 0 (originRay (p.seed β) 0 h.rep).sequence 0).packedLine.map expPacked,
        (sheets (p.seed β) (p.d / (p.seed β).σ)
          (originRay (p.seed β) (p.d / (p.seed β).σ) h.rep).sequence 0).packedLine.map expPacked)
      with hg
    have hf' := ae_singleTip_field hs.1 hs.2 (p.d / (p.seed β).σ) τ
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
  obtain ⟨S, hSG, hSm, hSe⟩ := hGn.compl.exists_measurable_subset_ae_eq
  refine ae_iff.2 ?_
  change P Gᶜ = 0
  rw [← measure_congr hSe, happ hSm]
  refine (lintegral_congr_ae (hzero.mono fun β hβ => ?_)).trans lintegral_zero
  exact measure_mono_null hSG hβ

/-- **At a fixed capacity the tips of both paths are visited once** (node 78.1, `single_ae`). -/
theorem ae_singleTip {p : PairParameters} {P : Measure DirectedPair} (hp : p.good)
    (hP : OrderedResampling p P)
    (h771 : ∀ p : PairParameters, p.good → ProbKernelOn univ (canonicalPair p) ∧
      ∀ P, OrderedResampling p P ↔
        ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)) (τ : ℝ) :
    ∀ᵐ x ∂P, singleTip x.1 τ ∧ singleTip (invertedReverse x.1) τ := by
  have hP' : OrderedResampling' p P := hP
  have hrev : OrderedResampling p.swap (P.map directedReverse) := resampling_rev hp hP'
  have h2 := ae_singleTip_fst (good_swap hp) hrev (h771 _ (good_swap hp)) τ
  exact (ae_singleTip_fst hp hP (h771 p hp) τ).and (ae_of_ae_map meas_dir.aemeasurable h2)

end IGBlueprint.Lib.N78_TipSingle
