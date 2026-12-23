import IGBlueprint.Lib.N7_2FinLaw
import InteractingSLE.Spec.Sec2.Assembly2Strong
import QuantumZipper.Proofs.RS.TransienceCanon

/-!
# Words on the right shore as functions of one Brownian path

`strong`: for a word with marks on the right shore only, the stage law is the image of the Wiener
measure under a measurable map, and the stage solves the integrated equations driven by the path
itself. So all such words live on one probability space, driven by one Brownian path.
`indep_fut`: a functional that only sees the path up to `s` is independent of the increments after `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath
  map_toCPath_eq exists_good_version0)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

variable {μ : Measure CPath}

theorem bm_prob (hμ : IsBrownianReal canonBM μ) : IsProbabilityMeasure μ :=
  hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure

/-- The image of a continuous Brownian motion is the given Wiener measure. -/
theorem map_path (hμ : IsBrownianReal canonBM μ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω)) : P.map (toCPath B hc) = μ := by
  have := bm_prob hμ
  have h := map_toCPath_eq hB hμ.toIsPreBrownianReal hm measurable_canonBM hc continuous_canonBM
  rw [h]
  exact Measure.map_id

/-- Almost every path drives a solution for a word on the right shore. -/
theorem ae_solvable {k : ℝ} (hk : 0 < k) {nR : ℕ} {xL : Fin 0 → ℝ} {xR : Fin nR → ℝ} {ρL : Fin 0 → ℝ}
    {ρR : Fin nR → ℝ} (hw : IsOrderedForceWord xL xR) (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ f ∂μ, encC f ∈ Prod.fst '' CRel k xL xR ρL ρR := by
  have hsep : ∀ i j, xL i < xR j := fun i => i.elim0
  obtain ⟨Ω, mΩ, P, hP, 𝓕, W, VL, VR, B, ζ, hE⟩ := exists_isIntegratedSLEEvolution hk xL xR ρL ρR hw
  obtain ⟨B', hm, hc, -, hB', hae⟩ := exists_good_version0 hE.1.1
  have h := measure_killedState_eq_map hk hsep hE hm hc hae (n := 0) (fun i => i.elim0)
    (fun i => i.elim0) fun i => i.elim0
  rw [map_path hμ hB'.toIsPreBrownianReal hm hc] at h
  have e : {ω | ∀ j : Fin 0, (((fun i => i.elim0 : Fin 0 → ℝ≥0) j : ℝ≥0) : ℝ≥0∞) < ζ ω ∧
      (W ((fun i => i.elim0 : Fin 0 → ℝ≥0) j) ω, (fun i => VL i ((fun i => i.elim0 : Fin 0 → ℝ≥0) j) ω),
        (fun i => VR i ((fun i => i.elim0 : Fin 0 → ℝ≥0) j) ω),
        B ((fun i => i.elim0 : Fin 0 → ℝ≥0) j) ω) ∈
          (fun i => i.elim0 : Fin 0 → Set (ℝ × (Fin 0 → ℝ) × (Fin nR → ℝ) × ℝ)) j} = univ :=
    eq_univ_of_forall fun ω j => j.elim0
  rw [e, measure_univ] at h
  have := bm_prob hμ
  have hmL := (measurableSet_lawSet (a := k) (ρL := ρL) (ρR := ρR) hsep
    (fun i => i.elim0 : Fin 0 → ℝ≥0) (A := fun i => i.elim0) fun i => i.elim0).preimage measurable_encC
  have h1 := (prob_compl_eq_zero_iff hmL).2 h.symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with f hf
  have hf' : encC f ∈ lawSet k xL xR ρL ρR (fun i => i.elim0 : Fin 0 → ℝ≥0) fun i => i.elim0 := by
    by_contra h; exact hf h
  obtain ⟨x, ⟨hx, -⟩, hx1⟩ := hf'
  exact ⟨x, hx, hx1⟩

/-- **The strong evolution** on the path space. -/
theorem evolution {k : ℝ} {nR : ℕ} {xL : Fin 0 → ℝ} {xR : Fin nR → ℝ} {ρL : Fin 0 → ℝ}
    {ρR : Fin nR → ℝ} (hμ : IsBrownianReal canonBM μ)
    (hae : ∀ᵐ f ∂μ, encC f ∈ Prod.fst '' CRel k xL xR ρL ρR) :
    IsIntegratedSLEEvolution k xL xR ρL ρR μ
      (solFiltration (a := k) (ρL := ρL) (ρR := ρR) (xL := xL) (xR := xR) fun i => i.elim0)
      (fun t f => cw (cOf k xL xR ρL ρR f) t) (fun i t f => cvL (cOf k xL xR ρL ρR f) i t)
      (fun j t f => cvR (cOf k xL xR ρL ρR f) j t) canonBM fun f => cζ (cOf k xL xR ρL ρR f) := by
  have := bm_prob hμ
  have hsep : ∀ i j, xL i < xR j := fun i => i.elim0
  set G := solGood k xL xR ρL ρR
  have hGm : MeasurableSet G := measurableSet_solGood hsep
  have hGμ : μ Gᶜ = 0 := by rw [← ae_iff.1 hae]; rfl
  refine ⟨⟨hμ, fun t => ?_, fun s t hst => ?_⟩, ?_, fun i => i.elim0, fun j => ?_, ?_⟩
  · have : Measurable[MeasurableSpace.comap (solObs k xL xR ρL ρR t) inferInstance]
        (canonBM t) := measurable_fst.comp (Measurable.of_comap_le le_rfl)
    exact this.mono (comap_solObs_le hsep le_rfl) le_rfl
  · exact indep_increment_of_le_satSpace hμ.toIsPreBrownianReal hst hGm hGμ
      (solFiltration_le_satSpace hsep s)
  · intro t A hA
    refine comap_solObs_le hsep le_rfl _ ⟨{y | y.2.1 = 1 ∧ y.2.2.1 ∈ A}, ?_, ?_⟩
    · exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
        (hA.preimage (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    · ext f
      simp only [solObs, mem_preimage, mem_ofPred_eq]
      split_ifs with h <;> simp [h]
  · intro t A hA
    refine comap_solObs_le hsep le_rfl _ ⟨{y | y.2.1 = 1 ∧ y.2.2.2.2 j ∈ A}, ?_, ?_⟩
    · exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
        (hA.preimage ((measurable_pi_apply j).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    · ext f
      simp only [solObs, mem_preimage, mem_ofPred_eq]
      split_ifs with h <;> simp [h]
  · filter_upwards [hae] with f hf
    exact isIntegratedSLEPath_cOf hsep hf

/-- The stage `a` solves the equations of the word `w` driven by the path `f`. -/
def Solves (k : ℝ) (w : Word) (a : Stage) (f : CPath) : Prop :=
  IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w)
    (canonBM · f) a.life

/-- **A word on the right shore as a function of the Brownian path.** -/
theorem strong {k : ℝ} (hk : 0 < k) {r : Marks} (hw : (⟨[], r⟩ : Word).ordered)
    (hμ : IsBrownianReal canonBM μ) :
    ∃ (Y : CPath → Stage) (G : Set CPath), Measurable Y ∧ stageLaw k ⟨[], r⟩ = μ.map Y ∧
      MeasurableSet G ∧ μ Gᶜ = 0 ∧ (∀ f ∈ G, Solves k ⟨[], r⟩ (Y f) f) := by
  have := bm_prob hμ
  have hE := evolution hμ (ae_solvable (ρL := (⟨[], r⟩ : Word).ρL) (ρR := (⟨[], r⟩ : Word).ρR) hk hw hμ)
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf (w := ⟨[], r⟩) hk hE
  have hXm := StageLaw.measurable_driveOf (w := ⟨[], r⟩) hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨Y, hYm, hYX, hl, -⟩ := N7_2Fin.stageLaw_eq hk hw hXm hEv hfrz
  have hp : ∀ᵐ f ∂μ, Solves k ⟨[], r⟩ (Y f) f := by
    filter_upwards [hEv.2.2.2.2.2] with f hf
    unfold Solves
    rw [hYX f]; exact hf
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  refine ⟨Y, Nᶜ, hYm, hl, hNm.compl, by rwa [compl_compl], fun f hf => ?_⟩
  by_contra h
  exact hf (hN h)

/-- Two solutions driven by paths that agree up to `s` agree up to `s`. -/
theorem Solves.agree {k : ℝ} {r : Marks} {a a' : Stage} {f f' : CPath} (h : Solves k ⟨[], r⟩ a f)
    (h' : Solves k ⟨[], r⟩ a' f') (hl : a.life = ⊤) {s : ℝ≥0} (hff : ∀ t ≤ s, f.1 t = f'.1 t)
    {t : ℝ≥0} (ht : t ≤ s) :
    a.W t = a'.W t ∧ ∀ j, a.toDrive.right ⟨[], r⟩ j t = a'.toDrive.right ⟨[], r⟩ j t := by
  have := (h.killed_agree_of_eqOn (fun i => i.elim0) h' (s := s) (fun t ht => hff t ht) ht).2
    (by rw [hl]; exact ENNReal.coe_lt_top)
  exact ⟨this.1, this.2.2⟩

/-- The increments after `s` are again a Brownian path. -/
theorem map_futC (hμ : IsBrownianReal canonBM μ) (s : ℝ≥0) : μ.map (futC s) = μ := by
  have := bm_prob hμ
  refine map_path hμ (B := fun t f => canonBM (s + t) f - canonBM s f)
    (hμ.toIsPreBrownianReal.shift s) (fun t => (measurable_canonBM _).sub (measurable_canonBM _))
    fun f => (futC s f).2

/-- **The past and the increments are independent**, for functionals that only see the past on a
set of full measure. -/
theorem indep_fut (hμ : IsBrownianReal canonBM μ) {s : ℝ≥0} {G : Set CPath} (hG : MeasurableSet G)
    (hG0 : μ Gᶜ = 0) {g : CPath → ℝ} (hg : Measurable g)
    (hs : ∀ f ∈ G, ∀ f' ∈ G, (∀ t ≤ s, f.1 t = f'.1 t) → g f = g f') :
    IndepFun g (futC s) μ := by
  have := bm_prob hμ
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  obtain ⟨E, hE, hAE⟩ := ae_eq_preimage_pastC_of_saturated hμ.toIsPreBrownianReal hG hG0 (hg hS)
    (s := s) fun f hf f' hf' h1 h2 => by
      show g f' ∈ S
      rw [← hs f hf f' hf' h1]; exact h2
  rw [measure_congr (ae_eq_set_inter hAE (EventuallyEq.refl _ _)), measure_congr hAE]
  exact (indepFun_futC_pastC hμ.toIsPreBrownianReal s).symm.measure_inter_preimage_eq_mul _ _ hE hT

/-- The mean of a product of a functional of the past and a functional of the increments. -/
theorem mean_mul (hμ : IsBrownianReal canonBM μ) {s : ℝ≥0} {G : Set CPath} (hG : MeasurableSet G)
    (hG0 : μ Gᶜ = 0) {g h : CPath → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hs : ∀ f ∈ G, ∀ f' ∈ G, (∀ t ≤ s, f.1 t = f'.1 t) → g f = g f') :
    ∫ f, g f * h (futC s f) ∂μ = (∫ f, g f ∂μ) * ∫ f, h f ∂μ := by
  have h1 := (indep_fut hμ hG hG0 hg hs).comp measurable_id hh
  have h2 := h1.integral_fun_mul_eq_mul_integral hg.aestronglyMeasurable
    (hh.comp (measurable_futC s)).aestronglyMeasurable
  have h3 : ∫ f, h (futC s f) ∂μ = ∫ f, h f ∂μ := by
    conv_rhs => rw [← map_futC hμ s]
    exact (integral_map (measurable_futC s).aemeasurable hh.aestronglyMeasurable).symm
  rw [← h3]
  exact h2

end IGBlueprint.Lib.ExtYuOne
