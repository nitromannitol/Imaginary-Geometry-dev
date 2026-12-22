import IGBlueprint.Lib.N21_1PartsTerminal
import IGBlueprint.Lib.N21_1DiskJoint
import IGBlueprint.Lib.N21_1DiskPredRead

/-!
# Node 21.1: the joint law with the terminal characters exists

* `diskGaussJoint_terminal`: the constructed joint law of a live word satisfies `DiskTerminal`.
* `exists_diskTerminal`: every ordered live word has a joint law satisfying `DiskTerminal`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N21_1Pair

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b C : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- An event of the whole radial path is known at the lifetime. -/
theorem measurableSet_radial_life (hs : RadialSDE q (b/Real.sqrt q) a P F X B)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hτ : IsStoppingTime (filt F P) (fun ω => (X ω).life)) {A : Set Radial}
    (hA : MeasurableSet A) : MeasurableSet[hτ.measurableSpace] (X ⁻¹' A) := by
  have hXa : Adapted (filt F P) (fun t ω => (X ω).past t) :=
    fun t => (hs.2.2.2.1 t).mono (InteractingSLE.Ito.le_usualAugmentation F P t) le_rfl
  obtain ⟨A', hA', rfl⟩ := hA
  have hpre : X ⁻¹' ((fun r : Radial => (r.W, r.V, r.life,
      decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ⁻¹' A') =
      {ω | ((X ω).W, (X ω).V, (X ω).life, true) ∈ A'} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, decide_eq_true (hc ω)]
  rw [hpre, hτ.measurableSet]
  have hlife : Measurable[⨆ t, (filt F P t : MeasurableSpace Ω)] fun ω => (X ω).life := by
    refine measurable_of_Iic fun c => ?_
    induction c with
    | top => simp
    | coe t => exact le_iSup (fun t => (filt F P t : MeasurableSpace Ω)) t _ (hτ t)
  constructor
  · have hW : Measurable[⨆ t, (filt F P t : MeasurableSpace Ω)] fun ω => (X ω).W := by
      refine (@measurable_pi_iff _ _ _ (_) _ _).2 fun s => ?_
      have h := ((measurable_pi_apply s).comp measurable_fst).comp (hXa s)
      have h' := h.mono (le_iSup (fun t => (filt F P t : MeasurableSpace Ω)) s) le_rfl
      have e : (fun ω => (X ω).W s) = ((fun f : Angle => f s) ∘ Prod.fst) ∘ fun ω => (X ω).past s := by
        funext ω; simp [Radial.past]
      exact e ▸ h'
    have hV : Measurable[⨆ t, (filt F P t : MeasurableSpace Ω)] fun ω => (X ω).V := by
      refine (@measurable_pi_iff _ _ _ (_) _ _).2 fun i => (@measurable_pi_iff _ _ _ (_) _ _).2 fun s => ?_
      have h := ((measurable_pi_apply s).comp ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd))).comp (hXa s)
      have h' := h.mono (le_iSup (fun t => (filt F P t : MeasurableSpace Ω)) s) le_rfl
      have e : (fun ω => (X ω).V i s) = ((fun f : Angle => f s) ∘ (fun f : ℕ → Angle => f i) ∘
          (Prod.fst ∘ Prod.snd)) ∘ fun ω => (X ω).past s := by
        funext ω; simp [Radial.past]
      exact e ▸ h'
    exact (@Measurable.prodMk _ _ _ _ _ (_) _ _ hW (@Measurable.prodMk _ _ _ _ _ (_) _ _ hV
      (@Measurable.prodMk _ _ _ _ _ (_) _ _ hlife (@measurable_const _ _ _ (_) _)))) hA'
  · intro t
    let Y (z : Angle × (ℕ → Angle) × ℝ≥0∞) : Angle × (ℕ → Angle) × ℝ≥0∞ × Bool :=
      (z.1, z.2.1, z.2.2, true)
    have hY : Measurable Y := measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.prodMk measurable_const))
    have hS : MeasurableSet[filt F P t]
        ((fun ω => Y ((X ω).past t)) ⁻¹' A' ∩ {ω | (X ω).life ≤ (t : ℝ≥0∞)}) :=
      ((hY.comp (hXa t)) hA').inter (hτ t)
    have hE : MeasurableSet ({ω | ((X ω).W, (X ω).V, (X ω).life, true) ∈ A'} ∩
        {ω | (X ω).life ≤ (t : ℝ≥0∞)}) := by
      refine MeasurableSet.inter ?_ ((filt F P).le t _ (hτ t))
      rw [← hpre]
      exact hs.2.1 ⟨A', hA', rfl⟩
    refine InteractingSLE.Restart.Aux54.measurableSet_usualAugmentation_of_ae_eq hE ((filt F P).le t _ hS) hS ?_
    filter_upwards [hs.2.2.2.2] with ω hω
    apply propext
    change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr_left fun hl => ?_
    have hl' : (X ω).life ≤ (t : ℝ≥0∞) := hl
    have hf := hω.1.2.2.2
    have hW : (fun s => (X ω).W (min t s)) = (X ω).W := by
      funext s
      rcases le_total s t with h | h
      · rw [min_eq_right h]
      · rw [min_eq_left h, (hf t hl').1, (hf s (hl'.trans (by exact_mod_cast h))).1]
    have hV : (fun i s => (X ω).V i (min t s)) = (X ω).V := by
      funext i s
      rcases le_total s t with h | h
      · rw [min_eq_right h]
      · rw [min_eq_left h, (hf t hl').2 i, (hf s (hl'.trans (by exact_mod_cast h))).2 i]
    change _ ↔ (((X ω).past t).1, ((X ω).past t).2.1, ((X ω).past t).2.2, true) ∈ A'
    simp only [Radial.past, hW, hV, ite_eq_left hl']
    rfl

/-- A reading of a limit in measure on the experiment is a limit in measure on the path law. -/
theorem tendstoInMeasure_map_radial {R : Radial → ℝ} (hX : Measurable X)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i)) (hR : Measurable R)
    {τ : Radial → ℝ≥0∞} (hτ : Measurable τ) (φ : DiskTest)
    (h : TendstoInMeasure P (fun n ω => radSum q b a τ φ n (X ω)) atTop (R ∘ X)) :
    TendstoInMeasure (P.map X) (radSum q b a τ φ) atTop R := by
  have hm (n : ℕ) : Measurable fun r => diskPredRead a q b τ φ n (encodeRadial r) :=
    (measurable_diskPredRead a q b hτ φ n).comp measurable_encodeRadial
  have hcont : ∀ᵐ r ∂P.map X, r ∈ IGBlueprint.Lib.RadTransfer.Cont :=
    (ae_map_iff (p := fun r => r ∈ IGBlueprint.Lib.RadTransfer.Cont) hX.aemeasurable
      IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 (ae_of_all _ hc)
  have he (n : ℕ) : (fun r => diskPredRead a q b τ φ n (encodeRadial r)) =ᵐ[P.map X]
      radSum q b a τ φ n := hcont.mono fun r hr => diskPredRead_encode a q b τ φ n hr
  refine TendstoInMeasure.congr_left (f := fun n r => diskPredRead a q b τ φ n (encodeRadial r)) he
    fun ε hε => ?_
  refine (h ε hε).congr fun n => ?_
  have hset : MeasurableSet {r | ε ≤ edist (diskPredRead a q b τ φ n (encodeRadial r)) (R r)} :=
    measurableSet_le measurable_const ((hm n).edist hR)
  rw [Measure.map_apply hX hset]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply, diskPredRead_encode a q b τ φ n (hc ω),
    radSum]

/-- The joint law built from the terminal stochastic integral has the terminal characters. -/
theorem diskGaussJoint_terminal (hq : 0 < q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X = radial q (b/Real.sqrt q) a)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hBc : ∀ ω, Continuous (B · ω)) {J : DiskTest → Ω → ℝ} (hJm : ∀ φ, Measurable (J φ))
    (hJ : ∀ φ, TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J) =
      gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam), ∀ n, diskGaussField a.data.length X (fun ω => (X ω).life) J p
      (diskGen n) = diskGaussValues a.data.length X (fun ω => (X ω).life) J p n) :
    DiskTerminal q b C a (diskGaussJoint a q C P X (fun ω => (X ω).life) J) := by
  have : IsProbabilityMeasure P := hs.1
  have hLife := IGBlueprint.Lib.OneUnique.measurable_life
  have hτ : IsStoppingTime (filt F P) (fun ω => (X ω).life) :=
    fun t => InteractingSLE.Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hZ : Measurable fun p : Ω × (ℕ → ℝ) => (X p.1,
      diskGaussField a.data.length X (fun ω => (X ω).life) J p + regular dWin (a.harmonic q C)) :=
    measurable_diskGaussPair a q C hs.2.1 (hLife.comp hs.2.1) hJm
  refine ⟨(diskGaussJoint_coupling a q b C hs.2.1 (hLife.comp hs.2.1) hJm hLaw hG).1, fun φ => ?_⟩
  obtain ⟨j, hj, hjX⟩ := exists_diskPredRead_limit hq hc hs.2.2.2.2 hg hLife
    (ae_of_all _ fun _ => le_rfl) (hJ φ)
  refine ⟨j, ⟨hj, ?_⟩, fun A hA => ?_⟩
  · rw [← hLaw]
    refine tendstoInMeasure_map_radial hs.2.1 hc hj hLife φ ?_
    refine (hJ φ).congr (fun n => ?_) hjX.symm
    filter_upwards [hs.2.2.2.2, hg] with ω hsol hgood
    have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol
      (fun ω => (X ω).life) le_rfl φ n
    have he : InteractingSLE.WholeField.noiseOn B univ = B := by
      funext t ω; simp [InteractingSLE.WholeField.noiseOn]
    rw [he] at h
    rw [← h]
    rfl
  · have hm : LocallyIntegrableOn (a.harmonic q C) (points dWin) := locallyIntegrable_diskHarmonic a q C
    have hE := measurableSet_radial_life hs hc hτ hA
    have key := setIntegral_diskGauss_at hq ha hs hLaw hc hBc hτ hτ le_rfl hJm hJm hJ hJ hEval hE φ
    have hcm : Measurable fun x : DiskPair => cis (x.2 φ) := (measurable_cis_apply φ).comp measurable_snd
    unfold diskGaussJoint
    rw [setIntegral_map (measurable_fst hA) hcm.aestronglyMeasurable hZ.aemeasurable]
    have e1 : ∀ p : Ω × (ℕ → ℝ), cis ((diskGaussField a.data.length X (fun ω => (X ω).life) J p +
        regular dWin (a.harmonic q C)) φ) = cis (against (a.harmonic q C) φ) *
          Complex.exp (Complex.I * ((diskGaussField a.data.length X (fun ω => (X ω).life) J p φ : ℝ) : ℂ)) := by
      intro p
      rw [← cis_eq, show (diskGaussField a.data.length X (fun ω => (X ω).life) J p +
        regular dWin (a.harmonic q C)) φ = diskGaussField a.data.length X (fun ω => (X ω).life) J p φ +
          regular dWin (a.harmonic q C) φ from rfl, IGBlueprint.Lib.N25_2.regular_apply hm]
      unfold cis against
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    simp only [e1]
    rw [integral_const_mul, show (fun p : Ω × (ℕ → ℝ) => (X p.1,
      diskGaussField a.data.length X (fun ω => (X ω).life) J p + regular dWin (a.harmonic q C))) ⁻¹'
        (Prod.fst ⁻¹' A) = (X ⁻¹' A) ×ˢ univ by ext p; simp, key, ← hLaw]
    have hmr : Measurable fun r => charGaussian (against (a.harmonic q C) φ - j r) (termRead φ r) := by
      have hZ : Continuous fun p : ℝ × ℝ => charGaussian (against (a.harmonic q C) φ - p.1) p.2 := by
        unfold charGaussian; fun_prop
      exact hZ.measurable.comp (hj.prodMk (measurable_termRead φ))
    have e2 : ∫ r in A, charGaussian (against (a.harmonic q C) φ - j r) (termCov r φ) ∂P.map X =
        ∫ r in A, charGaussian (against (a.harmonic q C) φ - j r) (termRead φ r) ∂P.map X := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hLaw.symm ▸ ae_termRead hq ha φ] with r hr
      rw [hr.1]
    rw [e2, setIntegral_map hA hmr.aestronglyMeasurable hs.2.1.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hg, hjX] with ω hω hjω
    have hV : diskVCov a.data.length X (fun ω => (X ω).life) φ φ ω = termRead φ (X ω) := by
      unfold diskVCov termRead
      congr 1
      refine setIntegral_congr_fun ((measurableSet_below _ ω).inter measurableSet_Ioi) fun u hu => ?_
      simp only [diskIntegrand_eq (hc ω).1 hω hu.1, diskTestPoissonRead_eq (hc ω).1]
    have hjω' : j (X ω) = J φ ω := hjω
    rw [hV, hjω']
    unfold cis charGaussian
    rw [← Complex.exp_add]
    push_cast
    ring_nf

/-- Each ordered live word has a joint law with the terminal characters. -/
theorem exists_diskTerminal (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) :
    ∃ Q, DiskTerminal q b C a Q := by
  obtain ⟨P, F, X, J, hs, hL, hc, hJ, hG, hEval, -, -⟩ :=
    exists_diskGaussJoint_live (b := b) (C := C) hq ha hk
  exact ⟨_, diskGaussJoint_terminal hq ha hs hL hc continuous_codeNoise (fun φ => (hJ φ).1)
    (fun φ => (hJ φ).2.2) hG hEval⟩

end IGBlueprint.Lib.N21_1Parts
