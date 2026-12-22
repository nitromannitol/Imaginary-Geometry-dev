import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N25_6ProjectionMeasure
import IGBlueprint.Lib.N24_2_Frame

/-! From the split of the phase for each fixed frame to all frames at once, by density in
countably many spaces of supported test functions. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical Distributions
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N25_5BankDenseMoment (SupportIdx supportK exists_supportIdx)

private abbrev FrameData (n : ℕ) (j : SupportIdx dWin) :=
  (Fin n → 𝓓^{⊤}_{supportK j}(ℂ, ℝ)) × 𝓓^{⊤}_{supportK j}(ℂ, ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

private def liftT (j : SupportIdx dWin) (d : 𝓓^{⊤}_{supportK j}(ℂ, ℝ)) : DiskTest :=
  TestFunction.ofSupportedIn j.2 d

private def frameSet (n : ℕ) (i j : SupportIdx dWin) : Set (FrameData n j) :=
  {p | ∃ v : Fin n → DiskTest, OrthonormalTests v ∧
    (∀ k, tsupport (⇑(v k)) ⊆ (supportK i : Set ℂ)) ∧
    (∀ k, liftT j (p.1 k) = dirTest (v k)) ∧
    (∀ k, p.2.2.1 k = regular dWin (v k) (liftT j p.2.1))}

private def oscD {n : ℕ} {j : SupportIdx dWin} (p : FrameData n j) (h : DiskField) : ℝ :=
  ∑ k, p.2.2.2 k * h (liftT j (p.1 k))

private def remD {n : ℕ} {j : SupportIdx dWin} (p : FrameData n j) (h : DiskField) : ℝ :=
  h (liftT j p.2.1) - ∑ k, h (liftT j (p.1 k)) * p.2.2.1 k

private def identD {n : ℕ} {j : SupportIdx dWin} (M : Measure DiskField) (p : FrameData n j) :
    Prop :=
  (∫ h, cis (oscD p h) * cis (remD p h) ∂M) =
    charGaussian 0 (∑ k, (p.2.2.2 k)^2) * (∫ h, cis (remD p h) ∂M)

private theorem identD_iff {n : ℕ} {j : SupportIdx dWin} (M : Measure DiskField)
    (p : FrameData n j) (v : Fin n → DiskTest) (h1 : ∀ k, liftT j (p.1 k) = dirTest (v k))
    (h2 : ∀ k, p.2.2.1 k = regular dWin (v k) (liftT j p.2.1)) :
    identD M p ↔ splitPhase M v p.2.2.2 (liftT j p.2.1) := by
  have ho : oscD p = osc v p.2.2.2 := by
    funext h
    simp only [oscD, osc, h1]
  have hr : remD p = remEval v (liftT j p.2.1) := by
    funext h
    simp only [remD, remEval, h1, h2]
  unfold identD splitPhase
  rw [ho, hr]

private theorem identD_limit {n : ℕ} {j : SupportIdx dWin} {M : Measure DiskField}
    [IsProbabilityMeasure M] {q : ℕ → FrameData n j} {p : FrameData n j}
    (hq : Tendsto q atTop (𝓝 p)) (h : ∀ m, identD M (q m)) : identD M p := by
  have hcis : Continuous cis := by
    unfold cis
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hev : ∀ T : DiskField, Continuous fun d => T (liftT j d) := fun T =>
    (map_continuous T).comp (TestFunction.ofSupportedInCLM ℝ j.2).continuous
  have hosc : ∀ T : DiskField, Continuous fun p : FrameData n j => oscD p T := fun T =>
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_snd.snd.snd).mul
        ((hev T).comp ((continuous_apply k).comp continuous_fst))
  have hrem : ∀ T : DiskField, Continuous fun p : FrameData n j => remD p T := fun T =>
    ((hev T).comp continuous_snd.fst).sub
      (continuous_finsetSum _ fun k _ =>
        ((hev T).comp ((continuous_apply k).comp continuous_fst)).mul
          ((continuous_apply k).comp continuous_snd.snd.fst))
  have hom : ∀ p : FrameData n j, Measurable (oscD p) := fun p =>
    Finset.measurable_sum _ fun _ _ => (LQGMetric.measurable_distOn_apply _).const_mul _
  have hrm : ∀ p : FrameData n j, Measurable (remD p) := fun p =>
    (LQGMetric.measurable_distOn_apply _).sub
      (Finset.measurable_sum _ fun _ _ => (LQGMetric.measurable_distOn_apply _).mul_const _)
  have hlim : ∀ {F : ℕ → DiskField → ℂ} {f : DiskField → ℂ}, (∀ m, Measurable (F m)) →
      (∀ m T, ‖F m T‖ ≤ 1) → (∀ T, Tendsto (fun m => F m T) atTop (𝓝 (f T))) →
      Tendsto (fun m => ∫ T, F m T ∂M) atTop (𝓝 (∫ T, f T ∂M)) := by
    intro F f hF hb hf
    exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (hF m).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ (hb m)) (ae_of_all _ hf)
  have hL : Tendsto (fun m => ∫ T, cis (oscD (q m) T) * cis (remD (q m) T) ∂M) atTop
      (𝓝 (∫ T, cis (oscD p T) * cis (remD p T) ∂M)) :=
    hlim (fun m => (hcis.measurable.comp (hom _)).mul (hcis.measurable.comp (hrm _)))
      (fun m T => by rw [norm_mul, norm_cis_one, norm_cis_one, mul_one])
      (fun T => (((hcis.comp (hosc T)).tendsto p).comp hq).mul
        (((hcis.comp (hrem T)).tendsto p).comp hq))
  have hR : Tendsto (fun m => ∫ T, cis (remD (q m) T) ∂M) atTop
      (𝓝 (∫ T, cis (remD p T) ∂M)) :=
    hlim (fun m => hcis.measurable.comp (hrm _)) (fun m T => (norm_cis_one _).le)
      (fun T => ((hcis.comp (hrem T)).tendsto p).comp hq)
  have hγ : Continuous fun p : FrameData n j => charGaussian 0 (∑ k, (p.2.2.2 k)^2) := by
    have h2 : Continuous fun p : FrameData n j => ∑ k, (p.2.2.2 k)^2 :=
      continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_snd.snd.snd).pow 2
    unfold charGaussian
    exact Complex.continuous_exp.comp (continuous_const.sub
      ((Complex.continuous_ofReal.comp h2).div_const _))
  have hC := ((hγ.tendsto p).comp hq).mul hR
  exact tendsto_nhds_unique hL (hC.congr fun m => (h m).symm)

theorem dense_frame {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure DiskField} {U : Ω → Set ℂ}
    (hp : ∀ᵐ x ∂P, IsProbabilityMeasure (M x) ∧ IsOpen (U x) ∧ U x ⊆ points dWin)
    (he : ∀ (n : ℕ) (v : Fin n → DiskTest), OrthonormalTests v →
      ∀ u φ, ∀ᵐ x ∂P, (∀ i, tsupport (⇑(v i)) ⊆ U x) → splitPhase (M x) v u φ) :
    ∀ᵐ x ∂P, projOn (M x) (U x) := by
  have hD : ∀ (n : ℕ) (i j : SupportIdx dWin), ∃ T : Set (frameSet n i j),
      T.Countable ∧ Dense T := fun n i j => exists_countable_dense _
  choose D hDc hDd using hD
  have hae : ∀ᵐ x ∂P, ∀ (n : ℕ) (i j : SupportIdx dWin), ∀ q ∈ D n i j,
      (∀ k, tsupport (⇑(Classical.choose q.2 k)) ⊆ U x) →
        splitPhase (M x) (Classical.choose q.2) q.1.2.2.2 (liftT j q.1.2.1) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    refine (ae_ball_iff (hDc n i j)).2 fun q _ => ?_
    exact he n _ (Classical.choose_spec q.2).1 _ _
  filter_upwards [hae, hp] with x hx hpx
  obtain ⟨hprob, hopen, hsub⟩ := hpx
  haveI := hprob
  intro n v hv hsupp u φ
  have hK : IsCompact (⋃ k, tsupport (v k : ℂ → ℝ)) :=
    isCompact_iUnion fun k => (v k).hasCompactSupport
  obtain ⟨i, hi1, hi2⟩ := exists_supportIdx (U := dWin) hK hopen (iUnion_subset hsupp) hsub
  have hK' : IsCompact (tsupport (φ : ℂ → ℝ) ∪ ⋃ k, tsupport (dirTest (v k) : ℂ → ℝ)) :=
    φ.hasCompactSupport.isCompact.union
      (isCompact_iUnion fun k => (dirTest (v k)).hasCompactSupport)
  obtain ⟨j, hj1, -⟩ := exists_supportIdx (U := dWin) (O := points dWin) hK' dWin.isOpen
    (union_subset φ.tsupport_subset (iUnion_subset fun k => (dirTest (v k)).tsupport_subset))
    Subset.rfl
  set d : Fin n → 𝓓^{⊤}_{supportK j}(ℂ, ℝ) := fun k =>
    ContDiffMapSupportedIn.of_support_subset (dirTest (v k)).contDiff
      ((subset_tsupport _).trans (((subset_iUnion (fun k => tsupport (dirTest (v k) : ℂ → ℝ))
        k).trans subset_union_right).trans hj1)) with hd
  set ψ : 𝓓^{⊤}_{supportK j}(ℂ, ℝ) :=
    ContDiffMapSupportedIn.of_support_subset φ.contDiff
      ((subset_tsupport _).trans (subset_union_left.trans hj1)) with hψ
  have hψl : liftT j ψ = φ := DFunLike.ext _ _ fun _ => rfl
  have hdl : ∀ k, liftT j (d k) = dirTest (v k) := fun k => DFunLike.ext _ _ fun _ => rfl
  set p : FrameData n j := (d, ψ, fun k => regular dWin (v k) φ, u) with hpdef
  have hpm : p ∈ frameSet n i j :=
    ⟨v, hv, fun k => (subset_iUnion (fun k => tsupport (v k : ℂ → ℝ)) k).trans hi1, hdl,
      fun k => by
        show regular dWin (v k) φ = regular dWin (v k) (liftT j ψ)
        rw [hψl]⟩
  have hcl : (⟨p, hpm⟩ : frameSet n i j) ∈ closure (D n i j) := by
    rw [(hDd n i j).closure_eq]
    exact mem_univ _
  obtain ⟨q, hqD, hqt⟩ := mem_closure_iff_seq_limit.1 hcl
  have hqid : ∀ m, identD (M x) (q m).1 := fun m => by
    obtain ⟨-, hsi, h1, h2⟩ := Classical.choose_spec (q m).2
    exact (identD_iff (M x) (q m).1 _ h1 h2).2
      (hx n i j (q m) (hqD m) fun k => (hsi k).trans hi2)
  have hlim : identD (M x) p :=
    identD_limit ((continuous_subtype_val.tendsto _).comp hqt) hqid
  have h := (identD_iff (M x) p v hdl (fun k => by
    show regular dWin (v k) φ = regular dWin (v k) (liftT j ψ)
    rw [hψl])).1 hlim
  have hps : p.2.1 = ψ := rfl
  rw [hps, hψl] at h
  exact h

end IGBlueprint.Lib.N24_2
