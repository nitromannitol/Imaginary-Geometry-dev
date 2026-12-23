import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.N43_5FinInD

/-!
# Node 43.5: the records of the second stage at all times

`RecAt K w z t r M`: `r` is the record at the time `t`, and `M` its mean. `exists_recAt`: it exists for every `t`. `sig_le`: the
record at `t` is a function of the record at the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (fib GaussOn recT core normS RC cutStage)

variable {K : ℝ} {w : Word} {z : ℂ}

/-- The record at the time `t` with its mean. -/
structure RecAt (K : ℝ) (w : Word) (z : ℂ) (t : ℝ≥0∞) (r : HField → RC) (M : HField → HField) : Prop where
  prob : IsProbabilityMeasure (w.unsigned K).law
  fam : Fam (w.unsigned K).law (dual K) (cod K w z) (ES w z) (US z) (mS K z) (vS K w z) (TS z t) r (BS z)
  stop : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → ∃ σ, Stop K w z t (r h) h σ
  kern : Kern (w.unsigned K).law (recF K w z r) remS M
  char : ∀ φ : HTest, (w.unsigned K).law[fun h : HField => cis (h φ) | observed fun h => (cod K w z h, r h)] =ᵐ[(w.unsigned K).law]
    fun h => charGaussian (M h φ) (greenCov (H \ remS (recF K w z r h)) φ φ)
  sig : readSigma (w.unsigned K).law (recF K w z r) = readSigma (w.unsigned K).law fun h => (cod K w z h, r h)
  dead : ∃ ρ₀, ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∉ ES w z → r h = ρ₀
  word : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z →
    pullAdd hWin (chR (US z) (cod K w z h, r h)) (suR (dual K) (mS K z) (cod K w z h, r h)) (M h) =
      regular hWin ((wordF (dual K) (cod K w z) (US z) (mS K z) (vS K w z) (TS z t) h).mean (dual K))

theorem exists_recAt (h25 : R25.Repaired25_6) (h27 : IGBlueprint.Lib.Stm.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (t : ℝ≥0∞) :
    ∃ r M, RecAt K w z t r M := by
  have hk := dual_flowing hK
  have hP : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law hk.1 (steps_valid K w)
  have : StandardBorelSpace RC := N42_1Fin.borel_RC
  have : StandardBorelSpace (RayStd × RC) := StandardBorelSpace.prod
  have hF := ae_facts h25 h27 hK hw hz
  obtain ⟨M₀, hM₀⟩ := exists_first h25 h27 hK hw hz
  obtain ⟨Y, V, τ, G, R⟩ := exists_rep h25 h27 hK hw hz
  obtain ⟨r, fam, hr, hdead⟩ := exists_fam hK hz hF hM₀ R t
  have hreg := ae_regS hK hz hF hM₀ R
  have hs := exists_stopped h25 h27 hK hw hz hF hreg hr
  have hF' := aem_recF hK hz hF fam.mr hs
  have hd : Measurable fun h => (cod K w z h, r h) := fam.mc.prodMk fam.mr
  have sig : readSigma (w.unsigned K).law (recF K w z r) = readSigma (w.unsigned K).law fun h => (cod K w z h, r h) :=
    le_antisymm (sig_fun hd (Φ := fun p => (p, crv w z p)) (ae_of_all _ fun h => rfl))
      (N42_1Fin.readSigma_mono_of (f := fun y : YR => y.1) measurable_fst (ae_of_all _ fun _ => rfl))
  have hdom : ∀ᵐ h ∂(w.unsigned K).law, domF (dual K) (cod K w z) (ES w z) (US z) (mS K z) (vS K w z) (TS z t) (BS z) h = H \ remS (recF K w z r h) := by
    filter_upwards [hF, hs] with h f a using dom_eq f a
  have hv : ∀ φ : HTest, AEMeasurable (fun h => N42_1Fin.gc (domF (dual K) (cod K w z) (ES w z) (US z) (mS K z) (vS K w z) (TS z t) (BS z) h) φ φ) (w.unsigned K).law :=
    fun φ => ((mea_cov φ).comp_aemeasurable hF').congr (hdom.mono fun h e => by
      show _ = greenCov (domF (dual K) (cod K w z) (ES w z) (US z) (mS K z) (vS K w z) (TS z t) (BS z) h) φ φ
      rw [e]; rfl)
  have hchar : ∀ φ : HTest, (w.unsigned K).law[fun h : HField => cis (h φ) | observed fun h => (cod K w z h, r h)] =ᵐ[(w.unsigned K).law]
      fun h => charGaussian ((w.unsigned K).law[fun h : HField => h φ | observed fun h => (cod K w z h, r h)] h) (greenCov (H \ remS (recF K w z r h)) φ φ) := fun φ => by
    filter_upwards [fam.char hk.1 φ (hv φ), hdom] with h a1 a2
    rw [a1, a2]
  obtain ⟨M, -, k, hc⟩ := kern_of_char (P := (w.unsigned K).law) (m := (w.unsigned K).mean) rfl (mean_unsigned K w) int_unsigned hd hF' sig
    (S := remS) (fun O hO _ => sets_rem hO) (A := fun h => H \ remS (recF K w z r h))
    (ae_of_all _ fun h => ⟨QuantumZipper.isOpen_H.sdiff ((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _)), rfl⟩) hchar
  refine ⟨r, M, hP, fam, hs, k, hc, sig, hdead, ?_⟩
  -- measurable versions of the active field and of the word
  have hσ : Measurable fun h => (min (min t (τ h)) (Y h).life).toNNReal :=
    ENNReal.measurable_toNNReal.comp ((measurable_const.min R.mτ).min (PathMeasurable.measurable_life.comp R.mY))
  have hG' := N37_3Hc.measurable_active' (N42_1Fin.measurable_fixS.comp R.mY) (fun _ => N42_1Fin.fixS_cont _) (fun _ => N42_1Fin.fixS_zero _) hσ R.mG (dual K)
  have hV' := N42_1Fin.measurable_reword (N42_1Fin.measurable_normS.comp R.mY) (fun _ => N42_1Fin.cont_normS _) hσ R.mV
  have h1 := fam.word_id hk.1 hG' ?_ hV' ?_ (A := fun h => H \ remS (recF K w z r h))
    (ae_of_all _ fun h => ⟨QuantumZipper.isOpen_H.sdiff ((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _)), sdiff_subset⟩) hc
    (by filter_upwards [hreg, hr] with h a b hE using ⟨a hE, b hE⟩)
  · filter_upwards [h1, hs] with h a b hE
    obtain ⟨σ, s⟩ := b hE
    exact a hE (by rw [s.cut]; exact ENNReal.coe_lt_top)
  · filter_upwards [R.eq] with h a hE
    obtain ⟨c1, -, c3, c4⟩ := a hE
    show _ = (N42_1Fin.fixS (Y h)).active (dual K) (G h) _
    rw [c1, c3, c4]; rfl
  · filter_upwards [R.eq, hreg] with h a b hE
    obtain ⟨c1, c2, c3, -⟩ := a hE
    show _ = (normS (Y h)).reword (V h) _
    rw [c1, c2, c3, N42_1Fin.normS_eq (N2_3.good_of_regular (N42_1Fin.regular_of (b hE).1 (b hE).2))]; rfl

/-- The stage stopped at `t`, from the record at the end. -/
def cutAt (t : ℝ≥0∞) (ρ : RC) : RC :=
  let a := (N42_1Fin.decR ρ).1
  N42_1Fin.encR (RootData.stopped a (min t a.life).toNNReal, decide ((N42_1Fin.decR ρ).2 = true ∧ a.life ≤ t))

theorem stopped_stopped (a : Stage) {s s' : ℝ≥0} (h : s ≤ s') : RootData.stopped (RootData.stopped a s') s = RootData.stopped a s := by
  have e : (min s' ∘ min s : ℝ≥0 → ℝ≥0) = min s := funext fun x => min_eq_right ((min_le_left _ _).trans h)
  have e' : ∀ x : ℝ≥0, min s' (min s x) = min s x := fun x => min_eq_right ((min_le_left _ _).trans h)
  unfold RootData.stopped Drive.stopW
  simp only [e', Function.comp_assoc, e]

/-- **Earlier records are read from the last one.** -/
theorem cut_eq {h : HField} {t : ℝ≥0∞} {ρ ρ' : RC} {σ σ' : ℝ≥0} (s : Stop K w z t ρ h σ) (s' : Stop K w z ⊤ ρ' h σ') : ρ = cutAt t ρ' := by
  have e1 : (N42_1Fin.decR ρ').1.life = σ' := by rw [s'.cut]; rfl
  have h0 : (σ' : ℝ≥0∞) = (inp K w z h).slit.hit (inp K w z h) := by rw [s'.time, min_eq_right le_top]
  have h1 : (min t (σ' : ℝ≥0∞)) = σ := by rw [h0, s.time]
  have hl : (σ' : ℝ≥0∞) ≤ (stS K w z h).life := s'.le_life
  have hreg := N42_1Fin.regular_of s.reg s.pos
  have h2 : ∀ {t : ℝ≥0∞} {ρ : RC} {σ : ℝ≥0}, Stop K w z t ρ h σ → N42_1Fin.decR ρ = (RootData.stopped (stS K w z h) σ, decide ((stS K w z h).life ≤ σ)) := by
    intro t ρ σ s
    rw [s.read]
    have h6 := Live.dec (T := TS z t (cod K w z h)) (h := h) (k := dual K) (v := vS K w z (cod K w z h)) (U := US z (cod K w z h)) (m := mS K z (cod K w z h)) ⟨s.reg, s.pos⟩
    refine h6.trans ((N42_1Fin.recT_eq (TS z t (cod K w z h)) hreg).trans ?_)
    show core (stS K w z h) (min (TS z t (cod K w z h) (stS K w z h)) (stS K w z h).life) = _
    rw [s.life]
    unfold core cutStage
    rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe]
  have h3 : ρ = N42_1Fin.encR (N42_1Fin.decR ρ) := by
    have h6 := Live.dec (T := TS z t (cod K w z h)) (h := h) (k := dual K) (v := vS K w z (cod K w z h)) (U := US z (cod K w z h)) (m := mS K z (cod K w z h)) ⟨s.reg, s.pos⟩
    conv_lhs => rw [s.read]
    rw [s.read]
    exact (congrArg N42_1Fin.encR h6).symm
  unfold cutAt
  rw [h3, h2 s, h2 s']
  show _ = N42_1Fin.encR (RootData.stopped (RootData.stopped (stS K w z h) σ') (min t (σ' : ℝ≥0∞)).toNNReal, decide (decide ((stS K w z h).life ≤ σ') = true ∧ (σ' : ℝ≥0∞) ≤ t))
  rw [h1, ENNReal.toNNReal_coe, stopped_stopped _ (ENNReal.coe_le_coe.1 (h1 ▸ min_le_right _ _))]
  congr 2
  refine decide_eq_decide.2 ?_
  rw [decide_eq_true_iff]
  constructor
  · intro h4
    have h5 : (σ : ℝ≥0∞) ≤ σ' := h1 ▸ min_le_right _ _
    refine ⟨h4.trans h5, hl.trans (h4.trans ?_)⟩
    rw [← h1]; exact min_le_left _ _
  · rintro ⟨h4, h5⟩
    rw [← h1, min_eq_right h5]; exact h4

/-- **The records are nested.** -/
theorem sig_le {t : ℝ≥0∞} {r r' : HField → RC} {M M' : HField → HField} 
    (a : RecAt K w z t r M) (b : RecAt K w z ⊤ r' M') :
    readSigma (w.unsigned K).law (recF K w z r) ≤ readSigma (w.unsigned K).law (recF K w z r') := by
  have := a.prob
  have : StandardBorelSpace RC := N42_1Fin.borel_RC
  have : StandardBorelSpace (RayStd × RC) := StandardBorelSpace.prod
  rw [a.sig, b.sig]
  classical
  obtain ⟨ρ₀, h0⟩ := a.dead
  refine sig_fun (b.fam.mc.prodMk b.fam.mr) (Φ := fun p : RayStd × RC => (p.1, if p.1 ∈ ES w z then cutAt t p.2 else ρ₀)) ?_
  filter_upwards [a.stop, b.stop, h0] with h a1 a2 a3
  refine Prod.ext rfl ?_
  show r h = ite _ _ _
  by_cases hE : cod K w z h ∈ ES w z
  · obtain ⟨σ, s⟩ := a1 hE
    obtain ⟨σ', s'⟩ := a2 hE
    rw [ite_eq_left hE]; exact cut_eq s s'
  · rw [ite_eq_right hE]; exact a3 hE

end IGBlueprint.Lib.N43_5Fin
