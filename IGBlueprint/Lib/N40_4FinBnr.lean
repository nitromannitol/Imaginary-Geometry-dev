import IGBlueprint.Lib.N40_4FinAdd
import IGBlueprint.Lib.N40_4FinRcg
import IGBlueprint.Lib.N39_3FinGss
import IGBlueprint.Lib.N29_8PropDet
import IGBlueprint.Lib.N21_2FinGreen

/-!
# Node 40.4: the residual of the disk field given the state

`Lw.green`: given the state, the field in the disk less the harmonic function of the word is, in the punctured disk, a
centred field with the Green function of the punctured disk.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep

variable {p : Seed} {K θ : ℝ} {S : List (ℝ × ℤ)} {j : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The field in the disk less its mean. -/
def rsd (p : Seed) (x : St × DiskField) : Fld punctured :=
  restrictField punctured (x.2 - regular dWin (x.1.2.2.2.2.harmonic p.q p.C))

theorem measurable_cen (p : Seed) : Measurable fun x : St × DiskField => x.2 - regular dWin (x.1.2.2.2.2.harmonic p.q p.C) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  exact ((N25_2.measurable_eval φ).comp measurable_snd).sub
    ((N25_2.measurable_eval φ).comp ((measurable_harm p).comp measurable_fst.snd.snd.snd.snd))

theorem measurable_rsd (p : Seed) : Measurable (rsd p) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : (fun x => rsd p x φ) = fun x : St × DiskField => (x.2 - regular dWin (x.1.2.2.2.2.harmonic p.q p.C)) (asTest dWin φ) :=
    funext fun x => N4_7.restrictField_apply punctured_le _ φ
  rw [e]
  exact (N25_2.measurable_eval _).comp (measurable_cen p)

/-- The puncture does not change the energy of a test away from the centre. -/
theorem green_punc (φ : Test punctured) : greenCov (points dWin) (asTest dWin φ) (asTest dWin φ) =
    greenCov (points punctured) φ φ := by
  have hp : points punctured = D \ {0} := (isOpen_ball.sdiff isClosed_singleton).interior_eq
  have h0 : (0 : ℂ) ∉ tsupport (φ : ℂ → ℝ) := fun h => by
    have := φ.tsupport_subset h
    have h1 : (0 : ℂ) ∈ points punctured := this
    rw [hp] at h1; exact h1.2 rfl
  have h2 : (asTest dWin φ : ℂ → ℝ) = φ := funext fun z => N4_7.asTest_apply punctured_le φ z
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport (φ : ℂ → ℝ)).isOpen_compl 0 h0
  have hz : ∀ z ∈ ball (0 : ℂ) ε, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport (hball hz)
  rw [h2, hp, points_dWin]
  exact (N21_2Fin.greenCov_congr_of measurableSet_ball hz hz fun μ hμ =>
    N21_2Fin.dualNormSq_puncture isOpen_ball 0 hε hμ).symm

/-- **The residual given the state.** -/
theorem Lw.green [IsProbabilityMeasure P] {X : Ω → St × DiskField} (hq : 0 < p.q) (hX : Lw p S j P X) :
    GreenGiven P (readSigma P fun ω => (X ω).1) (fun ω => rsd p (X ω)) (fun _ => 0) (fun _ => points punctured) := by
  obtain ⟨κ, hκ, hκe⟩ := exists_ker (p := p) hq
  have h0 : AEMeasurable (fun _ : Ω => (0 : Fld punctured)) P := aemeasurable_const
  refine ⟨h0, fun B _ => ?_, fun φ => ?_⟩
  · obtain ⟨A, hA, h⟩ := N26_1Fin.known_const (P := P) (0 : Fld punctured) B
    exact ⟨A, (bot_le : ⊥ ≤ readSigma P fun ω => (X ω).1) A hA, h⟩
  let g : St × DiskField → ℂ := fun x => cis ((x.2 - regular dWin (x.1.2.2.2.2.harmonic p.q p.C)) (asTest dWin φ))
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hg : Measurable g := hcis.measurable.comp ((N25_2.measurable_eval _).comp (measurable_cen p))
  have h1 := ce_two (P := P) hX.meas.fst.aemeasurable hX.meas.snd.aemeasurable (κ := κ) (hX.eq_comp hκe).symm hg
    fun z => (N21_2Fin.norm_cis _).le
  have e1 : (fun ω => cis (rsd p (X ω) φ)) = fun ω => g ((X ω).1, (X ω).2) :=
    funext fun ω => congrArg cis (N4_7.restrictField_apply punctured_le _ φ)
  show P[fun ω => cis (rsd p (X ω) φ) | _] =ᵐ[P] _
  rw [e1]
  refine h1.trans ?_
  filter_upwards [hX.good] with ω ⟨e, he⟩
  rw [hκe _ he.ord]
  have hlaw (a : CircleWord) : fieldLaw p a = (gffLaw dWin fun _ => (0:ℝ)).map fun h => h + regular dWin (a.harmonic p.q p.C) :=
    N21_1Pair.diskGffLaw_eq_map_add ((contOn_harmonic a p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet)
  have hgs : AEStronglyMeasurable (fun k => g ((X ω).1, k)) ((gffLaw dWin fun _ => (0:ℝ)).map
      fun h => h + regular dWin ((X ω).1.2.2.2.2.harmonic p.q p.C)) :=
    (hg.comp (measurable_prodMk_left (x := (X ω).1))).aestronglyMeasurable
  rw [hlaw, integral_map (N25_2.measurable_add_fld _).aemeasurable hgs]
  have e2 : ∀ h : DiskField, g ((X ω).1, h + regular dWin ((X ω).1.2.2.2.2.harmonic p.q p.C)) = cis (h (asTest dWin φ)) := fun h => by
    show cis ((h + _ - _) _) = _
    rw [add_sub_cancel_right]
  simp only [e2]
  rw [← green_punc]
  exact N39_3Fin.char_zero greenian_dWin.2 (asTest dWin φ)

end IGBlueprint.Lib.N40_4Fin
