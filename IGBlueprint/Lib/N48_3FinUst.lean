import IGBlueprint.Lib.N48_3FinDsk
import IGBlueprint.Lib.N48_3FinEnd
import IGBlueprint.Lib.N48_4FinOkk
import IGBlueprint.Lib.N48_1Fin

/-!
# Node 48.3, `UniStep`

`ae_back`: a property which holds almost surely for a random element `F` holds almost surely for the law of `F`; no measurability of the property
is needed. `uniStep`: the disk of the past at `0` which contains a fixed point occurs with positive probability, and its block visits each
component of the rest without interruption.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (Open34_4 wls)
open IGBlueprint.Lib.N48_1Fin (pairG Filled)

theorem Fill.filled {K : ℝ} {G : HGraph} (h : Fill K G) : Filled K G := ⟨h.meas, h.recov, h.cont⟩

/-- **Almost sure properties of a random element are almost sure properties of its law.** -/
theorem ae_back {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → Y} (hF : AEMeasurable F μ) {ν : Measure Y} (hν : ν ≪ μ.map F) {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (F x)) :
    ∀ᵐ y ∂ν, p y := by
  refine hν.ae_le ?_
  let _ := upgradeStandardBorel Y
  have h1 : ∀ᵐ x ∂μ, p (hF.mk F x) := by filter_upwards [h, hF.ae_eq_mk] with x a b using b ▸ a
  obtain ⟨N, n1, n2, n3⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hA := n2.compl.analyticSet_image hF.measurable_mk
  rw [Measure.map_congr hF.ae_eq_mk]
  have hT := InteractingSLE.analyticSet_nullMeasurableSet hA (μ.map (hF.mk F))
  have h2 : (μ.map (hF.mk F)) (hF.mk F '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hF.measurable_mk.aemeasurable hT.compl]
    refine measure_mono_null (fun x hx => ?_) n3
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  refine measure_mono_null (fun y hy => ?_) h2
  rintro ⟨x, hx, rfl⟩
  exact hx (n1 hy)

/-- The law of the field, if its conditional law is constant. -/
theorem given_ac {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {A : Ω → X} {F : Ω → Y}
    {μ : Measure Y} (h : Given P A F fun _ => μ) (hP : P univ ≠ 0) : μ ≪ P.map F := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply_of_aemeasurable h.2.1 hN] at h0
  have h1 := h.2.2.2.2 univ N MeasurableSet.univ hN
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, lintegral_const] at h1
  rw [show {ω | F ω ∈ N} = F ⁻¹' N from rfl, h0] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right hP

theorem uniStep : UniStep := by
  intro h4 K G hK hG hP
  have hk := N36_2Fin.flw hK.1
  have h2 := N48_1Fin.dual_wide hK
  have := isProb_plaw (good hk)
  obtain ⟨L, R, hT⟩ := N36_2Fin.exists_two hk 0
  obtain ⟨q, L', R', i, hq, hT', hi, hL, hR⟩ := N36_2Fin.exists_list hk hT
  obtain ⟨w, hw⟩ := N48_1Fin.cleanStep h4 K (plaw (sd (dual K))) 0 id L R hK this hT.1 hT.2
  set E : Set PlaneField := {x | w ∈ points ((ctr (dual K) x).openSide 0 .left)} with hE
  have hEp : (plaw (sd (dual K))).restrict E univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (hw.trans_le (measure_mono fun x hx => hx.1)).ne'
  obtain ⟨-, h5⟩ := N48_1Fin.givenStep h4 K G hK hG.filled 0 L R hT w
  have h6 := N48_1Fin.blockStep h4 K G hK hG.filled 0 L R hT
  have hOk : ∀ᵐ g ∂JJ K, N48_4Fin.Okk K G g := N48_4Fin.okk_ae hK (by
    filter_upwards [hP, endStep K G hK hG] with g a b using ⟨a, b⟩)
  have mp : Measurable fun g : HField => (g, pairG K G g) := measurable_id.prodMk (N48_1Fin.meas_pairG hG.meas)
  have h7 : Given ((plaw (sd (dual K))).restrict E) (fun x => (wallData L R x, (ctr (dual K) x).side 0 .right,
      offDisk (diskAt (dual K) (wallData L R x) .left (w-0)) 0 (wallSection (dual K) L id x))) (fun x => (diskAt (dual K) (wallData L R x) .left (w-0)).lowerField (dual K) 0
      (wallSection (dual K) L id x)) fun _ => JJ K := by
    have h8 := N73_1Fin.given_map_right h5 measurable_fst
    have e : ((JJ K).map fun g => (g, pairG K G g)).map Prod.fst = JJ K := by
      rw [Measure.map_map measurable_fst mp]; exact Measure.map_id
    rw [show ((criticalPair K).field K) = JJ K from rfl, e] at h8
    exact h8
  have s1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine ae_back h7.2.1 (given_ac h7 hEp) ?_
  have hmE : NullMeasurableSet E (plaw (sd (dual K))) := N48_1Fin.open_null hk hT .left w
  filter_upwards [ae_restrict_of_ae (s := E) h6, N48_4Fin.ae_given h7 hOk, ae_restrict_of_ae (s := E) (N48_1Fin.geo4 h4 hk h2 hq hT'),
    ae_restrict_mem₀ hmE] with x a1 a2 a3 a4
  have hD := a3.many h2 i .left
  rw [hi, hL, hR] at hD
  obtain ⟨d1, d2, -⟩ := N48_1Fin.diskAt_spec hD a4
  set l := diskAt (dual K) (wallData L R x) .left (w-0) with hl
  have e : l.lowerBlock 0 (ctr (dual K) x) = pairG K G (l.lowerField (dual K) 0 (wallSection (dual K) L id x)) := (a1 l d1 d2).2
  obtain ⟨θ, hθ⟩ := past_disk hq a3 h2 hi (l := l) (by rw [hL, hR]; exact d1)
  obtain ⟨⟨Q, hQ⟩, -⟩ := a2
  show N36_2Fin.Uni (pairG K G (l.lowerField (dual K) 0 (wallSection (dual K) L id x)))
  rw [← e]
  exact hθ.uni (Q := Q) (b := N48_4Fin.chr K (l.lowerField (dual K) 0 (wallSection (dual K) L id x))) (by rw [e]; exact hQ)

end IGBlueprint.Lib.N48_3Fin
