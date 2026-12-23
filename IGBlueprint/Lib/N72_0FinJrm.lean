import IGBlueprint.Lib.N72_0FinLtr
import IGBlueprint.Lib.N72_0FinDrp

/-!
# Node 72.0, JoinStep: one null set

`Wish`: what is wanted from a driver and a field on a small window. `null_set`: one measurable set of codes outside of which the wish is true, and which is not
charged by countably many words with one mark, whose marks are dense.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Ltc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_2Fin
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (RadialCode decodeAngle decodeAngle_enc)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_0Fin.Vis
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N27_3K8 (Ob)

variable {K : ℝ} {p : Seed}

/-- What is wanted: the banks exist, and near the start they are the lines read from minus the field. -/
def Wish (V O : Window) (c : Side → Fld O → RayPath) (W : Angle) (ψ : Fld O) : Prop :=
  ∀ r : Radial, r.W = W → AllGen W → (∃ Z, Is Z (liftC r)) ∧ ∀ Z, Is Z (liftC r) → ∀ s, Same (Vis.bk r Z s) (LSet (c s) V (-ψ))

theorem restrict_neg {O : Window} (hO : O ≤ dWin) (T : DiskField) : restrictField O (-T) = -restrictField O T := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hO, neg_apply, neg_apply, N2_3R.restrictField_apply hO]

/-- **One null set.** -/
theorem null_set (hp : p.sector K) (H : OneMark K p) (h72 : N72_2Fin.Stm72_2) (hρ : avoid K ≤ (p.exteriorSeed K).ρ) {V O : Window}
    {c : Side → Fld O → RayPath} (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O) (hV : closure (points V) ⊆ Metric.ball 0 1)
    (hc : ∀ s, Reads p (s.θ+π) V O (c s)) (hl : ∀ s φ, Ln p V (rayDecode (c s φ))) :
    ∃ N : Set (PCode × Fld O), MeasurableSet N ∧ (∀ W ψ, Continuous W → (enc W, ψ) ∉ N → Wish V O c W ψ) ∧
      ∀ α β : ℚ, (0 : ℝ) ≤ α → (α : ℝ) < β → (β : ℝ) ≤ fullTurn → ∃ v : ℝ, -v ∈ Ioo (α : ℝ) β ∧
        ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ), (enc y.1.W, restrictField O y.2) ∉ N := by
  have hK4 : 4 < K := hp.1
  have hK : 0 < K := by linarith
  have hOD : O ≤ dWin := (hO 0).le
  have hρ' : -2 < (p.exteriorSeed K).ρ := by unfold avoid at hρ; linarith
  let B : Set (PCode × Fld O) := {z | ¬Wish V O c (decodeAngle z.1) z.2}
  let m : DiskPair → PCode × Fld O := fun y => (enc y.1.W, restrictField O y.2)
  have hm : Measurable m := (OneStrong.measurable_enc.comp ((Measurable.of_eval fun t => LbFin.measurable_W_apply t).comp measurable_fst)).prodMk
    ((N25_2.measurable_restrictField hOD).comp measurable_snd)
  have h1 : ∀ i : ℚ × ℚ, ∃ N : Set (PCode × Fld O), MeasurableSet N ∧ B ⊆ N ∧ ((0 : ℝ) ≤ i.1 → (i.1 : ℝ) < i.2 → (i.2 : ℝ) ≤ fullTurn → ∃ v : ℝ, -v ∈ Ioo (i.1 : ℝ) i.2 ∧
        ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ), m y ∉ N) := by
    intro i
    by_cases hi : (0 : ℝ) ≤ i.1 ∧ (i.1 : ℝ) < i.2 ∧ (i.2 : ℝ) ≤ fullTurn
    swap
    · exact ⟨univ, MeasurableSet.univ, subset_univ _, fun a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hi⟩
    obtain ⟨v, hv, hG⟩ := one_mark_at hp H hO hV hc hl hi.1 hi.2.1 hi.2.2 0
    rw [zero_sub] at hv
    have hv1 : v + 2 * π ∈ Ioo 0 (2 * π) := by
      have h2 := hi.2.2; unfold fullTurn at h2
      constructor <;> linarith [hv.1, hv.2, hi.1]
    have hlg : (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ).legal := N28_2P3.one_legal hρ' ⟨by linarith [hv1.1], by linarith [hv1.2]⟩
    have hL := N35_2Fin.diskK_spec K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) hK
    set P := diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ) with hP
    have hpr : IsProbabilityMeasure P := hL.1.2 _ hlg.1
    have h3 := Bas.one_banks h72 hK4 p.b hρ hv1
    rw [show v + 2 * π - 2 * π = v by ring] at h3
    have h4 := ae_pair (hL.2 _ hlg.1).1.1 h3
    have h5 := rg_ae (p := p) (C := (p.exteriorSeed K).C + (p.exteriorSeed K).P) hp hlg
    have h6 : ∀ᵐ z ∂P.map m, Wish V O c (decodeAngle z.1) z.2 := by
      refine ae_map_of_ae' (p := fun z => Wish V O c (decodeAngle z.1) z.2) hm (N24_2Fin.stdAe_pair (h5.mono fun _ h => h.1)) (stdAe_std _) ?_
      filter_upwards [hG, h4, h5] with y y1 y2 y3
      show Wish V O c (decodeAngle (enc y.1.W)) (restrictField O y.2)
      rw [decodeAngle_enc y3.1.1]
      intro r hr hA
      have e : liftC r = liftC y.1 := lift_add (c := 0) y2.1 (by rw [hr]; exact hA) (by rw [hr]; simp)
      rw [e]
      refine ⟨y2.2, fun Z hZ s => ?_⟩
      have h7 := y1 Z hZ s
      rw [restrict_neg hOD] at h7
      have h8 : Vis.bk r Z s = Vis.bk y.1 Z s := by unfold Vis.bk; rw [hr]
      rw [h8]; exact h7
    refine ⟨toMeasurable (P.map m) B, measurableSet_toMeasurable _ _, subset_toMeasurable _ _, fun _ _ _ => ⟨v, hv, ?_⟩⟩
    have h7 : (P.map m) (toMeasurable (P.map m) B) = 0 := by rw [measure_toMeasurable]; exact h6
    exact ae_of_ae_map hm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h7)
  choose N hN1 hN2 hN3 using h1
  refine ⟨⋂ i, N i, MeasurableSet.iInter hN1, fun W ψ hW h => ?_, fun α β h1 h2 h3 => ?_⟩
  · rw [mem_iInter, not_forall] at h
    obtain ⟨i, hi⟩ := h
    have h2 : (enc W, ψ) ∉ B := fun h => hi (hN2 i h)
    have h3 : Wish V O c (decodeAngle (enc W)) ψ := not_not.1 h2
    rwa [decodeAngle_enc hW] at h3
  · obtain ⟨v, hv, h4⟩ := hN3 (α, β) h1 h2 h3
    exact ⟨v, hv, h4.mono fun y hy h => hy (mem_iInter.1 h _)⟩

end IGBlueprint.Lib.N72_0Fin.Ltc
