import IGBlueprint.Lib.N72_6FinFibGro
import IGBlueprint.Lib.N66_1FinLaw

/-!
# Node 72.6, `FibreStep`: a free field with the heights of a word

`mean_of_heights`: let `Φ` be a free field of the half-plane around a harmonic function `m` which grows at most logarithmically. If `Φ` has the heights of the
step data `b` off a countable closed set, then `m` is the mean of `b`. `law_of_heights`: then the law of `Φ` is the law of `b`. This is the proof of
`N66_1Fin.cell_mean` for an arbitrary mean `m`, in place of the mean in a chart with the winding of this chart, and for an arbitrary probability space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Fib

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (ivt)
open IGBlueprint.Lib.N66_1Fin (Heights vanish_count lim_of_bv reg_eq)
open LQGMetric (IsZBGFFProcess)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : Ω → HField} {m : ℂ → ℝ} {b : Steps}

theorem mean_of_heights (hb : b.valid) (hm : Measurable Φ) (hw : Harmonic H m) (hB : Bd m)
    (hz : IsZBGFFProcess hWin (fun φ g => Φ g φ - ∫ z, m z * φ z) μ) (hh : ∀ᵐ g ∂μ, Heights b (Φ g)) : ∀ z ∈ H, m z = b.mean z := by
  have hwc : ContinuousOn m H := harm_cont hw
  obtain ⟨p1, ⟨C, p2⟩, p3⟩ := N25_6Fin.mean_spec hb
  have hbc : ContinuousOn b.mean H := harm_cont p1
  -- the residual is good
  obtain ⟨E, -, hE1, hE2⟩ := N28_3.exists_boundary_good_set
  have hN : LQGMetric.IsZeroBoundaryGFF hWin (fun g => Φ g - regular hWin m) μ := by
    refine ⟨?_, ?_⟩
    · have h2 := (N25_2.measurable_add_fld (-regular hWin m)).comp hm
      have e : (fun g => Φ g - regular hWin m) = (fun S : HField => S + -regular hWin m) ∘ Φ := funext fun g => sub_eq_add_neg _ _
      rw [e]; exact h2
    convert hz using 2 with φ
    funext g
    show Φ g φ - regular hWin m φ = _
    rw [reg_eq hwc]
  obtain ⟨g, hgE, F, f1, f2, f3⟩ := ((hE1 hN).and hh).exists
  have hgood : N62_1Fin.Good (Φ g - regular hWin m) := hE2 _ hgE
  set D : ℂ → ℝ := fun z => m z - b.mean z with hD
  have hDh : Harmonic H D := fun z hz => (hw z hz).sub (p1 z hz)
  have hDc : ContinuousOn D H := hwc.sub hbc
  have hDb : Bd D := (hB.add ((bd_bdd p2).smul (-1))).congr fun z _ => by simp only [hD]; ring
  have hb1 : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ chartBound (fun w => D (w + x)) r := fun x => ⟨1, one_pos, hDb.1 x⟩
  have key := vanish_count hDh (F := F ∪ b.changes) (f1.union b.changes.finite_toSet.isClosed) (f2.union b.changes.countable_toSet) (fun x hx => ?_) hb1
    ⟨1, one_pos, hDb.2⟩
  · exact fun z hz => sub_eq_zero.1 (key z hz)
  · have hxF : x ∉ F := fun h => hx (Or.inl h)
    have hxb : x ∉ b.changes := fun h => hx (Or.inr h)
    obtain ⟨J, j1, j2, j3⟩ := f3 x hxF
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (b.changes.finite_toSet.isClosed.isOpen_compl) x hxb
    have hcst : ∀ y ∈ ball x ε, b.value y = b.value x := fun y hy =>
      N47_2FinLaw.valid_const hb (convex_ball x ε).isPreconnected (disjoint_left.2 fun z hz hz' => hball hz hz') _ hy _ (mem_ball_self hε)
    refine lim_of_bv hDh (T := regular hWin D) (reg_eq hDc) (j1.inter isOpen_ball) ⟨j2, mem_ball_self hε⟩ (hb1 x) ?_
    intro Q q1 q2 q3 Ψ q4 q5
    refine ⟨Eventually.of_forall fun n => N62_1Fin.thin_sub q1 q2 (q4 n) n, ?_⟩
    have a1 := (j3 Q q1 q2 (fun y hy => (q3 hy).1) Ψ q4 q5).2
    have a2 := N62_1Fin.bv_zero hgood q1 q2 q4 q5
    have a3 := N62_1Fin.mean_lim (u := b.mean) (v := b.value x) (I := J ∩ ball x ε)
      (fun t ht => by rw [← hcst t ht.2]; exact p3 t fun h => hball ht.2 h) q1 q2 q3 q4 q5
    have a4 := (a1.sub a2).sub a3
    simp only [sub_zero] at a4
    refine a4.congr fun n => ?_
    have hts := N62_1Fin.thin_sub q1 q2 (q4 n) n
    set φ := asTest hWin (thinTest (Ψ n) n)
    have e1 : ∀ z, (φ : ℂ → ℝ) z = thinTest (Ψ n) n z := N59_2Fin.asTest_thin hts
    have i1 := N27_1Fin.integrable_harm hbc φ φ.tsupport_subset
    have i2 := N27_1Fin.integrable_harm (A := H) (g := fun _ => b.value x) continuousOn_const φ φ.tsupport_subset
    have i3 := N27_1Fin.integrable_harm hwc φ φ.tsupport_subset
    have e2 : ∫ w, b.value x * φ w = b.value x * ∫ w, Ψ n w := by
      rw [integral_const_mul]
      congr 1
      have h2 := N59_2Fin.integral_thin_mul (Ψ n) n fun _ => 1
      simp only [one_mul] at h2
      rw [← h2]
      exact integral_congr_ae (ae_of_all _ e1)
    have e3 : ∫ w, (b.mean w - b.value x) * thinTest (Ψ n) n w = (∫ w, b.mean w * φ w) - b.value x * ∫ w, Ψ n w := by
      rw [← e2, ← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun w => by show _ * thinTest (Ψ n) n w = _; rw [← e1]; ring)
    have e4 : regular hWin D φ = (∫ w, m w * φ w) - ∫ w, b.mean w * φ w := by
      rw [reg_eq hDc, ← integral_sub i3 i1]
      exact integral_congr_ae (ae_of_all _ fun w => sub_mul _ _ _)
    have e5 : (Φ g - regular hWin m) φ = Φ g φ - ∫ w, m w * φ w := by
      show Φ g φ - regular hWin m φ = _
      rw [reg_eq hwc]
    rw [e3, e4, e5]; ring

/-- **The law of a free field with the heights of `b`.** -/
theorem law_of_heights (hb : b.valid) (hm : Measurable Φ) (hw : Harmonic H m) (hB : Bd m)
    (hz : IsZBGFFProcess hWin (fun φ g => Φ g φ - ∫ z, m z * φ z) μ) (hh : ∀ᵐ g ∂μ, Heights b (Φ g)) : μ.map Φ = b.law := by
  have h1 := mean_of_heights hb hm hw hB hz hh
  have hbc : ContinuousOn b.mean (points hWin) := harm_cont (N25_6Fin.mean_spec hb).1
  refine N9_5Fin.gff_eq N7_1F.hWin_adm (hbc.locallyIntegrableOn hWin.isOpen.measurableSet) ⟨inferInstance, hm, ?_⟩
  convert hz using 2 with φ
  funext g
  rw [N7_1F.integral_congr_H (fun z hz => (h1 z hz).symm) φ]

end IGBlueprint.Lib.N72_6Fin.Fib
