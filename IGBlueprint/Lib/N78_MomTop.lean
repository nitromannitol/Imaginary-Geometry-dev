import IGBlueprint.Lib.N78_MomRst
import IGBlueprint.Lib.N79_1TwoGraphs
import IGBlueprint.Lib.N79_1PosShoCrv

/-!
# Node 78.1, `ContMergeStep`: the assembly

`contMergeStep_of`: `ContMergeStep` from the six parts of `N78_MomTxt`. When the seed line ends at the pole both sides are the constant curve. Otherwise the
rest of the boundary line and the continuation begin together and never separate (`go_on`, `BankStep`), and both end at the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mom

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N79_1Pos (discRay subarc_eq)
open IGBlueprint.Lib.N79_1Cov (discOut)

variable {q : ℝ} {w : Word} {z : ℂ}

/-- The stem of the arrival is the seed line. -/
theorem ae_stem (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, (arr q w z h).stem = seedCurve q w z 0 h := by
  obtain ⟨hv, -, -⟩ := n43_2 q 0 (N7_1H.stepsOf q w) z hq (N7_1H.stepsOf_valid _ _) hz
  have hs : SeedLine q w z 0 (halfRay q 0 (N7_1H.stepsOf q w) z) := by
    refine ⟨hv.1, ?_⟩
    have hm : (N7_1H.stepsOf q w).mean = w.mean q := by
      show Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w.heights q) (N7_1H.marksF w : Set ℝ)) = _
      rw [N7_1H.coe_marksF]
      rfl
    have h1 := Eq.mp (ite_eq_right (c := (Background.proper hWin (N7_1H.stepsOf q w).mean).U = ⊤) N25_6Fin.hWin_ne_top) hv.2.2.2
    rw [law_eq, hm] at h1
    exact h1
  filter_upwards [seedLine_unique hq hz hs (N78_Msp.seedLine_all hq w hz 0)] with h h1
  show Ray.limitPath hWin z (halfRay q 0 (N7_1H.stepsOf q w) z h) = _
  rw [h1]; rfl

theorem part_self (X : Curve) (t : ℝ) : X.part t t = Curve.const (X.run t) := by
  unfold Curve.part Curve.const
  refine congrArg _ (funext fun s => ?_)
  show X.run (t + (t - t) * s) = _
  rw [sub_self, zero_mul, add_zero]

/-- After its end point a simple curve is constant. -/
theorem after_pole {X L : Curve} (hX : X.Simple) (h1 : X.run 1 = pole) (hL : L.finish = pole) : afterEnd X L = Curve.const pole := by
  have h : X.firstTime {L.finish} = 1 := by
    refine le_antisymm (N37_3.firstTime_mem _ _).2 (le_csInf (insert_nonempty _ _) ?_)
    rintro t (rfl | ⟨ht, hm⟩)
    · exact le_rfl
    · exact (hX ht ⟨zero_le_one, le_rfl⟩ ((mem_singleton_iff.1 hm).trans (hL.trans h1.symm))).ge
  unfold afterEnd
  rw [h, part_self, h1]

/-- The first time at a point of the curve. -/
theorem first_at {X : Curve} {x : Sph} (hx : x ∈ X.trace) (hx1 : x ≠ X.run 1) : X.firstTime {x} ∈ Ico (0:ℝ) 1 ∧ X.run (X.firstTime {x}) = x := by
  obtain ⟨h1, h2, -⟩ := N79_1Graphs.firstTime_mem (c := X) isClosed_singleton (by obtain ⟨t, ht, e⟩ := hx; exact ⟨t, ht, e⟩)
  have h3 := mem_singleton_iff.1 h2
  exact ⟨⟨h1.1, h1.2.lt_of_ne fun h => hx1 (by rw [← h3, h])⟩, h3⟩

/-- A point of the closed half-plane other than the pole is in the half-plane or real. -/
theorem half_or_real {x : Sph} (hx : x ∈ closure half) (hp : x ≠ pole) : x ∈ half ∨ ∃ y : ℝ, x = realPt y := by
  obtain ⟨v, rfl, hv⟩ := N79_1Clo.half_mem hx hp
  rcases hv.lt_or_eq with h | h
  · exact Or.inl ⟨v, h, rfl⟩
  · exact Or.inr ⟨v.re, congrArg pt (Complex.ext rfl (by simp [← h]))⟩

/-- A stopped simple curve with a nontrivial piece is simple. -/
theorem through_simple {A R : Curve} (hA : A.Simple) (hR : R.Simple) {S : Set Sph} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : (A.part a b).subarc (R.through S)) : (R.through S).Simple := by
  have hT := N37_3.firstTime_mem R S
  rcases hT.1.eq_or_lt with h0 | h0
  · exfalso
    obtain ⟨u, v, hu, huv, hv, e⟩ := subarc_eq hA ha hab hb h
    have hc : ∀ x ∈ Icc (0:ℝ) 1, (R.through S).run x = R.run 0 := fun x hx => by
      have h1 : (R.through S).run x ∈ (R.through S).trace := mem_image_of_mem _ hx
      unfold Curve.through at h1 ⊢
      rw [← h0, N15_1.trace_part R le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at h1
      rw [← h0]; exact h1
    have e1 := (N47_3Fin.run_part_zero A a b).symm.trans ((congrArg Curve.start e.symm).trans ((N47_3Fin.run_part_zero _ u v).trans (hc u ⟨hu, huv.le.trans hv⟩)))
    have e2 := (N47_3Fin.run_part_one A a b).symm.trans ((congrArg Curve.finish e.symm).trans ((N47_3Fin.run_part_one _ u v).trans (hc v ⟨hu.trans huv.le, hv⟩)))
    exact hab.ne (hA ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ (e1.trans e2.symm))
  · exact N4_5B.simple_part hR le_rfl h0 hT.2

/-- **`ContMergeStep`** from its six parts. -/
theorem contMergeStep_of (h1 : LandStep) (h2 : ShapeStep) (h3 : BeginStep) (h4 : InnerStep) (h5 : RealStep) (h6 : BankStep) : ContMergeStep := by
  intro p hp j z hz
  have hq := hp.1
  have hw := moving_legal hp j
  filter_upwards [h1 p hp j z hz, h2 p hp j z hz, h3 p hp j z hz, h4 p hp j z hz, h5 p hp j z hz, h6 p hp j z hz, ae_stem (w := movingWord p j) hq hz,
    ae_chordX hq hw, ae_runs hq hw, ae_rays_apart (w := movingWord p j) hq, ae_lines_apart (w := movingWord p j) hq,
    ae_lines_simple (w := movingWord p j) hq] with h a1 a2 a3 a4 a5 a6 hst hX hR n1 n2 n3 hM
  set L := seedCurve p.q (movingWord p j) z 0 h with hLd
  set X := graphPath p.q (movingWord p j) h with hXd
  set a := arr p.q (movingWord p j) z h with had
  by_cases hf : L.finish = pole
  · have hG : ¬ Goes a := fun hG => by
      have e : a.stem.finish = realPt a.x := hG.1.1.2.2
      rw [hst, hf] at e
      exact OnePoint.coe_ne_infty _ e.symm
    rw [after_pole hX.1 hX.2.1 hf]
    have e : contLine p.q (movingWord p j) z h = Curve.const a.stem.finish := by unfold contLine; exact ite_eq_right hG
    rw [e, hst, hf]
  have hG := a1 hM hf
  have a3 := a3 hM hG
  have a4 := a4 hG
  have a5 := a5 hG
  have a6 := a6 hM hG
  obtain ⟨c1, c2, c3, c4⟩ := a2 hG
  set C := contLine p.q (movingWord p j) z h with hC
  set A := afterEnd X L with hA
  have hLX : L.finish ∈ X.trace := by
    obtain ⟨t, ht, -, hs⟩ := hM
    exact hs (mem_image_of_mem _ ⟨ht.2.le, le_rfl⟩)
  obtain ⟨hτ, hτX⟩ := first_at hLX (by rw [hX.2.1]; exact hf)
  have hAX : A = X.part (X.firstTime {L.finish}) 1 := rfl
  have hAs : A.Simple := hAX ▸ N4_5B.simple_part hX.1 hτ.1 hτ.2 le_rfl
  have hA0 : A.run 0 = L.finish := (N47_3Fin.run_part_zero X _ 1).trans hτX
  have hA1 : A.run 1 = pole := (N47_3Fin.run_part_one X _ 1).trans hX.2.1
  have hAt : A.trace ⊆ closure half := by
    rw [hAX, N15_1.trace_part X hτ.1 hτ.2.le le_rfl]
    exact (image_mono (Icc_subset_Icc_left hτ.1)).trans hX.2.2
  have h0 : A.run 0 = C.run 0 := hA0.trans c2.symm
  have hgo : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, A.run s = C.run t → A.run '' Icc 0 s = C.run '' Icc 0 t →
      ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc t 1, A.run '' Icc s u = C.run '' Icc t v := by
    intro s hs t ht e he
    have hsp : A.run s ≠ pole := fun h => hs.2.ne (hAs ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hA1.symm))
    rcases half_or_real (hAt (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)) hsp with hH | ⟨y, hy⟩
    · by_cases hL : C.run t ∈ L.trace
      · exact a6 s hs t ht e he (e ▸ hH) hL
      obtain ⟨d, hd, x, y, l1, l2, l3, l4, l5⟩ := ray_moves hX.1 hτ hAX hR.1 hs hH
      obtain ⟨d', hd', x', y', l1', l2', l3', l4', l5'⟩ := a4 t ht (e ▸ hH) hL
      obtain ⟨u, v, m1, m2, m3, m4⟩ := subarc_eq hAs l1 (l2.trans l3) l4 l5
      obtain ⟨u', v', m1', m2', m3', m4'⟩ := subarc_eq c1 l1' (l2'.trans l3') l4' l5'
      refine go_on hAs c1 h0 hs ht he l1 l2 l3 l4 l1' l2' l3' l4' ?_
      have h7 := n1 d d' hd hd' u v u' v' m1 m2 m3 m1' m2' m3'
      rw [m4, m4'] at h7
      exact h7 (N4_5B.simple_part hAs l1 (l2.trans l3) l4) (N4_5B.simple_part c1 l1' (l2'.trans l3') l4')
    · obtain ⟨d, r, hr, hd, x, y, l1, l2, l3, l4, l5⟩ := line_moves hX.1 hτ hAX hR.2 hs hy
      obtain ⟨d', r', hr', hd', x', y', l1', l2', l3', l4', l5'⟩ := a5 t ht _ (e.symm.trans hy)
      have s1 := through_simple hAs (n3 d hd) l1 (l2.trans l3) l4 l5
      have s2 := through_simple c1 (n3 d' hd') l1' (l2'.trans l3') l4' l5'
      obtain ⟨u, v, m1, m2, m3, m4⟩ := subarc_eq hAs l1 (l2.trans l3) l4 l5
      obtain ⟨u', v', m1', m2', m3', m4'⟩ := subarc_eq c1 l1' (l2'.trans l3') l4' l5'
      refine go_on hAs c1 h0 hs ht he l1 l2 l3 l4 l1' l2' l3' l4' ?_
      rw [← m4, ← m4']
      exact N79_1PosSho.noBranch_part s1 s2 (n2 d d' _ _ s1 s2) m1 m2 m3 m1' m2' m3'
  have fin : ∀ {A C : Curve}, C.Simple → A.run 1 = pole → C.run 1 = pole → A.Prefix C → A = C := by
    rintro A C hC e1 e2 ⟨t, ht, e⟩
    have e3 : C.run t = pole := by
      rw [← e1, ← e]; exact (N47_3Fin.run_part_one C 0 t).symm
    have e4 : t = 1 := hC ht ⟨zero_le_one, le_rfl⟩ (e3.trans e2.symm)
    rw [← e, e4, N1_1.part_zero_one]
  rcases N79_1Nest.prefix_or_prefix hAs c1 h0 a3 hgo with hP | hP
  · exact (fin c1 hA1 c3 hP).symm
  · exact fin hAs c3 hA1 hP

end IGBlueprint.Lib.N78_Mom
