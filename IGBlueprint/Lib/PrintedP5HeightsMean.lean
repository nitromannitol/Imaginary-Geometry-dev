import IGBlueprint.Lib.PrintedP5HeightMean
import IGBlueprint.Lib.PrintedP5FiniteTwo

/-!
# IG IV, Theorem 1.7: the mean of two stopped lines is a function of the lines and the heights which are seen

`mean_of_heights`: the mean of the field off two lines, up to the gauge, is a measurable function of the two stopped
lines and of the heights which are seen at the reference sizes: both heights in a proper domain, their difference in
the plane. The proof is that of one line, with the union of the two stopped lines as the set. In the plane the two
means may differ by a multiple of the period; it is the same multiple at both lines since the difference of the heights
is the same in both samples.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Arcy)

variable {b : Background} {p : Seed}

/-- Heights with the same record change by the same integer on both lines, by zero in a proper domain. -/
theorem heightsMean_change {n₁ n₂ n₁' n₂' : ℤ} (h : seenHeights b n₁ n₂ = seenHeights b n₁' n₂') :
    n₁ - n₁' = n₂ - n₂' ∧ (b.U ≠ ⊤ → n₁ = n₁') := by
  unfold seenHeights at h
  by_cases hU : b.U = ⊤
  · rw [ite_eq_left hU, ite_eq_left hU] at h
    have h1 : n₁ - n₂ = n₁' - n₂' := congrArg Prod.fst h
    exact ⟨by omega, fun h2 => absurd hU h2⟩
  · rw [ite_eq_right hU, ite_eq_right hU] at h
    have h1 : n₁ = n₁' := congrArg Prod.fst h
    have h2 : n₂ = n₂' := congrArg Prod.snd h
    exact ⟨by omega, fun _ => h1⟩

/-- A smaller window is allowed as well. -/
theorem heightsMean_allowed {A B : Window} (hAB : A ≤ B) (hB : b.allowed B) : b.allowed A :=
  ⟨hAB.trans hB.1, fun hU => InteractingSLE.GFF.zbAdmissible_mono hAB (hB.2 hU)⟩

section Two

variable {u₁ u₂ : ℂ} {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} {W₁ W₂ : ArcRule}
  {N₁ N₂ : ℝ → Fld b.U → ℤ} {T₁ T₂ : Fld b.U → ℝ} {M : Fld b.U → Fld b.U}

/-- **The mean of two stopped lines is a function of the two stopped lines and the heights which are seen**, up to the
gauge. -/
theorem mean_of_heights (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4) (h0 : 0 ∈ points b.U)
    (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    (hT₁ : LineStop b F₁ T₁) (hT₂ : LineStop b F₂ T₂) (hM : PairMean b F₁ F₂ T₁ T₂ M)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ∃ g : (Curve × Curve) × ℤ × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, q₁ ≤ T₁ f → q₂ ≤ T₂ f →
      b.gauge.pin (M f) =
        g ((offStopped (F₁ f) (T₁ f), offStopped (F₂ f) (T₂ f)), seenHeights b (N₁ q₁ f) (N₂ q₂ f)) := by
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  obtain ⟨m, -, hm0, hread⟩ := hN.both T₁ T₂ hT₁ hT₂ M hM
  have hcm : Measurable fun f => seenHeights b (N₁ q₁ f) (N₂ q₂ f) := by
    unfold seenHeights
    split_ifs
    · exact ((hN.fst.meas q₁).sub (hN.snd.meas q₂)).prodMk measurable_const
    · exact (hN.fst.meas q₁).prodMk (hN.snd.meas q₂)
  have hsize₁ : ∀ᵐ f ∂b.law, curveSize (offStopped (F₁ f) (T₁ f)) = T₁ f := by
    filter_upwards [line_good hF₁, hT₁.2] with f h1 h2
    exact curveSize_stopped h1.1.1 h2.2
  have hsize₂ : ∀ᵐ f ∂b.law, curveSize (offStopped (F₂ f) (T₂ f)) = T₂ f := by
    filter_upwards [line_good hF₂, hT₂.2] with f h1 h2
    exact curveSize_stopped h1.1.1 h2.2
  obtain ⟨g, hg, hge⟩ := heightMean_core hb hp hflow
    (H := fun f => (offStopped (F₁ f) (T₁ f), offStopped (F₂ f) (T₂ f))) hM (K := fun t => offSet t.1 ∪ offSet t.2)
    (fun O => by
      have e : {t : Curve × Curve | offSet t.1 ∪ offSet t.2 ⊆ points O} =
          Prod.fst ⁻¹' {c : Curve | offSet c ⊆ points O} ∩ Prod.snd ⁻¹' {c : Curve | offSet c ⊆ points O} := by
        ext t
        exact union_subset_iff
      rw [e]
      exact (measurable_fst (heightMean_inside O)).inter (measurable_snd (heightMean_inside O)))
    (by
      filter_upwards [(line_facts hb hp hflow h0 hu₁ hF₁ hT₁).2.1, (line_facts hb hp hflow h0 hu₂ hF₂ hT₂).2.1,
        dimH_offLine hb hp hk hF₁, dimH_offLine hb hp hk hF₂] with f h1 h2 h3 h4
      have hc := h1.1.union h2.1
      refine ⟨hc, h1.2.1.nonempty.mono subset_union_left, union_subset h1.2.2.1 h2.2.2.1, ?_, points_off hc, ?_⟩
      · show dimH (offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f))) < _
        rw [dimH_union]
        exact max_lt (h3.2 (T₁ f)) (h4.2 (T₂ f))
      · exact heightsMean_allowed (interior_mono (sdiff_subset_sdiff_right subset_union_left)) h1.2.2.2)
    (Q := {t | q₁ ≤ curveSize t.1 ∧ q₂ ≤ curveSize t.2})
    ((measurableSet_le measurable_const (measurable_curveSize.comp measurable_fst)).inter
      (measurableSet_le measurable_const (measurable_curveSize.comp measurable_snd))) hcm
    (by
      obtain ⟨g, hg, hge⟩ := read_heights_of_mean hb hp hk hF₁ hF₂ hN hT₁ hT₂ hM hq₁ hq₂
      refine ⟨g, hg, ?_⟩
      filter_upwards [hge, hsize₁, hsize₂] with f h1 h2 h3 h4
      have h5 : q₁ ≤ curveSize (offStopped (F₁ f) (T₁ f)) ∧ q₂ ≤ curveSize (offStopped (F₂ f) (T₂ f)) := h4
      exact h1 (h5.1.trans_eq h2) (h5.2.trans_eq h3))
    (E := {f | (Arcy (F₁ f) ∧ Arcy (F₂ f)) ∧ ((0 < T₁ f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T₁ f) ∧
        (0 < T₂ f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₂ f).size t = T₂ f)) ∧
      (curveSize (offStopped (F₁ f) (T₁ f)) = T₁ f ∧ curveSize (offStopped (F₂ f) (T₂ f)) = T₂ f) ∧
      ((q₁ ≤ T₁ f → offRead p W₁ q₁ (F₁ f) (Icc 0 (offTime (F₁ f) (T₁ f))) v₁ ((N₁ q₁ f + m f : ℤ) * period p.q)
          (offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f))) (M f)) ∧
        (q₂ ≤ T₂ f → offRead p W₂ q₂ (F₂ f) (Icc 0 (offTime (F₂ f) (T₂ f))) v₂ ((N₂ q₂ f + m f : ℤ) * period p.q)
          (offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f))) (M f))) ∧
      ∀ V : Window, smoothBoundary V → insideCompactly V b.U →
        offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f)) ⊆ points V →
        ∀ A, IsComp (points V \ (offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f)))) A →
          finiteExceptions ![(F₁ f).front (offTime (F₁ f) (T₁ f)), (F₂ f).front (offTime (F₂ f) (T₂ f))] V A})
    (by
      filter_upwards [line_good hF₁, line_good hF₂, hT₁.2, hT₂.2, hsize₁, hsize₂, hread q₁ hq₁ q₂ hq₂,
        heightMean_fronts hb hp hflow hu₁ hF₁, heightMean_fronts hb hp hflow hu₂ hF₂,
        ae_finiteExceptions_two (bgd_of_fits hb) hp hflow v₁ v₂ hu₁ hu₂]
        with f a1 a2 t1 t2 s1 s2 hr f1 f2 hfin
      refine ⟨⟨a1.1, a2.1⟩, ⟨t1, t2⟩, ⟨s1, s2⟩, hr, fun V hV hVU hKV A hA => ?_⟩
      obtain ⟨r₁, hr₁, e₁⟩ := f1 _ (offTime_pos a1.1 t1.1 t1.2)
      obtain ⟨r₂, hr₂, e₂⟩ := f2 _ (offTime_pos a2.1 t2.1 t2.2)
      rw [← heightMean_trace a1.1, ← heightMean_trace a2.1, e₁, e₂] at hKV hA
      rw [e₁, e₂]
      exact hfin r₁ hr₁ r₂ hr₂ V hV hVU (subset_union_left.trans hKV) (subset_union_right.trans hKV) A hA)
    (by
      rintro x ⟨⟨a1, a2⟩, ⟨x1, x2⟩, ⟨s1, s2⟩, ⟨r1, r2⟩, -⟩ y ⟨⟨a1', a2'⟩, ⟨y1, y2⟩, ⟨s1', s2'⟩, ⟨r1', r2'⟩, y5⟩
        hxy hxQ hc hK hKU hMx hMy hlx hly
      have e1 : offStopped (F₁ x) (T₁ x) = offStopped (F₁ y) (T₁ y) := congrArg Prod.fst hxy
      have e2 : offStopped (F₂ x) (T₂ x) = offStopped (F₂ y) (T₂ y) := congrArg Prod.snd hxy
      have hQ : q₁ ≤ curveSize (offStopped (F₁ x) (T₁ x)) ∧ q₂ ≤ curveSize (offStopped (F₂ x) (T₂ x)) := hxQ
      have t1 : T₁ x = T₁ y := s1.symm.trans ((congrArg curveSize e1).trans s1')
      have t2 : T₂ x = T₂ y := s2.symm.trans ((congrArg curveSize e2).trans s2')
      have q1 : q₁ ≤ T₁ x := hQ.1.trans_eq s1
      have q2 : q₂ ≤ T₂ x := hQ.2.trans_eq s2
      have o1 := r1 q1
      have o2 := r2 q2
      have o1' := r1' (t1 ▸ q1)
      have o2' := r2' (t2 ▸ q2)
      rw [← e1, ← e2] at o1' o2' y5
      have e1' : offStopped (F₁ x) (T₁ x) = offStopped (F₁ y) (T₁ x) := by rw [e1, t1]
      have e2' : offStopped (F₂ x) (T₂ x) = offStopped (F₂ y) (T₂ x) := by rw [e2, t2]
      rw [← t1] at o1' y1 y5
      rw [← t2] at o2' y2 y5
      obtain ⟨hch, hch0⟩ := heightsMean_change (b := b) (show seenHeights b (N₁ q₁ x) (N₂ q₂ x) =
        seenHeights b (N₁ q₁ y) (N₂ q₂ y) from hc)
      refine ⟨(N₁ q₁ x + m x) - (N₁ q₁ y + m y), fun hU => ?_, fun w _ a ha => ?_⟩
      · rw [hch0 hU, hm0 hU]
        simp
      · have k2 : (N₂ q₂ x + m x) - (N₂ q₂ y + m y) = (N₁ q₁ x + m x) - (N₁ q₁ y + m y) := by omega
        refine heightMean_near (m := 2) (heightMean_connected hb) (W := ![W₁, W₂]) (q := ![q₁, q₂]) (v := ![v₁, v₂])
          (S := ![T₁ x, T₂ x]) (a := ![F₁ x, F₂ x]) (a' := ![F₁ y, F₂ y])
          (c := ![(N₁ q₁ x + m x : ℤ) * period p.q, (N₂ q₂ x + m x : ℤ) * period p.q])
          (c' := ![(N₁ q₁ y + m y : ℤ) * period p.q, (N₂ q₂ y + m y : ℤ) * period p.q])
          (Fin.forall_fin_two.2 ⟨a1, a2⟩) (Fin.forall_fin_two.2 ⟨a1', a2'⟩) (Fin.forall_fin_two.2 ⟨x1.1, x2.1⟩)
          (Fin.forall_fin_two.2 ⟨y1.2, y2.2⟩) (Fin.forall_fin_two.2 ⟨e1', e2'⟩) (Fin.forall_fin_two.2 ⟨hq₁, hq₂⟩)
          (Fin.forall_fin_two.2 ⟨q1, q2⟩) (Fin.forall_fin_two.2 ⟨o1, o2⟩) (Fin.forall_fin_two.2 ⟨o1', o2'⟩)
          (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hK hKU hMx hMy hlx hly ?_ w ha
        · show ((N₁ q₁ x + m x : ℤ) : ℝ) * period p.q - ((N₁ q₁ y + m y : ℤ) : ℝ) * period p.q = _
          rw [← sub_mul, ← Int.cast_sub]
        · show ((N₂ q₂ x + m x : ℤ) : ℝ) * period p.q - ((N₂ q₂ y + m y : ℤ) : ℝ) * period p.q = _
          rw [← sub_mul, ← Int.cast_sub, k2]
        · have e : (fun i => (![F₁ y, F₂ y] i).front (offTime (![F₁ y, F₂ y] i) (![T₁ x, T₂ x] i))) =
              ![(F₁ y).front (offTime (F₁ y) (T₁ x)), (F₂ y).front (offTime (F₂ y) (T₂ x))] :=
            funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
          rw [e]
          exact y5)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hge, hsize₁, hsize₂] with f h1 h2 h3 h4 h5
  exact h1 (show q₁ ≤ curveSize (offStopped (F₁ f) (T₁ f)) ∧ q₂ ≤ curveSize (offStopped (F₂ f) (T₂ f)) from
    ⟨h4.trans_eq h2.symm, h5.trans_eq h3.symm⟩)

end Two

end IGBlueprint.PrintedP5
