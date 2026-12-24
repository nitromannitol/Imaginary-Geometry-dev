import IGBlueprint.Lib.N35_1Once
import IGBlueprint.Lib.N35_1Dense
import IGBlueprint.Lib.P6bDefs

/-!
The visits of the growth in the inverted domain: no label is visited twice (`visit_once`), and the
visits are dense in time (`visit_dense`).

In the plane the entrance ray is at a marked point at most once, and its trace over every time
interval has an interior. The ray stopped at its exit from a window keeps both, and the comparison
of a domain with the plane carries them over to the growth. This is the argument of `N35_1Once` and
`N35_1Dense` for the unit disk; the disk was used there only for the boundedness of the windows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N35_1
open private measurable_once from IGBlueprint.Lib.N35_1Once
open private Fine measurable_fine dyadic_mem_open from IGBlueprint.Lib.N35_1Dense

variable {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ} {P : Measure Ω}
  {z w : ℕ → ℂ} {A B : View U a Ω}

/-! ### The labels in the inverted domain -/

/-- The image of a label is a point of the inverted domain other than 0. -/
private theorem push_label (d : Pair P m θ z w A B) (i : ℕ) :
    push a (w i) ≠ 0 ∧ push a (w i) ∈ dt U a := by
  have hw : w i ∈ points U := (d.labels ▸ mem_range_self i : w i ∈ dyadicSeeds U).1
  have hne : w i - a ≠ 0 := fun h => d.dom.centre (sub_eq_zero.1 h ▸ hw)
  refine ⟨inv_ne_zero hne, Or.inr ?_⟩
  show a + ((w i - a)⁻¹)⁻¹ ∈ points U
  rw [inv_inv, show a + (w i - a) = w i by ring]
  exact hw

/-- The images of the labels meet every nonempty open part of the inverted domain. -/
private theorem push_meets (ha : a ∉ points U) (hw : range w = dyadicSeeds U) {O : Set ℂ}
    (hO : IsOpen O) (hne : O.Nonempty) (hD : O ⊆ dt U a) : ∃ i, push a (w i) ∈ O := by
  have hsub : ∀ v ∈ points U, v - a ≠ 0 := fun v hv h => ha (sub_eq_zero.1 h ▸ hv)
  obtain ⟨z0, hz0⟩ : (O \ {0}).Nonempty := by
    obtain ⟨z1, hz1⟩ := hne
    exact ((infinite_of_mem_nhds z1 (hO.mem_nhds hz1)).diff (finite_singleton 0)).nonempty
  have hz0n : z0 ≠ 0 := mem_singleton_iff.not.1 hz0.2
  have hc : ContinuousOn (push a) (points U) := by
    have h : ContinuousOn (fun v : ℂ => v - a) (points U) :=
      continuousOn_id.sub continuousOn_const
    exact h.inv₀ hsub
  have hG : IsOpen (points U ∩ push a ⁻¹' (O \ {0})) :=
    hc.isOpen_inter_preimage U.isOpen (hO.sdiff isClosed_singleton)
  have hGne : (points U ∩ push a ⁻¹' (O \ {0})).Nonempty := by
    refine ⟨back a z0, (hD hz0.1).resolve_left hz0n, ?_⟩
    have h : push a (back a z0) = z0 := by
      unfold push back
      rw [add_sub_cancel_left, inv_inv]
    rw [mem_preimage, h]
    exact hz0
  obtain ⟨v, hv, hdy⟩ := dyadic_mem_open hG hGne
  obtain ⟨i, hi⟩ : v ∈ range w := by
    rw [hw]
    exact ⟨hv.1, hdy⟩
  exact ⟨i, hi ▸ hv.2.1⟩

/-! ### The ray stopped at its exit from a window -/

/-- At its exit time a spread path is outside a bounded neighbourhood of 0. -/
private theorem out_at_exit {e : PlaneRay} (hc : Continuous e.η) (hs : Spread e.η) {V : Window}
    (h0 : (0 : ℂ) ∈ points V) (hb : Bornology.IsBounded (points V)) :
    e.η (e.exitTime V) ∉ points V := by
  obtain ⟨hzero, hunb, -⟩ := hs
  have hSne : {s | e.η s ∉ points V}.Nonempty := by
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt M
    obtain ⟨t, ht⟩ := hunb n
    exact ⟨t, fun h => not_lt.2 ((hM _ h).trans hn.le) ht⟩
  have hSbdd : BddBelow {s | e.η s ∉ points V} := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen 0 h0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hzero k
    refine ⟨-(N : ℝ), fun s hs => le_of_lt (lt_of_not_ge fun h => hs (hball ?_))⟩
    have hclosed : IsClosed {t : ℝ | ‖e.η t‖ ≤ 1 / ((k : ℝ) + 1)} :=
      isClosed_le hc.norm continuous_const
    have hsub : Iio (-(N : ℝ)) ∩ range ((↑) : ℚ → ℝ) ⊆
        {t : ℝ | ‖e.η t‖ ≤ 1 / ((k : ℝ) + 1)} := by
      rintro _ ⟨h1, r, rfl⟩
      exact hN r (le_of_lt h1)
    have hmem : s ∈ closure (Iio (-(N : ℝ)) ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := -(N : ℝ)))
      have h2 := closure_mono h1
      rw [closure_closure, closure_Iio] at h2
      exact h2 h
    have h3 := closure_minimal hsub hclosed hmem
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt h3 hk
  exact (V.isOpen.isClosed_compl.preimage hc).csInf_mem hSne hSbdd

/-- Read from its code, a path is at each mark inside `V` at most once, and its trace over every
time interval before the exit from `V` has an interior. -/
private def Visiting (V : Window) (mk : ℕ → ℂ) (c : PlaneCode) : Prop :=
  (∀ i, mk i ∈ points V → OnceAt (decodePlane c).η (mk i)) ∧ Fine V c

private theorem measurable_visiting (V : Window) (mk : ℕ → ℂ) : Measurable (Visiting V mk) := by
  unfold Visiting
  exact Measurable.and (Measurable.forall fun i =>
    Measurable.imp measurable_const (measurable_once _)) (measurable_fine V)

/-- The stopped ray of a domain inherits both properties from the plane. -/
private theorem exit_visiting {D : Window} {ν : ℂ → ℝ} (hν : properData D ν) {V : Window}
    (hV : exitWindow V D) (mk : ℕ → ℂ) (hmk : ∀ i, mk i ≠ 0) {J : Measure (ExitPair D)}
    (hJ : ExitPrescription (ordinaryInversion 2) ν V J) :
    ∀ᵐ y ∂J, Visiting V mk (encodePlane y.1) := by
  obtain ⟨W, -, -, hW⟩ := disk_of_plane (ordinaryInversion 2) good_inversion D V ν hν hV
  have hM : MeasurableSet {y : PlaneCode × Fld W | Visiting V mk y.1} :=
    (measurableSet_setOfPred.2 (measurable_visiting V mk)).preimage measurable_fst
  refine hW _ hM ?_ J hJ
  filter_upwards [entrance_spread @IGBlueprint.n32_2 @IGBlueprint.n34_5,
    entrance_once @IGBlueprint.n34_5 mk hmk] with q hq ho i g _
  obtain ⟨hcont, hsp⟩ := hq
  set e := liftRay q.1 i with he
  have hec : e ∈ N20_0.planeCont := liftRay_cont hcont i
  have hηc : Continuous q.1.η := hcont.1.2
  change Visiting V mk (encodePlane (e.exitRay V))
  unfold Visiting Fine
  rw [decodePlane_encode (exitRay_mem_planeCont hec V)]
  set T := e.exitTime V with hT
  have hx : ∀ t, (e.exitRay V).η t = q.1.η (min T t) := fun t => rfl
  have hTmem : q.1.η T ∉ points V :=
    out_at_exit (e := e) hηc hsp hV.1 (hV.2.2.1.isBounded.subset subset_closure)
  constructor
  · intro j hj s t hs ht
    have key : ∀ u, q.1.η (min T u) = mk j → q.1.η u = mk j ∧ u < T := by
      intro u hu
      have h : u < T := lt_of_not_ge fun h => hTmem (by
        rw [min_eq_left h] at hu
        rw [hu]
        exact hj)
      rw [min_eq_right h.le] at hu
      exact ⟨hu, h⟩
    rw [hx] at hs ht
    exact ho j s t (key s hs).1 (key t ht).1
  · intro b c hbc hin
    have hcT : (c : ℝ) ≤ T := by
      by_contra h
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 h)
      have h1 := hin r (by exact_mod_cast hr2.le)
      rw [hx, min_eq_left hr1.le] at h1
      exact hTmem h1
    obtain ⟨c₁, c₂, ρ, hρ, h⟩ := hsp.2.2 b c hbc
    refine ⟨c₁, c₂, ρ, hρ, fun v₁ v₂ hv k => ?_⟩
    obtain ⟨t, hbt, htc, ht⟩ := h v₁ v₂ hv k
    refine ⟨t, hbt, htc, ?_⟩
    rw [hx, min_eq_right ((show (t : ℝ) ≤ c by exact_mod_cast htc).trans hcT)]
    exact ht

/-! ### The growth -/

/-- Every stop of the growth is stopped at its window, is continuous, and has both properties. -/
private theorem growth_visiting (h1 : DomainStmt) (h2 : GrowthStmt) (d : Pair P m θ z w A B)
    (C : View U a Ω) (hC : Law P m θ z w C) :
    ∀ᵐ x ∂P, ∀ n, (C.growth x n).stoppedAt (exhauster (Dt U a) n) ∧
      C.growth x n ∈ N20_0.planeCont ∧
      Visiting (exhauster (Dt U a) n) (fun i => push a (w i)) (encodePlane (C.growth x n)) := by
  have hlaw := hC.2.1
  obtain ⟨-, hprop, -⟩ := h1 U a m d.dom
  obtain ⟨hex, -, -⟩ := h2 U a m d.dom
  set c0 := shift351 θ with hc0
  set nu0 := nu a m c0 with hnu0
  have hprop0 : properData (Dt U a) nu0 := hprop c0
  set p := ordinaryInversion 2 with hpd
  have hn := n22_1 p (Dt U a) nu0 good_inversion hprop0
  have hmax : Maximal p (Dt U a) nu0 (exhauster (Dt U a)) (maximal p (Dt U a) nu0) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  refine ae_all_iff.2 fun n => ?_
  have hpres : ExitPrescription p nu0 (exhauster (Dt U a) n)
      (exitJoint p nu0 (exhauster (Dt U a) n) (Dt U a)) :=
    Classical.epsilon_spec (hn.1 _ (hex.1 n).1).1.exists
  have h : ∀ᵐ y ∂exitJoint p nu0 (exhauster (Dt U a) n) (Dt U a),
      y.1.stoppedAt (exhauster (Dt U a) n) ∧ y.1 ∈ N20_0.planeCont ∧
        Visiting (exhauster (Dt U a) n) (fun i => push a (w i)) (encodePlane y.1) := by
    filter_upwards [hpres.2.1, N22_1.exit_continuous hpres,
      exit_visiting hprop0 (hex.1 n).1 (fun i => push a (w i)) (fun i => (push_label d i).1)
        hpres] with y hy1 hy2 hy3
    exact ⟨hy1.1, hy2, hy3⟩
  rw [← (hlevel n).2] at h
  have h' := ae_of_ae_map (hlevel n).1 h
  rw [← hlaw.2] at h'
  exact ae_of_ae_map hlaw.1 h'

/-- **The growth visits no label twice.** -/
theorem visit_once (h1 : DomainStmt) (h2 : GrowthStmt) (d : Pair P m θ z w A B) (C : View U a Ω)
    (hC : Law P m θ z w C) :
    ∀ᵐ x ∂P, ∀ i s t, At U a w (C.growth x) i s → At U a w (C.growth x) i t → s = t := by
  obtain ⟨hop, -, -⟩ := h1 U a m d.dom
  obtain ⟨hex, hgrow, hpath⟩ := h2 U a m d.dom
  have hDt : points (Dt U a) = dt U a := hop.interior_eq
  filter_upwards [growth_visiting h1 h2 d C hC, hgrow _ hC.2.1] with x hx hreg i s t hs ht
  obtain ⟨hmono, hat, -, -⟩ := hpath _ hreg.1 hreg.2
  obtain ⟨⟨n1, hs1⟩, hsi⟩ := hs
  obtain ⟨⟨n2, ht2⟩, hti⟩ := ht
  obtain ⟨n3, hn3⟩ : ∃ n, push a (w i) ∈ points (exhauster (Dt U a) n) := by
    have h : push a (w i) ∈ points (Dt U a) := by
      rw [hDt]
      exact (push_label d i).2
    rw [← hex.2, mem_iUnion] at h
    exact h
  have hwin : Monotone fun n => points (exhauster (Dt U a) n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hex.1 n).2.2
  set n := max (max n1 n2) n3 with hnd
  have hsn : s ≤ Ray.endTime (Dt U a) (C.growth x) n :=
    hs1.trans (hmono n1 n ((le_max_left _ _).trans (le_max_left _ _))).1
  have htn : t ≤ Ray.endTime (Dt U a) (C.growth x) n :=
    ht2.trans (hmono n2 n ((le_max_right _ _).trans (le_max_left _ _))).1
  rw [hat n s hsn] at hsi
  rw [hat n t htn] at hti
  obtain ⟨-, hcont, honce, -⟩ := hx n
  have h := honce i (hwin (le_max_right _ _) hn3)
  rw [decodePlane_encode hcont] at h
  exact h s t hsi hti

/-- **The visits of the labels are dense in time.** -/
theorem visit_dense (h1 : DomainStmt) (h2 : GrowthStmt) (d : Pair P m θ z w A B) (C : View U a Ω)
    (hC : Law P m θ z w C) :
    ∀ᵐ x ∂P, ∀ s t, s < t → Ray.live (Dt U a) (C.growth x) t →
      ∃ i u, s < u ∧ u < t ∧ At U a w (C.growth x) i u := by
  obtain ⟨hop, -, -⟩ := h1 U a m d.dom
  obtain ⟨hex, hgrow, hpath⟩ := h2 U a m d.dom
  have hDt : points (Dt U a) = dt U a := hop.interior_eq
  filter_upwards [growth_visiting h1 h2 d C hC, hgrow _ hC.2.1] with x hx hreg s t hst ⟨n, hn⟩
  obtain ⟨-, hat, -, -⟩ := hpath _ hreg.1 hreg.2
  obtain ⟨hstop, hcont, -, hfine⟩ := hx n
  set X := C.growth x with hX
  set V := exhauster (Dt U a) n with hV
  set T := (X n).exitTime V with hT
  have htT : t ≤ T := hn
  obtain ⟨p, hsp, hpt⟩ := exists_rat_btwn hst
  obtain ⟨q, hpq, hqt⟩ := exists_rat_btwn hpt
  have hpq' : p < q := by exact_mod_cast hpq
  have hqT : (q : ℝ) < T := hqt.trans_le htT
  have hin : ∀ u : ℝ, u ≤ q → (X n).η u ∈ points V := fun u hu =>
    hstop.2.1 u (hu.trans_lt hqT)
  have hdec : decodePlane (encodePlane (X n)) = X n := decodePlane_encode hcont
  have hF : Fills (X n).η p q := by
    have h := hfine p q hpq'
    rw [hdec] at h
    exact h fun r hr => hin r (by exact_mod_cast hr)
  have hηc : Continuous (X n).η := hcont.1.2
  have hOne : (interior ((X n).η '' Icc (p : ℝ) q)).Nonempty := (fills_iff hηc hpq').1 hF
  have hOD : interior ((X n).η '' Icc (p : ℝ) q) ⊆ dt U a := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := interior_subset hy
    rw [← hDt]
    exact (hex.1 n).1.2.2.2 (subset_closure (hin u hu.2))
  obtain ⟨i, hi⟩ := push_meets d.dom.centre d.labels isOpen_interior hOne hOD
  obtain ⟨u, hu, hηu⟩ := interior_subset hi
  have huT : u ≤ Ray.endTime (Dt U a) X n := hu.2.trans hqT.le
  refine ⟨i, u, hsp.trans_le hu.1, hu.2.trans_lt hqt, ⟨n, huT⟩, ?_⟩
  rw [hat n u huT]
  exact hηu

end IGBlueprint.Lib.P6b
