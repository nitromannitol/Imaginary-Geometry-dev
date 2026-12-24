import IGBlueprint.Lib.N78_MubCel
import IGBlueprint.Lib.N78_MuaHrm
import IGBlueprint.Lib.N79_1RulPstInsGeo
import IGBlueprint.Lib.N78_KmcLip

/-!
# Node 78.1, `pair_harmonic`: the correction in the chambers is harmonic

Near a point off the held path the chambers which cover it do not change (`cover`), and the point of the chamber over it is one turn of the strip
point. So `cellCorr` is locally 0 or locally `flowMean - mean` of one chamber, read in its chart: `corr_harm`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Mub

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd
open InnerProductSpace (HarmonicAt)
open IGBlueprint.E3 (flowMean HeldPath inRegion canonLeave cellPiece cellCorr cellDomain cellCoord ChamberWord)
open IGBlueprint.Lib.N79_1PosSta (E inv inv_spec inv_diff)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_5Fin (Below)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

theorem read_E (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : I.logPoint w = pt (E I w) := ((I.logPoint_read hI).1 w hw).symm

/-- **The chambers over a connected set off the held path.** One turn takes the whole set into the chamber, and gives the point of the chamber. -/
theorem cover (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) {N : Set ℂ} (hN : IsPreconnected N)
    (hs : N ⊆ I.openStrip) (hoff : ∀ w ∈ N, I.logPoint w ∉ inRegion I A) {w₀ : ℂ} (h0 : w₀ ∈ N) (hc : E I w₀ ∈ cellDomain I D) :
    ∃ j : ℤ, ∀ w ∈ N, pt (deck j w) ∈ D.U ∧ I.logPoint (deck j w) = pt (E I w) ∧
      Classical.epsilon (fun u => pt u ∈ D.U ∧ I.logPoint u = pt (E I w)) = deck j w := by
  have turn : ∀ {u v : ℂ}, u ∈ I.openStrip → v ∈ I.openStrip → I.logPoint v = pt (E I u) → ∃ j : ℤ, v = deck j u := fun {u v} hu hv h => by
    rw [read_E hI hv] at h
    obtain ⟨j, hj⟩ := (N79_1PosSta.map_facts hI).2.1 u hu v hv (N79_1RulHld.pt_emb.injective h).symm
    exact ⟨j, by rw [hj]; simp only [deck, fullTurn]; push_cast; ring⟩
  have str : ∀ {u : ℂ}, pt u ∈ D.U → u ∈ I.openStrip := fun {u} hu => by
    obtain ⟨v, hv, e⟩ := N79_1RulMov.disk_sub hD hu
    rwa [← N79_1RulHld.pt_emb.injective e]
  obtain ⟨u, hu, e⟩ := hc
  obtain ⟨j, rfl⟩ := turn (hs h0) (str hu) e
  have hA : HeldPath I A second := ⟨B, o⟩
  have hsub : pt '' (deck j '' N) ⊆ D.U := by
    obtain ⟨z, hz, hz2⟩ := hD.1
    have h3 : IsPreconnected (pt '' (deck j '' N)) :=
      (hN.image _ (by unfold deck; fun_prop : Continuous (deck j)).continuousOn).image _ OnePoint.continuous_coe.continuousOn
    have h4 : pt '' (deck j '' N) ⊆ I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h5 := deck_strip j (hs hw)
      exact ⟨⟨_, h5, rfl⟩, no_wall hI hA h5 (by rw [I.logPoint_deck]; exact hoff w hw)⟩
    have h5 := h3.subset_connectedComponentIn ⟨_, ⟨w₀, h0, rfl⟩, rfl⟩ h4
    rw [hz2] at hu ⊢
    rwa [connectedComponentIn_eq hu]
  obtain ⟨-, hT, ⟨y, P⟩, -⟩ := exists_seat hI o
  have gap : ∀ {u : ℂ}, pt u ∈ D.U → u ∈ I.gap A second := fun {u} hu => by
    obtain ⟨v, hv, e⟩ := hD.2.2.1 hu
    rwa [← N79_1RulHld.pt_emb.injective e]
  refine ⟨j, fun w hw => ?_⟩
  have h1 : pt (deck j w) ∈ D.U := hsub ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have h2 : I.logPoint (deck j w) = pt (E I w) := by rw [I.logPoint_deck, read_E hI (hs hw)]
  refine ⟨h1, h2, ?_⟩
  obtain ⟨h3, h4⟩ := Classical.epsilon_spec (p := fun u => pt u ∈ D.U ∧ I.logPoint u = pt (E I w)) ⟨_, h1, h2⟩
  have h5 : I.logPoint (Classical.epsilon fun u => pt u ∈ D.U ∧ I.logPoint u = pt (E I w)) = pt (E I (deck j w)) := by
    rw [h4, ← h2, read_E hI (str h1)]
  obtain ⟨k, hk⟩ := turn (str h1) (str h3) h5
  rw [hk]
  exact N79_1RulPstVal.Ins.gap_deck P ⟨hT.1.1, hT.1.2.1⟩ (gap h1) (subset_closure (hk ▸ gap h3))

/-- The correction, as a function of the set of chambers. -/
def corrOf (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (B : Curve) (Q : Chamber → Prop) (x : ℂ) : ℝ :=
  if h : ∃ D, Q D then
    flowMean p.q (Classical.epsilon (ChamberWord p I A second (canonLeave I h.choose))) (cellPiece I (canonLeave I h.choose) B)
        (cellCoord I (canonLeave I h.choose) x) -
      (Classical.epsilon (ChamberWord p I A second (canonLeave I h.choose))).mean p.q (cellCoord I (canonLeave I h.choose) x)
  else 0

theorem corr_eq (x : ℂ) : cellCorr p I A second B x =
    corrOf p I A second B (fun D => D ∈ I.disks A second ∧ x ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty) x := rfl

/-- **The correction is harmonic off both paths.** -/
theorem corr_harm (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) :
    Harmonic (pt ⁻¹' (I.region \ (inRegion I A ∪ inRegion I B))) (cellCorr p I A second B) := by
  obtain ⟨m1, m2, m3⟩ := N79_1PosSta.map_facts hI
  intro x hx
  have h1 : x ∈ E I '' I.openStrip := by rw [m3]; exact hx.1
  obtain ⟨w, hw, rfl⟩ := h1
  have hoA : I.logPoint w ∉ inRegion I A := fun h => hx.2 (Or.inl (by rw [read_E hI hw] at h; exact h))
  have hoB : I.logPoint w ∉ inRegion I B := fun h => hx.2 (Or.inr (by rw [read_E hI hw] at h; exact h))
  have hA : HeldPath I A second := ⟨B, o⟩
  obtain ⟨r, hr, hoff⟩ := N78_Mhd.off_near hI hA ⟨hw.1.le, hw.2.le⟩ hoA
  set N : Set ℂ := I.openStrip ∩ ball w (min r 1) with hNd
  have hr' : 0 < min r 1 := lt_min hr one_pos
  have hNs : N ⊆ I.openStrip := inter_subset_left
  have hNo : ∀ u ∈ N, I.logPoint u ∉ inRegion I A := fun u hu => hoff u ⟨hu.1, ball_subset_ball (min_le_left _ _) hu.2⟩
  have hNp : IsPreconnected N := ((strip_conv I).inter (convex_ball w _)).isPreconnected
  have hwN : w ∈ N := ⟨hw, mem_ball_self hr'⟩
  have hinj : InjOn (E I) N := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := m2 a ha.1 b hb.1 hab
    have h3 : ‖b - a‖ < 2 := by
      have a1 := (mem_ball.1 ha.2).trans_le (min_le_right _ _); have a2 := (mem_ball.1 hb.2).trans_le (min_le_right _ _)
      rw [← dist_eq_norm]
      have := dist_triangle_right b a w
      linarith
    have h4 : ‖b - a‖ = |(j : ℝ)| * (2 * Real.pi) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h5 : j = 0 := by
      by_contra hne
      have h6 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have := Real.pi_gt_three
      rw [h4] at h3; nlinarith
    rw [hj, h5]; simp
  obtain ⟨o1, o2⟩ := N79_1Cut.isOpen_image_and_inverse ((strip_open' I).inter isOpen_ball) (m1.mono hNs) hinj
  set g := Function.invFunOn (E I) N with hg
  have hxN : E I '' N ∈ 𝓝 (E I w) := o1.mem_nhds (mem_image_of_mem _ hwN)
  have gi : ∀ u ∈ N, g (E I u) = u := fun u hu => hinj.leftInvOn_invFunOn hu
  have same : ∀ u ∈ N, (fun D => D ∈ I.disks A second ∧ E I u ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty) =
      fun D => D ∈ I.disks A second ∧ E I w ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty := fun u hu => by
    funext D
    refine propext ⟨fun h => ⟨h.1, ?_, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
    · obtain ⟨j, hj⟩ := cover hI o h.1 hNp hNs hNo hu h.2.1
      exact ⟨_, (hj w hwN).1, (hj w hwN).2.1⟩
    · obtain ⟨j, hj⟩ := cover hI o h.1 hNp hNs hNo hwN h.2.1
      exact ⟨_, (hj u hu).1, (hj u hu).2.1⟩
  have loc : ∀ᶠ y in 𝓝 (E I w), corrOf p I A second B (fun D => D ∈ I.disks A second ∧ E I w ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty) y =
      cellCorr p I A second B y := by
    filter_upwards [hxN]
    rintro _ ⟨u, hu, rfl⟩
    rw [corr_eq, same u hu]
  refine (InnerProductSpace.harmonicAt_congr_nhds loc).1 ?_
  by_cases h : ∃ D, D ∈ I.disks A second ∧ E I w ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty
  swap
  · refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun y => ?_)).2 (InnerProductSpace.harmonicAt_const (0 : ℝ))
    unfold corrOf; rw [dite_eq_right h]
  obtain ⟨d1, d2, -⟩ := h.choose_spec
  set D := h.choose with hDd
  obtain ⟨c1, c2, -⟩ := canon_facts hI o d1
  obtain ⟨s1, s2⟩ := cell_facts hI o d1
  set D' := canonLeave I D with hD'
  set v := Classical.epsilon (ChamberWord p I A second D') with hv
  have d2' : E I w ∈ cellDomain I D' := by unfold cellDomain at d2 ⊢; rw [c2]; exact d2
  obtain ⟨j, hj⟩ := cover hI o c1 hNp hNs hNo hwN d2'
  set f : ℂ → ℂ := fun y => inv D'.chart (deck j (g y)) with hf
  have hfw : f (E I w) = inv D'.chart (deck j w) := by simp only [hf]; rw [gi w hwN]
  have off : pt (deck j w) ∉ B.trace := fun h => hoB ⟨_, h, I.logPoint_deck j w⟩
  have hin := s2 (deck j w) (c2 ▸ (hj w hwN).1) off
  have hfa : AnalyticAt ℂ f (E I w) := by
    have hUo : IsOpen (pt ⁻¹' D'.U) := (N79_1Rul.chart_strip c1.2.1).1.1.1.2.1.1.preimage OnePoint.continuous_coe
    have a1 : AnalyticAt ℂ g (E I w) := o2.analyticAt hxN
    have a2 : AnalyticAt ℂ (deck j) (g (E I w)) := by unfold deck; fun_prop
    have a3 : AnalyticAt ℂ (inv D'.chart) (deck j (g (E I w))) := by
      rw [gi w hwN]; exact (inv_diff (cham_chart c1)).analyticAt (hUo.mem_nhds (hj w hwN).1)
    exact AnalyticAt.comp (g := inv D'.chart) (f := fun y => deck j (g y)) a3 (AnalyticAt.comp (g := deck j) (f := g) a2 a1)
  have k1 : HarmonicAt (fun y => flowMean p.q v (cellPiece I D' B) (f y)) (E I w) :=
    N78_Kmc.harm_comp (by rw [hfw]; exact flow_harmonic p.q v s1 _ hin) hfa
  have k2 : HarmonicAt (fun y => v.mean p.q (f y)) (E I w) :=
    N78_Kmc.harm_comp (by rw [hfw]; exact (N37_3.mean_spec p.q v).1 _ hin.1) hfa
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (k1.sub k2)
  filter_upwards [hxN]
  rintro _ ⟨u, hu, rfl⟩
  have e : cellCoord I D' (E I u) = f (E I u) := by
    unfold cellCoord
    rw [(hj u hu).2.2, (coord_eq c1 (hj u hu).1).2]
    simp only [hf]; rw [gi u hu]; rfl
  unfold corrOf
  rw [dite_eq_left h]
  show _ = flowMean p.q v (cellPiece I D' B) (cellCoord I D' (E I u)) - v.mean p.q (cellCoord I D' (E I u))
  rw [e]; rfl

end IGBlueprint.Lib.N78_Mub
