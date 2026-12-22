import IGBlueprint.Lib.N28_2P3Joint
import IGBlueprint.Lib.N28_2P3Rid

/-!
# Node 28.2, piece P3: the conical ray at a return to its past

`ref_land`, `ae_landRel`: the statement for one stopped ray, for every background; `field_seen`: the field seen from the
seed differs from the field on the sheet by a constant; `cone_land_of`: every landing of a passage, through countably many
windows and rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N22_1Fin (StdAe Adm Good)
open IGBlueprint.Lib.N27_3K2 (GoodR)

/-! ### Every background -/

theorem restrict_twice {Y M O : Window} (hO : O ≤ M) (hM : M ≤ Y) (g : Fld Y) :
    restrictField O (restrictField M g) = restrictField O g := by
  rw [← N27_3Fin.pullAdd_self hO, ← N27_3Fin.pullAdd_self hM, ← N27_3Fin.pullAdd_self (hO.trans hM)]
  rw [N4_6FieldCompose.pullAdd_comp (U := Y) (V := M) (W := O) (f := fun v => v) (g := fun v => v)
    (a := fun _ => 0) (b := fun _ => 0) differentiableOn_id (injOn_id _) (fun v hv => hM hv)
    continuousOn_const differentiableOn_id (injOn_id _) (fun v hv => hO hv) continuousOn_const g]
  exact N4_6FieldRead.pullAdd_congr_on g (fun v _ => rfl) (fun v _ => add_zero 0)

theorem field_restrict {O U : Window} (hO : O ≤ U) {D : Set ℂ} (hD : win D ≤ O) (l : Sheet) (p : Seed) (h : Fld U) :
    l.field (win D) p (restrictField O h) = l.field (win D) p h := by
  unfold Sheet.field
  rw [restrict_twice hD hO]

/-- The statement for one stopped ray reads the field in the region only. -/
theorem LandRel.restrict {k : ℝ} {p : Seed} {l : Sheet} {V O U : Window} {D : Set ℂ} {u : ℂ} {N : Nest} {E : Side}
    {q q' : ℚ} (hO : O ≤ U) (hD : win D ≤ O) {h : Fld U} {e : PlaneRay} (H0 : LandRel k p l V D u N E q q' h e) :
    LandRel k p l V D u N E q q' (restrictField O h) e := by
  unfold LandRel at H0 ⊢
  rw [field_restrict hO hD]
  exact H0

section Every

variable {k : ℝ} (hk : flowing k) (Q : Rest)
  {p : Seed} (hp : p.good) (hpk : p.q = k)
include hk Q hp hpk

/-- The statement for almost every plane pair. -/
theorem ref_land {V O : Window} (hV0 : (0 : ℂ) ∈ points V) (hVc : IsConnected (points V)) (hVO : insideCompactly V O)
    (hO : IsCompact (closure (points O))) {l : Sheet} (hz : l.z = 0) {D : Set ℂ} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hDV : D ⊆ points V) (hl : l.over (win D)) (u : ℂ) {N : Nest} (hN : N.valid) {A : Cap}
    (hA : (reouter N A).valid) (hAN : closure (points A.inside) ⊆ Hb N.outer) (E : Side) (q q' : ℚ) :
    N27_3K8.RefAe p V O (LandRel k p l V D u N E q q') := by
  obtain ⟨R, hR⟩ := hO.isBounded.subset_ball (0 : ℂ)
  have hVO' : points V ⊆ points O := subset_closure.trans hVO.2
  have hR0 : 0 < R := pos_of_mem_ball (hR (subset_closure (hVO' hV0)))
  obtain ⟨g1, g2, g3⟩ := N28_2Fin.disc_facts (q := 0) hR0
  have hpt : points (ballWin 0 R) = ball 0 R := Metric.isOpen_ball.interior_eq
  have hU : properData (ballWin 0 R) 0 := ⟨g1, g3, by rw [hpt]; exact mem_ball_self hR0, g2, fun _ _ =>
    InnerProductSpace.harmonicAt_const 0⟩
  have hOU : insideCompactly O (ballWin 0 R) := ⟨hO, by rw [hpt]; exact hR⟩
  have hV : exitWindow V (ballWin 0 R) := ⟨hV0, hVc, hVO.1, (hVO.2.trans subset_closure).trans hOU.2⟩
  obtain ⟨T, M₁, S⟩ := N22_1Fin.exists_setup hp hU hV0 hOU hVO
  have hlaw := joint_land hk Q hp hpk hU hV hz hD hb hDV hl u hN hA hAN E q q'
  refine N27_3K8.lower_Q S (S.of_law (R := fun y => LandRel k p l V D u N E q q' (restrictField O y.2) y.1) ?_)
  rw [N22_1Fin.eq_exitJoint (N22_1Fin.uniqueExit p hp _ _ hU V hV) S.prescription]
  filter_upwards [hlaw] with x hx
  exact hx.restrict (subset_closure.trans hOU.2) (fun w hw => hVO' (hDV (hD.interior_eq.le hw)))

/-- The statement for every ray sample. -/
theorem ae_landRel {b : Background} (hbf : b.fits p) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P 0 θ h γ) {V O : Window} (hO : N27_3K8.Ob b 0 V O)
    {l : Sheet} (hz : l.z = 0) {D : Set ℂ} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hDV : D ⊆ points V) (hl : l.over (win D)) (u : ℂ) {N : Nest} (hN : N.valid) {A : Cap}
    (hA : (reouter N A).valid) (hAN : closure (points A.inside) ⊆ Hb N.outer) (E : Side) (q q' : ℚ) :
    ∀ᵐ x ∂P, LandRel k p l V D u N E q q' (N27_3K8.seen b p 0 θ O (h x)) (Ray.stop (around b.U 0) V (γ x)) :=
  N27_3K8.upper hp hbf hs hO (ref_land hk Q hp hpk hO.zero hO.conn hO.inO
    (N27_5FinLR.inside_around hO.inU 0).1 hz hD hb hDV hl u hN hA hAN E q q')

end Every

/-! ### The passage -/

/-- **The field seen from the seed, in a chart of a smaller region.** -/
theorem field_seen {b : Background} {p : Seed} {θ : ℝ} {O O₁ : Window} {l : Sheet} {D : Set ℂ} (hD : IsOpen D)
    (hO : O ≤ b.U) (hO₁ : O₁ ≤ b.U) (hl : l.over O) (hDO : D ⊆ points O) (hDO₁ : D ⊆ points (around O₁ 0)) {M : Window}
    {χ : ℂ → ℂ} {β : ℂ → ℝ} (hd : DifferentiableOn ℂ χ (points M)) (hi : InjOn χ (points M))
    (hm : MapsTo χ (points M) D) (hβ : ContinuousOn β (points M)) (h : Fld b.U) (σ : ℝ) :
    coordField M χ β σ (l.field (win D) p (N27_3K8.seen b p 0 θ O₁ h)) =
      shift (coordField M χ β σ (l.field O p h)) (θ * p.σ) := by
  have hpD : points (win D) = D := hD.interior_eq
  have hlD : l.over (win D) := ⟨hl.1.mono (hpD.le.trans hDO), fun w hw => hl.2 w (hDO (hpD.le hw))⟩
  have hβ' : ContinuousOn (fun z => -σ * β z) (points M) := continuousOn_const.mul hβ
  have hins : ContinuousOn (fun u => l.insertion p (χ u)) (points M) :=
    (N28_2Fin.continuousOn_insertion hl p).comp hd.continuousOn fun u hu => hDO (hm hu)
  have hsum : ContinuousOn (fun u => l.insertion p (χ u) + -σ * β u) (points M) := hins.add hβ'
  have hO₁' : around O₁ 0 ≤ around b.U 0 := fun w hw =>
    N25_1Fin.mem_around.2 (hO₁ (N25_1Fin.mem_around.1 hw))
  unfold coordField
  rw [N27_5FinHR.field_pull (l := l) (O := win D) (U := around O₁ 0) (fun w hw => hDO₁ (hpD.le hw)) hlD p hd hi
      (fun u hu => hpD.ge (hm hu)) hβ',
    N27_5FinHR.field_pull (l := l) (O := O) (U := b.U) hO hl p hd hi (fun u hu => hDO (hm hu)) hβ']
  unfold N27_3K8.seen moveField
  have h1 : ∀ V : Window, DifferentiableOn ℂ (fun w : ℂ => w + 0) (points V) := fun V => by fun_prop
  have h2 : ∀ V : Window, InjOn (fun w : ℂ => w + 0) (points V) := fun V => (add_left_injective 0).injOn
  have h3 : MapsTo (fun w : ℂ => w + 0) (points (around b.U 0)) (points b.U) := fun w hw => N25_1Fin.mem_around.1 hw
  rw [N27_5FinHR.restrict_pull hO₁' (h1 _) (h2 _) h3 continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (h1 _) (h2 _) (h3.mono_left hO₁') continuousOn_const hd hi
      (fun u hu => hDO₁ (hm hu)) hsum]
  have h4 := PlaneTurn.pullAdd_shift (U := b.U) (V := M) (f := χ) hd hi (fun u hu => hO (hDO (hm hu)))
    (g := fun u => l.insertion p (χ u) + -σ * β u)
    (g' := fun u => θ * p.σ + (l.insertion p (χ u) + -σ * β u)) hsum 0 (-(θ * p.σ))
    (fun z _ => by ring) h
  rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h4
  rw [← h4]
  exact N4_6FieldRead.pullAdd_congr_on h (fun u _ => add_zero _) fun u _ => rfl

/-! ### Every landing of a passage -/

/-- A window for a landing. -/
theorem exists_level {U O : Window} {γ : Ray} {p : Seed} {n : ℕ} {τ : ℝ} {W : ℕ → Window} (hF : N28_2Fin.Fine (around U 0) γ)
    (hg : N25_1Fin.Rg p (around U 0) γ) (hW : N25_1Fin.Wins U 0 W) (hO : O ≤ U) (hn : τ ≤ Ray.endTime (around U 0) γ n)
    {C : Set ℂ} (hC : IsConnected C) (hb : Bornology.IsBounded C) (hCO : closure C ⊆ points O)
    (hCt : (closure C ∩ (γ n).trace τ).Nonempty) :
    ∃ j, closure C ⊆ points (W j) ∧ τ < (Ray.stop (around U 0) (W j) γ).exitTime (W j) := by
  have hin : ∀ k, insideCompactly (W k) (around U 0) := fun k =>
    ⟨hW.cpt k, fun w hw => N25_1Fin.mem_around.2 (hW.sub k w hw)⟩
  have h0 : (0 : ℂ) ∈ points U := by
    have := hW.sub 0 0 (subset_closure (hW.zero 0)); rwa [zero_add] at this
  have hadm := hg.adm n
  have hK : IsConnected (closure C ∪ (γ n).trace τ) := hC.closure.union hCt
    (N22_1Fin.trace_isConnected hadm.tendsto hadm.continuous_η.continuousOn)
  obtain ⟨k, hk⟩ := hW.cover _ (hb.isCompact_closure.union
    (N25_1Fin.isCompact_trace' hadm.continuous_η hadm.tendsto τ)) hK (Or.inr (mem_insert _ _)) (by
      rintro x (hx | hx)
      · rw [add_zero]; exact hO (hCO hx)
      · rcases hx with rfl | ⟨t, ht, rfl⟩
        · rwa [zero_add]
        · exact N25_1Fin.mem_around.1 (hF.walks.inside n t (le_trans ht hn)))
  exact ⟨k, subset_union_left.trans hk, hg.lt_of_trace_sub (hW.zero k) (hin k) hn (subset_union_right.trans hk)⟩

/-- **The ray up to its exit and its passage.** -/
theorem stop_read {U V : Window} {γ : Ray} {p : Seed} {θ : ℝ} {m : ℤ} (hF : N28_2Fin.Fine (around U 0) γ)
    (hg : N25_1Fin.Rg p (around U 0) γ) (h0 : (0 : ℂ) ∈ points V) (hV : insideCompactly V (around U 0)) {t : ℝ}
    (ht : t ≤ (Ray.stop (around U 0) V γ).exitTime V) :
    t ∈ (Passage.fromRay U 0 γ p θ m).I ∧ (Passage.fromRay U 0 γ p θ m).pos t = (Ray.stop (around U 0) V γ).η t ∧
      ∀ x ≠ 0, x ∈ (Ray.stop (around U 0) V γ).trace t ↔ x ∈ (Passage.fromRay U 0 γ p θ m).earlier t := by
  obtain ⟨n, hn⟩ := hg.live_of_le h0 hV ht
  obtain ⟨n', hn1, hn2, -, -⟩ := hg.level h0 hV n
  have hab : (Ray.stop (around U 0) V γ).absolute t = (γ n).absolute t :=
    (hg.stop_absolute h0 hV ht hn2).trans (hg.level_absolute hn1 hn).symm
  have hη : (Ray.stop (around U 0) V γ).η t = (γ n).η t := by
    have := congrFun (congrArg PlaneRay.η hab) t
    simpa [PlaneRay.absolute] using this
  refine ⟨⟨n, hn⟩, ?_, fun x hx => ?_⟩
  · rw [hη, N27_5FinHR.ray_pos hF hn le_rfl, add_zero]
  · rw [trace_of_past hab, ← N27_5FinHR.mem_past (p := p) (θ := θ) (m := m) hF hn hx, sub_zero]

/-- **The first return is the stop.** -/
theorem ret_eq {V : Window} {q q' : ℚ} {e : PlaneRay} {τ : ℝ} (hqq : (q : ℝ) < q') (hq' : (q' : ℝ) < τ)
    (hV : ∀ t < e.exitTime V, e.η t ∈ points V) (hτ : τ < e.exitTime V) (h1 : e.η τ ∈ e.trace q)
    (h2 : ∀ v ∈ Ioo (q : ℝ) τ, e.η v ∉ e.trace q) : ret V q q' e = τ := by
  have h3 : IsLeast (retS V q q' e) τ := by
    refine ⟨⟨hq'.le, Or.inl h1⟩, fun t ht => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases ht.2 with h4 | h4
    · exact h2 t ⟨hqq.trans_le ht.1, hlt⟩ h4
    · exact h4 (hV t (hlt.trans hτ))
  unfold ret
  rw [h3.csInf_eq, min_eq_left hτ.le]

/-- **The conical ray at a return to its past**, from the three measurability statements. -/
theorem cone_land_of {k : ℝ} (hk : flowing k) (hphys : PhysGoal) (htail : TailGoal) (hstop : StopGoal) :
    ConeLand k := by
  have Q : Rest := ⟨@rides_tail, hphys, htail, hstop⟩
  intro Ω _ P _ b p θ h γ O l _ hz hS D hD hb hDO u N hN E
  obtain ⟨hp, hpk, hbf, -, hs, hO, hl⟩ := hS
  rw [hz] at hs ⊢
  have hq4 : p.q < 4 := hpk ▸ hk.2
  obtain ⟨A, hA, hAN⟩ := shrink_goal N hN
  obtain ⟨W, hW⟩ := N25_1Fin.exists_wins hs.1
  have hin : ∀ k, insideCompactly (W k) (around b.U 0) := fun k =>
    ⟨hW.cpt k, fun w hw => N25_1Fin.mem_around.2 (hW.sub k w hw)⟩
  have hob : ∀ j, ∃ O₁, N27_3K8.Ob b 0 (W j) O₁ := fun j => by
    obtain ⟨O₁, R, -, h1, -⟩ := N27_3K8.exists_windows (b := b) (z := fun _ => (0 : ℂ)) (V := fun _ => W j)
      (fun _ => hW.zero j) (fun _ => hW.conn j) (fun _ => hW.cpt j) fun _ => hW.sub j
    exact ⟨O₁, h1 0⟩
  choose O₁ hO₁ using hob
  have hDj : ∀ j, IsOpen (D ∩ points (W j)) := fun j => hD.inter (W j).isOpen
  have hDO' : D ⊆ points O := subset_closure.trans hDO
  have hlj : ∀ j, l.over (win (D ∩ points (W j))) := fun j =>
    ⟨hl.1.mono ((hDj j).interior_eq.le.trans (inter_subset_left.trans hDO')), fun w hw =>
      hl.2 w (hDO' ((hDj j).interior_eq.le hw).1)⟩
  have h1 : ∀ᵐ x ∂P, ∀ (j : ℕ) (q q' : ℚ), LandRel k p l (W j) (D ∩ points (W j)) u N E q q'
      (N27_3K8.seen b p 0 θ (O₁ j) (h x)) (Ray.stop (around b.U 0) (W j) (γ x)) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun q => ae_all_iff.2 fun q' =>
      ae_landRel hk Q hp hpk hbf hs (hO₁ j) hz (hDj j)
        (hb.subset inter_subset_left) inter_subset_right (hlj j) u hN hA hAN E q q'
  filter_upwards [h1, N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hq4 hbf hs, N27_5FinHR.ae_rg1 hp hbf hs]
    with x x1 hF hg
  intro m a τ hτ χ α hL hα
  obtain ⟨⟨n, hn⟩, q, hqτ, hqI, hqm, hqn⟩ := hτ
  have h0D : (0 : ℂ) ∉ D := fun h0 => by
    have h2 := hl.2 0 (hDO' h0)
    rw [hz, sub_zero] at h2
    exact Complex.exp_ne_zero _ h2
  have hu := lands_mem hL
  have hcD : cellOf D (a.earlier τ) u ⊆ D \ a.earlier τ := connectedComponentIn_subset _ _
  -- the window
  have h0c : (0 : ℂ) ∈ closure (points N.outer.inside) := by
    have := N28_2P2.flat_mem_closure hN.2.2.1 (x := 0) ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
    simpa using this
  have h0W : χ 0 ∈ a.earlier τ := by
    have := hL.wall 0 ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
    simpa using this
  have h0E : χ 0 ∈ D := hL.maps h0c
  obtain ⟨j, hj1, hj2⟩ := exists_level hF hg hW hO hn (C := cellOf D (a.earlier τ) u)
    (isConnected_connectedComponentIn_iff.2 (connectedComponentIn_nonempty_iff.1 ⟨u, hu⟩))
    (hb.subset (hcD.trans sdiff_subset)) ((closure_mono (hcD.trans sdiff_subset)).trans hDO)
    ⟨χ 0, lands_closed hN hL h0c, by
      have h2 := (N27_5FinHR.mem_past (p := p) (θ := θ) (m := m) hF hn (x := χ 0) fun h => h0D (h ▸ h0E)).2 h0W
      rwa [sub_zero] at h2⟩
  set e := Ray.stop (around b.U 0) (W j) (γ x) with he
  have hrd := fun {t : ℝ} (ht : t ≤ e.exitTime (W j)) =>
    stop_read (θ := θ) (m := m) hF hg (hW.zero j) (hin j) ht
  have hadm := hg.adm_stop (hW.zero j) (hin j)
  have hne : ∀ t, a.pos t ≠ 0 := fun t => N27_5FinHR.ray_ne
  -- the stop
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hqτ
  have hτe : e.η τ ∈ e.trace q := by
    rw [← (hrd hj2.le).2.1]
    exact ((hrd (hqτ.le.trans hj2.le)).2.2 _ (hne τ)).2 hqm
  have hqe : ∀ v ∈ Ioo (q : ℝ) τ, e.η v ∉ e.trace q := fun v hv h2 => by
    rw [← (hrd (hv.2.le.trans hj2.le)).2.1] at h2
    exact hqn v hv (((hrd (hqτ.le.trans hj2.le)).2.2 _ (hne v)).1 h2)
  have hret : ret (W j) q q' e = τ := ret_eq hq1 hq2 hadm.leaves.2 hj2 hτe hqe
  -- the landing
  have hcW : cellOf D (a.earlier τ) u ⊆ points (W j) := subset_closure.trans hj1
  have hW1 : ∀ y ∈ D, y ∈ e.trace τ ↔ y ∈ a.earlier τ := fun y hy =>
    (hrd hj2.le).2.2 y fun h => h0D (h ▸ hy)
  have hcell : cellOf (D ∩ points (W j)) (e.trace τ) u = cellOf D (a.earlier τ) u :=
    cellOf_congr hu (fun y hy => ⟨hy.1.1, fun h2 => hy.2 ((hW1 y hy.1.1).2 h2)⟩)
      fun y hy => ⟨⟨(hcD hy).1, hcW hy⟩, fun h2 => (hcD hy).2 ((hW1 y (hcD hy).1).1 h2)⟩
  have hL' : Lands (D ∩ points (W j)) (e.trace τ) u N E e.η τ χ :=
    lands_congr hN hL (by
      filter_upwards [Iio_mem_nhds hj2] with t ht
      exact (hrd (le_of_lt ht)).2.1) hcell (fun y hy => ⟨hy.2, hj1 hy.1⟩) fun y hy h2 => (hW1 y hy).2 h2
  have h3 := x1 j q q'
  unfold LandRel at h3
  rw [hret] at h3
  obtain ⟨τ', h4, h5⟩ := h3 hj2 ⟨q, hqτ, hτe, hqe⟩ χ α hL' hα
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  refine ⟨τ', (hrd h4.2).1, landRead_congr h5 (field_seen (hDj j) hO ?_ hl (inter_subset_left.trans hDO') ?_
    (hL.holo.mono hM) (hL.bij.injOn.mono hM) (fun w hw => ?_) (hα.1.mono hM) (h x) _) fun t ht =>
      (hrd (ht.2.trans h4.2)).2.1.symm⟩
  · exact subset_closure.trans (hO₁ j).inU.2
  · exact inter_subset_right.trans (subset_closure.trans (hO₁ j).inO.2)
  · exact ⟨(hcD (hL.bij.mapsTo (hM hw))).1, hcW (hL.bij.mapsTo (hM hw))⟩

end IGBlueprint.Lib.N28_2P3
