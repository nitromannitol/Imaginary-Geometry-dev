import IGBlueprint.Lib.N11_4RrdWal
import IGBlueprint.Lib.N11_4RrdTub
import IGBlueprint.Lib.S2_N11_4ArrivalDesign
import IGBlueprint.Lib.N11_4RomDef

/-!
# Node 11.4, `ReadStep`: the two banks of an arriving chord

In the coordinates of the box: the path so far is off the level `5L` (`path_far`); a side with a wall is a `Bank` with the ray as flank
(`bank_wall`), a side with a label a `Bank` with the path `F` of `N11_4RrdTub` (`bank_tube`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.R11w.Rrd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rfl
open IGBlueprint.R11w.Rom IGBlueprint.Lib.N11_4F

local notation "I" => unitInterval

variable {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The path so far, in the coordinates of the box. -/
def past (J : Junction) (κ : Shape) (x : ArrChord) : Set Sph := arrShift J κ x '' x.P.trace

/-- A flank, in the coordinates of the box. -/
def flk (J : Junction) (κ : Shape) (x : ArrChord) (t : Side) : Set Sph := arrShift J κ x '' (x.c t).trace

theorem shift_zm (q : Sph) : arrShift J κ x q = zm J.e (x.height J κ) q := rfl

theorem shift_half (q : Sph) : arrShift J κ x q ∈ half ↔ q ∈ half := dilationHomeo_mem_half (Real.exp_pos _) q

theorem back_past (x : ArrChord) : (x.back J κ).trace = past J κ x := by
  show (x.P.rev.map (arrShift J κ x)).trace = _
  rw [N6_3Fin.map_trace_of (arrShift J κ x).continuous, N14_1.trace_rev_eq]
  rfl

/-- The path so far does not come near the end. -/
theorem path_far (hL : 0 < J.L) (ok : x.OK J κ r N₀ B₀) (hK : ∀ y ∈ (J.box κ).K, Staged J.e J.L y) :
    ∀ p ∈ past J κ x, p ∉ J.e.near (5 * J.L) := by
  rw [← back_past]
  rintro _ ⟨u, hu, rfl⟩ hn
  obtain ⟨t, ht, hk, -, hfar⟩ := ok.central
  rcases le_total u t with h | h
  · refine disjoint_left.1 (hK _ hk).1 ?_ (subset_closure hn)
    rw [N15_1.trace_part _ le_rfl ht.1 ht.2]
    exact ⟨u, ⟨hu.1, h⟩, rfl⟩
  · exact hfar u ⟨h, hu.2⟩ (N10_9Fin.near_mono (by linarith) hn)

theorem past_closed : IsClosed (past J κ x) := (arrShift J κ x).isClosedMap _ (isClosed_trace _)

theorem flk_closed (t : Side) : IsClosed (flk J κ x t) := (arrShift J κ x).isClosedMap _ (isClosed_trace _)

theorem past_rooted (ok : x.OK J κ r N₀ B₀) : Rooted (past J κ x) := fun q hq => by
  refine ⟨_, Subset.rfl, ?_, hq, arrShift J κ x x.P.start, mem_image_of_mem _ ⟨0, I0, rfl⟩, fun h => ok.path_base ((shift_half _).1 h)⟩
  exact (isPreconnected_Icc.image _ (N11_3Fin.run_cont x.P)).image _ (arrShift J κ x).continuous.continuousOn

theorem region_off (ok : x.OK J κ r N₀ B₀) : Disjoint (past J κ x) (x.zoomed J κ).region ∧
    ∀ t, Disjoint (flk J κ x t) (x.zoomed J κ).region := by
  obtain ⟨z, -, e⟩ := isComp_arrCut ok
  have h : (x.zoomed J κ).region ⊆ (arrCut J κ x)ᶜ := e ▸ connectedComponentIn_subset _ _
  refine ⟨disjoint_left.2 fun q hq hr => h hr (image_mono (fun p hp => Or.inr (Or.inr hp)) hq),
    fun t => disjoint_left.2 fun q hq hr => h hr (image_mono (fun p hp => Or.inr (Or.inl (mem_iUnion.2 ⟨t, hp⟩))) hq)⟩

theorem tip_past (ok : x.OK J κ r N₀ B₀) : (x.zoomed J κ).f (pt 0) ∈ past J κ x :=
  ⟨x.P.finish, ⟨1, I1, rfl⟩, by rw [← ok.tip]; rfl⟩

theorem bank_mem (ok : x.OK J κ r N₀ B₀) (s : Side) {y : ℝ} (hy : 0 < y) :
    (x.zoomed J κ).f (realPt (s.sign * y)) ∈ flk J κ x (arriveSide J.e s) ∪ past J κ x := by
  have h1 : s.sign * y ∈ s.ray := by
    show 0 < s.sign * (s.sign * y)
    cases s <;> simp [Side.sign, hy]
  have h2 := ok.banks s ⟨_, ⟨_, h1, rfl⟩, rfl⟩
  unfold flk past
  rw [← image_union]
  exact mem_image_of_mem (arrShift J κ x) h2

theorem end_flk (ok : x.OK J κ r N₀ B₀) (t : Side) : J.e.turn (pt 0) ∈ flk J κ x t := by
  obtain ⟨h1, h2⟩ := arr_goal_mem ok
  exact ⟨_, h2 t, ok.goal⟩

/-- Within the level `-20L` a wall flank is on the ray. -/
theorem flk_wall {t : Side} (h : (x.c t).trace ∩ J.e.near (x.height J κ - 20 * J.L) ⊆ closure t.physicalRay) :
    flk J κ x t ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay := by
  rintro _ ⟨⟨w, hw, rfl⟩, hz⟩
  have hw' : w ∈ J.e.near (-(20 * J.L) + x.height J κ) := zm_near.1 hz
  rw [neg_add_eq_sub] at hw'
  refine closure_mono ?_ (image_closure_subset_closure_image (arrShift J κ x).continuous (mem_image_of_mem _ (h ⟨hw, hw'⟩)))
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have ha : (0 : ℝ) < Real.exp (-(J.e.sign * x.height J κ)) := Real.exp_pos _
  refine ⟨Real.exp (-(J.e.sign * x.height J κ)) * u, ?_, ?_⟩
  · show 0 < t.sign * (Real.exp (-(J.e.sign * x.height J κ)) * u)
    rw [mul_left_comm]
    exact mul_pos ha hu
  · show pt ((Real.exp (-(J.e.sign * x.height J κ)) * u : ℝ) : ℂ) = pt ((Real.exp (-(J.e.sign * x.height J κ)) : ℂ) * (u : ℂ))
    rw [Complex.ofReal_mul]

/-- What `reads_of_shores` needs of one side. -/
def Side1 (J : Junction) (κ : Shape) (x : ArrChord) (n : ℝ) (s : Side) (Hi Lo : Set Sph) : Prop :=
  ∃ (P : Set Sph) (F : ℝ → Sph) (c₁ c₂ : ℝ), Bank J.e (x.zoomed J κ) P s F ∧ Shore J.e J.L n P F Hi Lo c₁ c₂ ∧ past J κ x ⊆ P

/-- **A side with a wall.** -/
theorem bank_wall (hL : 0 < J.L) (ok : x.OK J κ r N₀ B₀) (hK : ∀ y ∈ (J.box κ).K, Staged J.e J.L y) {n : ℝ} (hn : 8 ≤ n) {s : Side}
    (h : (x.c (arriveSide J.e s)).trace ∩ J.e.near (x.height J κ - 20 * J.L) ⊆ closure (arriveSide J.e s).physicalRay) :
    Side1 J κ x n s (bey J.e ((n + 21 / 16) * J.L))ᶜ (J.e.near ((n + 11 / 16) * J.L))ᶜ := by
  have hfar := path_far hL ok hK
  have hw := flk_wall h
  obtain ⟨t', ht'⟩ := N11_4Rus.turn_ray J.e (arriveSide J.e s)
  obtain ⟨h1, h2⟩ := region_off ok
  have hV : (x.zoomed J κ).region ⊆ half := ok.good.2.2
  have hCt : ((x.c (arriveSide J.e s)).map (arrShift J κ x)).trace = flk J κ x (arriveSide J.e s) :=
    N6_3Fin.map_trace_of (arrShift J κ x).continuous _
  have hR := rooted_far (e := J.e) (C := (x.c (arriveSide J.e s)).map (arrShift J κ x)) (D := -(20 * J.L)) (hCt ▸ hw)
    (hCt ▸ end_flk ok _)
  rw [hCt] at hR
  set P := past J κ x ∪ flk J κ x (arriveSide J.e s) ∩ (J.e.near (-(20 * J.L)))ᶜ with hP
  have hP5 : ∀ p ∈ P, p ∉ J.e.near ((n + 5 / 8) * J.L) := by
    rintro p (hp | hp) k
    · exact hfar p hp (N10_9Fin.near_mono (by nlinarith) k)
    · exact hp.2 (N10_9Fin.near_mono (by nlinarith) k)
  obtain ⟨c₁, c₂, hS⟩ := wall_shore (e := J.e) (t := t') hL hP5
  refine ⟨P, wal J.e t', c₁, c₂, ⟨ok.good, ok.goal, wal_cont, wal_inj, fun u _ => wal_half u, wal_zero, wal_one,
    fun u _ hu => wal_off u (hV hu), (past_rooted ok).union hR, past_closed.union ((flk_closed _).inter
      (N10_9Fin.isOpen_near _ _).isClosed_compl), h1.union_left ((h2 _).mono_left inter_subset_left), Or.inl (tip_past ok),
    fun y hy => ?_⟩, hS, subset_union_left⟩
  rcases bank_mem ok s hy with h3 | h3
  · by_cases h4 : (x.zoomed J κ).f (realPt (s.sign * y)) ∈ J.e.near (-(20 * J.L))
    · exact Or.inl (wal_mem ht' (hw ⟨h3, h4⟩) fun h5 => other_not_near _ _ (h5 ▸ h4))
    · exact Or.inr (Or.inr ⟨h3, h4⟩)
  · exact Or.inr (Or.inl h3)

theorem zoom_zero (e : End) (c : Curve) : zoomEnd e 0 c = c := by
  have h : zm e 0 = id := funext fun q => zm_inj e 0 (by rw [zm_zm, add_zero, id])
  show c.map (zm e 0) = c
  rw [h]
  exact N42_1Fin.ofFun_run c

theorem zm_end (e : End) (a : ℝ) : zm e a (e.turn (pt 0)) = e.turn (pt 0) ∧ zm e a (e.turn pole) = e.turn pole := by
  have h0 : zm e a (pt 0) = pt 0 := by show pt (_ * 0) = _; rw [mul_zero]
  have h1 : zm e a pole = pole := rfl
  cases e
  · exact ⟨h0, h1⟩
  · rw [show End.top.turn (pt 0) = pole from N17_2Ends.exchange_pt_zero, show End.top.turn pole = pt 0 from N17_2Ends.exchange_pole]
    exact ⟨h1, h0⟩

/-- **A side with a label.** `tt - ss` is the offset of the label against the box. -/
theorem bank_tube (hL : 0 < J.L) (ok : x.OK J κ r N₀ B₀) (hK : ∀ y ∈ (J.box κ).K, Staged J.e J.L y) {n m ss tt : ℝ} (hn : 8 ≤ n) {s : Side}
    (hk : |tt - ss| ≤ J.L) (hm : (n + 5 / 4) * J.L ≤ (m - 1) * J.L + (tt - ss)) {A : ArcLabel} {K : Set Curve}
    (hE : A.B.valid) (hT : Through A.broad J.e J.L m) (hKK : ∀ y ∈ K, Staged J.e J.L y) (hss : x.height J κ = x.D + ss)
    (hu : Uses A J.e (zoomEnd J.e (x.D + tt) (x.c (arriveSide J.e s))))
    (hst : startIn K J.e (20 * J.L) (15 * J.L) (centralPart A J.e (zoomEnd J.e (x.D + tt) (x.c (arriveSide J.e s)))))
    (hrise : ∀ c, A.broad.follows c → c.trace ⊆ closure half → ∀ u ∈ I, ∀ v ∈ I, u ≤ v →
      (movedTo J.e tt c).run u ∈ J.e.near (ss + (n + 5 / 4) * J.L) → (movedTo J.e tt c).run v ∈ J.e.near (ss + (n + 3 / 4) * J.L)) :
    Side1 J κ x n s (tHi J.e J.L n m (tt - ss) A.broad) (tLo J.e J.L n (tt - ss) A.broad) := by
  set C := zoomEnd J.e (x.D + tt) (x.c (arriveSide J.e s)) with hC
  obtain ⟨u1, u2, u3⟩ := hu
  have hz : zoomEnd J.e 0 C = C := zoom_zero _ _
  obtain ⟨s₀, t₀, hF, hs0, hs1, hfol⟩ := tube_path (h := 0) hL hE hT hKK u1 u2 (hz.symm ▸ u3) (hz.symm ▸ hst)
  set F := pth J.e 0 C.run with hFd
  obtain ⟨c₁, c₂, hS⟩ := tube_shore hL hn hk hm hF hs0 hs1 hT hKK hfol hrise (path_far hL ok hK)
  obtain ⟨h1, h2⟩ := region_off ok
  -- the path runs through the flank
  have him : (fun u => zm J.e (ss - tt) (F u)) '' I = flk J κ x (arriveSide J.e s) := by
    have e1 : F '' I = C.trace := by
      rw [show I = uIcc (0 : ℝ) 1 from (uIcc_of_le zero_le_one).symm, ← seg_trace hF.cont I0 I1, ← outward_zoom, hz]
      cases J.e
      · rfl
      · exact N10_7Fin.rev_trace C
    have e2 : C.trace = zm J.e (x.D + tt) '' (x.c (arriveSide J.e s)).trace := N6_3Fin.map_trace_of (zm_cont _ _) _
    rw [show (fun u => zm J.e (ss - tt) (F u)) = zm J.e (ss - tt) ∘ F from rfl, image_comp, e1, e2, image_image]
    refine image_congr fun q _ => ?_
    rw [zm_zm, shift_zm, hss]
    congr 1; ring
  refine ⟨past J κ x, _, c₁, c₂, ⟨ok.good, ok.goal, (zm_cont _ _).comp_continuousOn hF.cont,
    fun u hu v hv h => hF.inj hu hv (zm_inj _ _ h), fun u hu => N11_4GeoA.dil_half (hF.half u hu), ?_, ?_, fun u hu h => ?_,
    past_rooted ok, past_closed, h1, tip_past ok, fun y hy => ?_⟩, hS, Subset.rfl⟩
  · show zm _ _ _ = _; rw [hF.start, (zm_end _ _).1]
  · show zm _ _ _ = _; rw [hF.fin, (zm_end _ _).2]
  · exact disjoint_left.1 (h2 (arriveSide J.e s)) (him ▸ mem_image_of_mem _ hu) h
  · exact him.symm ▸ bank_mem ok s hy

end IGBlueprint.R11w.Rrd
