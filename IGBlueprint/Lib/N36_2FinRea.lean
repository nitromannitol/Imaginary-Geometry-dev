import IGBlueprint.Lib.N36_2FinReaMov
import IGBlueprint.Lib.N36_2FinFieLaw
import IGBlueprint.Lib.N36_2FinCrv

/-!
# Node 36.2, step `RealizeStep`

`reach_all`: the first clause of `Graft.realizes`, in each scaled disk. `once_all`: a fixed point of the disk is visited once.
`order_near`: the second clause. `realizeStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real Classical unitInterval

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5FinPrj (chartAt_pt points_window)

variable {k : ℝ} {z : SeedList} {L R : PlaneField → Tree} {q : ℕ → ℂ} {L' R' : ℕ → PlaneField → Ray} {i m₀ : ℕ}

/-- The given sample inside a list of points with the dyadic points. -/
structure Ext (k : ℝ) (z : SeedList) (L R : PlaneField → Tree) (i : ℕ) (q : ℕ → ℂ) (L' R' : ℕ → PlaneField → Ray) (m₀ : ℕ) : Prop where
  sites : Sites q 0
  all : ∀ j, ∃ m, q m = z j
  two : ∀ m, Two k (q m) (L' m) (R' m)
  pt : q m₀ = z i
  left : L' m₀ = (L · i)
  right : R' m₀ = (R · i)

theorem exists_ext (hk : flowing k) (H : WholeTrees k (plaw (sd k)) z id L R) (i : ℕ) : ∃ q L' R' m₀, Ext k z L R i q L' R' m₀ := by
  obtain ⟨q, hq, ha⟩ := N34_5Fin.exists_sites z 0
  obtain ⟨m₀, hm⟩ := ha i
  choose A B hAB using fun j => exists_two hk (q j)
  refine ⟨q, fun j => if j = m₀ then (L · i) else A j, fun j => if j = m₀ then (R · i) else B j, m₀, hq, ha, fun j => ?_, hm,
    ite_eq_left rfl, ite_eq_left rfl⟩
  by_cases hj : j = m₀
  · subst hj
    simp only [ite_true, hm]
    exact two_of_trees H i
  · simp only [hj, ite_false]
    exact hAB j

/-- Each scaled disk is the chosen disk of a point of a dense list. -/
theorem exists_dsa {L R : ℕ → Ray} {c : Contour} {l : Lens} (G : Geo k q L R c) (hl : Fit k (L i) (R i) l) :
    ∃ n, denseSeq ℂ n ∈ points (c.openSide (q i) .right) ∧ l.window (q i) = (dsa k (q i) (denseSeq ℂ n) (L i) (R i)).window (q i) := by
  have h1 : (points (l.window (q i))).Nonempty := by
    rw [points_window]
    exact ⟨_, mem_image_of_mem _ ((prj_bij G hl).mapsTo (show Complex.I ∈ H by show 0 < Complex.I.im; simp))⟩
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open (l.window (q i)).isOpen h1
  exact ⟨n, same_window G hl hn⟩

/-- **The first clause**, in each scaled disk. -/
theorem reach_all (h3 : Open34_3) (h4 : Open34_4) (hk : flowing k) (H : WholeTrees k (plaw (sd k)) z id L R)
    (E : Ext k z L R i q L' R' m₀) {x : ℂ} (hx : x ∈ IGBlueprint.H) : ∀ᵐ h ∂plaw (sd k), ∀ l, Fit k (L h i) (R h i) l → ∀ δ : ℝ, 0 < δ →
      ∃ m, Graft.reaches ⟨k, raw k (z i) (L · i) l h, l.chartAt (z i), z, L h, R h⟩ x m δ := by
  have h1 : ∀ᵐ h ∂plaw (sd k), ∀ (n : ℕ) (t : ℚ × ℚ × ℚ), (tdk t).allowed hWin → x ∈ points (tdk t).inside →
      h ∈ inR k (q m₀) (denseSeq ℂ n) → ∃ m, ∀ e : Side,
        ((tdk t).launch k (ang e) x (rwa' k (q m₀) (denseSeq ℂ n) (L' m₀) (R' m₀) h)).trace ⊆ closure half ∧
        (((tdk t).launch k (ang e) x (rwa' k (q m₀) (denseSeq ℂ n) (L' m₀) (R' m₀) h)).map
          ((dsa k (q m₀) (denseSeq ℂ n) (L' m₀ h) (R' m₀ h)).chartAt (q m₀))).sharesEarly
          (planeBranch (z m) (e.select (L h m) (R h m))) ((dsa k (q m₀) (denseSeq ℂ n) (L' m₀ h) (R' m₀ h)).chartAt (q m₀) '' onSphere (tdk t).inside) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun t => ?_
    by_cases ht : (tdk t).allowed hWin ∧ x ∈ points (tdk t).inside
    · exact (cell_reach h3 h4 hk E.sites E.two m₀ (denseSeq ℂ n) ht.1 ht.2 H.1.1 (LL := fun m h => L h m) (RR := fun m h => R h m)
        (two_of_trees H)).mono fun h hh _ _ => hh
    · exact ae_of_all _ fun h a b => absurd ⟨a, b⟩ ht
  filter_upwards [h1, geo_ae h3 h4 hk E.sites E.two] with h g1 G l hl δ hδ
  have eL : L h i = L' m₀ h := (congrFun E.left h).symm
  have eR : R h i = R' m₀ h := (congrFun E.right h).symm
  rw [eL, eR] at hl
  obtain ⟨n, hn, hw⟩ := exists_dsa (i := m₀) (L := (L' · h)) (R := (R' · h)) G hl
  have hd := (disk_ex (i := m₀) (L := (L' · h)) (R := (R' · h)) G hn).1
  obtain ⟨t, t1, t2, t3⟩ := exists_tdk hx hδ
  obtain ⟨m, hm⟩ := g1 n t t1 t2 hn
  refine ⟨m, tdk t, t1, t2, t3, fun e => ?_⟩
  obtain ⟨m1, m2⟩ := hm e
  obtain ⟨-, s2, -⟩ := lens_same (i := m₀) (L := (L' · h)) (R := (R' · h)) G hl hd hw
  have u1 := uns_move (i := m₀) (L := (L' · h)) (R := (R' · h)) hk G hl hd hw (wallSection k (L' m₀) id h)
  have u2 := launch_move t1 (ang e) x u1
  have hr : raw k (z i) (L · i) l h = l.unsigned k (q m₀) (wallSection k (L' m₀) id h) := by rw [E.pt, E.left]; rfl
  show (((tdk t).launch k (ang e) x (raw k (z i) (L · i) l h)).map (l.chartAt (z i))).sharesEarly (planeBranch (z m) (e.select (L h) (R h) m))
    (l.chartAt (z i) '' onSphere (tdk t).inside)
  rw [hr, ← E.pt, ← u2]
  have e1 := N17_2Chart.map_congr m1 s2
  have hin : onSphere (tdk t).inside ⊆ closure half := by
    obtain ⟨pB, -⟩ := launch_code hk (plain_hrm (dual k)) t1 t2 0
    exact (image_mono subset_closure).trans (cl_half pB)
  have e2 : l.chartAt (q m₀) '' onSphere (tdk t).inside =
      (dsa k (q m₀) (denseSeq ℂ n) (L' m₀ h) (R' m₀ h)).chartAt (q m₀) '' onSphere (tdk t).inside := image_congr fun p hp => s2 (hin hp)
  have e3 : e.select (L h) (R h) m = e.select (L h m) (R h m) := by cases e <;> rfl
  rw [e2, e3]
  have e1' : ((tdk t).launch k (ang e) x (rwa' k (q m₀) (denseSeq ℂ n) (L' m₀) (R' m₀) h)).map (l.chartAt (q m₀)) = _ := e1
  exact e1' ▸ m2

/-- **A fixed point is visited once**, in each scaled disk. -/
theorem once_all (h3 : Open34_3) (h4 : Open34_4) {K : ℝ} (hK : 4 < K) {G : HGraph} (hG : LensEq K G)
    (E : Ext (dual K) z L R i q L' R' m₀) {v : ℂ} (hv : ∀ᵐ g ∂J K, Once (G g) v) :
    ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L h i) (R h i) l → Once (trv (dual K) (z i) l h) v := by
  have hk := flw hK
  have h0 : ∀ᵐ g ∂(plainHeights (dual (dual K))).law, Once (G (-g)) v := by
    rw [dd hK]
    rw [← Fie.law_neg K] at hv
    exact ae_of_ae_map N34_5FinDsk.meas_neg.aemeasurable hv
  have h1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ n : ℕ, h ∈ inR (dual K) (q m₀) (denseSeq ℂ n) →
      Once (G (-(rwa' (dual K) (q m₀) (denseSeq ℂ n) (L' m₀) (R' m₀) h))) v := ae_all_iff.2 fun n =>
    (ae_restrict_iff'₀ (inR_null hk (E.two m₀) _)).1 ((cel_of h3 h4 hk (E.two m₀) (denseSeq ℂ n)).ae hk h0)
  filter_upwards [h1, hG _ _ _ (E.two m₀), geo_ae h3 h4 hk E.sites E.two] with h g1 g2 Ge l hl
  have eL : L h i = L' m₀ h := (congrFun E.left h).symm
  have eR : R h i = R' m₀ h := (congrFun E.right h).symm
  rw [eL, eR] at hl
  obtain ⟨n, hn, hw⟩ := exists_dsa (i := m₀) (L := (L' · h)) (R := (R' · h)) Ge hl
  have hd := (disk_ex (i := m₀) (L := (L' · h)) (R := (R' · h)) Ge hn).1
  have e1 : trv (dual K) (q m₀) l h = trv (dual K) (q m₀) (dsa (dual K) (q m₀) (denseSeq ℂ n) (L' m₀ h) (R' m₀ h)) h :=
    trv_move (i := m₀) (L := (L' · h)) (R := (R' · h)) Ge hl hd hw _
  rw [← E.pt, e1, g2 _ hd]
  exact g1 n hn

/-- The order of the leaves is the order of the times. -/
theorem order_thru {c : Contour} {L R : Tree} (h : c.realizes k z L R) (m n : ℕ) :
    leftOrder k z L m n ↔ c.through (z m) < c.through (z n) := by
  obtain ⟨-, -, ⟨⟨-, T, -, -, hTl, hTv⟩, -⟩, h4, -⟩ := h
  have hT : ∀ i, T i = c.through (z i) := fun i => by
    have : T i ∈ c.η ⁻¹' {z i} := hTv i
    rw [h4 i] at this
    exact this
  rw [hTl m n, hT, hT]

theorem share_start {a b : Curve} {V : Set Sph} (h : a.sharesEarly b V) : b.run 0 ∈ V := by
  obtain ⟨_, -, t, ht, _, -, v, hv, h1, -⟩ := h
  have h2 := N1_1.part_run b (τ := v) ⟨(ht.1.trans hv.1).le, hv.2.le⟩ (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [mul_zero] at h2
  rw [← h2]
  exact h1 (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

/-- The branch of a sample starts at its point. -/
theorem branch_start (hk : flowing k) {v : ℂ} {A : PlaneField → Ray} (hA : Smp k v (π / 2) A) :
    ∀ᵐ h ∂plaw (sd k), (planeBranch v (A h)).run 0 = pt v := by
  obtain ⟨F, hF⟩ := exists_version hk
  filter_upwards [N32_1Fin.worldStep hk hF {v} (countable_singleton v), N28_4Fin.sample_ray hk hF (id_law k) (hA.ray hk)] with h W ⟨j, h2⟩
  have h1 : Nice (ray F (π / 2) v h) := W.nL v rfl
  have h3 : A h = ((ray F (π / 2) v h).addIndex j).sequence := h2
  rw [h3]
  show (Ray.limitPath ⊤ v _).run 0 = _
  rw [h1.limitPath j v]
  exact N28_4Fin.run_zero (h1.ridge v)

/-- **The order of two points is the order of all points close to them.** -/
theorem order_near {A : Curve} {x x' : ℂ} (hx : x ∈ H) (hx' : x' ∈ H) (hne : x ≠ x') (h : Once A x) (h' : Once A x') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y y', dist y x < 2 * δ → dist y' x' < 2 * δ → Once A y → Once A y' → (Prior A x x' ↔ Prior A y y') := by
  have ht : A.firstTime {pt x} ≠ A.firstTime {pt x'} := fun e => hne (by
    have h1 := (first_mem h).2
    rw [e, (first_mem h').2] at h1
    exact (OnePoint.coe_injective h1).symm)
  have hε : 0 < |A.firstTime {pt x} - A.firstTime {pt x'}| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 ht))
  obtain ⟨O, o1, o2, -, o3⟩ := near hx (times_of_once h) hε
  obtain ⟨O', p1, p2, -, p3⟩ := near hx' (times_of_once h') hε
  obtain ⟨r, r0, r1⟩ := Metric.isOpen_iff.1 o1 x o2
  obtain ⟨r', r0', r1'⟩ := Metric.isOpen_iff.1 p1 x' p2
  refine ⟨min r r' / 2, by positivity, fun y y' hy hy' hO hO' => ?_⟩
  have h1 := o3 y (r1 (Metric.mem_ball.2 (by linarith [min_le_left r r']))) _ (first_mem hO)
  have h2 := p3 y' (r1' (Metric.mem_ball.2 (by linarith [min_le_right r r']))) _ (first_mem hO')
  unfold Prior
  rw [abs_lt] at h1 h2
  rcases ht.lt_or_gt with h3 | h3
  · rw [abs_of_neg (sub_neg.2 h3)] at h1 h2
    exact ⟨fun _ => by linarith [h1.2, h2.1], fun _ => h3⟩
  · rw [abs_of_pos (sub_pos.2 h3)] at h1 h2
    exact ⟨fun h4 => absurd h4 (not_lt.2 h3.le), fun h4 => by linarith [h1.1, h2.2]⟩

/-- **The rays from fixed points of the disk join the inherited rays.** -/
theorem realizeStep : RealizeStep := by
  intro hBl h3 h4 K hK G hG hLE hOn z L R H i qs hqs
  have hk := flw hK
  have hP := isProb_plaw (good hk)
  obtain ⟨q, L', R', m₀, E⟩ := exists_ext hk H i
  have hqH : ∀ j, qs j ∈ IGBlueprint.H := fun j => hqs.1.1 (mem_range_self j)
  filter_upwards [ae_all_iff.2 fun j => reach_all h3 h4 hk H E (hqH j), ae_all_iff.2 fun j => once_all h3 h4 hK hLE E (hOn _ (hqH j)),
    geo_ae h3 h4 hk E.sites E.two, (N32_2Fin.n32_2 (dual K) hk).1.2 (plaw (sd (dual K))) z id L R H,
    (N32_1Fin.n32_1 (dual K) (plaw (sd (dual K))) z id L R H).1, ae_all_iff.2 fun m => branch_start hk (two_of_trees H m).1]
    with h g1 g2 Ge hre hoc hst l hl
  refine ⟨fun j δ hδ => g1 j l hl δ hδ, fun a b hab => ?_⟩
  have eO : leftOrder (dual K) z (L h) = rightOrder (dual K) z (R h) := hoc.2.2.1
  obtain ⟨δ, hδ, hn⟩ := order_near (hqH a) (hqH b) (hqs.2.ne hab) (g2 a l hl) (g2 b l hl)
  -- a branch which is reached starts at a point of the disk
  have pos : ∀ {x : ℂ} {m : ℕ}, Graft.reaches ⟨dual K, raw (dual K) (z i) (L · i) l h, l.chartAt (z i), z, L h, R h⟩ x m δ →
      ∃ y, dist y x < 2 * δ ∧ At l (z i) (z m) y := fun {x m} ⟨B, b1, b2, b3, b4⟩ => by
    have h5 := share_start (b4 .left)
    have h6 : (planeBranch (z m) (L h m)).run 0 ∈ l.chartAt (z i) '' onSphere B.inside := h5
    rw [hst m] at h6
    obtain ⟨_, ⟨y, hy, rfl⟩, h7⟩ := h6
    obtain ⟨pB, -⟩ := launch_code hk (plain_hrm (dual (dual K))) b1 b2 0
    have b2' : x ∈ Metric.ball B.z B.r := interior_subset b2
    have hy' : y ∈ Metric.ball B.z B.r := interior_subset hy
    refine ⟨y, ?_, pB.sub (subset_closure (pB.ins.2 (subset_closure hy))), h7⟩
    have h8 := dist_triangle_right y x B.z
    rw [Metric.mem_ball] at b2' hy'
    linarith
  have eL : L h i = L' m₀ h := (congrFun E.left h).symm
  have eR : R h i = R' m₀ h := (congrFun E.right h).symm
  rw [eL, eR] at hl
  obtain ⟨-, -, b1, b2, -⟩ := hBl (dual K) 0 q (L' · h) (R' · h) (ctr (dual K) h) hk E.sites Ge m₀ l hl
  refine ⟨δ, hδ, fun m n hm hn' => ?_⟩
  obtain ⟨y, y1, y2⟩ := pos hm
  obtain ⟨y', y1', y2'⟩ := pos hn'
  obtain ⟨m', hm'⟩ := E.all m
  obtain ⟨n', hn''⟩ := E.all n
  rw [← hm', ← E.pt] at y2
  rw [← hn'', ← E.pt] at y2'
  have o1 := (b1 m' y y2).2.1
  have o2 := (b1 n' y' y2').2.1
  have o3 := b2 m' n' y y' y2 y2'
  rw [hm', hn''] at o3
  have key : (trv (dual K) (z i) l h).visitOrder qs a b ↔ leftOrder (dual K) z (L h) m n := by
    refine (hn y y' y1 y1' ?_ ?_).trans ?_
    · rw [← E.pt]; exact o1
    · rw [← E.pt]; exact o2
    · rw [order_thru hre m n, ← E.pt]; exact o3
  refine ⟨key, ?_⟩
  show _ ↔ rightOrder (dual K) z (R h) m n
  rw [← eO]; exact key

end IGBlueprint.Lib.N36_2Fin
