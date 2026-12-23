import IGBlueprint.Lib.N68_4FinBra
import IGBlueprint.Lib.N68_4FinHgh
import IGBlueprint.Lib.N60_1FinEar

/-!
# Node 68.4: a seed is joined to the shore off the past

`shore_path`: a point `x` of the half-plane and a boundary point `y` of its region off a closed set are joined, in the coordinate of the disc, by a path which stays in this
region up to its end. `Br.free`: before the block of a seed its region has a boundary point which is not visited yet; so the seed is joined to the shore off the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N36_2Fin (Past Sv exists_cell isClosed_past)

/-- **A path in the region of `x` to a free boundary point.** -/
theorem shore_path {P : Set Sph} (hP : IsClosed P) {x y : Sph} (hx : x ∈ half) (hxP : x ∉ P) (hy : y ∈ frontier half) (hyP : y ∉ P) (hyV : y ∈ closure (Sv P x)) :
    ∃ κ : ℝ → ℂ, ContinuousOn κ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1) ∧ κ 0 = toRound x ∧ κ 1 = toRound y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ p ∈ closure half, p ∉ P ∧ κ t = toRound p := by
  have hxc := subset_closure hx
  have hyc := frontier_subset_closure hy
  have CV := exists_cell hP hxc hxP
  set V := Sv P x with hV
  have hVo : IsOpen V := CV.isOpen hP
  have hVs := CV.sub
  have xV : x ∈ V := by
    obtain ⟨N, h1, h2, h3⟩ := CV.near; exact h3 ⟨h2, hx⟩
  have hyn := exists_cell hP hyc hyP
  rw [CV.eq_of hP hyc hyP hyV] at hyn
  obtain ⟨N, hN, hyN, hNV⟩ := hyn.near
  -- the region in the disc
  let O : Set ℂ := ball 0 1 ∩ ofRound ⁻¹' V
  have hOo : IsOpen O := (N5_3Fin.continuousOn_ofRound.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hVo
  have hOe : O = toRound '' V := by
    ext w
    constructor
    · rintro ⟨-, h2⟩; exact ⟨_, h2, N5_3Fin.toRound_ofRound w⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' := (hVs hp).1
      exact ⟨N5_3Fin.toRound_mem_ball hp', by rw [mem_preimage, N5_3Fin.ofRound_toRound (subset_closure hp')]; exact hp⟩
  have hOc : IsConnected O := by
    rw [hOe]
    exact ⟨⟨_, mem_image_of_mem _ xV⟩, CV.conn.image _ (N5_3Fin.continuousOn_toRound.mono fun p hp => subset_closure (hVs hp).1)⟩
  have hOp := hOo.isConnected_iff_isPathConnected.1 hOc
  -- a short radius at the boundary point
  set w := toRound y with hw
  have hw1 : ‖w‖ = 1 := by
    refine le_antisymm (N5_3Fin.norm_toRound hyc) (not_lt.1 fun h => ?_)
    have h1 := N5_3Fin.ofRound_mem_half (mem_ball_zero_iff.2 h)
    rw [N5_3Fin.ofRound_toRound hyc] at h1
    exact (N36_2Fin.isOpen_half.frontier_eq ▸ hy).2 h1
  obtain ⟨ρ, hρ, h3⟩ : ∃ ρ > 0, ∀ v ∈ closedBall (0 : ℂ) 1, dist v w < ρ → ofRound v ∈ N := by
    have h4 : ContinuousWithinAt ofRound (closedBall 0 1) w := N5_3Fin.continuousOn_ofRound w (mem_closedBall_zero_iff.2 hw1.le)
    have h5 : ofRound w = y := N5_3Fin.ofRound_toRound hyc
    obtain ⟨ρ, hρ, h6⟩ := Metric.mem_nhdsWithin_iff.1 (h4.preimage_mem_nhdsWithin (by rw [h5]; exact hN.mem_nhds hyN))
    exact ⟨ρ, hρ, fun v hv hd => h6 ⟨hd, hv⟩⟩
  let η : ℝ := min (ρ / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hρ) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hη2 : η ≤ ρ / 2 := min_le_left _ _
  let γ : ℝ → ℂ := fun t => ((1 - η * (1 - t) : ℝ) : ℂ) * w
  have hγc : Continuous γ := by show Continuous fun t : ℝ => ((1 - η * (1 - t) : ℝ) : ℂ) * w; fun_prop
  have hγO : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ O := fun t ht => by
    have h4 : 0 < η * (1 - t) := mul_pos hη (by linarith [ht.2])
    have h5 : η * (1 - t) ≤ η := mul_le_of_le_one_right hη.le (by linarith [ht.1])
    have h6 : ‖γ t‖ < 1 := by
      show ‖((1 - η * (1 - t) : ℝ) : ℂ) * w‖ < 1
      rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have h7 : dist (γ t) w < ρ := by
      have : γ t - w = ((-(η * (1 - t)) : ℝ) : ℂ) * w := by show ((1 - η * (1 - t) : ℝ) : ℂ) * w - w = _; push_cast; ring
      rw [dist_eq_norm, this, norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h4]; linarith
    exact ⟨mem_ball_zero_iff.2 h6, hNV ⟨h3 _ (mem_closedBall_zero_iff.2 h6.le) h7, N5_3Fin.ofRound_mem_half (mem_ball_zero_iff.2 h6)⟩⟩
  have hγ1 : γ 1 = w := by show ((1 - η * (1 - 1) : ℝ) : ℂ) * w = w; simp
  have j1 : JoinedIn (O ∪ {w}) (toRound x) (γ 0) :=
    (hOp.joinedIn _ (by rw [hOe]; exact mem_image_of_mem _ xV) _ (hγO 0 ⟨le_rfl, zero_lt_one⟩)).mono subset_union_left
  have j2 : JoinedIn (O ∪ {w}) (γ 0) w := by
    refine JoinedIn.ofLine (f := γ) hγc.continuousOn rfl hγ1 ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h | h
    · exact Or.inl (hγO t ⟨ht.1, h⟩)
    · rw [h, hγ1]; exact Or.inr rfl
  obtain ⟨p, hp⟩ := j1.trans j2
  have hmem : ∀ t : ℝ, p.extend t ∈ O ∪ {w} := fun t => by
    have : p.extend t ∈ range p := by rw [← p.extend_range]; exact mem_range_self t
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact hp u
  refine ⟨p.extend, p.continuous_extend.continuousOn, fun t _ => ?_, p.extend_zero, p.extend_one, fun t _ => ?_⟩
  · rcases hmem t with h | h
    · exact (mem_ball_zero_iff.1 h.1).le
    · rw [mem_singleton_iff.1 h, hw1]
  · rcases hmem t with h | h
    · exact ⟨ofRound (p.extend t), subset_closure (hVs h.2).1, (hVs h.2).2, (N5_3Fin.toRound_ofRound _).symm⟩
    · exact ⟨y, hyc, hyP, h⟩

variable {A : Curve} {z : SeedList} {C : ℕ → Region} {f : ℕ → SphereMap} {B c : ℕ → Curve} {a : ℕ → ℝ}

/-- The branch before its cut is a proper beginning. -/
theorem Br.strict (R : Br A z C c a) (i : ℕ) {σ : ℝ} (hσ : σ ∈ Ico 0 (a i)) : ((c i).part 0 σ).StrictPrefix ((c i).part 0 (a i)) := by
  have h := (R.cut i).len
  rw [N1_1.Lc_part _ ⟨(R.aI i).1.le, (R.aI i).2⟩] at h
  exact N51_3Fin.part_lt ((pos_iff_pos_of_mul_pos h).1 (R.aI i).1) hσ.1 hσ.2 (R.aI i).2

/-- **Before the block the seed is joined to the shore off the past.** -/
theorem Br.free (D : Cd A z C f B) (R : Br A z C c a) (i : ℕ) {r : ℝ} (hr : r ∈ Ico 0 (A.firstIn (C i))) : ∃ κ : ℝ → ℂ, ∃ θ ∈ Ioo 0 (2 * π),
    ContinuousOn κ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1) ∧ κ 0 = crv A (tm A z i) ∧ κ 1 = ea θ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 r, κ t ≠ crv A u := by
  have hzi : pt (z i) ∈ half := ⟨z i, D.inH i, rfl⟩
  have hzc := subset_closure hzi
  obtain ⟨h1, σ, hσ, h2, h3⟩ := R.region i r hr
  have hF1 := (D.clock i).2.1.le.trans (D.clock i).2.2.1
  have hσI : σ ∈ unitInterval := ⟨hσ.1, hσ.2.le.trans (R.aI i).2⟩
  have hoff : pt (z i) ∉ Past (c i) σ := fun h => h1 (h2 h)
  have CV := exists_cell (isClosed_past (c i) σ) hzc hoff
  obtain ⟨y, ⟨hy, hyP⟩, hyV⟩ := (R.cut i).yes _ (R.strict i hσ)
  unfold Curve.atPoint at hyV
  rw [N51_1Fin.Tre.trace_past _ hσI] at hyP hyV
  have e1 : connectedComponentIn (half \ Past (c i) σ) (pt (z i)) = Sv (Past (c i) σ) (pt (z i)) := by
    obtain ⟨N, n1, n2, n3⟩ := CV.near
    exact (CV.comp_eq (n3 ⟨n2, hzi⟩)).symm
  rw [e1] at hyV
  -- another free boundary point, not the pole
  have hyn := exists_cell (isClosed_past (c i) σ) (frontier_subset_closure hy) hyP
  rw [CV.eq_of (isClosed_past _ _) (frontier_subset_closure hy) hyP hyV] at hyn
  obtain ⟨N, hN, hyN, hNV⟩ := hyn.near
  obtain ⟨y', ⟨hy'N, hy'P⟩, _, ⟨x, -, rfl⟩, rfl⟩ := _root_.mem_closure_iff.1 (N60_1Fin.rat_dense 0 hy) _ (hN.inter (isClosed_past (c i) σ).isOpen_compl) ⟨hyN, hyP⟩
  have hy'f : realPt (x : ℝ) ∈ frontier half := N17_2Far.pt_real_mem _
  have hy'V : realPt (x : ℝ) ∈ closure (Sv (Past A r) (pt (z i))) := by
    rw [h3, _root_.mem_closure_iff]
    intro O hO hO'
    obtain ⟨p, hp, hp'⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hy'f) _ (hO.inter hN) ⟨hO', hy'N⟩
    exact ⟨p, hp.1, hNV ⟨hp.2, hp'⟩⟩
  have hy'A : realPt (x : ℝ) ∉ Past A r := by
    rintro ⟨u, hu, e⟩
    have hu0 : 0 < r := by
      refine lt_of_le_of_ne hr.1 fun e0 => hy'P ?_
      have : u = 0 := le_antisymm (by rw [e0]; exact hu.2) hu.1
      refine ⟨0, ⟨le_rfl, hσ.1⟩, ?_⟩
      rw [R.zero i, ← e, this]; exact D.shape.1.symm
    have hO : IsOpen (A.run ⁻¹' N) := hN.preimage (N17_2Window.continuous_run A)
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hO u (by show A.run u ∈ N; rw [e]; exact hy'N)
    obtain ⟨t, ht, ht'⟩ := one_between D.once (x := max 0 (u - δ)) (y := min r (u + δ)) (le_max_left _ _)
      (max_lt (lt_min hu0 (by linarith [hu.1])) (lt_min (by linarith [hu.2]) (by linarith))) ((min_le_left _ _).trans (by linarith [hr.2]))
    have t1 := max_lt_iff.1 ht'.1
    have t2 := lt_min_iff.1 ht'.2
    have h4 : A.run t ∈ Sv (Past (c i) σ) (pt (z i)) := hNV ⟨hb (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), (one_mem ht).2.1⟩
    rw [← h3] at h4
    exact ((exists_cell (isClosed_past A r) hzc h1).sub h4).2 ⟨t, ⟨t1.1.le, t2.1.le⟩, rfl⟩
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := shore_path (isClosed_past A r) hzi h1 hy'f hy'A hy'V
  obtain ⟨θ, hθ, eθ⟩ := ea_surj (p := toRound (realPt (x : ℝ))) (N5_3Fin.norm_real_round _) fun e => by
    have := N5_3Fin.injOn_toRound (frontier_subset_closure hy'f) N1_1.pole_mem_closure_half (e.trans N5_3Fin.toRound_pole.symm)
    exact OnePoint.coe_ne_infty _ this
  refine ⟨κ, θ, hθ, k1, k2, by rw [k3, ← D.at_seed i]; rfl, k4.trans eθ.symm, fun t ht u hu e => ?_⟩
  obtain ⟨p, hp, hpP, e'⟩ := k5 t ht
  have h4 := N5_3Fin.injOn_toRound hp (run_cl D.tr ⟨hu.1, by linarith [hu.2, hr.2]⟩) (e'.symm.trans e)
  exact hpP ⟨u, hu, h4.symm⟩

end IGBlueprint.Lib.N68_4Fin
