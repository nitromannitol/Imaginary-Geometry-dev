import IGBlueprint.Lib.N30_5FinRan
import IGBlueprint.Lib.N30_3FinJn

/-!
# Node 30.5: in the plane no charge has finite cost

`eq_of_far`: if two sequences of connected plates in the plane start in a fixed disc and reach every radius, then a
charge of finite cost has the same value on both: on the circles of radius between `ε` and `R` a plate function takes both
values, which costs at least `(a i - a j)² log (R/ε) / (4π²)`. `planeLattice`: the step `PlaneLattice` of
`N30_5FinDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint N22_1Fin N25_1Fin

/-! ### Plates which reach infinity -/

section Far

variable {m : ℕ} {U : Window} {E : ℕ → Plates m} {a : Charges m}

/-- **Two plates which reach infinity have the same value** if the costs are bounded. -/
theorem eq_of_far (hU : U = ⊤) (ha : finiteCost U E a) {i j : Fin m} {ε : ℝ} (hε : 0 < ε)
    (hci : ∀ t, IsPreconnected (E t i)) (hcj : ∀ t, IsPreconnected (E t j))
    (hni : ∀ t, (Metric.ball 0 ε ∩ E t i).Nonempty) (hnj : ∀ t, (Metric.ball 0 ε ∩ E t j).Nonempty)
    (hfi : ∀ R : ℝ, ∃ t₀, ∀ t ≥ t₀, ∃ p ∈ E t i, R ≤ dist p 0)
    (hfj : ∀ R : ℝ, ∃ t₀, ∀ t ≥ t₀, ∃ p ∈ E t j, R ≤ dist p 0) : a i = a j := by
  by_contra hne
  obtain ⟨hex, C, hC⟩ := ha
  have hD : (0 : ℝ) < ((a i : ℝ) - a j) ^ 2 := by
    have : (a i : ℝ) - a j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    positivity
  set M : ℝ := (|C| + 1) * (4 * π ^ 2) / ((a i : ℝ) - a j) ^ 2 with hM
  have hπ := Real.pi_pos
  have hMpos : 0 < M := by positivity
  set R := ε * Real.exp M with hR
  have hεR : ε < R := lt_mul_of_one_lt_right hε (Real.one_lt_exp_iff.2 hMpos)
  have hlog : Real.log (R / ε) = M := by rw [hR, mul_div_cancel_left₀ _ hε.ne', Real.log_exp]
  obtain ⟨t₁, h₁⟩ := hfi R
  obtain ⟨t₂, h₂⟩ := hfj R
  set t := max t₁ t₂
  obtain ⟨p, hp, hpR⟩ := h₁ t (le_max_left _ _)
  obtain ⟨q, hq, hqR⟩ := h₂ t (le_max_right _ _)
  have hle : (|C| + 1 : ℝ) ≤ plateCost U (E t) a := by
    obtain ⟨g₀, hg₀⟩ := hex t
    refine le_csInf ⟨_, g₀, hg₀, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    have val : ∀ l, ∀ w ∈ E t l, g w = a l := fun l w hw => by
      obtain ⟨V, -, hV, hVe⟩ := hg.2.2.2 l
      exact hVe (hV hw)
    have h := N30_3FinCir.circle_bound (points U) g 0 ε R (a i) (a j) U.isOpen hg.1 hg.2.1 hε hεR
      (by subst hU; exact fun _ _ => trivial)
      (fun ρ hρ => by
        obtain ⟨w, hw, hwE⟩ := N30_3FinJn.meets_sphere (hci t) hρ (hni t) hp hpR
        exact ⟨w, hw, val i w hwE⟩)
      (fun ρ hρ => by
        obtain ⟨w, hw, hwE⟩ := N30_3FinJn.meets_sphere (hcj t) hρ (hnj t) hq hqR
        exact ⟨w, hw, val j w hwE⟩)
    rw [hlog] at h
    refine le_trans (le_of_eq ?_) h
    rw [hM]
    generalize ((a i : ℝ) - a j) ^ 2 = D at hD
    have hD' := hD.ne'
    field_simp
  have h3 : plateCost U (E t) a ≤ C := hC ⟨t, rfl⟩
  linarith [le_abs_self C]

/-- The charge zero has cost zero. -/
theorem finiteCost_zero : finiteCost U E (0 : Charges m) := by
  have h0 : ∀ t, plateValues U (E t) (0 : Charges m) (fun _ => 0) := fun t =>
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport], fun i =>
      ⟨univ, isOpen_univ, subset_univ _, fun w _ => by simp⟩⟩
  refine ⟨fun t => ⟨_, h0 t⟩, 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hb : BddBelow {q | ∃ g, plateValues U (E t) (0 : Charges m) g ∧ q = energy (points U) g} :=
    ⟨0, by rintro _ ⟨g, -, rfl⟩; exact N39_1.energy_nonneg _ _⟩
  refine (csInf_le hb ⟨_, h0 t, rfl⟩).trans (le_of_eq ?_)
  rw [N39_1.energy_eq]; simp

end Far

/-! ### The stages of one complete ray in the plane -/

section Stage

variable {p : Seed} {U : Window} {z : ℂ} {g : Ray}

theorem stage_seed (h : Rg p (around U z) g) (k : ℕ) : z ∈ (Ray.geometry U z g k).finiteTrace := by
  rw [h.geometry_trace]; exact ⟨0, mem_insert _ _, zero_add z⟩

theorem stage_conn (h : Rg p (around U z) g) (k : ℕ) : IsPreconnected (Ray.geometry U z g k).finiteTrace := by
  rw [h.geometry_trace]
  exact ((trace_isConnected (h.adm k).tendsto (h.adm k).continuous_η.continuousOn).image _
    (continuous_id.add continuous_const).continuousOn).isPreconnected

theorem stage_far (hU : U = ⊤) (h : Rg p (around U z) g) (R : ℝ) :
    ∃ t₀, ∀ t ≥ t₀, ∃ y ∈ (Ray.geometry U z g t).finiteTrace, R ≤ dist y 0 := by
  obtain ⟨t₀, h₀⟩ := N29_1.exists_exhauster_of_isCompact (isCompact_closedBall (0 : ℂ) (R + ‖z‖))
  refine ⟨t₀, fun t ht => ?_⟩
  rw [h.geometry_trace]
  refine ⟨_, ⟨_, mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩, rfl⟩, ?_⟩
  have h1 : (g t).η (Ray.endTime (around U z) g t) ∉ points (exhauster (around U z) t) := (h.cons t).1.1
  rw [around_top hU] at h1 ⊢
  have h2 : R + ‖z‖ < ‖(g t).η (Ray.endTime ⊤ g t)‖ := by
    by_contra hle
    exact h1 (N29_1.exhauster_mono ht (h₀ (mem_closedBall_zero_iff.2 (not_lt.1 hle))))
  rw [dist_zero_right]
  have h3 := norm_sub_norm_le ((g t).η (Ray.endTime ⊤ g t)) (-z)
  rw [norm_neg, sub_neg_eq_add] at h3
  show R ≤ ‖(g t).η (Ray.endTime ⊤ g t) + z‖
  linarith

end Stage

/-! ### The lattice in the plane -/

/-- **In the plane no charge other than zero has finite cost** if every ray is completed. -/
theorem planeLattice {n : ℕ} (d : Survey n) (m : ℕ) : PlaneLattice d m := by
  intro Ω _ P r hr _ hl hU
  filter_upwards [(N30_2FinG.ae_rays hr.1).2, hl] with x h1 h2
  refine subset_antisymm ?_ ?_
  · rintro a ⟨⟨a1, a2, a3⟩, hfin⟩
    have hst : ∀ i, (r.s x i).atCut = .full → ∀ t, r.stages x t i =
        (Ray.geometry d.b.U (d.z (r.s x i).label) (r.γ x (r.s x i).label) t).finiteTrace :=
      fun i hi t => ite_eq_left hi
    have hfull : ∀ i j, (r.s x i).atCut = .full → (r.s x j).atCut = .full → a i = a j := by
      intro i j hi hj
      refine eq_of_far hU hfin (ε := ‖d.z (r.s x i).label‖ + ‖d.z (r.s x j).label‖ + 1) (by positivity)
        (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun R => ?_) (fun R => ?_)
      · rw [hst i hi]; exact stage_conn (h1 _) t
      · rw [hst j hj]; exact stage_conn (h1 _) t
      · rw [hst i hi]
        exact ⟨_, mem_ball_zero_iff.2 (by linarith [norm_nonneg (d.z (r.s x j).label)]), stage_seed (h1 _) t⟩
      · rw [hst j hj]
        exact ⟨_, mem_ball_zero_iff.2 (by linarith [norm_nonneg (d.z (r.s x i).label)]), stage_seed (h1 _) t⟩
      · simp only [hst i hi]; exact stage_far hU (h1 _) R
      · simp only [hst j hj]; exact stage_far hU (h1 _) R
    have hact : ∀ i, r.active x i → ∃ j, (r.s x j).atCut = .full ∧ a i = a j := by
      intro i hi
      obtain ⟨j, hj, hjf⟩ := h2 (r.s x i).label
      have hja : r.active x j := by unfold SurveyRun.active; rw [hjf]; simp
      have ha : r.anchor x i = r.anchor x j := by unfold SurveyRun.anchor; rw [hj]
      refine ⟨j, hjf, a2 i j ⟨hi, hja, ?_⟩⟩
      rw [ha]
      refine mem_connectedComponentIn (mem_iUnion.2 ⟨j, ?_⟩)
      rw [show r.pieces x j = (r.s x j).seen d.b.U d.z (r.γ x) from ite_eq_left hja]
      unfold Request.seen
      rw [hjf]
      exact mem_iUnion.2 ⟨0, stage_seed (h1 _) 0⟩
    funext i
    by_cases hi : r.active x i
    · obtain ⟨i₀, h3, h4⟩ := WellFounded.has_min (wellFounded_lt (α := Fin m)) {i | r.active x i} ⟨i, hi⟩
      have h5 : a i₀ = 0 := a3 hU i₀ h3 fun j hj hja => h4 j hja hj
      obtain ⟨j, hj, hij⟩ := hact i hi
      obtain ⟨j', hj', hij'⟩ := hact i₀ h3
      rw [hij, hfull j j' hj hj', ← hij', h5]; rfl
    · exact a1 i hi
  · rintro _ rfl
    exact ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, finiteCost_zero⟩

end IGBlueprint.Lib.N30_5Fin
