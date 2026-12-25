import MoT.S05M2A

/-! # Piece M2, part (b): existence, uniqueness and Borel dependence of the normalized Riemann maps -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint TopologicalSpace InteractingSLE Function
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N28_2P2c (cen isOpen_cen meas_disc_cen)
open scoped ComplexOrder

namespace MoT.S05M2

/-! ### One domain -/

theorem ball0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

theorem Disky.conn {U : Window} {z : ℂ} (h : Disky U z) : IsConnected (points (cpt U z)) :=
  isConnected_connectedComponentIn_iff.2 h.1

theorem exists_isNorm {U : Window} {z : ℂ} (h : Disky U z) : ∃ f, IsNorm U z f :=
  exists_isConformalBijection_ball_onto (cpt U z).isOpen h.conn h.2.1 h.2.2 (mem_cpt h.1)

/-- Two normalized maps are equal: the kernel theorem for constant sequences. -/
theorem isNorm_eq {U : Window} {z : ℂ} (h : Disky U z) {f g : ℂ → ℂ} (hf : IsNorm U z f) (hg : IsNorm U z g) :
    EqOn f g (ball 0 1) := fun w hw => by
  have hk := kernelConvergesTo_iUnion_of_monotone (G := fun _ : ℕ => points (cpt U z)) (w₀ := z) monotone_const
    (fun _ => (cpt U z).isOpen) (fun _ => h.conn.isPreconnected) (mem_cpt h.1) (by rw [iUnion_const]; exact h.2.2)
  rw [iUnion_const] at hk
  have hl := (kernel_convergence_iff (f := fun _ : ℕ => f) (fun _ => hf.1) (fun _ => hf.2.1) (fun _ => hf.2.2)
    (Or.inr hg)).2 hk
  exact tendsto_nhds_unique tendsto_const_nhds (hl.tendsto_at hw)

theorem isNorm_congr {U : Window} {z : ℂ} {f g : ℂ → ℂ} (hf : IsNorm U z f) (he : EqOn g f (ball 0 1)) :
    IsNorm U z g := by
  refine ⟨⟨hf.1.1.congr he, hf.1.2.congr he.symm⟩, (he ball0).trans hf.2.1, ?_⟩
  rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds ball0) he).deriv_eq]
  exact hf.2.2

theorem rmap_norm {U : Window} {z : ℂ} (h : Disky U z) : IsNorm U z (rmap U z) := by
  refine isNorm_congr (Classical.epsilon_spec (exists_isNorm h)) fun w hw => ?_
  rw [rmap, ite_eq_left h, indicator_of_mem hw]

theorem rinv_props {U : Window} {z : ℂ} (h : Disky U z) :
    IsConformalBijection (rinv U z) (points (cpt U z)) (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, rinv U z (rmap U z w) = w) ∧
      ∀ w ∈ points (cpt U z), rmap U z (rinv U z w) = w := by
  have hf := rmap_norm h
  have he : EqOn (rinv U z) (invFunOn (rmap U z) (ball 0 1)) (points (cpt U z)) := fun w hw => by
    rw [rinv, ite_eq_left h, indicator_of_mem hw]
  have hi := isConformalBijection_invFunOn isOpen_ball hf.1
  refine ⟨⟨hi.1.congr he, hi.2.congr he.symm⟩, fun w hw => ?_, fun w hw => ?_⟩
  · rw [he (hf.1.2.mapsTo hw)]
    exact hf.1.2.injOn.leftInvOn_invFunOn hw
  · rw [he hw]
    exact invFunOn_eq (hf.1.2.surjOn hw)

/-! ### The component moved to the origin -/

/-- The component of the base point, moved to the origin. -/
def ctr (p : Window × ℂ) : Set ℂ := cen (fun p : Window × ℂ => points p.1) Prod.snd p

theorem mem_ctr {p : Window × ℂ} {w : ℂ} : w ∈ ctr p ↔ w + p.2 ∈ points (cpt p.1 p.2) := Iff.rfl

theorem isOpen_ctr (p : Window × ℂ) : IsOpen (ctr p) := isOpen_cen (fun p => p.1.isOpen) p

theorem meas_ctr (c : ℂ) (r : ℝ) : MeasurableSet {p | closedBall c r ⊆ ctr p} :=
  meas_disc_cen (W := fun p : Window × ℂ => points p.1) (c := Prod.snd) (fun p => p.1.isOpen)
    (fun c r => meas_ball measurable_fst c r) measurable_snd c r

theorem shift_bij (p : Window × ℂ) : IsConformalBijection (fun w => w + p.2) (ctr p) (points (cpt p.1 p.2)) :=
  ⟨by fun_prop, fun _ hw => hw, fun _ _ _ _ h => add_right_cancel h,
    fun w hw => ⟨w - p.2, mem_ctr.2 (by rwa [sub_add_cancel]), sub_add_cancel _ _⟩⟩

theorem shift_bij' (p : Window × ℂ) : IsConformalBijection (fun w => w - p.2) (points (cpt p.1 p.2)) (ctr p) :=
  ⟨by fun_prop, fun w hw => mem_ctr.2 (by rwa [sub_add_cancel]), fun _ _ _ _ h => sub_left_inj.1 h,
    fun w hw => ⟨w + p.2, hw, add_sub_cancel_right _ _⟩⟩

theorem ctr_props {p : Window × ℂ} (h : p.2 ∈ points p.1) :
    IsConnected (ctr p) ∧ 0 ∈ ctr p ∧ (IsSimplyConnected (ctr p) ↔ IsSimplyConnected (points (cpt p.1 p.2))) ∧
      (ctr p = univ ↔ points (cpt p.1 p.2) = univ) := by
  refine ⟨?_, ?_, ⟨isSimplyConnected_of_isConformalBijection (isOpen_ctr p) (shift_bij p),
    isSimplyConnected_of_isConformalBijection (cpt p.1 p.2).isOpen (shift_bij' p)⟩, fun h' => ?_, fun h' => ?_⟩
  · have hc : IsConnected (points (cpt p.1 p.2)) := isConnected_connectedComponentIn_iff.2 h
    rw [← (shift_bij' p).2.image_eq]
    exact hc.image _ (shift_bij' p).1.continuousOn
  · rw [mem_ctr, zero_add]; exact mem_cpt h
  · refine eq_univ_of_forall fun w => ?_
    have : w - p.2 ∈ ctr p := h' ▸ mem_univ _
    rwa [mem_ctr, sub_add_cancel] at this
  · exact eq_univ_of_forall fun w => mem_ctr.2 (h' ▸ mem_univ _)

/-! ### Simple connectivity is a Borel condition -/

/-- An open connected proper `V ∋ 0` is simply connected if and only if the hole fillings of its finite
approximations stay in `V`. -/
theorem sc_iff {V : Set ℂ} (hVo : IsOpen V) (hVc : IsConnected V) (h0 : (0 : ℂ) ∈ V) (hne : V ≠ univ) :
    IsSimplyConnected V ↔
      ∀ n, 0 ∈ ratDiscUnion (ratDiscIndices V n) → ratApprox (ratDiscIndices V n) 0 ⊆ V := by
  refine ⟨fun h n _ => ratApprox_subset hVo h 0 n, fun h => ?_⟩
  obtain ⟨K, hK⟩ := exists_mem_connectedComponentIn_ratDiscUnion hVo hVc h0 h0
  have hN : ∀ n, 0 ∈ ratDiscUnion (ratDiscIndices V (n + K)) := fun n =>
    ratDiscUnion_mono (ratDiscIndices_mono (Nat.le_add_left K n)) (connectedComponentIn_subset _ _ hK)
  let G (n : ℕ) : Set ℂ := ratApprox (ratDiscIndices V (n + K)) 0
  have hG : (⋃ n, G n) = V := by
    refine subset_antisymm (iUnion_subset fun n => h _ (hN n)) fun w hw => ?_
    obtain ⟨m, hm⟩ := exists_mem_ratApprox hVo hVc h0 hw
    exact mem_iUnion.2 ⟨m, ratApprox_mono 0 (Nat.le_add_right m K) hm⟩
  have hp := fun n => ratApprox_props (hN n)
  have hk := kernelConvergesTo_iUnion_of_monotone (G := G) (w₀ := 0)
    (fun n m hnm => ratApprox_mono 0 (Nat.add_le_add_right hnm K)) (fun n => (hp n).1)
    (fun n => (hp n).2.1.isPreconnected) (hp 0).2.2.2.2 (hG ▸ hne)
  rw [hG] at hk
  choose f hf using fun n => exists_isConformalBijection_ball_onto (hp n).1 (hp n).2.1 (hp n).2.2.1
    (hp n).2.2.2.1 (hp n).2.2.2.2
  have hs : V ≠ {0} := fun hs => not_isOpen_singleton (0 : ℂ) (hs ▸ hVo)
  obtain ⟨g, hg, -⟩ := exists_isConformalBijection_of_kernelConvergesTo (fun n => (hf n).1) (fun n => (hf n).2.1)
    (fun n => (hf n).2.2) hk hs
  exact isSimplyConnected_of_isConformalBijection isOpen_ball hg (isSimplyConnected_ball 0 one_pos)

/-- Inclusion of a fixed open set in the moved component. -/
theorem meas_open_sub {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {p | O ⊆ ctr p} := by
  have e : {p | O ⊆ ctr p} = ⋂ k : ℕ, ⋂ _ : closedBall (ratDiscCenter k) (ratDiscRadius k) ⊆ O,
      {p | closedBall (ratDiscCenter k) (ratDiscRadius k) ⊆ ctr p} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h k hk => hk.trans h, fun h x hx => ?_⟩
    obtain ⟨k, hk, hkO⟩ := exists_ratDisc hO hx
    exact h k hkO (ball_subset_closedBall hk)
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => meas_ctr _ _

theorem meas_disky : MeasurableSet {p : Window × ℂ | Disky p.1 p.2} := by
  have e : {p : Window × ℂ | Disky p.1 p.2} = {p | p.2 ∈ points p.1} ∩
      ((⋂ n : ℕ, {p | closedBall 0 (n : ℝ) ⊆ ctr p})ᶜ ∩ ⋂ n : ℕ, ⋂ S ∈ (Finset.range n).powerset,
        ⋂ _ : (0 : ℂ) ∈ ratDiscUnion S, ({p | ratDiscIndices (ctr p) n = S}ᶜ ∪ {p | ratApprox S 0 ⊆ ctr p})) := by
    ext p
    by_cases h : p.2 ∈ points p.1
    · obtain ⟨h1, h2, h3, h4⟩ := ctr_props h
      have h5 : ctr p = univ ↔ ∀ n : ℕ, closedBall 0 (n : ℝ) ⊆ ctr p :=
        ⟨fun h' n => h' ▸ subset_univ _, fun h' => eq_univ_of_forall fun w => by
          obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
          exact h' n (mem_closedBall_zero_iff.2 hn)⟩
      simp only [Disky, h, true_and, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter, mem_union]
      rw [← h3, ne_eq, ← h4, and_comm, ← h5]
      refine and_congr_right fun h6 => ?_
      rw [sc_iff (isOpen_ctr p) h1 h2 h6]
      refine ⟨fun h' n S _ hS => ?_, fun h' n hn => ?_⟩
      · by_cases hi : ratDiscIndices (ctr p) n = S
        · exact Or.inr (hi ▸ h' n (hi ▸ hS))
        · exact Or.inl hi
      · refine (h' n _ (Finset.mem_powerset.2 fun k hk => Finset.mem_range.2 (mem_ratDiscIndices.1 hk).1) hn).resolve_left ?_
        exact not_not_intro rfl
    · simp only [Disky, h, false_and, mem_ofPred_eq, mem_inter_iff]
  rw [e]
  refine meas_mem.inter ((MeasurableSet.iInter fun n => meas_ctr _ _).compl.inter (MeasurableSet.iInter fun n =>
    Finset.measurableSet_biInter _ fun S _ => MeasurableSet.iInter fun hS => ?_))
  exact (measurableSet_ratDiscIndices_eq meas_ctr n S).compl.union (meas_open_sub (ratApprox_props hS).1)

end MoT.S05M2
