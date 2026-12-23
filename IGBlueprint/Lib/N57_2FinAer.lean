import IGBlueprint.Lib.N57_2FinOcc
import IGBlueprint.Lib.N57_2FinPrj
import IGBlueprint.Lib.N49_2FinMkrMkv
import IGBlueprint.Lib.N49_2FinAsm
import IGBlueprint.Lib.N49_2FinTim
import IGBlueprint.Lib.N49_2FinMkrRml

/-!
# Node 57.2: the banks of the rooted path exist almost surely

`cuts_ae`: the radial path of the root word has arbitrarily early separating times (from 57.1). `stp_ae`: after the times `tl` it is the plain path
of the field `gN`, whose banks exist by 50.2. `geo_ae`: so the lift of the rooted path has banks with all clauses of `properShape`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N49_2Fin (RR JR FineR fineRStep word_ok cr tl ix lvl ul gq markovR timeStep ResR)
open IGBlueprint.Lib.N49_1Fin (RT fineStep)
open IGBlueprint.Lib.N36_2Fin (J)
open IGBlueprint.Lib.N57_1Fin (Cut cut_iff Early)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {K : ℝ} {s : Side} {u v : ℂ}

/-- **An early cut of the image of the path is a separating time.** -/
theorem rcut_of {r : Radial} (h : Whole r) {F : SphereMap} (hF : Continuous F) (hi : Function.Injective F) (he : Early (r.path.map F)) :
    ∀ ε > 0, ∃ t < ε, Rcut r t := by
  intro ε hε
  have hc : ContinuousOn (fun u => F (pathF r u)) (Icc 0 1) := hF.comp_continuousOn h.cont_path
  have e : r.path.map F = Curve.ofFun fun u => F (pathF r u) := by rw [path_def]; exact N62_7Fin.map_ofFun h.cont_path hc
  rw [e] at he
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hc
  let q : ℝ≥0 → ℝ := fun t => t / (1 + t)
  have hq : ∀ t, q t ∈ Ico (0:ℝ) 1 := fun t => ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hq' : ∀ t, q t ∈ Icc (0:ℝ) 1 := fun t => ⟨(hq t).1, (hq t).2.le⟩
  have hqm : StrictMono q := fun s t hst => by
    have : (s:ℝ) < t := hst
    show (s:ℝ) / (1 + s) < t / (1 + t)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hql : ∀ t, pathF r (q t) = pt (r.tip t) := fun t => by
    unfold pathF
    rw [ite_eq_left (hq t).2, show q t / (1 - q t) = t by show (t:ℝ) / (1+t) / (1 - t/(1+t)) = t; field_simp; ring, Real.toNNReal_coe]
  have hqs : ∀ x ∈ Ico (0:ℝ) 1, ∃ t, q t = x := fun x hx => by
    have h1 : 0 < 1 - x := by linarith [hx.2]
    refine ⟨⟨x / (1 - x), div_nonneg hx.1 h1.le⟩, ?_⟩
    show x / (1 - x) / (1 + x / (1 - x)) = x
    field_simp; ring
  have hsm : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => by
    have ha1 : a < 1 := hab.trans_le hb
    obtain ⟨m, hm1, hm2⟩ := exists_between hab
    obtain ⟨t, rfl⟩ := hqs a ⟨ha, ha1⟩
    obtain ⟨u, rfl⟩ := hqs m ⟨ha.trans hm1.le, hm2.trans_le hb⟩
    obtain ⟨x, hx, hne⟩ := h.moves (hqm.lt_iff_lt.1 hm1)
    refine ⟨q x, ⟨hqm.monotone hx.1, (hqm.monotone hx.2).trans hm2.le⟩, fun e => hne ?_⟩
    rw [hql, hql] at e
    exact OnePoint.coe_injective (hi e)
  have h0 : 0 < φ (q ε) := by
    rw [← hφ.zero]
    refine hsm ⟨le_rfl, zero_le_one⟩ (hq' ε) ?_
    have := hqm hε
    rwa [show q 0 = 0 by simp [q]] at this
  obtain ⟨c, hcI, hc1⟩ := he _ h0
  rw [cut_iff] at hc1
  obtain ⟨y, hy, rfl⟩ := hφ.surj ⟨hcI.1.le, hc1.1.2.le⟩
  have hy1 : y < 1 := hy.2.lt_of_ne fun e => by rw [e, hφ.one] at hc1; exact lt_irrefl _ hc1.1.2
  obtain ⟨t, rfl⟩ := hqs y ⟨hy.1, hy1⟩
  refine ⟨t, hqm.lt_iff_lt.1 ((hsm.lt_iff_lt (hq' t) (hq' ε)).1 hcI.2), ?_, fun s hs u hu e2 => ?_⟩
  · rw [← hqm.lt_iff_lt, ← hsm.lt_iff_lt (hq' 0) (hq' t)]
    have : φ (q 0) = 0 := by rw [show q 0 = 0 by simp [q]]; exact hφ.zero
    rw [this]; exact hcI.1
  · have h2 := hc1.2 (φ (q s)) ⟨(hφ.maps (hq' s)).1, hφ.mono (hq' s) (hq' t) (hqm.monotone hs)⟩ (φ (q u))
      ⟨hφ.mono (hq' t) (hq' u) (hqm.monotone hu), (hφ.maps (hq' u)).2⟩ (by rw [hφ.run _ (hq' s), hφ.run _ (hq' u)]; rw [hql, hql, e2])
    exact ⟨hqm.injective (hsm.injOn (hq' s) (hq' t) h2.1), hqm.injective (hsm.injOn (hq' u) (hq' t) h2.2)⟩

/-- **The rooted path has early separating times.** -/
theorem cuts_ae (h35 : Open35_3) (hK : narrow K) (s : Side) (hv : v ∈ H) : ∀ᵐ g ∂JR K s, ∀ ε > 0, ∃ t < ε, Rcut (RR K s v g) t := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw := (word_ok (s := s) hK).1
  have hvh : pt v ∈ half := ⟨v, hv, rfl⟩
  obtain ⟨g1, g2, -, g4⟩ := h35 K (s.rootWord K) hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id
  have hp0 : pt v ≠ pole := OnePoint.coe_ne_infty v
  have h1 := N57_1Fin.of_graph hK0 hw.1.1 g1 (N57_1Fin.chordStep K s hK)
  have h2 := N57_1Fin.of_graph hK0 hw.1.1 g1 (N57_1Fin.screen_ae hK s)
  have h4 := g4 pole N17_2Chart.pole_mem (pt v) (subset_closure hvh) hp0
  have hv0 : pt v ≠ pt 0 := half_ne hvh
  filter_upwards [h1, h2, good_ae h35 hK s hv, h4] with g a1 a2 a3 a4
  have e1 : targetBranch K (s.rootWord K) pole g = graphPath K (s.rootWord K) g := by
    unfold targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from (OnePoint.coe_ne_infty (0 : ℂ)).symm), ite_eq_left rfl]
  have e2 : targetBranch K (s.rootWord K) (pt v) g = (RR K s v g).path.map (diskToHalf v) := by
    unfold targetBranch
    rw [ite_eq_right hv0, ite_eq_right (show pt v ≠ pole from OnePoint.coe_ne_infty v), ite_eq_left hvh]; rfl
  rw [N1_1.map_id, N1_1.map_id, e1, e2] at a4
  exact rcut_of a3.1.whole' (N59_2Fin.continuous_diskToHalf v hv) (N36_2Fin.inj_toHalf hv)
    (N57_1Fin.branchStep _ _ v hv a2.1 a2.2 a1 a3.1.life a3.1.valid a3.1.tends a3.1.cW a4).1

/-! ### The later banks -/

/-- The field after the time `tl n`. -/
def gN (K : ℝ) (s : Side) (v : ℂ) (n : ℕ) (g : HField) : HField := (cr K s v g (tl K s v n g)).field K g

/-- The plain path to `v` has its banks. -/
structure Plain (K : ℝ) (v : ℂ) (g : HField) : Prop where
  fine : N49_1Fin.Fine v (RT K v g)
  whole : Whole (RT K v g)
  gen : AllGen (RT K v g).W
  lift : fullLift K .bare v g = liftC (RT K v g)
  occ : (geometricBanks K .bare v g).occupiedAt v (liftC (RT K v g))

theorem plain_ae (h35 : Open35_3) (h50 : Used50_2) (hK : narrow K) (hv : v ∈ H) : ∀ᵐ g ∂J K, Plain K v g := by
  filter_upwards [fineStep h35 K hK v hv, N49_3Fin.runStep (N51_1Fin.diskLaw h35) K .bare hK (N36_2Fin.bare_branching hK.1) v hv,
    (h50 K v hK hv).1.2.2] with g h1 h2 h3
  have e : fullLift K .bare v g = liftC (RT K v g) := trace_eq h2.whole h2.gen _ h1.start
  exact ⟨h1, h2.whole, h2.gen, e, e ▸ h3.1.2.2.2.2⟩

/-- A null set of the kernel is a null set. -/
theorem const_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {ν : Measure Y}
    (h : Given P F G fun _ => ν) {p : Y → Prop} (hp : ∀ᵐ y ∂ν, p y) : ∀ᵐ ω ∂P, p (G ω) := by
  refine ae_of_ae_map h.2.1 ?_
  refine Measure.AbsolutelyContinuous.ae_le (μ := P.map G) (ν := ν) (Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_) hp
  rw [Measure.map_apply_of_aemeasurable h.2.1 hB]
  have h1 := h.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ, true_and] at h1
  show P {ω | G ω ∈ B} = 0
  rw [h1, h0]; simp

theorem ul_arg (s : Side) (n : ℕ) : 2 * (ul s n).arg = 2 * π - lvl s n := by
  obtain ⟨h1, h2⟩ := N49_2Fin.lvl_mem s n
  unfold fullTurn at h2
  have e : (ul s n).arg = (2 * π - lvl s n) / 2 := by
    unfold ul cis fullTurn
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  rw [e]; ring

/-- **After each time `tl n` with a late index the rooted path is the plain path of the field `gN n`.** -/
theorem stp_ae (h35 : Open35_3) (h50 : Used50_2) (hK : narrow K) (s : Side) (hv : v ∈ H) : ∀ᵐ g ∂JR K s, ∀ᶠ n in atTop,
    Stp (RR K s v g) (tl K s v n g) (RT K (ul s n) (gN K s v n g)) (ul s n) (geometricBanks K .bare (ul s n) (gN K s v n g)) := by
  obtain ⟨ht1, ht2⟩ := timeStep (fineRStep h35) K s hK v hv
  have h1 : ∀ n, ∀ᵐ g ∂(JR K s).restrict {g | (cr K s v g (tl K s v n g)).separated}, Plain K (ul s n) (gN K s v n g) ∧
      ResR (ix s) (RR K s v g) (RT K (cr K s v g (tl K s v n g)).v (gN K s v n g)) (tl K s v n g) := fun n => by
    have hM := markovR h35 K s hK v hv _ (ht1 n)
    filter_upwards [const_ae hM.1 (plain_ae h35 h50 hK (N49_2Fin.ul_mem s n)), hM.2] with g h2 h3
    exact ⟨h2, h3.2⟩
  have h2 : ∀ᵐ g ∂JR K s, ∀ n, (cr K s v g (tl K s v n g)).separated → Plain K (ul s n) (gN K s v n g) ∧
      ResR (ix s) (RR K s v g) (RT K (cr K s v g (tl K s v n g)).v (gN K s v n g)) (tl K s v n g) :=
    ae_all_iff.2 fun n => (ae_restrict_iff'₀ (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1).1 (h1 n)
  filter_upwards [h2, ht2] with g h3 h4'
  obtain ⟨h4, -, -⟩ := h4'
  filter_upwards [h4] with n hn
  have e : (cr K s v g (tl K s v n g)).gap = lvl s n := hn
  have ev : (cr K s v g (tl K s v n g)).v = ul s n := by unfold OneCut.v ul; rw [e]
  obtain ⟨hP, hR⟩ := h3 n (by unfold OneCut.separated; rw [e]; exact N49_2Fin.lvl_mem s n)
  rw [ev] at hR
  exact ⟨⟨_, fun t => (hR t).1⟩, hP.whole, hP.gen, hP.fine.start, N49_2Fin.ul_mem s n, hP.occ⟩

/-- **The banks of the rooted path exist**: all clauses of `properShape`. -/
theorem geo_ae (h35 : Open35_3) (h50 : Used50_2) (hK : narrow K) (s : Side) (hv : v ∈ H) : ∀ᵐ g ∂JR K s,
    fullLift K (s.rootWord K) v g = liftC (RR K s v g) ∧ ∃ Z, Is Z (liftC (RR K s v g)) ∧ properShape K (s.rootWord K) v g Z ∧
      geometricBanks K (s.rootWord K) v g = Z ∧ ∀ Z', properShape K (s.rootWord K) v g Z' → Z' = Z := by
  have hT := (timeStep (fineRStep h35) K s hK v hv).2
  filter_upwards [good_ae h35 hK s hv, cuts_ae h35 hK s hv, stp_ae h35 h50 hK s hv, hT] with g h1' hc hS h2'
  obtain ⟨F, hA⟩ := h1'
  obtain ⟨-, -, hT⟩ := h2'
  have hw := F.whole'
  have hS' : ∀ ε > 0, ∃ T < ε, ∃ r' v' Z', Stp (RR K s v g) T r' v' Z' := fun ε hε => by
    obtain ⟨n, h1, h2⟩ := (hS.and (hT.eventually_lt_const hε)).exists
    exact ⟨_, h2, _, _, _, h1⟩
  obtain ⟨Z, hZ⟩ := band hw hA hc hS'
  have e : fullLift K (s.rootWord K) v g = liftC (RR K s v g) := trace_eq hw hA _ F.start
  have L := lift_ok hw hA _ F.start
  have hO := occ_of hw hA F.start hZ hc hS'
  have hp : properShape K (s.rootWord K) v g Z := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e]; exact L.1
    · rw [e]; exact L.2.1
    · rw [e]; exact L.2.2.1
    · intro Y hY; rw [e]; exact (lift_unique hw hA _ F.start hY).symm
    · rw [e]; exact hO
  have hu : ∀ Z', properShape K (s.rootWord K) v g Z' → Z' = Z := fun Z' h => by
    have h1 := h.2.2.2.2.1
    rw [e] at h1
    exact Is.uniq ⟨h1.1, h1.2.2.1, h1.2.2.2⟩ hZ
  exact ⟨e, Z, hZ, hp, hu _ (Classical.epsilon_spec ⟨Z, hp⟩), hu⟩

end IGBlueprint.Lib.N57_2Fin
