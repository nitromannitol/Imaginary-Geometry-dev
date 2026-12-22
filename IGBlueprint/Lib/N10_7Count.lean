import IGBlueprint.Lib.N10_7Defs
import IGBlueprint.Lib.N7_3

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 10.7: the input law is a probability measure, the first walk has
boundedly many steps, and the second walk has boundedly many steps once the
exposed boundary data has boundedly many jumps. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass

/-- The wall of an input, read in the side disk, is valid. -/
theorem input_wall_valid {k : ℝ} {s : Side} {e : End} {u : Wall} {r : SideRun} {d : ℝ}
    (h : Input107 k s e u r d) : (r.u.inSide r.disk).valid :=
  IGBlueprint.Lib.N7_3.valid_inSide_of_middle h.2.2.1 h.2.2.2.2.2.2.1

theorem input_law_isProbability {k : ℝ} (hk : ordinary k) {s : Side} {e : End} {u : Wall}
    {r : SideRun} {d : ℝ} (h : Input107 k s e u r d) : IsProbabilityMeasure r.law :=
  (IGBlueprint.Lib.N7_3.n7_3_strict r.k r.s _ (h.1.symm ▸ hk) (input_wall_valid h)).2.1

/-- A reduced wall has at most as many jumps as there are points off which a
function that agrees with it almost everywhere is locally constant. -/
theorem steps_length_le_of_ae {u : Wall} (hu : u.valid) (hd : ∀ i, u.diff i ≠ 0)
    {f : ℝ → ℝ} (hf : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u.val r = f r)
    (F : Finset ℝ) (hF : ∀ r > 0, r ∉ F → ∀ᶠ a in 𝓝 r, f a = f r) :
    u.steps.length ≤ F.card := by
  have hmem : ∀ i, u.pos i ∈ F := by
    intro i
    by_contra hi
    have hp : 0 < u.pos i := hu.2 i
    have hother : ∀ᶠ a in 𝓝 (u.pos i), ∀ j, j ≠ i → (u.pos j ≤ a ↔ u.pos j ≤ u.pos i) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => (h hj).elim
      rcases lt_or_gt_of_ne (hu.1.injective.ne hj) with hlt | hgt
      · filter_upwards [eventually_gt_nhds hlt] with a ha _
        exact iff_of_true ha.le hlt.le
      · filter_upwards [eventually_lt_nhds hgt] with a ha _
        exact iff_of_false (not_le.2 ha) (not_le.2 hgt)
    obtain ⟨x, y, hxy, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (((hF _ hp hi).and hother).and (eventually_gt_nhds hp))
    have hpick : ∀ a b : ℝ, x ≤ a → a < b → b ≤ y → 0 ≤ a →
        ∃ r ∈ Ioo a b, u.val r = f r := by
      intro a b _ hab _ ha
      by_contra hc
      push Not at hc
      have h0 : volume.restrict (Ioi (0 : ℝ)) (Ioo a b) = 0 :=
        measure_mono_null (fun r hr => hc r hr) (ae_iff.1 hf)
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (show Ioo a b ⊆ Ioi (0 : ℝ) from fun r hr => ha.trans_lt hr.1),
        Real.volume_Ioo,
        ENNReal.ofReal_eq_zero] at h0
      linarith
    have hx0 : max x 0 < u.pos i := max_lt hxy.1 hp
    obtain ⟨a, ha, haf⟩ := hpick (max x 0) (u.pos i) (le_max_left _ _) hx0 hxy.2.le
      (le_max_right _ _)
    obtain ⟨b, hb, hbf⟩ := hpick (u.pos i) y hxy.1.le hxy.2 le_rfl hp.le
    have haI : a ∈ Ioo x y := ⟨(le_max_left _ _).trans_lt ha.1, ha.2.trans hxy.2⟩
    have hbI : b ∈ Ioo x y := ⟨hxy.1.trans hb.1, hb.2⟩
    have hval : u.val b - u.val a = u.diff i := by
      have hsum : ∑ j, ((if u.pos j ≤ b then u.diff j else 0) -
          (if u.pos j ≤ a then u.diff j else 0)) = u.diff i := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos hb.1.le, if_neg (not_le.2 ha.2), sub_zero]
        · intro j _ hj
          have h1 := (hsub haI).1.2 j hj
          have h2 := (hsub hbI).1.2 j hj
          by_cases h : u.pos j ≤ a
          · rw [if_pos ((h2.trans h1.symm).2 h), if_pos h, sub_self]
          · rw [if_neg (fun h' => h ((h2.trans h1.symm).1 h')), if_neg h, sub_self]
        · exact fun h => (h (Finset.mem_univ i)).elim
      rw [Finset.sum_sub_distrib] at hsum
      unfold Wall.val
      linarith
    rw [haf, hbf, (hsub haI).1.1, (hsub hbI).1.1, sub_self] at hval
    exact hd i hval.symm
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) (t := F) u.pos
    (fun i _ => hmem i) hu.1.injective.injOn
  simpa using hcard

/-- A walk whose launches are fresh stops after at most one more step than its
wall has jumps. -/
theorem walk_length_le {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hfresh : Pass.fresh P k prior F) (hvalid : ∀ᵐ ω ∂P, (F ω).data.valid) :
    ∀ᵐ ω ∂P, (F ω).length ≤ (F ω).data.steps.length + 1 := by
  have hend : AEMeasurable (fun ω => (F ω).endHistory) P :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh.2.1
  have hdone : ∀ n, AEMeasurable (fun ω => ((F ω).cursor n).done) P := fun n => by
    have hm : Measurable fun e : ℕ → Curve × Word × Bool × (Sph → Sph) => (e n).2.2.1 := by
      fun_prop
    exact hm.comp_aemeasurable hend
  have hmain : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (∀ j ≤ n, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j)) ∧
      (((F ω).cursor n).done = false →
        sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hvalid] with ω hv
      have h0 : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
        simp [Pass.cursor, hFk ω, hFs ω]
      refine ⟨fun j hj => ?_, fun _ => ?_⟩
      · rw [Nat.eq_zero_of_le_zero hj, h0]
        exact cursorGeom_beginPass hk s hv (F ω).field
      · rw [Nat.add_zero, h0]
        exact sepSiteCount_passWord_le k s (F ω).data
    | succ n ih =>
      have hstep := ae_step_geom_and_count (P := P) (X := X) (prior := prior) hk s F hFk hFs n
        (hfresh.1 n) (ih.mono fun _ hh => hh.1 n le_rfl) (ih.mono fun _ hh => hh.2) (hdone n)
      filter_upwards [ih, hstep] with ω hh hs
      refine ⟨fun j hj => ?_, hs.2.1⟩
      rcases Nat.le_succ_iff.1 hj with hle | rfl
      · exact hh.1 j hle
      · exact hs.1
  filter_upwards [ae_all_iff.2 hmain] with ω hh
  refine Nat.sInf_le (s := {n | ((F ω).cursor n).done = true}) ?_
  by_contra hd
  have := (hh ((F ω).data.steps.length + 1)).2 (Bool.eq_false_iff.2 hd)
  omega

/-- The first walk from a valid wall. -/
theorem upPass_length_le {k : ℝ} (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) :
    ∀ᵐ h ∂(passWord k s v).field k, (upPass k s v h).length ≤ v.steps.length + 1 := by
  obtain ⟨_, hP, _, hfresh, _⟩ := IGBlueprint.Lib.N7_3.n7_3_strict k s v hk hv
  have := hP
  exact walk_length_le hk s (upPass k s v) (fun _ => rfl) (fun _ => rfl) hfresh
    (Eventually.of_forall fun _ => hv)

/-- The second walk, in terms of the number of jumps of the remaining wall. -/
theorem downPass_length_le {k : ℝ} (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) :
    ∀ᵐ h ∂(passWord k s v).field k,
      (upPass k s v h).down.length ≤ (upPass k s v h).remaining.steps.length + 1 := by
  obtain ⟨_, hP, hgood, _, hfresh, _⟩ := IGBlueprint.Lib.N7_3.n7_3_strict k s v hk hv
  have := hP
  have hvalid : ∀ᵐ h ∂(passWord k s v).field k, (upPass k s v h).down.data.valid :=
    hgood.mono fun h hh => N7_2Algebra.Wall.valid_flip hh.1.2.2.2.2.2.2.1.1
  refine (walk_length_le hk s.opp (fun h => (upPass k s v h).down) (fun _ => rfl)
    (fun _ => rfl) hfresh hvalid).mono fun h hh => ?_
  have hlen : (upPass k s v h).down.data.steps.length =
      (upPass k s v h).remaining.steps.length := by
    simp [Pass.down, Wall.flip, Wall.change, Wall.reverse]
  omega

/-- The second walk, given a bound on where the exposed boundary data can jump. -/
theorem downPass_length_le_of_exposed {k : ℝ} (hk : ordinary k) (s : Side) {v : Wall}
    (hv : v.valid) (N : ℕ)
    (hF : ∀ᵐ h ∂(passWord k s v).field k, ∃ F : Finset ℝ, F.card ≤ N ∧
      ∀ r > 0, r ∉ F → ∀ᶠ a in 𝓝 r,
        (upPass k s v h).exposed a = (upPass k s v h).exposed r) :
    ∀ᵐ h ∂(passWord k s v).field k, (upPass k s v h).down.length ≤ N + 1 := by
  obtain ⟨_, _, hgood, _⟩ := IGBlueprint.Lib.N7_3.n7_3_strict k s v hk hv
  filter_upwards [hgood, downPass_length_le hk s hv, hF] with h hg hl hF
  obtain ⟨F, hcard, hconst⟩ := hF
  have hdesc := hg.1.2.2.2.2.2.2.1
  have := steps_length_le_of_ae hdesc.1 hdesc.2.1 hdesc.2.2 F hconst
  omega

/-- On the first walk every used step has index at most the number of jumps. -/
theorem input_up_index {k : ℝ} (hk : ordinary k) {s : Side} {e : End} {u : Wall}
    {r : SideRun} {d : ℝ} (h : Input107 k s e u r d) :
    ∀ᵐ x ∂r.law, ∀ n : ℕ, r.used x (false, n) → n < u.steps.length + 1 := by
  have hlen : (r.u.inSide r.disk).steps.length = u.steps.length := by
    have h1 := congrArg List.length h.2.2.2.2.1
    simpa [Wall.inSide] using h1
  refine (upPass_length_le (h.1.symm ▸ hk : ordinary r.k) r.s (input_wall_valid h)).mono
    fun x hx n hn => ?_
  have h2 : n < (upPass r.k r.s (r.u.inSide r.disk) x).length := hn
  omega

end IGBlueprint.Lib.N10_7
