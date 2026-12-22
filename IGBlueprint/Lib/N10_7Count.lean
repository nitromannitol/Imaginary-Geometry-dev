import IGBlueprint.Lib.N10_7Defs
import IGBlueprint.Lib.N7_3

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 10.7: the input law is a probability measure, the first walk has
boundedly many steps, and a jump count for reduced walls. -/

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

/-- A walk from a valid wall stops after at most one more step than the wall has jumps. -/
theorem upPass_length_le {k : ℝ} (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) :
    ∀ᵐ h ∂(passWord k s v).field k, (upPass k s v h).length ≤ v.steps.length + 1 := by
  obtain ⟨_, hP, _, hfresh, _⟩ := IGBlueprint.Lib.N7_3.n7_3_strict k s v hk hv
  haveI := hP
  set P := (passWord k s v).field k with hPdef
  have hmain : ∀ n : ℕ, ∀ᵐ h ∂P,
      (∀ j ≤ n, CursorGeom k s v h ((upPass k s v h).cursor j)) ∧
      (((upPass k s v h).cursor n).done = false →
        sepSiteCount s ((upPass k s v h).cursor n).w + n ≤ v.steps.length) ∧
      (∀ j < n, ((upPass k s v h).cursor j).done = false → ((upPass k s v h).cursor j).w.ready →
        let a := sampleStage (k, ((upPass k s v h).cursor j).w, ((upPass k s v h).cursor j).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧
          (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
            MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
            (∀ z ∈ QuantumZipper.H,
              a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
            a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
            a.zipChart a.life.toNNReal pole = pole) ∧
          a.toDrive.frozen ((upPass k s v h).cursor j).w) := by
    intro n
    induction n with
    | zero =>
      refine Eventually.of_forall fun h => ⟨fun j hj => ?_, fun _ => ?_,
        fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
      · rw [Nat.eq_zero_of_le_zero hj]
        exact cursorGeom_beginPass hk s hv h
      · rw [Nat.add_zero]
        exact sepSiteCount_passWord_le k s v
    | succ n ih =>
      have hcode : ∀ᵐ h ∂P,
          ((stepCode k s)^[n] ((idCode, passWord k s v, false, .const (pt 0)), h)).1.2.2.1 =
            ((upPass k s v h).cursor n).done := by
        filter_upwards [ih] with h hh
        have hcm := stepCode_matches_cursor hk (p := upPass k s v h) rfl n hh.1 hh.2.2
        exact hcm.2.2.1
      have hmeas : Measurable fun h : HField =>
          ((stepCode k s)^[n] ((idCode, passWord k s v, false, .const (pt 0)), h)).1.2.2.1 := by
        have h0 : Measurable fun h : HField =>
            (((idCode, passWord k s v, false, Curve.const (pt 0)), h) :
              CodedCursor × HField) := measurable_const.prodMk measurable_id
        have h1 := ((measurable_stepCode k s).iterate n).comp h0
        exact (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp measurable_fst))).comp h1
      have hstep := ae_step_geom_and_count (P := P) (X := Unit) (prior := fun _ => ()) hk s
        (upPass k s v) (fun _ => rfl) (fun _ => rfl) n (hfresh.1 n)
        (ih.mono fun _ hh => hh.1 n le_rfl) (ih.mono fun _ hh => hh.2.1)
        (hmeas.aemeasurable.congr hcode)
      filter_upwards [ih, hstep] with h hh hs
      refine ⟨fun j hj => ?_, hs.2.1, fun j hj => ?_⟩
      · rcases Nat.le_succ_iff.1 hj with hle | rfl
        · exact hh.1 j hle
        · exact hs.1
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact hh.2.2 j hlt
        · intro hd hr
          have h' := hs.2.2 hd hr
          exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.2.2.2⟩
  filter_upwards [hmain (v.steps.length + 1)] with h hh
  refine Nat.sInf_le (s := {n | ((upPass k s v h).cursor n).done = true}) ?_
  by_contra hd
  have := hh.2.1 (Bool.eq_false_iff.2 hd)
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

end IGBlueprint.Lib.N10_7
