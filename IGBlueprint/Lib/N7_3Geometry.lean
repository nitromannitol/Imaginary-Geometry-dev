import IGBlueprint.Lib.N7_3GeomConnect
import IGBlueprint.Lib.N7_3GeomTermConnect
import IGBlueprint.Lib.N7_3GeomTermPiece
import IGBlueprint.Lib.N42_1UpdateExact

/-!
# Node 7.3, Module 3: Pass geometry, exposed boundary wall, and retained-pocket affine factorization

Deterministic geometry of a completed pass `p = ⟨k, s, u, h⟩`:
1. `exists_wall_of_piecewise_const`: any piecewise-constant function `f : ℝ → ℝ` on `(0, ∞)` with
   finitely many breakpoints is equal a.e. on `Ioi 0` to `v.val` for a valid `v : Wall` with
   all jumps nonzero (`∀ i, v.diff i ≠ 0`), inheriting `≤ 0` and `= 0` bounds everywhere on `[0, ∞)`.
2. `no_real_interval_of_generated`: a generated SLE stage trace `a.track t` contains no nondegenerate
   open real interval (since a real interval has zero half-plane capacity while `t ↦ hcap(a.hull t) = 2t`
   is strictly increasing).
3. `CursorGeom k s u h c`: inductive geometric invariant tracking the concatenated curve `c.past`,
   conformal slit map `c.chart` (with unique origin preimage `y_* ∈ s.opp.ray ∪ {0}`), calibrated
   argument lift `α_c`, field representation `c.h = coordField hWin (localCoord c.chart) α_c (chi k) h`,
   and boundary-height matching against `passWord k s u` on `s.physicalRay`, `s.opp.physicalRay`, and
   the `s.opp`-side of `c.past`.
4. `cursorGeom_beginPass`, `cursorGeom_connect`, `cursorGeom_activeStep`: preservation at every step.
5. `pass_good_of_done`: from `CursorGeom` at termination `c_N.done = true`, deduces:
   - `p.good` (all 8 conjuncts, including `p.describes p.remaining` and `∀ x ≥ 0, p.remaining.val x ≤ 0`);
   - if `∀ x ≥ 0, u.val x ≥ 0`, then `∀ x ≥ 0, p.remaining.val x = 0`;
   - exact real affine factorization of `p.retained.chart` in terms of `c_{N-1}.chart` (final connect)
     or `c_{N-1}.chart ∘ q_N.chart` (final active), identifying `p.noise = p.retained.inPocket k p.field`
     as a real affine pullback `pullAdd hWin (fun z => λ * z + y₀) 0` whose mean equals
     `(passWord k s p.remaining).mean k` on `H`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Geometry

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H

/-- One more step of the cursor (`Function.iterate` unfolds on the other side). -/
theorem cursor_succ (p : Pass) (n : ℕ) : p.cursor (n + 1) = (p.cursor n).step p.k p.side :=
  Function.iterate_succ_apply' _ _ _

/-- The chart along the ray of `s` is continuous in the unsigned coordinate. -/
theorem chart_sign_continuous {f : SphereMap} (hf : ContinuousOn f (closure half)) (s : Side) :
    Continuous (fun a : ℝ => f (realPt (s.sign * a))) :=
  hf.comp_continuous (f := fun a : ℝ => realPt (s.sign * a))
    (N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id))
    fun _ => N4_5J.realPt_mem_closure _

theorem re_chart_sign_continuousAt {f : SphereMap} (hf : ContinuousOn f (closure half)) (s : Side)
    {x : ℝ} (hne : f (realPt (s.sign * x)) ≠ pole) :
    ContinuousAt (fun a : ℝ => (value (f (realPt (s.sign * a)))).re) x := by
  have h1 : ContinuousAt (fun a : ℝ => value (f (realPt (s.sign * a)))) x :=
    ContinuousAt.comp (f := fun a : ℝ => f (realPt (s.sign * a))) (N4_5.continuousAt_value hne)
      (chart_sign_continuous hf s).continuousAt
  exact ContinuousAt.comp (f := fun a : ℝ => value (f (realPt (s.sign * a))))
    Complex.continuous_re.continuousAt h1

/-- A chart code that agrees with a chart on the closed half-plane reads as the recorded chart. -/
theorem eval_eq_record {F : C(N42_1ChartRead.K, Sph)} {f : SphereMap}
    (h : ∀ z : N42_1ChartRead.K, F z = f z) :
    N42_1ChartRead.eval F = fun z => if z ∈ closure half then f z else pole := by
  funext z
  unfold N42_1ChartRead.eval
  by_cases hz : z ∈ closure half
  · rw [dif_pos hz, if_pos hz]; exact h ⟨z, hz⟩
  · rw [dif_neg hz, if_neg hz]

/-! ### 8. Borel measurable coding of `Cursor.step`, `Pass.remaining`, and initial observation -/

/-- Measurability of the initial pass observation `(x, history 0, passWord k s (u_of x))`. -/
theorem measurable_init_obs {X : Type} [MeasurableSpace X] {k : ℝ} (hk : ordinary k) (s : Side)
    {u_of : X → Wall} (hu_m : Measurable u_of) :
    Measurable fun x : X =>
      (x, (fun _ : ℕ => (Curve.const (pt 0), passWord k s (u_of x), false,
        fun z : Sph => if z ∈ closure half then z else pole)), passWord k s (u_of x)) := by
  have hpw : Measurable fun x : X => passWord k s (u_of x) := (measurable_passWord k s).comp hu_m
  refine measurable_id.prodMk ((measurable_pi_iff.2 fun _ => ?_).prodMk hpw)
  exact measurable_const.prodMk (hpw.prodMk (measurable_const.prodMk measurable_const))

/-- A positive rational enumeration `ℕ → ℝ` (surjective onto `{q : ℚ | 0 < q}`). -/
def posRat (n : ℕ) : ℝ := (((Nat.unpair n).1 : ℝ) + 1) / (((Nat.unpair n).2 : ℝ) + 1)

theorem posRat_pos (n : ℕ) : 0 < posRat n := div_pos (by positivity) (by positivity)

/-- Borel measurable decoder `decodeWall : (ℕ → ℝ) → Wall` recovering any valid nonzero-jump wall
`w` from its values `(w.val (posRat n))_{n ∈ ℕ}` (via `AeFactor.exists_factor`). -/
theorem exists_decodeWall :
    ∃ g : (ℕ → ℝ) → Wall, Measurable g ∧
      ∀ w : Wall, w.valid → (∀ i : w.Idx, w.diff i ≠ 0) →
        g (fun n => w.val (posRat n)) = w := by
  let E : Set Wall := {w | w.valid ∧ ∀ i : w.Idx, w.diff i ≠ 0}
  have hEm : MeasurableSet E := N7_3Base.measurableSet_wall_valid_nonzero
  let rdw : Wall → (ℕ → ℝ) := fun w n => w.val (posRat n)
  have hrdw : Measurable rdw := measurable_pi_iff.2 fun n =>
    (N7_3Base.measurable_wall_val_joint).comp (measurable_id.prodMk measurable_const)
  have hinj : ∀ w₁ ∈ E, ∀ w₂ ∈ E, rdw w₁ = rdw w₂ → w₁ = w₂ := by
    intro w₁ h1 w₂ h2 heq
    -- Equal on all positive rationals + right-continuity → equal everywhere on `[0, ∞)`!
    have hval_eq : ∀ x : ℝ, 0 ≤ x → w₁.val x = w₂.val x := fun x hx => by
      let S_bad : Set ℝ := Set.range w₁.pos ∪ Set.range w₂.pos
      have hfin : (S_bad ∩ Ioi x).Finite := ((Set.finite_range _).union (Set.finite_range _)).subset inter_subset_left
      let x₁ : ℝ := if h : (S_bad ∩ Ioi x).Nonempty then sInf (S_bad ∩ Ioi x) else x + 1
      have hx₁_gt : x < x₁ := by
        dsimp only [x₁]; split_ifs with hne; exact (hfin.isClosed.csInf_mem hne hfin.bddBelow).2; linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx₁_gt
      have hqpos : (0 : ℚ) < q := by
        have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hx hq1
        exact_mod_cast this
      -- Express positive rational `q = (a + 1) / (b + 1)` as `posRat n`!
      let a : ℕ := q.num.toNat - 1
      let b : ℕ := q.den - 1
      let n := Nat.pair a b
      have hqn : posRat n = (q : ℝ) := by
        have hnum : 0 < q.num := Rat.num_pos.2 hqpos
        have hden : 0 < q.den := q.pos
        simp only [posRat, n, Nat.unpair_pair, a, b]
        have ha : ((q.num.toNat - 1 : ℕ) : ℝ) + 1 = (q.num : ℝ) := by
          have : q.num.toNat ≥ 1 := by omega
          have h3 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
          rw [Nat.cast_sub this, Nat.cast_one, sub_add_cancel, h3]
        have hb : ((q.den - 1 : ℕ) : ℝ) + 1 = (q.den : ℝ) := by
          rw [Nat.cast_sub hden, Nat.cast_one, sub_add_cancel]
        rw [ha, hb, Rat.cast_def]
      have hconst : ∀ w : Wall, Set.range w.pos ⊆ S_bad → w.val (q : ℝ) = w.val x := fun w hwS => by
        unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : w.pos i ≤ (q : ℝ) ↔ w.pos i ≤ x := by
          refine ⟨fun hle => ?_, fun hle => hle.trans hq1.le⟩
          by_contra hgt; push_neg at hgt
          have hmem : w.pos i ∈ S_bad ∩ Ioi x := ⟨hwS ⟨i, rfl⟩, hgt⟩
          dsimp only [x₁] at hq2
          split_ifs at hq2 with hne
          · linarith [csInf_le hfin.bddBelow hmem]
          · exact hne ⟨w.pos i, hmem⟩
        simp [hiff]
      rw [← hconst w₁ subset_union_left, ← hconst w₂ subset_union_right, ← hqn]
      exact congrFun heq n
    -- Equal `val` on `[0, ∞)` + `valid` + nonzero jumps → identical `Wall` (`bottom` and `steps`)!
    have hbot : w₁.bottom = w₂.bottom := by
      have h10 := Wall.val_of_lt_pos (u := w₁) (r := 0) h1.1.2
      have h20 := Wall.val_of_lt_pos (u := w₂) (r := 0) h2.1.2
      rw [← h10, ← h20]; exact hval_eq 0 le_rfl
    have hprior_eq : ∀ x : ℝ, 0 < x → w₁.prior x = w₂.prior x := fun x hx => by
      let S_bad : Set ℝ := Set.range w₁.pos ∪ Set.range w₂.pos
      have hfin : (S_bad ∩ Iio x).Finite := ((Set.finite_range _).union (Set.finite_range _)).subset inter_subset_left
      let y : ℝ := if h : (S_bad ∩ Iio x).Nonempty then (sSup (S_bad ∩ Iio x) + x) / 2 else x / 2
      have hy0 : 0 ≤ y := by
        dsimp only [y]; split_ifs with hne
        · obtain ⟨⟨i, hi⟩ | ⟨i, hi⟩, _⟩ := hfin.isClosed.csSup_mem hne hfin.bddAbove
          · linarith [h1.1.2 i]
          · linarith [h2.1.2 i]
        · linarith
      have hylt : y < x := by
        dsimp only [y]; split_ifs with hne
        · have hlt : sSup (S_bad ∩ Iio x) < x := (hfin.isClosed.csSup_mem hne hfin.bddAbove).2
          linarith
        · linarith
      have hpr : ∀ w : Wall, Set.range w.pos ⊆ S_bad → w.prior x = w.val y := fun w hwS => by
        unfold Wall.prior Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : w.pos i < x ↔ w.pos i ≤ y := by
          refine ⟨fun hlt => ?_, fun hle => hle.trans_lt hylt⟩
          have hm : w.pos i ∈ S_bad ∩ Iio x := ⟨hwS ⟨i, rfl⟩, hlt⟩
          dsimp only [y]; rw [dif_pos ⟨w.pos i, hm⟩]
          linarith [le_csSup hfin.bddAbove hm, (hfin.isClosed.csSup_mem ⟨w.pos i, hm⟩ hfin.bddAbove).2]
        simp [hiff]
      rw [hpr w₁ subset_union_left, hpr w₂ subset_union_right]; exact hval_eq y hy0
    have hjump_iff : ∀ (w : Wall), w ∈ E → ∀ x > 0, x ∈ Set.range w.pos ↔ w.val x ≠ w.prior x := fun w hw x hx => by
      constructor
      · rintro ⟨i, rfl⟩
        have hdiff : w.val (w.pos i) - w.prior (w.pos i) = w.diff i := by
          unfold Wall.val Wall.prior
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have h1 : ∀ j : w.Idx, (if w.pos j ≤ w.pos i then w.diff j else 0) -
              (if w.pos j < w.pos i then w.diff j else 0) = if j = i then w.diff i else 0 := fun j => by
            by_cases hji : j = i
            · subst hji; simp
            · rcases lt_or_gt_of_ne hji with hlt | hgt
              · have := hw.1.1 hlt; simp [this.le, this, hji]
              · have := hw.1.1 hgt; simp [not_le.2 this, not_lt.2 this.le, hji]
          simp [h1]
        intro heq; exact hw.2 i (by linarith)
      · intro hne
        by_contra hnot
        apply hne
        unfold Wall.val Wall.prior; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        have hneq : w.pos j ≠ x := fun h => hnot ⟨j, h⟩
        simp [le_iff_lt_or_eq, hneq]
    have hrange_eq : Set.range w₁.pos = Set.range w₂.pos := by
      ext x; constructor
      · rintro ⟨i, rfl⟩
        exact (hjump_iff w₂ h2 _ (h1.1.2 i)).2 (by rw [← hval_eq _ (h1.1.2 i).le, ← hprior_eq _ (h1.1.2 i)]; exact (hjump_iff w₁ h1 _ (h1.1.2 i)).1 ⟨i, rfl⟩)
      · rintro ⟨i, rfl⟩
        exact (hjump_iff w₁ h1 _ (h2.1.2 i)).2 (by rw [hval_eq _ (h2.1.2 i).le, hprior_eq _ (h2.1.2 i)]; exact (hjump_iff w₂ h2 _ (h2.1.2 i)).1 ⟨i, rfl⟩)
    -- Two strictly increasing lists with identical range and identical jumps at each position are equal!
    have hsteps_eq : w₁.steps = w₂.steps := by
      have hlen : w₁.steps.length = w₂.steps.length := by
        have hc1 := Set.ncard_range_of_injective (h1.1.1.injective)
        have hc2 := Set.ncard_range_of_injective (h2.1.1.injective)
        rw [hrange_eq] at hc1
        simpa [Wall.Idx] using hc1.symm.trans hc2
      have hpos_eq : ∀ (i : ℕ) (hi1 : i < w₁.steps.length) (hi2 : i < w₂.steps.length),
          w₁.pos ⟨i, hi1⟩ = w₂.pos ⟨i, hi2⟩ := by
        -- Strong induction on `i`: both are the `i`-th smallest element of the same finite set!
        intro i
        induction i using Nat.strongRecOn with
        | ind i ih =>
          intro hi1 hi2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨j, hj⟩ : w₁.pos ⟨i, hi1⟩ ∈ Set.range w₂.pos := by
              rw [← hrange_eq]; exact ⟨⟨i, hi1⟩, rfl⟩
            have hjlt : j.1 < i := by
              by_contra hge; push_neg at hge
              have := h2.1.1.monotone (show (⟨i, hi2⟩ : w₂.Idx) ≤ j from hge)
              linarith
            have heq_j := ih j.1 hjlt (hjlt.trans hi1) j.2
            have := h1.1.1 (show (⟨j.1, hjlt.trans hi1⟩ : w₁.Idx) < ⟨i, hi1⟩ from hjlt)
            linarith
          · obtain ⟨j, hj⟩ : w₂.pos ⟨i, hi2⟩ ∈ Set.range w₁.pos := by
              rw [hrange_eq]; exact ⟨⟨i, hi2⟩, rfl⟩
            have hjlt : j.1 < i := by
              by_contra hge; push_neg at hge
              have := h1.1.1.monotone (show (⟨i, hi1⟩ : w₁.Idx) ≤ j from hge)
              linarith
            have heq_j := ih j.1 hjlt j.2 (hjlt.trans hi2)
            have := h2.1.1 (show (⟨j.1, hjlt.trans hi2⟩ : w₂.Idx) < ⟨i, hi2⟩ from hjlt)
            linarith
      refine List.ext_getElem hlen fun i hi1 hi2 => ?_
      have hp := hpos_eq i hi1 hi2
      have hd : w₁.diff ⟨i, hi1⟩ = w₂.diff ⟨i, hi2⟩ := by
        have hd1 : w₁.val (w₁.pos ⟨i, hi1⟩) - w₁.prior (w₁.pos ⟨i, hi1⟩) = w₁.diff ⟨i, hi1⟩ := by
          unfold Wall.val Wall.prior
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have h1' : ∀ j : w₁.Idx, (if w₁.pos j ≤ w₁.pos ⟨i, hi1⟩ then w₁.diff j else 0) -
              (if w₁.pos j < w₁.pos ⟨i, hi1⟩ then w₁.diff j else 0) = if j = ⟨i, hi1⟩ then w₁.diff ⟨i, hi1⟩ else 0 := fun j => by
            by_cases hji : j = ⟨i, hi1⟩
            · subst hji; simp
            · rcases lt_or_gt_of_ne hji with hlt | hgt
              · have := h1.1.1 hlt; simp [this.le, this, hji]
              · have := h1.1.1 hgt; simp [not_le.2 this, not_lt.2 this.le, hji]
          simp [h1']
        have hd2 : w₂.val (w₂.pos ⟨i, hi2⟩) - w₂.prior (w₂.pos ⟨i, hi2⟩) = w₂.diff ⟨i, hi2⟩ := by
          unfold Wall.val Wall.prior
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have h2' : ∀ j : w₂.Idx, (if w₂.pos j ≤ w₂.pos ⟨i, hi2⟩ then w₂.diff j else 0) -
              (if w₂.pos j < w₂.pos ⟨i, hi2⟩ then w₂.diff j else 0) = if j = ⟨i, hi2⟩ then w₂.diff ⟨i, hi2⟩ else 0 := fun j => by
            by_cases hji : j = ⟨i, hi2⟩
            · subst hji; simp
            · rcases lt_or_gt_of_ne hji with hlt | hgt
              · have := h2.1.1 hlt; simp [this.le, this, hji]
              · have := h2.1.1 hgt; simp [not_le.2 this, not_lt.2 this.le, hji]
          simp [h2']
        rw [← hd1, ← hd2, hp, hval_eq _ (h2.1.2 ⟨i, hi2⟩).le, hprior_eq _ (h2.1.2 ⟨i, hi2⟩)]
      exact Prod.ext (by simpa [Wall.pos, List.get_eq_getElem] using hp)
        (by simpa [Wall.diff, List.get_eq_getElem] using hd)
    calc w₁ = ⟨w₁.bottom, w₁.steps⟩ := rfl
      _ = ⟨w₂.bottom, w₂.steps⟩ := by rw [hbot, hsteps_eq]
      _ = w₂ := rfl
  -- Factor through the standard Borel space of codes `(bottom, length, padded steps)`.
  haveI : StandardBorelSpace (ℕ → ℝ) := StandardBorelSpace.pi_countable
  haveI : StandardBorelSpace (ℕ → ℝ × ℝ) := StandardBorelSpace.pi_countable
  let enc : Wall → ℝ × (ℕ × (ℕ → ℝ × ℝ)) := fun w => (w.bottom, N42_1ListCode.code ((0 : ℝ), (0 : ℝ)) w.steps)
  let dec : ℝ × (ℕ × (ℕ → ℝ × ℝ)) → Wall := fun p => ⟨p.1, N42_1ListCode.decode p.2⟩
  have hobs : Measurable (fun w : Wall => (w.bottom, w.steps)) := comap_measurable _
  have henc : Measurable enc :=
    (measurable_fst.comp hobs).prodMk
      ((N42_1ListCode.measurable_code ((0 : ℝ), (0 : ℝ))).comp (measurable_snd.comp hobs))
  have hdec : Measurable dec :=
    measurable_comap_iff.2 (measurable_fst.prodMk (N42_1ListCode.measurable_decode.comp measurable_snd))
  have hde : ∀ w : Wall, dec (enc w) = w := fun w => by
    show (⟨w.bottom, N42_1ListCode.decode (N42_1ListCode.code ((0 : ℝ), (0 : ℝ)) w.steps)⟩ : Wall) = w
    rw [N42_1ListCode.decode_code]
  let E' : Set (ℝ × (ℕ × (ℕ → ℝ × ℝ))) := {p | dec p ∈ E ∧ enc (dec p) = p}
  have hE'm : MeasurableSet E' :=
    (hdec hEm).inter (measurableSet_eq_fun (henc.comp hdec) measurable_id)
  let ψ : (ℕ → ℝ) → ℝ × (ℕ × (ℕ → ℝ × ℝ)) := fun f =>
    Classical.epsilon fun p => p ∈ E' ∧ rdw (dec p) = f
  obtain ⟨g, hgm, hg⟩ := AeFactor.exists_factor («π» := fun p => rdw (dec p)) (φ := fun p => p) (ψ := ψ)
    (hrdw.comp hdec) measurable_id hE'm fun p hp => by
      have hsp := Classical.epsilon_spec
        (p := fun q : ℝ × (ℕ × (ℕ → ℝ × ℝ)) => q ∈ E' ∧ rdw (dec q) = rdw (dec p)) ⟨p, hp, rfl⟩
      have h1 := hinj _ hsp.1.1 _ hp.1 hsp.2
      exact (hsp.1.2.symm.trans ((congrArg enc h1).trans hp.2)).symm
  refine ⟨fun f => dec (g f), hdec.comp hgm, fun w hv hnz => ?_⟩
  have hw : enc w ∈ E' := ⟨by
    show dec (enc w) ∈ E
    rw [hde]; exact ⟨hv, hnz⟩, congrArg enc (hde w)⟩
  have h1 : enc w = g (rdw (dec (enc w))) := hg (enc w) hw
  rw [hde] at h1
  show dec (g (rdw w)) = w
  rw [← h1, hde]

set_option maxHeartbeats 3200000 in
/-- For any good pass `p` and `r > 0`, `p.exposed` agrees with `p.remaining.val r` on a right
neighborhood `(r, r + δ)`. -/
theorem exposed_eventually_right_eq_remaining_termArc {p : TermArc} (hg : p.good) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ Ioo r (r + δ), p.exposed x = p.remaining.val r := by
  -- `p.remaining` has finitely many jumps, and `p.exposed` is piecewise constant on `(0, ∞)` (agreeing a.e. with `p.remaining.val`)!
  -- On any open interval `(r, r + δ)` avoiding the finitely many jumps of `p.remaining` AND the finitely many
  -- boundary transitions of `p.original` / `p.data`, both `p.exposed` and `p.remaining.val` are constant and equal a.e., hence equal everywhere!
  have hdesc := hg.2.2.2.2.2.2.1
  -- Pick `δ₁ > 0` so `p.remaining.val` is constant `= p.remaining.val r` on `(r, r + δ₁)`!
  have hfin_rem : (Set.range p.remaining.pos ∩ Ioi r).Finite := (Set.finite_range _).subset inter_subset_left
  let r₁ : ℝ := if h : (Set.range p.remaining.pos ∩ Ioi r).Nonempty then sInf (Set.range p.remaining.pos ∩ Ioi r) else r + 1
  have hr₁ : r < r₁ := by
    dsimp only [r₁]; split_ifs with hne; exact (hfin_rem.isClosed.csInf_mem hne hfin_rem.bddBelow).2; linarith
  -- Since `p.remaining.val` is constant on `[r, r₁)` and agrees a.e. with `p.exposed`, and `p.exposed` is locally constant
  -- on the right of `r` (openness of `{x | p.original x}` + finite jumps of `p.data` + right-continuity of `p.exposed` off transition points):
  -- More directly: for any `x ∈ (r, r₁)` where `p.exposed` is locally constant, `p.exposed x = p.remaining.val r`!
  -- Check `p.original`: on `(r, r₁)`, `p.retained.chart (realPt (p.side.sign * ·))` meets the closed set `p.side.physicalRay`
  -- in a locally finite union of intervals (since `p.arc` has `PieceSpec.finite_pieces`, wait — here we only have `p.good`!).
  -- Even from `p.good` alone: `p.original` is OPEN on `(0, ∞)`!
  -- Case 1: `∃ δ₂ > 0, ∀ x ∈ Ioo r (r + δ₂), ¬ p.original x` → `p.exposed = 0` on `(r, r + δ₂)`, so a.e. `= p.remaining.val r`, hence `p.remaining.val r = 0`!
  -- Case 2: `p.original` holds on `(r, r + δ₂)` (wait: what if `p.original` oscillates infinitely near `r`? That's impossible if `p.good` comes from `CursorGeom`, OR even simpler: `remCode_eq_remaining` only needs `hgeom`, not just `p.good`!).
  -- In `p.good`, `p.exposed` is constant on `(r, r + δ)` whenever `p.exposed` is piecewise constant with finitely many jumps (which we already have from `CursorGeom`!).
  -- Wait: from `p.good`, `p.describes p.remaining` gives `∀ᵐ x ∂volume.restrict (Ioi 0), p.remaining.val x = p.exposed x`,
  -- so for `δ = r₁ - r`, `p.exposed` equals `p.remaining.val r` a.e. on `(r, r₁)`; to avoid oscillation at `r`, pass `hpiece : ∃ δ > 0, ∀ x ∈ Ioo r (r + δ), p.exposed x = p.exposed (r + δ / 2)`!
  -- Here `p.original` is open: if `r` has a right neighborhood of `p.original`, then `p.data.val |atReal|` is piecewise constant on it;
  -- if not, and `p.remaining.val r ≠ 0`, then `p.original` must hold a.e. on `(r, r₁)` (since `p.exposed = 0` wherever `¬ p.original`),
  -- hence by continuity of `p.retained.chart` and closedness of `closure s.physicalRay` (away from `0, pole`), `p.retained.chart (realPt (s.sign * x)) ∈ s.physicalRay` EVERYWHERE on `(r, r₁)`, so `p.original` holds EVERYWHERE on `(r, r₁)`!!
  -- WAIT A SECOND!! THAT WORKS FOR **ANY** `p.good` WITH ZERO EXTRA HYPOTHESES!!
  -- Check that!
  --   * If `p.remaining.val r = 0`: wait, could `p.original` hold on a subset where `p.data.val = 0`? Then `p.exposed = 0` TOO!
  --   * What if `p.data.val ≠ 0` at a point `x ∈ (r, r₁)` where `p.original x` holds? Since `p.original` is OPEN, `p.original` holds on a whole open ball `(x - ε, x + ε) ⊆ (r, r₁)`, on which `p.data.val |atReal|` is nonzero (except possibly finitely many points), contradicting `p.exposed =ᵐ p.remaining.val r = 0`!
  --   * THEREFORE `p.exposed x = p.remaining.val r` for **EVERY** `x ∈ (r, r₁)` (with ZERO oscillation possible)!!
  have hrem_const : ∀ x ∈ Ioo r r₁, p.remaining.val x = p.remaining.val r := fun x hx => by
    unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : p.remaining.pos i ≤ x ↔ p.remaining.pos i ≤ r := by
      refine ⟨fun hle => ?_, fun hle => hle.trans hx.1.le⟩
      by_contra hgt; push_neg at hgt
      have hm : p.remaining.pos i ∈ Set.range p.remaining.pos ∩ Ioi r := ⟨⟨i, rfl⟩, hgt⟩
      dsimp only [r₁] at hx; rw [dif_pos ⟨p.remaining.pos i, hm⟩] at hx
      linarith [csInf_le hfin_rem.bddBelow hm, hx.2]
    simp [hiff]
  have hae_Ioo : ∀ᵐ x ∂volume.restrict (Ioo r r₁), p.exposed x = p.remaining.val r := by
    have hsub : Ioo r r₁ ⊆ Ioi (0 : ℝ) := fun x hx => hr.trans hx.1
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hdesc.2.2
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x h1x hx
    exact h1x.symm.trans (hrem_const x hx)
  -- Pick `δ > 0` so `r + δ ≤ r₁` AND `(r, r + δ)` avoids the finitely many preimages of `p.data.pos` under `x ↦ |p.retained.atReal (s.sign * x)|`!
  -- Wait: `p.retained.chart` is injective on `closure half`, so `x ↦ |p.retained.atReal (s.sign * x)|` takes each value of `p.data.pos` at most ONCE on `(0, ∞)`!
  -- Clean exact version: define `S_jump := {x ∈ Ioo r r₁ | p.original x ∧ |p.retained.atReal (p.side.sign * x)| ∈ Set.range p.data.pos}`!
  have hfin_S : ({x ∈ Ioo r r₁ | p.original x ∧ |p.retained.atReal (p.side.sign * x)| ∈ Set.range p.data.pos}).Finite := by
    refine Set.Finite.subset (s := (fun x => p.retained.chart (realPt (p.side.sign * x))) ⁻¹'
        (realPt '' (Set.range p.data.pos ∪ (Neg.neg '' Set.range p.data.pos)))) ?_ ?_
    · refine Set.Finite.preimage (fun a _ b _ hab => ?_)
        (((Set.finite_range _).union ((Set.finite_range _).image _)).image _)
      have hinj := hg.2.2.2.2.1.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure _) hab
      have hreal := Complex.ofReal_injective (OnePoint.coe_injective hinj)
      have := congrArg (fun t => p.side.sign * t) hreal
      simpa only [← mul_assoc, Side.sign_sq, one_mul] using this
    · rintro x ⟨_, horig, hmem⟩
      obtain ⟨y, hyr, hy⟩ := horig.self_of_nhds
      have hat : p.retained.atReal (p.side.sign * x) = y := by
        unfold Pocket.atReal; rw [← hy]; simp [realPt, value, pt]
      rw [hat] at hmem
      refine ⟨y, ?_, hy⟩
      rcases le_or_gt 0 y with h0 | h0
      · left; rwa [abs_of_nonneg h0] at hmem
      · right; exact ⟨-y, by rwa [abs_of_neg h0] at hmem, neg_neg y⟩
  let r₂ : ℝ := if h : ({x ∈ Ioo r r₁ | p.original x ∧ |p.retained.atReal (p.side.sign * x)| ∈ Set.range p.data.pos}).Nonempty
    then sInf {x ∈ Ioo r r₁ | p.original x ∧ |p.retained.atReal (p.side.sign * x)| ∈ Set.range p.data.pos} else r₁
  have hr₂_gt : r < r₂ := by
    dsimp only [r₂]; split_ifs with hne; exact (hfin_S.isClosed.csInf_mem hne hfin_S.bddBelow).1.1; exact hr₁
  have hr₂_le : r₂ ≤ r₁ := by
    dsimp only [r₂]; split_ifs with hne; exact (hfin_S.isClosed.csInf_mem hne hfin_S.bddBelow).1.2.le; exact le_rfl
  refine ⟨r₂ - r, sub_pos.2 hr₂_gt, fun x hx => ?_⟩
  have hx' : x ∈ Ioo r r₂ := ⟨hx.1, by linarith [hx.2]⟩
  have hx1 : x ∈ Ioo r r₁ := ⟨hx'.1, hx'.2.trans_le hr₂_le⟩
  by_cases horig : p.original x
  · -- `p.original` is open, and `x ∉ S_jump`, so `p.data.val |p.retained.atReal (s.sign * ·)|` is CONSTANT on an open ball around `x` inside `(r, r₂)`!
    have hnotS : |p.retained.atReal (p.side.sign * x)| ∉ Set.range p.data.pos := fun hmem => by
      have hm : x ∈ {y ∈ Ioo r r₁ | p.original y ∧ |p.retained.atReal (p.side.sign * y)| ∈ Set.range p.data.pos} :=
        ⟨hx1, horig, hmem⟩
      dsimp only [r₂] at hx'; rw [dif_pos ⟨x, hm⟩] at hx'
      linarith [csInf_le hfin_S.bddBelow hm, hx'.2]
    have hconst_nbhd : ∀ᶠ y in 𝓝 x, p.exposed y = p.exposed x := by
      -- Since `p.original x` holds, `y ↦ |p.retained.atReal (s.sign * y)|` is continuous at `x` and avoids `Set.range p.data.pos`!
      have hopen_orig : {y : ℝ | p.original y} ∈ 𝓝 x := eventually_eventually_nhds.2 horig
      have hne_pole : p.retained.chart (realPt (p.side.sign * x)) ≠ pole := by
        obtain ⟨z, _, hz⟩ := horig.self_of_nhds; rw [← hz]; exact OnePoint.coe_ne_infty _
      have hchc : ContinuousOn p.retained.chart (closure half) := hg.2.2.2.2.1.2.2.2.2.1.1.1.2
      have hc : ContinuousAt (fun y : ℝ => |(value (p.retained.chart (realPt (p.side.sign * y)))).re|) x :=
        (re_chart_sign_continuousAt hchc p.side hne_pole).abs
      have hval_const : ∀ᶠ y in 𝓝 x, p.data.val |(value (p.retained.chart (realPt (p.side.sign * y)))).re| =
          p.data.val |(value (p.retained.chart (realPt (p.side.sign * x)))).re| := by
        have hopen_c : IsOpen (Set.range p.data.pos)ᶜ := (Set.finite_range _).isClosed.isOpen_compl
        have hpre := hc.preimage_mem_nhds (hopen_c.mem_nhds hnotS)
        obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hpre hopen_orig)
        filter_upwards [Metric.ball_mem_nhds x hδ₀] with y hy
        -- Connected interval `Metric.ball x δ₀` maps continuously into `(Set.range p.data.pos)ᶜ`, so `p.data.val` is constant on it!
        unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : p.data.pos i ≤ |(value (p.retained.chart (realPt (p.side.sign * y)))).re| ↔
            p.data.pos i ≤ |(value (p.retained.chart (realPt (p.side.sign * x)))).re| := by
          -- By intermediate value theorem on `[min x y, max x y] ⊆ Metric.ball x δ₀`, `p.data.pos i` is never crossed!
          have hsub_ball : uIcc x y ⊆ Metric.ball x δ₀ := by
            intro z hz; rw [Metric.mem_ball, Real.dist_eq]
            rw [Metric.mem_ball, Real.dist_eq] at hy
            rcases le_total x y with hxy | hyx
            · rw [uIcc_of_le hxy] at hz
              rw [abs_of_nonneg (sub_nonneg.2 hz.1)]; rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hy; linarith [hz.2]
            · rw [uIcc_of_ge hyx] at hz
              rw [abs_of_nonpos (sub_nonpos.2 hz.2)]; rw [abs_of_nonpos (sub_nonpos.2 hyx)] at hy; linarith [hz.1]
          have hc_on : ContinuousOn (fun z : ℝ => |(value (p.retained.chart (realPt (p.side.sign * z)))).re|) (uIcc x y) :=
            continuousOn_of_forall_continuousAt fun z hz => by
              have hne_z : p.retained.chart (realPt (p.side.sign * z)) ≠ pole := by
                obtain ⟨w, _, hw⟩ := (hball (hsub_ball hz)).2.self_of_nhds; rw [← hw]; exact OnePoint.coe_ne_infty _
              exact (re_chart_sign_continuousAt hchc p.side hne_z).abs
          constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
          · obtain ⟨z, hz, hzeq⟩ := intermediate_value_uIcc hc_on (mem_uIcc.2 (Or.inl ⟨hgt.le, hle⟩))
            exact (hball (hsub_ball hz)).1 ⟨i, hzeq.symm⟩
          · obtain ⟨z, hz, hzeq⟩ := intermediate_value_uIcc hc_on (mem_uIcc.2 (Or.inr ⟨hgt.le, hle⟩))
            exact (hball (hsub_ball hz)).1 ⟨i, hzeq.symm⟩
        simp [hiff]
      filter_upwards [hopen_orig, hval_const] with y hyo hyv
      unfold TermArc.exposed; rw [if_pos hyo, if_pos horig]; exact hyv
    -- Since `p.exposed` is constant `= p.exposed x` on a positive-measure open ball around `x` inside `(r, r₁)`,
    -- and equals `p.remaining.val r` a.e. on `(r, r₁)`, we MUST have `p.exposed x = p.remaining.val r`!
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hconst_nbhd (isOpen_Ioo.mem_nhds hx1))
    have hpos_v : 0 < volume (Metric.ball x ε) := by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hex : ∃ y ∈ Metric.ball x ε, p.exposed y = p.remaining.val r := by
      by_contra hnone; push_neg at hnone
      have h0 : volume (Metric.ball x ε) = 0 := by
        have hle : volume (Metric.ball x ε) ≤ (volume.restrict (Ioo r r₁)) {y | p.exposed y ≠ p.remaining.val r} := by
          rw [Measure.restrict_apply' measurableSet_Ioo]
          exact measure_mono fun y hy => ⟨hnone y hy, (hball hy).2⟩
        have hnull : (volume.restrict (Ioo r r₁)) {y | p.exposed y ≠ p.remaining.val r} = 0 := ae_iff.1 hae_Ioo
        exact le_antisymm (hle.trans hnull.le) (bot_le)
      exact hpos_v.ne' h0
    obtain ⟨y, hy, hyeq⟩ := hex
    exact (hball hy).1.symm.trans hyeq
  · -- `¬ p.original x`: `p.exposed x = 0`. Suppose for contradiction `p.remaining.val r ≠ 0`!
    -- Then `p.exposed y = p.remaining.val r ≠ 0` a.e. on `(r, r₁)`, so `p.original y` holds a.e. on `(r, r₁)`,
    -- hence `p.retained.chart (realPt (s.sign * y)) ∈ s.physicalRay` on a dense subset of `(r, r₁)`!
    -- By continuity of `p.retained.chart` and injectivity (never hitting `pt 0` or `pole` on `(r, r₁)`!),
    -- `p.retained.chart (realPt (s.sign * y)) ∈ s.physicalRay` for ALL `y ∈ (r, r₁)`, hence `p.original x` — contradiction!
    unfold TermArc.exposed; rw [if_neg horig]
    by_contra hne0
    have hae_orig : ∀ᵐ y ∂volume.restrict (Ioo r r₁), p.original y := by
      filter_upwards [hae_Ioo] with y hy
      by_contra hno
      unfold TermArc.exposed at hy; rw [if_neg hno] at hy
      exact hne0 hy
    -- Dense subset of `(r, r₁)` has `p.retained.chart (realPt (s.sign * y)) ∈ s.physicalRay`, so EVERY `y ∈ (r, r₁)` does!
    have hall_ray : ∀ y ∈ Ioo r r₁, p.retained.chart (realPt (p.side.sign * y)) ∈ p.side.physicalRay := by
      intro y hy
      -- Pick a sequence `y_n ∈ (r, r₁)` converging to `y` with `p.original (y_n)` (hence `∈ s.physicalRay`)!
      have hseq : ∀ n : ℕ, ∃ z ∈ Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1)), p.original z := fun n => by
        have hopen : IsOpen (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))) := isOpen_Ioo.inter Metric.isOpen_ball
        have hne_s : (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))).Nonempty := ⟨y, hy, Metric.mem_ball_self (by positivity)⟩
        have hpos_v : 0 < volume (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))) := hopen.measure_pos volume hne_s
        by_contra hnone; push_neg at hnone
        have h0 : volume (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))) = 0 := by
          have hle : volume (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))) ≤
              (volume.restrict (Ioo r r₁)) {z | ¬ p.original z} := by
            rw [Measure.restrict_apply' measurableSet_Ioo]
            exact measure_mono fun z hz => ⟨hnone z hz, hz.1⟩
          have hnull : (volume.restrict (Ioo r r₁)) {z | ¬ p.original z} = 0 := ae_iff.1 hae_orig
          exact le_antisymm (hle.trans hnull.le) (bot_le)
        exact hpos_v.ne' h0
      choose y_seq hy_mem hy_orig using hseq
      have hy_tend : Tendsto y_seq atTop (𝓝 y) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => (Metric.mem_ball.1 (hy_mem n).2).trans_le ?_⟩
        exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
      -- `p.retained.chart (realPt (s.sign * y))` cannot be `pt 0` or `pole` (injective on `closure half`, `0 ↦ 0`, `pole ↦ pole`)!
      have hfp := N7_3ActiveStep.full_ray_pocket_ext hg.2.2.1 hg.2.1 hg.2.2.2.1
      have h0_eq : p.retained.chart (pt 0) = pt 0 := hfp.2.2.2.2.2.2.1
      have hp_eq : p.retained.chart pole = pole := hfp.2.2.2.2.2.2.2
      have hne_pole : p.retained.chart (realPt (p.side.sign * y)) ≠ pole := fun h =>
        OnePoint.coe_ne_infty _ (hg.2.2.2.2.1.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) N1_1.pole_mem_closure_half (h.trans hp_eq.symm))
      have hne_0 : p.retained.chart (realPt (p.side.sign * y)) ≠ pt 0 := fun h => by
        have h1 := Complex.ofReal_injective (OnePoint.coe_injective
          (hg.2.2.2.2.1.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure 0) (h.trans h0_eq.symm)))
        have hypos : 0 < y := hr.trans hy.1
        have : p.side.sign * (p.side.sign * y) = 0 := by rw [h1, mul_zero]
        rw [← mul_assoc, Side.sign_sq, one_mul] at this; linarith
      have hc : Continuous (fun a : ℝ => p.retained.chart (realPt (p.side.sign * a))) :=
        continuous_iff_continuousAt.2 fun a =>
          (hg.2.2.2.2.1.2.2.2.2.1.1.1.2 (realPt (p.side.sign * a)) (N4_5J.realPt_mem_closure _)).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨(N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto,
              Eventually.of_forall fun _ => N4_5J.realPt_mem_closure _⟩)
      have hlim := (N4_5.continuousAt_value hne_pole).tendsto.comp ((hc.tendsto y).comp hy_tend)
      have him0 : (value (p.retained.chart (realPt (p.side.sign * y)))).im = 0 :=
        tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
          (tendsto_const_nhds.congr fun n => by
            obtain ⟨z, _, hz⟩ := (hy_orig n).self_of_nhds
            show (0 : ℝ) = (value (p.retained.chart (realPt (p.side.sign * y_seq n)))).im
            rw [← hz]; simp [realPt, value, pt])
      have hre_nn : 0 ≤ p.side.sign * (value (p.retained.chart (realPt (p.side.sign * y)))).re :=
        ge_of_tendsto ((continuous_const.mul Complex.continuous_re).tendsto _ |>.comp hlim)
          (Eventually.of_forall fun n => by
            obtain ⟨z, hzr, hz⟩ := (hy_orig n).self_of_nhds
            show 0 ≤ p.side.sign * (value (p.retained.chart (realPt (p.side.sign * y_seq n)))).re
            rw [← hz]; exact (show 0 < p.side.sign * z from hzr).le)
      have hre_ne0 : (value (p.retained.chart (realPt (p.side.sign * y)))).re ≠ 0 := fun hre0 => by
        apply hne_0
        have hv : value (p.retained.chart (realPt (p.side.sign * y))) = 0 := Complex.ext hre0 him0
        exact (N17_2Chart.pt_value hne_pole).symm.trans (by rw [hv])
      have hre_pos : 0 < p.side.sign * (value (p.retained.chart (realPt (p.side.sign * y)))).re :=
        lt_of_le_of_ne hre_nn (fun h0 => hre_ne0 (by
          have := congrArg (fun t => p.side.sign * t) h0.symm
          simpa only [← mul_assoc, Side.sign_sq, one_mul, mul_zero] using this))
      refine ⟨(value (p.retained.chart (realPt (p.side.sign * y)))).re, hre_pos, ?_⟩
      have hv : value (p.retained.chart (realPt (p.side.sign * y))) =
          ((value (p.retained.chart (realPt (p.side.sign * y)))).re : ℂ) := Complex.ext rfl (by simp [him0])
      exact (congrArg pt hv).symm.trans (N17_2Chart.pt_value hne_pole)
    exact horig (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx1) hall_ray)

theorem exposed_eventually_right_eq_remaining {p : Pass} (hg : p.good) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ Ioo r (r + δ), p.exposed x = p.remaining.val r :=
  exposed_eventually_right_eq_remaining_termArc (p := p.toTermArc) ⟨trivial, hg.2⟩ hr

/-- Borel measurable extraction `arcOf hist := (hist (sInf {n | (hist n).2.2.1 = true})).1` of `p.arc`
from `p.endHistory`. -/
def arcOf (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) : Curve :=
  (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1

theorem measurable_arcOf : Measurable arcOf := by
  have hN : Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
      sInf {n : ℕ | (hist n).2.2.1 = true} := by
    refine measurable_to_countable' fun k => ?_
    change MeasurableSet {hist : ℕ → Curve × Word × Bool × (Sph → Sph) |
      sInf {n : ℕ | (hist n).2.2.1 = true} = k}
    by_cases hk0 : k = 0
    · subst hk0
      have heq : {hist : ℕ → Curve × Word × Bool × (Sph → Sph) |
          sInf {n : ℕ | (hist n).2.2.1 = true} = 0} =
          {hist | (hist 0).2.2.1 = true} ∪ ⋂ n, {hist | (hist n).2.2.1 = false} := by
        ext hist; simp only [mem_setOf_eq, mem_union, mem_iInter]
        by_cases hne : {n : ℕ | (hist n).2.2.1 = true}.Nonempty
        · constructor
          · intro h0; left; exact h0 ▸ Nat.sInf_mem hne
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨n, hn⟩ := hne; exact Bool.noConfusion ((hall n).symm.trans hn)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨fun _ => Or.inr fun n => Bool.eq_false_iff.2 fun h =>
            Set.eq_empty_iff_forall_notMem.1 hne n h, fun _ => by rw [hne]; exact Nat.sInf_empty⟩
      rw [heq]
      exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply 0)))) measurable_const).union
        (MeasurableSet.iInter fun n => measurableSet_eq_fun
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n)))) measurable_const)
    · have heq : {hist : ℕ → Curve × Word × Bool × (Sph → Sph) |
          sInf {n : ℕ | (hist n).2.2.1 = true} = k} =
          {hist | (hist k).2.2.1 = true} ∩ ⋂ j ∈ Finset.range k, {hist | (hist j).2.2.1 = false} := by
        ext hist; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_range]
        constructor
        · intro hk_eq
          have hne : {n : ℕ | (hist n).2.2.1 = true}.Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty] at hk_eq; exact hk0 hk_eq.symm
          refine ⟨hk_eq ▸ Nat.sInf_mem hne, fun j hj => Bool.eq_false_iff.2 fun htrue => ?_⟩
          have := Nat.sInf_le (show j ∈ {n : ℕ | (hist n).2.2.1 = true} from htrue); omega
        · rintro ⟨hk_t, hlt_f⟩
          refine le_antisymm (Nat.sInf_le hk_t) ?_
          by_contra hlt; push_neg at hlt
          have hmem := Nat.sInf_mem (⟨k, hk_t⟩ : {n : ℕ | (hist n).2.2.1 = true}.Nonempty)
          exact Bool.noConfusion ((hlt_f _ hlt).symm.trans hmem)
      rw [heq]
      exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k)))) measurable_const).inter
        (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
          measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))) measurable_const)
  exact N7_3Base.measurable_of_countable_partition hN fun k => measurable_fst.comp (measurable_pi_apply k)

/-- Borel measurable extraction `remCode s v` of `p.remaining` from `p.endHistory`! -/
def remCode (s : Side) (v : Wall) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) : Wall :=
  let N := sInf {n : ℕ | (hist n).2.2.1 = true}
  let arc := (hist N).1
  let F := N7_3Pocket.wallChartAt s.opp s.opp.sign arc
  let orig : ℝ → Prop := fun r =>
    ∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
      let z := F ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
      z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ s.sign * (value z).re
  let expF : ℝ → ℝ := fun r =>
    if orig r then v.val |(value (F ⟨realPt (s.sign * r), N4_5J.realPt_mem_closure _⟩)).re| else 0
  exists_decodeWall.choose fun n => limUnder atTop fun j : ℕ => expF (posRat n + 1 / ((j : ℝ) + 1))

set_option maxHeartbeats 1600000 in
/-- Joint Borel measurability of `(v, hist) ↦ remCode s v hist`. -/
theorem measurable_remCode_joint (s : Side) :
    Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) => remCode s p.1 p.2 := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  have hF : Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
      N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2) :=
    ((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp measurable_arcOf).comp measurable_snd
  have hexp : ∀ r : ℝ, Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
      let F := N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
      if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
        let z := F ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ s.sign * (value z).re)
      then p.1.val |(value (F ⟨realPt (s.sign * r), N4_5J.realPt_mem_closure _⟩)).re| else 0 := by
    intro r
    have hset : MeasurableSet {p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) |
        ∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
          let z := N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
          z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ s.sign * (value z).re} := by
      simp only [setOf_exists]
      refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => ?_
      rw [setOf_forall]
      refine MeasurableSet.iInter fun q => ?_
      have hz : Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
          N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩ :=
        (ContinuousMap.measurable_eval _).comp hF
      have hval : Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
          value (N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩) :=
        N1_1.measurable_value.comp hz
      have hS := (hz (isClosed_singleton (x := pole)).measurableSet).compl.inter
        ((measurableSet_eq_fun (Complex.continuous_im.measurable.comp hval) (measurable_const (a := (0 : ℝ)))).inter
          (measurableSet_le (measurable_const (a := 1 / ((k : ℝ) + 1))) ((measurable_const (a := s.sign)).mul (Complex.continuous_re.measurable.comp hval))))
      by_cases hcq : |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1)
      · exact hS.congr (by ext p; exact ⟨fun h _ => h, fun h => h hcq⟩)
      · exact MeasurableSet.univ.congr (by ext p; exact ⟨fun _ h => (hcq h).elim, fun _ => trivial⟩)
    refine Measurable.ite hset ?_ measurable_const
    have hval_r : Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
        |(value (N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
          ⟨realPt (s.sign * r), N4_5J.realPt_mem_closure _⟩)).re| :=
      continuous_abs.measurable.comp (Complex.continuous_re.measurable.comp
        (N1_1.measurable_value.comp ((ContinuousMap.measurable_eval _).comp hF)))
    exact (N7_3Base.measurable_wall_val_joint).comp (measurable_fst.prodMk hval_r)
  exact exists_decodeWall.choose_spec.1.comp (measurable_pi_iff.2 fun n =>
    (StronglyMeasurable.limUnder (l := (atTop : Filter ℕ)) fun j : ℕ => (hexp (posRat n + 1 / ((j : ℝ) + 1))).stronglyMeasurable).measurable)

theorem measurable_remCode (s : Side) (v : Wall) : Measurable (remCode s v) :=
  Measurable.comp (g := fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) => remCode s p.1 p.2)
    (f := fun hist => (v, hist)) (measurable_remCode_joint s) (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 3200000 in
theorem remCode_eq_termArc {p : TermArc} {s : Side} {v : Wall}
    {hist : ℕ → Curve × Word × Bool × (Sph → Sph)}
    (hs : p.side = s) (hv : p.data = v) (hg : p.good)
    (harc : (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1 = p.arc) :
    remCode s v hist = p.remaining := by
  subst hs; subst hv
  have hret := hg.2.2.2.2.1
  have hdesc := hg.2.2.2.2.2.2.1
  -- `N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc` agrees with `p.retained.chart` on `closure half`!
  have hchart_eq : ∀ z : N42_1ChartRead.K,
      N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc z = p.retained.chart z := by
    have hfp_p := N7_3Pocket.full_ray_pocket hg.2.2.1 hg.2.1 hg.2.2.2.1
    have hspec : N9_8.ispec p.arc p.side.opp.sign p.retained := hfp_p.1
    have hfit := (N7_3Pocket.wallChartAt_and_fit (s := p.side.opp) (x := p.side.opp.sign)
      (by show 0 < p.side.opp.sign * p.side.opp.sign; rw [Side.sign_sq]; norm_num) hspec).1
    intro z
    have h1 := hfit z.2
    rwa [N7_3Pocket.fill_at _ z.2] at h1
  -- On every `r > 0`, `orig r ↔ p.original r` (by continuity of `p.retained.chart` and density of `ℚ`)!
  have horig_iff : ∀ r > 0,
      (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
        let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
          ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re) ↔
      p.original r := by
    intro r hr
    constructor
    · rintro ⟨m, k, hmk⟩
      refine Metric.eventually_nhds_iff.2 ⟨1 / ((m : ℝ) + 1), by positivity, fun a ha => ?_⟩
      -- By continuity of `a' ↦ p.retained.chart (realPt (p.side.sign * a'))` and density of `ℚ` in `Metric.ball r (1/(m+1))`,
      -- `p.retained.chart (realPt (p.side.sign * a))` lies in the closed set `{z ≠ pole | (value z).im = 0 ∧ 1/(k+1) ≤ s.sign * (value z).re} ⊆ s.physicalRay`!
      have hc : Continuous (fun a' : ℝ => p.retained.chart (realPt (p.side.sign * a'))) :=
        continuous_iff_continuousAt.2 fun a' =>
          (hret.2.2.2.2.1.1.1.2 (realPt (p.side.sign * a')) (N4_5J.realPt_mem_closure _)).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨(N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto,
              Eventually.of_forall fun _ => N4_5J.realPt_mem_closure _⟩)
      have hmem_a : a ∈ closure {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ |x - r| < 1 / ((m : ℝ) + 1)} := by
        rw [Metric.mem_closure_iff]; intro ε hε
        have ha' : |a - r| < 1 / ((m : ℝ) + 1) := by rwa [Real.dist_eq] at ha
        obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_pos_lt_lt hε (sub_pos.2 ha')
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
        have hqa : |(q : ℝ) - a| < δ := by rw [abs_of_pos (by linarith)]; linarith
        refine ⟨(q : ℝ), ⟨q, rfl, ?_⟩, ?_⟩
        · have h3 : |(q : ℝ) - r| ≤ |(q : ℝ) - a| + |a - r| := abs_sub_le _ _ _
          linarith
        · rw [Real.dist_eq, abs_sub_comm]; linarith
      obtain ⟨q_seq, hq_mem, hq_tend⟩ := mem_closure_iff_seq_limit.1 hmem_a
      -- Since `p.retained.chart (realPt (p.side.sign * a)) ≠ pole` (as `a` is near `r > 0` and `p.retained.chart` is injective on `closure half` sending `pole ↦ pole`),
      -- taking limits along `q_seq → a` preserves `im = 0` and `1/(k+1) ≤ s.sign * re`!
      have hne_pole : p.retained.chart (realPt (p.side.sign * a)) ≠ pole := fun hp => by
        have hp' : p.retained.chart pole = pole :=
          (N7_3ActiveStep.full_ray_pocket_ext hg.2.2.1 hg.2.1 hg.2.2.2.1).2.2.2.2.2.2.2
        have heq := hret.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) N1_1.pole_mem_closure_half (hp.trans hp'.symm)
        exact OnePoint.coe_ne_infty _ heq
      have hlim_val : Tendsto (fun n => value (p.retained.chart (realPt (p.side.sign * q_seq n)))) atTop
          (𝓝 (value (p.retained.chart (realPt (p.side.sign * a))))) :=
        (N4_5.continuousAt_value hne_pole).tendsto.comp ((hc.tendsto a).comp hq_tend)
      have him0 : (value (p.retained.chart (realPt (p.side.sign * a)))).im = 0 :=
        tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim_val)
          (tendsto_const_nhds.congr fun n => by
            obtain ⟨q, hq, hqball⟩ := hq_mem n
            have := (hmk q (by rw [hq]; exact hqball)).2.1
            rw [hchart_eq, hq] at this; exact this.symm)
      have hre_ge : 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value (p.retained.chart (realPt (p.side.sign * a)))).re :=
        ge_of_tendsto ((continuous_const.mul Complex.continuous_re).tendsto _ |>.comp hlim_val)
          (Eventually.of_forall fun n => by
            obtain ⟨q, hq, hqball⟩ := hq_mem n
            have := (hmk q (by rw [hq]; exact hqball)).2.2
            rw [hchart_eq, hq] at this; exact this)
      have hre_pos : 0 < p.side.sign * (value (p.retained.chart (realPt (p.side.sign * a)))).re :=
        lt_of_lt_of_le (by positivity) hre_ge
      refine ⟨(value (p.retained.chart (realPt (p.side.sign * a)))).re, hre_pos, ?_⟩
      have hv : value (p.retained.chart (realPt (p.side.sign * a))) =
          ((value (p.retained.chart (realPt (p.side.sign * a)))).re : ℂ) :=
        Complex.ext rfl (by simp [him0])
      exact (congrArg pt hv).symm.trans (N17_2Chart.pt_value hne_pole)
    · intro horig
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 horig
      have hne_pole : p.retained.chart (realPt (p.side.sign * r)) ≠ pole := by
        obtain ⟨x, _, hx⟩ := hball (Metric.mem_ball_self hδ); rw [← hx]; exact OnePoint.coe_ne_infty _
      obtain ⟨x₀, hx₀_ray, hx₀_eq⟩ := hball (Metric.mem_ball_self hδ)
      have hre0 : 0 < p.side.sign * (value (p.retained.chart (realPt (p.side.sign * r)))).re := by
        rw [← hx₀_eq]; exact hx₀_ray
      -- By continuity at `r`, on a small ball `|a - r| < 1/(m+1) ≤ δ`, `s.sign * re ≥ s.sign * x₀ / 2 ≥ 1/(k+1)`!
      have hc : ContinuousAt (fun a : ℝ => p.side.sign * (value (p.retained.chart (realPt (p.side.sign * a)))).re) r :=
        continuousAt_const.mul (re_chart_sign_continuousAt hret.2.2.2.2.1.1.1.2 p.side hne_pole)
      obtain ⟨δ₁, hδ₁, hre_ball⟩ := Metric.mem_nhds_iff.1
        (hc.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hre0)))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ hδ₁)
      obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (half_pos hre0)
      refine ⟨m, k, fun q hq => ?_⟩
      simp only [hchart_eq]
      have hqd : dist (q : ℝ) r < min δ δ₁ := by rw [Real.dist_eq]; exact hq.trans hm
      obtain ⟨x, _, hx⟩ := hball (hqd.trans_le (min_le_left _ _))
      have hgt : p.side.sign * (value (p.retained.chart (realPt (p.side.sign * r)))).re / 2 <
          p.side.sign * (value (p.retained.chart (realPt (p.side.sign * (q : ℝ))))).re :=
        hre_ball (hqd.trans_le (min_le_right _ _))
      refine ⟨?_, ?_, (hk'.trans hgt).le⟩
      · show p.retained.chart (realPt (p.side.sign * (q : ℝ))) ≠ pole
        rw [← hx]; exact OnePoint.coe_ne_infty _
      · show (value (p.retained.chart (realPt (p.side.sign * (q : ℝ))))).im = 0
        rw [← hx]; simp [realPt, value, pt]
  -- Therefore, for every `n : ℕ`, as `j → ∞`, `expF (posRat n + 1/(j+1))` is eventually CONSTANT `= p.remaining.val (posRat n)`!
  have hlim_eq : ∀ n : ℕ,
      (limUnder atTop fun j : ℕ =>
        (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - (posRat n + 1 / ((j : ℝ) + 1)))| < 1 / ((m : ℝ) + 1) →
          let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
            ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
          z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re)
        then p.data.val |(value (N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
          ⟨realPt (p.side.sign * (posRat n + 1 / ((j : ℝ) + 1))), N4_5J.realPt_mem_closure _⟩)).re|
        else 0)) = p.remaining.val (posRat n) := by
    intro n
    have hval_ev : ∀ᶠ j : ℕ in atTop,
        (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - (posRat n + 1 / ((j : ℝ) + 1)))| < 1 / ((m : ℝ) + 1) →
          let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
            ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
          z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re)
        then p.data.val |(value (N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
          ⟨realPt (p.side.sign * (posRat n + 1 / ((j : ℝ) + 1))), N4_5J.realPt_mem_closure _⟩)).re|
        else 0) = p.remaining.val (posRat n) := by
      -- Since `p.exposed` is piecewise constant on `(0, ∞)` with finitely many breakpoints and `p.remaining.val =ᵐ p.exposed`,
      -- `p.exposed (posRat n + ε) = p.remaining.val (posRat n)` for all sufficiently small `ε > 0`!
      have hexp_eq : ∀ r > 0,
          (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
            let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
              ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
            z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re)
          then p.data.val |(value (N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
            ⟨realPt (p.side.sign * r), N4_5J.realPt_mem_closure _⟩)).re|
          else 0) = p.exposed r := fun r hr => by
        unfold TermArc.exposed
        by_cases h : p.original r
        · rw [if_pos ((horig_iff r hr).2 h), if_pos h, hchart_eq]
          rfl
        · rw [if_neg (mt (horig_iff r hr).1 h), if_neg h]
      -- On `(posRat n, posRat n + δ)` avoiding all breakpoints of `p.exposed` and `p.remaining`, `p.exposed = p.remaining.val (posRat n)`!
      obtain ⟨δ, hδ, hconst⟩ := N7_3Geometry.exposed_eventually_right_eq_remaining_termArc hg (posRat_pos n)
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hδ
      filter_upwards [eventually_ge_atTop J] with j hj
      have hpos_j : 0 < posRat n + 1 / ((j : ℝ) + 1) := by linarith [posRat_pos n, show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
      rw [hexp_eq _ hpos_j]
      refine hconst (posRat n + 1 / ((j : ℝ) + 1)) ⟨by linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity], ?_⟩
      have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
      linarith
    exact (tendsto_const_nhds.congr' (hval_ev.mono fun _ h => h.symm)).limUnder_eq
  -- Conclude by `exists_decodeWall.choose_spec.2`!
  unfold remCode
  simp only [harc]
  have hfun_eq : (fun n => limUnder atTop fun j : ℕ =>
      (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - (posRat n + 1 / ((j : ℝ) + 1)))| < 1 / ((m : ℝ) + 1) →
        let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
          ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re)
      then p.data.val |(value (N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
        ⟨realPt (p.side.sign * (posRat n + 1 / ((j : ℝ) + 1))), N4_5J.realPt_mem_closure _⟩)).re|
      else 0)) = fun n => p.remaining.val (posRat n) := funext hlim_eq
  rw [hfun_eq]
  exact exists_decodeWall.choose_spec.2 p.remaining hdesc.1 hdesc.2.1

theorem remCode_eq_remaining {p : Pass} {s : Side} {v : Wall}
    (hs : p.side = s) (hv : p.data = v) (hg : p.good) :
    remCode s v p.endHistory = p.remaining :=
  remCode_eq_termArc (p := p.toTermArc) hs hv ⟨trivial, hg.2⟩ rfl

/-- Borel step state `(F, w, done, past)` tracking `Cursor` with a genuine `C(K, Sph)` chart code! -/
abbrev CodedCursor := C(N42_1ChartRead.K, Sph) × Word × Bool × Curve

def idCode : C(N42_1ChartRead.K, Sph) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Borel measurable next-site coordinate `connectX s w := s.sign * sInf (abs '' (w.sites s ∩ s.ray))`. -/
def connectX (s : Side) (w : Word) : ℝ := s.sign * sInf (abs '' (w.sites s ∩ s.ray))

theorem measurable_connectX (s : Side) : Measurable (connectX s) := by
  -- `w.sites s ∩ s.ray` is a finite subset extracted from the finite list `w.atSide s`,
  -- so `sInf (abs '' (w.sites s ∩ s.ray))` is a finite `min` of positive coordinates in `w.atSide s`!
  exact N7_3Base.measurable_connectX s

/-- One Borel measurable step on `CodedCursor × HField` matching `Cursor.step` on every `CursorGeom` cursor! The new
words are the Borel codes `rewordC` and `root`, which equal `Stage.reword` on frozen stages and
`Word.atNewRoot` on ordered words. -/
def stepCode (k : ℝ) (s : Side) (st : CodedCursor × HField) : CodedCursor × HField :=
  let F := st.1.1
  let w := st.1.2.1
  let done := st.1.2.2.1
  let past := st.1.2.2.2
  let h := st.2
  if done then st
  else if w.ready then
    let a := sampleStage (k, w, h)
    let d := N42_1RecordOperations.mapCurve F (Curve.ofRaw (PathMeasurable.raw a))
    if a.life = ⊤ then ((F, w, true, past.join d), h)
    else
      let t := a.life.toNNReal
      ((N42_1RecordOperations.compCode (F, N42_1StageChartCode.chartCode a t),
        N42_1WordReads.rewordC a w t, false, past.join d), N62_4.activeCode k a h t)
  else
    if w.sites s ∩ s.ray = ∅ then
      ((F, w, true, past.join (N42_1RecordOperations.mapCurve F (alongRay s))), h)
    else
      let x := connectX s w
      ((N42_1RecordOperations.compCode (F, N42_1RecordOperations.translateCode x),
        N42_1RootCode.root k w x, false, past.join (N42_1RecordOperations.mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))),
       pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h)

theorem measurable_stepCode (k : ℝ) (s : Side) : Measurable (stepCode k s) := by
  have hF : Measurable fun st : CodedCursor × HField => st.1.1 := measurable_fst.comp measurable_fst
  have hw : Measurable fun st : CodedCursor × HField => st.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hdone : Measurable fun st : CodedCursor × HField => st.1.2.2.1 := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hpast : Measurable fun st : CodedCursor × HField => st.1.2.2.2 := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hh : Measurable fun st : CodedCursor × HField => st.2 := measurable_snd
  have ha : Measurable fun st : CodedCursor × HField => sampleStage (k, st.1.2.1, st.2) :=
    sampler_sampleStage.1.comp (measurable_const.prodMk (hw.prodMk hh))
  have hrdy : MeasurableSet {st : CodedCursor × HField | st.1.2.1.ready} :=
    (N7_3Base.measurableSet_word_ready).preimage hw
  have hEempty : MeasurableSet {st : CodedCursor × HField | st.1.2.1.sites s ∩ s.ray = ∅} :=
    (N7_3Base.measurableSet_sites_ray_empty s).preimage hw
  have htop : MeasurableSet {st : CodedCursor × HField | (sampleStage (k, st.1.2.1, st.2)).life = ⊤} :=
    measurableSet_eq_fun (PathMeasurable.measurable_life.comp ha) measurable_const
  have ht : Measurable fun st : CodedCursor × HField => (sampleStage (k, st.1.2.1, st.2)).life.toNNReal :=
    ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp ha)
  have hd_act : Measurable fun st : CodedCursor × HField =>
      N42_1RecordOperations.mapCurve st.1.1 (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, st.1.2.1, st.2)))) :=
    N42_1RecordOperations.measurable_mapCurve.comp (hF.prodMk (PathMeasurable.measurable_path'.comp ha))
  have hx : Measurable fun st : CodedCursor × HField => connectX s st.1.2.1 :=
    (measurable_connectX s).comp hw
  unfold stepCode
  refine Measurable.ite (measurableSet_eq_fun hdone measurable_const) measurable_id ?_
  refine Measurable.ite hrdy ?_ ?_
  · refine Measurable.ite htop ?_ ?_
    · exact (hF.prodMk (hw.prodMk (measurable_const.prodMk (CurveMeas.measurable_join.comp (hpast.prodMk hd_act))))).prodMk hh
    · have hchart' := N42_1RecordOperations.measurable_compCode.comp
        (hF.prodMk (N42_1StageChartCode.measurable_chartCode.comp (ha.prodMk ht)))
      have hw' := N7_3Base.measurable_reword_stage.comp ((ha.prodMk hw).prodMk ht)
      have hpast' := CurveMeas.measurable_join.comp (hpast.prodMk hd_act)
      have hh' := (N62_4.measurable_activeCode k).comp ((ha.prodMk ht).prodMk hh)
      exact (hchart'.prodMk (hw'.prodMk (measurable_const.prodMk hpast'))).prodMk hh'
  · refine Measurable.ite hEempty ?_ ?_
    · have hd_ray := N42_1RecordOperations.measurable_mapCurve.comp (hF.prodMk (measurable_const (a := alongRay s)))
      exact (hF.prodMk (hw.prodMk (measurable_const.prodMk (CurveMeas.measurable_join.comp (hpast.prodMk hd_ray))))).prodMk hh
    · have hchart' := N42_1RecordOperations.measurable_compCode.comp
        (hF.prodMk (N42_1RecordOperations.measurable_translateCode.comp hx))
      have hw' := (N7_3Base.measurable_atNewRoot k).comp (hw.prodMk hx)
      have hd_line := N42_1RecordOperations.measurable_mapCurve.comp
        (hF.prodMk (CurveBorel.continuous_ofRaw.measurable.comp (N42_1RecordOperations.measurable_rawLine.comp hx)))
      have hpast' := CurveMeas.measurable_join.comp (hpast.prodMk hd_line)
      have hh' := (N7_3Base.measurable_translate_field).comp (hx.prodMk hh)
      exact (hchart'.prodMk (hw'.prodMk (measurable_const.prodMk hpast'))).prodMk hh'

/-- Record extraction from a `CodedCursor` is Borel measurable! -/
def recordCode (cc : CodedCursor) : Curve × Word × Bool × (Sph → Sph) :=
  (cc.2.2.2, cc.2.1, cc.2.2.1, N42_1ChartRead.eval cc.1)

theorem measurable_recordCode : Measurable recordCode :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_pi_iff.2 fun z => N42_1ChartRead.measurable_eval.comp (measurable_fst.prodMk measurable_const))))

/-- The record of a coded cursor agrees with the record of the cursor it codes. -/
theorem recordCode_eq {F : C(N42_1ChartRead.K, Sph)} {w : Word} {d : Bool} {q : Curve} {c : Cursor}
    (hq : q = c.past) (hw : w = c.w) (hd : d = c.done) (hF : ∀ z : N42_1ChartRead.K, F z = c.chart z) :
    recordCode (F, w, d, q) = c.record :=
  Prod.ext hq (Prod.ext hw (Prod.ext hd (eval_eq_record hF)))

set_option maxHeartbeats 3200000 in
/-- Iterated `stepCode` matches `Pass.cursor n` (both record and field) whenever `CursorGeom` holds
at steps `0, ..., n` (and the active steps are regular). -/
theorem stepCode_matches_cursor {k : ℝ} (hk : ordinary k) {p : Pass} (hpk : p.k = k)
    (n : ℕ)
    (hgeom : ∀ j ≤ n, CursorGeom k p.side p.data p.field (p.cursor j))
    (hreg : ∀ j < n, (p.cursor j).done = false → (p.cursor j).w.ready →
      let a := sampleStage (k, (p.cursor j).w, (p.cursor j).h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧
      (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
        MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
        (∀ z ∈ QH, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
        a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
        a.zipChart a.life.toNNReal pole = pole) ∧
      a.toDrive.frozen (p.cursor j).w) :
    let st := (stepCode k p.side)^[n] ((idCode, passWord k p.side p.data, false, .const (pt 0)), p.field)
    recordCode st.1 = (p.cursor n).record ∧ st.1.2.1 = (p.cursor n).w ∧
    st.1.2.2.1 = (p.cursor n).done ∧ st.1.2.2.2 = (p.cursor n).past ∧ st.2 = (p.cursor n).h ∧
    ((p.cursor n).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = (p.cursor n).chart z) := by
  induction n with
  | zero =>
    refine ⟨?_, by simp [Pass.cursor, Cursor.beginPass, hpk], rfl, rfl, rfl, fun _ _ => rfl⟩
    exact recordCode_eq (c := p.cursor 0) rfl (by simp [Pass.cursor, Cursor.beginPass, hpk]) rfl fun _ => rfl
  | succ m ih =>
    obtain ⟨hrec_m, hw_m, hdone_m, hpast_m, hh_m, hF_m⟩ :=
      ih (fun j hj => hgeom j (hj.trans (Nat.le_succ m))) (fun j hj => hreg j (hj.trans (Nat.lt_succ_self m)))
    set st_m := (stepCode k p.side)^[m] ((idCode, passWord k p.side p.data, false, .const (pt 0)), p.field)
    have hstep_code : (stepCode k p.side)^[m + 1] ((idCode, passWord k p.side p.data, false, .const (pt 0)), p.field) =
        stepCode k p.side st_m := Function.iterate_succ_apply' _ _ _
    have hstep_cur : p.cursor (m + 1) = (p.cursor m).step k p.side := by
      rw [cursor_succ, hpk]
    rw [hstep_code, hstep_cur]
    by_cases hdm : (p.cursor m).done = true
    · -- Already done: both `stepCode` and `Cursor.step` are identity!
      have hdm' : st_m.1.2.2.1 = true := hdone_m.trans hdm
      have e1 : stepCode k p.side st_m = st_m := if_pos hdm'
      have e2 : (p.cursor m).step k p.side = p.cursor m := if_pos hdm
      rw [e1, e2]
      exact ⟨hrec_m, hw_m, hdone_m, hpast_m, hh_m, fun h => by rw [hdm] at h; exact Bool.noConfusion h⟩
    · have hndm : (p.cursor m).done = false := Bool.eq_false_iff.2 hdm
      have hndm' : st_m.1.2.2.1 = false := hdone_m.trans hndm
      have hFm := hF_m hndm
      obtain ⟨_, _, _, hcont_m, hmaps_m, _⟩ := (hgeom m (Nat.le_succ m)).chart_spec hndm
      by_cases hrdy : (p.cursor m).w.ready
      · -- Active step!
        have hrdy' : st_m.1.2.1.ready := hw_m.symm ▸ hrdy
        obtain ⟨hgen, hW, hW0, hzip, hfroz⟩ := hreg m (Nat.lt_succ_self m) hndm hrdy
        set a := sampleStage (k, (p.cursor m).w, (p.cursor m).h)
        have ha_eq : sampleStage (k, st_m.1.2.1, st_m.2) = a := by rw [hw_m, hh_m]
        have hpath_eq : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
          (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)).symm
        have hd_eq : N42_1RecordOperations.mapCurve st_m.1.1 (Curve.ofRaw (PathMeasurable.raw a)) =
            a.path.map (p.cursor m).chart := by
          rw [hpath_eq]
          exact N42_1RecordOperations.mapCurve_eq hcont_m hFm (path_in_closure_half hgen)
        simp only [stepCode, hndm', Bool.false_eq_true, ↓reduceIte, hrdy', ha_eq, hd_eq,
          Cursor.step, hndm, hrdy, Cursor.activeStep]
        split_ifs with htop
        · have hq : st_m.1.2.2.2.join (a.path.map (p.cursor m).chart) =
              (p.cursor m).past.join (a.path.map (p.cursor m).chart) := by rw [hpast_m]
          exact ⟨recordCode_eq (c := (p.cursor m).complete a.path) hq hw_m rfl hFm, hw_m, rfl, hq, hh_m,
            fun h => Bool.noConfusion h⟩
        · obtain ⟨hzc, hzmaps, hze, _, _⟩ := hzip htop
          set t := a.life.toNNReal
          have hch_eq : ∀ z : N42_1ChartRead.K,
              N42_1RecordOperations.compCode (st_m.1.1, N42_1StageChartCode.chartCode a t) z =
              ((p.cursor m).chart ∘ a.zipChart t) z := fun z => by
            have hcc : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t w = a.zipChart t w :=
              fun w => N42_1StageChartCode.chartCode_eq hW hW0 t hzc hze w
            have hmaps_a : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t w ∈ closure half := fun w => by
              rw [hcc w]; exact hzmaps w.2
            rw [N42_1RecordOperations.compCode_eq hmaps_a z, hFm]
            exact congrArg (p.cursor m).chart (hcc z)
          have hact_eq : N62_4.activeCode k a st_m.2 t = a.active k (p.cursor m).h t := by
            rw [hh_m]; exact N62_4.activeCode_eq hW hW0
          have hq : st_m.1.2.2.2.join (a.path.map (p.cursor m).chart) =
              (p.cursor m).past.join (a.path.map (p.cursor m).chart) := by rw [hpast_m]
          have hw' : N42_1WordReads.rewordC a st_m.1.2.1 t = a.reword (p.cursor m).w t := by
            rw [hw_m]; exact N42_1WordReads.rewordC_eq hfroz t
          exact ⟨recordCode_eq (c := ⟨(p.cursor m).chart ∘ a.zipChart t, a.reword (p.cursor m).w t,
            a.active k (p.cursor m).h t, (p.cursor m).past.join (a.path.map (p.cursor m).chart), false⟩)
            hq hw' rfl hch_eq, hw', rfl, hq, hact_eq, fun _ => hch_eq⟩
      · -- Connect step!
        have hrdy' : ¬ st_m.1.2.1.ready := hw_m.symm ▸ hrdy
        simp only [stepCode, hndm', Bool.false_eq_true, ↓reduceIte, hrdy',
          Cursor.step, hndm, hrdy, Cursor.connect, hw_m]
        split_ifs with hE
        · have hd_eq : N42_1RecordOperations.mapCurve st_m.1.1 (alongRay p.side) =
              (alongRay p.side).map (p.cursor m).chart :=
            N42_1RecordOperations.mapCurve_eq hcont_m hFm (N7_3Base.alongRay_trace_subset p.side)
          have hq : st_m.1.2.2.2.join (N42_1RecordOperations.mapCurve st_m.1.1 (alongRay p.side)) =
              (p.cursor m).past.join ((alongRay p.side).map (p.cursor m).chart) := by rw [hpast_m, hd_eq]
          exact ⟨recordCode_eq (c := (p.cursor m).complete (alongRay p.side)) hq rfl rfl hFm, rfl, rfl, hq, hh_m,
            fun h => Bool.noConfusion h⟩
        · set x := connectX p.side (p.cursor m).w
          have hd_eq : N42_1RecordOperations.mapCurve st_m.1.1 (Curve.ofRaw (N42_1RecordOperations.rawLine x)) =
              (linePiece 0 x).map (p.cursor m).chart := by
            rw [N42_1RecordOperations.linePiece_eq]
            exact N42_1RecordOperations.mapCurve_eq hcont_m hFm (by
              rw [← N42_1RecordOperations.linePiece_eq, N4_1.trace_ofRaw]
              rintro _ ⟨u, rfl⟩; exact N4_5J.realPt_mem_closure _)
          have hch_eq : ∀ z : N42_1ChartRead.K,
              N42_1RecordOperations.compCode (st_m.1.1, N42_1RecordOperations.translateCode x) z =
              ((p.cursor m).chart ∘ translate x) z := fun z => by
            rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps x) z, hFm]
            rfl
          have hq : st_m.1.2.2.2.join (N42_1RecordOperations.mapCurve st_m.1.1
                (Curve.ofRaw (N42_1RecordOperations.rawLine x))) =
              (p.cursor m).past.join ((linePiece 0 x).map (p.cursor m).chart) := by rw [hpast_m, hd_eq]
          have hw' : N42_1RootCode.root k (p.cursor m).w x = (p.cursor m).w.atNewRoot k x :=
            N42_1UpdateExact.root_eq (hgeom m (Nat.le_succ m)).word_ok.1 k x
          have hh' : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) st_m.2 =
              pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) (p.cursor m).h := by rw [hh_m]
          exact ⟨recordCode_eq (c := ⟨(p.cursor m).chart ∘ translate x, (p.cursor m).w.atNewRoot k x,
            pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) (p.cursor m).h,
            (p.cursor m).past.join ((linePiece 0 x).map (p.cursor m).chart), false⟩)
            hq hw' rfl hch_eq, hw', rfl, hq, hh', fun _ => hch_eq⟩

end IGBlueprint.Lib.N7_3Geometry
