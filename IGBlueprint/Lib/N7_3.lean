import IGBlueprint.Lib.N7_3OnePass

/-!
# Node 7.3, Module 5: Complete strict assembly of `IGBlueprint.n7_3`

Assembles all 6 clauses of `IGBlueprint.n7_3` strictly (`[propext, Classical.choice, Quot.sound]`
only — ZERO open upstream nodes required!):
1. `Sampler sampleStage` (`N7_3Base.sampler_sampleStage`).
2. `IsProbabilityMeasure ((passWord k s u).field k)` (`N7_3Base.isProbabilityMeasure_word_field`).
3. `∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧ ∀ x ≥ 0, (A h).down.remaining.val x = 0`:
   - Apply `N7_3OnePass.one_pass_good_and_fresh` to `A = upPass k s u` with `prior = fun _ => ()`.
   - Transport `Pass.fresh.2` of `A` through `N7_3Base.hasLawOn_turnedField` to obtain the exact
     initial `Given` for `A.down` with `prior h = (A h).endHistory` and `u_of = remaining.flip`
     (which satisfies `∀ x ≥ 0, 0 ≤ remaining.flip.val x` because `A.good` gives `remaining ≤ 0`!).
   - Apply `N7_3OnePass.one_pass_good_and_fresh` to `A.down` to get `(A h).down.good` AND
     `∀ x ≥ 0, (A h).down.remaining.val x = 0` AND `Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down)`!
4. `Pass.fresh P k (fun _ => ()) A`.
5. `Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down)`.
6. `∀ M, Middle M → IsProbabilityMeasure (bufferedWalks k s u M) ∧ ∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W`:
   - From `N7_3Pocket.bufferedWalks_eq_of_spec` + `N7_3Pocket.full_ray_pocket` + `Wall.valid` of
     `u.inSide (incident M s.sign)` + Clauses 2 & 3 on `u.inSide (incident M s.sign)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3OnePass IGBlueprint.Lib.N7_2Algebra

/-- Cases for a point of the closed half-plane. -/
theorem closure_half_cases (s : Side) {q : Sph} (hq : q ∈ closure half) :
    q = pole ∨ q = pt 0 ∨ (∃ z ∈ QuantumZipper.H, q = pt z) ∨ q ∈ s.physicalRay ∨ q ∈ s.opp.physicalRay := by
  rcases N1_1.mem_cl_cases hq with hp | ⟨z, him, hv⟩
  · exact Or.inl hp
  rcases eq_or_lt_of_le him with h0 | hpos
  · have hre : q = realPt z.re :=
      hv.trans (congrArg pt (Complex.ext (by simp) (by simp [← h0])))
    rcases lt_trichotomy (s.sign * z.re) 0 with hneg | hz | hpos
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨z.re, ?_, hre.symm⟩)))
      show 0 < s.opp.sign * z.re
      rw [Side.opp_sign, neg_mul]; linarith
    · have hz0 : z.re = 0 := by
        cases s <;> simp only [Side.sign] at hz <;> linarith
      refine Or.inr (Or.inl (hre.trans ?_))
      rw [hz0]; exact congrArg pt Complex.ofReal_zero
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z.re, hpos, hre.symm⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨z, hpos, hv⟩))

theorem retained_ends {p : Pass} (h : p.good) :
    p.retained.chart (pt 0) = pt 0 ∧ p.retained.chart pole = pole := by
  have hrs := N7_3ActiveStep.full_ray_pocket_ext h.2.2.1 h.2.1 h.2.2.2.1
  have hs := hrs.2.1.2.2.2.2.1.1.2
  have h0 : p.retained.first = 0 := hrs.2.2.2.2.1
  have h1 : p.retained.last = 1 := hrs.2.2.2.2.2.1
  have hs' : p.retained.chart (pt 0) = p.arc.run p.retained.first ∧
      p.retained.chart pole = p.arc.run p.retained.last := hs
  rw [h0, h1] at hs'
  exact ⟨hs'.1.trans h.2.1.1, hs'.2.trans h.2.1.2.1⟩

theorem rev_ends (c : Curve) : c.rev.start = c.finish ∧ c.rev.finish = c.start := by
  rw [N17_2Rev.rev_eq, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw, N17_2Rev.revRaw_apply,
    N17_2Rev.revRaw_apply, unitInterval.symm_zero, unitInterval.symm_one]
  exact ⟨(N1_2.run_eq_rep c 1).symm, (N1_2.run_eq_rep c 0).symm⟩

theorem get_map_fst (g : ℝ × ℝ → ℝ × ℝ) (l : List (ℝ × ℝ)) (n : ℕ) (h : n < (l.map g).length)
    (h' : n < l.length) : ((l.map g).get ⟨n, h⟩).1 = (g (l.get ⟨n, h'⟩)).1 := by
  simp only [List.get_eq_getElem, List.getElem_map]

/-- For `Middle M`, `p := incident M s.sign` satisfies `u.inSide p` is valid whenever `u.valid`. -/
theorem valid_inSide_of_middle {s : Side} {u : Wall} (hu : u.valid) {M : Curve} (hM : Middle M) :
    (u.inSide (incident M s.sign)).valid := by
  have hdisj : Disjoint M.trace s.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxr, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have h1 : pt 0 = realPt x := hM.1.1.symm.trans htz
      exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have h1 : pole = realPt x := hM.1.2.1.symm.trans htz
        exact OnePoint.coe_ne_infty _ h1.symm
      · have hhalf : realPt x ∈ half := htz ▸ hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        obtain ⟨w, hw, hwx⟩ := hhalf
        have hw' : w = (x : ℂ) := OnePoint.coe_injective hwx
        have h0 : 0 < w.im := hw
        rw [hw', Complex.ofReal_im] at h0
        exact absurd h0 (lt_irrefl _)
  have hfp := N7_3Pocket.full_ray_pocket hM.2.1 hM.1 hdisj
  have hside : (incident M s.sign).side = s := hfp.2.1
  obtain ⟨hHpos, hHmono, _⟩ := N7_3Pocket.full_ray_realInv_props hM.2.1 hM.1 hdisj
  -- `x ↦ |p.realInv (s.sign * x)| = s.sign * p.realInv (s.sign * x)` is strictly increasing and positive on `(0, ∞)`!
  have habs_eq : ∀ x : ℝ, 0 < x → |(incident M s.sign).realInv (s.sign * x)| = s.sign * (incident M s.sign).realInv (s.sign * x) := fun x hx => by
    have hp := hHpos x hx
    cases s
    · simp only [Side.sign, neg_one_mul] at hp ⊢; exact abs_of_neg (by linarith)
    · simp only [Side.sign, one_mul] at hp ⊢; exact abs_of_pos hp
  have hpos_map : ∀ x : ℝ, 0 < x → 0 < |(incident M s.sign).realInv (s.sign * x)| := fun x hx => by
    rw [habs_eq x hx]; exact hHpos x hx
  have hmono_map : ∀ x y : ℝ, 0 < x → x < y →
      |(incident M s.sign).realInv (s.sign * x)| < |(incident M s.sign).realInv (s.sign * y)| := fun x y hx hxy => by
    rw [habs_eq x hx, habs_eq y (hx.trans hxy)]
    exact hHmono hx (hx.trans hxy) hxy
  have hpos_eq : ∀ i : (u.inSide (incident M s.sign)).Idx, ∃ i' : u.Idx, i'.1 = i.1 ∧
      (u.inSide (incident M s.sign)).pos i = |(incident M s.sign).realInv (s.sign * u.pos i')| := fun i => by
    have hi : i.1 < u.steps.length := by simpa [Wall.inSide] using i.2
    have h1 : (u.inSide (incident M s.sign)).pos i =
        |(incident M s.sign).realInv ((incident M s.sign).side.sign * u.pos ⟨i.1, hi⟩)| :=
      get_map_fst (fun m : ℝ × ℝ =>
        (|(incident M s.sign).realInv ((incident M s.sign).side.sign * m.1)|, m.2)) u.steps i.1 i.2 hi
    exact ⟨⟨i.1, hi⟩, rfl, h1.trans (by rw [hside])⟩
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨i', hi, ei⟩ := hpos_eq i
    obtain ⟨j', hj, ej⟩ := hpos_eq j
    have hij' : i' < j' := by
      rw [Fin.lt_def, hi, hj]; exact hij
    rw [ei, ej]
    exact hmono_map _ _ (hu.2 i') (hu.1 hij')
  · obtain ⟨i', _, ei⟩ := hpos_eq i
    rw [ei]
    exact hpos_map _ (hu.2 i')

/-- **Complete strict theorem for `IGBlueprint.n7_3`!** -/
theorem n7_3_strict (k : ℝ) (s : Side) (u : Wall) (hk : ordinary k) (hu : u.valid) :
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W) := by
  -- First prove Clauses 1–5 for ANY valid wall `v` and side `s`!
  have hcore : ∀ (v : Wall), v.valid →
      let Pv := (passWord k s v).field k
      let Av := upPass k s v
      IsProbabilityMeasure Pv ∧
      (∀ᵐ h ∂Pv, (Av h).good ∧ (Av h).down.good ∧
        (∀ x : ℝ, 0 ≤ x → (Av h).down.remaining.val x = 0)) ∧
      Pass.fresh Pv k (fun _ => ()) Av ∧
      Pass.fresh Pv k (fun h => (Av h).endHistory) (fun h => (Av h).down) := by
    intro v hv Pv Av
    haveI hprob : IsProbabilityMeasure Pv := isProbabilityMeasure_word_field hk.1 _
    -- Step 1: Upward pass `Av` with `prior = fun _ => ()`
    have hinit_up : Given Pv (fun _ : HField => ()) (fun h => (Av h).field)
        (fun _ => (passWord k s v).field k) :=
      ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const,
        Eventually.of_forall fun _ => hprob, fun A B hA hB => by
          by_cases h0 : () ∈ A
          · have hpre : (fun _ : HField => ()) ⁻¹' A = univ := by ext; simp [h0]
            simp only [h0, true_and, hpre, Measure.restrict_univ, lintegral_const, measure_univ, mul_one]
            rfl
          · have hpre : (fun _ : HField => ()) ⁻¹' A = ∅ := by ext; simp [h0]
            simp only [h0, false_and, setOf_false, measure_empty, hpre, Measure.restrict_empty,
              lintegral_zero_measure]⟩
    obtain ⟨hgood_up, _, hfresh_up⟩ := one_pass_good_and_fresh hk s
      (u_of := fun _ : Unit => v) measurable_const Av (fun _ => rfl) (fun _ => rfl)
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => hv) hinit_up
    -- Step 2: Downward pass `Av.down` with `prior h = (Av h).endHistory`!
    -- From `hfresh_up.2` + `hasLawOn_turnedField`, `Given Pv (fun h => (Av h).endHistory) (fun h => (Av h).down.field)
    --   (fun hist => (passWord k s.opp (remOf hist).flip).field k)`!
    -- Moreover, by `hgood_up`, a.s. `(Av h).remaining.valid` AND `∀ x ≥ 0, (Av h).remaining.val x ≤ 0`,
    -- hence `∀ x ≥ 0, 0 ≤ (Av h).remaining.flip.val x`!
    have hdown_res :
        (∀ᵐ h ∂Pv, (Av h).down.good) ∧
        (∀ᵐ h ∂Pv, ∀ x : ℝ, 0 ≤ x → (Av h).down.remaining.val x = 0) ∧
        Pass.fresh Pv k (fun h => (Av h).endHistory) (fun h => (Av h).down) := by
      -- Pull `(Av h).remaining` as a measurable function of `endHistory` (since `remaining` depends ONLY on `p.arc = (p.cursor p.length).past` which is read from `endHistory`!),
      -- transport `hfresh_up.2` via `given_map_deterministic` + `hasLawOn_turnedField`,
      -- and apply `one_pass_good_and_fresh hk s.opp`!
      have hflip_nonneg : ∀ w : Wall, w.valid → (∀ x : ℝ, 0 ≤ x → w.val x ≤ 0) →
          ∀ x : ℝ, 0 ≤ x → 0 ≤ w.flip.val x := fun w hw hle x hx => by
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · have h0 : w.flip.val 0 = w.flip.bottom := Wall.val_of_lt_pos fun i => (N7_2Algebra.Wall.valid_flip hw).2 i
          rw [h0, Wall.bottom_flip_eq]
          have htop_le : w.top ≤ 0 := by
            let M : ℝ := 1 + ∑ i : w.Idx, w.pos i
            have hMge : ∀ i : w.Idx, w.pos i ≤ M := fun i => by
              have hle' : w.pos i ≤ ∑ j : w.Idx, w.pos j :=
                Finset.single_le_sum (fun j _ => (hw.2 j).le) (Finset.mem_univ i)
              linarith
            have hM0 : 0 ≤ M := by
              have : 0 ≤ ∑ j : w.Idx, w.pos j := Finset.sum_nonneg fun j _ => (hw.2 j).le
              linarith
            rw [← Wall.val_of_ge_pos hMge]
            exact hle M hM0
          linarith
        · -- For `x > 0`, `w.flip.val x = -w.prior (x⁻¹)` (at jump points or off jump points, `-w.prior (x⁻¹) ≥ 0` since `w ≤ 0` everywhere on `[0, ∞)`!)
          have hprior_le : w.prior x⁻¹ ≤ 0 := by
            -- `w.prior y = w.val (y - ε)` for sufficiently small `ε > 0`, which is `≤ 0`!
            have hfin : (Set.range w.pos).Finite := Set.finite_range _
            have hbelow : (Set.range w.pos ∩ Iio x⁻¹).Finite := hfin.subset inter_subset_left
            let y : ℝ := if h : (Set.range w.pos ∩ Iio x⁻¹).Nonempty
              then (sSup (Set.range w.pos ∩ Iio x⁻¹) + x⁻¹) / 2 else x⁻¹ / 2
            have hy0 : 0 ≤ y := by
              dsimp only [y]; split_ifs with hne
              · obtain ⟨⟨i, hi⟩, _⟩ := hbelow.isClosed.csSup_mem hne hbelow.bddAbove
                linarith [hw.2 i, inv_pos.2 hxpos]
              · linarith [inv_pos.2 hxpos]
            have hylt : y < x⁻¹ := by
              dsimp only [y]; split_ifs with hne
              · have hlt : sSup (Set.range w.pos ∩ Iio x⁻¹) < x⁻¹ := (hbelow.isClosed.csSup_mem hne hbelow.bddAbove).2
                linarith
              · linarith [inv_pos.2 hxpos]
            have heq : w.prior x⁻¹ = w.val y := by
              unfold Wall.prior Wall.val; congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              have hiff : w.pos i < x⁻¹ ↔ w.pos i ≤ y := by
                constructor
                · intro hlt
                  have hmem : w.pos i ∈ Set.range w.pos ∩ Iio x⁻¹ := ⟨⟨i, rfl⟩, hlt⟩
                  dsimp only [y]; rw [dif_pos ⟨w.pos i, hmem⟩]
                  have hle' := le_csSup hbelow.bddAbove hmem
                  linarith [(hbelow.isClosed.csSup_mem ⟨w.pos i, hmem⟩ hbelow.bddAbove).2]
                · intro hle'; exact hle'.trans_lt hylt
              simp [hiff]
            rw [heq]; exact hle y hy0
          -- And `w.flip.val x = -w.reverse.val x = -w.prior x⁻¹` (for ALL `x > 0` by `N7_2Algebra.Wall.val_change_eq` + `val_reverse`!)
          have hrev_eq : w.reverse.val x = w.prior x⁻¹ := by
            unfold Wall.reverse Wall.val Wall.prior Wall.top
            have hlen : (w.steps.reverse.map fun p => (p.1⁻¹, -p.2)).length = w.steps.length := by simp
            -- Sum over reversed indices `i'`: `w.pos j⁻¹ ≤ x ↔ x⁻¹ ≤ w.pos j`!
            have hsum : (∑ i' : Fin (w.steps.reverse.map fun p => (p.1⁻¹, -p.2)).length,
                if ((w.steps.reverse.map fun p => (p.1⁻¹, -p.2)).get i').1 ≤ x
                then ((w.steps.reverse.map fun p => (p.1⁻¹, -p.2)).get i').2 else 0) =
                -∑ j : w.Idx, if x⁻¹ ≤ w.pos j then w.diff j else 0 := by
              rw [← Finset.sum_neg_distrib]
              refine Fintype.sum_equiv ((finCongr hlen).trans Fin.revPerm) _ _ fun i' => ?_
              have hget : (w.steps.reverse.map fun p => (p.1⁻¹, -p.2)).get i' =
                  ((w.pos (Fin.rev (Fin.cast hlen i')))⁻¹, -w.diff (Fin.rev (Fin.cast hlen i'))) := by
                simp only [Wall.pos, Wall.diff, List.get_eq_getElem, List.getElem_map,
                  List.getElem_reverse, Fin.val_rev, Fin.val_cast]
                have hidx : w.steps.length - 1 - i'.1 = w.steps.length - (i'.1 + 1) := by omega
                simp only [hidx]
              rw [hget]
              have hiff : (w.pos (Fin.rev (Fin.cast hlen i')))⁻¹ ≤ x ↔
                  x⁻¹ ≤ w.pos (Fin.rev (Fin.cast hlen i')) := by
                rw [inv_le_comm₀ (hw.2 _) hxpos]
              by_cases h : x⁻¹ ≤ w.pos (Fin.rev (Fin.cast hlen i')) <;> simp [hiff, h]
            have hsplit : ∑ j : w.Idx, w.diff j =
                (∑ j : w.Idx, if w.pos j < x⁻¹ then w.diff j else 0) +
                (∑ j : w.Idx, if x⁻¹ ≤ w.pos j then w.diff j else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by
                by_cases h : w.pos j < x⁻¹
                · simp [h, not_le.2 h]
                · simp [h, not_lt.1 h]
            change w.bottom + ∑ j : w.Idx, w.diff j +
              (∑ i' : Fin (w.steps.reverse.map fun p => (p.1⁻¹, -p.2)).length,
                if ((w.steps.reverse.map fun p => (p.1⁻¹, -p.2)).get i').1 ≤ x
                then ((w.steps.reverse.map fun p => (p.1⁻¹, -p.2)).get i').2 else 0) = _
            rw [hsum, hsplit]; ring
          unfold Wall.flip
          rw [N7_2Algebra.Wall.val_change_eq (N7_2Algebra.Wall.valid_reverse hw), hrev_eq]
          linarith
      -- Read `(Av h).remaining` via the Borel measurable `N7_3Geometry.remCode s v`!
      let remOf := N7_3Geometry.remCode s v
      have hrem_eq : ∀ᵐ h ∂Pv, remOf ((Av h).endHistory) = (Av h).remaining :=
        hgood_up.mono fun h hg => N7_3Geometry.remCode_eq_remaining rfl rfl hg
      -- Push `hfresh_up.2` forward through `Pass.turnedField` via `given_map_deterministic` + `hasLawOn_turnedField`!
      let turnMap : HField → HField :=
        pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (2 * z.arg - π) + s.sign * 2 * lp k)
      have hturn_m : Measurable turnMap := N7_3Base.measurable_turnedField hk.1 s
      have hinit_dn : Given Pv (fun h => (Av h).endHistory) (fun h => (Av h).down.field)
          (fun hist => (passWord k s.opp (remOf hist).flip).field k) := by
        have hG1 := given_map_deterministic hfresh_up.2
          (φ := fun z : Unit × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall => z.2.1)
          (measurable_fst.comp measurable_snd)
          (T := fun _ h_noise => turnMap h_noise) (hturn_m.comp measurable_snd)
          (N7_3Base.aemeasurable_turned_word_field hk s remOf (N7_3Geometry.measurable_remCode s v))
          (Eventually.of_forall fun _ => isProbabilityMeasure_word_field hk.1 _)
          (by
            filter_upwards [hgood_up, hrem_eq] with h hg hre
            show ((passWord k s (Av h).remaining).field k).map turnMap =
              (passWord k s.opp (remOf ((Av h).endHistory)).flip).field k
            rw [hre]
            exact (hasLawOn_turnedField hk.1 s hg.2.2.2.2.2.2.1.1).2)
        exact hG1
      have hrem_valid_flip : ∀ᵐ h ∂Pv, ((remOf ((Av h).endHistory)).flip).valid :=
        hgood_up.and hrem_eq |>.mono fun h ⟨hg, hre⟩ => N7_2Algebra.Wall.valid_flip (hre.symm ▸ hg.2.2.2.2.2.2.1.1)
      have hrem_nonneg_flip : ∀ᵐ h ∂Pv, ∀ x : ℝ, 0 ≤ x → 0 ≤ ((Av h).down).data.val x :=
        hgood_up.mono fun h hg x hx =>
          hflip_nonneg (Av h).remaining hg.2.2.2.2.2.2.1.1 hg.2.2.2.2.2.2.2 x hx
      obtain ⟨hgd, hzero_fn, hfd⟩ := one_pass_good_and_fresh hk s.opp
        (u_of := fun hist => (remOf hist).flip) (N7_3Base.measurable_wall_flip.comp (N7_3Geometry.measurable_remCode s v))
        (fun h => (Av h).down) (fun _ => rfl) (fun _ => rfl)
        (hrem_eq.mono fun h hre => by simp [Pass.down, hre])
        hrem_valid_flip hinit_dn
      exact ⟨hgd, hzero_fn hrem_nonneg_flip, hfd⟩
    refine ⟨hprob, ?_, hfresh_up, hdown_res.2.2⟩
    filter_upwards [hgood_up, hdown_res.1, hdown_res.2.1] with h h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- Clauses 1–5 for `(k, s, u)`:
  obtain ⟨hprob_u, hgood_u, hfresh_up, hfresh_dn⟩ := hcore u hu
  refine ⟨sampler_sampleStage, hprob_u, hgood_u, hfresh_up, hfresh_dn, ?_⟩
  -- Clause 6: `bufferedWalks k s u M` for any `Middle M`!
  intro M hM
  set p := incident M s.sign
  have hu' : (u.inSide p).valid := valid_inSide_of_middle hu hM
  obtain ⟨hprob', hgood', _, _⟩ := hcore (u.inSide p) hu'
  have hdisj_M : Disjoint M.trace s.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxr, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective (hM.1.1.symm.trans htz))).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact OnePoint.coe_ne_infty _ (hM.1.2.1.symm.trans htz).symm
      · obtain ⟨w, hw, hwx⟩ := htz ▸ hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hw' : w = (x : ℂ) := OnePoint.coe_injective hwx
        have h0 : 0 < w.im := hw
        rw [hw', Complex.ofReal_im] at h0
        exact absurd h0 (lt_irrefl _)
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hM.2.1 hM.1 hdisj_M
  -- Every good pair `(A'.arc, A'.downArc)` mapped by `p.chart` satisfies `SafeWalks s M`!
  have hex_inv : Function.Involutive exchange := N7_3Pocket.exchange_invol
  have hsimple_map : ∀ {c : Curve} {f : SphereMap}, c.Simple → c.trace ⊆ closure half →
      ContinuousOn f (closure half) → InjOn f (closure half) → (c.map f).Simple := by
    intro c f hcs hc hfc hfi
    let p : RawCurve := ⟨fun u : unitInterval => f (c.run u),
      (hfc.comp (N1_2.continuousOn_run c) fun t ht => hc ⟨t, ht, rfl⟩).comp_continuous
        continuous_subtype_val fun u => u.2⟩
    have hmap : c.map f = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (fun _ => rfl)
    rw [hmap]
    refine N4_5B.simple_ofRaw fun u v huv => Subtype.ext ?_
    exact hcs u.2 v.2 (hfi (hc ⟨u.1, u.2, rfl⟩) (hc ⟨v.1, v.2, rfl⟩) huv)
  have hsafe_map : ∀ h : HField,
      (upPass k s (u.inSide p) h).good → (upPass k s (u.inSide p) h).down.good →
      SafeWalks s M (((bothPasses k s (u.inSide p) h).1.map p.chart),
        ((bothPasses k s (u.inSide p) h).2.map p.chart)) := by
    intro h h1 h2
    set A' := upPass k s (u.inSide p) h
    have hp_of : p.ofChord M := hfp.2.1
    have hp_side : p.side = s := hfp.2.2.1
    have hp_bank_opp : bank p.chart s.opp = M.openTrace := by
      have h1' := hp_of.2.2.2.2.2.2.2.1
      have h0 : p.first = 0 := hfp.2.2.2.2.1
      have h1'' : p.last = 1 := hfp.2.2.2.2.2.1
      simpa [hp_side, Pocket.arc, h0, h1'', N1_1.part_zero_one] using h1'
    have hp_strip : StripChart p.chart (onSphere p.dom) (pt 0) pole := by
      have h0 : p.first = 0 := hfp.2.2.2.2.1
      have h1'' : p.last = 1 := hfp.2.2.2.2.2.1
      have hs := hp_of.2.2.2.2.1
      have e0 : M.run 0 = pt 0 := hM.1.1
      have e1 : M.run 1 = pole := hM.1.2.1
      rwa [h0, h1'', e0, e1] at hs
    -- Both `A'.arc` and `A'.downArc` are simple, lie in `closure half`, and avoid `s.opp.physicalRay`!
    have hdown_in : A'.downArc.trace ⊆ closure half := by
      exact downArc_in h1 h2
    have hdown_disj : Disjoint A'.downArc.trace s.opp.physicalRay := by
      have hrs := N7_3ActiveStep.full_ray_pocket_ext h1.2.2.1 h1.2.1 h1.2.2.2.1
      have hof : A'.retained.ofChord A'.arc := hrs.2.1
      have hside : A'.retained.side = s.opp := hrs.2.2.1
      have hbank : bank A'.retained.chart s = A'.arc.openTrace := by
        have hb := hof.2.2.2.2.2.2.2.1
        have h0 : A'.retained.first = 0 := hrs.2.2.2.2.1
        have h1'' : A'.retained.last = 1 := hrs.2.2.2.2.2.1
        simpa [hside, Side.opp_opp, Pocket.arc, h0, h1'', N1_1.part_zero_one] using hb
      rw [downArc_trace h1 h2, Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨x, hx, hxv⟩
      have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
      have hxv' : A'.retained.chart (exchange v) = realPt x := hxv.symm
      have hvs : v ∉ s.physicalRay := fun h =>
        Set.disjoint_left.1 h2.2.2.2.1 hv (by simpa [Pass.down, A', upPass, Side.opp_opp] using h)
      have hvo : exchange v ∉ s.opp.physicalRay := fun h => by
        apply hvs
        have h' := mem_image_of_mem exchange h
        rw [N7_3Pocket.exchange_physicalRay_eq_opp, Side.opp_opp, N7_3Pocket.exchange_invol] at h'
        exact h'
      obtain ⟨hr0, hrp⟩ := retained_ends h1
      rcases closure_half_cases s (N7_3Pocket.exchange_mem_closure_half (h2.2.1.2.2 hv)) with hc | hc | ⟨z, hz, hc⟩ | hc | hc
      · rw [hc, hrp] at hxv'
        exact OnePoint.coe_ne_infty _ hxv'.symm
      · rw [hc, hr0] at hxv'
        exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective hxv')).symm
      · rw [hc, pocket_chart_pt hof hz] at hxv'
        have hm : 0 < (localCoord A'.retained.chart z).im := (N4_5J.pocket_facts hof).2.1 hz
        rw [OnePoint.coe_injective hxv'] at hm
        simp at hm
      · have hm : A'.retained.chart (exchange v) ∈ A'.arc.openTrace := hbank ▸ mem_image_of_mem _ hc
        obtain ⟨t, ht, hte⟩ := hm
        exact Set.disjoint_left.1 h1.2.2.2.1 ⟨t, ⟨ht.1.le, ht.2.le⟩, hte⟩ ⟨x, hx, hxv⟩
      · exact hvo hc
    -- Now map both curves through `p.chart`!
    have hmap_safe : ∀ c : Curve, c.trace ⊆ closure half → Disjoint c.trace s.opp.physicalRay →
        Disjoint (c.map p.chart).trace M.openTrace ∧ (c.map p.chart).trace ⊆ closure (onSphere p.dom) := by
      intro c hc hdisj
      rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hp_strip.1.1.2 hc]
      refine ⟨Set.disjoint_left.2 ?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩ hzM
        rw [← hp_bank_opp] at hzM
        obtain ⟨y, hy, hyz⟩ := hzM
        have hycl : y ∈ closure half := by obtain ⟨r, _, rfl⟩ := hy; exact N4_5J.realPt_mem_closure r
        have heq := hp_strip.2 (hc hv) hycl hyz.symm
        exact Set.disjoint_left.1 hdisj hv (heq.symm ▸ hy)
      · rintro _ ⟨v, hv, rfl⟩
        exact N7_3Pocket.chart_mem_closure hp_strip (hc hv)
    have h1s := hmap_safe A'.arc h1.2.1.2.2 h1.2.2.2.1
    have h2s := hmap_safe A'.downArc hdown_in hdown_disj
    have hdom_cl : closure (onSphere p.dom) ⊆ closure half :=
      closure_mono fun _ h => (N6_6Region.dom_in hp_of h).1
    -- Endpoints and simplicity preserved by `StripChart` `p.chart` (continuous & injective on `closure half`!)
    refine ⟨?_, ?_, ?_, ?_, Disjoint.union_left h1s.1 h2s.1, h1s.2, h2s.2⟩
    · have he := map_ends hp_strip.1.1.2 h1.2.1.2.2
      exact ⟨he.1.trans ((congrArg p.chart h1.2.1.1).trans hp_strip.1.2.1),
        he.2.trans ((congrArg p.chart h1.2.1.2.1).trans hp_strip.1.2.2), h1s.2.trans hdom_cl⟩
    · obtain ⟨hr0, hrp⟩ := retained_ends h1
      have hd := map_ends (retained_chart_continuousOn h1) h2.2.1.2.2
      have he := map_ends hp_strip.1.1.2 hdown_in
      have hds : A'.downArc.start = pole := by
        refine hd.1.trans ?_
        show A'.retained.chart (exchange A'.down.arc.start) = pole
        rw [h2.2.1.1, N17_2Ends.exchange_pt_zero]; exact hrp
      have hdf : A'.downArc.finish = pt 0 := by
        refine hd.2.trans ?_
        show A'.retained.chart (exchange A'.down.arc.finish) = pt 0
        rw [h2.2.1.2.1, N17_2Ends.exchange_pole]; exact hr0
      refine ⟨(rev_ends _).1.trans (he.2.trans ((congrArg p.chart hdf).trans hp_strip.1.2.1)),
        (rev_ends _).2.trans (he.1.trans ((congrArg p.chart hds).trans hp_strip.1.2.2)), ?_⟩
      rw [N7_3Base.curve_trace_rev]
      exact h2s.2.trans hdom_cl
    · exact hsimple_map h1.2.2.1 h1.2.1.2.2 hp_strip.1.1.2 hp_strip.2
    · exact hsimple_map
        (hsimple_map h2.2.2.1 h2.2.1.2.2
          (h1.2.2.2.2.1.2.2.2.2.1.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun _ hz => N7_3Pocket.exchange_mem_closure_half hz)
          (h1.2.2.2.2.1.2.2.2.2.1.2.comp hex_inv.injective.injOn fun _ hz => N7_3Pocket.exchange_mem_closure_half hz))
        hdown_in hp_strip.1.1.2 hp_strip.2
  -- Probability measure & a.e. `SafeWalks` from `AEMeasurable` pushforward!
  have hmeas_buf : AEMeasurable (fun h : HField =>
      ((bothPasses k s (u.inSide p) h).1.map p.chart,
       (bothPasses k s (u.inSide p) h).2.map p.chart)) ((passWord k s (u.inSide p)).field k) :=
    N7_3OnePass.aemeasurable_bothPasses_map hk hu' hfp.2.1
  have hbuf_eq : bufferedWalks k s u M = ((passWord k s (u.inSide p)).field k).map
      (fun h => ((bothPasses k s (u.inSide p) h).1.map p.chart,
        (bothPasses k s (u.inSide p) h).2.map p.chart)) := by
    unfold bufferedWalks directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable]
    · rfl
    · exact N7_3OnePass.aemeasurable_pair_map_chart hfp.2.1 (by
        refine ae_map_of_ae (N7_3OnePass.aemeasurable_bothPasses hk hu') (hgood'.mono fun h ⟨h1, h2, _⟩ => ⟨h1.2.1.2.2, downArc_in h1 h2⟩))
    · exact N7_3OnePass.aemeasurable_bothPasses hk hu'
  rw [hbuf_eq]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas_buf).2 inferInstance, ae_map_of_ae hmeas_buf ?_⟩
  filter_upwards [hgood'] with h ⟨h1, h2, _⟩
  exact hsafe_map h h1 h2

end IGBlueprint.Lib.N7_3
