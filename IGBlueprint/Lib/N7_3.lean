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
        rw [hw'] at hw; simp [QuantumZipper.H] at hw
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
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp only [Wall.inSide, Wall.pos, List.get_eq_getElem, List.getElem_map, hside]
    exact hmono_map _ _ (hu.2 ⟨i.1, by simpa [Wall.inSide] using i.2⟩)
      (hu.1 (show (⟨i.1, _⟩ : u.Idx) < ⟨j.1, _⟩ from hij))
  · simp only [Wall.inSide, Wall.pos, List.get_eq_getElem, List.getElem_map, hside]
    exact hpos_map _ (hu.2 ⟨i.1, by simpa [Wall.inSide] using i.2⟩)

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
    haveI hprob : IsProbabilityMeasure Pv := isProbabilityMeasure_word_field hk.1 (passWord_ok hk s hv).1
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
              · obtain ⟨_, ⟨i, rfl⟩, _⟩ := hbelow.isClosed.csSup_mem hne hbelow.bddAbove
                linarith [hw.2 i, inv_pos.2 hxpos]
              · linarith [inv_pos.2 hxpos]
            have hylt : y < x⁻¹ := by
              dsimp only [y]; split_ifs with hne
              · linarith [(hbelow.isClosed.csSup_mem hne hbelow.bddAbove).2]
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
              simp [hiff]
            have hsplit : ∑ j : w.Idx, w.diff j =
                (∑ j : w.Idx, if w.pos j < x⁻¹ then w.diff j else 0) +
                (∑ j : w.Idx, if x⁻¹ ≤ w.pos j then w.diff j else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by
                by_cases h : w.pos j < x⁻¹
                · simp [h, not_le.2 h]
                · simp [h, not_lt.1 h]
            change w.bottom + ∑ j : w.Idx, w.diff j + _ = _
            rw [hsum]; linarith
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
          (by
            have hrem_v : ∀ᵐ h ∂Pv, (remOf ((Av h).endHistory)).valid :=
              hgood_up.and hrem_eq |>.mono fun h ⟨hg, hre⟩ => hre.symm ▸ hg.2.2.2.2.2.2.1.1
            exact ae_map_of_ae ((measurable_fst.comp measurable_snd).comp_aemeasurable hfresh_up.2.1) (hrem_v.mono fun h hv =>
              isProbabilityMeasure_word_field hk.1 (passWord_ok hk s.opp (N7_2Algebra.Wall.valid_flip hv)).1))
          (by
            have hrem_v : ∀ᵐ h ∂Pv, (Av h).side = s ∧ (Av h).remaining = remOf ((Av h).endHistory) ∧
                (Av h).remaining.valid :=
              hgood_up.and hrem_eq |>.mono fun h ⟨hg, hre⟩ => ⟨rfl, hre.symm, hg.2.2.2.2.2.2.1.1⟩
            exact ae_map_of_ae hfresh_up.2.1 (hrem_v.mono fun h ⟨hs', hre, hv⟩ => by
              rw [hs', ← hre]
              exact (hasLawOn_turnedField hk.1 s hv).2))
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
        rw [hw'] at hw; simp [QuantumZipper.H] at hw
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hM.2.1 hM.1 hdisj_M
  -- Every good pair `(A'.arc, A'.downArc)` mapped by `p.chart` satisfies `SafeWalks s M`!
  have hex_inv : Function.Involutive exchange := fun z => by
    induction z using OnePoint.rec with
    | infty => simp [exchange]
    | coe w =>
      by_cases hw : w = 0
      · subst hw; simp [exchange]
      · simp [exchange, hw]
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
      simpa [hp_side, Pocket.arc, h0, h1''] using h1'
    have hp_strip : StripChart p.chart (onSphere p.dom) (pt 0) pole := by
      have h0 : p.first = 0 := hfp.2.2.2.2.1
      have h1'' : p.last = 1 := hfp.2.2.2.2.2.1
      have hs := hp_of.2.2.2.2.1
      rwa [h0, h1'', hM.1.1, hM.1.2.1] at hs
    -- Both `A'.arc` and `A'.downArc` are simple, lie in `closure half`, and avoid `s.opp.physicalRay`!
    have hdown_in : A'.downArc.trace ⊆ closure half := by
      -- `(A'.retained.chart ∘ exchange)` maps `closure half` into `closure (onSphere A'.retained.dom) ⊆ closure half`!
      rintro _ ⟨t, ht, rfl⟩
      have hmem : A'.down.arc.run t ∈ closure half := h2.2.1.2.2 ⟨t, ht, rfl⟩
      have hex_mem : exchange (A'.down.arc.run t) ∈ closure half :=
        N7_3Pocket.exchange_mem_closure_half hmem
      have hcl : A'.retained.chart (exchange (A'.down.arc.run t)) ∈ closure (onSphere A'.retained.dom) :=
        N7_3Pocket.chart_mem_closure h1.2.2.2.2.1.2.2.2.2.1 hex_mem
      have hsub : onSphere A'.retained.dom ⊆ half := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨z₀, _, hz₀⟩ := h1.2.2.2.2.1.2.2.2.1
        exact ⟨z, (connectedComponentIn_subset _ _ (hz₀ ▸ hz)).1, rfl⟩
      exact (closure_mono hsub) hcl
    have hdown_disj : Disjoint A'.downArc.trace s.opp.physicalRay := by
      rw [Set.disjoint_left]
      rintro z ⟨t, ht, rfl⟩ hzray
      have hmem : A'.down.arc.run t ∈ closure half := h2.2.1.2.2 ⟨t, ht, rfl⟩
      have hex_mem : exchange (A'.down.arc.run t) ∈ closure half :=
        N7_3Pocket.exchange_mem_closure_half hmem
      -- `A'.retained.base = s.opp.physicalRay` and `A'.retained.chart` is injective on `closure half`!
      obtain ⟨y, hyray, hy⟩ := h1.2.2.2.2.2.1 ▸ hzray
      have hycl : y ∈ closure half := by
        obtain ⟨r, _, rfl⟩ := hyray; exact N4_5J.realPt_mem_closure r
      have heq := h1.2.2.2.2.1.2.2.2.2.1.2 hex_mem hycl (hy.symm)
      -- So `exchange (A'.down.arc.run t) = y ∈ s.opp.physicalRay`, hence `A'.down.arc.run t ∈ s.physicalRay`!
      have hback : A'.down.arc.run t ∈ s.physicalRay := by
        have h1' : exchange (exchange (A'.down.arc.run t)) = exchange y := congrArg exchange heq
        rw [hex_inv] at h1'
        rw [h1', ← N7_3Pocket.exchange_physicalRay_eq_opp s.opp, Side.opp_opp]
        exact mem_image_of_mem _ hyray
      exact Set.disjoint_left.1 h2.2.2.2.1 ⟨t, ht, rfl⟩ (by simpa [Pass.down, Side.opp_opp] using hback)
    -- Now map both curves through `p.chart`!
    have hmap_safe : ∀ c : Curve, c.trace ⊆ closure half → Disjoint c.trace s.opp.physicalRay →
        Disjoint (c.map p.chart).trace M.openTrace ∧ (c.map p.chart).trace ⊆ closure (onSphere p.dom) := by
      intro c hc hdisj
      refine ⟨Set.disjoint_left.2 fun z hzc hzM => ?_, fun z hzc => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := hzc
        rw [← hp_bank_opp] at hzM
        obtain ⟨y, hy, hyz⟩ := hzM
        have hycl : y ∈ closure half := by obtain ⟨r, _, rfl⟩ := hy; exact N4_5J.realPt_mem_closure r
        have heq := hp_strip.2 (hc ⟨t, ht, rfl⟩) hycl hyz.symm
        exact Set.disjoint_left.1 hdisj ⟨t, ht, rfl⟩ (heq.symm ▸ hy)
      · obtain ⟨t, ht, rfl⟩ := hzc
        exact N7_3Pocket.chart_mem_closure hp_strip (hc ⟨t, ht, rfl⟩)
    have h1s := hmap_safe A'.arc h1.2.1.2.2 h1.2.2.2.1
    have h2s := hmap_safe A'.downArc hdown_in hdown_disj
    -- Endpoints and simplicity preserved by `StripChart` `p.chart` (continuous & injective on `closure half`!)
    refine ⟨?_, ?_, ?_, ?_, Disjoint.union_left h1s.1 h2s.1, h1s.2, h2s.2⟩
    · exact ⟨by simp [bothPasses, h1.2.1.1, hp_strip.1.2.1],
        by simp [bothPasses, h1.2.1.2.1, hp_strip.1.2.2],
        h1s.2.trans (closure_mono fun _ ⟨z, hz, rfl⟩ => ⟨z, (connectedComponentIn_subset _ _ (hp_of.2.2.2.1.choose_spec.2 ▸ hz)).1, rfl⟩)⟩
    · exact ⟨by simp [bothPasses, Pass.downArc, h2.2.1.2.1, hp_strip.1.2.1],
        by simp [bothPasses, Pass.downArc, h2.2.1.1, hp_strip.1.2.2],
        (by simpa [N7_3Base.curve_trace_rev] using h2s.2).trans (closure_mono fun _ ⟨z, hz, rfl⟩ =>
          ⟨z, (connectedComponentIn_subset _ _ (hp_of.2.2.2.1.choose_spec.2 ▸ hz)).1, rfl⟩)⟩
    · exact hsimple_map h1.2.2.1 h1.2.1.2.2 hp_strip.1.1.2 hp_strip.2
    · exact hsimple_map
        (hsimple_map h2.2.2.1 h2.2.1.2.2
          (h1.2.2.2.2.1.2.2.2.2.1.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun _ hz => N7_3Pocket.exchange_mem_closure_half hz)
          (h1.2.2.2.2.1.2.2.2.2.1.2.comp (hex_inv.injective.injOn _) fun _ hz => N7_3Pocket.exchange_mem_closure_half hz))
        hdown_in hp_strip.1.1.2 hp_strip.2
  -- Probability measure & a.e. `SafeWalks` from `AEMeasurable` pushforward!
  have hmeas_buf : AEMeasurable (fun h : HField =>
      ((bothPasses k s (u.inSide p) h).1.map p.chart,
       (bothPasses k s (u.inSide p) h).2.map p.chart)) ((passWord k s (u.inSide p)).field k) :=
    N7_3OnePass.aemeasurable_bothPasses_map hk hu' hfp.1
  have hbuf_eq : bufferedWalks k s u M = ((passWord k s (u.inSide p)).field k).map
      (fun h => ((bothPasses k s (u.inSide p) h).1.map p.chart,
        (bothPasses k s (u.inSide p) h).2.map p.chart)) := by
    unfold bufferedWalks directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable]
    · rfl
    · exact N7_3OnePass.aemeasurable_pair_map_chart hfp.1 (by
        refine ae_map_of_ae (N7_3OnePass.aemeasurable_bothPasses hk hu') (hgood'.mono fun h ⟨h1, h2, _⟩ => ⟨h1.2.1.2.2, ?_⟩)
        rintro _ ⟨t, ht, rfl⟩
        have hcl := N7_3Pocket.chart_mem_closure h1.2.2.2.2.1.2.2.2.2.1
          (N7_3Pocket.exchange_mem_closure_half (h2.2.1.2.2 ⟨t, ht, rfl⟩))
        exact closure_mono (fun _ ⟨z, hz, rfl⟩ => by
          obtain ⟨z₀, _, hz₀⟩ := h1.2.2.2.2.1.2.2.2.1
          exact ⟨z, (connectedComponentIn_subset _ _ (hz₀ ▸ hz)).1, rfl⟩) hcl)
    · exact N7_3OnePass.aemeasurable_bothPasses hk hu'
  rw [hbuf_eq]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas_buf).2 inferInstance, ae_map_of_ae hmeas_buf ?_⟩
  filter_upwards [hgood'] with h ⟨h1, h2, _⟩
  exact hsafe_map h h1 h2

end IGBlueprint.Lib.N7_3
