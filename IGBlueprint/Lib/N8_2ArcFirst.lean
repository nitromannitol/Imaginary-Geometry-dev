import IGBlueprint.Lib.N8_2ArcPert
import IGBlueprint.Lib.N8_2DownArc
import IGBlueprint.Lib.N8_2DropZeroArc
import IGBlueprint.Lib.N8_2NewRoot
import IGBlueprint.Lib.N8_2Prox
import IGBlueprint.Lib.N8_2Totals
import IGBlueprint.Lib.N6_3LandCore
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N42_1JoinGeometry

/-!
# Node 8.2: the first connector of a near-marked pass

A pass whose first mark sits at a small distance `e` starts with the connector `[0,e]`; what
follows is close in law to the pass from the word at the end of that connector.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode connectX)
open IGBlueprint.Lib.N7_3Base (PassWordOK sepSiteCount)
open IGBlueprint.Lib.N8_2PassPrem (codedArc)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)
open IGBlueprint.Lib.N8_2Prox (Near)

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- A pass starts with the invariant of the traced curve. -/
theorem inv_start (w : Word) : Inv (idCode, w, false, Curve.const (pt 0)) := by
  have hst : (Curve.const (pt 0)).start = pt 0 := N17_2Big.start_const _
  have htr : (Curve.const (pt 0)).trace = {pt 0} := by
    have h : (Curve.const (pt 0)).trace = (fun _ : ℝ => pt 0) '' unitInterval :=
      N5_2.trace_ofFun continuousOn_const
    rw [h]
    exact Nonempty.image_const ⟨0, unitInterval.zero_mem⟩ _
  have hfin : (Curve.const (pt 0)).finish = pt 0 := by
    have h : (Curve.const (pt 0)).finish ∈ (Curve.const (pt 0)).trace :=
      ⟨1, unitInterval.one_mem, rfl⟩
    rwa [htr] at h
  refine ⟨hst, htr ▸ singleton_subset_iff.2 pt_zero_mem, fun _ => ⟨fun z => z.2, ?_⟩⟩
  show (Curve.const (pt 0)).finish = N8_2CodeCont.foldChart idCode (pt 0)
  rw [hfin, foldChart_apply _ _ pt_zero_mem]
  rfl

theorem valid_nearWall {v : Wall} (hv : v.valid) {e : ℝ} (he : 0 < e) (hpos : ∀ i, e < v.pos i) :
    (nearWall v e).valid := by
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases (n := v.steps.length) ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (n := v.steps.length) ?_ (fun j => ?_) j
      · exact fun h => absurd h (lt_irrefl _)
      · exact fun _ => hpos j
    · intro j
      refine Fin.cases (n := v.steps.length) ?_ (fun j => ?_) j
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => hv.1 (Fin.succ_lt_succ_iff.1 h)
  · intro i
    refine Fin.cases (n := v.steps.length) ?_ (fun i => ?_) i
    · exact he
    · exact hv.2 i

theorem change_add_steps {u : Wall} (hu : u.valid) (c : ℝ) :
    (u.change fun x => c + x).steps = u.steps := by
  change u.steps.map _ = u.steps
  conv_rhs => rw [← List.map_id u.steps]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  have h := N8_2Totals.val_sub_prior hu i
  refine Prod.ext rfl ?_
  change (c + u.val (u.pos i)) - (c + u.prior (u.pos i)) = u.diff i
  linarith

theorem passWord_nearWall (k : ℝ) {v : Wall} {e : ℝ} (h : (nearWall v e).valid) :
    passWord k .right (nearWall v e) =
      ⟨[(0, avoid k)], (0, -2) :: (e, v.bottom) :: v.steps⟩ := by
  refine N8_2NewRoot.word_ext rfl ?_
  show (0, -2 + (0:ℝ)) :: ((nearWall v e).change fun x => -2 + x).steps.map
      (fun x => (Side.right.sign * x.1, x.2)) = (0, -2) :: (e, v.bottom) :: v.steps
  rw [change_add_steps h, add_zero]
  have hm : (fun x : ℝ × ℝ => (Side.right.sign * x.1, x.2)) = id := by
    funext x
    show (1 * x.1, x.2) = x
    rw [one_mul]
  rw [hm, List.map_id]
  rfl

/-- Sum of the weights at marks up to `x`. -/
private def sumLe (S : List (ℝ × ℝ)) (x : ℝ) : ℝ := (S.map fun m => if m.1 ≤ x then m.2 else 0).sum

private def sumLt (S : List (ℝ × ℝ)) (x : ℝ) : ℝ := (S.map fun m => if m.1 < x then m.2 else 0).sum

private theorem sumLe_eq_zero {S : List (ℝ × ℝ)} {x : ℝ} (h : ∀ m ∈ S, x < m.1) :
    sumLe S x = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
  exact if_neg (not_le.2 (h m hm))

private theorem sumLe_sub_sumLt {S : List (ℝ × ℝ)} (hS : (S.map Prod.fst).Pairwise (· < ·))
    {m : ℝ × ℝ} (hm : m ∈ S) : sumLe S m.1 - sumLt S m.1 = m.2 := by
  induction S with
  | nil => exact absurd hm List.not_mem_nil
  | cons a S ih =>
    rw [List.map_cons, List.pairwise_cons] at hS
    have e1 : sumLe (a :: S) m.1 = (if a.1 ≤ m.1 then a.2 else 0) + sumLe S m.1 := by
      simp [sumLe]
    have e2 : sumLt (a :: S) m.1 = (if a.1 < m.1 then a.2 else 0) + sumLt S m.1 := by
      simp [sumLt]
    rcases List.mem_cons.1 hm with rfl | hm'
    · have h0 : sumLe S m.1 = 0 :=
        sumLe_eq_zero fun x hx => hS.1 _ (List.mem_map_of_mem hx)
      have h1 : sumLt S m.1 = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact if_neg (not_lt.2 (hS.1 _ (List.mem_map_of_mem hx)).le)
      rw [e1, e2, h0, h1, if_pos le_rfl, if_neg (lt_irrefl _)]
      ring
    · have hlt : a.1 < m.1 := hS.1 _ (List.mem_map_of_mem hm')
      rw [e1, e2, if_pos hlt.le, if_pos hlt]
      linarith [ih hS.2 hm']

private theorem eventually_sumLe_left (S : List (ℝ × ℝ)) (p : ℝ) :
    ∀ᶠ x in 𝓝[<] p, sumLe S x = sumLt S p := by
  have h : ∀ᶠ x in 𝓝[<] p, ∀ m ∈ S.toFinset, (m.1 ≤ x ↔ m.1 < p) := by
    refine (Finset.eventually_all _).2 fun m _ => ?_
    by_cases hm : m.1 < p
    · filter_upwards [Ioo_mem_nhdsLT hm] with x hx
      exact ⟨fun _ => hm, fun _ => hx.1.le⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x < p := hx
      exact ⟨fun h => absurd (h.trans_lt hx') hm, fun h => absurd h hm⟩
  filter_upwards [h] with x hx
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  exact if_congr (hx m (List.mem_toFinset.2 hm)) rfl rfl

private theorem eventually_sumLe_right (S : List (ℝ × ℝ)) (p : ℝ) :
    ∀ᶠ x in 𝓝[>] p, sumLe S x = sumLe S p := by
  have h : ∀ᶠ x in 𝓝[>] p, ∀ m ∈ S.toFinset, (m.1 ≤ x ↔ m.1 ≤ p) := by
    refine (Finset.eventually_all _).2 fun m _ => ?_
    by_cases hm : m.1 ≤ p
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : p < x := hx
      exact ⟨fun _ => hm, fun _ => hm.trans hx'.le⟩
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 hm)] with x hx
      exact ⟨fun h => absurd h (not_le.2 hx.2), fun h => absurd h hm⟩
  filter_upwards [h] with x hx
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  exact if_congr (hx m (List.mem_toFinset.2 hm)) rfl rfl

/-- The word at the end of the first connector. -/
theorem atNewRoot_near {k : ℝ} (hk : 0 < k) (a β e : ℝ) (S : List (ℝ × ℝ)) (he : 0 < e)
    (hS : (S.map Prod.fst).Pairwise (· < ·)) (hSe : ∀ m ∈ S, e < m.1) (hβ : β ≠ 0)
    (hSd : ∀ m ∈ S, m.2 ≠ 0) :
    (⟨[(0, a)], (0, -2) :: (e, β) :: S⟩ : Word).atNewRoot k e =
      ⟨(0, 0) :: (if a = 0 then [] else [(-e, a)]),
        (0, -2 + β) :: S.map (fun x => (x.1 - e, x.2))⟩ := by
  set w : Word := ⟨[(0, a)], (0, -2) :: (e, β) :: S⟩ with hw
  set lam : ℝ := Real.pi / Real.sqrt k with hlam
  have hlam0 : lam ≠ 0 := div_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 hk).ne'
  set b : ℝ → ℝ := w.heights k with hb
  have hneg : ∀ x, x < 0 → b x = -lam * (1 + a) := by
    intro x hx
    rw [hb, N7_1H.heights_eq, if_pos hx]
    simp [hw, hx, hlam]
  have hpos : ∀ x, 0 ≤ x → b x =
      lam * (1 + (-2 + ((if e ≤ x then β else 0) + sumLe S x))) := by
    intro x hx
    rw [hb, N7_1H.heights_eq, if_neg (not_lt.2 hx)]
    simp [hw, hx, hlam, sumLe]
  have hmid : ∀ x, 0 ≤ x → x < e → b x = -lam := by
    intro x hx hxe
    rw [hpos x hx, if_neg (not_le.2 hxe),
      sumLe_eq_zero (fun m hm => hxe.trans (hSe m hm))]
    ring
  have hup : ∀ x, e ≤ x → b x = lam * (-1 + β + sumLe S x) := by
    intro x hx
    rw [hpos x (he.le.trans hx), if_pos hx]
    ring
  have hl0 : PiecewiseConstantBoundaryData.leftLim b 0 = -lam * (1 + a) :=
    N8_2NewRoot.lim_of_eventually_const
      (eventually_nhdsWithin_of_forall fun x hx => hneg x hx)
  have hr0 : PiecewiseConstantBoundaryData.rightLim b 0 = -lam :=
    N8_2NewRoot.lim_of_eventually_const (by
      filter_upwards [Ioo_mem_nhdsGT he] with x hx using hmid x hx.1.le hx.2)
  have hle : PiecewiseConstantBoundaryData.leftLim b e = -lam :=
    N8_2NewRoot.lim_of_eventually_const (by
      filter_upwards [Ioo_mem_nhdsLT he] with x hx using hmid x hx.1.le hx.2)
  have hre : PiecewiseConstantBoundaryData.rightLim b e = lam * (-1 + β) := by
    refine N8_2NewRoot.lim_of_eventually_const ?_
    have h1 : sumLe S e = 0 := sumLe_eq_zero hSe
    filter_upwards [eventually_sumLe_right S e, self_mem_nhdsWithin] with x hx hxe
    rw [hup x (le_of_lt hxe), hx, h1, add_zero]
  have hlp : ∀ m ∈ S, PiecewiseConstantBoundaryData.leftLim b m.1 =
      lam * (-1 + β + sumLt S m.1) := by
    intro m hm
    refine N8_2NewRoot.lim_of_eventually_const ?_
    filter_upwards [eventually_sumLe_left S m.1, Ioo_mem_nhdsLT (hSe m hm)] with x hx hxe
    rw [hup x hxe.1.le, hx]
  have hrp : ∀ m ∈ S, PiecewiseConstantBoundaryData.rightLim b m.1 =
      lam * (-1 + β + sumLe S m.1) := by
    intro m hm
    refine N8_2NewRoot.lim_of_eventually_const ?_
    filter_upwards [eventually_sumLe_right S m.1, self_mem_nhdsWithin] with x hx hxm
    rw [hup x ((hSe m hm).trans hxm).le, hx]
  have hjp : ∀ m ∈ S, PiecewiseConstantBoundaryData.rightLim b m.1 -
      PiecewiseConstantBoundaryData.leftLim b m.1 = lam * m.2 := by
    intro m hm
    rw [hlp m hm, hrp m hm, ← sumLe_sub_sumLt hS hm]
    ring
  have hJ : ∀ y, y ∈ w.breaks ↔ y = 0 ∨ y = e ∨ y ∈ S.map Prod.fst := by
    intro y
    unfold Word.breaks
    simp [hw]
  have hjump0 : PiecewiseConstantBoundaryData.leftLim b 0 ≠
      PiecewiseConstantBoundaryData.rightLim b 0 ↔ a ≠ 0 := by
    rw [hl0, hr0, not_iff_not]
    constructor
    · intro h
      have : lam * a = 0 := by linear_combination -h
      exact (mul_eq_zero.1 this).resolve_left hlam0
    · intro h
      rw [h]; ring
  have hlo : (PiecewiseConstantBoundaryData.jumpSet b w.breaks).filter (· < e) =
      if a = 0 then ∅ else {0} := by
    ext y
    simp only [PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter]
    have key : (y ∈ w.breaks ∧ y < e) ↔ y = 0 := by
      rw [hJ]
      constructor
      · rintro ⟨h | h | h, hy⟩
        · exact h
        · exact absurd hy (by rw [h]; exact lt_irrefl _)
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
          exact absurd hy (not_lt.2 (hSe m hm).le)
      · rintro rfl
        exact ⟨Or.inl rfl, he⟩
    by_cases ha : a = 0
    · rw [if_pos ha]
      refine iff_of_false (fun h => ?_) (Finset.notMem_empty _)
      have h0 := key.1 ⟨h.1.1, h.2⟩
      subst h0
      exact (hjump0.1 h.1.2) ha
    · rw [if_neg ha, Finset.mem_singleton]
      constructor
      · exact fun h => key.1 ⟨h.1.1, h.2⟩
      · rintro rfl
        have h := key.2 rfl
        exact ⟨⟨h.1, hjump0.2 ha⟩, h.2⟩
  have hhi : (PiecewiseConstantBoundaryData.jumpSet b w.breaks).filter (e < ·) =
      (S.map Prod.fst).toFinset := by
    ext y
    simp only [PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      rcases (hJ y).1 h1 with rfl | rfl | h
      · exact absurd h2 (not_lt.2 he.le)
      · exact absurd h2 (lt_irrefl _)
      · exact h
    · intro h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
      refine ⟨⟨(hJ _).2 (Or.inr (Or.inr h)), fun heq => ?_⟩, hSe m hm⟩
      have h0 := hjp m hm
      rw [heq, sub_self] at h0
      exact (mul_ne_zero hlam0 (hSd m hm)) h0.symm
  have hsort : (S.map Prod.fst).toFinset.sort (· ≤ ·) = S.map Prod.fst :=
    (List.toFinset_sort (· ≤ ·) (hS.imp fun h => h.ne)).2 (hS.imp fun h => h.le)
  have hsl : sleLambda k = lam := rfl
  have hat : w.atNewRoot k e = Steps.word ⟨b, w.breaks⟩ k e 0 := rfl
  rw [hat]
  refine N8_2NewRoot.word_ext ?_ ?_
  · rw [N8_2NewRoot.word_left, hsl, hle, zero_mul, add_zero, hlo]
    have h0 : -(-lam) / lam - 1 = 0 := by rw [neg_neg, div_self hlam0, sub_self]
    rw [h0]
    by_cases ha : a = 0
    · simp [ha]
    · rw [if_neg ha, if_neg ha, Finset.sort_singleton]
      have h1 : (PiecewiseConstantBoundaryData.rightLim b 0 -
          PiecewiseConstantBoundaryData.leftLim b 0) / lam = a := by
        rw [hl0, hr0, div_eq_iff hlam0]; ring
      simp [h1]
  · rw [N8_2NewRoot.word_right, hsl, hre, zero_mul, add_zero, hhi, hsort]
    have h0 : lam * (-1 + β) / lam - 1 = -2 + β := by
      rw [mul_div_cancel_left₀ _ hlam0]; ring
    show _ = (0, -2 + β) :: S.map (fun x => (x.1 - e, x.2))
    rw [h0, List.map_map]
    refine congrArg _ (List.map_congr_left fun m hm => ?_)
    refine Prod.ext rfl ?_
    show (PiecewiseConstantBoundaryData.rightLim b m.1 -
      PiecewiseConstantBoundaryData.leftLim b m.1) / lam = m.2
    rw [hjp m hm, mul_div_cancel_left₀ _ hlam0]

/-- **The first connector.** The pass from a near-marked wall, after one more step, is close in law
to the pass from the word at the end of the connector. -/
theorem first_connector_near {k : ℝ} (hk : ordinary k) {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (v : Wall) (e : ℝ), v.valid → (∀ x ∈ v.steps, x.2 ≠ 0) → 0 < v.bottom →
      0 < e → e < e₀ → (∀ i, e < v.pos i) →
      let A := ((passWord k .right (nearWall v e)).field k).map
        (codedArc k .right (passWord k .right (nearWall v e)) (N + 1))
      let B := ((nearRoot k v e).field k).map (codedArc k .right (nearRoot k v e) N)
      Near θ 0 A B ∧ Near θ 0 B A := by
  refine ⟨θ / (2 * Real.pi), by positivity, ?_⟩
  intro v e hv hnz hb he he0 hpos A B
  have hnear := valid_nearWall hv he hpos
  have hπe : Real.pi * e < θ := by
    have h := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)).1 he0
    have h0 : 0 ≤ Real.pi * e := mul_nonneg Real.pi_pos.le he.le
    nlinarith
  have hw := N7_3Base.passWord_ok hk .right hnear
  have hcum : (passWord k .right (nearWall v e)).cum .right 0 = -2 := by
    rw [N7_3Base.passWord_cum_self k .right hnear le_rfl]
    have h0 : (nearWall v e).val 0 = 0 := by
      unfold Wall.val
      rw [Finset.sum_eq_zero (fun i _ => if_neg (not_le.2 (hnear.2 i)))]
      exact add_zero _
    rw [h0, add_zero]
  have hwe := passWord_nearWall k hnear
  set w := passWord k .right (nearWall v e) with hwdef
  have hr : ¬ w.ready := by
    intro h
    refine h.2 ?_
    rw [threshold_iff_cum]
    exact Or.inr hcum.le
  have hmem : e ∈ w.sites .right ∩ Side.right.ray := by
    refine ⟨⟨v.bottom, ?_⟩, ?_⟩
    · rw [hwe]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · change 0 < 1 * e
      rwa [one_mul]
  have hne : (w.sites .right ∩ Side.right.ray).Nonempty := ⟨e, hmem⟩
  have hE : ¬ w.sites .right ∩ Side.right.ray = ∅ := hne.ne_empty
  have hx : e = connectX .right w := by
    have hleast : IsLeast (abs '' (w.sites .right ∩ Side.right.ray)) e := by
      refine ⟨⟨e, hmem, abs_of_pos he⟩, ?_⟩
      rintro _ ⟨x, ⟨⟨c, hc⟩, hxr⟩, rfl⟩
      have hx0 : 0 < x := by
        change 0 < 1 * x at hxr
        rwa [one_mul] at hxr
      rw [abs_of_pos hx0]
      rw [hwe] at hc
      change (x, c) ∈ (0, -2) :: (e, v.bottom) :: v.steps at hc
      rcases List.mem_cons.1 hc with h | h
      · exact absurd (congrArg Prod.fst h) (ne_of_gt hx0)
      rcases List.mem_cons.1 h with h | h
      · exact (congrArg Prod.fst h).ge
      · obtain ⟨i, hi⟩ := List.get_of_mem h
        have h1 : v.pos i = x := congrArg Prod.fst hi
        exact h1 ▸ (hpos i).le
    show e = 1 * sInf (abs '' (w.sites .right ∩ Side.right.ray))
    rw [one_mul, hleast.csInf_eq]
  have hcon : PassWordOK k .right (w.atNewRoot k e) ∧
      sepSiteCount .right (w.atNewRoot k e) < sepSiteCount .right w := by
    rw [hx]
    exact N7_3Base.connect_ok hk hw hr hne
  -- the new word
  have hSpw : (v.steps.map Prod.fst).Pairwise (· < ·) := by
    rw [List.pairwise_map, List.pairwise_iff_get]
    exact fun i j hij => hv.1 hij
  have hSe : ∀ m ∈ v.steps, e < m.1 := by
    intro m hm
    obtain ⟨i, rfl⟩ := List.get_of_mem hm
    exact hpos i
  set R : List (ℝ × ℝ) := (0, -2 + v.bottom) :: v.steps.map (fun x => (x.1 - e, x.2)) with hR
  set L : List (ℝ × ℝ) := if avoid k = 0 then [] else [(-e, avoid k)] with hL
  have hw1e : w.atNewRoot k e = ⟨(0, 0) :: L, R⟩ := by
    rw [hwe]
    exact atNewRoot_near hk.1 (avoid k) v.bottom e v.steps he hSpw hSe hb.ne' hnz
  set w1 : Word := ⟨(0, 0) :: L, R⟩ with hw1d
  have hw1 : PassWordOK k .right w1 := hw1e ▸ hcon.1
  set F1 : C(K,Sph) := compCode (idCode, N42_1RecordOperations.translateCode e) with hF1d
  set q1 : Curve := (Curve.const (pt 0)).join
    (mapCurve idCode (Curve.ofRaw (N42_1RecordOperations.rawLine e))) with hq1d
  have hmaps : ∀ z : K, N42_1RecordOperations.translateCode e z ∈ closure half :=
    N42_1RecordOperations.translateCode_maps e
  have hcomp : ∀ z : K, F1 z = N42_1RecordOperations.translateCode e z :=
    fun z => N42_1RecordOperations.compCode_eq hmaps z
  obtain ⟨h0s, h0t, h0r⟩ := inv_start w
  obtain ⟨h0F, h0f⟩ := h0r rfl
  have hl := line_piece e
  have hj := inv_join h0F h0s h0t h0f hl.1 hl.2.2
  have hI1 : Inv (F1, w1, false, q1) := by
    refine ⟨hj.1, hj.2.1, fun _ => ⟨fun z => ?_, ?_⟩⟩
    · show F1 z ∈ closure half
      rw [hcomp]; exact hmaps z
    · show q1.finish = N8_2CodeCont.foldChart F1 (pt 0)
      rw [hq1d, hj.2.2, hl.2.1, foldChart_apply _ _ pt_zero_mem, hcomp,
        foldChart_apply idCode _ (N2_9.realPt_mem_closure_half e)]
      exact (N6_3LandCore.translate_pt_zero e).symm
  have hFd : ∀ z : K, sdist (F1 z) (idCode z) ≤ Real.pi * e := by
    intro z
    rw [hcomp]
    exact (sdist_translateCode_le e z).trans_eq (by rw [abs_of_pos he])
  have hqd : dist q1 (Curve.const (pt 0)) ≤ Real.pi * e := by
    refine dist_const_le fun x hx' => ?_
    have h0 : sdist (pt 0) (pt 0) ≤ Real.pi * e := by
      rw [CurveBorel.sdist_self]
      exact mul_nonneg Real.pi_pos.le he.le
    have hm : (Curve.const (pt 0)).finish =
        (mapCurve idCode (Curve.ofRaw (N42_1RecordOperations.rawLine e))).start := by
      rw [N8_2CodeCont.mapCurve_eq_foldChart idCode hl.2.2,
        N6_3OpeningSegment.map_start (N8_2CodeCont.continuous_foldChart idCode), hl.1, h0f]
    rw [hq1d, N42_1JoinGeometry.trace_join hm] at hx'
    rcases hx' with hx' | hx'
    · have htr : (Curve.const (pt 0)).trace ⊆ {pt 0} := by
        have h : (Curve.const (pt 0)).trace = (fun _ : ℝ => pt 0) '' unitInterval :=
          N5_2.trace_ofFun continuousOn_const
        rw [h]
        rintro _ ⟨t, -, rfl⟩
        rfl
      rw [htr hx']
      exact h0
    · rw [N8_2CodeCont.mapCurve_eq_foldChart idCode hl.2.2,
        N30_2Trace.trace_map _ (N8_2CodeCont.continuous_foldChart idCode)] at hx'
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [foldChart_apply idCode z (hl.2.2 hz)]
      change sdist z (pt 0) ≤ _
      rw [N15_3G1Cut.trace_ofRaw] at hz
      obtain ⟨u, rfl⟩ := hz
      change sdist (pt (((u : ℝ) * e : ℝ) : ℂ)) (pt 0) ≤ _
      refine (N74_1Prefix.sdist_pt_le _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg u.2.1 he.le)]
      exact mul_le_of_le_one_left he.le u.2.2
  have hdist := ae_dist_iterate hk .right N w1 hw1 F1 idCode q1 (Curve.const (pt 0)) hI1
    (inv_start w1) hFd hqd
  -- the two laws
  set Φ : HField → Curve := fun h => ((stepCode k .right)^[N] ((F1, w1, false, q1), h)).1.2.2.2
    with hΦ
  have hΦm : Measurable Φ := by
    have h1 : Measurable fun h : HField => (((F1, w1, false, q1) : CodedCursor), h) :=
      measurable_const.prodMk measurable_id
    exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
      (((N7_3Geometry.measurable_stepCode k .right).iterate N).comp h1)
  set Ψ : HField → Curve := codedArc k .right w1 N with hΨ
  have hΨm : Measurable Ψ := N8_2PassPrem.measurable_codedArc _ _ _ _
  have hA : A = (w1.field k).map Φ := by
    set T : HField → HField := fun h => pullAdd hWin (fun z => z + (e : ℂ)) (fun _ => 0) h with hT
    have hTm : Measurable T :=
      N7_3Base.measurable_translate_field.comp (measurable_const.prodMk measurable_id)
    have hfun : codedArc k .right w (N + 1) = Φ ∘ T := by
      funext h
      show ((stepCode k .right)^[N+1] ((idCode, w, false, Curve.const (pt 0)), h)).1.2.2.2 = _
      rw [Function.iterate_succ_apply, N7_3OnePass.stepCode_connect hw.1 hr hE hx, hw1e]
      rfl
    have hlaw : (w.field k).map T = w1.field k := by
      rw [← hw1e]
      exact N42_1Connector.atNewRoot_field hk.1 w e
    change (w.field k).map (codedArc k .right w (N + 1)) = _
    rw [hfun, ← Measure.map_map hΦm hTm, hlaw]
  have hB : B = (w1.field k).map Ψ := by
    have hn : nearRoot k v e = ⟨[(-e, avoid k)], R⟩ := rfl
    have hno : (⟨[(-e, avoid k)], R⟩ : Word).ordered := by
      refine ⟨?_, ?_, hw1.1.2.2.1, hw1.1.2.2.2⟩
      · intro i j _
        have : i = j := by
          have hi := i.2
          have hj' := j.2
          simp only [List.length_cons, List.length_nil] at hi hj'
          exact Fin.ext (by omega)
        rw [this]
      · intro i
        have hi := i.2
        simp only [List.length_cons, List.length_nil] at hi
        have : i = ⟨0, by simp⟩ := Fin.ext (by simp <;> omega)
        rw [this]
        show -e ≤ 0
        linarith
    change ((nearRoot k v e).field k).map (codedArc k .right (nearRoot k v e) N) = _
    rw [hn]
    by_cases ha : avoid k = 0
    · have hLe : L = [] := if_pos ha
      have hw0 : (⟨[], R⟩ : Word).ordered := by
        refine ⟨?_, ?_, hw1.1.2.2.1, hw1.1.2.2.2⟩
        · intro i
          exact i.elim0
        · intro i
          exact i.elim0
      have d1 : DropZero .right w1 ⟨[], R⟩ := by
        refine ⟨Or.inl rfl, Or.inr ⟨0, ?_⟩⟩
        change (0, 0) :: L = (0, 0) :: []
        rw [hLe]
      have d2 : DropZero .right ⟨[(-e, avoid k)], R⟩ ⟨[], R⟩ := by
        refine ⟨Or.inl rfl, Or.inr ⟨-e, ?_⟩⟩
        change [(-e, avoid k)] = (-e, 0) :: []
        rw [ha]
      have hnok : PassWordOK k .right ⟨[(-e, avoid k)], R⟩ := by
        refine ⟨hno, fun r _ => ?_⟩
        unfold Word.cum
        change avoid k ≤ ∑ i : Fin [(-e, avoid k)].length,
          if |([(-e, avoid k)].get i).1| ≤ r then ([(-e, avoid k)].get i).2 else 0
        rw [ha]
        refine Finset.sum_nonneg fun i _ => ?_
        have hi := i.2
        simp only [List.length_cons, List.length_nil] at hi
        have : i = ⟨0, by simp⟩ := Fin.ext (by simp <;> omega)
        rw [this]
        simp
      have e1 : (w1.field k).map (codedArc k .right w1 N) =
          ((⟨[], R⟩ : Word).field k).map (codedArc k .right ⟨[], R⟩ N) := by
        rw [Measure.map_congr (codedArc_dropZero hk d1 hw1 N),
          field_dropZero hk.1 d1 hw1.1 hw0]
      have e2 : ((⟨[(-e, avoid k)], R⟩ : Word).field k).map
          (codedArc k .right ⟨[(-e, avoid k)], R⟩ N) =
          ((⟨[], R⟩ : Word).field k).map (codedArc k .right ⟨[], R⟩ N) := by
        rw [Measure.map_congr (codedArc_dropZero hk d2 hnok N),
          field_dropZero hk.1 d2 hno hw0]
      rw [e2, ← e1]
    · have hLe : L = [(-e, avoid k)] := if_neg ha
      have d1 : DropZero .right w1 ⟨[(-e, avoid k)], R⟩ := by
        refine ⟨Or.inl rfl, Or.inr ⟨0, ?_⟩⟩
        change (0, 0) :: L = (0, 0) :: [(-e, avoid k)]
        rw [hLe]
      rw [hΨ, Measure.map_congr (codedArc_dropZero hk d1 hw1 N),
        field_dropZero hk.1 d1 hw1.1 hno]
  have key : ∀ (f g : HField → Curve), Measurable f → Measurable g →
      (∀ᵐ h ∂w1.field k, dist (f h) (g h) ≤ Real.pi * e) →
      Near θ 0 ((w1.field k).map f) ((w1.field k).map g) := by
    intro f g hf hg hfg
    have h0 : (w1.field k) {x | θ ≤ dist (f x) (g x)} = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hfg)
      exact fun hle => absurd (le_trans (show θ ≤ dist (f x) (g x) from hx) hle) (not_le.2 hπe)
    have := IGBlueprint.Lib.N8_2DownArc.near_map_self (w1.field k) hf.aemeasurable
      hg.aemeasurable θ
    rwa [h0] at this
  have hΦΨ : ∀ᵐ h ∂w1.field k, dist (Φ h) (Ψ h) ≤ Real.pi * e := hdist
  rw [hA, hB]
  refine ⟨key Φ Ψ hΦm hΨm hΦΨ, key Ψ Φ hΨm hΦm ?_⟩
  filter_upwards [hΦΨ] with h hh
  rwa [dist_comm]

end IGBlueprint.Lib.N8_2Arc
