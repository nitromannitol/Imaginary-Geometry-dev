import IGBlueprint.Lib.N61_1V
import QuantumZipper.Proofs.RS.RealAlive
import InteractingSLE.Spec.Supplement.LPProbReflect
import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowReal

/-!
# Node 61.1: boxes of every small radius, and the left restart chart

* `nearMarks w ρ`: the closed half-balls of radius `ρ` about the nonzero marks of `w`.
* `exists_boxes_radius`: for a legal word there is `d > 0` such that for every radius
  `0 < ρ ≤ d` the half-balls `nearMarks w ρ` are the union of boxes good for all dilations close
  to `1` (the boxes of `exists_boxes` with a free radius).
* `ae_before_radius`: under `chordal q w`, skip landings made no later than the first visit of
  `nearMarks w ρ` miss a given null set, for every such `ρ` (the printed proof uses the stopped
  tests "with rational radii").
* `skipT_restart_left`: the left mirror of `skipT_restart_right`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Boxes of a free radius -/

/-- The closed half-balls of radius `ρ` about the nonzero marks of `w`. -/
def nearMarks (w : Word) (ρ : ℝ) : Set Sph :=
  {p | p ∈ closure half ∧ p ≠ pole ∧ ∃ m ∈ w.marks, m ≠ 0 ∧ ‖value p - (m : ℂ)‖ ≤ ρ}

/-- **Boxes of every small radius** about the nonzero marks of a legal word. -/
theorem exists_boxes_radius {w : Word} (hw : w.legal) :
    ∃ d > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ d → ∃ (L : Boxes) (ε : ℝ), L.union = nearMarks w ρ ∧
      0 < ε ∧ ∀ k : ℝ, |k - 1| < ε → ∃ δ, L.comparison w (wdil k w) δ := by
  obtain ⟨d, hd, hsep⟩ := exists_sep (markSet w)
  obtain ⟨M, hM, hbd⟩ := exists_bound (markSet w)
  refine ⟨d / 3, by positivity, fun ρ hρ hρd => ?_⟩
  set l : List ℝ := ((markSet w).erase 0).toList with hl
  have hc : ∀ i : Fin l.length, l.get i ∈ markSet w ∧ l.get i ≠ 0 := fun i => by
    have := Finset.mem_toList.1 (List.mem_iff_get.2 ⟨i, rfl⟩)
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  have hinj : ∀ i j : Fin l.length, i ≠ j → l.get i ≠ l.get j := fun i j h e =>
    h ((Finset.nodup_toList _).get_inj_iff.1 e)
  have h0 : (0 : ℝ) ∈ markSet w := Finset.mem_insert_self _ _
  have hcd : ∀ i : Fin l.length, d ≤ |l.get i| := fun i => by
    have := hsep _ (hc i).1 0 h0 (hc i).2
    rwa [sub_zero] at this
  refine ⟨⟨l.length, fun i => l.get i, fun _ => ρ⟩, min (1 / 2) (ρ / (4 * M)), ?_,
    lt_min (by norm_num) (by positivity), fun k hk => ⟨1 / 4, ?_⟩⟩
  · ext p
    constructor
    · rintro ⟨hp, hpp, i, hi⟩
      exact ⟨hp, hpp, l.get i, mem_markSet.1 (hc i).1, (hc i).2, hi⟩
    · rintro ⟨hp, hpp, m, hm, hm0, hmp⟩
      have hmem : m ∈ l := Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hm0, mem_markSet.2 hm⟩)
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
      refine ⟨hp, hpp, i, ?_⟩
      show ‖value p - ((l.get i : ℝ) : ℂ)‖ ≤ ρ
      rw [hi]
      exact hmp
  have hk1 : |k - 1| ≤ ρ / (4 * M) := hk.le.trans (min_le_right _ _)
  have hk0 : 0 < k := by
    have := hk.trans_le (min_le_left _ _)
    rw [abs_lt] at this
    linarith [this.1]
  have hsmall : ∀ m ∈ w.marks, |k - 1| * |m| ≤ ρ / 4 := fun m hm => by
    calc |k - 1| * |m| ≤ ρ / (4 * M) * M :=
          mul_le_mul hk1 (hbd m (mem_markSet.2 hm)) (abs_nonneg _) (by positivity)
      _ = ρ / 4 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne']
  have hready : w.ready := ready_of hw.1 fun s => hw.2 s 0 le_rfl
  have hready' : (wdil k w).ready := ready_of (ordered_wdil hk0 hw.1) fun s => by
    rw [cum_wdil_zero hk0]
    exact hw.2 s 0 le_rfl
  refine ⟨⟨fun i => ⟨hρ, show ρ < |l.get i| by linarith [hcd i]⟩,
    fun i j hij => ?_⟩, by norm_num,
    by norm_num, hready, hready', ?_, ?_, fun s => (cum_wdil_zero hk0 w s).symm, ?_⟩
  · show ρ + ρ < |l.get i - l.get j|
    have := hsep _ (hc i).1 _ (hc j).1 (hinj i j hij)
    linarith
  · intro x hx i hxi
    change |x - l.get i| ≤ ρ at hxi
    change |x - l.get i| ≤ 1 / 4 * ρ
    by_cases hxe : x = l.get i
    · rw [hxe, sub_self, abs_zero]
      linarith
    · have := hsep _ (mem_markSet.2 hx) _ (hc i).1 hxe
      linarith
  · intro x hx i hxi
    change |x - l.get i| ≤ ρ at hxi
    change |x - l.get i| ≤ 1 / 4 * ρ
    obtain ⟨m, hm, rfl⟩ := mem_marks_wdil hx
    have hkm := abs_dil_sub k m
    have hs := hsmall m hm
    by_cases hme : m = l.get i
    · rw [← hme]
      linarith
    · have h1 := hsep _ (mem_markSet.2 hm) _ (hc i).1 hme
      have h2 := abs_sub_le m (k * m) (l.get i)
      rw [abs_sub_comm m (k * m)] at h2
      linarith
  · intro s x hx hxU
    rw [cum_eq, cum_wdil]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hpm, hps⟩ := entry_props hw.1 hp
    by_cases hiff : (|p.1| ≤ |x| ↔ |k * p.1| ≤ |x|)
    · exact if_congr hiff rfl rfl
    · exfalso
      have hp0 : p.1 ≠ 0 := by
        intro h0
        apply hiff
        rw [h0, mul_zero]
      have hb := abs_sub_le_of_not_iff hk0 hiff
      have hs := hsmall _ hpm
      have hxp := abs_sub_of_sign (show 0 < s.sign * x from hx).le hps
      have hmem : p.1 ∈ l := Finset.mem_toList.2
        (Finset.mem_erase.2 ⟨hp0, mem_markSet.2 hpm⟩)
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
      refine hxU (realPt_mem_union (L := ⟨l.length, fun i => l.get i, fun _ => ρ⟩) i ?_)
      change |x - l.get i| ≤ ρ
      rw [hi, hxp]
      linarith

/-- A time `t ≤ 1` before which the curve stays off `U` is at most the first visit of `U`. -/
theorem le_firstTime_of {c : Curve} {U : Set Sph} {t : ℝ} (ht : t ≤ 1)
    (h : ∀ u ∈ I, u < t → c.run u ∉ U) : t ≤ c.firstTime U := by
  refine le_csInf (insert_nonempty 1 _) ?_
  rintro b (rfl | ⟨hbI, hbU⟩)
  · exact ht
  · by_contra hlt
    exact h b hbI (lt_of_not_ge hlt) hbU

/-- **Landings before the half-balls of a small radius** miss a given null set. -/
theorem ae_before_radius {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.legal) :
    ∃ d > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ d → ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ A ∂chordal q w, ∀ s t x, skips A s t x →
        t ≤ A.firstTime (nearMarks w ρ) → x ∉ N := by
  obtain ⟨d, hd, hB⟩ := exists_boxes_radius hw
  refine ⟨d, hd, fun ρ hρ hρd N hN => ?_⟩
  obtain ⟨L, ε, hU, hε, hL⟩ := hB ρ hρ hρd
  have h0 : ∀ᵐ A ∂((chordal q w).map fun c => c.through L.union),
      ∀ s t x, skips A s t x → x ∉ N := stopped_jumpNull hq hw.1 L hε hL hN
  have h1 := ae_of_ae_map (measurable_through (isClosed_union L)).aemeasurable h0
  filter_upwards [h1] with A hA s t x hs ht hx
  rw [← hU] at ht
  obtain ⟨t', ht'⟩ := skips_through_of_skips hs ht
  exact hA s t' x ht' hx

/-! ### The left restart chart -/

section TransferLeft

open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)

/-- **A skip landing after the cut is a skip landing in the restart chart** (left side). -/
theorem skipT_restart_left {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) {x : ℝ} (hx : SkipT a.η .left x) {t T : ℝ≥0}
    (hT : a.η T = x) (hfirst : ∀ s, s < T → a.η s ≠ x) (htT : t < T) :
    x ∈ alive a.toDrive.realDriver t ∧
      SkipT (fun u : ℝ≥0 =>
        InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) u) .left
        (bmap a.toDrive.realDriver t x) := by
  set Wr := a.toDrive.realDriver with hWr
  obtain ⟨hray, -, y, hy, hz⟩ := hx
  have hx0 : x < 0 := by
    have h : 0 < -1 * x := hray
    linarith
  have hyx : y < -x := by
    have h : y < -1 * x := hy
    linarith
  have hbefore : ∀ v : ℝ≥0, v < T → ∀ z : ℝ, a.η v = z → -z ≤ y := fun v hv z hvz => by
    have h : -1 * z ≤ y := hz v (fun v' hv' => hfirst v' (lt_of_le_of_lt hv' hv)) z hvz
    linarith
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hLT : InteractingSLE.IsLoewnerTrace Wr (fun s : ℝ => a.η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have halive : ∀ r : ℝ, r < -y → r < 0 → ∀ v : ℝ≥0, v < T → r ∈ alive Wr v := by
    intro r hyr hr v hv
    by_contra hn
    have hs : InteractingSLE.ZhanGT4.IsSwallowedBy (fun s : ℝ => (-a.W) s.toNNReal) (-r) v :=
      fun ⟨u, hu⟩ => hn (InteractingSLE.exists_isForwardSol_neg_iff (W := Wr) |>.1 ⟨u, hu⟩)
    obtain ⟨s, hs', r', hr', hsr⟩ :=
      InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy
        (InteractingSLE.LP.isGeneratingTrace_reflect hγ) hW.neg (by simp [hw0])
        (neg_pos.2 hr) hs
    have he : a.η s = ((-r' : ℝ) : ℂ) := by
      have := congrArg InteractingSLE.LP.reflectC hsr
      rw [InteractingSLE.LP.reflectC_reflectC] at this
      rw [this]
      simp [InteractingSLE.LP.reflectC]
    have h := hbefore s (lt_of_le_of_lt hs' hv) (-r') he
    linarith
  have hxt : x ∈ alive Wr t := halive x (by linarith) hx0 t htT
  refine ⟨hxt, ?_⟩
  have hreal : ∀ r : ℝ, ∀ v : ℝ → ℂ, IsForwardSol Wr (r : ℂ) t v →
      fwdMap Wr t r = ((bmap Wr t r : ℝ) : ℂ) := fun r v hv =>
    Complex.ext (by simp [bmap])
      (by rw [InteractingSLE.ZhanGT4.fwdMap_real_im hcW hv ⟨t.coe_nonneg, le_rfl⟩]; simp)
  -- the upper bound `bmap r ≤ r - W t` and negativity, for `r < 0` alive at `t`
  have hneg : ∀ r : ℝ, r < 0 → ∀ v : ℝ → ℂ, IsForwardSol Wr (r : ℂ) t v →
      bmap Wr t r < 0 ∧ bmap Wr t r ≤ r - Wr t := by
    intro r hr v hv
    have hv' := QuantumZipper.RS.isForwardSol_neg hv
    rw [← Complex.ofReal_neg] at hv'
    have hW0' : (fun s => -Wr s) 0 = 0 := by
      show -Wr 0 = 0
      rw [hW0, neg_zero]
    have hP := InteractingSLE.WangWu.isPosSol_of_isForwardSol hcW.neg hW0' (neg_pos.2 hr) hv'
    obtain ⟨hp, he⟩ := hP.2 t ⟨t.coe_nonneg, le_rfl⟩
    have hp' : 0 < (-v t).re := hp
    have he' : (-v t).re = -r - -Wr t + ∫ s in (0 : ℝ)..t, 2 / (-v s).re := he
    have hb : bmap Wr t r = (v t).re := by
      show (fwdMap Wr t r).re = _
      rw [InteractingSLE.fwdMap_eq_of_isForwardSol hcW hv ⟨t.coe_nonneg, le_rfl⟩]
    have hI : 0 ≤ ∫ s in (0 : ℝ)..t, 2 / (-v s).re :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun s hs =>
        (div_pos two_pos (hP.2 s hs).1).le
    have e1 : (-v t).re = -(v t).re := Complex.neg_re _
    rw [hb]
    constructor <;> linarith
  obtain ⟨vx, hvx⟩ := hxt
  -- the landing in the restart chart
  have hTt : ((T - t : ℝ≥0) : ℝ) = T - t := NNReal.coe_sub htT.le
  have htip : InteractingSLE.loewnerTip (shiftDrive Wr t) ((T - t : ℝ≥0) : ℝ) =
      ((bmap Wr t x : ℝ) : ℂ) := by
    rw [← hreal x vx hvx,
      InteractingSLE.fwdMap_eq_of_isForwardSol hcW hvx ⟨t.coe_nonneg, le_rfl⟩, hTt]
    refine N15_3.tip_eq_of_hit hLT hcW hW0 t.coe_nonneg
      (sub_nonneg.2 (NNReal.coe_le_coe.2 htT.le)) hvx ?_
    show a.η (((t : ℝ) + ((T : ℝ) - t))).toNNReal = x
    rw [add_sub_cancel, Real.toNNReal_coe, hT]
  -- the new level
  set y₂ : ℝ := (min (-y) 0 + x) / 2 with hy₂
  have hm1 := min_le_left (-y) 0
  have hm2 := min_le_right (-y) 0
  have hmx : x < min (-y) 0 := lt_min (by linarith) hx0
  have hy₂y : y₂ < -y := by
    rw [hy₂]
    linarith
  have hy₂0 : y₂ < 0 := by
    rw [hy₂]
    linarith
  have hy₂x : x < y₂ := by
    rw [hy₂]
    linarith
  have hmono : StrictMonoOn (bmap Wr t) (Icc x y₂) :=
    strictMonoOn_bmap hcW t.coe_nonneg (convex_Icc x y₂) fun r hr =>
      halive r (by linarith [hr.2]) (by linarith [hr.2]) t htT
  have hlev : bmap Wr t x < bmap Wr t y₂ :=
    hmono ⟨le_rfl, hy₂x.le⟩ ⟨hy₂x.le, le_rfl⟩ hy₂x
  have hbx := (hneg x hx0 vx hvx).1
  refine ⟨show 0 < -1 * bmap Wr t x by linarith, ⟨T - t, htip⟩, -bmap Wr t y₂,
    show -bmap Wr t y₂ < -1 * bmap Wr t x by linarith, ?_⟩
  intro v hv z hvz
  show -1 * z ≤ -bmap Wr t y₂
  have hvT : v < T - t := by
    by_contra hle
    push Not at hle
    exact hv (T - t) hle htip
  by_contra hzy
  have hzy' : z < bmap Wr t y₂ := by linarith
  -- a real point `r ≤ y₂` alive at `t` with `bmap r = z`
  set R : ℝ := min y₂ (z + Wr t) with hR
  have hRy : R ≤ y₂ := min_le_left _ _
  obtain ⟨vR, hvR⟩ := halive R (by linarith) (by linarith) t htT
  have hzR : bmap Wr t R ≤ z := by
    have h := (hneg R (by linarith) vR hvR).2
    have : R ≤ z + Wr t := min_le_right _ _
    linarith
  have hcont : ContinuousOn (bmap Wr t) (Icc R y₂) :=
    (continuousOn_bmap hcW t.coe_nonneg).mono fun r hr =>
      halive r (by linarith [hr.2]) (by linarith [hr.2]) t htT
  obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc hRy hcont ⟨hzR, hzy'.le⟩
  obtain ⟨vr, hvr⟩ := halive r (by linarith [hr.2]) (by linarith [hr.2]) t htT
  have hF := InteractingSLE.Theorem14.WalkNorm.extendFrom_fwdMap_real hLT hcW hW0
    t.coe_nonneg hvr
  obtain ⟨-, hFz, -⟩ := hLT.extendFrom_shift_tip hcW hW0 t.coe_nonneg v.coe_nonneg
  have hvz' : InteractingSLE.loewnerTip (shiftDrive Wr t) v = ((fwdMap Wr t r).re : ℂ) := by
    show _ = ((bmap Wr t r : ℝ) : ℂ)
    rw [hrz]
    exact hvz
  rw [hvz', hF] at hFz
  have htv : t + v < T := by
    have h1 : (v : ℝ) < T - t := by
      rw [← hTt]
      exact_mod_cast hvT
    have h2 : ((t + v : ℝ≥0) : ℝ) < T := by
      push_cast
      linarith
    exact_mod_cast h2
  have hη : a.η (t + v) = r := by
    have e : (((t : ℝ) + (v : ℝ))).toNNReal = t + v := by
      rw [← NNReal.coe_add, Real.toNNReal_coe]
    rw [e] at hFz
    exact hFz.symm
  have h := hbefore (t + v) htv r hη
  linarith [hr.2]

end TransferLeft

end IGBlueprint.Lib.N61_1
