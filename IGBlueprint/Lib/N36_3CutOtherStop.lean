import IGBlueprint.Lib.N35_3FinStoTop
import IGBlueprint.Lib.N36_3CutStop

/-!
# Node 36.3: the common cut seen from another target

The branch to `v` is cut when the gap of a force mark reaches `b`. If the branch to `u` follows the
branch to `v` up to that cut, the same time on the branch to `u` is the first time at which a
function of its own driver and mark reaches `b`. It is therefore a record stop for the law of the
branch to `u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N35_3.Reb
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- The gap of a mark after the change of target, from the position `g` of the old target, the
driver `x` and the mark `y`. -/
def turnGap (g : ℂ) (x y : ℝ) : ℝ :=
  x + fullTurn - y - 2*(1 - star g * cis x).arg + 2*(1 - star g * cis y).arg

/-- The gap of mark `i` for the other branch, read from the branch with the other target at `a`. -/
def otherGap (r : Radial) (i : ℕ) (a : ℂ) (s : ℝ≥0) : ℝ :=
  turnGap (radialMap r.W s a) (r.W s) (r.V i s)

private theorem cis_split (θ x : ℝ) : cis θ * cis (x-θ) = cis x := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem star_cis_neg (θ : ℝ) : star (cis (-θ)) = cis θ := by
  unfold cis
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem lift_gap (θ : ℝ) (g : ℂ) (x y : ℝ) :
    lift35 θ (cis (-θ) * g) x + fullTurn - lift35 θ (cis (-θ) * g) y = turnGap g x y := by
  have h : ∀ z : ℝ, star (cis (-θ) * g) * cis (z-θ) = star g * cis z := fun z => by
    rw [star_mul', star_cis_neg, mul_right_comm, cis_split, mul_comm]
  unfold lift35 turnGap
  rw [h, h]
  ring

/-- The time of the common cut on the other branch. -/
theorem other_cut {K : ℝ} {w : Word} {v u : ℂ} (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v) {r r2 : Radial}
    (h1 : Good r (w.circular K v)) (h2 : Good r2 (w.circular K u)) (i : ℕ)
    (hi : i < (w.circular K v).data.length) {b : ℝ} {τ : ℝ≥0} (ha : tgt v u ∈ radialDomain r.W τ)
    (hb : gapAt r i τ = b) (hfirst : ∀ p < τ, gapAt r i p ≠ b)
    (hsame : ∃ s ∈ unitInterval, (r2.path.map (diskToHalf u)).part 0 s = radialCut35 r v τ) :
    ∃ σ : ℝ≥0, radialCut35 r2 u σ = radialCut35 r v τ ∧ tgt u v ∈ radialDomain r2.W σ ∧
      otherGap r2 i (tgt u v) σ = b ∧ ∀ s < σ, otherGap r2 i (tgt u v) s ≠ b := by
  obtain ⟨s, hs, he⟩ := hsame
  obtain ⟨a, -, hcut⟩ := cut_part35 h1.full hv τ
  have hav := N35_3.Sto.together_swap (hcut.trans he.symm) (available_of_dom35 h1.full hv hu ha hcut)
  obtain ⟨σ, hσ, hdom⟩ := cutParam35 r2 h2.full u v hu hv hne.symm s hs hav
  have hc : radialCut35 r v τ = radialCut35 r2 u σ := he.symm.trans hσ
  obtain ⟨hC, hclk, -⟩ := chain_of_cut h2.full h1.full hu hv hne.symm h2.cW h1.cW hdom hc
    (start_eq hu hv h2 h1)
  have hw := circ_pull hu hv w K
  have hi2 : i < (w.circular K u).data.length := by
    have h : (w.circular K v).data.length = (w.circular K u).data.length := by
      rw [hw]
      exact List.length_map _
    exact h ▸ hi
  have key : ∀ t ≤ σ, otherGap r2 i (tgt u v) t = gapAt r i (clk r2.W (tgt u v) t).toNNReal := by
    intro t ht
    have htm : (t:ℝ) ∈ Icc 0 (σ:ℝ) := ⟨t.2, NNReal.coe_le_coe.2 ht⟩
    have hd := hC.driver_eq t htm
    rw [Real.toNNReal_coe] at hd
    have hget : (w.circular K v).data[i] = (lift35 (ang0 u v) (cen0 u v) ((w.circular K u).data[i]).1,
        ((w.circular K u).data[i]).2) := by
      have h3 : (w.circular K v).data = (w.circular K u).data.map
          fun x => (lift35 (ang0 u v) (cen0 u v) x.1, x.2) := congrArg CircleWord.data hw
      rw [List.getElem_of_eq h3 hi, List.getElem_map]
    have g2 := h2.gap ⟨i, hi2⟩ σ
    have g1 := h1.gap ⟨i, hi⟩ τ
    rw [hclk] at g1
    have e2 : ∀ x, r2.W x + r2.gap (w.circular K u) ⟨i, hi2⟩ x = r2.V i x := fun x => by
      show r2.W x + (r2.V i x + _ - r2.W x) = _
      rw [offset_zero]
      ring
    have e1 : ∀ x, r.W x + r.gap (w.circular K v) ⟨i, hi⟩ x = r.V i x := fun x => by
      show r.W x + (r.V i x + _ - r.W x) = _
      rw [offset_zero]
      ring
    have h0 : r.W 0 + r.gap (w.circular K v) ⟨i, hi⟩ (0:ℝ).toNNReal =
        lift35 (ang0 u v) (cis (-ang0 u v) * tgt u v) (r2.W 0 + r2.gap (w.circular K u) ⟨i, hi2⟩ (0:ℝ).toNNReal) := by
      rw [Real.toNNReal_zero, e2, e1]
      have h3 : r2.V i 0 = ((w.circular K u).data[i]).1 := h2.v0 ⟨i, hi2⟩
      have h4 : r.V i 0 = ((w.circular K v).data[i]).1 := h1.v0 ⟨i, hi⟩
      rw [h3, h4, hget]
      rfl
    have hm := hC.mark_eq g2 g1 h0 t htm
    rw [Real.toNNReal_coe, e2, e1] at hm
    unfold gapAt otherGap
    rw [hd, hm, ← lift_gap (ang r2.W (tgt u v) (ang0 u v) t)]
    unfold cen pos
    rw [Real.toNNReal_coe]
  have hmono := N35_3.Sto.clk_mono h2.cW hdom
  have hz : clk r2.W (tgt u v) 0 = 0 := clk_zero hdom
  refine ⟨σ, hc.symm, hdom, ?_, fun t ht => ?_⟩
  · rw [key σ le_rfl, ← hclk, Real.toNNReal_coe, hb]
  · have htm : (t:ℝ) ∈ Icc 0 (σ:ℝ) := ⟨t.2, NNReal.coe_le_coe.2 ht.le⟩
    have h0 : 0 ≤ clk r2.W (tgt u v) t :=
      hz ▸ hmono.monotoneOn (left_mem_Icc.2 σ.2) htm t.2
    have hlt : clk r2.W (tgt u v) t < τ := by
      rw [hclk]
      exact hmono htm (right_mem_Icc.2 σ.2) (NNReal.coe_lt_coe.2 ht)
    rw [key t ht.le]
    refine hfirst _ ?_
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]
    exact hlt

/-! ### The record stop -/

theorem contOn_otherGap {r : Radial} (hW : Continuous r.W) {i : ℕ} (hV : Continuous (r.V i)) {a : ℂ}
    {T : ℝ≥0} (ha : a ∈ radialDomain r.W T) : ContinuousOn (otherGap r i a) (Iic T) := by
  have hg : ContinuousOn (fun s : ℝ≥0 => radialMap r.W s a) (Iic T) := by
    have h := (contOn_pos ha).comp NNReal.continuous_coe.continuousOn
      (fun s (hs : s ∈ Iic T) => (⟨s.2, NNReal.coe_le_coe.2 hs⟩ : (s:ℝ) ∈ Icc 0 (T:ℝ)))
    refine h.congr fun s _ => ?_
    simp [pos, Function.comp, Real.toNNReal_coe]
  have hlt : ∀ s ∈ Iic T, ‖radialMap r.W s a‖ < 1 := fun s hs => by
    have h := img_mem ha (u := (s:ℝ)) ⟨s.2, NNReal.coe_le_coe.2 hs⟩
    rw [D, mem_ball_zero_iff, radialImageFactor, norm_mul, Real.toNNReal_coe,
      show ‖cis (-r.W s)‖ = 1 from by unfold cis; exact Complex.norm_exp_ofReal_mul_I _,
      mul_one] at h
    exact h
  have harg : ∀ x : ℝ≥0 → ℝ, Continuous x →
      ContinuousOn (fun s => (1 - star (radialMap r.W s a) * cis (x s)).arg) (Iic T) := by
    intro x hx s hs
    have hc : Continuous fun s => cis (x s) := by
      unfold cis
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp hx).mul continuous_const)
    have hcw : ContinuousWithinAt (fun s => 1 - star (radialMap r.W s a) * cis (x s)) (Iic T) s :=
      continuousWithinAt_const.sub
        ((continuous_star.continuousAt.comp_continuousWithinAt (hg s hs)).mul hc.continuousWithinAt)
    refine (Complex.continuousAt_arg (Or.inl ?_)).comp_continuousWithinAt hcw
    have h : ‖star (radialMap r.W s a) * cis (x s)‖ < 1 := by
      rw [norm_mul, norm_star]
      have h1 : ‖cis (x s)‖ = 1 := by
        unfold cis
        exact Complex.norm_exp_ofReal_mul_I _
      rw [h1, mul_one]
      exact hlt s hs
    have h2 := (Complex.re_le_norm _).trans_lt h
    rw [Complex.sub_re, Complex.one_re]
    linarith
  unfold otherGap turnGap
  exact (((hW.add continuous_const).sub hV).continuousOn.sub
    (continuousOn_const.mul (harg _ hW))).add (continuousOn_const.mul (harg _ hV))

/-- The times at which the search has ended. -/
def lateO (a : ℂ) (i : ℕ) (b : ℝ) (n : ℕ) (r : Radial) : Set ℝ≥0 :=
  {s | (n:ℝ≥0) ≤ s ∨ a ∉ radialDomain r.W s ∨ otherGap r i a s = b}

def stopO (a : ℂ) (i : ℕ) (b : ℝ) (n : ℕ) (r : Radial) : ℝ≥0 := sInf (lateO a i b n r)

theorem stopO_le_iff {a : ℂ} {i : ℕ} {b : ℝ} {n : ℕ} {r : Radial} (hr : Full r) (hW : Continuous r.W)
    (hV : Continuous (r.V i)) {t : ℝ≥0} (ht : t < n) :
    stopO a i b n r ≤ t ↔ a ∉ radialDomain r.W t ∨ ∃ s ≤ t, otherGap r i a s = b := by
  constructor
  · intro h
    by_contra hno
    rw [not_or, not_not] at hno
    obtain ⟨ha, hne⟩ := hno
    obtain ⟨δ, hδ, hop⟩ := N35_3.Sto.dom_open hr ha
    set T : ℝ≥0 := t + (δ/2).toNNReal with hT
    have hTc : (T:ℝ) = t + δ/2 := by
      rw [hT, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
    have haT : a ∈ radialDomain r.W T := hop T (by rw [hTc]; linarith)
    have htT : t < T := by
      rw [← NNReal.coe_lt_coe, hTc]
      linarith
    have hcont := contOn_otherGap (i := i) hW hV haT
    have hev : ∀ᶠ s in 𝓝 t, otherGap r i a s ≠ b :=
      (hcont.continuousAt (Iic_mem_nhds htT)).eventually_ne (fun h => hne ⟨t, le_rfl, h⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set c : ℝ≥0 := min (min T n) (t + (ε/2).toNNReal) with hcd
    have htc : t < c := by
      refine lt_min (lt_min htT ht) ?_
      rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
      linarith
    have hlow : ∀ s ∈ lateO a i b n r, c ≤ s := by
      intro s hs
      by_contra hcs
      rw [not_le] at hcs
      rcases hs with hs | hs | hs
      · exact absurd (hcs.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (not_lt.2 hs)
      · exact hs (dom_le haT (hcs.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
      · rcases le_or_gt s t with hst | hst
        · exact hne ⟨s, hst, hs⟩
        · refine hball ?_ hs
          have h1 : (s:ℝ) < t + ε/2 := by
            have h2 := NNReal.coe_lt_coe.2 (hcs.trans_le (min_le_right _ _))
            rwa [NNReal.coe_add, Real.coe_toNNReal _ (by linarith)] at h2
          have h3 : (t:ℝ) < s := NNReal.coe_lt_coe.2 hst
          rw [NNReal.dist_eq, abs_of_pos (by linarith)]
          linarith
    have hne' : (lateO a i b n r).Nonempty := ⟨n, Or.inl le_rfl⟩
    exact absurd (htc.trans_le ((le_csInf hne' hlow).trans h)) (lt_irrefl _)
  · rintro (h | ⟨s, hs, he⟩)
    · exact csInf_le (OrderBot.bddBelow _) (Or.inr (Or.inl h))
    · exact (csInf_le (OrderBot.bddBelow (lateO a i b n r)) (Or.inr (Or.inr he))).trans hs

theorem stopO_of_le {a : ℂ} {i : ℕ} {b : ℝ} {n : ℕ} {r : Radial} {t : ℝ≥0} (h : (n:ℝ≥0) ≤ t) :
    stopO a i b n r ≤ t :=
  (csInf_le (OrderBot.bddBelow (lateO a i b n r)) (Or.inl le_rfl)).trans h

theorem stopO_eq {a : ℂ} {i : ℕ} {b : ℝ} {n : ℕ} {r : Radial} {σ : ℝ≥0} (ha : a ∈ radialDomain r.W σ)
    (hb : otherGap r i a σ = b) (hfirst : ∀ s < σ, otherGap r i a s ≠ b) (hn : σ < n) :
    stopO a i b n r = σ := by
  have hmem : σ ∈ lateO a i b n r := Or.inr (Or.inr hb)
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) hmem) (le_csInf ⟨σ, hmem⟩ fun s hs => ?_)
  by_contra h
  rw [not_le] at h
  rcases hs with hs | hs | hs
  · exact absurd (h.trans hn) (not_lt.2 hs)
  · exact hs (dom_le ha h.le)
  · exact hfirst s h hs

/-- The gap, read from a code of the driver and the path of the mark. -/
def otherR (a : ℂ) (s : ℝ≥0) (x : PCode × (ℝ≥0 → ℝ)) : ℝ :=
  turnGap (diskMapRead (x.1, s, a)) (decodeAngle x.1 s) (x.2 s)

private theorem measurable_otherR (a : ℂ) (s : ℝ≥0) : Measurable (otherR a s) := by
  have hg : Measurable fun x : PCode × (ℝ≥0 → ℝ) => diskMapRead (x.1, s, a) :=
    measurable_diskMapRead.comp (measurable_fst.prodMk measurable_const)
  have hW : Measurable fun x : PCode × (ℝ≥0 → ℝ) => decodeAngle x.1 s :=
    measurable_decodeAngle_eval.comp (measurable_fst.prodMk measurable_const)
  have hV : Measurable fun x : PCode × (ℝ≥0 → ℝ) => x.2 s := (measurable_pi_apply s).comp measurable_snd
  have harg : ∀ y : PCode × (ℝ≥0 → ℝ) → ℝ, Measurable y →
      Measurable fun x => (1 - star (diskMapRead (x.1, s, a)) * cis (y x)).arg := by
    intro y hy
    have hc : Continuous cis := by
      unfold cis
      fun_prop
    exact Complex.measurable_arg.comp
      (measurable_const.sub ((continuous_star.measurable.comp hg).mul (hc.measurable.comp hy)))
  unfold otherR turnGap
  exact (((hW.add_const _).sub hV).sub ((harg _ hW).const_mul _)).add ((harg _ hV).const_mul _)

private theorem otherR_held {a : ℂ} {r : Radial} (hW : Continuous r.W) (i : ℕ) {s t : ℝ≥0} (h : s ≤ t)
    (ha : a ∈ radialDomain r.W t) :
    otherR a s (enc (N35_3.Sto.held r.W t), N35_3.Sto.held (r.V i) t) = otherGap r i a s := by
  have hc : Continuous (N35_3.Sto.held r.W t) := hW.comp (continuous_const.min continuous_id)
  have he : EqOn (N35_3.Sto.held r.W t) r.W (Iic s) := N35_3.Sto.held_eq h
  have hd : radialDomain (N35_3.Sto.held r.W t) s = radialDomain r.W s :=
    N27_1.DiskCongr.radialDomain_congr he
  have hm : radialMap (N35_3.Sto.held r.W t) s = radialMap r.W s := N27_1.DiskCongr.radialMap_congr he
  have hread : diskMapRead (enc (N35_3.Sto.held r.W t), s, a) = radialMap r.W s a := by
    unfold diskMapRead
    simp only [decodeAngle_enc hc]
    rw [hd, hm]
    exact ite_eq_left (dom_le ha h)
  unfold otherR otherGap
  dsimp only
  rw [hread, decodeAngle_enc hc, he (mem_Iic.2 le_rfl)]
  show turnGap _ _ (r.V i (min t s)) = _
  rw [min_eq_right h]

/-- The other target has left the domain by time `t`, or the gap has been visited. -/
def seen (a : ℂ) (i : ℕ) (b : ℝ) (t : ℝ≥0) : Set N20_1Z.Hist :=
  {h | a ∉ radialDomain (decodeAngle (enc h.1)) t} ∪
    ⋂ n : ℕ, ⋃ q : ℚ,
      {h | |otherR a (min t (q : ℝ).toNNReal) (enc h.1, h.2.1 i) - b| ≤ 1 / ((n : ℝ) + 1)}

private theorem measurableSet_seen (a : ℂ) (i : ℕ) (b : ℝ) (t : ℝ≥0) : MeasurableSet (seen a i b t) := by
  have h1 : Measurable fun h : N20_1Z.Hist => enc h.1 := measurable_enc.comp measurable_fst
  have h2 : Measurable fun h : N20_1Z.Hist => h.2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  refine MeasurableSet.union ?_ (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_)
  · have h : Measurable fun h : N20_1Z.Hist => ((enc h.1, t, a) : DiskFlowInput) := h1.prodMk measurable_const
    exact (h measurableSet_diskSurvives).compl
  · exact measurableSet_le (((measurable_otherR a _).comp (h1.prodMk h2)).sub measurable_const).abs
      measurable_const

private theorem mem_seen {a : ℂ} {i : ℕ} {b : ℝ} {r : Radial} (hW : Continuous r.W) (hV : Continuous (r.V i))
    (t : ℝ≥0) :
    r.past t ∈ seen a i b t ↔ a ∉ radialDomain r.W t ∨ ∃ s ≤ t, otherGap r i a s = b := by
  have hc : Continuous (N35_3.Sto.held r.W t) := hW.comp (continuous_const.min continuous_id)
  have hd : radialDomain (N35_3.Sto.held r.W t) t = radialDomain r.W t :=
    N27_1.DiskCongr.radialDomain_congr (N35_3.Sto.held_eq le_rfl)
  show (a ∉ radialDomain (decodeAngle (enc (N35_3.Sto.held r.W t))) t ∨
      r.past t ∈ ⋂ n : ℕ, ⋃ q : ℚ,
        {h : N20_1Z.Hist | |otherR a (min t (q : ℝ).toNNReal) (enc h.1, h.2.1 i) - b| ≤ 1 / ((n : ℝ) + 1)}) ↔ _
  rw [decodeAngle_enc hc, hd]
  by_cases ha : a ∈ radialDomain r.W t
  swap
  · exact iff_of_true (Or.inl ha) (Or.inl ha)
  rw [or_iff_right (not_not_intro ha), or_iff_right (not_not_intro ha)]
  have hg : Continuous fun s => otherGap r i a (min t s) :=
    (contOn_otherGap hW hV ha).comp_continuous (continuous_const.min continuous_id) fun s => mem_Iic.2 (min_le_left t s)
  have h1 : (∃ s ≤ t, otherGap r i a s = b) ↔ ∃ s ≤ t, otherGap r i a (min t s) = b := by
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [min_eq_right hs]
  rw [h1, visit_iff_samples hg t b]
  simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  refine forall_congr' fun n => exists_congr fun q => ?_
  have h2 : otherR a (min t (q : ℝ).toNNReal) (enc (r.past t).1, (r.past t).2.1 i) =
      otherGap r i a (min t (q : ℝ).toNNReal) :=
    otherR_held hW i (min_le_left _ _) ha
  rw [h2, ← min_assoc, min_self]

/-- The stop is a stop of the record of the branch. -/
theorem recordStop_stopO {P : Measure Radial} {a : ℂ} {i : ℕ} {b : ℝ} (n : ℕ)
    (hP : ∀ᵐ r ∂P, Full r ∧ Continuous r.W ∧ Continuous (r.V i)) :
    RecordStop P Radial.past (stopO a i b n) := by
  have hknown (t : ℝ≥0) : Known P (observed fun r : Radial => r.past t) {r | stopO a i b n r ≤ t} := by
    by_cases h : (n:ℝ≥0) ≤ t
    · refine ⟨univ, @MeasurableSet.univ Radial (observed fun r : Radial => r.past t), ?_⟩
      filter_upwards with r
      exact iff_of_true (stopO_of_le h) trivial
    · refine ⟨(fun r : Radial => r.past t) ⁻¹' seen a i b t, ⟨_, measurableSet_seen a i b t, rfl⟩, ?_⟩
      filter_upwards [hP] with r hr
      exact (stopO_le_iff hr.1 hr.2.1 hr.2.2 (not_le.1 h)).trans (mem_seen hr.2.1 hr.2.2 t).symm
  refine ⟨?_, hknown⟩
  have hnull (t : ℝ≥0) : NullMeasurableSet {r | stopO a i b n r ≤ t} P := by
    obtain ⟨E, hE, he⟩ := hknown t
    exact ⟨E, (N20_1Z.measurable_past t).comap_le E hE, Filter.eventuallyEq_set.2 he⟩
  have h2 := measurable_of_Iic (δ := NullMeasurableSpace Radial P) (f := stopO a i b n) hnull
  exact (show NullMeasurable (stopO a i b n) P from fun E hE => h2 hE).aemeasurable

end IGBlueprint.Lib.N36_3
