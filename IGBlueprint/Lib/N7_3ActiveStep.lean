import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N2_8Four
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N4_5FrozenObserve
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N62_4ForceCarrier
import IGBlueprint.S04Path
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N4_1IntervalClearance
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N15_3Up
import InteractingSLE.Spec.Supplement.SB2LkDom

/-!
# Node 7.3, Module 2: Active-step regularity, opposite-ray avoidance, and conditional field laws

For any `hk : ordinary k`, `s : Side`, and `w : Word` with `PassWordOK k s w` and `w.ready`:
1. `ae_disjoint_opp_ray_of_passWordOK`: a.s. under `chordal k w`, `Disjoint c.trace s.opp.physicalRay`
   (using `N5_1Full.n5_1_full` off `w.marks` and `n4_3` at the finitely many marks on `s.opp.ray`,
   where `terminalLeft` / `terminalRight ≤ k/2 - 4 < avoid k`, valid at BOTH finite and infinite lifetime).
2. `ae_stage_regular_of_passWordOK`: a.s. under `coupled k w`, `(a, h)` is a regular `SimpleStage`
   avoiding `s.opp.physicalRay`, satisfying:
   - if `a.life < ⊤`: `PassWordOK k s (a.reword w a.life.toNNReal)` and
     `sepSiteCount s (a.reword w a.life.toNNReal) < sepSiteCount s w`;
   - if `a.life = ⊤`: `halfChord a.path`, `a.path.Simple`, `(incident a.path s.opp.sign).ofChord a.path`,
     and `(incident a.path s.opp.sign).base = s.opp.physicalRay`.
3. `stageMean_tendstoUniformlyOn_horizon`: uniform convergence of `N4_5W.stageMean k w a r z` as
   `r ↑ t = a.life.toNNReal` on compact subsets of `H \ a.hull t` via `N4_5W.uExt_eqOn_jumpSum` +
   `N4_5Y.tendsto_jumpSum_prod`.
4. `condKernel_active_and_pocket`: under `(paired k w).map Prod.fst`, for a.e. `c` (with `a := G c`):
   - if `a.life < ⊤`: `((paired k w).condKernel c).map (fun h => a.active k h a.life.toNNReal) =
     (a.reword w a.life.toNNReal).field k`;
   - if `a.life = ⊤`: for every `q : Pocket` with `q.ofChord c` and `q.exit = pole`,
     `((paired k w).condKernel c).map (q.inPocket k) =
       gffLaw hWin (Classical.epsilon (IsBoundedHarmonicExtension (q.pocketHeights w k) (q.changes w)))`.
5. `coupled_active_disintegration`: rectangle disintegration identities under `(w.field k)` for
   `sampleStage (k, w, h)` in both the finite-lifetime (`a.active`) and infinite-lifetime (`q.inPocket`)
   branches.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3ActiveStep

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra
open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5ZS
open IGBlueprint.Lib.N4_5KernelMean IGBlueprint.Lib.N4_5KernelUnion
open IGBlueprint.Lib.N4_5MeanAtTime IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5MeanObserve
open InteractingSLE.Certify2426

local notation "QH" => QuantumZipper.H

/-- Extended full-ray pocket bundle derived directly from `N7_3Pocket.full_ray_pocket`:
provides `N9_8.ispec`, `q.ofChord`, `q.side = s`, `q.base = s.physicalRay`,
`q.first = 0`, `q.last = 1`, `q.entry = pt 0`, and `q.exit = pole`! -/
theorem full_ray_pocket_ext {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) :
    let q := incident c s.sign
    N9_8.ispec c s.sign q ∧ q.ofChord c ∧ q.side = s ∧ q.base = s.physicalRay ∧
    q.first = 0 ∧ q.last = 1 ∧ q.entry = pt 0 ∧ q.exit = pole := by
  intro q
  obtain ⟨hisp, hside, hbase⟩ := N7_3Pocket.full_ray_pocket hs hc hdisj
  have hof : q.ofChord c := hisp.1
  have hcont : ContinuousOn q.chart (closure half) := hof.2.2.2.2.1.1.1.2
  have hinj : InjOn q.chart (closure half) := hof.2.2.2.2.1.2
  have hray_sub_cl : s.physicalRay ⊆ closure half := by
    rintro _ ⟨x, _, rfl⟩; exact N4_5J.realPt_mem_closure x
  have hcl_sub : closure s.physicalRay ⊆ closure half := closure_minimal hray_sub_cl isClosed_closure
  have hray_img : q.chart '' s.physicalRay = s.physicalRay := by
    have hb : q.base = q.chart '' q.side.physicalRay := rfl
    have := hbase; rw [hb, hside] at this; exact this
  have hcl_img : q.chart '' closure s.physicalRay = closure s.physicalRay := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      rw [← hray_img]
      refine mem_closure_iff.2 fun U hUo hwU => ?_
      have hc := (hcont.mono hcl_sub) w hw
      obtain ⟨V, hVo, hwV, hVU⟩ := mem_nhdsWithin.1 (hc.preimage_mem_nhdsWithin (hUo.mem_nhds hwU))
      obtain ⟨y, hyV, hyr⟩ := mem_closure_iff.1 hw V hVo hwV
      exact ⟨q.chart y, hVU ⟨hyV, subset_closure hyr⟩, mem_image_of_mem _ hyr⟩
    · have hcomp : IsCompact (closure s.physicalRay) := isClosed_closure.isCompact
      have hcl_im : IsClosed (q.chart '' closure s.physicalRay) :=
        (hcomp.image_of_continuousOn (hcont.mono hcl_sub)).isClosed
      exact closure_minimal (fun x hx => by
        rw [← hray_img] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, subset_closure hy, rfl⟩) hcl_im
  have h0_mem_cl : pt 0 ∈ closure s.physicalRay := by
    refine mem_closure_of_tendsto (b := atTop)
      (f := fun n : ℕ => realPt (s.sign * (1 / ((n : ℝ) + 1)))) ?_ ?_
    · have h0' : Tendsto (fun n : ℕ => s.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hc' := ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0).comp h0'
      simpa only [Function.comp_def, realPt, pt, Complex.ofReal_zero] using hc'
    · exact Eventually.of_forall fun n => ⟨s.sign * (1 / ((n : ℝ) + 1)), by
        show 0 < s.sign * (s.sign * (1 / ((n : ℝ) + 1)))
        rw [← mul_assoc, Side.sign_sq, one_mul]; positivity, rfl⟩
  have hpole_mem_cl : pole ∈ closure s.physicalRay := by
    refine mem_closure_of_tendsto (b := atTop)
      (f := fun n : ℕ => realPt (s.sign * ((n : ℝ) + 1))) ?_ ?_
    · have ht1 : Tendsto (fun n : ℕ => ((s.sign * ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (Filter.coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) + 1) (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hsabs : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsabs, one_mul, abs_of_pos (by positivity)]
      exact OnePoint.tendsto_coe_infty.comp ht1
    · exact Eventually.of_forall fun n => ⟨s.sign * ((n : ℝ) + 1), by
        show 0 < s.sign * (s.sign * ((n : ℝ) + 1))
        rw [← mul_assoc, Side.sign_sq, one_mul]; positivity, rfl⟩
  have hcl_cases : ∀ w ∈ closure s.physicalRay, w = pt 0 ∨ w = pole ∨ w ∈ s.physicalRay := fun w hw => by
    cases w using OnePoint.rec with
    | infty => exact Or.inr (Or.inl rfl)
    | coe z =>
      have him0 : z.im = 0 := by
        by_contra hne
        have hopen : IsOpen (pt '' {u : ℂ | u.im ≠ 0}) :=
          OnePoint.isOpenMap_coe _ (isOpen_ne_fun Complex.continuous_im continuous_const)
        obtain ⟨_, ⟨u, hu, heq⟩, ⟨x, _, hrx⟩⟩ := mem_closure_iff.1 hw _ hopen ⟨z, hne, rfl⟩
        have : u = (x : ℂ) := OnePoint.coe_injective (heq.trans hrx.symm)
        exact hu (by simp [this])
      have hnn : 0 ≤ s.sign * z.re := by
        by_contra hlt; push_neg at hlt
        have hopen : IsOpen (pt '' {u : ℂ | s.sign * u.re < 0}) :=
          OnePoint.isOpenMap_coe _ (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)
        obtain ⟨_, ⟨u, hu, heq⟩, ⟨x, hxr, hrx⟩⟩ := mem_closure_iff.1 hw _ hopen ⟨z, hlt, rfl⟩
        have : u = (x : ℂ) := OnePoint.coe_injective (heq.trans hrx.symm)
        have hpos : 0 < s.sign * x := hxr
        change s.sign * u.re < 0 at hu
        rw [this, Complex.ofReal_re] at hu; linarith
      by_cases hre0 : z.re = 0
      · left; exact congrArg pt (Complex.ext hre0 him0)
      · right; right
        have hpos : 0 < s.sign * z.re := lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero (by cases s <;> norm_num [Side.sign]) hre0))
        exact ⟨z.re, hpos, by change pt (z.re : ℂ) = pt z; exact congrArg pt (Complex.ext rfl (by simpa using him0.symm))⟩
  have hnot_ray_end : ∀ w ∈ ({pt 0, pole} : Set Sph), q.chart w = pt 0 ∨ q.chart w = pole := fun w hw => by
    have hw_cl : w ∈ closure s.physicalRay := by rcases hw with rfl | rfl; exact h0_mem_cl; exact hpole_mem_cl
    have hqw_cl : q.chart w ∈ closure s.physicalRay := hcl_img ▸ mem_image_of_mem _ hw_cl
    rcases hcl_cases _ hqw_cl with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      obtain ⟨y, hy_ray, hy_eq⟩ := hray_img.symm ▸ h3
      have hwy := hinj (hcl_sub hw_cl) (hray_sub_cl hy_ray) hy_eq.symm
      rw [hwy] at hw
      obtain ⟨x, hxr, hxe⟩ := hy_ray
      rcases hw with h0 | hp
      · have h0x := Complex.ofReal_injective (OnePoint.coe_injective (by simpa [realPt, pt] using hxe.trans h0))
        rw [h0x] at hxr; simp [Side.ray] at hxr
      · have hp' : y = pole := hp
        exact OnePoint.coe_ne_infty (x : ℂ) (hxe.trans hp')
  have h0_end : q.chart (pt 0) = pt 0 := by
    rcases hnot_ray_end (pt 0) (Or.inl rfl) with h0 | hp
    · exact h0
    · exfalso
      have hrun : c.run q.first = c.run 1 := hof.2.2.2.2.1.1.2.1.symm.trans (hp.trans hc.2.1.symm)
      have hfq : q.first = 1 := hs ⟨hof.1, (hof.2.1.trans_le hof.2.2.1).le⟩ ⟨zero_le_one, le_rfl⟩ hrun
      linarith [hof.2.1, hof.2.2.1]
  have hpole_end : q.chart pole = pole := by
    rcases hnot_ray_end pole (Or.inr rfl) with h0 | hp
    · exfalso
      have := hinj (hcl_sub hpole_mem_cl) (hcl_sub h0_mem_cl) (h0.trans h0_end.symm)
      exact OnePoint.coe_ne_infty 0 this.symm
    · exact hp
  have hfirst : q.first = 0 :=
    hs ⟨hof.1, (hof.2.1.trans_le hof.2.2.1).le⟩ ⟨le_rfl, zero_le_one⟩
      (hof.2.2.2.2.1.1.2.1.symm.trans (h0_end.trans hc.1.symm))
  have hlast : q.last = 1 :=
    hs ⟨hof.1.trans hof.2.1.le, hof.2.2.1⟩ ⟨zero_le_one, le_rfl⟩
      (hof.2.2.2.2.1.1.2.2.symm.trans (hpole_end.trans hc.2.1.symm))
  exact ⟨hisp, hof, hside, hbase, hfirst, hlast, h0_end, hpole_end⟩

/-! ### 1. Exact period/terminal algebra and opposite-ray avoidance for any `PassWordOK` ready word -/

theorem period_eq_four_sub_mul_lam {k : ℝ} (hk : 0 < k) :
    period k = (4 - k) * lam k := by
  have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hsq2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  unfold period chi lam QuantumZipper.chiC InteractingSLE.sleLambda
  field_simp [hsq]
  nlinarith [hsq2]

theorem heightsPlus_eq_of_pos {k x : ℝ} {w : Word} (hw : w.ordered) (hx : 0 < x) :
    heightsPlus w k x = lam k * (1 + w.cum .right x) := by
  have hfin : (w.marks).Finite := N4_5J.marks_fin w
  have habove : (w.marks ∩ Ioi x).Finite := hfin.subset inter_subset_left
  let x₁ : ℝ := if h : (w.marks ∩ Ioi x).Nonempty then sInf (w.marks ∩ Ioi x) else x + 1
  have hx₁_gt : x < x₁ := by
    dsimp only [x₁]; split_ifs with hne
    · exact (habove.isClosed.csInf_mem hne habove.bddBelow).2
    · linarith
  have hev : ∀ᶠ y in 𝓝[>] x, w.heights k y = lam k * (1 + w.cum .right x) := by
    filter_upwards [Ioo_mem_nhdsGT hx₁_gt] with y hy
    have hypos : 0 < y := hx.trans hy.1
    have hlam : Real.pi / Real.sqrt k = lam k := rfl
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_neg (not_lt.2 hypos.le), hlam]
    congr 2
    unfold Word.cum Word.atSide Word.xR Word.ρR
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge0 := hw.2.2.2 j
    have hno : ¬ (x < w.xR j ∧ w.xR j ≤ y) := by
      rintro ⟨h1, h2⟩
      have hm : w.xR j ∈ w.marks ∩ Ioi x := ⟨Or.inr (Or.inr ⟨j, rfl⟩), h1⟩
      dsimp only [x₁] at hy
      split_ifs at hy with hne
      · have hle := csInf_le habove.bddBelow hm; linarith [hy.2]
      · exact hne ⟨w.xR j, hm⟩
    have hiff : w.xR j ≤ y ↔ |w.xR j| ≤ x := by
      rw [abs_of_nonneg hge0]
      exact ⟨fun hle => by by_contra hgt; exact hno ⟨not_le.1 hgt, hle⟩,
        fun hle => hle.trans hy.1.le⟩
    change (if (w.right.get j).1 ≤ y then (w.right.get j).2 else 0) =
      if |(w.right.get j).1| ≤ x then (w.right.get j).2 else 0
    simp only [Word.xR] at hiff
    by_cases h : (w.right.get j).1 ≤ y
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]
  exact ((tendsto_const_nhds (x := lam k * (1 + w.cum .right x))).congr'
    (hev.mono fun _ h => h.symm)).limUnder_eq

theorem heightsMinus_eq_of_neg {k x : ℝ} {w : Word} (hw : w.ordered) (hx : x < 0) :
    heightsMinus w k x = -lam k * (1 + w.cum .left |x|) := by
  have hfin : (w.marks).Finite := N4_5J.marks_fin w
  have hbelow : (w.marks ∩ Iio x).Finite := hfin.subset inter_subset_left
  let x₁ : ℝ := if h : (w.marks ∩ Iio x).Nonempty then sSup (w.marks ∩ Iio x) else x - 1
  have hx₁_lt : x₁ < x := by
    dsimp only [x₁]; split_ifs with hne
    · exact (hbelow.isClosed.csSup_mem hne hbelow.bddAbove).2
    · linarith
  have hev : ∀ᶠ y in 𝓝[<] x, w.heights k y = -lam k * (1 + w.cum .left |x|) := by
    filter_upwards [Ioo_mem_nhdsLT hx₁_lt] with y hy
    have hyneg : y < 0 := hy.2.trans hx
    have hlam : Real.pi / Real.sqrt k = lam k := rfl
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_pos hyneg, hlam]
    congr 2
    unfold Word.cum Word.atSide Word.xL Word.ρL
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle0 := hw.2.1 i
    have hno : ¬ (y < w.xL i ∧ w.xL i < x) := by
      rintro ⟨h1, h2⟩
      have hm : w.xL i ∈ w.marks ∩ Iio x := ⟨Or.inr (Or.inl ⟨i, rfl⟩), h2⟩
      dsimp only [x₁] at hy
      split_ifs at hy with hne
      · have hle := le_csSup hbelow.bddAbove hm; linarith [hy.1]
      · exact hne ⟨w.xL i, hm⟩
    have hne_y : w.xL i ≠ y := by
      intro heq
      have hm : w.xL i ∈ w.marks ∩ Iio x := ⟨Or.inr (Or.inl ⟨i, rfl⟩), heq.symm ▸ hy.2⟩
      dsimp only [x₁] at hy
      split_ifs at hy with hne
      · have hle := le_csSup hbelow.bddAbove hm; linarith [hy.1]
      · exact hne ⟨w.xL i, hm⟩
    have hiff : y < w.xL i ↔ |w.xL i| ≤ |x| := by
      rw [abs_of_nonpos hle0, abs_of_neg hx]
      constructor
      · intro hlt
        by_contra hgt; push_neg at hgt
        exact hno ⟨hlt, by linarith⟩
      · intro hle; linarith [hy.2]
    change (if y < (w.left.get i).1 then (w.left.get i).2 else 0) =
      if |(w.left.get i).1| ≤ |x| then (w.left.get i).2 else 0
    simp only [Word.xL] at hiff
    by_cases h : y < (w.left.get i).1
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]
  exact ((tendsto_const_nhds (x := -lam k * (1 + w.cum .left |x|))).congr'
    (hev.mono fun _ h => h.symm)).limUnder_eq

theorem not_terminal_of_ge_avoid {k x : ℝ} {s : Side} {w : Word}
    (hk : ordinary k) (hw : w.ordered) (hx : x ∈ s.ray) (hge : avoid k ≤ w.cum s |x|) :
    ¬ (avoid k ≤ terminalLeft w k x ∧ avoid k ≤ terminalRight w k x) := by
  have hlam_pos : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hper := period_eq_four_sub_mul_lam hk.1
  cases s
  · have hxn : x < 0 := by
      have : 0 < (-1 : ℝ) * x := hx; linarith
    intro ⟨_, hR⟩
    unfold terminalRight at hR
    rw [if_pos hxn, heightsMinus_eq_of_neg hw hxn, hper] at hR
    have hval : (-lam k * (1 + w.cum .left |x|) - (4 - k) * lam k) / lam k - 1 =
        k - 6 - w.cum .left |x| := by
      field_simp [hlam_pos.ne']; ring
    rw [hval] at hR
    unfold avoid at hge hR
    linarith
  · have hxp : 0 < x := by
      have : 0 < (1 : ℝ) * x := hx; linarith
    intro ⟨hL, _⟩
    unfold terminalLeft at hL
    rw [if_pos hxp, heightsPlus_eq_of_pos hw hxp, hper] at hL
    have hval : -(lam k * (1 + w.cum .right x) + (4 - k) * lam k) / lam k - 1 =
        k - 6 - w.cum .right x := by
      field_simp [hlam_pos.ne']; ring
    rw [hval] at hL
    rw [abs_of_pos hxp] at hge
    unfold avoid at hge hL
    linarith

/-- On a regular simple stage whose path misses a punctured neighborhood of `x ≠ 0` on `ℝ`,
visiting `realPt x` produces a `FreshLanding a.path x`. -/
theorem freshLanding_of_isolated_real_visit {a : Stage} {x : ℝ}
    (hg : a.generated) (hs : N2_8.SimpleStage a) (hx0 : x ≠ 0)
    (hvis : realPt x ∈ a.path.trace)
    (hiso : ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → y ≠ x → realPt y ∉ a.path.trace) :
    FreshLanding a.path x := by
  obtain ⟨δ, hδ, hδ_miss⟩ := hiso
  set c := a.path
  have hcont : Continuous c.run := N17_2Window.continuous_run c
  have hc0 : c.run 0 = pt 0 := by
    have hgood := PathMeasurable.good_of_generated hg
    change a.path.start = pt 0
    rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.start_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
    simp [Stage.fromTime, hg.1.1]
  -- `c.run` is continuous on `[0, 1]`, hits `realPt x`, and starts at `pt 0 ≠ realPt x`
  have hgood := PathMeasurable.good_of_generated hg
  have hc_raw : c = Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.path_eq_raw hgood
  have hraw_val : ∀ u : unitInterval, PathMeasurable.raw a u = a.fromTime u := fun u => by
    rw [PathMeasurable.raw_apply, if_pos hgood]
  -- Every point `c.run u` (`u < 1`) lies in `{pt (a.η r) | r < a.life}` (or `a.endPoint` only if `u = 1` or `a.life < ⊤` with `a.endPoint = pt (a.η a.life.toNNReal)`):
  have hrun_mem_eta : ∀ u ∈ Ico (0 : ℝ) 1, ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ a.life ∧ c.run u = pt (a.η r) := by
    intro u hu
    have hmem : c.run u ∈ c.trace := ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
    rw [hc_raw, N15_3G1Cut.trace_ofRaw] at hmem
    rw [hc_raw]
    obtain ⟨v, hv⟩ := hmem
    rw [hraw_val] at hv
    unfold Stage.fromTime at hv
    by_cases hv1 : (v : ℝ) < 1
    · rw [if_pos hv1] at hv
      set r := ((v : ℝ) / (1 - (v : ℝ))).toNNReal
      by_cases hr_le : (r : ℝ≥0∞) ≤ a.life
      · exact ⟨r, hr_le, hv.symm⟩
      · have htop : a.life ≠ ⊤ := fun ht => hr_le (ht ▸ le_top)
        have hfrz : a.η r = a.η a.life.toNNReal := hg.2.2.1 r (by
          exact (not_le.1 hr_le).le)
        exact ⟨a.life.toNNReal, (ENNReal.coe_toNNReal htop).le, hv.symm.trans (congrArg pt hfrz)⟩
    · rw [if_neg hv1] at hv
      by_cases htop : a.life = ⊤
      · exfalso
        have hv_pole : (Curve.ofRaw (PathMeasurable.raw a)).run u = pole := hv.symm.trans (by simp [Stage.endPoint, htop])
        have hLpos : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
          refine N5_2.clock_pos_of_ne (PathMeasurable.raw a) (a := 0) (b := 1) ?_
          rw [hraw_val 0, hraw_val 1]; unfold Stage.fromTime
          simp [Stage.endPoint, htop, hg.1.1, pole, pt]
        obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos ⟨u, ⟨hu.1, hu.2.le⟩⟩
        have hrun_w : c.run u = PathMeasurable.raw a w := by
          rw [N61_1.run_of_mem ⟨hu.1, hu.2.le⟩, ← hw, ← N1_2.run_eq_rep]
          exact N4_5ZF.run_Phi_raw hg hLpos w
        have hw1 : w = 1 := by
          by_contra hw_ne
          have hw_lt : (w : ℝ) < 1 := lt_of_le_of_ne w.2.2 (fun h => hw_ne (Subtype.ext h))
          have h1 : PathMeasurable.raw a w = pole := hrun_w.symm.trans (hc_raw.symm ▸ hv_pole)
          rw [hraw_val] at h1; unfold Stage.fromTime at h1
          rw [if_pos hw_lt] at h1; exact OnePoint.coe_ne_infty _ h1
        rw [hw1, N4_3Rep.Phi_one _ hLpos] at hw
        exact hu.2.ne (congrArg Subtype.val hw).symm
      · simp only [Stage.endPoint, htop, ↓reduceIte] at hv
        exact ⟨a.life.toNNReal, (ENNReal.coe_toNNReal htop).le, hv.symm⟩
  let S : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | c.run u = realPt x}
  have hSc : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  have hSne : S.Nonempty := by
    obtain ⟨u, hu, hux⟩ := hvis; exact ⟨u, hu, hux⟩
  set b := sInf S
  have hb_mem : b ∈ S := hSc.csInf_mem hSne ⟨0, fun _ hu => hu.1.1⟩
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hb_mem.1.1 ?_
    intro h0
    have h1 := hb_mem.2; rw [← h0, hc0] at h1
    exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
  have hb_first : realPt x ∉ c.run '' Ico 0 b := by
    rintro ⟨u, ⟨hu0, hub⟩, hux⟩
    exact not_le.2 hub (csInf_le ⟨0, fun _ hv => hv.1.1⟩ ⟨⟨hu0, hub.le.trans hb_mem.1.2⟩, hux⟩)
  have hrun_half_or_real : ∀ u ∈ Ico (0 : ℝ) 1, ∃ z : ℂ, c.run u = pt z ∧ 0 ≤ z.im := fun u hu => by
    obtain ⟨r, hr_le, hr⟩ := hrun_mem_eta u hu
    exact ⟨a.η r, hr, hg.2.1 r hr_le⟩
  have hinj_Icc : InjOn c.run (Icc 0 b) := by
    -- On `Ico 0 1`, `c = Curve.ofRaw (raw a)` is injective because `a.η` is injective on `[0, a.life)` (`hs.1`)!
    -- Clean direct proof of `InjOn c.run (Ico 0 b)`:
    have hinj_Ico : InjOn c.run (Ico 0 b) := by
      intro u hu v hv huv
      by_contra hne
      have hLpos : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
        by_contra h0
        have h0' : Curve.clock (PathMeasurable.raw a) 1 = 0 :=
          le_antisymm (not_lt.1 h0) (N4_3Rep.clock_nonneg _ _)
        have htr : c.trace = {PathMeasurable.raw a 0} := by
          rw [hc_raw, N4_1.trace_ofRaw]
          ext z; simp only [mem_range, mem_singleton_iff]
          exact ⟨fun ⟨s, hs⟩ => hs ▸ (N4_3Rep.eq_of_clock_eq (PathMeasurable.raw a) (show (0 : unitInterval) ≤ s from s.2.1)
            (le_antisymm ((N4_3Rep.clock_zero _).trans_le (N4_3Rep.clock_nonneg _ _))
              ((N4_3Rep.clock_mono _ (show s ≤ 1 from s.2.2)).trans (h0'.trans (N4_3Rep.clock_zero _).symm).le))).symm, fun hz => ⟨0, hz.symm⟩⟩
        have hb_mem_tr : c.run b ∈ ({PathMeasurable.raw a 0} : Set Sph) := htr ▸ ⟨b, hb_mem.1, rfl⟩
        have h0_mem_tr : c.run 0 ∈ ({PathMeasurable.raw a 0} : Set Sph) := htr ▸ ⟨0, unitInterval.zero_mem, rfl⟩
        have hEq : c.run b = c.run 0 := (mem_singleton_iff.1 hb_mem_tr).trans (mem_singleton_iff.1 h0_mem_tr).symm
        rw [hb_mem.2, hc0] at hEq
        exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective hEq))
      obtain ⟨w₁, hw₁⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos ⟨u, ⟨hu.1, hu.2.le.trans hb_mem.1.2⟩⟩
      obtain ⟨w₂, hw₂⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos ⟨v, ⟨hv.1, hv.2.le.trans hb_mem.1.2⟩⟩
      have hru : c.run u = PathMeasurable.raw a w₁ := by
        rw [N61_1.run_of_mem ⟨hu.1, hu.2.le.trans hb_mem.1.2⟩, ← hw₁, ← N1_2.run_eq_rep]
        exact N4_5ZF.run_Phi_raw hg hLpos w₁
      have hrv : c.run v = PathMeasurable.raw a w₂ := by
        rw [N61_1.run_of_mem ⟨hv.1, hv.2.le.trans hb_mem.1.2⟩, ← hw₂, ← N1_2.run_eq_rep]
        exact N4_5ZF.run_Phi_raw hg hLpos w₂
      have hw_ne : w₁ ≠ w₂ := fun h => hne (by
        have := hw₁.symm.trans (h ▸ hw₂); exact congrArg Subtype.val this)
      -- Neither `w₁` nor `w₂` can be in the frozen tail `≥ a.life` (since `Phi` is constant `= 1` on the frozen tail,
      -- contradicting `u < b ≤ 1` and `v < b ≤ 1`!)
      have hlt_life : ∀ (w : unitInterval) (t' : ℝ) (ht0 : 0 ≤ t') (ht' : t' < 1),
          N4_3Rep.Phi (PathMeasurable.raw a) w = ⟨t', ⟨ht0, ht'.le⟩⟩ →
          ((w : ℝ) < 1) ∧ ((((w : ℝ) / (1 - (w : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := by
        intro w t' ht0 ht' hw'
        have hw1 : (w : ℝ) < 1 := lt_of_le_of_ne w.2.2 fun h1 => by
          have : w = 1 := Subtype.ext h1
          rw [this, N4_3Rep.Phi_one _ hLpos] at hw'; exact ht'.ne (congrArg Subtype.val hw').symm
        refine ⟨hw1, ?_⟩
        by_contra hge
        -- On `[w, 1]`, `raw a` is identically `a.endPoint`, so `clock (raw a) w = clock (raw a) 1`, hence `Phi w = 1`!
        have hconst_tail : ∀ s : unitInterval, w ≤ s → PathMeasurable.raw a s = a.endPoint := fun s hs => by
          rw [hraw_val]
          by_cases hs1 : (s : ℝ) = 1
          · have hseq : s = 1 := Subtype.ext hs1
            rw [hseq, show ((1 : unitInterval) : ℝ) = 1 from rfl, N6_2.fromTime_one]
          · have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
            unfold Stage.fromTime
            rw [if_pos hs_lt]
            by_cases htop : a.life = ⊤
            · exact absurd (htop.symm ▸ ENNReal.coe_lt_top) hge
            · have hmono : (w : ℝ) / (1 - (w : ℝ)) ≤ (s : ℝ) / (1 - (s : ℝ)) := by
                rw [div_le_div_iff₀ (sub_pos.2 hw1) (sub_pos.2 hs_lt)]; nlinarith [show (w : ℝ) ≤ s from hs]
              have hle_s : a.life ≤ ((((s : ℝ) / (1 - (s : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) :=
                (not_lt.1 hge).trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hmono))
              simp only [Stage.endPoint, htop, ↓reduceIte]
              exact congrArg pt (hg.2.2.1 _ hle_s)
        have hck := N1_1.clock_eq_of_const (PathMeasurable.raw a) (show w ≤ 1 from w.2.2)
          (fun s hs _ => (hconst_tail s hs).trans (hconst_tail w le_rfl).symm)
        have hPhi1 : N4_3Rep.Phi (PathMeasurable.raw a) w = 1 := Subtype.ext (by
          rw [N4_3Rep.Phi_coe _ hLpos, hck, div_self hLpos.ne']; rfl)
        rw [hPhi1] at hw'; exact ht'.ne (congrArg Subtype.val hw').symm
      have h1 := hlt_life w₁ u hu.1 (hu.2.trans_le hb_mem.1.2) hw₁
      have h2 := hlt_life w₂ v hv.1 (hv.2.trans_le hb_mem.1.2) hw₂
      have heq_eta : a.η ((w₁ : ℝ) / (1 - (w₁ : ℝ))).toNNReal = a.η ((w₂ : ℝ) / (1 - (w₂ : ℝ))).toNNReal := by
        have h12 := hru.symm.trans (huv.trans hrv)
        rw [hraw_val, hraw_val] at h12; unfold Stage.fromTime at h12
        rw [if_pos h1.1, if_pos h2.1] at h12
        exact OnePoint.coe_injective h12
      have ht_eq := hs.1 h1.2 h2.2 heq_eta
      have hcoe_eq : (w₁ : ℝ) / (1 - (w₁ : ℝ)) = (w₂ : ℝ) / (1 - (w₂ : ℝ)) := by
        have h1nn : 0 ≤ (w₁ : ℝ) / (1 - (w₁ : ℝ)) := div_nonneg w₁.2.1 (sub_pos.2 h1.1).le
        have h2nn : 0 ≤ (w₂ : ℝ) / (1 - (w₂ : ℝ)) := div_nonneg w₂.2.1 (sub_pos.2 h2.1).le
        have := congrArg NNReal.toReal ht_eq
        rwa [Real.coe_toNNReal _ h1nn, Real.coe_toNNReal _ h2nn] at this
      have hw_eq : (w₁ : ℝ) = (w₂ : ℝ) := by
        have h1p : 0 < 1 - (w₁ : ℝ) := sub_pos.2 h1.1
        have h2p : 0 < 1 - (w₂ : ℝ) := sub_pos.2 h2.1
        rw [div_eq_div_iff h1p.ne' h2p.ne'] at hcoe_eq; linarith
      exact hw_ne (Subtype.ext hw_eq)
    intro u hu v hv huv
    rcases eq_or_lt_of_le hu.2 with rfl | hub
    · rcases eq_or_lt_of_le hv.2 with rfl | hvb
      · rfl
      · exact absurd ⟨v, ⟨hv.1, hvb⟩, huv.symm.trans hb_mem.2⟩ hb_first
    · rcases eq_or_lt_of_le hv.2 with rfl | hvb
      · exact absurd ⟨u, ⟨hu.1, hub⟩, huv.trans hb_mem.2⟩ hb_first
      · exact hinj_Ico ⟨hu.1, hub⟩ ⟨hv.1, hvb⟩ huv
  -- Open neighborhood of `realPt x` in `Sph` mapped to `Metric.ball (x : ℂ) δ`
  let U : Set Sph := pt '' Metric.ball (x : ℂ) δ
  have hUo : IsOpen U := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hxU : realPt x ∈ U := ⟨(x : ℂ), Metric.mem_ball_self hδ, rfl⟩
  have hpre : c.run ⁻¹' U ∈ 𝓝 b := hcont.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by simpa [hb_mem.2] using hxU))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  let a₀ : ℝ := max 0 (b - ε / 2)
  have ha0 : 0 ≤ a₀ := le_max_left _ _
  have ha_lt_b : a₀ < b := max_lt hb0 (by linarith)
  refine ⟨a₀, b, ha0, ha_lt_b, hb_mem.1.2, hb_mem.2, hb_first, ?_, ?_, ?_⟩
  · -- `(c.part a₀ b).Simple` follows from `InjOn c.run (Icc 0 b)` via `N4_5B.simple_ofRaw`!
    let p : RawCurve := ⟨fun u : unitInterval => c.run (a₀ + (b - a₀) * u),
      hcont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
    have hpart : c.part a₀ b = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (fun _ => rfl)
    rw [hpart]
    refine N4_5B.simple_ofRaw fun u v huv => Subtype.ext ?_
    have hu_mem : a₀ + (b - a₀) * u ∈ Icc (0 : ℝ) b :=
      ⟨by nlinarith [u.2.1, ha0, ha_lt_b], by nlinarith [u.2.2, ha_lt_b]⟩
    have hv_mem : a₀ + (b - a₀) * v ∈ Icc (0 : ℝ) b :=
      ⟨by nlinarith [v.2.1, ha0, ha_lt_b], by nlinarith [v.2.2, ha_lt_b]⟩
    have heq := hinj_Icc hu_mem hv_mem huv
    have hba : b - a₀ ≠ 0 := sub_ne_zero.2 ha_lt_b.ne'
    exact mul_left_cancel₀ hba (add_left_cancel heq)
  · -- `c.run '' Ioo a₀ b ⊆ half`
    rintro _ ⟨u, hu, rfl⟩
    have hu_ball : dist u b < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hu.2])]
      linarith [le_max_right (0 : ℝ) (b - ε / 2), hu.1]
    obtain ⟨z, hz_ball, hz_eq⟩ := hball hu_ball
    have hu1 : u < 1 := hu.2.trans_le hb_mem.1.2
    obtain ⟨z', hz'_eq, hz'_im⟩ := hrun_half_or_real u ⟨ha0.trans hu.1.le, hu1⟩
    have hzz' : z = z' := OnePoint.coe_injective (hz_eq.trans hz'_eq)
    subst hzz'
    refine ⟨z, ?_, hz_eq⟩
    show 0 < z.im
    refine lt_of_le_of_ne hz'_im ?_
    intro him0
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0.symm])
    have hdist : |z.re - x| < δ := by
      rw [Metric.mem_ball, Complex.dist_eq, hz_real] at hz_ball
      simpa [← Complex.ofReal_sub, Complex.norm_real] using hz_ball
    have hne_x : z.re ≠ x := fun heq => by
      have h1 : c.run u = realPt x := by rw [← hz_eq, hz_real, heq]; rfl
      exact hb_first ⟨u, ⟨ha0.trans hu.1.le, hu.2⟩, h1⟩
    exact hδ_miss z.re hdist hne_x ⟨u, ⟨ha0.trans hu.1.le, hu1.le⟩, by rw [← hz_eq, hz_real]; rfl⟩
  · -- `Disjoint (c.run '' Ioo a₀ b) (c.run '' Icc 0 a₀)` from `hinj_Icc`!
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    have heq := hinj_Icc ⟨ha0.trans hu.1.le, hu.2.le⟩ ⟨hv.1, hv.2.trans ha_lt_b.le⟩ huv.symm
    linarith [hu.1, hv.2]

/-- **Opposite-ray avoidance for EVERY ordinary ready word satisfying `PassWordOK k s w`**
(valid at BOTH finite and infinite lifetimes — no `w.legal` hypothesis needed!). -/
theorem ae_disjoint_opp_ray_of_passWordOK {k : ℝ} {s : Side} {w : Word}
    (hk : ordinary k) (hw : PassWordOK k s w) (hrdy : w.ready) :
    ∀ᵐ c ∂chordal k w, Disjoint c.trace s.opp.physicalRay := by
  let S_pos : Finset ℝ := ((w.atSide s.opp).map (fun m => |m.1|)).toFinset.filter (0 < ·)
  have hopen_avoid : ∀ a b : ℝ, 0 ≤ a → a < b → (∀ r ∈ Ioo a b, r ∉ S_pos) →
      ∀ᵐ c ∂chordal k w, Disjoint c.realTrace ((fun t => s.opp.sign * t) '' Ioo a b) := by
    intro a b ha hab hdisj
    set J : Set ℝ := (fun t => s.opp.sign * t) '' Ioo a b
    have hJo : IsOpen J := by
      cases s
      · have : J = Ioo a b := by ext x; simp [J, Side.opp, Side.sign]
        rw [this]; exact isOpen_Ioo
      · have : J = Ioo (-b) (-a) := by
          ext x; simp only [J, Side.opp, Side.sign, neg_mul, one_mul, mem_image, mem_Ioo]
          exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨by linarith, by linarith⟩,
            fun hx => ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩⟩
        rw [this]; exact isOpen_Ioo
    have hJc : IsConnected J :=
      (isConnected_Ioo hab).image _ (continuous_const.mul continuous_id).continuousOn
    have hJray : J ⊆ s.opp.ray := by
      rintro _ ⟨t, ht, rfl⟩
      show 0 < s.opp.sign * (s.opp.sign * t)
      rw [← mul_assoc, Side.sign_sq, one_mul]; linarith [ht.1]
    set m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hconst : ∀ x ∈ J, w.cum s.opp |x| = w.cum s.opp m := by
      rintro _ ⟨t, ht, rfl⟩
      have htpos : 0 < t := lt_of_le_of_lt ha ht.1
      rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos htpos]
      unfold Word.cum
      refine Finset.sum_congr rfl fun i _ => ?_
      set y := |((w.atSide s.opp).get i).1|
      have hy_not : y ∉ Ioo a b := fun hyI => hdisj y hyI (by
        refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 ?_, lt_of_le_of_lt ha hyI.1⟩
        exact List.mem_map.2 ⟨(w.atSide s.opp).get i, List.get_mem _ i, rfl⟩)
      have hiff : y ≤ t ↔ y ≤ m := by
        rcases le_or_gt y a with hya | hya
        · exact ⟨fun _ => hya.trans (show a ≤ m by dsimp [m]; linarith), fun _ => hya.trans (le_of_lt ht.1)⟩
        · have hyb : b ≤ y := by by_contra hlt; exact hy_not ⟨hya, not_le.1 hlt⟩
          exact ⟨fun h => absurd (h.trans_lt ht.2) (not_lt.2 hyb),
            fun h => absurd (h.trans_lt hm.2) (not_lt.2 hyb)⟩
      simp [hiff]
    exact N5_1Full.n5_1_full k w s.opp J (w.cum s.opp m) hk hrdy ⟨hJo, hJc, hJray, hconst⟩
      (hw.2 m (by linarith [hm.1]))
  have hrat : ∀ᵐ c ∂chordal k w, ∀ p : ℚ × ℚ,
      (0 : ℝ) ≤ p.1 → (p.1 : ℝ) < p.2 → (∀ r ∈ Ioo (p.1 : ℝ) p.2, r ∉ S_pos) →
      Disjoint c.realTrace ((fun t => s.opp.sign * t) '' Ioo (p.1 : ℝ) p.2) := by
    rw [ae_all_iff]
    intro p
    by_cases hp : (0 : ℝ) ≤ p.1 ∧ (p.1 : ℝ) < p.2 ∧ ∀ r ∈ Ioo (p.1 : ℝ) p.2, r ∉ S_pos
    · exact (hopen_avoid p.1 p.2 hp.1 hp.2.1 hp.2.2).mono fun _ hc _ _ _ => hc
    · exact Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hp
  -- Apply `n4_3` at the finitely many sites `x ∈ S_pos` on `s.opp.ray`
  have hmarks_n43 : ∀ᵐ c ∂chordal k w, ∀ r ∈ S_pos,
      ¬ FreshLanding c (s.opp.sign * r) := by
    have hall : ∀ r : S_pos, ∀ᵐ c ∂chordal k w, ¬ FreshLanding c (s.opp.sign * r.1) := fun r => by
      filter_upwards [n4_3 k (s.opp.sign * r.1) w hk hw.1] with c hc hfl
      have hrpos : 0 < r.1 := (Finset.mem_filter.1 r.2).2
      have hxray : s.opp.sign * r.1 ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * r.1); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hrpos
      exact not_terminal_of_ge_avoid hk hw.1 hxray (hw.2 _ (abs_nonneg _)) (hc hfl).2
    filter_upwards [ae_all_iff.2 hall] with c hc r hr using hc ⟨r, hr⟩
  -- Pull in the Borel stage reader `G` from `N4_5ObservableMean.exists_stage_reader`
  obtain ⟨G, hGm, _, hG⟩ := N4_5ObservableMean.exists_stage_reader hk hrdy
  filter_upwards [hrat, hmarks_n43, hG] with c hrat hmarks hGc
  obtain ⟨hpath, _, hg, hs, _, _, _⟩ := hGc
  rw [Set.disjoint_left]
  rintro _ htr ⟨x, hxray, rfl⟩
  have hxreal : x ∈ c.realTrace := htr
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxray
  set r := |x|
  have hrpos : 0 < r := abs_pos.2 hx0
  have hxr : s.opp.sign * r = x := by
    cases s
    · have hxp : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hxray
      simp [Side.opp, Side.sign, r, abs_of_pos hxp]
    · have hxn : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hxray
      simp [Side.opp, Side.sign, r, abs_of_neg hxn]
  -- Helper: any `y ∈ s.opp.ray` with `|y| ∉ S_pos` is NOT in `c.realTrace`!
  have hmiss_off : ∀ y : ℝ, y ∈ s.opp.ray → |y| ∉ S_pos → y ∉ c.realTrace := by
    intro y hyray hyS hytr
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hyray
    have hypos : 0 < |y| := abs_pos.2 hy0
    have hyr : s.opp.sign * |y| = y := by
      cases s
      · have hxp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hyray
        simp [Side.opp, Side.sign, abs_of_pos hxp]
      · have hxn : y < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hyray
        simp [Side.opp, Side.sign, abs_of_neg hxn]
    have hopen_compl : IsOpen (Ioi (0 : ℝ) \ (S_pos : Set ℝ)) :=
      isOpen_Ioi.sdiff S_pos.finite_toSet.isClosed
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen_compl |y| ⟨hypos, hyS⟩
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show max 0 (|y| - ε) < |y| by
      simp [max_lt_iff, hypos]; linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show |y| < |y| + ε by linarith)
    have hq1_0 : (0 : ℝ) ≤ q1 := (le_max_left _ _).trans hq1a.le
    have hsub : ∀ t ∈ Ioo (q1 : ℝ) q2, t ∉ S_pos := fun t ht => by
      have hdist : dist t |y| < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (|y| - ε), ht.1], by linarith [ht.2]⟩
      exact (hball hdist).2
    have hd := hrat (q1, q2) hq1_0 (hq1b.trans hq2a) hsub
    exact Set.disjoint_left.1 hd hytr ⟨|y|, ⟨hq1b, hq2a⟩, hyr⟩
  by_cases hrS : r ∈ S_pos
  · -- `x` is isolated in `c.realTrace` on `ℝ` (every nearby `y ≠ x` lies in `s.opp.ray` and `|y| ∉ S_pos`)!
    have hiso : ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → y ≠ x → realPt y ∉ (G c).path.trace := by
      have hopen : IsOpen (Ioi (0 : ℝ) \ ((S_pos.erase r : Finset ℝ) : Set ℝ)) :=
        isOpen_Ioi.sdiff (S_pos.erase r).finite_toSet.isClosed
      have hmem : r ∈ Ioi (0 : ℝ) \ ((S_pos.erase r : Finset ℝ) : Set ℝ) :=
        ⟨hrpos, by simp⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen r hmem
      refine ⟨min δ r, lt_min hδ hrpos, fun y hy hne hytr => ?_⟩
      rw [hpath] at hytr
      have hy_lt_r : |y - x| < r := hy.trans_le (min_le_right _ _)
      have hy_lt_δ : |y - x| < δ := hy.trans_le (min_le_left _ _)
      have hyray : y ∈ s.opp.ray := by
        cases s
        · have hxp : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hxray
          have hr_eq : r = x := abs_of_pos hxp
          rw [hr_eq, abs_lt] at hy_lt_r
          show 0 < (1 : ℝ) * y; linarith
        · have hxn : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hxray
          have hr_eq : r = -x := abs_of_neg hxn
          rw [hr_eq, abs_lt] at hy_lt_r
          show 0 < (-1 : ℝ) * y; linarith
      have hyabs_ne : |y| ≠ r := fun heq => by
        apply hne
        cases s
        · have hxp : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hxray
          have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hyray
          rw [abs_of_pos hyp] at heq; exact heq.trans (abs_of_pos hxp)
        · have hxn : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hxray
          have hyn : y < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hyray
          rw [abs_of_neg hyn] at heq; linarith [abs_of_neg hxn]
      have hy_notS : |y| ∉ S_pos := by
        intro hmemS
        have hdist : dist |y| r < δ := by
          rw [Real.dist_eq]
          exact (abs_abs_sub_abs_le_abs_sub y x).trans_lt hy_lt_δ
        exact (hball hdist).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyabs_ne, hmemS⟩))
      exact hmiss_off y hyray hy_notS hytr
    have hfl := freshLanding_of_isolated_real_visit hg hs hx0 (hpath.symm ▸ htr) hiso
    rw [hpath] at hfl
    exact hmarks r hrS (hxr.symm ▸ hfl)
  · exact hmiss_off x hxray hrS hxreal

/-! ### 2. Almost-sure stage regularity under `coupled k w` -/

private theorem measurableSet_frc_len (s' : Side) (i : ℕ) :
    MeasurableSet {w : Word | i < (w.atSide s').length} := by
  have hlen : Measurable fun w : Word => (w.atSide s').length := by
    cases s'
    · exact measurable_fst.comp N42_1WordReads.measurable_lengths
    · exact measurable_snd.comp N42_1WordReads.measurable_lengths
  exact measurableSet_lt (measurable_const (a := i)) hlen

private theorem measurableSet_frc_life (t : ℝ≥0) :
    MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
  measurableSet_lt (measurable_const (a := (t : ℝ≥0∞)))
    (N2_3.measurable_drive_life.comp N2_3.measurable_toDrive)

private theorem measurableSet_frc_eq (s' : Side) (i : ℕ) (t : ℝ≥0) :
    MeasurableSet {p : Word × Stage |
      p.2.V s' i t = N62_4.forceReadCode s' ((p.1.atSide s').getD i (0, 0)).1 p.2 t} := by
  let P := Word × Stage
  let read : P → ℝ × Stage := fun p => (((p.1.atSide s').getD i (0, 0)).1, p.2)
  have hread : Measurable read :=
    ((N42_1WordReads.measurable_getD s' i).fst.comp (measurable_fst : Measurable (Prod.fst : P → Word))).prodMk measurable_snd
  let Q : ℝ × Stage → ℝ := fun p => N62_4.forceReadCode s' p.1 p.2 t
  have hQ : Measurable Q := N62_4.measurable_forceReadCode s' t
  let A : P → ℝ := fun p => p.2.V s' i t
  have hA : Measurable A := (N2_3.measurable_drive_V_at s' i t).comp
    (N2_3.measurable_toDrive.comp measurable_snd)
  change MeasurableSet {p : P | A p = (Q ∘ read) p}
  exact measurableSet_eq_fun hA (hQ.comp hread)

private theorem measurableSet_forceReadCode_agree_side {α : Type*} [MeasurableSpace α]
    (s' : Side) (wOf : α → Word) (hwOf : Measurable wOf) (aOf : α → Stage) (haOf : Measurable aOf) :
    MeasurableSet {p : α |
      ∀ i q : ℕ, i < ((wOf p).atSide s').length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
        (aOf p).V s' i (N4_6.tq q) =
          N62_4.forceReadCode s' (((wOf p).atSide s').getD i (0, 0)).1 (aOf p) (N4_6.tq q)} := by
  have he : {p : α |
      ∀ i q : ℕ, i < ((wOf p).atSide s').length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
        (aOf p).V s' i (N4_6.tq q) =
          N62_4.forceReadCode s' (((wOf p).atSide s').getD i (0, 0)).1 (aOf p) (N4_6.tq q)} =
      ⋂ i : ℕ, ⋂ q : ℕ,
        ((wOf ⁻¹' {w | i < (w.atSide s').length})ᶜ ∪
         (aOf ⁻¹' {a | (N4_6.tq q : ℝ≥0∞) < a.life})ᶜ ∪
         ((fun p => (wOf p, aOf p)) ⁻¹' {z : Word × Stage |
           z.2.V s' i (N4_6.tq q) =
             N62_4.forceReadCode s' ((z.1.atSide s').getD i (0, 0)).1 z.2 (N4_6.tq q)})) := by
    ext p; simp [imp_iff_not_or, or_assoc]
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_
  exact (((measurableSet_frc_len s' i).preimage hwOf).compl.union
    ((measurableSet_frc_life (N4_6.tq q)).preimage haOf).compl).union
    ((measurableSet_frc_eq s' i (N4_6.tq q)).preimage (hwOf.prodMk haOf))

private theorem measurableSet_forceReadCode_agree {α : Type*} [MeasurableSpace α]
    (wOf : α → Word) (hwOf : Measurable wOf) (aOf : α → Stage) (haOf : Measurable aOf) :
    MeasurableSet {p : α |
      ∀ s' : Side, ∀ i q : ℕ, i < ((wOf p).atSide s').length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
        (aOf p).V s' i (N4_6.tq q) =
          N62_4.forceReadCode s' (((wOf p).atSide s').getD i (0, 0)).1 (aOf p) (N4_6.tq q)} := by
  have he : {p : α |
      ∀ s' : Side, ∀ i q : ℕ, i < ((wOf p).atSide s').length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
        (aOf p).V s' i (N4_6.tq q) =
          N62_4.forceReadCode s' (((wOf p).atSide s').getD i (0, 0)).1 (aOf p) (N4_6.tq q)} =
      {p : α | ∀ i q : ℕ, i < ((wOf p).atSide .left).length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
        (aOf p).V .left i (N4_6.tq q) =
          N62_4.forceReadCode .left (((wOf p).atSide .left).getD i (0, 0)).1 (aOf p) (N4_6.tq q)} ∩
      {p : α | ∀ i q : ℕ, i < ((wOf p).atSide .right).length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
        (aOf p).V .right i (N4_6.tq q) =
          N62_4.forceReadCode .right (((wOf p).atSide .right).getD i (0, 0)).1 (aOf p) (N4_6.tq q)} := by
    ext p; constructor
    · intro h; exact ⟨h .left, h .right⟩
    · rintro ⟨hL, hR⟩ s'; cases s' <;> [exact hL; exact hR]
  rw [he]
  exact (measurableSet_forceReadCode_agree_side .left wOf hwOf aOf haOf).inter
    (measurableSet_forceReadCode_agree_side .right wOf hwOf aOf haOf)

private theorem transports_of_forceReadCode_agree {w : Word} {a : Stage} (hw : w.ordered)
    (hgen_mem : a ∈ N4_6Gen.Gen) (hfr : a.toDrive.frozen w)
    (hVL0 : ∀ i : Fin w.left.length, a.toDrive.left w i 0 = w.xL i)
    (hVR0 : ∀ j : Fin w.right.length, a.toDrive.right w j 0 = w.xR j)
    (hfrc : ∀ s' : Side, ∀ i q : ℕ, i < (w.atSide s').length → (N4_6.tq q : ℝ≥0∞) < a.life →
      a.V s' i (N4_6.tq q) = N62_4.forceReadCode s' ((w.atSide s').getD i (0, 0)).1 a (N4_6.tq q)) :
    a.toDrive.transports w := by
  have hW' : Continuous a.toDrive.realDriver := hfr.1.comp continuous_real_toNNReal
  have hW0 : a.W 0 = 0 := hgen_mem.1.2.1
  have h0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hclosed : ∀ (s' : Side) (i : ℕ) (hi : i < (w.atSide s').length) (t : ℝ≥0),
      (t : ℝ≥0∞) < a.life →
      a.V s' i t = N62_4.forceRead s' ((w.atSide s').getD i (0, 0)).1 a t := fun s' i hi t ht => by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | ht_pos
    · rw [← h0]
      cases s'
      · have hi' : i < w.left.length := hi
        have h0L := hVL0 ⟨i, hi'⟩
        have hxL_le : w.left[i].1 ≤ 0 := hw.2.1 ⟨i, hi'⟩
        simp only [Word.atSide, Side.select, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hi', Option.getD_some]
        simp only [N62_4.forceRead, N4_1.recordLeft, NNReal.coe_zero]
        rw [show Ito.rpath a.W = a.toDrive.realDriver from rfl,
          MartChar.RealFlow.rightImg_zero (w := fun s => -a.toDrive.realDriver s) hW'.neg
            (by simp [h0']) (neg_nonneg.2 hxL_le), neg_neg]
        change a.V Side.left i 0 = w.left[i].1
        simpa [Drive.left, Word.xL, List.get_eq_getElem] using h0L
      · have hi' : i < w.right.length := hi
        have h0R := hVR0 ⟨i, hi'⟩
        have hxR_ge : 0 ≤ w.right[i].1 := hw.2.2.2 ⟨i, hi'⟩
        simp only [Word.atSide, Side.select, reduceCtorEq, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hi', Option.getD_some]
        simp only [N62_4.forceRead, ↓reduceIte, N4_1.recordRight, NNReal.coe_zero]
        rw [show Ito.rpath a.W = a.toDrive.realDriver from rfl,
          MartChar.RealFlow.rightImg_zero hW' h0' hxR_ge]
        change a.V Side.right i 0 = w.right[i].1
        simpa [Drive.right, Word.xR, List.get_eq_getElem] using h0R
    · have hcl : IsClosed {r : ℝ≥0 | a.V s' i r = N62_4.forceRead s' ((w.atSide s').getD i (0, 0)).1 a r} :=
        isClosed_eq (hfr.2.1 s' i) (N62_4.forceRead_continuous hgen_mem s' _)
      have hmem_cl : t ∈ closure {r : ℝ≥0 | a.V s' i r = N62_4.forceRead s' ((w.atSide s').getD i (0, 0)).1 a r} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let lo : ℝ≥0 := ⟨max 0 ((t : ℝ) - ε / 2), le_max_left _ _⟩
        have hlo_lt : lo < t := by
          rw [← NNReal.coe_lt_coe]; show max 0 ((t : ℝ) - ε / 2) < t
          exact max_lt (NNReal.coe_pos.2 ht_pos) (by linarith)
        obtain ⟨q, hq⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo ⟨(lo + t) / 2, by
          constructor <;> [exact left_lt_add_div_two.2 hlo_lt; exact add_div_two_lt_right.2 hlo_lt]⟩
        refine ⟨N4_6.tq q, ?_, ?_⟩
        · have hq_lt : (N4_6.tq q : ℝ≥0∞) < a.life := lt_trans (ENNReal.coe_lt_coe.2 hq.2) ht
          exact (hfrc s' i q hi hq_lt).trans (N62_4.forceReadCode_eq hgen_mem s' _ _)
        · change |(t : ℝ) - (TopologicalSpace.denseSeq ℝ≥0 q : ℝ)| < ε
          rw [abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hq.2))]
          have h1 : (t : ℝ) - ε / 2 ≤ (lo : ℝ) := le_max_right _ _
          have h2 : (lo : ℝ) < (TopologicalSpace.denseSeq ℝ≥0 q : ℝ) := NNReal.coe_lt_coe.2 hq.1
          linarith
      rw [hcl.closure_eq] at hmem_cl; exact hmem_cl
  have hstop_eq (t : ℝ≥0) (r : ℝ) (hr : r ≤ t) : a.toDrive.stopW t r.toNNReal = a.toDrive.realDriver r := by
    simp only [Drive.stopW, Drive.realDriver]
    congr 1
    exact min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr)
  intro t ht
  have hstop : Continuous (a.toDrive.stopW t) := hfr.1.comp (continuous_const.min continuous_id)
  have hzero : a.toDrive.stopW t 0 = 0 := by simp [Drive.stopW, hW0]
  constructor
  · intro i
    obtain ⟨v, hv, -⟩ := InteractingSLE.Certify2426.existsUnique_isLeftForceImage (w := a.toDrive.stopW t) hstop hzero (hw.2.1 i)
    refine ⟨v, hv, fun r hr => ?_⟩
    have h1 := hclosed .left i.1 i.2 r (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr.2) ht)
    simp only [Word.atSide, Side.select, ↓reduceIte, List.getD_eq_getElem?_getD] at h1
    rw [List.getElem?_eq_getElem i.2, Option.getD_some] at h1
    simp only [N62_4.forceRead, N4_1.recordLeft] at h1
    change a.V Side.left i.1 r = -MartChar.RealFlow.rightImg (fun u => -Ito.rpath a.W u) (-w.left[i.1].1) r at h1
    rw [show a.toDrive.left w i r = -MartChar.RealFlow.rightImg (fun u => -a.toDrive.realDriver u) (-w.xL i) r from by
      simpa only [Drive.left, Word.xL, List.get_eq_getElem, show Ito.rpath a.W = a.toDrive.realDriver from rfl] using h1]
    rw [(InteractingSLE.Certify2426.isLeftForceImage_iff.1 hv).2.2.2]
    congr 1
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hW'.neg r.coe_nonneg
      (fun u hu => congrArg Neg.neg (hstop_eq t u (hu.2.trans hr.2))) _).symm
  · intro j
    obtain ⟨v, hv, -⟩ := InteractingSLE.Certify2426.existsUnique_isRightForceImage (w := a.toDrive.stopW t) hstop hzero (hw.2.2.2 j)
    refine ⟨v, hv, fun r hr => ?_⟩
    have h1 := hclosed .right j.1 j.2 r (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr.2) ht)
    simp only [Word.atSide, Side.select, reduceCtorEq, ↓reduceIte, List.getD_eq_getElem?_getD] at h1
    rw [List.getElem?_eq_getElem j.2, Option.getD_some] at h1
    simp only [N62_4.forceRead, N4_1.recordRight] at h1
    change a.V Side.right j.1 r = MartChar.RealFlow.rightImg (Ito.rpath a.W) w.right[j.1].1 r at h1
    rw [show a.toDrive.right w j r = MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) r from by
      simpa only [Drive.right, Word.xR, List.get_eq_getElem, show Ito.rpath a.W = a.toDrive.realDriver from rfl] using h1]
    rw [(InteractingSLE.Certify2426.isRightForceImage_iff.1 hv).2.2.2]
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hW' r.coe_nonneg
      (fun u hu => hstop_eq t u (hu.2.trans hr.2)) _).symm

/-- Full almost-sure stage regularity under `coupled k w` for `PassWordOK k s w` and `w.ready`. -/
theorem ae_stage_regular_of_passWordOK {k : ℝ} {s : Side} {w : Word}
    (hk : ordinary k) (hw : PassWordOK k s w) (hrdy : w.ready) :
    ∀ᵐ p ∂coupled k w,
      p.1.generated ∧ p.1.toDrive.frozen w ∧ N2_8.SimpleStage p.1 ∧
      p.1.W 0 = 0 ∧ (∀ i, p.1.toDrive.left w i 0 = w.xL i) ∧
      (∀ j, p.1.toDrive.right w j 0 = w.xR j) ∧ p.1.toDrive.transports w ∧
      Disjoint p.1.path.trace s.opp.physicalRay ∧
      (p.1.life < ⊤ →
        PassWordOK k s (p.1.reword w p.1.life.toNNReal) ∧
        sepSiteCount s (p.1.reword w p.1.life.toNNReal) < sepSiteCount s w ∧
        ¬ (p.1.reword w p.1.life.toNNReal).ready) ∧
      (p.1.life = ⊤ →
        halfChord p.1.path ∧ p.1.path.Simple ∧
        (incident p.1.path s.opp.sign).ofChord p.1.path ∧
        (incident p.1.path s.opp.sign).base = s.opp.physicalRay) ∧
      InjOn p.1.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ p.1.life} := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, _, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have : IsProbabilityMeasure e.law := hSC.1
  have hhm := hSC.2.1.2.1
  have hXlaw := N4_5ZN.map_stageLaw hk.1 hw.1 hSC hXm hfg
  have hsimple := n2_8 k w hk hrdy
  rw [← hXlaw] at hsimple
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B)
    ⟨hSC.1, hSC.2.1.1⟩
  have hpm : AEMeasurable Stage.path (e.law.map X) := by
    rw [hXlaw]; exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hchord : chordal k w = e.law.map (Stage.path ∘ X) := by
    unfold chordal; rw [← hXlaw, AEMeasurable.map_map_of_aemeasurable hpm hXm.aemeasurable]
  have hdisj_c := ae_disjoint_opp_ray_of_passWordOK hk hw hrdy
  rw [hchord] at hdisj_c
  have hdisj : ∀ᵐ ω ∂e.law, Disjoint (X ω).path.trace s.opp.physicalRay :=
    ae_of_ae_map (hpm.comp_aemeasurable hXm.aemeasurable) hdisj_c
  have hinj_all := N2_8Four.aux25_le hk.1 hk.2 hSC.2.1.1
  let rayK : ℕ → Set Sph := fun n => realPt '' (Icc (s.opp.sign * (1 / ((n : ℝ) + 1))) (s.opp.sign * ((n : ℝ) + 1)) ∪
    Icc (s.opp.sign * ((n : ℝ) + 1)) (s.opp.sign * (1 / ((n : ℝ) + 1))))
  have hrayK_comp : ∀ n, IsCompact (rayK n) := fun n =>
    (isCompact_Icc.union isCompact_Icc).image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hrayK_union : (⋃ n : ℕ, rayK n) = s.opp.physicalRay := by
    ext z
    simp only [mem_iUnion, rayK, mem_image, mem_union, mem_Icc, Side.physicalRay]
    constructor
    · rintro ⟨n, x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      cases s
      · simp only [Side.opp, Side.ray, Side.sign, one_mul] at hx ⊢
        change 0 < x
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      · simp only [Side.opp, Side.ray, Side.sign, neg_one_mul] at hx ⊢
        have : x < 0 := by rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        exact neg_pos.2 this
    · rintro ⟨x, hx, rfl⟩
      have hxpos : 0 < s.opp.sign * x := hx
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hxpos
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (s.opp.sign * x)
      refine ⟨max n₁ n₂, x, ?_, rfl⟩
      have h1 : 1 / ((max n₁ n₂ : ℕ) + (1 : ℝ)) ≤ s.opp.sign * x :=
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)).trans hn₁.le
      have h2 : s.opp.sign * x ≤ (max n₁ n₂ : ℕ) + (1 : ℝ) :=
        hn₂.le.trans (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_add_right _ 1))
      cases s
      · left; simp only [Side.opp, Side.sign, one_mul] at h1 h2 ⊢; exact ⟨h1, h2⟩
      · right; simp only [Side.opp, Side.sign, neg_one_mul] at h1 h2 ⊢; constructor <;> linarith
  let rwOf : Stage × HField → Word := fun p => N42_1WordReads.rewordC p.1 w p.1.life.toNNReal
  have hrwOf_m : Measurable rwOf :=
    N42_1WordReads.measurable_rewordC.comp
      ((measurable_fst.prodMk (ENNReal.measurable_toNNReal.comp
        ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp measurable_fst))).prodMk measurable_const)
  let GoodS : Set (Stage × HField) :=
    {p | p.1 ∈ N4_6Gen.Gen ∧ p.1 ∈ N2_8Transfer.G8 ∧ p.1.toDrive.frozen w ∧
      (∀ i : Fin w.left.length, p.1.toDrive.left w i 0 = w.xL i) ∧
      (∀ j : Fin w.right.length, p.1.toDrive.right w j 0 = w.xR j) ∧
      (∀ s' : Side, ∀ i q : ℕ, i < (w.atSide s').length → (N4_6.tq q : ℝ≥0∞) < p.1.life →
        p.1.V s' i (N4_6.tq q) = N62_4.forceReadCode s' ((w.atSide s').getD i (0, 0)).1 p.1 (N4_6.tq q)) ∧
      (∀ n : ℕ, Disjoint (Curve.ofRaw (PathMeasurable.raw p.1)).trace (rayK n)) ∧
      (p.1.life < ⊤ → PassWordOK k s (rwOf p) ∧ sepSiteCount s (rwOf p) < sepSiteCount s w ∧ ¬ (rwOf p).ready)}
  have hGoodS_m : MeasurableSet GoodS := by
    have h1 : MeasurableSet {p : Stage × HField | p.1 ∈ N4_6Gen.Gen} :=
      N4_6Gen.measurableSet_gen.preimage measurable_fst
    have h2 : MeasurableSet {p : Stage × HField | p.1 ∈ N2_8Transfer.G8} :=
      N2_8Transfer.measurableSet_G8.preimage measurable_fst
    have h3 : MeasurableSet {p : Stage × HField | p.1.toDrive.frozen w} :=
      (N4_5FrozenObserve.measurableSet_frozen w).preimage (N2_3.measurable_toDrive.comp measurable_fst)
    have h4 : MeasurableSet {p : Stage × HField | ∀ i : Fin w.left.length, p.1.toDrive.left w i 0 = w.xL i} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun
        ((N2_3.measurable_drive_V_at .left i.1 0).comp (N2_3.measurable_toDrive.comp measurable_fst)) measurable_const
    have h5 : MeasurableSet {p : Stage × HField | ∀ j : Fin w.right.length, p.1.toDrive.right w j 0 = w.xR j} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_eq_fun
        ((N2_3.measurable_drive_V_at .right j.1 0).comp (N2_3.measurable_toDrive.comp measurable_fst)) measurable_const
    have h6 := measurableSet_forceReadCode_agree (fun _ => w) measurable_const (Prod.fst (α := Stage) (β := HField)) measurable_fst
    have h7 : MeasurableSet {p : Stage × HField | ∀ n : ℕ, Disjoint (Curve.ofRaw (PathMeasurable.raw p.1)).trace (rayK n)} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun n => (N4_1.measurableSet_disjoint_trace (hrayK_comp n)).preimage
        (PathMeasurable.measurable_path'.comp measurable_fst)
    have h8 : MeasurableSet {p : Stage × HField | p.1.life < ⊤ →
        PassWordOK k s (rwOf p) ∧ sepSiteCount s (rwOf p) < sepSiteCount s w ∧ ¬ (rwOf p).ready} := by
      have he : {p : Stage × HField | p.1.life < ⊤ →
          PassWordOK k s (rwOf p) ∧ sepSiteCount s (rwOf p) < sepSiteCount s w ∧ ¬ (rwOf p).ready} =
          {p | p.1.life < ⊤}ᶜ ∪ ((rwOf ⁻¹' {w' | PassWordOK k s w'} ∩
            {p | sepSiteCount s (rwOf p) < sepSiteCount s w}) ∩
            (rwOf ⁻¹' {w' | w'.ready})ᶜ) := by
        ext p; simp [imp_iff_not_or, and_assoc]
      rw [he]
      exact (measurableSet_lt ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp measurable_fst) measurable_const).compl.union
        ((((N7_3Base.measurableSet_passWordOK k s).preimage hrwOf_m).inter
          (measurableSet_lt ((N7_3Base.measurable_sepSiteCount s).comp hrwOf_m) measurable_const)).inter
          (N7_3Base.measurableSet_word_ready.preimage hrwOf_m).compl)
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  have hGoodS_ae : ∀ᵐ p ∂coupled k w, p ∈ GoodS := by
    change ∀ᵐ p ∂coupled k w, p ∈ GoodS
    rw [show coupled k w = e.law.map (fun ω => (X ω, h ω)) from hlaw.symm]
    refine (ae_map_iff (hXm.prodMk hhm).aemeasurable hGoodS_m).2 ?_
    filter_upwards [hfg, hSC.2.1.1.2.2.2.2, htr, hdisj, hinj_all] with ω hfgω hEv htrω hdisjω hinjω
    have hEv' := hEv
    obtain ⟨hW0, hVL0, hVR0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, hT⟩ := hEv
    have hreg_ω : N2_3.Regular w (X ω) := ⟨hfgω.1, hfgω.2, hW0, hVL0, hVR0⟩
    have hgen_mem := N4_6Gen.mem_gen_of_regular hreg_ω
    have hG8 := N2_8Transfer.mem_G8 hfgω.1 hfgω.2 hW0 (hinjω (X ω).η hfgω.2.1)
    have hthr_fin : (X ω).life < ⊤ →
        ForceWord.ThresholdCondition w.ρL w.ρR ((X ω).W (X ω).life.toNNReal)
          (fun i => (X ω).toDrive.left w i (X ω).life.toNNReal)
          (fun j => (X ω).toDrive.right w j (X ω).life.toNNReal) := fun hfin => by
      have hT' : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal (ne_top_of_lt hfin)
      rcases (zero_le : (0 : ℝ≥0) ≤ (X ω).life.toNNReal).eq_or_lt with h0' | hpos
      · exfalso
        have hl0 : (X ω).life = 0 := by rw [← hT', ← h0']; rfl
        exact hrdy.2 (h0 hl0)
      · exact hT _ hpos hT' _ _ _
          ((Continuous.tendsto (hfgω.1.1.prodMk
            ((continuous_pi fun i : Fin w.left.length => hfgω.1.2.1 .left i.val).prodMk
             (continuous_pi fun j : Fin w.right.length => hfgω.1.2.1 .right j.val))) _).mono_left
            nhdsWithin_le_nhds)
    refine ⟨hgen_mem, hG8, hfgω.1, hVL0, hVR0, ?_, ?_, fun hfin => ?_⟩
    · intro s' i q hi hq
      have hread := N62_4.force_record_reads hEv' hq
      rw [N62_4.forceReadCode_eq hgen_mem]
      cases s'
      · have hi' : i < w.left.length := hi
        simp only [Word.atSide, Side.select, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hi', Option.getD_some]
        change (X ω).V Side.left i (N4_6.tq q) = N4_1.recordLeft w.left[i].1 (X ω).W (N4_6.tq q)
        exact hread.1 ⟨i, hi'⟩
      · have hi' : i < w.right.length := hi
        simp only [Word.atSide, Side.select, reduceCtorEq, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hi', Option.getD_some]
        change (X ω).V Side.right i (N4_6.tq q) = N4_1.recordRight w.right[i].1 (X ω).W (N4_6.tq q)
        exact hread.2 ⟨i, hi'⟩
    · intro n
      have hp := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hfgω.2)
      exact (hp ▸ hdisjω).mono_right (hrayK_union ▸ subset_iUnion rayK n)
    · rw [show rwOf (X ω, h ω) = (X ω).reword w (X ω).life.toNNReal from N42_1WordReads.rewordC_eq hfgω.1 _]
      refine ⟨(reword_ok hk hw hrdy hW0 hVL0 hVR0 htrω.2 hfgω.1 hfin (hthr_fin hfin)).1,
        (reword_ok hk hw hrdy hW0 hVL0 hVR0 htrω.2 hfgω.1 hfin (hthr_fin hfin)).2,
        fun hrdy' => hrdy'.2 (by
          have htc := hthr_fin hfin
          unfold ForceWord.ThresholdCondition at htc ⊢
          have hL : (∑ i ∈ Finset.univ.filter (fun i => ((X ω).reword w (X ω).life.toNNReal).xL i = 0),
              ((X ω).reword w (X ω).life.toNNReal).ρL i) =
              ∑ i ∈ Finset.univ.filter (fun i => (X ω).toDrive.left w i (X ω).life.toNNReal = (X ω).W (X ω).life.toNNReal), w.ρL i := by
            refine Finset.sum_equiv (finCongr N15_1M.length_left_rw) ?_ ?_
            · intro i; simp [N15_1M.xL_rw, sub_eq_zero]
            · intro i _
              dsimp only [Stage.reword, Word.ρL, finCongr_apply, Fin.val_cast]
              have hi' : i.1 < w.left.length := by simpa only [N15_1M.length_left_rw] using i.2
              change ((List.ofFn fun j : Fin w.left.length => ((X ω).left w j (X ω).life.toNNReal - (X ω).W (X ω).life.toNNReal, (w.left.get j).2))[i.1]'(by simp [hi'])).2 = (w.left.get ⟨i.1, hi'⟩).2
              rw [List.getElem_ofFn]
          have hR : (∑ j ∈ Finset.univ.filter (fun j => ((X ω).reword w (X ω).life.toNNReal).xR j = 0),
              ((X ω).reword w (X ω).life.toNNReal).ρR j) =
              ∑ j ∈ Finset.univ.filter (fun j => (X ω).toDrive.right w j (X ω).life.toNNReal = (X ω).W (X ω).life.toNNReal), w.ρR j := by
            refine Finset.sum_equiv (finCongr N15_1M.length_right_rw) ?_ ?_
            · intro j; simp [N15_1M.xR_rw, sub_eq_zero]
            · intro j _
              dsimp only [Stage.reword, Word.ρR, finCongr_apply, Fin.val_cast]
              have hj' : j.1 < w.right.length := by simpa only [N15_1M.length_right_rw] using j.2
              change ((List.ofFn fun k : Fin w.right.length => ((X ω).right w k (X ω).life.toNNReal - (X ω).W (X ω).life.toNNReal, (w.right.get k).2))[j.1]'(by simp [hj'])).2 = (w.right.get ⟨j.1, hj'⟩).2
              rw [List.getElem_ofFn]
          rwa [hL, hR])⟩
  filter_upwards [hGoodS_ae] with p ⟨hgen_mem, hG8, hfr, hVL0, hVR0, hfrc, hdisj_n, hfin_rw⟩
  have hgen := N4_6Gen.generated_of_mem hgen_mem
  have hgood := PathMeasurable.good_of_generated hgen
  have hpath := PathMeasurable.path_eq_raw hgood
  have hdisj_p : Disjoint p.1.path.trace s.opp.physicalRay := by
    rw [hpath, ← hrayK_union, Set.disjoint_iUnion_right]; exact hdisj_n
  have hsimp := N2_8Transfer.simpleStage_of_mem hG8
  have hW0 : p.1.W 0 = 0 := hgen_mem.1.2.1
  have htr_p := transports_of_forceReadCode_agree hw.1 hgen_mem hfr hVL0 hVR0 hfrc
  have hinj_p : InjOn p.1.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ p.1.life} :=
    N2_8Transfer.injOn_of_injCond (N2_5.continuous_eta_of_generated hgen) hG8.2.2.2.2.2.2
  refine ⟨hgen, hfr, hsimp, hW0, hVL0, hVR0, htr_p, hdisj_p,
    fun hfin => by
      have := hfin_rw hfin
      rwa [show rwOf p = p.1.reword w p.1.life.toNNReal from N42_1WordReads.rewordC_eq hfr _] at this,
    fun hinf => ?_, hinj_p⟩
  have hgood_inf := hgood
  have hsimp_c : p.1.path.Simple := by
    rw [PathMeasurable.path_eq_raw hgood_inf]
    refine N4_5B.simple_ofRaw fun u v huv => Subtype.ext ?_
    rw [PathMeasurable.raw_apply, if_pos hgood_inf, PathMeasurable.raw_apply, if_pos hgood_inf] at huv
    unfold Stage.fromTime at huv
    by_cases hu1 : (u : ℝ) = 1
    · by_cases hv1 : (v : ℝ) = 1
      · exact hu1.trans hv1.symm
      · exfalso
        have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 hv1
        rw [if_neg (by simp [hu1]), if_pos hvlt] at huv
        simp [Stage.endPoint, hinf, pole, pt] at huv
    · by_cases hv1 : (v : ℝ) = 1
      · exfalso
        have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
        rw [if_pos hult, if_neg (by simp [hv1])] at huv
        simp [Stage.endPoint, hinf, pole, pt] at huv
      · have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
        have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 hv1
        have hlt_u : ((((u : ℝ) / (1 - (u : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < p.1.life := by rw [hinf]; exact ENNReal.coe_lt_top
        have hlt_v : ((((v : ℝ) / (1 - (v : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < p.1.life := by rw [hinf]; exact ENNReal.coe_lt_top
        rw [if_pos hult, if_pos hvlt] at huv
        have heq_t := hsimp.1 hlt_u hlt_v (OnePoint.coe_injective huv)
        have hcoe := congrArg NNReal.toReal heq_t
        rw [Real.coe_toNNReal _ (div_nonneg u.2.1 (sub_pos.2 hult).le),
            Real.coe_toNNReal _ (div_nonneg v.2.1 (sub_pos.2 hvlt).le),
            div_eq_div_iff (sub_pos.2 hult).ne' (sub_pos.2 hvlt).ne'] at hcoe
        linarith
  have hchord_c : halfChord p.1.path := by
    refine ⟨?_, ?_, ?_⟩
    · rw [PathMeasurable.path_eq_raw hgood_inf, N4_3Rep.start_ofRaw, PathMeasurable.raw_apply, if_pos hgood_inf]
      simp [Stage.fromTime, hgen.1.1]
    · rw [PathMeasurable.path_eq_raw hgood_inf, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood_inf]
      simp [Stage.fromTime, Stage.endPoint, hinf]
    · rw [PathMeasurable.path_eq_raw hgood_inf, N15_3G1Cut.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      rw [PathMeasurable.raw_apply, if_pos hgood_inf]
      unfold Stage.fromTime; split_ifs with hlt
      · exact N1_1.pt_mem_cl (hgen.2.1 _ (by rw [hinf]; exact le_top))
      · simp only [Stage.endPoint, hinf, ↓reduceIte]; exact N17_2Chart.pole_mem
  have hfp := N7_3Pocket.full_ray_pocket hsimp_c hchord_c hdisj_p
  exact ⟨hchord_c, hsimp_c, hfp.1.1, hfp.2.2⟩

/-! ### 3. Deterministic horizon limit of `N4_5W.stageMean` on `H \ a.hull t` -/

/-- At a finite horizon `t = a.life.toNNReal`, the jump sum with `fjumps w a t` equals
`(a.reword w t).mean k` on `H`. -/
theorem jlimSum_fjumps_eq_reword_mean {k : ℝ} (hk : 0 < k) {w : Word} {a : Stage}
    {t : ℝ≥0} (hord : (a.reword w t).ordered) :
    EqOn (N4_5Y.jlimSum (N4_5W.fconst k w) (N4_5W.fweights k w)
        (fun j => (N4_5W.fjumps w (fun _ : Unit => a) () t j : EReal)))
      ((a.reword w t).mean k) QH := by
  intro z hz
  -- `jlimSum` at finite real jumps equals `jumpSum`, which equals `uExt k w a t` on `H`!
  have hjlim : N4_5Y.jlimSum (N4_5W.fconst k w) (N4_5W.fweights k w)
      (fun j => (N4_5W.fjumps w (fun _ : Unit => a) () t j : EReal)) z =
      N4_5Y.jumpSum (N4_5W.fconst k w) (N4_5W.fweights k w)
        (N4_5W.fjumps w (fun _ : Unit => a) () t) z := by
    unfold N4_5Y.jlimSum N4_5Y.jumpSum; simp [N4_5Y.jlim]
  rw [hjlim, ← N4_5W.uExt_eqOn_jumpSum k w (fun _ : Unit => a) () t hz]
  -- Compare `uExt k w a t` and `(a.reword w t).mean k` by uniqueness of bounded harmonic extensions!
  have h1 := N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () t
  have h2 := word_mean_spec hk (a.reword w t)
  -- Their boundary data match identically on `ℝ` (since `min 0 (V_L - W) = V_L - W` and `max 0 (V_R - W) = V_R - W`
  -- by `(a.reword w t).ordered`)!
  have hL : ∀ i : Fin w.left.length, min 0 (a.toDrive.left w i t - a.W t) = a.toDrive.left w i t - a.W t := fun i =>
    min_eq_right (by
      have h := hord.2.1 (Fin.cast (by simp [Stage.reword]) i)
      simp only [Stage.reword, Word.xL, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast] at h
      exact h)
  have hR : ∀ j : Fin w.right.length, max 0 (a.toDrive.right w j t - a.W t) = a.toDrive.right w j t - a.W t := fun j =>
    max_eq_right (by
      have h := hord.2.2.2 (Fin.cast (by simp [Stage.reword]) j)
      simp only [Stage.reword, Word.xR, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast] at h
      exact h)
  have hbdry : ∀ y : ℝ, y ∉ (a.reword w t).marks →
      InteractingSLE.forceBoundaryData k w.ρL w.ρR
        (fun i => min 0 (a.toDrive.left w i t - a.W t))
        (fun j => max 0 (a.toDrive.right w j t - a.W t)) y =
      (a.reword w t).heights k y := by
    intro y _
    unfold Word.heights InteractingSLE.forceBoundaryData
    simp_rw [hL, hR]
    split_ifs
    · congr 2; rw [Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv (finCongr (by simp [Stage.reword])) _ _ fun i => by
        simp only [Stage.reword, Word.xL, Word.ρL, List.get_eq_getElem, List.getElem_ofFn, finCongr_apply, Fin.val_cast, Fin.eta]
        congr 1
    · congr 2; rw [Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv (finCongr (by simp [Stage.reword])) _ _ fun j => by
        simp only [Stage.reword, Word.xR, Word.ρR, List.get_eq_getElem, List.getElem_ofFn, finCongr_apply, Fin.val_cast, Fin.eta]
        congr 1
  have h1' : IsBoundedHarmonicExtension ((a.reword w t).heights k) ((a.reword w t).marks ∪
      forceJumpSet (fun i => min 0 (a.toDrive.left w i t - a.W t))
        (fun j => max 0 (a.toDrive.right w j t - a.W t)))
      (N2_2Integrand.uExt k w (fun _ : Unit => a) () t) :=
    ⟨h1.1, h1.2.1, fun y hy => by
      rw [← hbdry y (fun h => hy (Or.inl h))]
      have ht := h1.2.2 y fun h => hy (Or.inr (by
        simpa only [N2_2Integrand.drvL, N2_2Integrand.drvR, N2_2Integrand.drvW, hL, hR] using h))
      simpa only [N2_2Integrand.drvL, N2_2Integrand.drvR, N2_2Integrand.drvW, hL, hR] using ht⟩
  have h2' : IsBoundedHarmonicExtension ((a.reword w t).heights k) ((a.reword w t).marks ∪
      forceJumpSet (fun i => min 0 (a.toDrive.left w i t - a.W t))
        (fun j => max 0 (a.toDrive.right w j t - a.W t)))
      ((a.reword w t).mean k) :=
    ⟨h2.1, h2.2.1, fun y hy => h2.2.2 y (fun h => hy (Or.inl h))⟩
  have hfin : ((a.reword w t).marks ∪
      forceJumpSet (fun i => min 0 (a.toDrive.left w i t - a.W t))
        (fun j => max 0 (a.toDrive.right w j t - a.W t))).Finite :=
    (N4_5J.marks_fin _).union (((Set.finite_range _).union (Set.finite_range _)).insert 0)
  exact (InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hfin h1' h2' hz).symm

set_option maxHeartbeats 800000 in
/-- **Uniform convergence of `N4_5W.stageMean` up to a finite horizon `t`** on any compact
`K ⊆ H \ a.hull t`, to `(a.reword w t).mean k (a.centered t z) - chi k * (logDerivFwd ... t z).im`. -/
theorem stageMean_tendstoUniformlyOn_horizon {k : ℝ} (hk : 0 < k) {w : Word} {a : Stage}
    (hf : a.toDrive.frozen w) (hW0 : a.W 0 = 0) {t : ℝ≥0} (hord : (a.reword w t).ordered)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K ⊆ QH \ a.toDrive.hull t) :
    TendstoUniformlyOn (fun r : ℝ≥0 => N4_5W.stageMean k w a r)
      (fun z => (a.reword w t).mean k (a.toDrive.centered t z) -
        chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver t z).im)
      (𝓝[Iic t] t) K := by
  let W : ℝ → ℝ := a.toDrive.realDriver
  have hW : Continuous W := hf.1.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simpa [W, Drive.realDriver] using hW0
  -- Joint continuity of `fwdMap W` on the compact set `Icc 0 (t : ℝ) ×ˢ K`:
  have hfwd_cont : ContinuousOn (fun p : ℝ × ℂ => QuantumZipper.fwdMap W p.1 p.2)
      (Icc (0 : ℝ) (t : ℝ) ×ˢ K) :=
    N4_1.continuousOn_protected_fwdMap hW t.coe_nonneg
      (fun z hz => QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull t.coe_nonneg (hK hz).1 (hK hz).2)
  -- Integrand `F s z = 2 / (fwdMap W s z) ^ 2` is continuous on compact `Icc 0 t ×ˢ K`:
  let F : ℝ × ℂ → ℂ := fun p => 2 / (QuantumZipper.fwdMap W p.1 p.2) ^ 2
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) (t : ℝ) ×ˢ K) := by
    refine continuousOn_const.div (hfwd_cont.pow 2) fun p hp => ?_
    have him := InteractingSLE.Ito.im_fwdMap_pos hW t.coe_nonneg (hK hp.2) hp.1
    exact pow_ne_zero 2 (fun h0 => by rw [h0] at him; simp at him)
  have hP_cpt : IsCompact (Icc (0 : ℝ) (t : ℝ) ×ˢ K) := isCompact_Icc.prod hKc
  have hF_unif : UniformContinuousOn F (Icc (0 : ℝ) (t : ℝ) ×ˢ K) :=
    hP_cpt.uniformContinuousOn_of_continuous hF_cont
  obtain ⟨M, hM⟩ := hP_cpt.exists_bound_of_continuousOn hF_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  -- Continuous convergence in `(r, z) ∈ (Iic t) × K` implies uniform convergence on compact `K`!
  -- Prove joint `Tendsto` at every `z₀ ∈ K` along `𝓝[Iic t] t ×ˢ 𝓝[K] z₀`:
  have hpt : ∀ z₀ ∈ K, Tendsto (fun p : ℝ≥0 × ℂ => N4_5W.stageMean k w a p.1 p.2)
      (𝓝[Iic t] t ×ˢ 𝓝[K] z₀)
      (𝓝 ((a.reword w t).mean k (a.toDrive.centered t z₀) -
        chi k * (QuantumZipper.logDerivFwd W t z₀).im)) := by
    intro z₀ hz₀
    have hz₀_off : z₀ ∈ QH \ QuantumZipper.fwdHull W t := hK hz₀
    -- 1. `fwdMap W p.1 p.2 → fwdMap W t z₀` jointly in `(p.1, p.2)`!
    have hfwd : Tendsto (fun p : ℝ≥0 × ℂ => QuantumZipper.fwdMap W (p.1 : ℝ) p.2)
        (𝓝[Iic t] t ×ˢ 𝓝[K] z₀) (𝓝 (QuantumZipper.fwdMap W t z₀)) := by
      have h2 : Tendsto (fun p : ℝ≥0 × ℂ => ((p.1 : ℝ), p.2)) (𝓝[Iic t] t ×ˢ 𝓝[K] z₀)
          (𝓝[Icc (0 : ℝ) (t : ℝ) ×ˢ K] ((t : ℝ), z₀)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_fst).prodMk_nhds
            ((tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_snd), ?_⟩
        filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
        exact ⟨⟨p.1.coe_nonneg, NNReal.coe_le_coe.2 hp.1⟩, hp.2⟩
      exact (hfwd_cont ((t : ℝ), z₀) ⟨⟨t.coe_nonneg, le_rfl⟩, hz₀⟩).tendsto.comp h2
    have hfwd_im : 0 < (QuantumZipper.fwdMap W t z₀).im :=
      InteractingSLE.Ito.im_fwdMap_pos hW t.coe_nonneg hz₀_off ⟨t.coe_nonneg, le_rfl⟩
    -- 2. `fjumps w a r j → fjumps w a t j` in `EReal` as `r → t`!
    have hj : ∀ j, Tendsto (fun r : ℝ≥0 => (N4_5W.fjumps w (fun _ : Unit => a) () r j : EReal))
        (𝓝[Iic t] t) (𝓝 (N4_5W.fjumps w (fun _ : Unit => a) () t j : EReal)) := by
      intro j
      refine (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp ?_
      rcases j with _ | (i | i)
      · exact tendsto_const_nhds
      · exact ((continuous_const.min ((hf.2.1 .left i.val).sub hf.1)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · exact ((continuous_const.max ((hf.2.1 .right i.val).sub hf.1)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
    -- 3. `uExt k w a p.1 (fwdMap W p.1 p.2) → (a.reword w t).mean k (fwdMap W t z₀)`!
    have hu_lim : Tendsto (fun p : ℝ≥0 × ℂ =>
        N2_2Integrand.uExt k w (fun _ : Unit => a) () p.1 (QuantumZipper.fwdMap W (p.1 : ℝ) p.2))
        (𝓝[Iic t] t ×ˢ 𝓝[K] z₀) (𝓝 ((a.reword w t).mean k (QuantumZipper.fwdMap W t z₀))) := by
      have hjs := (N4_5Y.tendsto_jumpSum_prod (c := N4_5W.fconst k w) (a := N4_5W.fweights k w) hj
        (QuantumZipper.fwdMap W t z₀) hfwd_im).comp (tendsto_fst.prodMk hfwd)
      rw [jlimSum_fjumps_eq_reword_mean hk hord hfwd_im] at hjs
      refine hjs.congr' ?_
      filter_upwards [hfwd.eventually (QuantumZipper.isOpen_H.mem_nhds hfwd_im)] with p hp
      exact (N4_5W.uExt_eqOn_jumpSum k w (fun _ : Unit => a) () p.1 hp).symm
    -- 4. `(logDerivFwd W p.1 p.2).im → (logDerivFwd W t z₀).im` via uniform continuity & bound of `F`!
    have hlog_c : Tendsto (fun p : ℝ≥0 × ℂ => QuantumZipper.logDerivFwd W (p.1 : ℝ) p.2)
        (𝓝[Iic t] t ×ˢ 𝓝[K] z₀) (𝓝 (QuantumZipper.logDerivFwd W t z₀)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let B : ℝ := max M 0 + 1
      have hB : 0 < B := by positivity
      let ε₁ : ℝ := ε / (2 * ((t : ℝ) + 1))
      have hε₁ : 0 < ε₁ := by positivity
      obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuousOn_iff.1 hF_unif ε₁ hε₁
      let δt : ℝ := ε / (2 * B)
      have hδt : 0 < δt := by positivity
      have hev_r : ∀ᶠ r : ℝ≥0 in 𝓝[Iic t] t, r ∈ Iic t ∧ |(r : ℝ) - (t : ℝ)| < δt := by
        refine Filter.Eventually.and self_mem_nhdsWithin ?_
        have htr := (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (fun r : ℝ≥0 => (r : ℝ)) (𝓝[Iic t] t) (𝓝 (t : ℝ)))
        exact (Metric.tendsto_nhds.1 htr δt hδt).mono fun r hr => by rwa [Real.dist_eq] at hr
      have hev_z : ∀ᶠ z : ℂ in 𝓝[K] z₀, z ∈ K ∧ dist z z₀ < δ :=
        Filter.Eventually.and self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hδ))
      filter_upwards [Filter.prod_mem_prod hev_r hev_z] with p hp
      rcases hp with ⟨⟨hr_le, hr_dist⟩, ⟨hz_K, hz_dist⟩⟩
      have hrt : (p.1 : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hr_le
      have hr0 : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.coe_nonneg
      have hInt_z : IntervalIntegrable (fun s => F (s, p.2)) volume 0 (p.1 : ℝ) :=
        (hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨(Set.uIcc_of_le hr0 ▸ hs).1, (Set.uIcc_of_le hr0 ▸ hs).2.trans hrt⟩, hz_K⟩)).intervalIntegrable
      have hInt_z0_1 : IntervalIntegrable (fun s => F (s, z₀)) volume 0 (p.1 : ℝ) :=
        (hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨(Set.uIcc_of_le hr0 ▸ hs).1, (Set.uIcc_of_le hr0 ▸ hs).2.trans hrt⟩, hz₀⟩)).intervalIntegrable
      have hInt_z0_2 : IntervalIntegrable (fun s => F (s, z₀)) volume (p.1 : ℝ) (t : ℝ) :=
        (hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨hr0.trans (Set.uIcc_of_le hrt ▸ hs).1, (Set.uIcc_of_le hrt ▸ hs).2⟩, hz₀⟩)).intervalIntegrable
      have hsplit_int : (∫ s in (0 : ℝ)..(t : ℝ), F (s, z₀)) =
          (∫ s in (0 : ℝ)..(p.1 : ℝ), F (s, z₀)) + (∫ s in (p.1 : ℝ)..(t : ℝ), F (s, z₀)) :=
        (intervalIntegral.integral_add_adjacent_intervals hInt_z0_1 hInt_z0_2).symm
      have hdist_eq : dist (QuantumZipper.logDerivFwd W (p.1 : ℝ) p.2) (QuantumZipper.logDerivFwd W t z₀) =
          ‖(∫ s in (0 : ℝ)..(p.1 : ℝ), (F (s, p.2) - F (s, z₀))) - (∫ s in (p.1 : ℝ)..(t : ℝ), F (s, z₀))‖ := by
        simp only [QuantumZipper.logDerivFwd, F, dist_eq_norm, neg_sub_neg]
        rw [hsplit_int, intervalIntegral.integral_sub hInt_z hInt_z0_1, ← norm_neg]
        congr 1; ring
      rw [hdist_eq]
      have h1 : ‖∫ s in (0 : ℝ)..(p.1 : ℝ), (F (s, p.2) - F (s, z₀))‖ ≤ ε₁ * |(p.1 : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        have hs' : s ∈ Icc (0 : ℝ) (p.1 : ℝ) := by
          rw [Set.uIoc_of_le hr0] at hs; exact ⟨hs.1.le, hs.2⟩
        have hsd : dist (s, p.2) (s, z₀) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz_dist
        have := hFδ (s, p.2) ⟨⟨hs'.1, hs'.2.trans hrt⟩, hz_K⟩ (s, z₀) ⟨⟨hs'.1, hs'.2.trans hrt⟩, hz₀⟩ hsd
        rw [dist_eq_norm] at this; exact this.le
      have h2 : ‖∫ s in (p.1 : ℝ)..(t : ℝ), F (s, z₀)‖ ≤ B * |(t : ℝ) - (p.1 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        have hs' : s ∈ Icc (p.1 : ℝ) (t : ℝ) := by
          rw [Set.uIoc_of_le hrt] at hs; exact ⟨hs.1.le, hs.2⟩
        have hb := hM (s, z₀) ⟨⟨hr0.trans hs'.1, hs'.2⟩, hz₀⟩
        exact hb.trans (by linarith [le_max_left M 0])
      have h1_lt : ε₁ * |(p.1 : ℝ) - 0| < ε / 2 := by
        rw [sub_zero, abs_of_nonneg hr0]
        have hle : ε₁ * (p.1 : ℝ) ≤ ε₁ * (t : ℝ) := mul_le_mul_of_nonneg_left hrt hε₁.le
        have hlt : ε₁ * (t : ℝ) < ε₁ * ((t : ℝ) + 1) := mul_lt_mul_of_pos_left (by linarith) hε₁
        have heq : ε₁ * ((t : ℝ) + 1) = ε / 2 := by
          dsimp [ε₁]; field_simp [show (t : ℝ) + 1 ≠ 0 by positivity]
        linarith
      have h2_lt : B * |(t : ℝ) - (p.1 : ℝ)| < ε / 2 := by
        rw [abs_sub_comm]
        have hlt : B * |(p.1 : ℝ) - (t : ℝ)| < B * δt := mul_lt_mul_of_pos_left hr_dist hB
        have heq : B * δt = ε / 2 := by
          dsimp [δt]; field_simp [hB.ne']
        linarith
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hlog : Tendsto (fun p : ℝ≥0 × ℂ => (QuantumZipper.logDerivFwd W (p.1 : ℝ) p.2).im)
        (𝓝[Iic t] t ×ˢ 𝓝[K] z₀) (𝓝 ((QuantumZipper.logDerivFwd W t z₀).im)) :=
      Complex.continuous_im.continuousAt.tendsto.comp hlog_c
    exact hu_lim.sub (tendsto_const_nhds.mul hlog)
  -- Convert pointwise joint convergence on compact `K` to uniform convergence on `K`!
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcover : ∀ z₀ ∈ K, ∃ s ∈ 𝓝[Iic t] t, ∃ u ∈ 𝓝[K] z₀,
      ∀ r ∈ s, ∀ z ∈ u,
        dist (N4_5W.stageMean k w a r z)
          ((a.reword w t).mean k (a.toDrive.centered t z) -
            chi k * (QuantumZipper.logDerivFwd W t z).im) < ε := by
    intro z₀ hz₀
    have hlim_cont : ContinuousOn (fun z => (a.reword w t).mean k (a.toDrive.centered t z) -
        chi k * (QuantumZipper.logDerivFwd W t z).im) K := by
      have huc := continuousOn_word_mean hk (a.reword w t)
      have h1 := N4_5ZM.continuousOn_couplingMean hW hW0' t.coe_nonneg k huc
      refine h1.mono fun z hz => ?_
      obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull t.coe_nonneg (hK hz).1 (hK hz).2
      exact (InteractingSLE.Chart.mem_dom_loewner_iff hW hW0' t.coe_nonneg).2 ⟨(hK hz).1, v, hv⟩
    have h1 := (hpt z₀ hz₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have h2 := (hlim_cont z₀ hz₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨s, hs, u₁, hu₁, hsu⟩ := Filter.mem_prod_iff.1 h1
    refine ⟨s, hs, u₁ ∩ {z | dist ((a.reword w t).mean k (a.toDrive.centered t z) -
        chi k * (QuantumZipper.logDerivFwd W t z).im)
        ((a.reword w t).mean k (a.toDrive.centered t z₀) -
          chi k * (QuantumZipper.logDerivFwd W t z₀).im) < ε / 2},
      Filter.inter_mem hu₁ h2, fun r hr z hz => ?_⟩
    have hd1 := Metric.mem_ball.1 (hsu (show (r, z) ∈ s ×ˢ u₁ from ⟨hr, hz.1⟩))
    have hd2 := hz.2
    exact (dist_triangle_right _ _ _).trans_lt (add_lt_add hd1 hd2 |>.trans_eq (add_halves ε))
  choose! sf hsf uf huf hsu using hcover
  have hopen_cover : ∀ z₀ ∈ K, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧ V ∩ K ⊆ uf z₀ := fun z₀ hz₀ => by
    obtain ⟨V, hVo, hzV, hVsub⟩ := mem_nhdsWithin.1 (huf z₀ hz₀)
    exact ⟨V, hVo, hzV, hVsub⟩
  choose! Vf hVfo hVfz hVfsub using hopen_cover
  obtain ⟨T, hTK_mem, hTK⟩ := hKc.elim_nhds_subcover (fun z₀ => if h : z₀ ∈ K then Vf z₀ else ∅) fun z₀ hz₀ => by
    rw [dif_pos hz₀]; exact (hVfo z₀ hz₀).mem_nhds (hVfz z₀ hz₀)
  have hsf_mem : (⋂ z₀ ∈ T, if z₀ ∈ K then sf z₀ else univ) ∈ 𝓝[Iic t] t :=
    (Filter.biInter_finset_mem T).2 fun z₀ _ => by
      split_ifs with hz₀
      · exact hsf z₀ hz₀
      · exact Filter.univ_mem
  filter_upwards [hsf_mem] with r hr z hz
  obtain ⟨z₀, hz₀T, hzV⟩ := mem_iUnion₂.1 (hTK hz)
  have hz₀K : z₀ ∈ K := hTK_mem z₀ hz₀T
  rw [dif_pos hz₀K] at hzV
  have hr' : r ∈ sf z₀ := by
    have := mem_iInter₂.1 hr z₀ hz₀T; rwa [if_pos hz₀K] at this
  rw [dist_comm]; exact hsu z₀ hz₀K r hr' z (hVfsub z₀ hz₀K ⟨hzV, hz⟩)

/-! ### 4. Unified conditional field laws for BOTH `a.life < ⊤` (`a.active`) and `a.life = ⊤` (`q.inPocket`) -/

/-- For a fixed open connected component `W` of `offTr c`, the zero-boundary GFF law on `W`
around a locally integrable mean `m` gives the exact conformal pullback law on `hWin`. -/
theorem map_pullAdd_eq_gffLaw_of_zbgff {W : TopologicalSpace.Opens ℂ}
    {f : ℂ → ℂ} {g m u : ℂ → ℝ} {μ : Measure HField} [IsProbabilityMeasure μ]
    (hWH : W ≤ hWin)
    (hf : DifferentiableOn ℂ f QH) (hm : MapsTo f QH QH) (hi : InjOn f QH)
    (hdom : f '' QH = (W : Set ℂ)) (hg : ContinuousOn g QH)
    (hG : IsZBGFFProcess W (offProc W m) μ)
    (hu : LocallyIntegrableOn u (points hWin))
    (hmean : ∀ φ : HTest, ∫ z, u z * φ z = (∫ z, m (f z) * φ z) + ∫ z, g z * φ z) :
    μ.map (pullAdd (U := hWin) hWin f g) = gffLaw hWin u := by
  let a : ℂ → ℝ := fun z => -g z
  have ha : ContinuousOn a QH := hg.neg
  have hc : (pchart f a).IsConformal := isConformal_pchart hf hm hi
  have hdom_eq : ((pchart f a).dom : Set ℂ) = (W : Set ℂ) := by
    rw [hc.coe_dom]; exact hdom
  have hdW : (pchart f a).dom ≤ W := fun z hz => show z ∈ (W : Set ℂ) from hdom_eq ▸ hz
  have hsplit : IsOpen ((W : Set ℂ) \ (pchart f a).dom) := by
    rw [hdom_eq, Set.diff_self]; exact isOpen_empty
  have hpull_eq : pullAdd (U := hWin) hWin f g = pullAdd (U := hWin) hWin f (fun z => -(1 : ℝ) * a z) := by
    funext h; congr 1; funext z; simp [a]
  have hmeas : Measurable (pullAdd (U := hWin) hWin f g) := by
    rw [hpull_eq]
    have e : pullAdd (U := hWin) hWin f (fun z => -(1 : ℝ) * a z) = Chart.chartTransport hc 1 0 (-1) :=
      funext fun h => pullAdd_eq_pchart hc hi ha 1 h
    rw [e]; exact Chart.measurable_chartTransport hc 1 0 (-1)
  have hzb := zbgff_pull hc hdW hsplit hG
  have hproc : IsZBGFFProcess hWin (fun φ h => pullAdd (U := hWin) hWin f g h φ - ∫ z, u z * φ z) μ := by
    convert hzb using 2 with φ
    funext h
    rw [hpull_eq, pull_apply hc hi ha hdW hWH 1 m h φ, pmean, hmean φ]
    simp only [a, neg_mul, one_mul, integral_neg]; ring
  exact N4_1.map_eq_gffLaw' hu ((N25_2.gff_iff hu).2 ⟨inferInstance, hmeas,
    ⟨(N25_2.measurable_sub_fld (regular hWin u)).comp hmeas, by
      have h_eq : (fun (φ : Test hWin) ω => (pullAdd (U := hWin) hWin f g ω - regular hWin u) φ) =
          (fun (φ : Test hWin) ω => pullAdd (U := hWin) hWin f g ω φ - ∫ z, u z * φ z) := by
        funext φ ω; simp [N25_2.regular_apply hu]
      rw [h_eq]; exact hproc⟩⟩)

/-- **Master active-step conditional kernel theorem (BOTH `a.life < ⊤` AND `a.life = ⊤`)**
for every ordinary ready word `w` (no `w.legal` hypothesis required!):
under `(paired k w).map Prod.fst`, for a.e. `c` (with `a := G c` from `exists_stage_reader`):
1. If `a.life < ⊤` and `(a.reword w a.life.toNNReal).ordered`:
   `((paired k w).condKernel c).map (fun h => a.active k h a.life.toNNReal) =
     (a.reword w a.life.toNNReal).field k`.
2. If `a.life = ⊤`: for EVERY `q : Pocket` with `q.ofChord c` and `q.exit = pole`,
   `((paired k w).condKernel c).map (q.inPocket k) =
     gffLaw hWin (Classical.epsilon (IsBoundedHarmonicExtension (q.pocketHeights w k) (q.changes w)))`. -/
theorem condKernel_active_and_pocket {k : ℝ} {w : Word}
    (hk : ordinary k) (hrdy : w.ready) [IsProbabilityMeasure (paired k w)] :
    ∃ G : Curve → Stage, Measurable G ∧ (chordal k w).map G = stageLaw k w ∧
    ∀ᵐ c ∂(paired k w).map Prod.fst,
      (G c).path = c ∧ (G c).toDrive.frozen w ∧ (G c).generated ∧ N2_8.SimpleStage (G c) ∧
      (G c).W 0 = 0 ∧ (G c).toDrive.transports w ∧
      ((G c).life < ⊤ → (G c |>.reword w (G c).life.toNNReal).ordered →
        ((paired k w).condKernel c).map (fun h => (G c).active k h (G c).life.toNNReal) =
          ((G c).reword w (G c).life.toNNReal).field k) ∧
      ((G c).life = ⊤ → ∀ q : Pocket, q.ofChord c → q.exit = pole →
        ((paired k w).condKernel c).map (q.inPocket k) =
          gffLaw hWin (Classical.epsilon
            (IsBoundedHarmonicExtension (q.pocketHeights w k) (q.changes w)))) := by
  haveI : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hk hrdy
  haveI : IsFiniteMeasure (paired k w) := inferInstance
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, _, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hrdy.1).1.exists
  haveI : IsProbabilityMeasure e.law := hSC.1
  have hhm := hSC.2.1.2.1
  obtain ⟨_, r, hann, hstop⟩ := n2_2 k w hk.1 hrdy.1 e.law F X B h hSC
  obtain ⟨R, hR, hRae⟩ := hann hrdy
  let S := runMax R
  have hS := runMax_stop hR
  have hmono := runMax_le_succ R
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, S n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    have he : (fun n => S n ω) = fun n => R n ω := funext (runMax_eq hω.1)
    rw [he]; exact hω.2.2
  have hA_stop : ∀ n, ∃ Mn : e.space → HField, GreenGiven e.law (hS n).measurableSpace h Mn
      fun ω => offAt (X ω) (S n ω) := fun n => by
    obtain ⟨_, _, _, Mn, hG, _⟩ := hstop (S n) (hS n) (hSl n)
    exact ⟨Mn, hG⟩
  choose Mn hG_stop using hA_stop
  obtain ⟨Z, hZA, hZe⟩ := N4_5N.exists_path_measurable hSC hXm hfg r S hS hmono hSl hSt
  have hle : (⨆ n, (hS n).measurableSpace) ≤ e.sigma := iSup_le fun n => (hS n).measurableSpace_le
  have hZm : Measurable Z := hZA.mono hle le_rfl
  have hPair : e.law.map (fun ω => (Z ω, h ω)) = paired k w := by
    have ha := N4_5K.aem_pair hk.1 hrdy.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    apply Measure.map_congr
    filter_upwards [hZe] with ω hω
    simp only [Function.comp_apply, hω]
  have hZlaw : e.law.map Z = (paired k w).map Prod.fst := by
    rw [← hPair, Measure.map_map measurable_fst (hZm.prodMk hhm)]; rfl
  obtain ⟨G, hGm, hGmap, hGa⟩ := N4_5ObservableMean.exists_stage_reader hk hrdy
  rw [← N4_5ZT.paired_fst hk.1 hrdy.1] at hGa
  have hGsample := ae_of_ae_map hZm.aemeasurable (hZlaw.symm ▸ hGa)
  have hXlaw := N4_5ZN.map_stageLaw hk.1 hrdy.1 hSC hXm hfg
  have hsimple := n2_8 k w hk hrdy
  rw [← hXlaw] at hsimple
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B)
    ⟨hSC.1, hSC.2.1.1⟩
  have hGZ : X =ᵐ[e.law] G ∘ Z := by
    filter_upwards [hGsample, hfg, hSC.2.1.1.2.2.2.2, ae_of_ae_map hXm.aemeasurable hsimple,
      htr, hZe, hSl 0] with ω hGω hfgω hinit hs htr he hpos
    obtain ⟨hp, hf, hg, hsG, hW0, htrG, _⟩ := hGω
    have he' : (X ω).path = (G (Z ω)).path := he.symm.trans hp.symm
    have hlife := (N4_5CapacityRead.life_eta_eq_of_path_eq hfgω.2 hg hs.1 hsG.1 hfgω.1.1 hf.1
      hinit.1 hW0 he').1
    have hposG : (0 : ℝ≥0∞) < (G (Z ω)).life := hlife ▸ (bot_le.trans_lt hpos)
    have hregX : N2_3.Regular w (X ω) := ⟨hfgω.1, hfgω.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
    have hregG : N2_3.Regular w (G (Z ω)) := by
      refine ⟨hf, hg, hW0, ?_, ?_⟩
      · intro i
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).1 i
        exact (heq ⟨le_rfl, le_rfl⟩).trans (IsLeftForceImage.apply_zero hv)
      · intro j
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).2 j
        exact (heq ⟨le_rfl, le_rfl⟩).trans (IsRightForceImage.apply_zero hv)
    exact N4_5CapacityRead.stage_eq_of_path_eq hregX hregG hs hsG htr.2 htrG he'
  -- Transfer the announcing sequence `S n` to Borel functions `TS n : Curve → ℝ≥0∞`!
  have hFD := N4_5EndChord.driveInfo_le_chord_null hXm r hZm hGm hGZ
  choose TS hTS hTSe using fun n => N4_5StopRead.exists_stop_read hFD (hS n)
  have hTS_lim : ∀ᵐ c ∂(paired k w).map Prod.fst,
      (∀ n, TS n c < (G c).life) ∧ Tendsto (fun n => TS n c) atTop (𝓝 (G c).life) := by
    rw [← hZlaw]
    have hm : MeasurableSet {c | (∀ n, TS n c < (G c).life) ∧
        Tendsto (fun n => TS n c) atTop (𝓝 (G c).life)} := by
      rw [setOf_and, setOf_forall]
      exact (MeasurableSet.iInter fun n =>
          measurableSet_lt (hTS n) ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm)).inter
        (measurableSet_tendsto_fun (l := atTop) hTS
          ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm))
    refine (ae_map_iff hZm.aemeasurable hm).2 ?_
    filter_upwards [hGZ, ae_all_iff.2 hTSe, ae_all_iff.2 hSl, hSt] with ω he hte hsl hst
    change X ω = G (Z ω) at he
    simpa only [← he, hte] using And.intro hsl hst
  -- Conditional Gaussian characteristic function at EVERY fixed test `Φ : HTest` (exact copy from `N4_5ConditionalAll`)!
  have hchar (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst,
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired k w).condKernel c =
        charGaussian (kernelMean k w Φ c) (QuantumZipper.zeroGFFTestCov (offTr c) Φ Φ) := by
    let f : HField → ℂ := fun u => Complex.exp (Complex.I * (u Φ : ℂ))
    have hf : Measurable f := N4_5ZR.measurable_cexp_apply Φ
    have hfi : Integrable (f ∘ h) e.law := Integrable.of_bound (hf.comp hhm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by simp [f, Complex.norm_exp_ofReal_mul_I])
    have hi := N4_5T.integrable_eval hSC Φ
    have hce := N4_5EndChord.condExp_end_eq_chord hk hrdy hSC hXm hfg r hS hZA hZe hfi
    have hJ := (N4_5EndChord.condExp_end_eq_chord hk hrdy hSC hXm hfg r hS hZA hZe hi).trans
      (condExp_kernelMean hZm hhm hPair Φ hi)
    have hK := condExp_ae_eq_integral_condDistrib hZm hhm.aemeasurable hf.stronglyMeasurable hfi
    have hKD (μ ν : Measure (Curve × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (e : μ = ν) : μ.condKernel = ν.condKernel := by subst ν; rfl
    have heK : condDistrib h Z e.law = (paired k w).condKernel := by
      rw [condDistrib]; exact hKD _ _ hPair
    rw [heK] at hK
    have hχ := N4_5ZR.condChar_end hSC hfg r hS hmono hSl hSt hG_stop Φ
    rw [← hZlaw]
    have hcont_cg : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
      unfold charGaussian
      exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).sub
          ((Complex.continuous_ofReal.comp continuous_snd).div_const 2))
    refine (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
      (hf.stronglyMeasurable.integral_kernel (κ := (paired k w).condKernel)).measurable
      (hcont_cg.measurable.comp ((measurable_kernelMean Φ).prodMk
        (N4_5M.measurable_cov_offTr Φ Φ))))).2 ?_
    filter_upwards [hce.trans hK, hχ, hJ, hZe] with ω h1 h2 h3 he
    have h1' : e.law[fun ω => cis ((h ω) Φ) | ⨆ n, (hS n).measurableSpace] ω =
        ∫ u, f u ∂(paired k w).condKernel (Z ω) := by
      convert h1 using 2; funext ω'; simp [f, cis, mul_comm]
    exact h1'.symm.trans (h2.trans (by rw [h3, ← he]; rfl))
  -- For EVERY fixed test `Φ : HTest` and fixed connected compact `Kc s ⊆ H` containing `tsupport Φ`:
  -- whenever `Kc s ⊆ H \ a.path.finiteTrace` AND `closing a z₀ = a.life` (which holds in BOTH Branch A and Branch B!),
  -- `pairAtTime k w Φ (G c, (TS n c).toNNReal) → kernelMean k w Φ c`!
  have hlife_lim (Φ : HTest) (s : Finset (ℚ × ℚ × ℚ)) (hsH : Kc s ⊆ QH) (hsp : IsPreconnected (Kc s))
      (hsne : (Kc s).Nonempty) (hΦs : tsupport Φ ⊆ Kc s) :
      ∀ᵐ c ∂(paired k w).map Prod.fst,
        Kc s ⊆ (offTr c : Set ℂ) →
        (∃ z₀ ∈ Kc s, closing (G c) z₀ = (G c).life) →
        Tendsto (fun n => pairAtTime k w Φ (G c, (TS n c).toNNReal)) atTop
          (𝓝 (kernelMean k w Φ c)) := by
    obtain ⟨z₀, hz₀⟩ := hsne
    have hi := N4_5T.integrable_eval hSC Φ
    have hJ := (N4_5EndChord.condExp_end_eq_chord hk hrdy hSC hXm hfg r hS hZA hZe hi).trans
      (condExp_kernelMean hZm hhm hPair Φ hi)
    obtain ⟨τ, _, _, hlimit⟩ := N4_5CompactMeanLimit.exists_compact_mean_limit hk hrdy hSC hXm hfg r
      hS hmono hSl hSt Φ (isCompact_Kc s) hsp hsH hz₀ hΦs
    let A : ℕ → Curve → ℝ := fun n c => pairAtTime k w Φ (G c, (TS n c).toNNReal)
    have hAm (n : ℕ) : Measurable (A n) := (measurable_pairAtTime k w Φ).comp
      (hGm.prodMk (ENNReal.measurable_toNNReal.comp (hTS n)))
    let C : Curve → ℝ≥0∞ := fun c => closeObs (z₀, G c)
    have hCm : Measurable C := measurable_closeObs.comp (measurable_const.prodMk hGm)
    -- Measurable transfer on `{c | Kc s ⊆ offTr c ∧ C c = (G c).life}`!
    have hm : MeasurableSet {c : Curve | Kc s ⊆ (offTr c : Set ℂ) → C c = (G c).life →
        Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
      have e : {c : Curve | Kc s ⊆ (offTr c : Set ℂ) → C c = (G c).life →
          Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} =
          ({c | Kc s ⊆ (offTr c : Set ℂ)}ᶜ ∪ {c | C c = (G c).life}ᶜ) ∪
          {c | Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
        ext c; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
      rw [e]
      exact ((N4_5ZV.measurableSet_compact_subset_offTr (isCompact_Kc s)).compl.union
        (measurableSet_eq_fun hCm ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm)).compl).union
        (measurableSet_tendsto_fun (l := atTop) hAm (measurable_kernelMean Φ))
    have htr_ae : ∀ᵐ c ∂(paired k w).map Prod.fst,
        Kc s ⊆ (offTr c : Set ℂ) → C c = (G c).life →
        Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c)) := by
      rw [← hZlaw]
      refine (ae_map_iff hZm.aemeasurable hm).2 ?_
      filter_upwards [hlimit, hZe, hGZ, hfg, ae_all_iff.2 hTSe, hJ] with ω hl he hg hf hte hj hKT hCeq
      change X ω = G (Z ω) at hg
      have hKT' : Kc s ⊆ H \ (X ω).path.finiteTrace := by rwa [← he]
      have hclose_eq : closing (X ω) z₀ = (X ω).life := by
        have h1 : C (Z ω) = closing (X ω) z₀ := by
          change closeObs (z₀, G (Z ω)) = _; rw [← hg, closeObs_eq hf.1.1 (hsH hz₀)]
        rw [← h1, hCeq, ← hg]
      have h := hl hKT'
      have h' := h; simp only [hj, hclose_eq, lt_irrefl, ↓reduceIte] at h'; exact h'.congr fun n => by simp only [A, ← hg, hte n]
      
    -- On any connected `Kc s ⊆ offTr c`, `closing (G c) z` is constant across `z ∈ Kc s`!
    filter_upwards [htr_ae, hGa] with c hc hGc hKT ⟨z₁, hz₁, hcl₁⟩
    obtain ⟨hpath, hf, hg, _, _, _, _⟩ := hGc
    have hcl₀ : closing (G c) z₀ = (G c).life := by
      refine le_antisymm (min_le_left _ _) (le_of_not_gt fun hlt => ?_)
      -- If `closing (G c) z₀ < (G c).life`, pick `r` with `closing (G c) z₀ < r < (G c).life`;
      -- then `z₀ ∈ fwdHull r`, contradicting `disjoint_hull` from `z₁` (which has `closing z₁ = life > r`)!
      obtain ⟨r, hr1, hr2⟩ := exists_between hlt
      have hrne : r ≠ ⊤ := ne_top_of_lt hr2
      have hd := N4_5CompactMeanLimit.disjoint_hull hg hsp (hpath.symm ▸ hKT) hz₁
        (t := r.toNNReal) (by rw [ENNReal.coe_toNNReal hrne, hcl₁]; exact hr2)
      have hz0_in : z₀ ∈ QuantumZipper.fwdHull (fun s : ℝ => (G c).W s.toNNReal) (r.toNNReal : ℝ) := by
        refine ⟨hsH hz₀, ?_⟩
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hrne]
        have hsw : closing (G c) z₀ = QuantumZipper.swallowTime (fun s : ℝ => (G c).W s.toNNReal) z₀ := by
          unfold closing at hlt ⊢; rcases min_choice (G c).life (QuantumZipper.swallowTime (fun s : ℝ => (G c).W s.toNNReal) z₀) with e | e
          · rw [e] at hlt; exact absurd hlt (lt_irrefl _)
          · exact e
        rw [← hsw]; exact hr1.le
      exact Set.disjoint_left.1 hd hz₀ hz0_in
    have hCeq : C c = (G c).life := by
      change closeObs (z₀, G c) = _
      rw [closeObs_eq hf.1 (hsH hz₀), hcl₀]
    exact hc hKT hCeq
  -- Collect countable intersections over all `(s, j)` (`ψt s j`) and smooth cuts `cut (ψt s j) t`!
  have hall_char : ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ s j,
      ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂(paired k w).condKernel c =
        charGaussian (kernelMean k w (ψt s j) c) (QuantumZipper.zeroGFFTestCov (offTr c) (ψt s j) (ψt s j)) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun j => hchar (ψt s j)
  have hall_int : ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ s j t,
      Integrable (fun u : HField => u (cut (ψt s j) t)) ((paired k w).condKernel c) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun j => ae_all_iff.2 fun t => ?_
    have hm : Measurable (fun p : Curve × HField => p.2 (cut (ψt s j) t)) :=
      (LQGMetric.measurable_distOn_apply _).comp measurable_snd
    have hi : Integrable (fun p : Curve × HField => p.2 (cut (ψt s j) t)) (paired k w) := by
      rw [← hPair, integrable_map_measure hm.aestronglyMeasurable (hZm.prodMk hhm).aemeasurable]
      exact N4_5T.integrable_eval hSC _
    exact hi.condKernel_ae
  have hall_lim : ∀ᵐ c ∂(paired k w).map Prod.fst,
      ∀ s j t u, Kc u ⊆ QH → IsPreconnected (Kc u) → (Kc u).Nonempty →
        tsupport (cut (ψt s j) t : ℂ → ℝ) ⊆ Kc u →
        Kc u ⊆ (offTr c : Set ℂ) → (∃ z₀ ∈ Kc u, closing (G c) z₀ = (G c).life) →
        Tendsto (fun n => pairAtTime k w (cut (ψt s j) t) (G c, (TS n c).toNNReal)) atTop
          (𝓝 (kernelMean k w (cut (ψt s j) t) c)) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun j => ae_all_iff.2 fun t => ae_all_iff.2 fun u => ?_
    by_cases hu : Kc u ⊆ QH ∧ IsPreconnected (Kc u) ∧ (Kc u).Nonempty ∧
        tsupport (cut (ψt s j) t : ℂ → ℝ) ⊆ Kc u
    · exact (hlife_lim (cut (ψt s j) t) u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2).mono fun _ hc _ _ _ _ => hc
    · exact ae_of_all _ fun _ h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hu
  -- Also `IsProbabilityMeasure ((paired k w).condKernel c)` for a.e. `c` (from `IsMarkovKernel`)
  refine ⟨G, hGm, hGmap, ?_⟩
  filter_upwards [hGa, hTS_lim, hall_char, hall_int, hall_lim] with
    c hGc hTSc hcharc hintc hlimc
  obtain ⟨hpath, hf, hg, hs, hW0, htr, _⟩ := hGc
  set a := G c
  have hW : Continuous a.toDrive.realDriver := hf.1.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  refine ⟨hpath, hf, hg, hs, hW0, htr, ?_, ?_⟩
  · -- **Branch A: `a.life < ⊤` → `a.active k h t ~ (a.reword w t).field k`!**
    intro hfin hord
    set t := a.life.toNNReal
    have ht_coe : (t : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal (ne_top_of_lt hfin)
    -- `c.finiteTrace = a.track t` since `a.η` is frozen past `t`!
    have htr_eq : c.finiteTrace = a.track t := by
      rw [← hpath]
      ext z; constructor
      · rintro ⟨u, hu, huz⟩
        have hgood := PathMeasurable.good_of_generated hg
        rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · change a.path.finish = pt z at huz
          rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply,
            if_pos hgood] at huz
          simp only [Stage.fromTime, lt_irrefl, ↓reduceIte, Stage.endPoint, ne_top_of_lt hfin] at huz
          exact ⟨t, ⟨bot_le, le_rfl⟩, OnePoint.coe_injective (by simpa [pt] using huz)⟩
        · have hmem_tr : a.path.run u ∈ a.path.trace := ⟨u, ⟨hu.1, hu1.le⟩, rfl⟩
          rw [PathMeasurable.path_eq_raw hgood, N15_3G1Cut.trace_ofRaw] at hmem_tr
          obtain ⟨v, hv⟩ := hmem_tr
          rw [PathMeasurable.raw_apply, if_pos hgood] at hv
          unfold Stage.fromTime at hv
          have hη : ∃ r : ℝ≥0, a.path.run u = pt (a.η r) := by
            rw [PathMeasurable.path_eq_raw hgood]
            by_cases h1 : (v : ℝ) < 1
            · rw [if_pos h1] at hv
              exact ⟨((v : ℝ) / (1 - (v : ℝ))).toNNReal, hv.symm⟩
            · rw [if_neg h1] at hv
              simp only [Stage.endPoint, ne_of_lt hfin, ↓reduceIte] at hv
              exact ⟨a.life.toNNReal, hv.symm⟩
          obtain ⟨r, hr⟩ := hη
          have hz_eq : a.η r = z := OnePoint.coe_injective (hr.symm.trans huz)
          rcases le_or_gt r t with hrt | htr'
          · exact ⟨r, ⟨bot_le, hrt⟩, hz_eq⟩
          · refine ⟨t, ⟨bot_le, le_rfl⟩, ?_⟩
            rw [← hz_eq]; exact (hg.2.2.1 r (ht_coe ▸ ENNReal.coe_le_coe.2 htr'.le)).symm
      · rintro ⟨r, _, rfl⟩
        exact N4_5Q.mem_finiteTrace hg r
    have hfill : a.toDrive.hull t = InteractingSLE.fillH (a.track t) := by
      have hgen_t : IsGeneratingTrace a.W t a.η := ht_coe.symm ▸ hg.1
      exact InteractingSLE.Theorem14.SB.Lk.fwdHull_eq_fillH_horizon hf.1 hW0 hgen_t
    have htrack_c : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hg)
    let W_op : TopologicalSpace.Opens ℂ :=
      ⟨QH \ a.toDrive.hull t, by rw [hfill]; exact InteractingSLE.isOpen_H_diff_fillH htrack_c.isBounded⟩
    have hW_sub : W_op ≤ offTr c := by
      intro z hz
      refine ⟨hz.1, fun hmem => hz.2 ?_⟩
      rw [hfill]; exact N7_3Base.mem_fillH_of_mem ⟨hz.1, htr_eq ▸ hmem⟩
    have hW_comp : IsComp (offTr c : Set ℂ) (W_op : Set ℂ) := by
      -- `QH \ fillH (a.track t)` is the unbounded connected component of `QH \ a.track t`!
      change IsComp (QH \ c.finiteTrace) (QH \ a.toDrive.hull t)
      rw [htr_eq, hfill]
      exact N7_3Base.isComp_H_diff_fillH htrack_c.isClosed htrack_c.isBounded
    have hsplit : IsOpen ((offTr c : Set ℂ) \ (W_op : Set ℂ)) :=
      N4_5J.isOpen_diff_comp (offTr c).isOpen hW_comp
    -- Define the active mean `m_act` on `W_op`:
    let m_act : ℂ → ℝ := fun z =>
      (a.reword w t).mean k (a.toDrive.centered t z) -
        chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver t z).im
    have hm_cont : ContinuousOn m_act (W_op : Set ℂ) := by
      have h1 := N4_5ZM.continuousOn_couplingMean hW hW0' t.coe_nonneg k (continuousOn_word_mean hk.1 (a.reword w t))
      refine h1.mono fun z hz => ?_
      obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull t.coe_nonneg hz.1 hz.2
      exact (InteractingSLE.Chart.mem_dom_loewner_iff hW hW0' t.coe_nonneg).2 ⟨hz.1, v, hv⟩
    -- Identify `kernelMean k w (ψt s j) c = ∫ z, m_act z * ψt s j z` for every `ob s ⊆ W_op`!
    have hchar_W : ∀ s j, ob s ⊆ (W_op : Set ℂ) →
        ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂(paired k w).condKernel c =
          gCF (offTr c) m_act (ψt s j) := by
      intro s j hob
      have hcut_eq : ∀ u', tsupport (cut (ψt s j) u' : ℂ → ℝ) ⊆ (W_op : Set ℂ) →
          kernelMean k w (cut (ψt s j) u') c = ∫ z, m_act z * cut (ψt s j) u' z := by
        intro u' hΦW
        obtain ⟨z₀, hz₀⟩ : (W_op : Set ℂ).Nonempty := by
          refine ⟨a.unzip t Complex.I, ?_⟩
          have hI : Complex.I ∈ QH := by simp [QuantumZipper.H]
          change QuantumZipper.fwdMapInv a.toDrive.realDriver t Complex.I ∈ QH \ QuantumZipper.fwdHull a.toDrive.realDriver t
          rw [← QuantumZipper.RS.image_fwdMapInv_H hW hW0' t.coe_nonneg]
          exact mem_image_of_mem _ hI
        have hW_pre : IsPreconnected (W_op : Set ℂ) := by
          obtain ⟨z₁, _, hz₁⟩ := hW_comp; rw [hz₁]; exact isPreconnected_connectedComponentIn
        obtain ⟨u, hKu, huW, hup, hz₀u⟩ :=
          N4_5ZQ.exists_Kc W_op.isOpen hW_pre hz₀ (cut (ψt s j) u').hasCompactSupport hΦW
        have hcl_eq : closing a z₀ = a.life := by
          refine le_antisymm (min_le_left _ _) (le_min le_rfl ?_)
          have hnot : z₀ ∉ QuantumZipper.fwdHull a.toDrive.realDriver t := (huW hz₀u).2
          by_contra hlt; push_neg at hlt
          exact hnot ⟨(huW hz₀u).1, by rw [ENNReal.ofReal_coe_nnreal, ht_coe]; exact hlt.le⟩
        have h1 := hlimc s j u' u (huW.trans fun z hz => hz.1) hup ⟨z₀, hz₀u⟩ hKu
          (huW.trans hW_sub) ⟨z₀, hz₀u, hcl_eq⟩
        have hunif := stageMean_tendstoUniformlyOn_horizon hk.1 hf hW0 hord (isCompact_Kc u) huW
        have hpair' : Tendsto (fun r : ℝ≥0 => ∫ z, N4_5W.stageMean k w a r z * cut (ψt s j) u' z)
            (𝓝[Iic t] t) (𝓝 (∫ z, m_act z * cut (ψt s j) u' z)) := by
          refine N4_5ZM.tendsto_pair (cut (ψt s j) u') ?_ (hm_cont.mono hΦW) (hunif.mono hKu)
          filter_upwards [self_mem_nhdsWithin] with r (hr : r ≤ t)
          exact N4_5ZM.continuousOn_stageMean k w hW hW0 r (cut (ψt s j) u').tsupport_subset
            fun z hz hmem => (huW (hKu hz)).2 (N4_5ZP.fwdHull_mono (by exact_mod_cast hr) hmem)
        have hseq : Tendsto (fun n => (TS n c).toNNReal) atTop (𝓝[Iic t] t) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
          · exact (ENNReal.tendsto_toNNReal (ne_top_of_lt hfin)).comp hTSc.2
          · exact ENNReal.toNNReal_mono (ne_top_of_lt hfin) (hTSc.1 n).le
        have h2 : Tendsto (fun n => pairAtTime k w (cut (ψt s j) u') (a, (TS n c).toNNReal)) atTop
            (𝓝 (∫ z, m_act z * cut (ψt s j) u' z)) := by
          refine (hpair'.comp hseq).congr fun n => ?_
          have hlt_n : (((TS n c).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := by
            rw [ENNReal.coe_toNNReal (ne_top_of_lt (hTSc.1 n))]; exact hTSc.1 n
          have hdisj_n : Disjoint (tsupport (cut (ψt s j) u' : ℂ → ℝ))
              (QuantumZipper.fwdHull a.toDrive.realDriver ((TS n c).toNNReal : ℝ)) :=
            Set.disjoint_left.2 fun z hz hmem => (huW (hKu hz)).2
              (N4_5ZP.fwdHull_mono (by exact_mod_cast ENNReal.toNNReal_mono (ne_top_of_lt hfin) (hTSc.1 n).le) hmem)
          exact (pairAtTime_eq hf htr hlt_n _ hdisj_n).symm
        exact tendsto_nhds_unique h1 h2
      have hcut_id : cut (ψt s j) s = ψt s j := by
        ext z
        have hopen_empty : IsOpen (ob s \ ob s) := by simp
        rw [N4_5ZS.cut_eq_indicator (ψt s j) hopen_empty (tsupport_ψt s j)]
        by_cases hz : z ∈ ob s
        · exact Set.indicator_of_mem hz _
        · rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (fun hm => hz (tsupport_ψt s j hm))]
      have hkm : kernelMean k w (ψt s j) c = ∫ z, m_act z * ψt s j z := by
        rw [← hcut_id]
        exact hcut_eq s (by rw [hcut_id]; exact (tsupport_ψt s j).trans hob)
      rw [hcharc s j, hkm]; unfold charGaussian gCF; congr 1; push_cast; ring
    have hzb := N4_5ZR.zbgff_of_char (offTr_sub c) hW_sub hsplit (hm_cont.locallyIntegrableOn W_op.isOpen.measurableSet) hchar_W
    -- Pull back via `a.unzip t : H → W_op` and add `chi k * (logDerivFwd W t (a.unzip t z)).im`!
    have hud : DifferentiableOn ℂ (a.unzip t) QH :=
      QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0' t.coe_nonneg
    have hum : MapsTo (a.unzip t) QH QH := fun z hz =>
      QuantumZipper.RS.fwdMapInv_mem_H hW hW0' t.coe_nonneg hz
    have hui : InjOn (a.unzip t) QH := fun z hz y hy heq => by
      have h1 := congrArg (QuantumZipper.fwdMap a.toDrive.realDriver t) heq
      change QuantumZipper.fwdMap a.toDrive.realDriver t (QuantumZipper.fwdMapInv a.toDrive.realDriver t z) =
        QuantumZipper.fwdMap a.toDrive.realDriver t (QuantumZipper.fwdMapInv a.toDrive.realDriver t y) at h1
      rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0' t.coe_nonneg hz,
        QuantumZipper.RS.fwdMap_fwdMapInv hW hW0' t.coe_nonneg hy] at h1
    have hdom : a.unzip t '' QH = (W_op : Set ℂ) :=
      QuantumZipper.RS.image_fwdMapInv_H hW hW0' t.coe_nonneg
    have hgc : ContinuousOn (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im) QH :=
      continuousOn_const.mul (N37_3.continuousOn_logTerm hW hW0' t.coe_nonneg)
    exact map_pullAdd_eq_gffLaw_of_zbgff (fun z (hz : z ∈ (W_op : Set ℂ)) => hz.1) hud hum hui hdom hgc hzb
      ((continuousOn_word_mean hk.1 (a.reword w t)).locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet) fun φ => by
      have h1 : Integrable (fun z => m_act (a.unzip t z) * φ z) :=
        N4_5J.integrable_mul_test (hm_cont.comp hud.continuousOn fun z hz => by
          rw [← hdom]; exact mem_image_of_mem _ hz) φ
      have h2 : Integrable (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im * φ z) :=
        N4_5J.integrable_mul_test hgc φ
      rw [← integral_add h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ QH
      · simp only [m_act, Drive.centered, Stage.unzip]
        rw [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0' t.coe_nonneg hz]; ring
      · simp [φ.zero_on_compl hz]
  · -- **Branch B: `a.life = ⊤` → `q.inPocket k h ~ gffLaw hWin u_q` for EVERY `q.ofChord c` with `q.exit = pole`!**
    intro hinf q hq hqexit
    have hq' : q.ofChord a.path := by rwa [hpath]
    have hF := N4_5ZL.frozen_good k w hg hf hs hW0 htr hq' (Or.inl (Or.inl hinf))
    have hclose_top : N4_5ZE.closeTime a q = ⊤ := by
      unfold N4_5ZE.closeTime; rw [ite_eq_left hqexit]
    obtain ⟨u_q, hu_q, hconv_q⟩ := hF.2.2
    -- Construct the exact point mean `m_q` on `q.dom`!
    let m_q : ℂ → ℝ := fun z =>
      u_q ((N4_5J.pc q).1 z) + chi k * q.arg ((N4_5J.pc q).1 z)
    have hpm_q : N4_5J.PointMean k w q m_q := by
      refine ⟨u_q, hu_q, fun z hz => ?_⟩
      simp only [m_q]
      have hinv : (N4_5J.pc q).1 (localCoord q.chart z) = z := (N4_5J.pc_conformal hq).2.2 z hz
      rw [hinv]
    have hm_cont : ContinuousOn m_q (q.dom : Set ℂ) := by
      have hc := N4_5J.pc_conformal hq
      have huc : ContinuousOn u_q QH := fun z hz => (hu_q.1 z hz).1.continuousAt.continuousWithinAt
      have hg' : ContinuousOn (fun z => u_q z + chi k * q.arg z) QH :=
        huc.add (continuousOn_const.mul (N4_5J.pocket_facts hq).2.2.2.2)
      have hdom_eq : ((N4_5J.pc q).dom : Set ℂ) = points q.dom := N4_5J.coe_pc_dom hq
      refine hg'.comp (hc.differentiableOn_fwd.continuousOn.mono (hdom_eq.symm.subset)) fun z hz =>
        hc.fwd_mem (hdom_eq.symm.subset hz)
    have hq_sub : q.dom ≤ offTr c := by
      intro z hz
      obtain ⟨z₀, _, hz₀⟩ := hq.2.2.2.1
      change z ∈ QuantumZipper.H \ c.finiteTrace
      exact connectedComponentIn_subset _ _ (show z ∈ connectedComponentIn (QuantumZipper.H \ c.finiteTrace) z₀ from hz₀ ▸ hz)
    have hq_split : IsOpen ((offTr c : Set ℂ) \ (q.dom : Set ℂ)) :=
      N4_5J.isOpen_diff_comp (offTr c).isOpen hq.2.2.2.1
    have hchar_q : ∀ s j, ob s ⊆ (q.dom : Set ℂ) →
        ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂(paired k w).condKernel c =
          gCF (offTr c) m_q (ψt s j) := by
      intro s j hob
      have hcut_eq : ∀ u', tsupport (cut (ψt s j) u' : ℂ → ℝ) ⊆ (q.dom : Set ℂ) →
          kernelMean k w (cut (ψt s j) u') c = ∫ z, m_q z * cut (ψt s j) u' z := by
        intro u' hΦq
        obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hq.2.2.2.1
        have hz₀_in : z₀ ∈ points q.dom := by rw [hz₀_eq]; exact mem_connectedComponentIn hz₀_mem
        have hq_pre : IsPreconnected (points q.dom) := by rw [hz₀_eq]; exact isPreconnected_connectedComponentIn
        obtain ⟨u, hKu, huq, hup, hz₀u⟩ :=
          N4_5ZQ.exists_Kc q.dom.isOpen hq_pre hz₀_in (cut (ψt s j) u').hasCompactSupport hΦq
        have hcl_eq : closing a z₀ = a.life := by
          refine le_antisymm (min_le_left _ _) (le_min le_rfl ?_)
          rw [hinf]
          -- `q.dom` avoids `fwdHull r` for every finite `r < ⊤`!
          refine le_of_forall_lt fun b hb => ?_
          have hne : b ≠ ⊤ := ne_top_of_lt hb
          have hd := N4_5ZM.disjoint_hull hq' hF (s := b.toNNReal) (by
            rw [hclose_top, ENNReal.coe_toNNReal hne]; exact hb)
          have hnot := Set.disjoint_left.1 hd hz₀_in
          by_contra hle; push_neg at hle
          exact hnot ⟨(hq_sub hz₀_in).1, by rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hne]; exact hle⟩
        have h1 := hlimc s j u' u (huq.trans fun z hz => (hq_sub hz).1) hup ⟨z₀, hz₀u⟩ hKu
          (huq.trans hq_sub) ⟨z₀, hz₀u, hcl_eq⟩
        have hlim := N4_5ZM.tendsto_pair_frozen k w hW hW0 hq' hF hpm_q (cut (ψt s j) u') hΦq
        have hseq : Tendsto (fun n => (TS n c).toNNReal) atTop
            (Filter.comap (fun r : ℝ≥0 => (r : ℝ≥0∞)) (𝓝[<] N4_5ZE.closeTime a q)) := by
          rw [tendsto_comap_iff, hclose_top]
          have e : ((fun r : ℝ≥0 => (r : ℝ≥0∞)) ∘ fun n => (TS n c).toNNReal) = fun n => TS n c :=
            funext fun n => ENNReal.coe_toNNReal (ne_top_of_lt (hTSc.1 n))
          rw [e]
          exact tendsto_nhdsWithin_iff.2 ⟨hinf ▸ hTSc.2, Eventually.of_forall fun n => hinf ▸ hTSc.1 n⟩
        have h2 : Tendsto (fun n => pairAtTime k w (cut (ψt s j) u') (a, (TS n c).toNNReal)) atTop
            (𝓝 (∫ z, m_q z * cut (ψt s j) u' z)) := by
          refine (hlim.comp hseq).congr fun n => ?_
          have hlt_n : (((TS n c).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := by
            rw [ENNReal.coe_toNNReal (ne_top_of_lt (hTSc.1 n))]; exact hTSc.1 n
          have hd := (N4_5ZM.disjoint_hull hq' hF (hclose_top.symm ▸ (hinf ▸ hlt_n))).mono_left hΦq
          exact (pairAtTime_eq hf htr hlt_n _ hd).symm
        exact tendsto_nhds_unique h1 h2
      have hcut_id : cut (ψt s j) s = ψt s j := by
        ext z
        have hopen_empty : IsOpen (ob s \ ob s) := by simp
        rw [N4_5ZS.cut_eq_indicator (ψt s j) hopen_empty (tsupport_ψt s j)]
        by_cases hz : z ∈ ob s
        · exact Set.indicator_of_mem hz _
        · rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (fun hm => hz (tsupport_ψt s j hm))]
      have hkm : kernelMean k w (ψt s j) c = ∫ z, m_q z * ψt s j z := by
        rw [← hcut_id]
        exact hcut_eq s (by rw [hcut_id]; exact (tsupport_ψt s j).trans hob)
      rw [hcharc s j, hkm]; unfold charGaussian gCF; congr 1; push_cast; ring
    have hzb := N4_5ZR.zbgff_of_char (offTr_sub c) hq_sub hq_split (hm_cont.locallyIntegrableOn q.dom.isOpen.measurableSet) hchar_q
    have hpf := N4_5J.pocket_facts hq
    let u_eps := Classical.epsilon (IsBoundedHarmonicExtension (q.pocketHeights w k) (q.changes w))
    have hu_eps : IsBoundedHarmonicExtension (q.pocketHeights w k) (q.changes w) u_eps :=
      Classical.epsilon_spec ⟨u_q, hu_q⟩
    have hpm_eq := N4_5J.pocketMean_of_point hq hpm_q u_eps hu_eps
    have hu_eps_cont : ContinuousOn u_eps QH := fun z hz => (hu_eps.1 z hz).1.continuousAt.continuousWithinAt
    exact map_pullAdd_eq_gffLaw_of_zbgff (fun z hz => (hq_sub hz).1)
      hpf.1 hpf.2.1 hpf.2.2.1 hpf.2.2.2.1 (continuousOn_const.mul hpf.2.2.2.2) hzb
      (hu_eps_cont.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet) fun φ => by
        rw [hpm_eq φ, N4_5J.pmean]
        have heq : (∫ z, (-(chi k * q.arg z)) * φ z) = -(chi k * ∫ z, q.arg z * φ z) := by
          have : (fun z => (-(chi k * q.arg z)) * φ z) = fun z => (-chi k) * (q.arg z * φ z) := by
            funext z; ring
          rw [this, integral_const_mul]; ring
        simp only [neg_mul] at heq ⊢; rw [heq]; ring

/-! ### 5. Disintegration identities under `w.field k` for `sampleStage (k, w, h)` -/

/-- Under `h ~ w.field k`, `(sampleStage (k, w, h), h)` has law `coupled k w`. -/
theorem map_sampleStage_field_eq_coupled {k : ℝ} {w : Word}
    (hk : ordinary k) (hrdy : w.ready) :
    (w.field k).map (fun h : HField => (sampleStage (k, w, h), h)) = coupled k w := by
  have hS := sampler_sampleStage
  have hmeas : Measurable fun h : HField => (sampleStage (k, w, h), h) :=
    (hS.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have hmarg : (coupled k w).map Prod.snd = w.field k := N4_1.coupled_snd' hk.1 hrdy.1
  rw [← hmarg, Measure.map_map hmeas measurable_snd]
  have hae : (fun p : Stage × HField => (sampleStage (k, w, p.2), p.2)) =ᵐ[coupled k w] id := by
    filter_upwards [hS.2 k hk w hrdy] with p hp
    exact Prod.ext hp rfl
  exact (Measure.map_congr hae).trans Measure.map_id

set_option maxHeartbeats 800000 in
/-- **Rectangle disintegration for a single active step under `w.field k`**:
1. Finite-lifetime branch (`a.life < ⊤`): conditional on `a = sampleStage (k, w, h)`,
   `a.active k h a.life.toNNReal` has law `(a.reword w a.life.toNNReal).field k`.
2. Infinite-lifetime branch (`a.life = ⊤`): conditional on `a = sampleStage (k, w, h)`,
   `(incident a.path s.opp.sign).inPocket k h` has law `gffLaw hWin u_q`. -/
theorem active_step_disintegration {k : ℝ} {s : Side} {w : Word}
    (hk : ordinary k) (hw : PassWordOK k s w) (hrdy : w.ready) :
    (∀ (A : Set Stage) (B : Set HField), MeasurableSet A → MeasurableSet B →
      (w.field k) {h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life < ⊤ ∧
        (sampleStage (k, w, h)).active k h (sampleStage (k, w, h)).life.toNNReal ∈ B} =
      ∫⁻ h in {h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life < ⊤},
        ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal).field k B ∂w.field k) ∧
    (∀ (A : Set Stage) (B : Set HField), MeasurableSet A → MeasurableSet B →
      (w.field k) {h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life = ⊤ ∧
        (incident (sampleStage (k, w, h)).path s.opp.sign).inPocket k h ∈ B} =
      ∫⁻ h in {h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life = ⊤},
        gffLaw hWin (Classical.epsilon (IsBoundedHarmonicExtension
          ((incident (sampleStage (k, w, h)).path s.opp.sign).pocketHeights w k)
          ((incident (sampleStage (k, w, h)).path s.opp.sign).changes w))) B ∂w.field k) := by
  haveI : IsProbabilityMeasure (w.field k) := isProbabilityMeasure_word_field hk.1 w
  haveI : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hk hrdy
  haveI : IsFiniteMeasure (paired k w) := inferInstance
  obtain ⟨G, hGm, hGmap, hGker⟩ := condKernel_active_and_pocket hk hrdy
  have hreg := ae_stage_regular_of_passWordOK hk hw hrdy
  have hS := sampler_sampleStage
  have hSm : Measurable fun h : HField => sampleStage (k, w, h) :=
    hS.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hpair_map : (coupled k w).map (fun p : Stage × HField => (p.1.path, p.2)) = paired k w := rfl
  have hG_eq : ∀ᵐ p ∂coupled k w, G p.1.path = p.1 := by
    have h1 : ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).path = c := hGker.mono fun _ h => h.1
    obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, _, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
      Classical.epsilon_spec (n2_3.1 k hk.1 w hrdy.1).1.exists
    obtain ⟨G', hG'm, hG'⟩ := N4_5EndChord.exists_stage_of_chord hk hrdy hSC hXm hfg
    -- `G c` and `G' c` agree a.e. because both satisfy `(G c).path = c` and `N4_5CapacityRead.stage_eq_of_path_eq`!
    rw [← hlaw]
    haveI : StandardBorelSpace N2_3.StageCode := N2_3.standardBorelSpace_stageCode
    have hEqS : MeasurableSet {p : Stage × HField |
        N2_3.code (G (Curve.ofRaw (PathMeasurable.raw p.1))) = N2_3.code p.1} :=
      measurableSet_eq_fun (N2_3.measurable_code.comp (hGm.comp (PathMeasurable.measurable_path'.comp measurable_fst)))
        (N2_3.measurable_code.comp measurable_fst)
    have hXlaw := N4_5ZN.map_stageLaw hk.1 hrdy.1 hSC hXm hfg
    have hpm : AEMeasurable Stage.path (e.law.map X) := by
      rw [hXlaw]; exact PathMeasurable.aemeasurable_path hk.1 hw.1
    have hchord : (paired k w).map Prod.fst = e.law.map (Stage.path ∘ X) := by
      rw [N4_5ZT.paired_fst hk.1 hrdy.1]; unfold chordal
      rw [← hXlaw, AEMeasurable.map_map_of_aemeasurable hpm hXm.aemeasurable]
    have hGsample := ae_of_ae_map (hpm.comp_aemeasurable hXm.aemeasurable) (hchord ▸ hGker)
    have hsimple := n2_8 k w hk hrdy
    rw [← hXlaw] at hsimple
    have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B)
      ⟨hSC.1, hSC.2.1.1⟩
    have hG_omega : ∀ᵐ ω ∂e.law, G (X ω).path = X ω := by
      filter_upwards [hGsample, hfg, hSC.2.1.1.2.2.2.2, ae_of_ae_map hXm.aemeasurable hsimple, htr] with
        ω hGω hfgω hinit hsimp htrω
      obtain ⟨hp, hf, hg, hsG, hW0, htrG, _⟩ := hGω
      have hlife := (N4_5CapacityRead.life_eta_eq_of_path_eq hfgω.2 hg hsimp.1 hsG.1 hfgω.1.1 hf.1
        hinit.1 hW0 hp.symm).1
      have hpos : (0 : ℝ≥0∞) < (X ω).life := by
        by_contra h0; push_neg at h0
        exact hrdy.2 (hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (le_antisymm h0 bot_le))
      have hposG : (0 : ℝ≥0∞) < (G ((Stage.path ∘ X) ω)).life := by dsimp only [Function.comp_apply]; exact hlife ▸ hpos
      have hregX : N2_3.Regular w (X ω) := ⟨hfgω.1, hfgω.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
      have hregG : N2_3.Regular w (G (X ω).path) := by
        refine ⟨hf, hg, hW0, ?_, ?_⟩
        · intro i
          obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).1 i
          exact (heq ⟨le_rfl, le_rfl⟩).trans (IsLeftForceImage.apply_zero hv)
        · intro j
          obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).2 j
          exact (heq ⟨le_rfl, le_rfl⟩).trans (IsRightForceImage.apply_zero hv)
      exact (N4_5CapacityRead.stage_eq_of_path_eq hregX hregG hsimp hsG htrω.2 htrG hp.symm).symm
    have hcode_eq : ∀ᵐ p ∂e.law.map (fun ω => (X ω, h ω)),
        N2_3.code (G (Curve.ofRaw (PathMeasurable.raw p.1))) = N2_3.code p.1 := by
      refine (ae_map_iff (hXm.prodMk hSC.2.1.2.1).aemeasurable hEqS).2 ?_
      filter_upwards [hG_omega, hfg] with ω hω hfgω
      have hgood := PathMeasurable.good_of_generated hfgω.2
      rw [← PathMeasurable.path_eq_raw hgood, hω]
    have hdec_eq : ∀ᵐ p ∂e.law.map (fun ω => (X ω, h ω)),
        N2_3.decode (N2_3.code p.1) = p.1 := by
      have hd := N2_3.ae_decode_coupled hk.1 hw.1
      rw [← hlaw] at hd; exact hd
    have hgen_eq : ∀ᵐ p ∂e.law.map (fun ω => (X ω, h ω)), p.1 ∈ N4_6Gen.Gen := by
      refine (ae_map_iff (hXm.prodMk hSC.2.1.2.1).aemeasurable
        (N4_6Gen.measurableSet_gen.preimage measurable_fst)).2 ?_
      filter_upwards [hfg, hSC.2.1.1.2.2.2.2] with ω hfgω hinit
      exact N4_6Gen.mem_gen_of_regular ⟨hfgω.1, hfgω.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
    have hgen_G : ∀ᵐ p ∂e.law.map (fun ω => (X ω, h ω)),
        N2_3.decode (N2_3.code (G (Curve.ofRaw (PathMeasurable.raw p.1)))) =
          G (Curve.ofRaw (PathMeasurable.raw p.1)) := by
      have hS_good : MeasurableSet {p : Stage × HField |
          N2_3.Good (G (Curve.ofRaw (PathMeasurable.raw p.1)))} :=
        N2_3.measurableSet_good.preimage (hGm.comp (PathMeasurable.measurable_path'.comp measurable_fst))
      have hGG : ∀ᵐ p ∂e.law.map (fun ω => (X ω, h ω)),
          N2_3.Good (G (Curve.ofRaw (PathMeasurable.raw p.1))) := by
        refine (ae_map_iff (hXm.prodMk hSC.2.1.2.1).aemeasurable hS_good).2 ?_
        filter_upwards [hG_omega, hfg, hSC.2.1.1.2.2.2.2] with ω hω hfgω hinit
        have hgood := PathMeasurable.good_of_generated hfgω.2
        rw [← PathMeasurable.path_eq_raw hgood, hω]
        exact N2_3.good_of_regular ⟨hfgω.1, hfgω.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
      filter_upwards [hGG] with p hp
      exact N2_3.decode_code hp
    filter_upwards [hcode_eq, hdec_eq, hgen_G, hgen_eq] with p hcp hdp hgG hgp
    have hgood := PathMeasurable.good_of_generated (N4_6Gen.generated_of_mem hgp)
    rw [PathMeasurable.path_eq_raw hgood, ← hgG, hcp, hdp]
  -- Transfer via `map_sampleStage_field_eq_coupled` + `paired k w` disintegration!
  have hcomp_eq : (w.field k).map (fun h => ((sampleStage (k, w, h)).path, h)) = paired k w := by
    have h1 := map_sampleStage_field_eq_coupled hk hrdy
    have hpa : AEMeasurable (fun p : Stage × HField => (p.1.path, p.2)) (coupled k w) :=
      N4_5K.aem_pair hk.1 hrdy.1
    rw [← hpair_map, ← h1]; exact (AEMeasurable.map_map_of_aemeasurable (h1 ▸ hpa) (hSm.prodMk measurable_id).aemeasurable).symm
  constructor
  · intro A B hA hB
    -- Rewrite LHS and RHS as integrals over `(paired k w)` using `G c = a` a.e., then disintegrate `paired k w`!
    let E_c : Set Curve := {c | G c ∈ A ∧ (G c).life < ⊤}
    have hEc : MeasurableSet E_c :=
      (hGm hA).inter (measurableSet_lt ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm) measurable_const)
    -- `a.active k h t` is jointly measurable via `N62_4.activeCode` (`N62_4.measurable_activeCode` + `activeCode_eq`)!
    have hact_m : AEMeasurable (fun p : Curve × HField => (G p.1).active k p.2 (G p.1).life.toNNReal) (paired k w) := by
      have hgood_ae : ∀ᵐ c ∂(paired k w).map Prod.fst, Continuous (G c).W ∧ (G c).W 0 = 0 :=
        hGker.mono fun c hc => ⟨hc.2.1.1, hc.2.2.2.2.1⟩
      have hcode_m : Measurable fun p : Curve × HField =>
          N62_4.activeCode k (G p.1) p.2 (G p.1).life.toNNReal := by
        have h1 : Measurable fun p : Curve × HField => G p.1 := hGm.comp measurable_fst
        have h2 : Measurable fun p : Curve × HField => (G p.1).life.toNNReal :=
          ENNReal.measurable_toNNReal.comp (N2_3.measurable_drive_life.comp (N2_3.measurable_toDrive.comp h1))
        exact Measurable.comp (g := fun q : (Stage × ℝ≥0) × HField => N62_4.activeCode k q.1.1 q.2 q.1.2)
          (f := fun p : Curve × HField => ((G p.1, (G p.1).life.toNNReal), p.2))
          (N62_4.measurable_activeCode k) ((h1.prodMk h2).prodMk measurable_snd)
      refine ⟨fun p => N62_4.activeCode k (G p.1) p.2 (G p.1).life.toNNReal, hcode_m, ?_⟩
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hgood_ae] with p hp
      exact (N62_4.activeCode_eq hp.1 hp.2).symm
    -- Now use `Measure.disintegrate` on `paired k w`!
    have hdis := (paired k w).disintegrate (paired k w).condKernel
    have hcompProd_null : ∀ {S : Set (Curve × HField)}, NullMeasurableSet S (paired k w) →
        (paired k w) S = ∫⁻ c, (paired k w).condKernel c (Prod.mk c ⁻¹' S) ∂(paired k w).map Prod.fst ∧
        AEMeasurable (fun c => (paired k w).condKernel c (Prod.mk c ⁻¹' S)) ((paired k w).map Prod.fst) := by
      intro S hS
      obtain ⟨T, hTm, hST⟩ := hS
      have hST' : S =ᵐ[(paired k w).fst ⊗ₘ (paired k w).condKernel] T := by rwa [hdis]
      have hae_k : (fun c => (paired k w).condKernel c (Prod.mk c ⁻¹' T)) =ᵐ[(paired k w).map Prod.fst]
          fun c => (paired k w).condKernel c (Prod.mk c ⁻¹' S) := by
        filter_upwards [Measure.ae_ae_of_ae_compProd hST'] with c hc
        exact (measure_congr hc).symm
      refine ⟨?_, (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hTm).aemeasurable.congr hae_k⟩
      calc (paired k w) S = (paired k w) T := measure_congr hST
        _ = ((paired k w).fst ⊗ₘ (paired k w).condKernel) T := by rw [hdis]
        _ = ∫⁻ c, (paired k w).condKernel c (Prod.mk c ⁻¹' T) ∂(paired k w).fst := Measure.compProd_apply hTm
        _ = ∫⁻ c, (paired k w).condKernel c (Prod.mk c ⁻¹' S) ∂(paired k w).map Prod.fst := lintegral_congr_ae hae_k
    have hLHS : (w.field k) {h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life < ⊤ ∧
        (sampleStage (k, w, h)).active k h (sampleStage (k, w, h)).life.toNNReal ∈ B} =
        (paired k w) {p : Curve × HField | p.1 ∈ E_c ∧ (G p.1).active k p.2 (G p.1).life.toNNReal ∈ B} := by
      have hm_ev : AEMeasurable (fun h => ((sampleStage (k, w, h)).path, h)) (w.field k) := by
        have hpa : AEMeasurable (fun p : Stage × HField => (p.1.path, p.2)) (coupled k w) :=
          N4_5K.aem_pair hk.1 hrdy.1
        rw [← map_sampleStage_field_eq_coupled hk hrdy] at hpa
        exact hpa.comp_measurable (hSm.prodMk measurable_id)
      have hae_set : ({h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life < ⊤ ∧
          (sampleStage (k, w, h)).active k h (sampleStage (k, w, h)).life.toNNReal ∈ B} : Set HField) =ᵐ[w.field k]
          ({h | (sampleStage (k, w, h)).path ∈ E_c ∧
            (G (sampleStage (k, w, h)).path).active k h (G (sampleStage (k, w, h)).path).life.toNNReal ∈ B} : Set HField) := by
        have hG_f : ∀ᵐ h ∂w.field k, G (sampleStage (k, w, h)).path = sampleStage (k, w, h) := by
          have := hG_eq
          rw [← map_sampleStage_field_eq_coupled hk hrdy] at this
          exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable this
        filter_upwards [hG_f] with h hh
        exact propext (by simp only [E_c, mem_setOf_eq, hh, and_assoc])
      rw [measure_congr hae_set]
      have hset_m : NullMeasurableSet {p : Curve × HField | p.1 ∈ E_c ∧
          (G p.1).active k p.2 (G p.1).life.toNNReal ∈ B} (paired k w) :=
        (hEc.preimage measurable_fst).nullMeasurableSet.inter (hact_m.nullMeasurable hB)
      obtain ⟨T, hTm, hST⟩ := hset_m
      have heq_m : (paired k w) {p : Curve × HField | p.1 ∈ E_c ∧
          (G p.1).active k p.2 (G p.1).life.toNNReal ∈ B} = (paired k w) T := measure_congr hST
      rw [heq_m, ← hcomp_eq, Measure.map_apply_of_aemeasurable hm_ev hTm]
      have hst_p : ∀ᵐ p ∂paired k w,
          (p ∈ {p : Curve × HField | p.1 ∈ E_c ∧ (G p.1).active k p.2 (G p.1).life.toNNReal ∈ B}) = (p ∈ T) := hST
      rw [← hcomp_eq] at hst_p
      exact measure_congr (ae_of_ae_map hm_ev hst_p)
    have hS_null : NullMeasurableSet {p : Curve × HField | p.1 ∈ E_c ∧
        (G p.1).active k p.2 (G p.1).life.toNNReal ∈ B} (paired k w) :=
      (hEc.preimage measurable_fst).nullMeasurableSet.inter (hact_m.nullMeasurable hB)
    obtain ⟨hcp_eq, hcp_aem⟩ := hcompProd_null hS_null
    rw [hLHS, hcp_eq]
    -- Evaluate inner kernel integral using `hGker`!
    have hinner : (fun c : Curve => (paired k w).condKernel c
          (Prod.mk c ⁻¹' {p : Curve × HField | p.1 ∈ E_c ∧ (G p.1).active k p.2 (G p.1).life.toNNReal ∈ B})) =ᵐ[(paired k w).map Prod.fst]
        fun c : Curve => E_c.indicator (fun c => ((G c).reword w (G c).life.toNNReal).field k B) c := by
      have hreg_c : ∀ᵐ c ∂(paired k w).map Prod.fst,
          (G c).life < ⊤ → ((G c).reword w (G c).life.toNNReal).ordered := by
        have h1 := hreg.mono fun p hp hfin => (hp.2.2.2.2.2.2.2.2.1 hfin).1.1
        have h2 : ∀ᵐ p ∂coupled k w, (G p.1.path).life < ⊤ →
            ((G p.1.path).reword w (G p.1.path).life.toNNReal).ordered := by
          filter_upwards [h1, hG_eq] with p hp hgp; rwa [hgp]
        have hm_p : Measurable fun h : HField => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h))) :=
          PathMeasurable.measurable_path'.comp hSm
        have hgen_f : ∀ᵐ h ∂w.field k, (sampleStage (k, w, h)).generated := by
          have := hreg.mono fun p hp => hp.1
          rw [← map_sampleStage_field_eq_coupled hk hrdy] at this
          exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable this
        have heq_f : (paired k w).map Prod.fst = (w.field k).map (fun h => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h)))) := by
          rw [← hcomp_eq, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (by
            have hpa := N4_5K.aem_pair hk.1 hrdy.1
            rw [← map_sampleStage_field_eq_coupled hk hrdy] at hpa
            exact hpa.comp_measurable (hSm.prodMk measurable_id))]
          refine Measure.map_congr ?_
          filter_upwards [hgen_f] with h hh
          exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh)
        rw [heq_f]
        refine AeFactor.ae_map_of_ae hm_p ?_
        have h2_f : ∀ᵐ h ∂w.field k, (G (sampleStage (k, w, h)).path).life < ⊤ →
            ((G (sampleStage (k, w, h)).path).reword w (G (sampleStage (k, w, h)).path).life.toNNReal).ordered := by
          rw [← map_sampleStage_field_eq_coupled hk hrdy] at h2
          exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable h2
        filter_upwards [hgen_f, h2_f] with h hh h2h
        simpa only [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh)] using h2h
      filter_upwards [hGker, hreg_c] with c hc hordc
      by_cases hEc_mem : c ∈ E_c
      · rw [Set.indicator_of_mem hEc_mem]
        have hpre : Prod.mk c ⁻¹' {p : Curve × HField | p.1 ∈ E_c ∧
            (G p.1).active k p.2 (G p.1).life.toNNReal ∈ B} =
            (fun h => (G c).active k h (G c).life.toNNReal) ⁻¹' B := by
          ext h; simp [hEc_mem]
        rw [hpre, ← Measure.map_apply _ hB, hc.2.2.2.2.2.2.1 hEc_mem.2 (hordc hEc_mem.2)]
        -- Measurability of `fun h => (G c).active k h t` for fixed regular `c`
        have hW' : Continuous (G c).toDrive.realDriver := hc.2.1.1.comp continuous_real_toNNReal
        have h0' : (G c).toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hc.2.2.2.2.1
        exact N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (Ω := Unit)
          (fun _ => (G c).unzip (G c).life.toNNReal)
          (fun _ z => chi k * (QuantumZipper.logDerivFwd (G c).toDrive.realDriver (G c).life.toNNReal
            ((G c).unzip (G c).life.toNNReal z)).im)
          (fun _ => QuantumZipper.RS.differentiableOn_fwdMapInv hW' h0' (G c).life.toNNReal.coe_nonneg)
          (fun _ z hz y hy heq => by
            have h1 := congrArg (QuantumZipper.fwdMap (G c).toDrive.realDriver (G c).life.toNNReal) heq
            change QuantumZipper.fwdMap (G c).toDrive.realDriver (G c).life.toNNReal
                (QuantumZipper.fwdMapInv (G c).toDrive.realDriver (G c).life.toNNReal z) =
              QuantumZipper.fwdMap (G c).toDrive.realDriver (G c).life.toNNReal
                (QuantumZipper.fwdMapInv (G c).toDrive.realDriver (G c).life.toNNReal y) at h1
            rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW' h0' (G c).life.toNNReal.coe_nonneg hz,
              QuantumZipper.RS.fwdMap_fwdMapInv hW' h0' (G c).life.toNNReal.coe_nonneg hy] at h1)
          (fun _ z hz => QuantumZipper.RS.fwdMapInv_mem_H hW' h0' (G c).life.toNNReal.coe_nonneg hz)
          (fun _ _ => measurable_const)
          (fun _ => continuousOn_const.mul (N37_3.continuousOn_logTerm hW' h0' (G c).life.toNNReal.coe_nonneg))
          (fun _ _ => measurable_const) |>.comp (measurable_id.prodMk (measurable_const (a := ())))
      · rw [Set.indicator_of_notMem hEc_mem]
        have hpre : Prod.mk c ⁻¹' {p : Curve × HField | p.1 ∈ E_c ∧
            (G p.1).active k p.2 (G p.1).life.toNNReal ∈ B} = ∅ := by
          ext h; simp [hEc_mem]
        rw [hpre, measure_empty]
    have hpair_aem : AEMeasurable (fun h => ((sampleStage (k, w, h)).path, h)) (w.field k) := by
      have hpa : AEMeasurable (fun p : Stage × HField => (p.1.path, p.2)) (coupled k w) :=
        N4_5K.aem_pair hk.1 hrdy.1
      rw [← map_sampleStage_field_eq_coupled hk hrdy] at hpa
      exact hpa.comp_measurable (hSm.prodMk measurable_id)
    have hpath_aem : AEMeasurable (fun h => (sampleStage (k, w, h)).path) (w.field k) :=
      measurable_fst.comp_aemeasurable hpair_aem
    have hmarg_c : (w.field k).map (fun h => (sampleStage (k, w, h)).path) = (paired k w).map Prod.fst := by
      rw [← hcomp_eq, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair_aem]
      rfl
    have hRh_m : MeasurableSet {h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life < ⊤} :=
      (hSm hA).inter (measurableSet_lt
        ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hSm) measurable_const)
    rw [lintegral_congr_ae hinner, ← hmarg_c,
      lintegral_map' (hmarg_c ▸ hcp_aem.congr hinner) hpath_aem, ← lintegral_indicator hRh_m]
    have hG_f : ∀ᵐ h ∂w.field k, G (sampleStage (k, w, h)).path = sampleStage (k, w, h) := by
      have := hG_eq
      rw [← map_sampleStage_field_eq_coupled hk hrdy] at this
      exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable this
    refine lintegral_congr_ae ?_
    filter_upwards [hG_f] with h hh
    simp only [E_c, Set.indicator, Set.mem_setOf_eq, hh]
  · intro A B hA hB
    -- Exact same disintegration on the infinite-lifetime branch `{a.life = ⊤}`!
    let E_c : Set Curve := {c | G c ∈ A ∧ (G c).life = ⊤}
    have hEc : MeasurableSet E_c :=
      (hGm hA).inter (measurableSet_eq_fun ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm) measurable_const)
    -- `q := incident c s.opp.sign` has measurable chart/arg on full-ray curves via `N7_3Pocket.atRealMeas` / `N7_3Pocket.wallChartAt`!
    have hS_null : NullMeasurableSet {p : Curve × HField | p.1 ∈ E_c ∧
        (incident p.1 s.opp.sign).inPocket k p.2 ∈ B} (paired k w) := by
      have h1 : ∀ᵐ p ∂coupled k w, (G p.1.path).life = ⊤ →
          (incident p.1.path s.opp.sign).ofChord p.1.path ∧
          N9_8.ispec p.1.path s.opp.sign (incident p.1.path s.opp.sign) := by
        filter_upwards [hreg, hG_eq] with p hp hgp hinf
        rw [hgp] at hinf
        have h := hp.2.2.2.2.2.2.2.2.2.1 hinf
        have hfp := full_ray_pocket_ext h.2.1 h.1 hp.2.2.2.2.2.2.2.1
        exact ⟨hfp.2.1, hfp.1⟩
      have hfull_pair : ∀ᵐ p ∂paired k w, (G p.1).life = ⊤ →
          (incident p.1 s.opp.sign).ofChord p.1 ∧
          N9_8.ispec p.1 s.opp.sign (incident p.1 s.opp.sign) := by
        have hgen_f : ∀ᵐ h ∂w.field k, (sampleStage (k, w, h)).generated := by
          have := hreg.mono fun p hp => hp.1
          rw [← map_sampleStage_field_eq_coupled hk hrdy] at this
          exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable this
        have h1_f : ∀ᵐ h ∂w.field k, (G (sampleStage (k, w, h)).path).life = ⊤ →
            (incident (sampleStage (k, w, h)).path s.opp.sign).ofChord (sampleStage (k, w, h)).path ∧
            N9_8.ispec (sampleStage (k, w, h)).path s.opp.sign (incident (sampleStage (k, w, h)).path s.opp.sign) := by
          rw [← map_sampleStage_field_eq_coupled hk hrdy] at h1
          exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable h1
        have hcomp_m : Measurable fun h : HField => (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h))), h) :=
          (PathMeasurable.measurable_path'.comp hSm).prodMk measurable_id
        have hpair_eq : paired k w = (w.field k).map (fun h => (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h))), h)) := by
          rw [← hcomp_eq]
          refine Measure.map_congr ?_
          filter_upwards [hgen_f] with h hh
          exact Prod.ext (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh)) rfl
        rw [hpair_eq]
        refine AeFactor.ae_map_of_ae hcomp_m ?_
        filter_upwards [hgen_f, h1_f] with h hh h1h
        simpa only [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh)] using h1h
      have hEc_prod : MeasurableSet (E_c ×ˢ (Set.univ : Set HField)) := hEc.prod MeasurableSet.univ
      have hfull_res : ∀ᵐ p ∂(paired k w).restrict (E_c ×ˢ Set.univ),
          (incident p.1 s.opp.sign).ofChord p.1 ∧
          N9_8.ispec p.1 s.opp.sign (incident p.1 s.opp.sign) := by
        rw [ae_restrict_iff' hEc_prod]
        filter_upwards [hfull_pair] with p hp hpE
        exact hp hpE.1.2
      have hpock_m : AEMeasurable (fun p : Curve × HField =>
          (incident p.1 s.opp.sign).inPocket k p.2) ((paired k w).restrict (E_c ×ˢ Set.univ)) :=
        N7_3Base.aemeasurable_incident_inPocket hk s.opp ((paired k w).restrict (E_c ×ˢ Set.univ)) hfull_res
      obtain ⟨T, hTm, hST⟩ := hpock_m.nullMeasurable hB
      refine ⟨(E_c ×ˢ Set.univ) ∩ T, hEc_prod.inter hTm, ?_⟩
      have hST' : ∀ᵐ p ∂(paired k w).restrict (E_c ×ˢ Set.univ),
          ((incident p.1 s.opp.sign).inPocket k p.2 ∈ B) ↔ p ∈ T :=
        hST.mono fun _ h => Iff.of_eq h
      change ∀ᵐ p ∂paired k w,
          (p.1 ∈ E_c ∧ (incident p.1 s.opp.sign).inPocket k p.2 ∈ B) = (p ∈ (E_c ×ˢ Set.univ) ∩ T)
      simp_rw [eq_iff_iff]
      rw [ae_iff] at hST' ⊢
      have hsub : {p : Curve × HField | ¬ ((p.1 ∈ E_c ∧ (incident p.1 s.opp.sign).inPocket k p.2 ∈ B) ↔
          p ∈ (E_c ×ˢ Set.univ) ∩ T)} ⊆
          (E_c ×ˢ Set.univ) ∩ {p | ¬ (((incident p.1 s.opp.sign).inPocket k p.2 ∈ B) ↔ p ∈ T)} := by
        intro p hp
        by_cases hpE : p.1 ∈ E_c
        · refine ⟨⟨hpE, trivial⟩, fun h => hp ?_⟩
          simpa [hpE] using h
        · exfalso; exact hp (by simp [hpE])
      refine measure_mono_null hsub ?_
      have hres_zero : ((paired k w).restrict (E_c ×ˢ Set.univ))
          {p | ¬ (((incident p.1 s.opp.sign).inPocket k p.2 ∈ B) ↔ p ∈ T)} = 0 := ae_iff.1 hST'
      rwa [Measure.restrict_apply' hEc_prod, Set.inter_comm] at hres_zero
    have hdis := (paired k w).disintegrate (paired k w).condKernel
    have hcompProd_null : ∀ {S : Set (Curve × HField)}, NullMeasurableSet S (paired k w) →
        (paired k w) S = ∫⁻ c, (paired k w).condKernel c (Prod.mk c ⁻¹' S) ∂(paired k w).map Prod.fst ∧
        AEMeasurable (fun c => (paired k w).condKernel c (Prod.mk c ⁻¹' S)) ((paired k w).map Prod.fst) := by
      intro S hS
      obtain ⟨T, hTm, hST⟩ := hS
      have hST' : S =ᵐ[(paired k w).fst ⊗ₘ (paired k w).condKernel] T := by rwa [hdis]
      have hae_k : (fun c => (paired k w).condKernel c (Prod.mk c ⁻¹' T)) =ᵐ[(paired k w).map Prod.fst]
          fun c => (paired k w).condKernel c (Prod.mk c ⁻¹' S) := by
        filter_upwards [Measure.ae_ae_of_ae_compProd hST'] with c hc
        exact (measure_congr hc).symm
      refine ⟨?_, (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hTm).aemeasurable.congr hae_k⟩
      calc (paired k w) S = (paired k w) T := measure_congr hST
        _ = ((paired k w).fst ⊗ₘ (paired k w).condKernel) T := by rw [hdis]
        _ = ∫⁻ c, (paired k w).condKernel c (Prod.mk c ⁻¹' T) ∂(paired k w).fst := Measure.compProd_apply hTm
        _ = ∫⁻ c, (paired k w).condKernel c (Prod.mk c ⁻¹' S) ∂(paired k w).map Prod.fst := lintegral_congr_ae hae_k
    have hLHS : (w.field k) {h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life = ⊤ ∧
        (incident (sampleStage (k, w, h)).path s.opp.sign).inPocket k h ∈ B} =
        (paired k w) {p : Curve × HField | p.1 ∈ E_c ∧ (incident p.1 s.opp.sign).inPocket k p.2 ∈ B} := by
      have hm_ev : AEMeasurable (fun h => ((sampleStage (k, w, h)).path, h)) (w.field k) := by
        have hpa : AEMeasurable (fun p : Stage × HField => (p.1.path, p.2)) (coupled k w) :=
          N4_5K.aem_pair hk.1 hrdy.1
        rw [← map_sampleStage_field_eq_coupled hk hrdy] at hpa
        exact hpa.comp_measurable (hSm.prodMk measurable_id)
      have hae_set : ({h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life = ⊤ ∧
          (incident (sampleStage (k, w, h)).path s.opp.sign).inPocket k h ∈ B} : Set HField) =ᵐ[w.field k]
          ({h | (sampleStage (k, w, h)).path ∈ E_c ∧
            (incident (sampleStage (k, w, h)).path s.opp.sign).inPocket k h ∈ B} : Set HField) := by
        have hG_f : ∀ᵐ h ∂w.field k, G (sampleStage (k, w, h)).path = sampleStage (k, w, h) := by
          have := hG_eq
          rw [← map_sampleStage_field_eq_coupled hk hrdy] at this
          exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable this
        filter_upwards [hG_f] with h hh
        exact propext (by simp only [E_c, mem_setOf_eq, hh, and_assoc])
      rw [measure_congr hae_set]
      obtain ⟨T, hTm, hST⟩ := hS_null
      have heq_m : (paired k w) {p : Curve × HField | p.1 ∈ E_c ∧
          (incident p.1 s.opp.sign).inPocket k p.2 ∈ B} = (paired k w) T := measure_congr hST
      rw [heq_m, ← hcomp_eq, Measure.map_apply_of_aemeasurable hm_ev hTm]
      have hst_p : ∀ᵐ p ∂paired k w,
          (p ∈ {p : Curve × HField | p.1 ∈ E_c ∧ (incident p.1 s.opp.sign).inPocket k p.2 ∈ B}) = (p ∈ T) := hST
      rw [← hcomp_eq] at hst_p
      exact measure_congr (ae_of_ae_map hm_ev hst_p)
    obtain ⟨hcp_eq, hcp_aem⟩ := hcompProd_null hS_null
    rw [hLHS, hcp_eq]
    have hinner : (fun c : Curve => (paired k w).condKernel c
          (Prod.mk c ⁻¹' {p : Curve × HField | p.1 ∈ E_c ∧ (incident p.1 s.opp.sign).inPocket k p.2 ∈ B})) =ᵐ[(paired k w).map Prod.fst]
        fun c : Curve => E_c.indicator (fun c =>
          gffLaw hWin (Classical.epsilon (IsBoundedHarmonicExtension
            ((incident c s.opp.sign).pocketHeights w k) ((incident c s.opp.sign).changes w))) B) c := by
      have hreg_c : ∀ᵐ c ∂(paired k w).map Prod.fst,
          (G c).life = ⊤ → (incident c s.opp.sign).ofChord c ∧ (incident c s.opp.sign).exit = pole := by
        have h1 : ∀ᵐ p ∂coupled k w, p.1.life = ⊤ →
            (incident p.1.path s.opp.sign).ofChord p.1.path ∧ (incident p.1.path s.opp.sign).exit = pole :=
          hreg.mono fun p hp hinf => by
            have h := hp.2.2.2.2.2.2.2.2.2.1 hinf
            have hexit : (incident p.1.path s.opp.sign).exit = pole :=
              (full_ray_pocket_ext h.2.1 h.1 hp.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2
            exact ⟨h.2.2.1, hexit⟩
        have h2 : ∀ᵐ p ∂coupled k w, (G p.1.path).life = ⊤ →
            (incident p.1.path s.opp.sign).ofChord p.1.path ∧ (incident p.1.path s.opp.sign).exit = pole := by
          filter_upwards [h1, hG_eq] with p hp hgp; rwa [hgp]
        have hm_p : Measurable fun h : HField => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h))) :=
          PathMeasurable.measurable_path'.comp hSm
        have hgen_f : ∀ᵐ h ∂w.field k, (sampleStage (k, w, h)).generated := by
          have := hreg.mono fun p hp => hp.1
          rw [← map_sampleStage_field_eq_coupled hk hrdy] at this
          exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable this
        have heq_f : (paired k w).map Prod.fst = (w.field k).map (fun h => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h)))) := by
          rw [← hcomp_eq, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (by
            have hpa := N4_5K.aem_pair hk.1 hrdy.1
            rw [← map_sampleStage_field_eq_coupled hk hrdy] at hpa
            exact hpa.comp_measurable (hSm.prodMk measurable_id))]
          refine Measure.map_congr ?_
          filter_upwards [hgen_f] with h hh
          exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh)
        rw [heq_f]
        refine AeFactor.ae_map_of_ae hm_p ?_
        have h2_f : ∀ᵐ h ∂w.field k, (G (sampleStage (k, w, h)).path).life = ⊤ →
            (incident (sampleStage (k, w, h)).path s.opp.sign).ofChord (sampleStage (k, w, h)).path ∧
            (incident (sampleStage (k, w, h)).path s.opp.sign).exit = pole := by
          rw [← map_sampleStage_field_eq_coupled hk hrdy] at h2
          exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable h2
        filter_upwards [hgen_f, h2_f] with h hh h2h
        simpa only [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh)] using h2h
      filter_upwards [hGker, hreg_c] with c hc hqc
      by_cases hEc_mem : c ∈ E_c
      · rw [Set.indicator_of_mem hEc_mem]
        have hpre : Prod.mk c ⁻¹' {p : Curve × HField | p.1 ∈ E_c ∧
            (incident p.1 s.opp.sign).inPocket k p.2 ∈ B} =
            ((incident c s.opp.sign).inPocket k) ⁻¹' B := by ext h; simp [hEc_mem]
        obtain ⟨hqof, hqexit⟩ := hqc hEc_mem.2
        have hpm_in : Measurable ((incident c s.opp.sign).inPocket k) := by
          have hconf := N4_5J.pc_conformal hqof
          have hpf := N4_5J.pocket_facts hqof
          have e : (incident c s.opp.sign).inPocket k = Chart.chartTransport hconf 1 0 (-chi k) :=
            funext fun h => N4_5J.pullAdd_eq_pchart hconf hpf.2.2.1 hpf.2.2.2.2 (chi k) h
          rw [e]; exact Chart.measurable_chartTransport hconf 1 0 (-chi k)
        rw [hpre, ← Measure.map_apply hpm_in hB]
        exact congrArg (fun μ : Measure HField => μ B) (hc.2.2.2.2.2.2.2 hEc_mem.2 (incident c s.opp.sign) hqof hqexit)
      · rw [Set.indicator_of_notMem hEc_mem]
        have hpre : Prod.mk c ⁻¹' {p : Curve × HField | p.1 ∈ E_c ∧
            (incident p.1 s.opp.sign).inPocket k p.2 ∈ B} = ∅ := by ext h; simp [hEc_mem]
        rw [hpre, measure_empty]
    have hpair_aem : AEMeasurable (fun h => ((sampleStage (k, w, h)).path, h)) (w.field k) := by
      have hpa : AEMeasurable (fun p : Stage × HField => (p.1.path, p.2)) (coupled k w) :=
        N4_5K.aem_pair hk.1 hrdy.1
      rw [← map_sampleStage_field_eq_coupled hk hrdy] at hpa
      exact hpa.comp_measurable (hSm.prodMk measurable_id)
    have hpath_aem : AEMeasurable (fun h => (sampleStage (k, w, h)).path) (w.field k) :=
      measurable_fst.comp_aemeasurable hpair_aem
    have hmarg_c : (w.field k).map (fun h => (sampleStage (k, w, h)).path) = (paired k w).map Prod.fst := by
      rw [← hcomp_eq, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair_aem]
      rfl
    have hRh_m : MeasurableSet {h | sampleStage (k, w, h) ∈ A ∧ (sampleStage (k, w, h)).life = ⊤} :=
      (hSm hA).inter (measurableSet_eq_fun
        ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hSm) measurable_const)
    rw [lintegral_congr_ae hinner, ← hmarg_c,
      lintegral_map' (hmarg_c ▸ hcp_aem.congr hinner) hpath_aem, ← lintegral_indicator hRh_m]
    have hG_f : ∀ᵐ h ∂w.field k, G (sampleStage (k, w, h)).path = sampleStage (k, w, h) := by
      have := hG_eq
      rw [← map_sampleStage_field_eq_coupled hk hrdy] at this
      exact ae_of_ae_map (hSm.prodMk measurable_id).aemeasurable this
    refine lintegral_congr_ae ?_
    filter_upwards [hG_f] with h hh
    simp only [E_c, Set.indicator, Set.mem_setOf_eq, hh]

set_option maxHeartbeats 800000 in
/-- Borel measurable subset `GoodReg ⊆ Word × HField` of the regular active-stage event, having
full `w.field k`-measure for every `PassWordOK k s w`. -/
theorem exists_measurable_regular_set {k : ℝ} (hk : ordinary k) (s : Side) :
    ∃ GoodReg : Set (Word × HField), MeasurableSet GoodReg ∧
      GoodReg ⊆ {p : Word × HField | p.1.ready →
        let a := sampleStage (k, p.1, p.2)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧
        (a.life = ⊤ → a.path.finish = pole) ∧
        (∀ t : ℝ≥0, (t : ℝ≥0∞) = a.life →
          PassWordOK k s (a.reword p.1 t) ∧ sepSiteCount s (a.reword p.1 t) < sepSiteCount s p.1 ∧
          ¬ (a.reword p.1 t).ready ∧
          (∀ i : Fin p.1.left.length, a.toDrive.left p.1 i t =
            -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-p.1.xL i) t) ∧
          (∀ j : Fin p.1.right.length, a.toDrive.right p.1 j t =
            MartChar.RealFlow.rightImg a.toDrive.realDriver (p.1.xR j) t)) ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QH, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole) ∧
        a.toDrive.frozen p.1} ∧
      ∀ {w : Word}, PassWordOK k s w → ∀ᵐ h ∂w.field k, (w, h) ∈ GoodReg := by
  let aOf : Word × HField → Stage := fun p => sampleStage (k, p.1, p.2)
  have haOf_m : Measurable aOf :=
    sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hpathOf_m : Measurable fun p : Word × HField => Curve.ofRaw (PathMeasurable.raw (aOf p)) :=
    PathMeasurable.measurable_path'.comp haOf_m
  -- Compact intervals covering `s.opp.physicalRay`:
  let rayK : ℕ → Set Sph := fun n => realPt '' (Icc (s.opp.sign * (1 / ((n : ℝ) + 1))) (s.opp.sign * ((n : ℝ) + 1)) ∪
    Icc (s.opp.sign * ((n : ℝ) + 1)) (s.opp.sign * (1 / ((n : ℝ) + 1))))
  have hrayK_comp : ∀ n, IsCompact (rayK n) := fun n =>
    (isCompact_Icc.union isCompact_Icc).image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hrayK_union : (⋃ n : ℕ, rayK n) = s.opp.physicalRay := by
    ext z
    simp only [mem_iUnion, rayK, mem_image, mem_union, mem_Icc, Side.physicalRay]
    constructor
    · rintro ⟨n, x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      cases s
      · simp only [Side.opp, Side.ray, Side.sign, one_mul] at hx ⊢
        have : 0 < x := by rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        exact this
      · simp only [Side.opp, Side.ray, Side.sign, neg_one_mul] at hx ⊢
        have : x < 0 := by rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        exact neg_pos.2 this
    · rintro ⟨x, hx, rfl⟩
      have hxpos : 0 < s.opp.sign * x := hx
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hxpos
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (s.opp.sign * x)
      refine ⟨max n₁ n₂, x, ?_, rfl⟩
      have h1 : 1 / ((max n₁ n₂ : ℕ) + (1 : ℝ)) ≤ s.opp.sign * x :=
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)).trans hn₁.le
      have h2 : s.opp.sign * x ≤ (max n₁ n₂ : ℕ) + (1 : ℝ) :=
        hn₂.le.trans (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_add_right _ 1))
      cases s
      · left; simp only [Side.opp, Side.sign, one_mul] at h1 h2 ⊢; exact ⟨h1, h2⟩
      · right; simp only [Side.opp, Side.sign, neg_one_mul] at h1 h2 ⊢; constructor <;> linarith
  -- Regularized reword at `life.toNNReal`:
  let rwOf : Word × HField → Word := fun p => N42_1WordReads.rewordC (aOf p) p.1 (aOf p).life.toNNReal
  have hrwOf_m : Measurable rwOf :=
    N42_1WordReads.measurable_rewordC.comp
      ((haOf_m.prodMk (ENNReal.measurable_toNNReal.comp
        ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp haOf_m))).prodMk measurable_fst)
  -- Define Borel `GoodReg` directly!
  let GoodReg : Set (Word × HField) :=
    {p | p.1.ready →
      aOf p ∈ N4_6Gen.Gen ∧
      0 < (aOf p).life ∧
      (aOf p).toDrive.frozen p.1 ∧
      (Curve.ofRaw (PathMeasurable.raw (aOf p))).Simple ∧
      (∀ n : ℕ, Disjoint (Curve.ofRaw (PathMeasurable.raw (aOf p))).trace (rayK n)) ∧
      ((aOf p).life = ⊤ → (Curve.ofRaw (PathMeasurable.raw (aOf p))).finish = pole) ∧
      ((aOf p).life < ⊤ → PassWordOK k s (rwOf p) ∧ sepSiteCount s (rwOf p) < sepSiteCount s p.1 ∧ ¬ (rwOf p).ready) ∧
      (∀ s' : Side, ∀ i q : ℕ, i < (p.1.atSide s').length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
        (aOf p).V s' i (N4_6.tq q) = N62_4.forceReadCode s' ((p.1.atSide s').getD i (0, 0)).1 (aOf p) (N4_6.tq q))}
  have hGoodReg_m : MeasurableSet GoodReg := by
    have hrdy_m : MeasurableSet {p : Word × HField | p.1.ready} :=
      (N7_3Base.measurableSet_word_ready).preimage measurable_fst
    have hgen_m : MeasurableSet {p : Word × HField | aOf p ∈ N4_6Gen.Gen} :=
      N4_6Gen.measurableSet_gen.preimage haOf_m
    have hpos_m : MeasurableSet {p : Word × HField | 0 < (aOf p).life} :=
      measurableSet_lt measurable_const ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp haOf_m)
    have hfr_m : MeasurableSet {p : Word × HField | (aOf p).toDrive.frozen p.1} := by
      -- `d.frozen w` depends on `w` ONLY via `(w.left.length, w.right.length)`!
      let w0 : ℕ → ℕ → Word := fun nL nR => ⟨List.replicate nL (0, 0), List.replicate nR (0, 0)⟩
      have heq : {p : Word × HField | (aOf p).toDrive.frozen p.1} =
          ⋃ nL : ℕ, ⋃ nR : ℕ, ({p : Word × HField | (aOf p).toDrive.frozen (w0 nL nR)} ∩
            {p : Word × HField | (p.1.left.length, p.1.right.length) = (nL, nR)}) := by
        ext p; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, Prod.mk.injEq]
        constructor
        · intro hf
          refine ⟨p.1.left.length, p.1.right.length, ?_, rfl, rfl⟩
          refine ⟨hf.1, hf.2.1, fun s' i hi => hf.2.2.1 s' i ?_, hf.2.2.2⟩
          cases s' <;> simpa [w0, Word.atSide, Side.select] using hi
        · rintro ⟨nL, nR, hf, hL, hR⟩
          refine ⟨hf.1, hf.2.1, fun s' i hi => hf.2.2.1 s' i ?_, hf.2.2.2⟩
          cases s' <;> simpa [w0, Word.atSide, Side.select, hL, hR] using hi
      rw [heq]
      refine MeasurableSet.iUnion fun nL => MeasurableSet.iUnion fun nR =>
        ((N4_5FrozenObserve.measurableSet_frozen (w0 nL nR)).preimage (N2_3.measurable_toDrive.comp haOf_m)).inter
          ((measurableSet_singleton (nL, nR)).preimage (N42_1WordReads.measurable_lengths.comp measurable_fst))
    have hsimp_m : MeasurableSet {p : Word × HField | (Curve.ofRaw (PathMeasurable.raw (aOf p))).Simple} :=
      N4_5I.measurableSet_simple.preimage hpathOf_m
    have hdisj_m : MeasurableSet {p : Word × HField | ∀ n : ℕ, Disjoint (Curve.ofRaw (PathMeasurable.raw (aOf p))).trace (rayK n)} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun n => (N4_1.measurableSet_disjoint_trace (hrayK_comp n)).preimage hpathOf_m
    have hinf_m : MeasurableSet {p : Word × HField | (aOf p).life = ⊤ → (Curve.ofRaw (PathMeasurable.raw (aOf p))).finish = pole} := by
      have : {p : Word × HField | (aOf p).life = ⊤ → (Curve.ofRaw (PathMeasurable.raw (aOf p))).finish = pole} =
          {p | (aOf p).life = ⊤}ᶜ ∪ {p | (Curve.ofRaw (PathMeasurable.raw (aOf p))).finish = pole} := by
        ext p; simp [imp_iff_not_or]
      rw [this]
      exact (measurableSet_eq_fun ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp haOf_m) measurable_const).compl.union
        (N15_3.measurableSet_finish_pole.preimage hpathOf_m)
    have hfin_m : MeasurableSet {p : Word × HField | (aOf p).life < ⊤ → PassWordOK k s (rwOf p) ∧ sepSiteCount s (rwOf p) < sepSiteCount s p.1 ∧ ¬ (rwOf p).ready} := by
      have : {p : Word × HField | (aOf p).life < ⊤ → PassWordOK k s (rwOf p) ∧ sepSiteCount s (rwOf p) < sepSiteCount s p.1 ∧ ¬ (rwOf p).ready} =
          {p | (aOf p).life < ⊤}ᶜ ∪ ((rwOf ⁻¹' {w | PassWordOK k s w} ∩
            {p | sepSiteCount s (rwOf p) < sepSiteCount s p.1}) ∩
            (rwOf ⁻¹' {w | w.ready})ᶜ) := by
        ext p; simp [imp_iff_not_or, and_assoc]
      rw [this]
      exact (measurableSet_lt ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp haOf_m) measurable_const).compl.union
        ((((N7_3Base.measurableSet_passWordOK k s).preimage hrwOf_m).inter
          (measurableSet_lt ((N7_3Base.measurable_sepSiteCount s).comp hrwOf_m) ((N7_3Base.measurable_sepSiteCount s).comp measurable_fst))).inter
          (N7_3Base.measurableSet_word_ready.preimage hrwOf_m).compl)
    have hfrc_m : MeasurableSet {p : Word × HField |
        ∀ s' : Side, ∀ i q : ℕ, i < (p.1.atSide s').length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
          (aOf p).V s' i (N4_6.tq q) = N62_4.forceReadCode s' ((p.1.atSide s').getD i (0, 0)).1 (aOf p) (N4_6.tq q)} :=
      measurableSet_forceReadCode_agree Prod.fst measurable_fst aOf haOf_m
    have : GoodReg = {p : Word × HField | p.1.ready}ᶜ ∪
        ({p | aOf p ∈ N4_6Gen.Gen} ∩ {p | 0 < (aOf p).life} ∩ {p | (aOf p).toDrive.frozen p.1} ∩
         {p | (Curve.ofRaw (PathMeasurable.raw (aOf p))).Simple} ∩
         {p | ∀ n : ℕ, Disjoint (Curve.ofRaw (PathMeasurable.raw (aOf p))).trace (rayK n)} ∩
         {p | (aOf p).life = ⊤ → (Curve.ofRaw (PathMeasurable.raw (aOf p))).finish = pole} ∩
         {p | (aOf p).life < ⊤ → PassWordOK k s (rwOf p) ∧ sepSiteCount s (rwOf p) < sepSiteCount s p.1 ∧ ¬ (rwOf p).ready} ∩
         {p | ∀ s' : Side, ∀ i q : ℕ, i < (p.1.atSide s').length → (N4_6.tq q : ℝ≥0∞) < (aOf p).life →
           (aOf p).V s' i (N4_6.tq q) = N62_4.forceReadCode s' ((p.1.atSide s').getD i (0, 0)).1 (aOf p) (N4_6.tq q)}) := by
      ext p; simp only [GoodReg, mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
    rw [this]
    exact hrdy_m.compl.union (((((((hgen_m.inter hpos_m).inter hfr_m).inter hsimp_m).inter hdisj_m).inter hinf_m).inter hfin_m).inter hfrc_m)
  refine ⟨GoodReg, hGoodReg_m, fun p hp hrdy => ?_, fun {w} hw => ?_⟩
  · obtain ⟨hgen_mem, hlife_pos, hfr, hsimp, hdisj, hinf, hfin, hfrc⟩ := hp hrdy
    have hgen := N4_6Gen.generated_of_mem hgen_mem
    have hpath := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)
    have hdisj_ray : Disjoint (aOf p).path.trace s.opp.physicalRay := by
      rw [hpath, ← hrayK_union, Set.disjoint_iUnion_right]; exact hdisj
    refine ⟨hgen, hfr.1, hgen_mem.1.2.1, hpath.symm ▸ hsimp, hdisj_ray,
      fun htop => hpath.symm ▸ hinf htop, fun t ht => ?_, fun hne => ?_, hfr⟩
    · have hlt : (aOf p).life < ⊤ := lt_top_iff_ne_top.2 (ht ▸ ENNReal.coe_ne_top)
      have hteq : t = (aOf p).life.toNNReal := by rw [← ht, ENNReal.toNNReal_coe]
      have ht_pos : 0 < t := ENNReal.coe_pos.1 (ht.symm ▸ hlife_pos)
      have hclosed_force : ∀ (s' : Side) (i : ℕ) (hi : i < (p.1.atSide s').length),
          (aOf p).V s' i t = N62_4.forceRead s' ((p.1.atSide s').getD i (0, 0)).1 (aOf p) t := fun s' i hi => by
        have hcl : IsClosed {r : ℝ≥0 | (aOf p).V s' i r = N62_4.forceRead s' ((p.1.atSide s').getD i (0, 0)).1 (aOf p) r} :=
          isClosed_eq (hfr.2.1 s' i) (N62_4.forceRead_continuous hgen_mem s' _)
        have hmem_cl : t ∈ closure {r : ℝ≥0 | (aOf p).V s' i r = N62_4.forceRead s' ((p.1.atSide s').getD i (0, 0)).1 (aOf p) r} := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          let lo : ℝ≥0 := ⟨max 0 ((t : ℝ) - ε / 2), le_max_left _ _⟩
          have hlo_lt : lo < t := by
            rw [← NNReal.coe_lt_coe]; show max 0 ((t : ℝ) - ε / 2) < t
            exact max_lt (NNReal.coe_pos.2 ht_pos) (by linarith)
          obtain ⟨q, hq⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo ⟨(lo + t) / 2, by
            constructor <;> [exact left_lt_add_div_two.2 hlo_lt; exact add_div_two_lt_right.2 hlo_lt]⟩
          refine ⟨N4_6.tq q, ?_, ?_⟩
          · have hq_lt : (N4_6.tq q : ℝ≥0∞) < (aOf p).life := ht ▸ ENNReal.coe_lt_coe.2 hq.2
            exact (hfrc s' i q hi hq_lt).trans (N62_4.forceReadCode_eq hgen_mem s' _ _)
          · change |(t : ℝ) - (TopologicalSpace.denseSeq ℝ≥0 q : ℝ)| < ε
            rw [abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hq.2))]
            have h1 : (t : ℝ) - ε / 2 ≤ (lo : ℝ) := le_max_right _ _
            have h2 : (lo : ℝ) < (TopologicalSpace.denseSeq ℝ≥0 q : ℝ) := NNReal.coe_lt_coe.2 hq.1
            linarith
        rw [hcl.closure_eq] at hmem_cl; exact hmem_cl
      refine ⟨?_, ?_, ?_, fun i => ?_, fun j => ?_⟩
      · rw [hteq, ← N42_1WordReads.rewordC_eq hfr]; exact (hfin hlt).1
      · rw [hteq, ← N42_1WordReads.rewordC_eq hfr]; exact (hfin hlt).2.1
      · rw [hteq, ← N42_1WordReads.rewordC_eq hfr]; exact (hfin hlt).2.2
      · have h1 := hclosed_force .left i.1 i.2
        simpa [Drive.left, Word.xL, Word.atSide, Side.select, N62_4.forceRead, N4_1.recordLeft,
          Drive.realDriver, Ito.rpath, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using h1
      · have h1 := hclosed_force .right j.1 j.2
        simp only [Word.atSide, Side.select, reduceCtorEq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem j.2, Option.getD_some, N62_4.forceRead, N4_1.recordRight] at h1
        exact h1
    · have hpos : 0 < (aOf p).life.toNNReal := ENNReal.toNNReal_pos hlife_pos.ne' hne
      have hz := N42_1ClosedChart.zipChart_closed hgen hfr.1 hgen_mem.1.2.1 hpos (ENNReal.coe_toNNReal hne).le
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1⟩
  · by_cases hrdy : w.ready
    · have hreg := ae_stage_regular_of_passWordOK hk hw hrdy
      rw [← map_sampleStage_field_eq_coupled hk hrdy] at hreg
      have hreg' := ae_of_ae_map ((sampler_sampleStage.1.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable hreg
      have hae_frc : ∀ᵐ h ∂w.field k, ∀ s' : Side, ∀ i q : ℕ, i < (w.atSide s').length →
          (N4_6.tq q : ℝ≥0∞) < (aOf (w, h)).life →
          (aOf (w, h)).V s' i (N4_6.tq q) = N62_4.forceReadCode s' ((w.atSide s').getD i (0, 0)).1 (aOf (w, h)) (N4_6.tq q) := by
        obtain ⟨e, X, hX, ⟨_, ⟨F, B, hC⟩, hfg⟩, hm, hmap⟩ := N4_1.coupled_spec hk.1 hw.1
        have hS : MeasurableSet {z : Stage × HField |
            ∀ s' : Side, ∀ i q : ℕ, i < (w.atSide s').length → (N4_6.tq q : ℝ≥0∞) < z.1.life →
              z.1.V s' i (N4_6.tq q) = N62_4.forceReadCode s' ((w.atSide s').getD i (0, 0)).1 z.1 (N4_6.tq q)} :=
          measurableSet_forceReadCode_agree (fun _ => w) measurable_const Prod.fst measurable_fst
        have hcoup : ∀ᵐ z ∂coupled k w, ∀ s' : Side, ∀ i q : ℕ, i < (w.atSide s').length →
            (N4_6.tq q : ℝ≥0∞) < z.1.life →
            z.1.V s' i (N4_6.tq q) = N62_4.forceReadCode s' ((w.atSide s').getD i (0, 0)).1 z.1 (N4_6.tq q) := by
          rw [← hmap, ae_map_iff hm hS]
          filter_upwards [hfg, hC.2.1.1.2.2.2.2] with ω hf hp s' i q hi hq
          have hreg_ω : N2_3.Regular w (X ω) := ⟨hf.1, hf.2, hp.1, hp.2.1, hp.2.2.1⟩
          have hread := N62_4.force_record_reads hp hq
          rw [N62_4.forceReadCode_eq (N4_6Gen.mem_gen_of_regular hreg_ω)]
          cases s'
          · have hi' : i < w.left.length := hi
            simp only [Word.atSide, Side.select, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem hi', Option.getD_some]
            change (X ω).V Side.left i (N4_6.tq q) = N4_1.recordLeft w.left[i].1 (X ω).W (N4_6.tq q)
            exact hread.1 ⟨i, hi'⟩
          · have hi' : i < w.right.length := hi
            simp only [Word.atSide, Side.select, reduceCtorEq, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem hi', Option.getD_some]
            change (X ω).V Side.right i (N4_6.tq q) = N4_1.recordRight w.right[i].1 (X ω).W (N4_6.tq q)
            exact hread.2 ⟨i, hi'⟩
        rw [← map_sampleStage_field_eq_coupled hk hrdy] at hcoup
        exact ae_of_ae_map ((sampler_sampleStage.1.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable hcoup
      filter_upwards [hreg', hae_frc] with h ⟨hgen, hfr, hsimp, hW0, hVL0, hVR0, htr, hdisj, hfin, hinf, hinj_le⟩ hfrc _
      have hgood := PathMeasurable.good_of_generated hgen
      have hpath := PathMeasurable.path_eq_raw hgood
      have hlife_pos : 0 < (aOf (w, h)).life := by
        by_contra h0; simp only [not_lt, le_zero_iff] at h0
        have hlt_top : (aOf (w, h)).life < ⊤ := h0.symm ▸ ENNReal.zero_lt_top
        have h0' := hfin hlt_top
        have hto0 : (sampleStage (k, w, h)).life.toNNReal = 0 := by
          have : (sampleStage (k, w, h)).life = 0 := h0
          rw [this]; rfl
        have hrz : (sampleStage (k, w, h)).reword w 0 = w :=
          N42_1Origin.reword_zero ⟨hfr, hgen, hW0, hVL0, hVR0⟩
        dsimp only [aOf, Function.comp_apply, id_eq] at h0' ⊢
        rw [hto0, hrz] at h0'
        exact lt_irrefl _ h0'.2.1
      refine ⟨N4_6Gen.mem_gen_of_regular ⟨hfr, hgen, hW0, hVL0, hVR0⟩, hlife_pos, hfr, ?_, ?_, ?_, ?_, hfrc⟩
      · by_cases htop : (aOf (w, h)).life = ⊤
        · exact hpath ▸ (hinf htop).2.1
        · -- Finite lifetime `SimpleStage` path is simple: injective on `[0, a.life)` by `hsimp.1`,
          -- and `a.endPoint = pt (a.η a.life.toNNReal)` is a `NewRecord` at the threshold swallowing time `a.life.toNNReal`
          -- (so distinct from `pt (a.η r)` for every `r < a.life`!)
          have hlt_top : (aOf (w, h)).life < ⊤ := lt_top_iff_ne_top.2 htop
          set a := aOf (w, h)
          have hfin_pos : 0 < a.life.toNNReal := by
            by_contra h0; simp only [not_lt, le_zero_iff] at h0
            have : a.life = 0 := by rw [← ENNReal.coe_toNNReal htop, h0]; rfl
            -- `a.life > 0` since `w.ready`!
            have h0' := hfin hlt_top
            exact absurd (show sepSiteCount s (a.reword w a.life.toNNReal) = sepSiteCount s w by
              rw [h0]; exact congrArg (sepSiteCount s) (N42_1Origin.reword_zero ⟨hfr, hgen, hW0, hVL0, hVR0⟩)) h0'.2.1.ne
          -- Parameterize `[0, a.life.toNNReal]` linearly on `[0, 1]` via `q(u) = pt (a.η (u * a.life.toNNReal))`,
          -- which has the exact same `Curve.ofRaw` as `a.path` (`N42_1StageCurve` / order-preserving reparam) and is injective!
          let q : RawCurve := ⟨fun u : unitInterval => pt (a.η ((u : ℝ) * a.life.toNNReal).toNNReal),
            OnePoint.continuous_coe.comp ((N2_5.continuous_eta_of_generated hgen).comp
              (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)))⟩
          have hq_eq : Curve.ofRaw q = a.path := by
            rw [show a.path = Curve.ofRaw (PathMeasurable.raw a) from hpath]
            -- Order-preserving monotone surjection `ψ(v) = min 1 ((v / (1 - v)) / a.life.toNNReal)` satisfies `q (ψ v) = raw a v`!
            have hL := hfin_pos
            let ψ : unitInterval → unitInterval := fun v =>
              Set.projIcc 0 1 zero_le_one (if (v : ℝ) < 1 then ((v : ℝ) / (1 - (v : ℝ))) / (a.life.toNNReal : ℝ) else 1)
            have hψ_eq : ∀ v : unitInterval, q (ψ v) = PathMeasurable.raw a v := fun v => by
              have hgood_a : a ∈ PathMeasurable.good := hgood
              rw [PathMeasurable.raw_apply, if_pos hgood_a]
              by_cases hv1 : (v : ℝ) = 1
              · have hv_eq : v = 1 := Subtype.ext hv1
                rw [hv_eq, show ((1 : unitInterval) : ℝ) = 1 from rfl, N6_2.fromTime_one]
                have hψ1_val : ψ 1 = 1 := by simp only [ψ, show ¬ ((1 : unitInterval) : ℝ) < 1 by norm_num, ↓reduceIte, Set.projIcc_of_right_le zero_le_one le_rfl]; rfl
                rw [hψ1_val]; simp only [q, ContinuousMap.coe_mk, Stage.endPoint, htop, ↓reduceIte]
                change pt (a.η ((1 : ℝ) * (a.life.toNNReal : ℝ)).toNNReal) = pt (a.η a.life.toNNReal)
                rw [one_mul, Real.toNNReal_coe]
              · have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 hv1
                unfold Stage.fromTime
                rw [if_pos hvlt]
                have hnonneg : 0 ≤ ((v : ℝ) / (1 - (v : ℝ))) / (a.life.toNNReal : ℝ) :=
                  div_nonneg (div_nonneg v.2.1 (sub_pos.2 hvlt).le) a.life.toNNReal.coe_nonneg
                by_cases hlt : ((((v : ℝ) / (1 - (v : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life
                · have hle1 : ((v : ℝ) / (1 - (v : ℝ))) / (a.life.toNNReal : ℝ) ≤ 1 := by
                    rw [div_le_one (NNReal.coe_pos.2 hL)]
                    have h1 := NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 (by rwa [← ENNReal.coe_toNNReal htop] at hlt)).le
                    rwa [Real.coe_toNNReal _ (div_nonneg v.2.1 (sub_pos.2 hvlt).le)] at h1
                  simp only [q, ψ, ContinuousMap.coe_mk, hvlt, ↓reduceIte, Set.projIcc_of_mem zero_le_one ⟨hnonneg, hle1⟩]
                  change pt (a.η ((((v : ℝ) / (1 - (v : ℝ))) / (a.life.toNNReal : ℝ)) * (a.life.toNNReal : ℝ)).toNNReal) = _
                  rw [div_mul_cancel₀ _ (NNReal.coe_ne_zero.2 hL.ne')]
                · have hge1 : 1 ≤ ((v : ℝ) / (1 - (v : ℝ))) / (a.life.toNNReal : ℝ) := by
                    rw [le_div_iff₀ (NNReal.coe_pos.2 hL), one_mul]
                    have h1 : (a.life.toNNReal : ℝ≥0) ≤ ((v : ℝ) / (1 - (v : ℝ))).toNNReal :=
                      ENNReal.coe_le_coe.1 (by rw [ENNReal.coe_toNNReal htop]; exact not_lt.1 hlt)
                    have h2 := NNReal.coe_le_coe.2 h1
                    rwa [Real.coe_toNNReal _ (div_nonneg v.2.1 (sub_pos.2 hvlt).le)] at h2
                  simp only [q, ψ, ContinuousMap.coe_mk, hvlt, ↓reduceIte, Set.projIcc_of_right_le zero_le_one hge1]
                  change pt (a.η (1 * (a.life.toNNReal : ℝ)).toNNReal) = pt (a.η ((v : ℝ) / (1 - (v : ℝ))).toNNReal)
                  rw [one_mul, Real.toNNReal_coe]
                  exact congrArg pt (hgen.2.2.1 _ (not_lt.1 hlt)).symm
            -- `Curve.ofRaw q = Curve.ofRaw (raw a)` since `ψ` is monotone continuous surjective `I → I`!
            have hψ_cont : Continuous ψ := by
              -- Continuous on `[0, 1)` and equals `1` on `[a.life.toNNReal / (1 + a.life.toNNReal), 1]`!
              let c₀ : ℝ := (a.life.toNNReal : ℝ) / (1 + (a.life.toNNReal : ℝ))
              have hc₀ : c₀ < 1 := (div_lt_one (by positivity)).2 (by linarith)
              refine continuous_iff_continuousAt.2 fun v => ?_
              by_cases hv : (v : ℝ) < 1
              · have hev : ψ =ᶠ[𝓝 v] fun u : unitInterval =>
                    Set.projIcc 0 1 zero_le_one (((u : ℝ) / (1 - (u : ℝ))) / (a.life.toNNReal : ℝ)) := by
                  filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hv] with u hu
                  have hu' : (u : ℝ) < 1 := hu
                  exact Subtype.ext (by simp only [ψ, hu', ↓reduceIte])
                refine ContinuousAt.congr ?_ hev.symm
                exact continuous_projIcc.continuousAt.comp
                  (((continuous_subtype_val.continuousAt.div
                    (continuousAt_const.sub continuous_subtype_val.continuousAt) (sub_ne_zero.2 hv.ne')).div_const _))
              · have hv1 : (v : ℝ) = 1 := le_antisymm v.2.2 (not_lt.1 hv)
                have hev : ψ =ᶠ[𝓝 v] fun _ => (1 : unitInterval) := by
                  filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds (hv1.symm ▸ hc₀)] with u hu
                  have hu' : c₀ < (u : ℝ) := hu
                  by_cases hu1 : (u : ℝ) < 1
                  · have hge1 : 1 ≤ ((u : ℝ) / (1 - (u : ℝ))) / (a.life.toNNReal : ℝ) := by
                      rw [le_div_iff₀ (NNReal.coe_pos.2 hL), one_mul, le_div_iff₀ (sub_pos.2 hu1)]
                      have : (a.life.toNNReal : ℝ) < (u : ℝ) * (1 + (a.life.toNNReal : ℝ)) := by
                        rwa [div_lt_iff₀ (by positivity)] at hu'
                      nlinarith
                    exact by simp only [ψ, hu1, ↓reduceIte, Set.projIcc_of_right_le zero_le_one hge1]; rfl
                  · exact by simp only [ψ, hu1, ↓reduceIte, Set.projIcc_of_right_le zero_le_one le_rfl]; rfl
                exact continuousAt_const.congr hev.symm
            have hψ_mono : Monotone ψ := fun u v huv => by
              by_cases hv1 : (v : ℝ) < 1
              · have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt huv hv1
                refine monotone_projIcc zero_le_one ?_
                simp only [hu1, hv1, ↓reduceIte]
                refine div_le_div_of_nonneg_right ?_ a.life.toNNReal.coe_nonneg
                rw [div_le_div_iff₀ (sub_pos.2 hu1) (sub_pos.2 hv1)]; nlinarith [show (u : ℝ) ≤ v from huv]
              · have hψv : ψ v = 1 := by simp only [ψ, hv1, ↓reduceIte, Set.projIcc_of_right_le zero_le_one le_rfl]; rfl
                rw [hψv]; exact (ψ u).2.2
            have hψ0 : ψ 0 = 0 := Subtype.ext (by simp [ψ])
            have hψ1 : ψ 1 = 1 := Subtype.ext (by simp [ψ])
            have hraw_eq : PathMeasurable.raw a = q.comp ⟨ψ, hψ_cont⟩ := ContinuousMap.ext fun v => (hψ_eq v).symm
            rw [hraw_eq]
            have hψ_val_cont : ContinuousOn (fun x : ℝ => (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ)) unitInterval :=
              (continuous_subtype_val.comp (hψ_cont.comp continuous_projIcc)).continuousOn
            have hq_val_cont : ContinuousOn (fun x : ℝ => q (Set.projIcc 0 1 zero_le_one x)) unitInterval :=
              (q.continuous.comp continuous_projIcc).continuousOn
            have hcomp := N5_2.ofFun_comp hq_val_cont
              (fun x hx => (ψ (Set.projIcc 0 1 zero_le_one x)).2)
              hψ_val_cont
              (fun x hx y hy hxy => hψ_mono (monotone_projIcc zero_le_one hxy))
              (by simp [Set.projIcc_of_mem zero_le_one unitInterval.zero_mem, hψ0])
              (by simp [Set.projIcc_of_mem zero_le_one unitInterval.one_mem, hψ1])
            rw [show Curve.ofRaw q = Curve.ofFun (fun x : ℝ => q (Set.projIcc 0 1 zero_le_one x)) from
                (N1_2.ofFun_eq_ofRaw (fun u : unitInterval => (congrArg q (Set.projIcc_of_mem zero_le_one u.2)).symm)).symm,
              show Curve.ofRaw (q.comp ⟨ψ, hψ_cont⟩) =
                Curve.ofFun ((fun x : ℝ => q (Set.projIcc 0 1 zero_le_one x)) ∘ fun x : ℝ => (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ)) from
                (N1_2.ofFun_eq_ofRaw (fun u => by
                  simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
                    Set.projIcc_of_mem zero_le_one u.2, Set.projIcc_of_mem zero_le_one (ψ u).2])).symm]
            exact hcomp.symm
          rw [← show a.path = Curve.ofRaw (PathMeasurable.raw a) from hpath, ← hq_eq]
          refine N4_5B.simple_ofRaw fun u v huv => Subtype.ext ?_
          have hη_eq : a.η ((u : ℝ) * a.life.toNNReal).toNNReal = a.η ((v : ℝ) * a.life.toNNReal).toNNReal :=
            OnePoint.coe_injective huv
          have hle_life : ∀ w : unitInterval,
              ((((w : ℝ) * (a.life.toNNReal : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun w => by
            calc ((((w : ℝ) * (a.life.toNNReal : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞)
                ≤ (a.life.toNNReal : ℝ≥0∞) := by
                  refine ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ?_)
                  rw [Real.coe_toNNReal _ (mul_nonneg w.2.1 a.life.toNNReal.coe_nonneg)]
                  nlinarith [w.2.2, a.life.toNNReal.coe_nonneg]
              _ = a.life := ENNReal.coe_toNNReal htop
          have hteq := hinj_le (hle_life u) (hle_life v) hη_eq
          have hcoe := congrArg NNReal.toReal hteq
          rw [Real.coe_toNNReal _ (mul_nonneg u.2.1 a.life.toNNReal.coe_nonneg),
              Real.coe_toNNReal _ (mul_nonneg v.2.1 a.life.toNNReal.coe_nonneg)] at hcoe
          exact mul_right_cancel₀ (NNReal.coe_ne_zero.2 hfin_pos.ne') hcoe
      · intro n
        exact (hpath ▸ hdisj).mono_right (hrayK_union ▸ subset_iUnion rayK n)
      · intro htop; exact hpath ▸ (hinf htop).1.2.1
      · intro hlt
        rw [show rwOf (w, h) = (aOf (w, h)).reword w (aOf (w, h)).life.toNNReal from N42_1WordReads.rewordC_eq hfr _]
        exact hfin hlt
    · exact Eventually.of_forall fun _ h => absurd h hrdy

end IGBlueprint.Lib.N7_3ActiveStep
