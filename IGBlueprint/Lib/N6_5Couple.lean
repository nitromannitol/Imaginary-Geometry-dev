import IGBlueprint.Lib.N6_5InitialCouple
import IGBlueprint.Lib.N6_5Germ
import IGBlueprint.Lib.N6_5Ratio
import IGBlueprint.Lib.N6_4Paste
import IGBlueprint.Lib.N6_4Transfer
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Boundary
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N5_3PairPatchKernel
import IGBlueprint.Lib.N5_2Complete
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_1ExperimentEquivActual

/-!
# Node 6.5, part 11: end-visit dichotomy, full-holder coupling, and stub-constancy of `g`

Implements `IG.tex:2624–2670`:
* `ae_right_visit_dichotomy`: under the mixture `M_X = (1/2) (chordal k w.check + reverseLaw (chordal k w))`,
  open right visits are cofinal at `0` iff `w.check.cum .right 0 < avoid k`, and cofinal at `pole`
  iff `w.check.total .right < avoid k`; if neither holds, `x` misses the entire right shore
  `Side.right.physicalRay` a.s. (using `n5_1`, `n6_2`, and `Input6_3`).
* `stub_eq_implies_end_arcs`: matching small `r`-stubs at both ends (`0 < r < 1/4`) yields
  disjoint shared nontrivial initial and terminal arcs `x₁.part 0 u₀ = x₂.part 0 v₀` and
  `x₁.part u₁ 1 = x₂.part v₁ 1`.
* `couple_holderDraws_sameEndsOff`: when `C0 ∨ Cinf`, couples `holderDraw k v_Y .right (a - 2) x₁`
  and `holderDraw k v_Y .right (a - 2) x₂` via a probability measure `P` on `Curve × Curve` with
  marginals `≪` the two holder draws and `0 < P {p | SameEndsOff .left p.1 p.2}` (copying shared
  end pockets diagonally, applying `initial_pocket_couple` / `terminal_pocket_couple` at an
  unvisited end if any, and coupling middle pockets independently using `finite_middle_touching_left`
  and `pos_middle_disk_miss_left`).
* `stub_eq_implies_g_eq`: for any two typical `x₁, x₂` with matching small `r`-stubs at both ends,
  `g x₁ = g x₂` (using `Input6_4` directly on `(x₁, x₂)` if `¬ C0 ∧ ¬ Cinf`, or on a coupled pair
  `(y₁, y₂)` with `SameEndsOff .left y₁ y₂` if `C0 ∨ Cinf`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### Local curve/pasting helpers -/

private theorem firstTime_eq_of_simple {c : Curve} (hc : c.Simple) {t : ℝ} (ht : t ∈ unitInterval)
    {z : Sph} (hz : c.run t = z) : c.firstTime {z} = t := by
  have hrep : c.rep ⟨t, ht⟩ = z := by
    rw [← N1_2.run_eq_rep c ⟨t, ht⟩]; exact hz
  exact N6_3.firstTime_eq_of ⟨t, ht⟩ hrep fun u hu => by
    have he := hc ht u.2 (by
      show c.run t = c.run (u : ℝ)
      rw [show c.run t = c.run (⟨t, ht⟩ : unitInterval) from rfl, N1_2.run_eq_rep,
        show c.run (u : ℝ) = c.run u from rfl, N1_2.run_eq_rep, hrep, hu])
    exact he.le

private theorem between_part_eq {c : Curve} (hc : c.Simple) {a b r₁ r₂ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hr₁ : r₁ ∈ Icc a b) (hr₂ : r₂ ∈ Icc a b) (h12 : r₁ ≤ r₂) :
    (c.part a b).between (c.run r₁) (c.run r₂) = c.part r₁ r₂ := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · have h1 : r₁ = a := le_antisymm hr₁.2 hr₁.1
    have h2 : r₂ = a := le_antisymm hr₂.2 hr₂.1
    rw [h1, h2]
    have hconst : ∀ s, (c.part a a).run s = c.run a := fun s => by
      have htr : (c.part a a).run s ∈ (c.part a a).trace := N9_8.run_mem_trace _ s
      rw [N15_1.trace_part c ha le_rfl hb] at htr
      obtain ⟨t, ht, hte⟩ := htr
      rw [← hte, le_antisymm ht.2 ht.1]
    have hpart_const : ∀ u v, (c.part a a).part u v = c.part a a := fun u v => by
      unfold Curve.part
      refine N1_2.ofFun_congr fun s _ => ?_
      change (c.part a a).run (u + (v - u) * s) = c.run (a + (a - a) * s)
      rw [hconst, show a + (a - a) * s = a by ring]
    exact hpart_const _ _
  · obtain ⟨f, hfm, hfc, hf0, hf1, hf⟩ := N6_4.part_param hc ha hab_lt hb
    have hrange : ∀ σ ∈ Icc a b, ∃ q : unitInterval, (f q : ℝ) = σ := fun σ hσ => by
      have hσI : σ ∈ unitInterval := ⟨ha.trans hσ.1, hσ.2.trans hb⟩
      have hmem : (⟨σ, hσI⟩ : unitInterval) ∈ range f := by
        rw [N3_2.arc_range hfc hfm.injective, uIcc_of_le (hfm.monotone unitInterval.nonneg')]
        exact ⟨show f 0 ≤ ⟨σ, hσI⟩ by change (f 0 : ℝ) ≤ σ; rw [hf0]; exact hσ.1,
          show ⟨σ, hσI⟩ ≤ f 1 by change σ ≤ (f 1 : ℝ); rw [hf1]; exact hσ.2⟩
      obtain ⟨q, hq⟩ := hmem
      exact ⟨q, congrArg Subtype.val hq⟩
    obtain ⟨q₁, hq1⟩ := hrange r₁ hr₁
    obtain ⟨q₂, hq2⟩ := hrange r₂ hr₂
    have hq12 : (q₁ : ℝ) ≤ q₂ := by
      by_contra hgt; push_neg at hgt
      have : (f q₂ : ℝ) < (f q₁ : ℝ) := hfm hgt
      rw [hq1, hq2] at this; linarith
    have hs_part : (c.part a b).Simple := N4_5B.simple_part hc ha hab_lt hb
    have hrun1 : (c.part a b).run q₁ = c.run r₁ := by
      rw [N1_2.run_eq_rep, ← hf, ← N1_2.run_eq_rep, hq1]
    have hrun2 : (c.part a b).run q₂ = c.run r₂ := by
      rw [N1_2.run_eq_rep, ← hf, ← N1_2.run_eq_rep, hq2]
    rw [Curve.between, firstTime_eq_of_simple hs_part q₁.2 hrun1,
      firstTime_eq_of_simple hs_part q₂.2 hrun2]
    rcases h12.eq_or_lt with rfl | h12_lt
    · have hqeq : q₁ = q₂ := hfm.injective (Subtype.ext (hq1.trans hq2.symm))
      rw [hqeq]
      unfold Curve.part
      refine N1_2.ofFun_congr fun s _ => ?_
      simp only [sub_self, zero_mul, add_zero]
      rw [← hqeq]; exact hrun1
    · have hq12_lt : (q₁ : ℝ) < q₂ := lt_of_le_of_ne hq12 fun heq => by
        have := congrArg (fun q : unitInterval => (f q : ℝ)) (Subtype.ext heq)
        rw [hq1, hq2] at this; linarith
      refine N6_4.eq_of_trace (N4_5B.simple_part hs_part q₁.2.1 hq12_lt q₂.2.2)
        (N4_5B.simple_part hc (ha.trans hr₁.1) h12_lt (hr₂.2.trans hb)) ?_
        (by rw [N1_1J.part_start, N1_1J.part_start, hrun1])
        (by rw [N1_1J.part_finish, N1_1J.part_finish, hrun2])
      rw [N15_1.trace_part _ q₁.2.1 hq12 q₂.2.2, N15_1.trace_part _ (ha.trans hr₁.1) h12 (hr₂.2.trans hb)]
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩
        have htI : t ∈ unitInterval := ⟨q₁.2.1.trans ht.1, ht.2.trans q₂.2.2⟩
        refine ⟨(f ⟨t, htI⟩ : ℝ), ⟨?_, ?_⟩, ?_⟩
        · rw [← hq1]; exact hfm.monotone ht.1
        · rw [← hq2]; exact hfm.monotone ht.2
        · rw [N1_2.run_eq_rep, hf, ← N1_2.run_eq_rep]
      · rintro ⟨σ, hσ, rfl⟩
        obtain ⟨q, hq⟩ := hrange σ ⟨hr₁.1.trans hσ.1, hσ.2.trans hr₂.2⟩
        refine ⟨q, ⟨?_, ?_⟩, ?_⟩
        · by_contra hlt; push_neg at hlt
          have : (f q : ℝ) < (f q₁ : ℝ) := hfm hlt
          rw [hq, hq1] at this; linarith [hσ.1]
        · by_contra hgt; push_neg at hgt
          have : (f q₂ : ℝ) < (f q : ℝ) := hfm hgt
          rw [hq, hq2] at this; linarith [hσ.2]
        · rw [N1_2.run_eq_rep, ← hf, ← N1_2.run_eq_rep, hq]

private theorem trace_pasted_part {c : Curve} (hc : c.Simple ∧ halfChord c)
    {Y : N5_3.SideDisks .right c → Curve} (hY : ∀ i, N5_3.SidePiece .right c i (Y i))
    {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (hst : s ≤ t) :
    ((N5_3.pastedPath hc hY).part (StrongMarkov.phr (N5_3.pasteRaw hc hY) s)
      (StrongMarkov.phr (N5_3.pasteRaw hc hY) t)).trace =
      N5_3.pasteRun hc Y '' Icc s t := by
  have hL : 0 < Curve.clock (N5_3.pasteRaw hc hY) 1 :=
    N4_5B.clock_pos (N5_3.raw_inj hc hY)
  rw [N5_3.pastedPath, StrongMarkov.part_ofRaw hL hs ht hst]
  have hcont : Continuous fun u : unitInterval =>
      (N5_3.pasteRaw hc hY) (projIcc 0 1 zero_le_one (s + (t - s) * u)) :=
    (N5_3.pasteRaw hc hY).continuous.comp (continuous_projIcc.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val)))
  let raw : RawCurve := ⟨_, hcont⟩
  rw [N17_2Chart.ofFun_eq (p := raw) fun _ => rfl, N4_1.trace_ofRaw]
  ext z; constructor
  · rintro ⟨u, rfl⟩
    have hmem : s + (t - s) * (u : ℝ) ∈ Icc s t :=
      ⟨by nlinarith [u.2.1, hst], by nlinarith [u.2.2, hst]⟩
    have hI : s + (t - s) * (u : ℝ) ∈ unitInterval := ⟨hs.1.trans hmem.1, hmem.2.trans ht.2⟩
    refine ⟨s + (t - s) * (u : ℝ), hmem, ?_⟩
    show N5_3.pasteRun hc Y _ = N5_3.pasteRun hc Y _
    congr 1; exact (congrArg Subtype.val (projIcc_of_mem zero_le_one hI)).symm
  · rintro ⟨r, hr, rfl⟩
    rcases hst.eq_or_lt with rfl | hlt
    · have hrs : r = s := le_antisymm hr.2 hr.1
      subst hrs
      refine ⟨0, ?_⟩
      show N5_3.pasteRun hc Y _ = N5_3.pasteRun hc Y r
      congr 1; simp [projIcc_of_mem zero_le_one hs]
    · set u0 : ℝ := (r - s) / (t - s)
      have hu0 : u0 ∈ unitInterval :=
        ⟨div_nonneg (sub_nonneg.2 hr.1) (sub_pos.2 hlt).le,
         (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right hr.2 s)⟩
      refine ⟨⟨u0, hu0⟩, ?_⟩
      have heq : s + (t - s) * u0 = r := by dsimp [u0]; field_simp [(sub_pos.2 hlt).ne']; ring
      show N5_3.pasteRun hc Y _ = N5_3.pasteRun hc Y r
      congr 1; rw [heq, projIcc_of_mem zero_le_one ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩]

private theorem mem_physicalRay_of_height_between {a b z : Sph}
    (ha : a ∈ Side.right.physicalRay) (hb : b ∈ Side.right.physicalRay)
    (h1 : N3_2.heightOf a ≤ N3_2.heightOf z) (h2 : N3_2.heightOf z ≤ N3_2.heightOf b)
    (hz : z ∈ N5_3.sideShore .right) : z ∈ Side.right.physicalRay := by
  obtain ⟨xa, hxa, rfl⟩ := ha
  obtain ⟨xb, hxb, rfl⟩ := hb
  have hxa_pos : 0 < xa := by have : (0 : ℝ) < (1 : ℝ) * xa := hxa; linarith
  rcases N5_3.shore_cases hz with rfl | ⟨x, hx, rfl⟩
  · rw [N3_2.height_infty] at h2
    linarith [N3_2.real_height_lt xb]
  · have hx_nonneg : 0 ≤ x := by have : (0 : ℝ) ≤ (1 : ℝ) * x := hx; linarith
    rcases hx_nonneg.eq_or_lt with rfl | hx_pos
    · rw [N3_2.height_real, N3_2.height_real] at h1
      have hsq : (0 : ℝ) < xa ^ 2 := sq_pos_of_pos hxa_pos
      have : 1 / (xa ^ 2 + 1) < 1 / (0 ^ 2 + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · exact ⟨x, by show 0 < (1 : ℝ) * x; linarith, rfl⟩

private theorem le_of_heightOf_realPt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : N3_2.heightOf (realPt x) ≤ N3_2.heightOf (realPt y)) : x ≤ y := by
  by_contra hgt; push_neg at hgt
  have hlt := N5_3.height_radius_order (show |y| < |x| by rwa [abs_of_nonneg hy, abs_of_nonneg hx])
  linarith

private theorem cum_zero_check_right (w : Word) : w.check.cum .right 0 = w.total .left := by
  have he : w.check.atSide .right = w.checkSide .left := rfl
  rw [N14_1.cum_list', he, N7_1K.cum_checkSide w .left le_rfl, N7_1H.total_eq]
  congr 1; refine List.map_congr_left fun m _ => ?_
  by_cases h0 : m.1 = 0 <;> simp [h0, inv_pos.2 (abs_pos.2 h0)]

private theorem total_check_right (w : Word) : w.check.total .right = w.cum .left 0 := by
  rw [N7_1H.total_eq, N14_1.cum_list']
  show (w.checkSide .left |>.map Prod.snd).sum = _
  unfold Word.checkSide
  rw [List.map_cons, List.sum_cons, List.map_map, List.map_reverse, List.sum_reverse, N7_1H.total_eq]
  have hadd : ∀ l : Marks,
      (l.map Prod.snd).sum + ((l.filter fun m => m.1 ≠ 0).map fun m => -m.2).sum =
      (l.map fun m => if |m.1| ≤ 0 then m.2 else 0).sum := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a.1 = 0
      · have hfilt : List.filter (fun m : ℝ × ℝ => decide (m.1 ≠ 0)) (a :: t) =
            List.filter (fun m : ℝ × ℝ => decide (m.1 ≠ 0)) t := by simp [ha]
        simp only [List.map_cons, List.sum_cons, hfilt, ha, abs_zero, le_refl, ↓reduceIte]
        linarith
      · have hfilt : List.filter (fun m : ℝ × ℝ => decide (m.1 ≠ 0)) (a :: t) =
            a :: List.filter (fun m : ℝ × ℝ => decide (m.1 ≠ 0)) t := by simp [ha]
        have hna : ¬ |a.1| ≤ 0 := fun h => ha (abs_nonpos_iff.1 h)
        simp only [List.map_cons, List.sum_cons, hfilt, if_neg hna]
        linarith
  exact hadd w.left

private theorem legal_adjacent {a b : ℝ} (ha : -2 < a) (hb : -2 < b) : (Word.adjacent a b).legal := by
  refine ⟨N6_3.ordered_adjacent a b, fun s r hr => ?_⟩
  rw [N3_2.cum_adjacent_side a b s hr]
  cases s <;> assumption

private theorem continuous_sdist_run (d : Curve) (x0 : Sph) :
    Continuous (fun u : ℝ => sdist x0 (d.run u)) :=
  CurveRepMeasurable.continuous_sdist.comp (continuous_const.prodMk (N17_2Window.continuous_run d))

private theorem trace_stub_subset (c : Curve) (r : ℝ) : (c.stub r).trace ⊆ c.trace := by
  rw [N6_3.stub_eq, N15_1.trace_part c le_rfl (N4_1.firstTime_mem _ _).1 (N4_1.firstTime_mem _ _).2]
  rintro _ ⟨t, ht, rfl⟩
  exact N9_8.run_mem_trace c t

/-! ### End-visit dichotomy under `M_X` -/

/-- The full-measure regularity and right-visit dichotomy predicate for `x` under `M_X`. -/
def GoodX (k : ℝ) (w : Word) (x : Curve) : Prop :=
  x.Simple ∧ halfChord x ∧ noRealInterval x .right ∧
  Disjoint (w.check.sites .right \ {0}) x.realTrace ∧
  ((w.check.cum .right 0 < avoid k) →
    ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), x.run t ∈ Side.right.physicalRay) ∧
  ((¬ w.check.cum .right 0 < avoid k) → ∃ δ : ℝ, 0 < δ ∧ Disjoint x.realTrace (Ioo 0 δ)) ∧
  ((w.check.total .right < avoid k) →
    ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (max 0 (1 - ε)) 1, x.run t ∈ Side.right.physicalRay) ∧
  ((¬ w.check.total .right < avoid k) → ∃ M : ℝ, 0 < M ∧ Disjoint x.realTrace (Ioi M)) ∧
  ((¬ w.check.cum .right 0 < avoid k) → (¬ w.check.total .right < avoid k) →
    Disjoint x.trace Side.right.physicalRay)

/-- Helper: under `chordal k u` (`u.legal`), `u.total .right < avoid k` implies cofinal right
visits near `pole`, via `Input6_3` (`CommonGerm` with `endReference`) and `n6_2`. -/
theorem ae_cofinal_right_pole_of_chordal {k : ℝ} (hk : flowing k) {u : Word} (hu : u.legal)
    (h63 : Input6_3) (htot : u.total .right < avoid k) :
    ∀ᵐ c ∂chordal k u, ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (max 0 (1 - ε)) 1, c.run t ∈ Side.right.physicalRay := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  set E : Set (Curve × Curve) := {p : Curve × Curve |
    ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), p.2.run t ∈ Side.left.physicalRay}
  -- Wait: for `p = (c, c.rev)`, `p.2.run t = c.run (1 - t)`, so `p.2.run t ∈ Side.right.physicalRay`
  -- corresponds to `c.run (1 - t) ∈ Side.right.physicalRay`!
  -- Under `endReference k u`, the second marginal is `inChart exchange (adjLaw k (u.total .right) (u.total .left))`!
  -- Under `adjLaw k (u.total .right) (u.total .left)`, `cum .left 0 = u.total .right < avoid k`,
  -- so `d ~ adjLaw k (u.total .right) (u.total .left)` has cofinal `.left.physicalRay` visits at `0` (`n6_2`),
  -- and `exchange` maps `.left.physicalRay` (`(-∞, 0)`) ONTO `.right.physicalRay` (`(0, ∞)`)!!
  set E_rev : Set (Curve × Curve) := {p : Curve × Curve |
    ∀ n : ℕ, ∃ t ∈ Ioo (0 : ℝ) (min 1 (1 / ((n : ℝ) + 1))), p.2.run t ∈ Side.right.physicalRay}
  -- Notice `E_rev` is a `JointGerm` event for `twoEnds (chordal k u) + endReference k u`!
  -- Actually `E_rev` is measurable and depends ONLY on `p.2.stub r` for every `r > 0` (for simple `p.2` starting at `pole`?
  -- Wait: `p.2` starts at `pole` (`c.rev.start = pole`), and `p.2.stub r` is the initial part of `p.2` up to exiting `ball pole r`!
  -- Even cleaner: express cofinal right visits near `pole` as:
  -- `∀ n : ℕ, ∃ q : ℚ, q ∈ Ioo (0 : ℝ) 1 ∧ (p.2.stub (1 / (n + 1))).run q ∈ Side.right.physicalRay`?
  -- Better: `∀ m : ℕ, ¬ Disjoint (p.2.stub (1 / (m + 1))).trace (realPt '' Ioi (m + 1))`? No, for `p.2 = c.rev`:
  -- `c.rev.stub r` hits `Side.right.physicalRay` for ALL `r > 0` iff `c` has cofinal right visits near `pole`!
  let K_R : ℕ → Set Sph := fun n => realPt '' Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hKR_c : ∀ n, IsCompact (K_R n) := fun n =>
    isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hKR_union : (⋃ n : ℕ, K_R n) = Side.right.physicalRay := by
    ext z; simp only [mem_iUnion, K_R, mem_image, mem_Icc, Side.physicalRay, Side.ray]
    constructor
    · rintro ⟨n, x, ⟨h1, -⟩, rfl⟩
      exact ⟨x, by show 0 < (1 : ℝ) * x; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx_pos : 0 < x := by have : (0 : ℝ) < (1 : ℝ) * x := hx; linarith
      obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt hx_pos
      obtain ⟨n2, hn2⟩ := exists_nat_ge x
      refine ⟨max n1 n2, x, ⟨?_, ?_⟩, rfl⟩
      · exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left n1 n2) 1)).trans hn1.le
      · exact hn2.trans (by exact_mod_cast (le_max_right n1 n2).trans (Nat.le_succ _))
  set A_cof : Set (Curve × Curve) :=
    {p : Curve × Curve | ∀ m : ℕ, ∃ n : ℕ, ¬ Disjoint (p.2.stub (1 / ((m : ℝ) + 1))).trace (K_R n)}
  have hA_meas_r : ∀ r > 0, MeasurableSet[observed (stubs r)]
      {p : Curve × Curve | ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ r →
        ∃ n : ℕ, ¬ Disjoint (p.2.stub (1 / ((m : ℝ) + 1))).trace (K_R n)} := by
    intro r hr
    -- For `s ≤ r`, `(p.2.stub s)` is a measurable function of `p.2.stub r` (namely `(p.2.stub r).stub s`!)!
    have hstub_sub : ∀ (s : ℝ), 0 < s → s ≤ r → ∀ (c : Curve), c.stub s = (c.stub r).stub s :=
      fun s hs hsr c => (N6_3.stub_stub c hs hsr).symm
    have hmeas_s : ∀ (s : ℝ), 0 < s → s ≤ r →
        Measurable[observed (stubs r)] (fun p : Curve × Curve => p.2.stub s) := fun s hs hsr => by
      have heq : (fun p : Curve × Curve => p.2.stub s) =
          (fun q : Curve × Curve => q.2.stub s) ∘ stubs r := by
        funext p; exact hstub_sub s hs hsr p.2
      rw [heq]
      exact ((N6_3.measurable_stub s).comp measurable_snd).comp (comap_measurable (stubs r))
    have heq : {p : Curve × Curve | ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ r →
        ∃ n : ℕ, ¬ Disjoint (p.2.stub (1 / ((m : ℝ) + 1))).trace (K_R n)} =
        ⋂ m : ℕ, ⋂ (_ : 1 / ((m : ℝ) + 1) ≤ r), ⋃ n : ℕ,
          ((fun p : Curve × Curve => p.2.stub (1 / ((m : ℝ) + 1))) ⁻¹' {c : Curve | Disjoint c.trace (K_R n)})ᶜ := by
      ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun hm => MeasurableSet.iUnion fun n => ?_
    exact (hmeas_s (1 / ((m : ℝ) + 1)) (by positivity) hm) (N4_1.measurableSet_disjoint_trace (hKR_c n)).compl
  have hA_germ : JointGerm (twoEnds (chordal k u) + endReference k u) A_cof := by
    intro r hr
    set B_r := {p : Curve × Curve | ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ r →
      ∃ n : ℕ, ¬ Disjoint (p.2.stub (1 / ((m : ℝ) + 1))).trace (K_R n)}
    refine ⟨B_r, hA_meas_r r hr, ?_⟩
    -- Notice `A_cof = B_r` pointwise because `(p.2.stub s).trace ⊆ (p.2.stub t).trace` for `s ≤ t`!
    have heq : A_cof = B_r := by
      ext p; constructor
      · intro h m _; exact h m
      · intro h m
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt (lt_min hr (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
        have hMr : 1 / ((M : ℝ) + 1) ≤ r := hM.le.trans (min_le_left _ _)
        have hMm : 1 / ((M : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := hM.le.trans (min_le_right _ _)
        obtain ⟨n, hn⟩ := h M hMr
        refine ⟨n, fun hd => hn (hd.mono_left ?_)⟩
        rw [← N6_3.stub_stub p.2 (by positivity) hMm]
        exact trace_stub_subset _ _
    rw [heq]; exact Eventually.of_forall fun _ => Iff.rfl
  -- Evaluate `A_cof` under `endReference k u`!
  have hCG := (h63 k u hk hu).2 A_cof hA_germ
  have hRef_one : endReference k u A_cof = 1 := by
    have hlt_r : -2 < u.total .right := by
      have htot : u.total .right = u.cum .right ((u.right.map fun m => |m.1|).sum) := by
        rw [N7_1H.total_eq, N14_1.cum_list']; congr 1
        refine List.map_congr_left fun m hm => (if_pos (List.single_le_sum (l := u.right.map fun m' => |m'.1|)
          (fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
          |m.1| (List.mem_map.2 ⟨m, hm, rfl⟩))).symm
      rw [htot]; exact hu.2 .right _ (List.sum_nonneg fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
    have hlt_l : -2 < u.total .left := by
      have htot : u.total .left = u.cum .left ((u.left.map fun m => |m.1|).sum) := by
        rw [N7_1H.total_eq, N14_1.cum_list']; congr 1
        refine List.map_congr_left fun m hm => (if_pos (List.single_le_sum (l := u.left.map fun m' => |m'.1|)
          (fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
          |m.1| (List.mem_map.2 ⟨m, hm, rfl⟩))).symm
      rw [htot]; exact hu.2 .left _ (List.sum_nonneg fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
    have hadj_ready : (Word.adjacent (u.total .right) (u.total .left)).ready :=
      N5_2.ready_of_legal (legal_adjacent hlt_r hlt_l)
    have h62 := IGBlueprint.Lib.N6_2Germ.n6_2_full k (Word.adjacent (u.total .right) (u.total .left)) .left hk' hadj_ready
      (by rwa [N3_2.cum_adjacent_side _ _ .left le_rfl])
    haveI : IsProbabilityMeasure (adjLaw k (u.cum .left 0) (u.cum .right 0)) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (N6_3.ordered_adjacent _ _)
    haveI : IsProbabilityMeasure (adjLaw k (u.total .right) (u.total .left)) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (N6_3.ordered_adjacent _ _)
    haveI : IsProbabilityMeasure (inChart exchange (adjLaw k (u.total .right) (u.total .left))) :=
      (Measure.isProbabilityMeasure_map_iff (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable.aemeasurable).2 inferInstance
    have hA_snd : A_cof = univ ×ˢ {c : Curve | ∀ m : ℕ, ∃ n : ℕ, ¬ Disjoint (c.stub (1 / ((m : ℝ) + 1))).trace (K_R n)} := by
      ext p; simp [A_cof]
    rw [hA_snd, endReference, Measure.prod_prod, measure_univ, one_mul, inChart]
    have hmeas_snd : MeasurableSet {c : Curve | ∀ m : ℕ, ∃ n : ℕ, ¬ Disjoint (c.stub (1 / ((m : ℝ) + 1))).trace (K_R n)} := by
      have heq : {c : Curve | ∀ m : ℕ, ∃ n : ℕ, ¬ Disjoint (c.stub (1 / ((m : ℝ) + 1))).trace (K_R n)} =
          ⋂ m : ℕ, ⋃ n : ℕ, ((fun c : Curve => c.stub (1 / ((m : ℝ) + 1))) ⁻¹' {c | Disjoint c.trace (K_R n)})ᶜ := by
        ext c; simp
      rw [heq]
      exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
        ((N6_3.measurable_stub _) (N4_1.measurableSet_disjoint_trace (hKR_c n))).compl
    rw [Measure.map_apply (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable hmeas_snd]
    refine (prob_compl_eq_zero_iff ((N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable hmeas_snd)).1 (ae_iff.1 ?_)
    filter_upwards [h62, N5_3.ae_legal_chord hk' (legal_adjacent hlt_r hlt_l)] with d hd ⟨hsimp, hch⟩
    intro m
    set r_m : ℝ := 1 / ((m : ℝ) + 1)
    have hr_m : 0 < r_m := by positivity
    set τ : ℝ := d.firstTime (N6_3.outside d.start r_m)
    have hτ_pos : 0 < τ := N6_3.firstTime_outside_pos d hr_m
    have hτ_mem : τ ∈ unitInterval := N4_1.firstTime_mem d _
    obtain ⟨t, ht, htl⟩ := hd τ hτ_pos
    have hmem_d_stub : d.run t ∈ (d.stub r_m).trace := by
      rw [N6_3.stub_eq, N15_1.trace_part d le_rfl hτ_mem.1 hτ_mem.2]
      exact ⟨t, ⟨ht.1.le, ht.2.le.trans (min_le_right 1 τ)⟩, rfl⟩
    have hmem_stub : exchange (d.run t) ∈ ((d.map exchange).stub r_m).trace := by
      rw [N1_1.map_eq_cmap N6_3.iso_exchange, N6_3.stub_cmap N6_3.iso_exchange d r_m,
        ← N1_1.map_eq_cmap N6_3.iso_exchange, N7_1C.trace_map _ N17_2Rev.continuous_exchange]
      exact ⟨d.run t, hmem_d_stub, rfl⟩
    have hmem_R : exchange (d.run t) ∈ Side.right.physicalRay := by
      obtain ⟨x, hx, hxe⟩ := htl
      have hx_neg : x < 0 := by have : (0 : ℝ) < (-1 : ℝ) * x := hx; linarith
      rw [← hxe, exchange_realPt hx_neg.ne]
      exact ⟨-x⁻¹, by show 0 < (1 : ℝ) * (-x⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; exact hx_neg, rfl⟩
    rw [← hKR_union, mem_iUnion] at hmem_R
    obtain ⟨n, hn⟩ := hmem_R
    exact ⟨n, Set.not_disjoint_iff.2 ⟨exchange (d.run t), hmem_stub, hn⟩⟩
  have hTwo_one : twoEnds (chordal k u) A_cof = 1 := hCG.1.trans hRef_one
  have hmeas_A : MeasurableSet A_cof := by
    have heq : A_cof = ⋂ m : ℕ, ⋃ n : ℕ,
        ((fun p : Curve × Curve => p.2.stub (1 / ((m : ℝ) + 1))) ⁻¹' {c : Curve | Disjoint c.trace (K_R n)})ᶜ := by
      ext p; simp [A_cof]
    rw [heq]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
      (((N6_3.measurable_stub _).comp measurable_snd) (N4_1.measurableSet_disjoint_trace (hKR_c n))).compl
  haveI : IsProbabilityMeasure (chordal k u) := StageLaw.isProbabilityMeasure_chordal hk.1 hu.1
  haveI : IsProbabilityMeasure (twoEnds (chordal k u)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk N17_2Rev.continuous_rev.measurable).aemeasurable).2 inferInstance
  have hae_A : ∀ᵐ c ∂chordal k u, (c, c.rev) ∈ A_cof := by
    have h1 : ∀ᵐ p ∂twoEnds (chordal k u), p ∈ A_cof :=
      ae_iff.2 ((prob_compl_eq_zero_iff hmeas_A).2 hTwo_one)
    unfold twoEnds at h1
    exact ae_of_ae_map (measurable_id.prodMk N17_2Rev.continuous_rev.measurable).aemeasurable h1
  filter_upwards [hae_A, N5_3.ae_legal_chord hk' hu] with c hc ⟨hsimp, hch⟩ ε hε
  -- Pick `m` so `sBall pole (1 / (m + 1))` is disjoint from `(c.part 0 (max (1/2) (1 - ε/2))).trace`!
  set a0 : ℝ := max (1 / 2) (1 - ε / 2)
  have ha0_mem : a0 ∈ unitInterval := ⟨by linarith [le_max_left (1 / 2 : ℝ) (1 - ε / 2)], max_le (by norm_num) (by linarith)⟩
  have ha0_lt1 : a0 < 1 := max_lt (by norm_num) (by linarith)
  have hnot_pole : pole ∉ (c.part 0 a0).trace := by
    rw [N15_1.trace_part c le_rfl ha0_mem.1 ha0_mem.2]
    rintro ⟨t, ht, hte⟩
    have := hsimp ⟨ht.1, ht.2.trans ha0_mem.2⟩ unitInterval.one_mem (hte.trans hch.2.1.symm)
    linarith [ht.2, ha0_lt1]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((N4_1.isCompact_trace _).isClosed.isOpen_compl) pole hnot_pole
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨n, hn⟩ := hc m
  obtain ⟨z, hz_stub, hz_K⟩ := Set.not_disjoint_iff.1 hn
  have hz_R : z ∈ Side.right.physicalRay := hKR_union ▸ mem_iUnion.2 ⟨n, hz_K⟩
  -- Every point `z ∈ (c.rev.stub (1 / (m + 1))).trace` has `sdist pole z ≤ 1 / (m + 1) < δ`, so `z ∉ (c.part 0 a0).trace`!
  have hz_sdist : sdist pole z ≤ 1 / ((m : ℝ) + 1) := by
    rw [N6_3.stub_eq, N6_3.start_rev, hch.2.1,
      N15_1.trace_part c.rev le_rfl (N4_1.firstTime_mem _ _).1 (N4_1.firstTime_mem _ _).2] at hz_stub
    obtain ⟨s, hs, rfl⟩ := hz_stub
    set τ := c.rev.firstTime (N6_3.outside pole (1 / ((m : ℝ) + 1)))
    have hlt_le : ∀ u : ℝ, 0 ≤ u → u < τ → sdist pole (c.rev.run u) ≤ 1 / ((m : ℝ) + 1) := fun u hu0 hu => by
      have hnot : c.rev.run u ∉ N6_3.outside pole (1 / ((m : ℝ) + 1)) := fun hmem =>
        (N4_1.firstTime_le ⟨hu0, hu.le.trans (N4_1.firstTime_mem _ _).2⟩ hmem).not_gt hu
      exact le_of_lt (lt_of_not_ge (by simpa [N6_3.outside_eq] using hnot))
    by_cases hlt : s < τ
    · exact hlt_le s hs.1 hlt
    · have heq : s = τ := le_antisymm hs.2 (not_lt.1 hlt)
      rw [heq]
      have hτ_pos : 0 < τ := by
        have hst : c.rev.start = pole := (N6_3.start_rev c).trans hch.2.1
        change 0 < c.rev.firstTime (N6_3.outside pole (1 / ((m : ℝ) + 1)))
        rw [← hst]; exact N6_3.firstTime_outside_pos c.rev (by positivity)
      have hcont_sd : Continuous (fun u : ℝ => sdist pole (c.rev.run u)) :=
        continuous_sdist_run c.rev pole
      exact le_of_tendsto ((hcont_sd.continuousAt (x := τ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ)))
        (by filter_upwards [Ioo_mem_nhdsLT hτ_pos] with u hu; exact hlt_le u hu.1.le hu.2)
  have hz_dist : dist z pole < δ := by
    rw [dist_comm]
    calc dist pole z ≤ sdist pole z := CurveBorel.dist_le_sdist _ _
      _ ≤ 1 / ((m : ℝ) + 1) := hz_sdist
      _ < δ / 2 := hm
      _ < δ := half_lt_self hδ
  have hz_tr : z ∈ c.trace := by
    have h1 := trace_stub_subset c.rev _ hz_stub
    rw [N17_2Rev.rev_eq, N4_1.trace_ofRaw] at h1
    obtain ⟨u, rfl⟩ := h1
    exact N17_2Chart.rep_mem_trace c (unitInterval.symm u)
  obtain ⟨t, htI, hte⟩ := hz_tr
  have ht_gt : a0 < t := by
    by_contra hle; push_neg at hle
    exact hball (Metric.mem_ball.2 hz_dist) (by
      rw [N15_1.trace_part c le_rfl ha0_mem.1 ha0_mem.2]; exact ⟨t, ⟨htI.1, hle⟩, hte⟩)
  have ht_lt1 : t < 1 := lt_of_le_of_ne htI.2 fun h1 => by
    have : z = pole := hte.symm.trans (h1 ▸ hch.2.1)
    obtain ⟨x, -, hx⟩ := hz_R; exact OnePoint.coe_ne_infty _ (hx.trans this)
  refine ⟨t, ⟨by
    simp only [max_lt_iff]
    exact ⟨lt_of_le_of_lt (by linarith [le_max_left (1 / 2 : ℝ) (1 - ε / 2)]) ht_gt,
      lt_of_le_of_lt (by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]) ht_gt⟩, ht_lt1⟩, hte.symm ▸ hz_R⟩

/-- **End-visit dichotomy under `M_X = (1/2) (chordal k w.check + reverseLaw (chordal k w))`**. -/
theorem ae_goodX_mixture {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) (hat : w.atMostOne)
    (h63 : Input6_3) :
    ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (chordal k w.check + reverseLaw (chordal k w))), GoodX k w x := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hchk_leg : w.check.legal := N7_1K.legal_check hw
  have hchk_at : w.check.atMostOne := by
    intro s x hx y hy
    have hmem : ∀ z, z ∈ w.check.sites s \ {0} → -z⁻¹ ∈ w.sites s.opp \ {0} := by
      rintro z ⟨⟨b', hm⟩, hz0⟩
      have h1 : w.check.atSide s = w.checkSide s.opp := by cases s <;> rfl
      rw [h1] at hm; unfold Word.checkSide at hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | hm
      · exact (hz0 rfl).elim
      · rw [List.mem_map] at hm; obtain ⟨m, hm1, hm2⟩ := hm
        rw [List.mem_reverse, List.mem_filter] at hm1
        have hm0 : m.1 ≠ 0 := of_decide_eq_true hm1.2
        have hze : -(m.1)⁻¹ = z := congrArg Prod.fst hm2
        have hinv : -z⁻¹ = m.1 := by rw [← hze, inv_neg, neg_neg, inv_inv]
        exact ⟨⟨m.2, hinv ▸ hm1.1⟩, hinv.symm ▸ hm0⟩
    have := hat s.opp (hmem x hx) (hmem y hy)
    have hx0 : x ≠ 0 := hx.2
    have hy0 : y ≠ 0 := hy.2
    have hinv_eq : x⁻¹ = y⁻¹ := by linarith
    exact inv_injective hinv_eq
  -- Prove `GoodX k w x` a.e. under `chordal k w.check` AND a.e. under `reverseLaw (chordal k w)`!
  have h1 : ∀ᵐ x ∂chordal k w.check, GoodX k w x := by
    have hhold := ae_holder_of_legal hk' hchk_leg .right
    have hC0 : ∀ᵐ x ∂chordal k w.check,
        (w.check.cum .right 0 < avoid k →
          ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), x.run t ∈ Side.right.physicalRay) ∧
        (¬ w.check.cum .right 0 < avoid k → ∃ δ : ℝ, 0 < δ ∧ Disjoint x.realTrace (Ioo 0 δ)) := by
      by_cases hc0 : w.check.cum .right 0 < avoid k
      · filter_upwards [IGBlueprint.Lib.N6_2Germ.n6_2_full k w.check .right hk' (N5_2.ready_of_legal hchk_leg) hc0] with x hx
        exact ⟨fun _ => hx, fun h => (h hc0).elim⟩
      · have hge : avoid k ≤ w.check.cum .right 0 := not_lt.1 hc0
        -- Find `δ > 0` below all nonzero right marks of `w.check`, so `w.check.cum .right = w.check.cum .right 0 ≥ avoid k` on `(0, δ)`!
        obtain ⟨δ, hδ, hδ_no⟩ : ∃ δ > 0, ∀ m ∈ w.check.right, m.1 ≠ 0 → δ < |m.1| := by
          cases hsep : sepMark w.check .right with
          | none =>
            refine ⟨1, one_pos, fun m hm hm0 => ?_⟩
            exact (Set.eq_empty_iff_forall_notMem.1 (sepMark_eq_none_iff.1 hsep) m.1 ⟨⟨m.2, hm⟩, hm0⟩).elim
          | some x0 =>
            have hx0 := sepMark_mem hsep
            have hx0_pos : 0 < x0 := lt_of_le_of_ne (N14_1.right_nonneg hchk_leg.1 hx0.1.choose_spec) (Ne.symm hx0.2)
            refine ⟨x0 / 2, by positivity, fun m hm hm0 => ?_⟩
            have hm_eq : m.1 = x0 := hchk_at .right ⟨⟨m.2, hm⟩, hm0⟩ hx0
            rw [hm_eq, abs_of_pos hx0_pos]; linarith
        have hopen : OpenReading w.check .right (Ioo 0 δ) (w.check.cum .right 0) := by
          refine ⟨isOpen_Ioo, isConnected_Ioo hδ, fun x hx => by show 0 < (1 : ℝ) * x; linarith [hx.1], fun x hx => ?_⟩
          rw [abs_of_pos hx.1, N14_1.cum_list', N14_1.cum_list']
          congr 1; refine List.map_congr_left fun m hm => ?_
          by_cases hm0 : m.1 = 0
          · simp [hm0, hx.1.le]
          · have hgt := hδ_no m hm hm0
            rw [if_neg (by linarith [hx.2]), if_neg (by linarith [abs_pos.2 hm0])]
        filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w.check .right (Ioo 0 δ) (w.check.cum .right 0) hk'
            (N5_2.ready_of_legal hchk_leg) hopen hge] with x hx
        exact ⟨fun h => (hc0 h).elim, fun _ => ⟨δ, hδ, hx⟩⟩
    have hCinf : ∀ᵐ x ∂chordal k w.check,
        (w.check.total .right < avoid k →
          ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (max 0 (1 - ε)) 1, x.run t ∈ Side.right.physicalRay) ∧
        (¬ w.check.total .right < avoid k → ∃ M : ℝ, 0 < M ∧ Disjoint x.realTrace (Ioi M)) := by
      by_cases hci : w.check.total .right < avoid k
      · filter_upwards [ae_cofinal_right_pole_of_chordal hk hchk_leg h63 hci] with x hx
        exact ⟨fun _ => hx, fun h => (h hci).elim⟩
      · have hge : avoid k ≤ w.check.total .right := not_lt.1 hci
        set M := (w.check.right.map fun m => |m.1|).sum + 1
        have hM : 0 < M := by
          have hs : 0 ≤ (w.check.right.map fun m => |m.1|).sum :=
            List.sum_nonneg fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
          linarith
        have hopen : OpenReading w.check .right (Ioi M) (w.check.total .right) := by
          refine ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by show 0 < (1 : ℝ) * x; linarith [hx.out], fun x hx => ?_⟩
          rw [abs_of_pos (hM.trans hx.out), N14_1.cum_list', N7_1H.total_eq]
          congr 1; refine List.map_congr_left fun m hm => if_pos ?_
          have hle := List.single_le_sum (l := w.check.right.map fun m' => |m'.1|)
            (fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
            |m.1| (List.mem_map.2 ⟨m, hm, rfl⟩)
          linarith [hx.out]
        filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w.check .right (Ioi M) (w.check.total .right) hk'
            (N5_2.ready_of_legal hchk_leg) hopen hge] with x hx
        exact ⟨fun h => (hci h).elim, fun _ => ⟨M, hM, hx⟩⟩
    have hNone : ∀ᵐ x ∂chordal k w.check,
        ¬ w.check.cum .right 0 < avoid k → ¬ w.check.total .right < avoid k →
          Disjoint x.trace Side.right.physicalRay := by
      by_cases hc0 : w.check.cum .right 0 < avoid k
      · exact Eventually.of_forall fun _ h => (h hc0).elim
      · by_cases hci : w.check.total .right < avoid k
        · exact Eventually.of_forall fun _ _ h => (h hci).elim
        · -- `w.check` has at most one nonzero right mark `x0`: `n5_1` on `(0, x0)` and `(x0, ∞)` + missing `x0`!
          cases hsep : sepMark w.check .right with
          | none =>
            have hopen : OpenReading w.check .right (Ioi 0) (w.check.cum .right 0) := by
              refine ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by show 0 < (1 : ℝ) * x; linarith [hx.out], fun x hx => ?_⟩
              rw [abs_of_pos hx.out, N14_1.cum_list', N14_1.cum_list']
              congr 1; refine List.map_congr_left fun m hm => ?_
              have hm0 : m.1 = 0 := by
                by_contra hne
                exact Set.eq_empty_iff_forall_notMem.1 (sepMark_eq_none_iff.1 hsep) m.1 ⟨⟨m.2, hm⟩, hne⟩
              simp [hm0, hx.out.le]
            filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w.check .right (Ioi 0) (w.check.cum .right 0) hk'
                (N5_2.ready_of_legal hchk_leg) hopen (not_lt.1 hc0)] with x hx _ _
            rw [Set.disjoint_left]; rintro _ hz ⟨t, ht, rfl⟩
            exact Set.disjoint_left.1 hx hz (show (0 : ℝ) < t by change 0 < (1 : ℝ) * t at ht; linarith)
          | some x0 =>
            have hx0 := sepMark_mem hsep
            have hx0_pos : 0 < x0 := lt_of_le_of_ne (N14_1.right_nonneg hchk_leg.1 hx0.1.choose_spec) (Ne.symm hx0.2)
            have hopen1 : OpenReading w.check .right (Ioo 0 x0) (w.check.cum .right 0) := by
              refine ⟨isOpen_Ioo, isConnected_Ioo hx0_pos, fun x hx => by show 0 < (1 : ℝ) * x; linarith [hx.1], fun x hx => ?_⟩
              rw [abs_of_pos hx.1, N14_1.cum_list', N14_1.cum_list']
              congr 1; refine List.map_congr_left fun m hm => ?_
              by_cases hm0 : m.1 = 0
              · simp [hm0, hx.1.le]
              · have hme : m.1 = x0 := hchk_at .right ⟨⟨m.2, hm⟩, hm0⟩ hx0
                rw [hme, abs_of_pos hx0_pos, if_neg (not_le.2 hx.2), if_neg (not_le.2 hx0_pos)]
            have hopen2 : OpenReading w.check .right (Ioi x0) (w.check.total .right) := by
              refine ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by show 0 < (1 : ℝ) * x; linarith [hx.out], fun x hx => ?_⟩
              rw [abs_of_pos (hx0_pos.trans hx.out), N14_1.cum_list', N7_1H.total_eq]
              congr 1; refine List.map_congr_left fun m hm => ?_
              by_cases hm0 : m.1 = 0
              · rw [if_pos (by rw [hm0, abs_zero]; linarith [hx0_pos.trans hx.out])]
              · have hme : m.1 = x0 := hchk_at .right ⟨⟨m.2, hm⟩, hm0⟩ hx0
                rw [if_pos (by rw [hme, abs_of_pos hx0_pos]; exact hx.out.le)]
            filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w.check .right (Ioo 0 x0) (w.check.cum .right 0) hk'
                (N5_2.ready_of_legal hchk_leg) hopen1 (not_lt.1 hc0),
              IGBlueprint.Lib.N5_1Full.n5_1_full k w.check .right (Ioi x0) (w.check.total .right) hk'
                (N5_2.ready_of_legal hchk_leg) hopen2 (not_lt.1 hci),
              hhold] with x hx1 hx2 hxh _ _
            rw [Set.disjoint_left]; rintro _ hz ⟨t, ht, rfl⟩
            have ht_pos : 0 < t := by have : (0 : ℝ) < (1 : ℝ) * t := ht; linarith
            rcases lt_trichotomy t x0 with hlt | rfl | hgt
            · exact Set.disjoint_left.1 hx1 hz ⟨ht_pos, hlt⟩
            · exact Set.disjoint_left.1 hxh.2.2.2 hx0 hz
            · exact Set.disjoint_left.1 hx2 hz hgt
    filter_upwards [hhold, hC0, hCinf, hNone] with x hx h0 hi hn
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, h0.1, h0.2, hi.1, hi.2, hn⟩
  -- Prove `GoodX k w x` a.e. under `reverseLaw (chordal k w)` (pushing forward through `changeEnds`!).
  have h2 : ∀ᵐ x ∂reverseLaw (chordal k w), GoodX k w x := by
    have hcum_r0 : w.check.cum .right 0 = w.total .left := cum_zero_check_right w
    have htot_r : w.check.total .right = w.cum .left 0 := total_check_right w
    -- Under `y ~ chordal k w`, `x = changeEnds y`:
    -- * `x.Simple ∧ halfChord x ∧ noRealInterval x .right` and missing `w.check.sites .right \ {0}` follow from `Holder y .left w`!
    -- * `w.total .left < avoid k` ↔ `y` has cofinal `.left.physicalRay` visits at `pole` (mirror of `ae_cofinal_right_pole_of_chordal`!) ↔ `x` has cofinal `.right.physicalRay` visits at `0`!
    -- * `w.cum .left 0 < avoid k` ↔ `y` has cofinal `.left.physicalRay` visits at `0` (`n6_2`!) ↔ `x` has cofinal `.right.physicalRay` visits at `pole`!
    -- * `¬ C0`, `¬ Cinf`, and `¬ C0 ∧ ¬ Cinf` follow directly from `n5_1` on `chordal k w` at `.left`, pushed through `exchange`!
    have hhold_y := ae_holder_of_legal hk' hw .left
    have hy_cof_0 : ∀ᵐ y ∂chordal k w, w.cum .left 0 < avoid k →
        ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), y.run t ∈ Side.left.physicalRay := by
      by_cases hc : w.cum .left 0 < avoid k
      · exact (IGBlueprint.Lib.N6_2Germ.n6_2_full k w .left hk' (N5_2.ready_of_legal hw) hc).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hc h).elim
    have hy_cof_p : ∀ᵐ y ∂chordal k w, w.total .left < avoid k →
        ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (max 0 (1 - ε)) 1, y.run t ∈ Side.left.physicalRay := by
      by_cases hc : w.total .left < avoid k
      · -- Mirror `w` to `w.swap` and apply `ae_cofinal_right_pole_of_chordal`!
        have hw_sw : w.swap.legal := by
          refine ⟨N15_3.ordered_swap hw.1, fun s r hr => ?_⟩
          cases s with
          | right => rw [N15_3.cum_swap_right]; exact hw.2 .left r hr
          | left =>
            have h1 : w.swap.cum .left r = w.cum .right r := by
              rw [N14_1.cum_list', N14_1.cum_list']; show ((w.right.map _).map _).sum = _; rw [List.map_map]
              congr 1; refine List.map_congr_left fun m _ => by simp
            rw [h1]; exact hw.2 .right r hr
        have htot_sw : w.swap.total .right < avoid k := by
          have : w.swap.total .right = w.total .left := by
            rw [N7_1H.total_eq, N7_1H.total_eq]; show ((w.left.map _).map _).sum = _; rw [List.map_map]; rfl
          rwa [this]
        have hcof_sw := ae_cofinal_right_pole_of_chordal hk hw_sw h63 htot_sw
        rw [N15_3.chordal_swap hk.1 hw.1, ← N1_1.map_eq_cmap' N1_1.iso_mirror] at hcof_sw
        have hmir_m : Measurable (fun c : Curve => c.map mirror) :=
          (N17_2Chart.continuous_mapCurve N1_1.iso_mirror.continuous).measurable
        filter_upwards [ae_of_ae_map hmir_m.aemeasurable hcof_sw] with y hy _ ε hε
        obtain ⟨t, ht, htr⟩ := hy ε hε
        refine ⟨t, ht, ?_⟩
        rw [N1_1.map_eq_cmap N1_1.iso_mirror] at htr
        have htI : t ∈ unitInterval := ⟨(le_max_left 0 (1 - ε)).trans ht.1.le, ht.2.le⟩
        have hrun := N1_3.run_cmap N1_1.iso_mirror y t
        rw [hrun] at htr
        obtain ⟨x0, hx0, hx0e⟩ := htr
        have := congrArg mirror hx0e
        rw [N1_1.mirror_mirror, mirror_realPt] at this
        exact ⟨-x0, by have : (0 : ℝ) < (1 : ℝ) * x0 := hx0; show 0 < (-1 : ℝ) * (-x0); linarith, this⟩
      · exact Eventually.of_forall fun _ h => (hc h).elim
    have hy_prot_p : ∀ᵐ y ∂chordal k w, ¬ w.total .left < avoid k →
        ∃ M : ℝ, 0 < M ∧ Disjoint y.realTrace (Iio (-M)) := by
      by_cases hc : w.total .left < avoid k
      · exact Eventually.of_forall fun _ h => (h hc).elim
      · set M := (w.left.map fun m => |m.1|).sum + 1
        have hM : 0 < M := by
          have hs : 0 ≤ (w.left.map fun m => |m.1|).sum :=
            List.sum_nonneg fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
          linarith
        have hopen : OpenReading w .left (Iio (-M)) (w.total .left) := by
          refine ⟨isOpen_Iio, isConnected_Iio, fun x hx => by show 0 < (-1 : ℝ) * x; linarith [hx.out], fun x hx => ?_⟩
          rw [abs_of_neg (by linarith [hx.out]), N14_1.cum_list', N7_1H.total_eq]
          congr 1; refine List.map_congr_left fun m hm => if_pos ?_
          have hle := List.single_le_sum (l := w.left.map fun m' => |m'.1|)
            (fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
            |m.1| (List.mem_map.2 ⟨m, hm, rfl⟩)
          linarith [hx.out]
        filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w .left (Iio (-M)) (w.total .left) hk'
            (N5_2.ready_of_legal hw) hopen (not_lt.1 hc)] with y hy _
        exact ⟨M, hM, hy⟩
    have hy_prot_0 : ∀ᵐ y ∂chordal k w, ¬ w.cum .left 0 < avoid k →
        ∃ δ : ℝ, 0 < δ ∧ Disjoint y.realTrace (Ioo (-δ) 0) := by
      by_cases hc : w.cum .left 0 < avoid k
      · exact Eventually.of_forall fun _ h => (h hc).elim
      · obtain ⟨δ, hδ, hδ_no⟩ : ∃ δ > 0, ∀ m ∈ w.left, m.1 ≠ 0 → δ < |m.1| := by
          cases hsep : sepMark w .left with
          | none =>
            refine ⟨1, one_pos, fun m hm hm0 => ?_⟩
            exact (Set.eq_empty_iff_forall_notMem.1 (sepMark_eq_none_iff.1 hsep) m.1 ⟨⟨m.2, hm⟩, hm0⟩).elim
          | some x0 =>
            have hx0 := sepMark_mem hsep
            have hx0_neg : x0 < 0 := lt_of_le_of_ne (N14_1.left_nonpos hw.1 hx0.1.choose_spec) hx0.2
            refine ⟨-x0 / 2, by linarith, fun m hm hm0 => ?_⟩
            have hm_eq : m.1 = x0 := hat .left ⟨⟨m.2, hm⟩, hm0⟩ hx0
            rw [hm_eq, abs_of_neg hx0_neg]; linarith
        have hopen : OpenReading w .left (Ioo (-δ) 0) (w.cum .left 0) := by
          refine ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => by show 0 < (-1 : ℝ) * x; linarith [hx.2], fun x hx => ?_⟩
          rw [abs_of_neg hx.2, N14_1.cum_list', N14_1.cum_list']
          congr 1; refine List.map_congr_left fun m hm => ?_
          by_cases hm0 : m.1 = 0
          · simp [hm0, show 0 ≤ -x by linarith [hx.2]]
          · have hgt := hδ_no m hm hm0
            rw [if_neg (by linarith [hx.1]), if_neg (by linarith [abs_pos.2 hm0])]
        filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w .left (Ioo (-δ) 0) (w.cum .left 0) hk'
            (N5_2.ready_of_legal hw) hopen (not_lt.1 hc)] with y hy _
        exact ⟨δ, hδ, hy⟩
    have hy_none : ∀ᵐ y ∂chordal k w, ¬ w.total .left < avoid k → ¬ w.cum .left 0 < avoid k →
        Disjoint y.trace Side.left.physicalRay := by
      by_cases hc1 : w.total .left < avoid k
      · exact Eventually.of_forall fun _ h => (h hc1).elim
      · by_cases hc2 : w.cum .left 0 < avoid k
        · exact Eventually.of_forall fun _ _ h => (h hc2).elim
        · cases hsep : sepMark w .left with
          | none =>
            have hopen : OpenReading w .left (Iio 0) (w.cum .left 0) := by
              refine ⟨isOpen_Iio, isConnected_Iio, fun x hx => by show 0 < (-1 : ℝ) * x; linarith [hx.out], fun x hx => ?_⟩
              rw [abs_of_neg hx.out, N14_1.cum_list', N14_1.cum_list']
              congr 1; refine List.map_congr_left fun m hm => ?_
              have hm0 : m.1 = 0 := by
                by_contra hne
                exact Set.eq_empty_iff_forall_notMem.1 (sepMark_eq_none_iff.1 hsep) m.1 ⟨⟨m.2, hm⟩, hne⟩
              simp [hm0, show 0 ≤ -x by linarith [hx.out]]
            filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w .left (Iio 0) (w.cum .left 0) hk'
                (N5_2.ready_of_legal hw) hopen (not_lt.1 hc2)] with y hy _ _
            rw [Set.disjoint_left]; rintro _ hz ⟨t, ht, rfl⟩
            exact Set.disjoint_left.1 hy hz (show t < (0 : ℝ) by change 0 < (-1 : ℝ) * t at ht; linarith)
          | some x0 =>
            have hx0 := sepMark_mem hsep
            have hx0_neg : x0 < 0 := lt_of_le_of_ne (N14_1.left_nonpos hw.1 hx0.1.choose_spec) hx0.2
            have hopen1 : OpenReading w .left (Ioo x0 0) (w.cum .left 0) := by
              refine ⟨isOpen_Ioo, isConnected_Ioo hx0_neg, fun x hx => by show 0 < (-1 : ℝ) * x; linarith [hx.2], fun x hx => ?_⟩
              rw [abs_of_neg hx.2, N14_1.cum_list', N14_1.cum_list']
              congr 1; refine List.map_congr_left fun m hm => ?_
              by_cases hm0 : m.1 = 0
              · simp [hm0, show 0 ≤ -x by linarith [hx.2]]
              · have hme : m.1 = x0 := hat .left ⟨⟨m.2, hm⟩, hm0⟩ hx0
                rw [hme, abs_of_neg hx0_neg, if_neg (by linarith [hx.1]), if_neg (by linarith)]
            have hopen2 : OpenReading w .left (Iio x0) (w.total .left) := by
              refine ⟨isOpen_Iio, isConnected_Iio, fun x hx => by show 0 < (-1 : ℝ) * x; linarith [hx.out], fun x hx => ?_⟩
              rw [abs_of_neg (hx.out.trans hx0_neg), N14_1.cum_list', N7_1H.total_eq]
              congr 1; refine List.map_congr_left fun m hm => ?_
              by_cases hm0 : m.1 = 0
              · rw [if_pos (by rw [hm0, abs_zero]; linarith [hx.out.trans hx0_neg])]
              · have hme : m.1 = x0 := hat .left ⟨⟨m.2, hm⟩, hm0⟩ hx0
                rw [if_pos (by rw [hme, abs_of_neg hx0_neg]; linarith [hx.out])]
            filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w .left (Ioo x0 0) (w.cum .left 0) hk'
                (N5_2.ready_of_legal hw) hopen1 (not_lt.1 hc2),
              IGBlueprint.Lib.N5_1Full.n5_1_full k w .left (Iio x0) (w.total .left) hk'
                (N5_2.ready_of_legal hw) hopen2 (not_lt.1 hc1),
              hhold_y] with y hy1 hy2 hyh _ _
            rw [Set.disjoint_left]; rintro _ hz ⟨t, ht, rfl⟩
            have ht_neg : t < 0 := by have : (0 : ℝ) < (-1 : ℝ) * t := ht; linarith
            rcases lt_trichotomy t x0 with hlt | rfl | hgt
            · exact Set.disjoint_left.1 hy2 hz hlt
            · exact Set.disjoint_left.1 hyh.2.2.2 hx0 hz
            · exact Set.disjoint_left.1 hy1 hz ⟨hgt, ht_neg⟩
    refine N1_1.ae_map_invol N17_2Rev.measurable_changeEnds changeEnds_changeEnds ?_
    filter_upwards [hhold_y, hy_cof_0, hy_cof_p, hy_prot_p, hy_prot_0, hy_none]
      with y hy hcof0 hcofp hprotp hprot0 hynone
    -- Translate each property of `y` across `x = changeEnds y`!
    refine ⟨N6_6Pocket.simple_changeEnds hy.1, halfChord_changeEnds hy.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `noRealInterval (changeEnds y) .right` from `noRealInterval y .left`:
      unfold noRealInterval; by_contra hne
      obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
      rw [mem_interior] at hz; obtain ⟨U, hUsub, hUo, hzU⟩ := hz
      have hz0 : z ≠ 0 := by rintro rfl; have := (hUsub hzU).2; simp [Side.ray] at this
      obtain ⟨V, hVsub, hVo, hVmem⟩ := _root_.mem_nhds_iff.1
        (((continuousAt_id.inv₀ (neg_ne_zero.2 (inv_ne_zero hz0))).neg) (hUo.mem_nhds (by simp [hzU])))
      have hVray : V ∩ Side.left.ray ⊆ y.realTrace ∩ Side.left.ray := by
        rintro t ⟨htV, htray⟩
        have ht0 : t ≠ 0 := by rintro rfl; simp [Side.ray] at htray
        refine ⟨?_, htray⟩
        have h1 : realPt (-t⁻¹) ∈ (changeEnds y).trace := (hUsub (hVsub htV)).1
        rw [N6_6Pocket.trace_changeEnds] at h1; obtain ⟨w0, hw0, hwe⟩ := h1
        have := congrArg exchange hwe
        rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero ht0))] at this
        have hinv : -(-t⁻¹)⁻¹ = t := by field_simp [ht0]
        rw [hinv] at this
        change realPt t ∈ y.trace; exact this ▸ hw0
      have hmem_ray : -z⁻¹ ∈ Side.left.ray := by
        have : (0 : ℝ) < (1 : ℝ) * z := (hUsub hzU).2
        show 0 < (-1 : ℝ) * (-z⁻¹); rw [neg_one_mul, neg_neg, inv_pos]; linarith
      have hint := interior_maximal hVray (hVo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id)))
        ⟨hVmem, hmem_ray⟩
      rw [show interior (y.realTrace ∩ Side.left.ray) = ∅ from hy.2.2.1] at hint; exact hint
    · -- `Disjoint (w.check.sites .right \ {0}) (changeEnds y).realTrace`:
      rw [Set.disjoint_left]
      rintro z ⟨⟨b', hm⟩, hz0⟩ hmem
      change (z, b') ∈ w.checkSide .left at hm
      unfold Word.checkSide at hm; simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | hm
      · exact hz0 rfl
      · rw [List.mem_map] at hm; obtain ⟨m, hm1, hm2⟩ := hm
        rw [List.mem_reverse, List.mem_filter] at hm1
        have hm0 : m.1 ≠ 0 := of_decide_eq_true hm1.2
        have hze : -(m.1)⁻¹ = z := congrArg Prod.fst hm2
        rw [Curve.realTrace, mem_preimage, N6_6Pocket.trace_changeEnds] at hmem; obtain ⟨w0, hw0, hwe⟩ := hmem
        have := congrArg exchange hwe
        rw [N3_2.exchange_exchange, ← hze, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))] at this
        have hinv : -(-(m.1)⁻¹)⁻¹ = m.1 := by field_simp [hm0]
        exact Set.disjoint_left.1 hy.2.2.2 ⟨⟨m.2, hm1.1⟩, hm0⟩ (by change realPt m.1 ∈ y.trace; rw [← hinv, ← this]; exact hw0)
    · -- `C0` -> cofinal right visits of `changeEnds y` at `0` (from `hcofp` on `y`!):
      rw [hcum_r0]; intro hc ε hε
      -- By continuity of `changeEnds y` at `0` (`(changeEnds y).run 0 = pt 0`) and `changeEnds y = (y.rev).map exchange`,
      -- `y.run t ∈ Side.left.physicalRay` for `t` arbitrarily close to `1` yields `s` arbitrarily close to `0` with `(changeEnds y).run s ∈ Side.right.physicalRay`!
      have hnot0 : pt 0 ∉ ((changeEnds y).part (min (1 / 2) (ε / 2)) 1).trace := by
        rw [N15_1.trace_part _ (by positivity) (by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]) le_rfl]
        rintro ⟨s, hs, hse⟩
        have := (N6_6Pocket.simple_changeEnds hy.1) ⟨(by positivity : (0 : ℝ) ≤ min (1 / 2) (ε / 2)).trans hs.1, hs.2⟩
          unitInterval.zero_mem (hse.trans (halfChord_changeEnds hy.2.1).1.symm)
        linarith [hs.1, lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < ε / 2 by positivity)]
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((N4_1.isCompact_trace _).isClosed.isOpen_compl) (pt 0) hnot0
      -- Since `exchange (y.run 1) = exchange pole = pt 0`, pick `η > 0` so `exchange (y.run t) ∈ ball (pt 0) δ` for `t ∈ (1 - η, 1]`!
      have hcont_ey : Continuous (fun t : ℝ => exchange (y.run t)) :=
        N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run y)
      obtain ⟨η, hη, hη_ball⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.preimage hcont_ey) 1
        (by rw [mem_preimage, show y.run 1 = y.finish from rfl, hy.2.1.2.1, N7_1C.exchange_pole]; exact Metric.mem_ball_self hδ)
      obtain ⟨t, ht, htl⟩ := hcofp hc (η / 2) (by positivity)
      have ht_lo : 1 - η / 2 < t := lt_of_le_of_lt (le_max_right 0 (1 - η / 2)) ht.1
      have hmem_tr : exchange (y.run t) ∈ (changeEnds y).trace :=
        N6_6Pocket.trace_changeEnds _ ▸ ⟨y.run t, ⟨t, ⟨(le_max_left 0 (1 - η / 2)).trans ht.1.le, ht.2.le⟩, rfl⟩, rfl⟩
      obtain ⟨s, hsI, hse⟩ := hmem_tr
      have hs_pos : 0 < s := lt_of_le_of_ne hsI.1 (fun h0 => by
        have h1 : exchange (y.run t) = pt 0 := hse.symm.trans (h0 ▸ (halfChord_changeEnds hy.2.1).1)
        have h2 : y.run t = pole := N7_1C.exchange_injective (h1.trans N7_1C.exchange_pole.symm)
        exact ht.2.ne (hy.1 ⟨(le_max_left 0 (1 - η / 2)).trans ht.1.le, ht.2.le⟩ unitInterval.one_mem (h2.trans hy.2.1.2.1.symm)))
      have hs_lt : s < min (1 / 2) (ε / 2) := by
        by_contra hge; push_neg at hge
        have hmt : exchange (y.run t) ∈ ((changeEnds y).part (min (1 / 2) (ε / 2)) 1).trace := by
          rw [N15_1.trace_part _ (by positivity) (by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]) le_rfl]
          exact ⟨s, ⟨hge, hsI.2⟩, hse⟩
        have ht_in : t ∈ Metric.ball (1 : ℝ) η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht.2)]; linarith
        exact hball (hη_ball ht_in) hmt
      refine ⟨s, ⟨hs_pos, lt_of_lt_of_le hs_lt (le_min (by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]) (by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]))⟩, ?_⟩
      obtain ⟨x0, hx0, hx0e⟩ := htl
      have hx0_neg : x0 < 0 := by have : (0 : ℝ) < (-1 : ℝ) * x0 := hx0; linarith
      rw [hse, ← hx0e, exchange_realPt hx0_neg.ne]
      exact ⟨-x0⁻¹, by show 0 < (1 : ℝ) * (-x0⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; exact hx0_neg, rfl⟩
    · -- `¬ C0` -> `changeEnds y` misses `(0, M⁻¹)` (from `hprotp` on `y`!):
      rw [hcum_r0]; intro hc
      obtain ⟨M, hM, hdisj⟩ := hprotp hc
      refine ⟨M⁻¹, inv_pos.2 hM, Set.disjoint_left.2 fun t ht htI => ?_⟩
      rw [Curve.realTrace, mem_preimage, N6_6Pocket.trace_changeEnds] at ht
      obtain ⟨w0, hw0, hwe⟩ := ht
      have hw0_eq : w0 = realPt (-t⁻¹) := by
        have := congrArg exchange hwe
        rw [N3_2.exchange_exchange, exchange_realPt htI.1.ne'] at this; exact this
      exact Set.disjoint_left.1 hdisj (hw0_eq ▸ hw0) (by
        show -t⁻¹ < -M
        have := (inv_lt_inv₀ (inv_pos.2 hM) htI.1).2 htI.2; rw [inv_inv] at this; linarith)
    · -- `Cinf` -> cofinal right visits of `changeEnds y` at `pole` (from `hcof0` on `y`!):
      rw [htot_r]; intro hc ε hε
      have hnot1 : pole ∉ ((changeEnds y).part 0 (max (1 / 2) (1 - ε / 2))).trace := by
        rw [N15_1.trace_part _ le_rfl (by linarith [le_max_left (1 / 2 : ℝ) (1 - ε / 2)]) (max_le (by norm_num) (by linarith))]
        rintro ⟨s, hs, hse⟩
        have := (N6_6Pocket.simple_changeEnds hy.1) ⟨hs.1, hs.2.trans (max_le (by norm_num) (by linarith))⟩
          unitInterval.one_mem (hse.trans (halfChord_changeEnds hy.2.1).2.1.symm)
        linarith [hs.2, max_lt (show (1 / 2 : ℝ) < 1 by norm_num) (show 1 - ε / 2 < 1 by linarith)]
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((N4_1.isCompact_trace _).isClosed.isOpen_compl) pole hnot1
      have hcont_ey : Continuous (fun t : ℝ => exchange (y.run t)) :=
        N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run y)
      obtain ⟨η, hη, hη_ball⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.preimage hcont_ey) 0
        (by rw [mem_preimage, show y.run 0 = y.start from rfl, hy.2.1.1, N7_1C.exchange_zero]; exact Metric.mem_ball_self hδ)
      obtain ⟨t, ht, htl⟩ := hcof0 hc (η / 2) (by positivity)
      have hmem_tr : exchange (y.run t) ∈ (changeEnds y).trace :=
        N6_6Pocket.trace_changeEnds _ ▸ ⟨y.run t, ⟨t, ⟨ht.1.le, ht.2.le.trans (min_le_left 1 (η / 2))⟩, rfl⟩, rfl⟩
      obtain ⟨s, hsI, hse⟩ := hmem_tr
      have hs_lt1 : s < 1 := lt_of_le_of_ne hsI.2 (fun h1 => by
        have h2 : exchange (y.run t) = pole := hse.symm.trans (h1 ▸ (halfChord_changeEnds hy.2.1).2.1)
        have h3 : y.run t = pt 0 := N7_1C.exchange_injective (h2.trans N7_1C.exchange_zero.symm)
        exact ht.1.ne' (hy.1 ⟨ht.1.le, ht.2.le.trans (min_le_left 1 (η / 2))⟩ unitInterval.zero_mem (h3.trans hy.2.1.1.symm)))
      have hs_gt : max (1 / 2) (1 - ε / 2) < s := by
        by_contra hle; push_neg at hle
        have hmt : exchange (y.run t) ∈ ((changeEnds y).part 0 (max (1 / 2) (1 - ε / 2))).trace := by
          rw [N15_1.trace_part _ le_rfl (by linarith [le_max_left (1 / 2 : ℝ) (1 - ε / 2)]) (max_le (by norm_num) (by linarith))]
          exact ⟨s, ⟨hsI.1, hle⟩, hse⟩
        have ht_in : t ∈ Metric.ball (0 : ℝ) η := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
          linarith [ht.2.trans_le (min_le_right 1 (η / 2))]
        exact hball (hη_ball ht_in) hmt
      refine ⟨s, ⟨lt_of_le_of_lt (max_le_max (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)) hs_gt, hs_lt1⟩, ?_⟩
      obtain ⟨x0, hx0, hx0e⟩ := htl
      have hx0_neg : x0 < 0 := by have : (0 : ℝ) < (-1 : ℝ) * x0 := hx0; linarith
      rw [hse, ← hx0e, exchange_realPt hx0_neg.ne]
      exact ⟨-x0⁻¹, by show 0 < (1 : ℝ) * (-x0⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; exact hx0_neg, rfl⟩
    · -- `¬ Cinf` -> `changeEnds y` misses `(δ⁻¹, ∞)` (from `hprot0` on `y`!):
      rw [htot_r]; intro hc
      obtain ⟨δ, hδ, hdisj⟩ := hprot0 hc
      refine ⟨δ⁻¹, inv_pos.2 hδ, Set.disjoint_left.2 fun t ht htI => ?_⟩
      rw [Curve.realTrace, mem_preimage, N6_6Pocket.trace_changeEnds] at ht
      obtain ⟨w0, hw0, hwe⟩ := ht
      have ht_pos : 0 < t := (inv_pos.2 hδ).trans htI
      have hw0_eq : w0 = realPt (-t⁻¹) := by
        have := congrArg exchange hwe
        rw [N3_2.exchange_exchange, exchange_realPt ht_pos.ne'] at this; exact this
      exact Set.disjoint_left.1 hdisj (hw0_eq ▸ hw0) ⟨by
        have := (inv_lt_inv₀ ht_pos (inv_pos.2 hδ)).2 htI; rw [inv_inv] at this; linarith,
        by linarith [inv_pos.2 ht_pos]⟩
    · -- `¬ C0 ∧ ¬ Cinf` -> `changeEnds y` misses ALL of `Side.right.physicalRay`!
      rw [hcum_r0, htot_r]; intro hc1 hc2
      have hd := hynone hc1 hc2
      rw [Set.disjoint_left]; rintro _ hz ⟨t, ht, rfl⟩
      rw [N6_6Pocket.trace_changeEnds] at hz; obtain ⟨w0, hw0, hwe⟩ := hz
      have ht_pos : 0 < t := by have : (0 : ℝ) < (1 : ℝ) * t := ht; linarith
      have hw0_eq : w0 = realPt (-t⁻¹) := by
        have := congrArg exchange hwe
        rw [N3_2.exchange_exchange, exchange_realPt ht_pos.ne'] at this; exact this
      exact Set.disjoint_left.1 hd hw0 ⟨-t⁻¹, by show 0 < (-1 : ℝ) * (-t⁻¹); rw [neg_one_mul, neg_neg, inv_pos]; exact ht_pos, hw0_eq.symm⟩
  -- Combine `h1` and `h2` under `(1 / 2) • (chordal k w.check + reverseLaw (chordal k w))`!
  rw [ae_iff, Measure.smul_apply, smul_eq_mul, Measure.add_apply, ae_iff.1 h1, ae_iff.1 h2, add_zero, mul_zero]

/-! ### Extracting disjoint shared end arcs from matching small `r`-stubs -/

theorem stub_eq_implies_end_arcs {x₁ x₂ : Curve}
    (hx₁ : x₁.Simple ∧ halfChord x₁) (hx₂ : x₂.Simple ∧ halfChord x₂)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < dist (pt 0 : Sph) pole / 3)
    (hstub0 : x₁.stub r = x₂.stub r) (hstub1 : x₁.rev.stub r = x₂.rev.stub r) :
    ∃ u₀ u₁ v₀ v₁ : ℝ, 0 < u₀ ∧ u₀ < u₁ ∧ u₁ < 1 ∧ 0 < v₀ ∧ v₀ < v₁ ∧ v₁ < 1 ∧
      x₁.part 0 u₀ = x₂.part 0 v₀ ∧ x₁.part u₁ 1 = x₂.part v₁ 1 := by
  -- Using spherical distance `sdist`: since `dist (pt 0) pole ≤ sdist (pt 0) pole`, `r < sdist (pt 0) pole / 3`,
  -- so `{z | sdist (pt 0) z ≤ r}` and `{z | sdist pole z ≤ r}` are disjoint!
  have hr_sdist : r < sdist (pt 0 : Sph) pole / 3 :=
    hr1.trans_le (div_le_div_of_nonneg_right (CurveBorel.dist_le_sdist _ _) (by norm_num))
  have hdisj_balls : Disjoint {z : Sph | sdist (pt 0) z ≤ r} {z : Sph | sdist pole z ≤ r} := by
    rw [Set.disjoint_left]; intro z h1 h2
    have htri := CurveBorel.sdist_triangle (pt 0) z pole
    rw [CurveBorel.sdist_comm z pole] at htri
    linarith [show sdist (pt 0) z ≤ r from h1, show sdist pole z ≤ r from h2]
  have hstub_sdist : ∀ (d : Curve) (x0 : Sph), d.start = x0 →
      (d.stub r).trace ⊆ {z : Sph | sdist x0 z ≤ r} := by
    intro d x0 hx0
    rw [N6_3.stub_eq, hx0, N15_1.trace_part d le_rfl (N4_1.firstTime_mem _ _).1 (N4_1.firstTime_mem _ _).2]
    set τ := d.firstTime (N6_3.outside x0 r)
    have hτ_pos : 0 < τ := by
      change 0 < d.firstTime (N6_3.outside x0 r)
      rw [← hx0]; exact N6_3.firstTime_outside_pos d hr0
    rintro _ ⟨t, ht, rfl⟩
    by_cases hlt : t < τ
    · have hnot : d.run t ∉ N6_3.outside x0 r := fun hmem =>
        (N4_1.firstTime_le ⟨ht.1, ht.2.trans (N4_1.firstTime_mem _ _).2⟩ hmem).not_gt hlt
      exact le_of_lt (lt_of_not_ge (by simpa [N6_3.outside_eq] using hnot))
    · have heq : t = τ := le_antisymm ht.2 (not_lt.1 hlt)
      rw [heq]
      have hcont_sd : Continuous (fun x : ℝ => sdist x0 (d.run x)) :=
        continuous_sdist_run d x0
      exact le_of_tendsto ((hcont_sd.continuousAt (x := τ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ))) (by
        filter_upwards [Ioo_mem_nhdsLT hτ_pos] with s hs
        have hnot : d.run s ∉ N6_3.outside x0 r := fun hmem =>
          (N4_1.firstTime_le ⟨hs.1.le, hs.2.le.trans (N4_1.firstTime_mem _ _).2⟩ hmem).not_gt hs.2
        rw [N6_3.outside_eq] at hnot; exact (not_le.1 hnot).le)
  have htau0 : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c),
      let u := c.firstTime (N6_3.outside (pt 0) r)
      0 < u ∧ u < 1 ∧ c.stub r = c.part 0 u ∧ (c.part 0 u).trace ⊆ {z : Sph | sdist (pt 0) z ≤ r} := by
    intro c hc u
    have h0_lt : 0 < u := by
      change 0 < c.firstTime (N6_3.outside (pt 0) r)
      rw [← hc.2.1]; exact N6_3.firstTime_outside_pos c hr0
    have h_lt1 : u < 1 := by
      have hopen : IsOpen ((fun t : ℝ => sdist (pt 0) (c.run t)) ⁻¹' Ioi r) :=
        isOpen_Ioi.preimage (CurveRepMeasurable.continuous_sdist.comp (continuous_const.prodMk (N17_2Window.continuous_run c)))
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 1 (by
        rw [mem_preimage, show c.run 1 = c.finish from rfl, hc.2.2.1, mem_Ioi]; linarith)
      set t1 := max (1 / 2) (1 - δ / 2)
      have ht1_lt : t1 < 1 := max_lt (by norm_num) (by linarith)
      have ht1_lo : 1 - δ / 2 ≤ t1 := le_max_right (1 / 2 : ℝ) (1 - δ / 2)
      have ht1_ball : t1 ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht1_lt)]; linarith
      have ht1_out : c.run t1 ∈ N6_3.outside (pt 0) r := by
        rw [N6_3.outside_eq]; exact le_of_lt (show r < sdist (pt 0) (c.run t1) from hball ht1_ball)
      exact lt_of_le_of_lt (N4_1.firstTime_le ⟨by linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2)], ht1_lt.le⟩ ht1_out) ht1_lt
    have hstub : c.stub r = c.part 0 u := by rw [N6_3.stub_eq, hc.2.1]
    exact ⟨h0_lt, h_lt1, hstub, hstub ▸ hstub_sdist c (pt 0) hc.2.1⟩
  have htau1 : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c),
      ∃ u₁ : ℝ, 0 < u₁ ∧ u₁ < 1 ∧ (c.part u₁ 1).rev = c.rev.stub r ∧
        (c.part u₁ 1).trace ⊆ {z : Sph | sdist pole z ≤ r} := by
    intro c hc
    have hrev_start : c.rev.start = pole := (N31_6.start_rev c).trans hc.2.2.1
    have hrev_fin : c.rev.finish = pt 0 := (N31_6.finish_rev c).trans hc.2.1
    set w := c.rev.firstTime (N6_3.outside pole r)
    have hw0 : 0 < w := by
      change 0 < c.rev.firstTime (N6_3.outside pole r)
      rw [← hrev_start]; exact N6_3.firstTime_outside_pos c.rev hr0
    have hw1 : w < 1 := by
      have hopen : IsOpen ((fun t : ℝ => sdist pole (c.rev.run t)) ⁻¹' Ioi r) :=
        isOpen_Ioi.preimage (CurveRepMeasurable.continuous_sdist.comp (continuous_const.prodMk (N17_2Window.continuous_run c.rev)))
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 1 (by
        rw [mem_preimage, show c.rev.run 1 = c.rev.finish from rfl, hrev_fin, mem_Ioi, CurveBorel.sdist_comm]; linarith)
      set t1 := max (1 / 2) (1 - δ / 2)
      have ht1_lt : t1 < 1 := max_lt (by norm_num) (by linarith)
      have ht1_lo : 1 - δ / 2 ≤ t1 := le_max_right (1 / 2 : ℝ) (1 - δ / 2)
      have ht1_ball : t1 ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht1_lt)]; linarith
      have ht1_out : c.rev.run t1 ∈ N6_3.outside pole r := by
        rw [N6_3.outside_eq]; exact le_of_lt (show r < sdist pole (c.rev.run t1) from hball ht1_ball)
      exact lt_of_le_of_lt (N4_1.firstTime_le ⟨by linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2)], ht1_lt.le⟩ ht1_out) ht1_lt
    -- Let `z_w := c.rev.run w ∈ c.trace`, and let `u₁ := c.firstTime {z_w}`!
    set z_w := c.rev.run w
    have hzw_tr : z_w ∈ c.trace := by
      have h1 : z_w ∈ c.rev.trace := N9_8.run_mem_trace c.rev w
      rw [N17_2Rev.rev_eq, N4_1.trace_ofRaw] at h1
      obtain ⟨u, hu⟩ := h1; exact hu ▸ N17_2Chart.rep_mem_trace c (unitInterval.symm u)
    obtain ⟨u₁, hu₁I, hu₁e⟩ := hzw_tr
    have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁I.1 fun h0 => by
      have h1 : c.rev.run w = c.rev.run 1 := hu₁e.symm.trans (by rw [← h0, show c.run 0 = c.start from rfl, hc.2.1, ← hrev_fin]; rfl)
      exact hw1.ne ((N14_1.simple_rev hc.1) ⟨hw0.le, hw1.le⟩ unitInterval.one_mem h1)
    have hu₁_lt1 : u₁ < 1 := lt_of_le_of_ne hu₁I.2 fun h1 => by
      have h2 : c.rev.run w = c.rev.run 0 := hu₁e.symm.trans (by rw [h1, show c.run 1 = c.finish from rfl, hc.2.2.1, ← hrev_start]; rfl)
      exact hw0.ne' ((N14_1.simple_rev hc.1) ⟨hw0.le, hw1.le⟩ unitInterval.zero_mem h2)
    -- Show `(c.part u₁ 1).trace = (c.rev.stub r).trace`!
    -- Both are the unique simple subarc of `c` from `z_w` to `pole`!
    have htr_eq : (c.part u₁ 1).trace = (c.rev.stub r).trace := by
      -- Map `u ↦ c.rev.run u` on `[0, w]` vs `t ↦ c.run t` on `[u₁, 1]` via `N6_4.retime`?
      -- Even simpler: `c.rev = Curve.ofRaw (N17_2Rev.revRaw c.rep)`!
      -- Use `StrongMarkov.part_ofRaw` on `p := N17_2Rev.revRaw c.rep`!
      set p := N17_2Rev.revRaw c.rep
      have hp_inj : Function.Injective p := fun a b h => by
        have := N7_1C.injective_rep hc.1 h
        simpa using congrArg unitInterval.symm this
      have hLp : 0 < Curve.clock p 1 := N4_5B.clock_pos hp_inj
      have hcrev : c.rev = Curve.ofRaw p := N17_2Rev.rev_eq c
      have hw_phr : w = StrongMarkov.phr p (1 - u₁) := by
        have hrun : c.rev.run (StrongMarkov.phr p (1 - u₁)) = z_w := by
          rw [hcrev, StrongMarkov.run_phr hLp (1 - u₁)]
          have h1u : 1 - u₁ ∈ unitInterval := ⟨by linarith [hu₁I.2], by linarith [hu₁I.1]⟩
          rw [projIcc_of_mem zero_le_one h1u]
          show c.rep (unitInterval.symm ⟨1 - u₁, h1u⟩) = z_w
          have hsym : unitInterval.symm ⟨1 - u₁, h1u⟩ = ⟨u₁, hu₁I⟩ := Subtype.ext (by simp)
          rw [hsym, ← N1_2.run_eq_rep, hu₁e]
        exact (N14_1.simple_rev hc.1) ⟨hw0.le, hw1.le⟩ (StrongMarkov.phr_mem p _) hrun.symm
      rw [N6_3.stub_eq, hrev_start, show c.rev.firstTime (N6_3.outside pole r) = w from rfl,
        hw_phr, ← StrongMarkov.phr_zero hLp, hcrev,
        StrongMarkov.part_ofRaw hLp unitInterval.zero_mem ⟨by linarith [hu₁I.2], by linarith [hu₁I.1]⟩ (by linarith [hu₁I.2])]
      have hcont : Continuous fun s : unitInterval => p (projIcc 0 1 zero_le_one (0 + (1 - u₁ - 0) * s)) :=
        p.continuous.comp (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))
      let qraw : RawCurve := ⟨_, hcont⟩
      rw [N17_2Chart.ofFun_eq (p := qraw) fun _ => rfl, N4_1.trace_ofRaw, N15_1.trace_part c hu₁I.1 hu₁I.2 le_rfl]
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩
        have h1t : (1 - t) / (1 - u₁) ∈ unitInterval :=
          ⟨div_nonneg (by linarith [ht.2]) (by linarith [hu₁_lt1]),
           (div_le_one (by linarith [hu₁_lt1])).2 (by linarith [ht.1])⟩
        refine ⟨⟨(1 - t) / (1 - u₁), h1t⟩, ?_⟩
        have hval : 0 + (1 - u₁ - 0) * ((1 - t) / (1 - u₁)) = 1 - t := by
          field_simp [(sub_pos.2 hu₁_lt1).ne']; ring
        have h1tm : 1 - t ∈ unitInterval := ⟨by linarith [ht.2], by linarith [ht.1, hu₁I.1]⟩
        show c.rep (unitInterval.symm (projIcc 0 1 zero_le_one (0 + (1 - u₁ - 0) * _))) = c.run t
        rw [hval, projIcc_of_mem zero_le_one h1tm]
        have hsym : unitInterval.symm ⟨1 - t, h1tm⟩ = ⟨t, ⟨hu₁I.1.trans ht.1, ht.2⟩⟩ := Subtype.ext (by simp)
        rw [hsym, ← N1_2.run_eq_rep]
      · rintro ⟨s, rfl⟩
        have hval : 0 + (1 - u₁ - 0) * (s : ℝ) ∈ unitInterval :=
          ⟨by nlinarith [s.2.1, hu₁I.2], by nlinarith [s.2.2, hu₁I.1]⟩
        have h1as : 1 - (0 + (1 - u₁ - 0) * (s : ℝ)) ∈ unitInterval := ⟨by nlinarith [s.2.2, hu₁I.2], by nlinarith [s.2.1, hu₁I.2]⟩
        refine ⟨1 - (0 + (1 - u₁ - 0) * (s : ℝ)), ⟨by nlinarith [s.2.2, hu₁I.2], by nlinarith [s.2.1, hu₁I.2]⟩, ?_⟩
        show c.run (1 - (0 + (1 - u₁ - 0) * s)) = c.rep (unitInterval.symm (projIcc 0 1 zero_le_one _))
        rw [projIcc_of_mem zero_le_one hval,
          show c.run (1 - (0 + (1 - u₁ - 0) * (s : ℝ))) = c.run (⟨1 - (0 + (1 - u₁ - 0) * (s : ℝ)), h1as⟩ : unitInterval) from rfl,
          N1_2.run_eq_rep]; rfl
    have hrev_eq : (c.part u₁ 1).rev = c.rev.stub r := by
      refine N6_4.eq_of_trace (N14_1.simple_rev (N4_5B.simple_part hc.1 hu₁I.1 hu₁_lt1 le_rfl))
        (by rw [N6_3.stub_eq, hrev_start]; exact N4_5B.simple_part (N14_1.simple_rev hc.1) le_rfl hw0 hw1.le)
        ?_ ?_ ?_
      · rw [N17_2Rev.rev_eq, N4_1.trace_ofRaw]
        have h1 : range (N17_2Rev.revRaw (c.part u₁ 1).rep) = (c.part u₁ 1).trace := by
          ext z; rw [N4_1.trace_eq_range]; constructor
          · rintro ⟨u, rfl⟩; exact ⟨unitInterval.symm u, rfl⟩
          · rintro ⟨u, rfl⟩; exact ⟨unitInterval.symm u, by simp [N17_2Rev.revRaw]⟩
        rw [h1, htr_eq]
      · rw [N31_6.start_rev, N1_1J.part_finish, show c.run 1 = c.finish from rfl, hc.2.2.1, N6_3.start_stub, hrev_start]
      · rw [N31_6.finish_rev, N1_1J.part_start, hu₁e, N6_3.stub_eq, hrev_start, N1_1J.part_finish]
    exact ⟨u₁, hu₁_pos, hu₁_lt1, hrev_eq, htr_eq ▸ hstub_sdist c.rev pole hrev_start⟩
  obtain ⟨hu00, hu01, hu0_eq, hu0_tr⟩ := htau0 x₁ hx₁
  obtain ⟨hv00, hv01, hv0_eq, hv0_tr⟩ := htau0 x₂ hx₂
  obtain ⟨u₁, hu10, hu11, hu1_eq, hu1_tr⟩ := htau1 x₁ hx₁
  obtain ⟨v₁, hv10, hv11, hv1_eq, hv1_tr⟩ := htau1 x₂ hx₂
  set u₀ := x₁.firstTime (N6_3.outside (pt 0) r)
  set v₀ := x₂.firstTime (N6_3.outside (pt 0) r)
  have hu01_lt : u₀ < u₁ := by
    by_contra hge; push_neg at hge
    have hmem1 : x₁.run u₁ ∈ (x₁.part 0 u₀).trace := by
      rw [N15_1.trace_part x₁ le_rfl hu00.le hu01.le]; exact ⟨u₁, ⟨hu10.le, hge⟩, rfl⟩
    have hmem2 : x₁.run u₁ ∈ (x₁.part u₁ 1).trace := by
      rw [N15_1.trace_part x₁ hu10.le hu11.le le_rfl]; exact ⟨u₁, ⟨le_rfl, hu11.le⟩, rfl⟩
    exact Set.disjoint_left.1 hdisj_balls (hu0_tr hmem1) (hu1_tr hmem2)
  have hv01_lt : v₀ < v₁ := by
    by_contra hge; push_neg at hge
    have hmem1 : x₂.run v₁ ∈ (x₂.part 0 v₀).trace := by
      rw [N15_1.trace_part x₂ le_rfl hv00.le hv01.le]; exact ⟨v₁, ⟨hv10.le, hge⟩, rfl⟩
    have hmem2 : x₂.run v₁ ∈ (x₂.part v₁ 1).trace := by
      rw [N15_1.trace_part x₂ hv10.le hv11.le le_rfl]; exact ⟨v₁, ⟨le_rfl, hv11.le⟩, rfl⟩
    exact Set.disjoint_left.1 hdisj_balls (hv0_tr hmem1) (hv1_tr hmem2)
  refine ⟨u₀, u₁, v₀, v₁, hu00, hu01_lt, hu11, hv00, hv01_lt, hv11,
    hu0_eq.symm.trans (hstub0.trans hv0_eq), ?_⟩
  have := congrArg Curve.rev (hu1_eq.trans (hstub1.trans hv1_eq.symm))
  rwa [rev_rev, rev_rev] at this

/-! ### Full-holder coupling into `SameEndsOff .left` when `C0 ∨ Cinf` -/

/-- Helper: splitting a countable `Measure.infinitePi L` across a predicate `P : ι → Prop`
gives the product of `Measure.infinitePi` on `{i // P i}` and `{i // ¬ P i}`. -/
theorem infinitePi_equiv_prod {ι : Type*} [Countable ι] {X : Type*} [MeasurableSpace X]
    (L : ι → Measure X) [∀ i, IsProbabilityMeasure (L i)] (P : ι → Prop) :
    ((Measure.infinitePi (fun i : {i // P i} => L i.1)).prod
      (Measure.infinitePi (fun j : {j // ¬ P j} => L j.1))).map
        (fun (p : ({i // P i} → X) × ({j // ¬ P j} → X)) i =>
          if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩) =
      Measure.infinitePi L := by
  let e : (ι → X) ≃ ({i // P i} → X) × ({i // ¬ P i} → X) :=
    { toFun := fun Y => (fun i => Y i.1, fun j => Y j.1)
      invFun := fun p i => if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun Y => by funext i; by_cases h : P i <;> simp [h]
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · simp [i.2] }
  change ((Measure.infinitePi (fun i : {i // P i} => L i.1)).prod
    (Measure.infinitePi (fun j : {j // ¬ P j} => L j.1))).map e.symm = Measure.infinitePi L
  have he_symm_m : Measurable e.symm :=
    measurable_pi_iff.2 fun i => by
      by_cases h : P i
      · simp only [e, Equiv.coe_fn_symm_mk, dif_pos h]; exact (measurable_pi_apply (⟨i, h⟩ : {i // P i})).comp measurable_fst
      · simp only [e, Equiv.coe_fn_symm_mk, dif_neg h]; exact (measurable_pi_apply (⟨i, h⟩ : {i // ¬ P i})).comp measurable_snd
  symm
  -- Direct uniqueness via `Measure.infinitePi_eq`: check all finite marginals!
  refine (Measure.isProjectiveLimit_infinitePi L).unique (fun s => ?_)
  -- For any finite set `s : Finset ι`, `((P1 × P2).map e.symm).map (s.restrict)` equals `Measure.pi (fun i : s => L i)`!
  have hs_m : Measurable (s.restrict : (ι → X) → (∀ i : s, X)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.1
  rw [Measure.map_map hs_m he_symm_m]
  -- Split `s` into `s1 := s.subtype P` and `s2 := s.subtype (¬ P ·)`.
  let s1 : Finset {i // P i} := s.subtype P
  let s2 : Finset {j // ¬ P j} := s.subtype (fun j => ¬ P j)
  let combine : ((∀ i : s1, X) × (∀ j : s2, X)) → (∀ i : s, X) := fun q i =>
    if h : P i.1 then q.1 ⟨⟨i.1, h⟩, Finset.mem_subtype.2 i.2⟩
    else q.2 ⟨⟨i.1, h⟩, Finset.mem_subtype.2 i.2⟩
  have hcomb_m : Measurable combine := measurable_pi_iff.2 fun i => by
    by_cases h : P i.1
    · simp only [combine, dif_pos h]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [combine, dif_neg h]; exact (measurable_pi_apply _).comp measurable_snd
  have hfac : s.restrict ∘ e.symm = combine ∘ Prod.map s1.restrict s2.restrict := by
    funext p; funext i; simp only [Function.comp_apply, Finset.restrict, e, combine, Prod.map]
    by_cases h : P i.1 <;> simp [h]
  rw [hfac, ← Measure.map_map hcomb_m ((measurable_pi_iff.2 fun i => measurable_pi_apply i.1).prodMap
    (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)),
    ← Measure.map_prod_map _ _ (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)
      (measurable_pi_iff.2 fun j => measurable_pi_apply j.1),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  symm; refine Measure.pi_eq fun (t : ∀ _ : s, Set X) ht => ?_
  rw [Measure.map_apply hcomb_m (MeasurableSet.univ_pi ht)]
  have hpre : combine ⁻¹' (Set.univ.pi t) =
      (Set.univ.pi fun i : s1 => t ⟨i.1.1, Finset.mem_subtype.1 i.2⟩) ×ˢ
      (Set.univ.pi fun j : s2 => t ⟨j.1.1, Finset.mem_subtype.1 j.2⟩) := by
    ext ⟨a, b⟩; simp only [mem_preimage, mem_univ_pi, mem_prod, combine]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have := h ⟨i.1.1, Finset.mem_subtype.1 i.2⟩
        rw [dif_pos i.1.2] at this; exact this
      · have := h ⟨j.1.1, Finset.mem_subtype.1 j.2⟩
        rw [dif_neg j.1.2] at this; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases h : P i.1
      · rw [dif_pos h]; exact h1 ⟨⟨i.1, h⟩, Finset.mem_subtype.2 i.2⟩
      · rw [dif_neg h]; exact h2 ⟨⟨i.1, h⟩, Finset.mem_subtype.2 i.2⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : s => P i.1)]
  congr 1
  · refine Finset.prod_bij (fun i _ => ⟨i.1.1, Finset.mem_subtype.1 i.2⟩)
      (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.1.2⟩)
      (fun a _ b _ hab => by
        cases a with | mk a1 ha1 => cases b with | mk b1 hb1 =>
        cases a1 with | mk a2 ha2 => cases b1 with | mk b2 hb2 =>
        simp only [Subtype.mk.injEq] at hab; subst hab; rfl)
      (fun j hj => ⟨⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_subtype.2 j.2⟩,
        Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.prod_bij (fun j _ => ⟨j.1.1, Finset.mem_subtype.1 j.2⟩)
      (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, j.1.2⟩)
      (fun a _ b _ hab => by
        cases a with | mk a1 ha1 => cases b with | mk b1 hb1 =>
        cases a1 with | mk a2 ha2 => cases b1 with | mk b2 hb2 =>
        simp only [Subtype.mk.injEq] at hab; subst hab; rfl)
      (fun j hj => ⟨⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_subtype.2 j.2⟩,
        Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ => rfl)

private theorem infinitePi_map_reindex {α β X : Type*} [Countable α] [Countable β]
    [MeasurableSpace X] (L₁ : α → Measure X) (L₂ : β → Measure X)
    [∀ i, IsProbabilityMeasure (L₁ i)] [∀ j, IsProbabilityMeasure (L₂ j)]
    (e : α ≃ β) (he : ∀ i, L₁ i = L₂ (e i)) :
    (Measure.infinitePi L₁).map (fun Y j => Y (e.symm j)) = Measure.infinitePi L₂ := by
  symm; refine (Measure.isProjectiveLimit_infinitePi L₂).unique fun s => ?_
  have hm : Measurable (fun Y : α → X => fun j : β => Y (e.symm j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e.symm j)
  have hres : Measurable (s.restrict : (β → X) → (∀ j : s, X)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [Measure.map_map hres hm]
  symm; refine Measure.pi_eq fun (t : (j : s) → Set X) ht => ?_
  set s' : Finset α := s.map e.symm.toEmbedding
  let t' : (i : s') → Set X := fun i => t ⟨e i.1, by
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 i.2; simpa [← hji] using hj⟩
  have hpre : (s.restrict ∘ fun Y j => Y (e.symm j)) ⁻¹' Set.univ.pi t =
      (s'.restrict : (α → X) → (∀ _ : s', X)) ⁻¹' Set.univ.pi t' := by
    ext Y; simp only [mem_preimage, Function.comp_apply, Finset.restrict, mem_univ_pi, t']
    exact ⟨fun h i => by obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 i.2; simpa [← hji] using h ⟨j, hj⟩,
      fun h j => by simpa using h ⟨e.symm j.1, Finset.mem_map.2 ⟨j.1, j.2, rfl⟩⟩⟩
  rw [Measure.map_apply (hres.comp hm) (MeasurableSet.univ_pi ht), hpre,
    ← Measure.map_apply (measurable_pi_iff.2 fun i => measurable_pi_apply i.1) (MeasurableSet.univ_pi (t := t') fun _ => ht _),
    Measure.infinitePi_map_restrict, Measure.pi_pi]
  exact Finset.prod_bij (fun i _ => ⟨e i.1, by obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 i.2; simpa [← hji] using hj⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => Subtype.ext (e.injective (congrArg Subtype.val hab)))
    (fun j _ => ⟨⟨e.symm j.1, Finset.mem_map.2 ⟨j.1, j.2, rfl⟩⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩)
    (fun i _ => by rw [he i.1])

private theorem infinitePi_3block_eq {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (L : ι → Measure X) [∀ i, IsProbabilityMeasure (L i)]
    (P : ι → Prop) (i0 : ι) (hi0 : ¬ P i0) :
    ((Measure.infinitePi fun i : {i // P i} => L i.1).prod
      ((L i0).prod (Measure.infinitePi fun i : {i // ¬ P i ∧ i ≠ i0} => L i.1))).map
        (fun (p : ({i // P i} → X) × X × ({i // ¬ P i ∧ i ≠ i0} → X)) i =>
          if h1 : P i then p.1 ⟨i, h1⟩ else if h2 : i = i0 then p.2.1 else p.2.2 ⟨i, h1, h2⟩) =
      Measure.infinitePi L := by
  let re_gen : ({i // P i} → X) × X × ({i // ¬ P i ∧ i ≠ i0} → X) → (ι → X) :=
    fun p i => if h1 : P i then p.1 ⟨i, h1⟩ else if h2 : i = i0 then p.2.1 else p.2.2 ⟨i, h1, h2⟩
  let f1 : ({i // P i} → X) × ({i // ¬ P i} → X) → (ι → X) :=
    fun p i => if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  let f2 : ({j : {i // ¬ P i} // j.1 = i0} → X) × ({j : {i // ¬ P i} // ¬ j.1 = i0} → X) → ({i // ¬ P i} → X) :=
    fun q j => if h : j.1 = i0 then q.1 ⟨j, h⟩ else q.2 ⟨j, h⟩
  let c0 : X → ({j : {i // ¬ P i} // j.1 = i0} → X) := fun x _ => x
  let e0 : {i // ¬ P i ∧ i ≠ i0} ≃ {j : {i // ¬ P i} // ¬ j.1 = i0} :=
    ⟨fun i => ⟨⟨i.1, i.2.1⟩, i.2.2⟩, fun j => ⟨j.1.1, j.1.2, j.2⟩, fun _ => rfl, fun _ => rfl⟩
  let s0 : ({i // ¬ P i ∧ i ≠ i0} → X) → ({j : {i // ¬ P i} // ¬ j.1 = i0} → X) := fun Y j => Y (e0.symm j)
  have hf1_m : Measurable f1 := measurable_pi_iff.2 fun i => by
    by_cases h : P i
    · simp only [f1, dif_pos h]; exact (measurable_pi_apply (⟨i, h⟩ : {i // P i})).comp measurable_fst
    · simp only [f1, dif_neg h]; exact (measurable_pi_apply (⟨i, h⟩ : {i // ¬ P i})).comp measurable_snd
  have hf2_m : Measurable f2 := measurable_pi_iff.2 fun j => by
    by_cases h : j.1 = i0
    · simp only [f2, dif_pos h]; exact (measurable_pi_apply (⟨j, h⟩ : {j : {i // ¬ P i} // j.1 = i0})).comp measurable_fst
    · simp only [f2, dif_neg h]; exact (measurable_pi_apply (⟨j, h⟩ : {j : {i // ¬ P i} // ¬ j.1 = i0})).comp measurable_snd
  have hc0_m : Measurable c0 := measurable_pi_iff.2 fun _ => measurable_id
  have hs0_m : Measurable s0 := measurable_pi_iff.2 fun j => measurable_pi_apply (e0.symm j)
  have hsing : (L i0).map c0 = Measure.infinitePi (fun k : {j : {i // ¬ P i} // j.1 = i0} => L k.1.1) := by
    symm; refine (Measure.isProjectiveLimit_infinitePi (fun k : {j : {i // ¬ P i} // j.1 = i0} => L k.1.1)).unique (fun s => ?_)
    have hres : Measurable (s.restrict : (_ → X) → (∀ k : s, X)) := measurable_pi_iff.2 fun k => measurable_pi_apply k.1
    rw [Measure.map_map hres hc0_m]
    symm; refine Measure.pi_eq fun (t : s → Set X) ht => ?_
    by_cases hs : s = ∅
    · subst hs
      rw [Measure.map_apply (hres.comp hc0_m) (MeasurableSet.univ_pi ht)]
      have hpre : ((∅ : Finset _).restrict ∘ c0) ⁻¹' Set.univ.pi t = Set.univ := by
        ext x; simp [Finset.restrict]
      rw [hpre, measure_univ]; exact (Fintype.prod_empty _).symm
    · obtain ⟨k0, hk0⟩ := Finset.nonempty_iff_ne_empty.2 hs
      have huniq : ∀ k : s, k = ⟨k0, hk0⟩ := fun k => Subtype.ext (Subtype.ext (Subtype.ext (k.1.2.trans k0.2.symm)))
      have hcard : s = {k0} := by
        ext k; exact ⟨fun hk => Finset.mem_singleton.2 (congrArg Subtype.val (huniq ⟨k, hk⟩)), fun hk => (Finset.mem_singleton.1 hk) ▸ hk0⟩
      subst hcard
      rw [Measure.map_apply (hres.comp hc0_m) (MeasurableSet.univ_pi ht)]
      have hpre : (({k0} : Finset _).restrict ∘ c0) ⁻¹' Set.univ.pi t = t ⟨k0, Finset.mem_singleton_self k0⟩ := by
        ext x; simp only [mem_preimage, Function.comp_apply, Finset.restrict, mem_univ_pi, c0]
        exact ⟨fun h => h ⟨k0, Finset.mem_singleton_self k0⟩, fun hx k => by rw [huniq k]; exact hx⟩
      rw [hpre, Finset.prod_eq_single ⟨k0, Finset.mem_singleton_self k0⟩
        (fun b _ hb => (hb (huniq b)).elim) (fun h => (h (Finset.mem_univ _)).elim), k0.2]
  have heq_sub : (Measure.infinitePi fun i : {i // ¬ P i ∧ i ≠ i0} => L i.1).map s0 =
      Measure.infinitePi fun j : {j : {i // ¬ P i} // ¬ j.1 = i0} => L j.1.1 :=
    infinitePi_map_reindex _ _ e0 fun _ => rfl
  have hcomp : re_gen = f1 ∘ Prod.map id (f2 ∘ Prod.map c0 s0) := by
    funext p i; simp only [Function.comp_apply, Prod.map, id, re_gen, f1, f2, c0, s0, e0]
    by_cases h1 : P i
    · simp only [dif_pos h1]
    · simp only [dif_neg h1]
      by_cases h2 : i = i0 <;> simp [h2]
  change ((Measure.infinitePi fun i : {i // P i} => L i.1).prod
    ((L i0).prod (Measure.infinitePi fun i : {i // ¬ P i ∧ i ≠ i0} => L i.1))).map re_gen = Measure.infinitePi L
  rw [hcomp, ← Measure.map_map hf1_m (measurable_id.prodMap (hf2_m.comp (hc0_m.prodMap hs0_m))),
    ← Measure.map_prod_map _ _ measurable_id (hf2_m.comp (hc0_m.prodMap hs0_m)), Measure.map_id,
    ← Measure.map_map hf2_m (hc0_m.prodMap hs0_m),
    ← Measure.map_prod_map _ _ hc0_m hs0_m, hsing, heq_sub,
    infinitePi_equiv_prod (fun j : {i // ¬ P i} => L j.1) (fun j => j.1 = i0),
    infinitePi_equiv_prod L P]

private theorem infinitePi_pos_disjoint_reindex {α β : Type*} [Countable α] [Countable β]
    (L₁ : α → Measure Curve) (L₂ : β → Measure Curve)
    [∀ i, IsProbabilityMeasure (L₁ i)] [∀ j, IsProbabilityMeasure (L₂ j)]
    (e : α ≃ β) (he : ∀ i, L₁ i = L₂ (e i)) {K : Set Sph} (hK : IsCompact K)
    (hpos : 0 < (Measure.infinitePi L₂) {Y | ∀ j : β, Disjoint (Y j).trace K}) :
    0 < (Measure.infinitePi L₁) {Y | ∀ i : α, Disjoint (Y i).trace K} := by
  have hm : Measurable (fun Y : α → Curve => fun j : β => Y (e.symm j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e.symm j)
  have hmap : (Measure.infinitePi L₁).map (fun Y j => Y (e.symm j)) = Measure.infinitePi L₂ :=
    infinitePi_map_reindex L₁ L₂ e he
  have hms : MeasurableSet {Y : β → Curve | ∀ j : β, Disjoint (Y j).trace K} := by
    rw [show {Y : β → Curve | ∀ j : β, Disjoint (Y j).trace K} =
      ⋂ j : β, (fun Y : β → Curve => Y j) ⁻¹' {c : Curve | Disjoint c.trace K} by ext Y; simp]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j (N4_1.measurableSet_disjoint_trace hK)
  rw [← hmap, Measure.map_apply hm hms] at hpos
  exact hpos.trans_le (measure_mono fun Y hY i => by simpa using hY (e i))

private theorem ac_prod_triple_map {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    {μ₁ ν₁ : Measure A} {μ₂ ν₂ : Measure B} {μ₃ ν₃ : Measure C}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure ν₃]
    (h1 : μ₁ ≪ ν₁) (h2 : μ₂ ≪ ν₂) (h3 : μ₃ ≪ ν₃) {f : A × B × C → D} (hf : Measurable f) :
    (μ₁.prod (μ₂.prod μ₃)).map f ≪ (ν₁.prod (ν₂.prod ν₃)).map f :=
  (h1.prod (h2.prod h3)).map hf

private theorem pasted_mid_split_disjoint (c : Curve) (hc : c.Simple ∧ halfChord c)
    (Y : N5_3.SideDisks .right c → Curve) (hY : ∀ i, N5_3.SidePiece .right c i (Y i))
    (s t A σ b : ℝ) (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hsR : c.run s ∈ Side.right.physicalRay) (htR : c.run t ∈ Side.right.physicalRay)
    (hσ : σ = StrongMarkov.phr (N5_3.pasteRaw hc hY) s) (hb : b = StrongMarkov.phr (N5_3.pasteRaw hc hY) t)
    (hA0 : 0 ≤ A) (hAσ : A ≤ σ) (hσb : σ ≤ b) (hb1 : b ≤ 1)
    (hmid_av : ∀ i : N5_3.SideDisks .right c, s ≤ (N5_3.sideRepresentative i).first →
      (N5_3.sideRepresentative i).last ≤ t → Disjoint (Y i).trace (closure Side.left.physicalRay))
    (hsuf_av : Disjoint ((N5_3.pastedPath hc hY).part A σ).trace (closure Side.left.physicalRay)) :
    Disjoint ((N5_3.pastedPath hc hY).part A b).trace (closure Side.left.physicalRay) := by
  rw [N15_1.trace_part _ hA0 (hAσ.trans hσb) hb1, Set.disjoint_left]
  rintro _ ⟨r, hr, rfl⟩ hmemL
  rcases le_or_gt r σ with hrσ | hrσ
  · exact Set.disjoint_left.1 hsuf_av (by rw [N15_1.trace_part _ hA0 hAσ (hσb.trans hb1)]; exact ⟨r, ⟨hr.1, hrσ⟩, rfl⟩) hmemL
  · have hmem_m : (N5_3.pastedPath hc hY).run r ∈ ((N5_3.pastedPath hc hY).part σ b).trace := by
      rw [N15_1.trace_part _ (hA0.trans hAσ) hσb hb1]; exact ⟨r, ⟨hrσ.le, hr.2⟩, rfl⟩
    rw [hσ, hb, trace_pasted_part hc hY ⟨hs0.le, (hst.trans_lt ht1).le⟩ ⟨hs0.le.trans hst, ht1.le⟩ hst] at hmem_m
    obtain ⟨u, hu, hue⟩ := hmem_m; rw [← hue] at hmemL
    by_cases huc : u ∈ N5_3.sideContacts .right c
    · rw [N5_3.paste_contact hc huc] at hmemL
      have hmono := N5_3.side_contact_order (side := .right) hc
      have h1 := hmono.monotoneOn ⟨⟨hs0.le, (hst.trans_lt ht1).le⟩, subset_closure hsR⟩ huc hu.1
      have h2 := hmono.monotoneOn huc ⟨⟨hs0.le.trans hst, ht1.le⟩, subset_closure htR⟩ hu.2
      obtain ⟨x0, hx0, hx0e⟩ := mem_physicalRay_of_height_between hsR htR h1 h2 huc.2
      rw [← hx0e, closure_left_physicalRay] at hmemL
      rcases hmemL with ⟨x', hx', hxe⟩ | hpole
      · have : x' = x0 := Complex.ofReal_injective (OnePoint.coe_injective hxe)
        have h1 : (0 : ℝ) < (1 : ℝ) * x0 := hx0
        have h2 : x' ≤ 0 := hx'
        linarith
      · exact OnePoint.coe_ne_infty _ hpole
    · obtain ⟨p, hp, hps, hup⟩ := N5_3.interval_exists hc ⟨hs0.le.trans hu.1, hu.2.trans ht1.le⟩ huc
      let i : N5_3.SideDisks .right c := N5_3.sideDiskOf hp hps
      obtain ⟨hf_eq, hl_eq⟩ := N5_3.times_of_dom hc (N5_3.side_rep_info i).1 hp (N5_3.side_rep_info i).2.2
      have hi1 : s ≤ (N5_3.sideRepresentative i).first := by
        rw [hf_eq]; by_contra hlt; push_neg at hlt
        exact Set.disjoint_left.1 (N5_3.gap_side hc hp hps) ⟨hlt, hu.1.trans_lt hup.2⟩ ⟨⟨hs0.le, (hst.trans_lt ht1).le⟩, subset_closure hsR⟩
      have hi2 : (N5_3.sideRepresentative i).last ≤ t := by
        rw [hl_eq]; by_contra hgt; push_neg at hgt
        exact Set.disjoint_left.1 (N5_3.gap_side hc hp hps) ⟨hup.1.trans_le hu.2, hgt⟩ ⟨⟨hs0.le.trans hst, ht1.le⟩, subset_closure htR⟩
      have hmem_Y : N5_3.pasteRun hc Y u ∈ (Y i).trace := by
        rw [N5_3.in_pasted hc hY hp hps]; exact ⟨u, Ioo_subset_Icc_self hup, rfl⟩
      exact Set.disjoint_left.1 (hmid_av i hi1 hi2) hmem_Y hmemL

private theorem pasted_term_eq_of_shared_after
    {x₁ x₂ : Curve} (hc₁ : x₁.Simple ∧ halfChord x₁) (hc₂ : x₂.Simple ∧ halfChord x₂)
    {Y₁ : N5_3.SideDisks .right x₁ → Curve} {Y₂ : N5_3.SideDisks .right x₂ → Curve}
    (hsp1 : ∀ i, N5_3.SidePiece .right x₁ i (Y₁ i))
    (hsp2 : ∀ j, N5_3.SidePiece .right x₂ j (Y₂ j))
    {t₁ t₂ : ℝ} (ht10 : 0 < t₁) (ht11 : t₁ < 1) (ht20 : 0 < t₂) (ht21 : t₂ < 1)
    (ht_eq : x₁.run t₁ = x₂.run t₂) (ht1R : x₁.run t₁ ∈ Side.right.physicalRay)
    (ht_part : x₁.part t₁ 1 = x₂.part t₂ 1)
    (eR : {i : N5_3.SideDisks .right x₁ // t₁ ≤ (N5_3.sideRepresentative i).first} ≃
          {j : N5_3.SideDisks .right x₂ // t₂ ≤ (N5_3.sideRepresentative j).first})
    (hdiag : ∀ i : {i : N5_3.SideDisks .right x₁ // t₁ ≤ (N5_3.sideRepresentative i).first},
      Y₁ i.1 = Y₂ (eR i).1)
    {b₁ b₂ : ℝ} (hb1 : b₁ = StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) t₁)
    (hb2 : b₂ = StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) t₂)
    (hb10 : 0 ≤ b₁) (hb11 : b₁ < 1) (hb20 : 0 ≤ b₂) (hb21 : b₂ < 1) :
    (N5_3.pastedPath hc₁ hsp1).part b₁ 1 = (N5_3.pastedPath hc₂ hsp2).part b₂ 1 := by
  have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨ht10.le, ht11.le⟩, subset_closure ht1R⟩
  have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨ht20.le, ht21.le⟩, subset_closure (ht_eq ▸ ht1R)⟩
  have hrun_t1 : (N5_3.pastedPath hc₁ hsp1).run b₁ = x₁.run t₁ := by
    rw [hb1, show N5_3.pastedPath hc₁ hsp1 = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
      StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) t₁]
    change N5_3.pasteRun hc₁ Y₁ (projIcc 0 1 zero_le_one t₁ : ℝ) = x₁.run t₁
    rw [projIcc_of_mem zero_le_one htc1.1, N5_3.paste_contact hc₁ htc1]
  have hrun_t2 : (N5_3.pastedPath hc₂ hsp2).run b₂ = x₂.run t₂ := by
    rw [hb2, show N5_3.pastedPath hc₂ hsp2 = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
      StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) t₂]
    change N5_3.pasteRun hc₂ Y₂ (projIcc 0 1 zero_le_one t₂ : ℝ) = x₂.run t₂
    rw [projIcc_of_mem zero_le_one htc2.1, N5_3.paste_contact hc₂ htc2]
  refine N6_4.eq_of_trace (N4_5B.simple_part (N5_3.pasted_simple hc₁ hsp1) hb10 hb11 le_rfl)
    (N4_5B.simple_part (N5_3.pasted_simple hc₂ hsp2) hb20 hb21 le_rfl) ?_
    (by rw [N1_1J.part_start, N1_1J.part_start, hrun_t1, hrun_t2, ht_eq])
    (by rw [N1_1J.part_finish, N1_1J.part_finish,
      show (N5_3.pastedPath hc₁ hsp1).run 1 = (N5_3.pastedPath hc₁ hsp1).finish from rfl,
      show (N5_3.pastedPath hc₂ hsp2).run 1 = (N5_3.pastedPath hc₂ hsp2).finish from rfl,
      (N5_3.pasted_chord hc₁ hsp1).2.1, (N5_3.pasted_chord hc₂ hsp2).2.1])
  rw [hb1, hb2]
  conv_lhs => rw [← StrongMarkov.phr_one (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1))]
  conv_rhs => rw [← StrongMarkov.phr_one (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2))]
  rw [trace_pasted_part hc₁ hsp1 htc1.1 ⟨zero_le_one, le_rfl⟩ ht11.le,
    trace_pasted_part hc₂ hsp2 htc2.1 ⟨zero_le_one, le_rfl⟩ ht21.le]
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases htc : t ∈ N5_3.sideContacts .right x₁
    · rw [N5_3.paste_contact hc₁ htc]
      have hmem2 : x₁.run t ∈ (x₂.part t₂ 1).trace := by
        rw [← ht_part, N15_1.trace_part x₁ ht10.le ht11.le le_rfl]; exact ⟨t, ht, rfl⟩
      rw [N15_1.trace_part x₂ ht20.le ht21.le le_rfl] at hmem2
      obtain ⟨r, hr, hre⟩ := hmem2
      exact ⟨r, hr, (N5_3.paste_contact hc₂ ⟨⟨ht20.le.trans hr.1, hr.2⟩, by change x₂.run r ∈ N5_3.sideShore .right; rw [hre]; exact htc.2⟩).trans hre⟩
    · obtain ⟨p, hp, hps, htp⟩ := N5_3.interval_exists hc₁ ⟨ht10.le.trans ht.1, ht.2⟩ htc
      let i : N5_3.SideDisks .right x₁ := N5_3.sideDiskOf hp hps
      have hi_first : t₁ ≤ (N5_3.sideRepresentative i).first := by
        obtain ⟨hf_eq, -⟩ := N5_3.times_of_dom hc₁ (N5_3.side_rep_info i).1 hp (N5_3.side_rep_info i).2.2
        rw [hf_eq]; by_contra hlt; push_neg at hlt
        exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp hps) ⟨hlt, ht.1.trans_lt htp.2⟩ htc1
      have hz_in : N5_3.pasteRun hc₁ Y₁ t ∈ (Y₁ i).trace := by
        rw [N5_3.in_pasted hc₁ hsp1 hp hps]; exact ⟨t, Ioo_subset_Icc_self htp, rfl⟩
      rw [hdiag ⟨i, hi_first⟩] at hz_in
      obtain ⟨hp2, hp2s, hp2dom⟩ := N5_3.side_rep_info (eR ⟨i, hi_first⟩).1
      rw [← (Subtype.ext hp2dom : N5_3.sideDiskOf hp2 hp2s = (eR ⟨i, hi_first⟩).1), N5_3.in_pasted hc₂ hsp2 hp2 hp2s] at hz_in
      obtain ⟨r, hr, hre⟩ := hz_in
      exact ⟨r, ⟨(eR ⟨i, hi_first⟩).2.trans hr.1, hr.2.trans hp2.2.2.1⟩, hre⟩
  · rintro ⟨t, ht, rfl⟩
    by_cases htc : t ∈ N5_3.sideContacts .right x₂
    · rw [N5_3.paste_contact hc₂ htc]
      have hmem1 : x₂.run t ∈ (x₁.part t₁ 1).trace := by
        rw [ht_part, N15_1.trace_part x₂ ht20.le ht21.le le_rfl]; exact ⟨t, ht, rfl⟩
      rw [N15_1.trace_part x₁ ht10.le ht11.le le_rfl] at hmem1
      obtain ⟨r, hr, hre⟩ := hmem1
      exact ⟨r, hr, (N5_3.paste_contact hc₁ ⟨⟨ht10.le.trans hr.1, hr.2⟩, by change x₁.run r ∈ N5_3.sideShore .right; rw [hre]; exact htc.2⟩).trans hre⟩
    · obtain ⟨p, hp, hps, htp⟩ := N5_3.interval_exists hc₂ ⟨ht20.le.trans ht.1, ht.2⟩ htc
      let j : N5_3.SideDisks .right x₂ := N5_3.sideDiskOf hp hps
      have hj_first : t₂ ≤ (N5_3.sideRepresentative j).first := by
        obtain ⟨hf_eq, -⟩ := N5_3.times_of_dom hc₂ (N5_3.side_rep_info j).1 hp (N5_3.side_rep_info j).2.2
        rw [hf_eq]; by_contra hlt; push_neg at hlt
        exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp hps) ⟨hlt, ht.1.trans_lt htp.2⟩ htc2
      have hz_in : N5_3.pasteRun hc₂ Y₂ t ∈ (Y₂ j).trace := by
        rw [N5_3.in_pasted hc₂ hsp2 hp hps]; exact ⟨t, Ioo_subset_Icc_self htp, rfl⟩
      have hdi : Y₁ (eR.symm ⟨j, hj_first⟩).1 = Y₂ j := by
        have h := hdiag (eR.symm ⟨j, hj_first⟩); rwa [Equiv.apply_symm_apply] at h
      rw [← hdi] at hz_in
      obtain ⟨hp1, hp1s, hp1dom⟩ := N5_3.side_rep_info (eR.symm ⟨j, hj_first⟩).1
      rw [← (Subtype.ext hp1dom : N5_3.sideDiskOf hp1 hp1s = (eR.symm ⟨j, hj_first⟩).1), N5_3.in_pasted hc₁ hsp1 hp1 hp1s] at hz_in
      obtain ⟨r, hr, hre⟩ := hz_in
      exact ⟨r, ⟨(eR.symm ⟨j, hj_first⟩).2.trans hr.1, hr.2.trans hp1.2.2.1⟩, hre⟩

/-- Shared right pockets strictly before a common right contact `s₁, s₂` with
`x₁.part 0 s₁ = x₂.part 0 s₂` have identical domains and identical `sideDiskLaw`s. -/
private theorem shared_before_equiv {k a : ℝ} (hk : flowing k) {wY : Word} (hwY : wY.legal)
    (hρ : -2 < a - 2) {x₁ x₂ : Curve} (hc₁ : x₁.Simple ∧ halfChord x₁) (hc₂ : x₂.Simple ∧ halfChord x₂)
    {s₁ s₂ : ℝ} (hs10 : 0 < s₁) (hs11 : s₁ < 1) (hs20 : 0 < s₂) (hs21 : s₂ < 1)
    (hpart : x₁.part 0 s₁ = x₂.part 0 s₂) (hs1_R : x₁.run s₁ ∈ Side.right.physicalRay) :
    ∃ e : {i : N5_3.SideDisks .right x₁ // (N5_3.sideRepresentative i).last ≤ s₁} ≃
          {j : N5_3.SideDisks .right x₂ // (N5_3.sideRepresentative j).last ≤ s₂},
      (∀ i, i.1.val = (e i).1.val) ∧
      (∀ i, N5_3.sideDiskLaw k wY (a - 2) i.1 = N5_3.sideDiskLaw k wY (a - 2) (e i).1) := by
  have hmem2 : ∀ (c₁ c₂ : Curve) (hc₁ : c₁.Simple ∧ halfChord c₁) (hc₂ : c₂.Simple ∧ halfChord c₂)
      (a₁ a₂ : ℝ) (ha10 : 0 < a₁) (ha11 : a₁ < 1) (ha20 : 0 < a₂) (ha21 : a₂ < 1)
      (hpeq : c₁.part 0 a₁ = c₂.part 0 a₂) (ha1R : c₁.run a₁ ∈ Side.right.physicalRay)
      (i : N5_3.SideDisks .right c₁) (hi : (N5_3.sideRepresentative i).last ≤ a₁),
      ∃ (j : N5_3.SideDisks .right c₂) (q : Pocket),
        j.val = i.val ∧ (N5_3.sideRepresentative j).last ≤ a₂ ∧
        q.ofChord c₂ ∧ q.side = .right ∧ q.dom = i.val ∧ q.chart = (N5_3.sideRepresentative i).chart := by
    intro c₁ c₂ hc₁ hc₂ a₁ a₂ ha10 ha11 ha20 ha21 hpeq ha1R i hi
    set p := N5_3.sideRepresentative i
    obtain ⟨hp, hps, hpdom⟩ := N5_3.side_rep_info i
    obtain ⟨φ, hφm, hφmaps, hφsurj, hφ0, hφa, hφrun⟩ :=
      N6_4.retime hc₁.1 hc₂.1 le_rfl ha10 ha11.le le_rfl ha20 ha21.le hpeq
    have hrun_a : c₂.run a₂ = c₁.run a₁ := by rw [← hφa]; exact hφrun a₁ ⟨ha10.le, le_rfl⟩
    have hM_pre : IsPreconnected (c₂.run '' Ioo a₂ 1) :=
      isPreconnected_Ioo.image _ ((N1_2.continuousOn_run c₂).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha20.le le_rfl)))
    have hbase_disj : Disjoint p.base c₂.trace := by
      rw [Set.disjoint_left]; rintro z hzb ⟨t, ht, rfl⟩
      rcases le_or_gt t a₂ with hle | hgt
      · obtain ⟨σ, hσ, rfl⟩ := hφsurj ⟨ht.1, hle⟩
        rw [hφrun σ hσ] at hzb
        exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hzb (N9_8.run_mem_trace c₁ σ)
      · have htc : t ∈ N5_3.sideContacts .right c₂ := ⟨ht, N5_3.side_base hp hps hzb⟩
        have hac : a₂ ∈ N5_3.sideContacts .right c₂ := ⟨⟨ha20.le, ha21.le⟩, subset_closure (hrun_a ▸ ha1R)⟩
        have hord2 := (N5_3.side_contact_order hc₂) hac htc hgt
        have hord1 := (N5_3.side_contact_order hc₁).monotoneOn (N5_3.side_contacts hp hps).2
          ⟨⟨ha10.le, ha11.le⟩, subset_closure ha1R⟩ hi
        have hhb := N5_3.height_base hc₁ hp hps
        have hmem_h : N3_2.heightOf (c₂.run t) ∈ N3_2.heightOf '' p.base := ⟨c₂.run t, hzb, rfl⟩
        rw [hhb] at hmem_h
        change N3_2.heightOf (c₂.run a₂) < N3_2.heightOf (c₂.run t) at hord2
        change N3_2.heightOf (c₁.run p.last) ≤ N3_2.heightOf (c₁.run a₁) at hord1
        rw [hrun_a] at hord2
        linarith [hmem_h.2, hord2, hord1]
    have hdom_disj : Disjoint (onSphere p.dom) c₂.trace := by
      rw [Set.disjoint_left]; rintro z hzd ⟨t, ht, rfl⟩
      rcases le_or_gt t a₂ with hle | hgt
      · obtain ⟨σ, hσ, rfl⟩ := hφsurj ⟨ht.1, hle⟩
        rw [hφrun σ hσ] at hzd
        exact (N6_6Region.dom_in hp hzd).2 (N9_8.run_mem_trace c₁ σ)
      · rcases ht.2.eq_or_lt with rfl | ht1
        · exact N17_2Comp.pole_not_mem_half (hc₂.2.2.1 ▸ (N6_6Region.dom_in hp hzd).1)
        · have hcl_sub : closure (onSphere p.dom) ∩ (c₂.run '' Ioo a₂ 1) ⊆ onSphere p.dom := by
            rintro w ⟨hwcl, s, hs, rfl⟩
            rcases N6_6Region.closed_cases hp hwcl with h | h | ⟨σ, hσ, hσe⟩
            · exact h
            · exact (Set.disjoint_left.1 hbase_disj h (N9_8.run_mem_trace c₂ s)).elim
            · have hσI : σ ∈ Icc 0 a₁ := ⟨hp.1.trans hσ.1, hσ.2.trans hi⟩
              have hφs : φ σ ∈ Icc 0 a₂ := hφmaps hσI
              have := hc₂.1 ⟨hφs.1, hφs.2.trans ha21.le⟩ ⟨ha20.le.trans hs.1.le, hs.2.le⟩
                ((hφrun σ hσI).trans hσe)
              linarith [hφs.2, hs.1]
          have hsub := hM_pre.subset_of_closure_inter_subset (N6_6Region.dom_region hp).1
            ⟨c₂.run t, ⟨t, ⟨hgt, ht1⟩, rfl⟩, hzd⟩ hcl_sub
          have hpole_cl : pole ∈ closure (c₂.run '' Ioo a₂ 1) := by
            have hlim := ((N17_2Window.continuous_run c₂).continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
            rw [show c₂.run 1 = c₂.finish from rfl, hc₂.2.2.1] at hlim
            exact mem_closure_of_tendsto hlim (by
              filter_upwards [Ioo_mem_nhdsLT ha21] with s hs; exact ⟨s, hs, rfl⟩)
          have hpole_p : pole ∈ closure (onSphere p.dom) := closure_mono hsub hpole_cl
          rcases N6_6Region.closed_cases hp hpole_p with h | h | ⟨σ, hσ, hσe⟩
          · exact N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp h).1
          · obtain ⟨x0, -, hx0⟩ := hp.2.2.2.2.2.1 h; exact OnePoint.coe_ne_infty _ hx0
          · have := hc₁.1 ⟨hp.1.trans hσ.1, hσ.2.trans hp.2.2.1⟩ unitInterval.one_mem (hσe.trans hc₁.2.2.1.symm)
            linarith [hσ.2, hi, ha11]
    set q := N6_4.retimed p φ
    have hq : q.ofChord c₂ := N6_4.retimed_ofChord hc₁.1 hc₂.1 hp hφm hφmaps hφsurj
      le_rfl ha21.le le_rfl ha11.le hφrun hp.1 hi hdom_disj hbase_disj
    have hqs : q.side = .right := hps
    set j := N5_3.sideDiskOf hq hqs
    obtain ⟨-, hl_j⟩ := N5_3.times_of_dom hc₂ (N5_3.side_rep_info j).1 hq (N5_3.side_rep_info j).2.2
    exact ⟨j, q, hpdom, by rw [hl_j]; exact (hφmaps ⟨hp.1.trans hp.2.1.le, hi⟩).2, hq, hqs, hpdom, rfl⟩
  have hto : ∀ i : {i : N5_3.SideDisks .right x₁ // (N5_3.sideRepresentative i).last ≤ s₁},
      ∃ j : {j : N5_3.SideDisks .right x₂ // (N5_3.sideRepresentative j).last ≤ s₂},
        j.1.val = i.1.val ∧ N5_3.sideDiskLaw k wY (a - 2) i.1 = N5_3.sideDiskLaw k wY (a - 2) j.1 := fun i => by
    obtain ⟨j, q, hjv, hjl, hq, hqs, hqd, hqc⟩ :=
      hmem2 x₁ x₂ hc₁ hc₂ s₁ s₂ hs10 hs11 hs20 hs21 hpart hs1_R i.1 i.2
    exact ⟨⟨j, hjl⟩, hjv, N6_4.sideDiskLaw_transfer hk.1 hwY hρ hc₂ hjv hq hqs hqd hqc⟩
  have hfrom : ∀ j : {j : N5_3.SideDisks .right x₂ // (N5_3.sideRepresentative j).last ≤ s₂},
      ∃ i : {i : N5_3.SideDisks .right x₁ // (N5_3.sideRepresentative i).last ≤ s₁}, i.1.val = j.1.val := fun j => by
    have hs2_R : x₂.run s₂ ∈ Side.right.physicalRay := by
      have := congrArg Curve.finish hpart; rw [N1_1J.part_finish, N1_1J.part_finish] at this; rwa [← this]
    obtain ⟨i, -, hiv, hil, -⟩ := hmem2 x₂ x₁ hc₂ hc₁ s₂ s₁ hs20 hs21 hs10 hs11 hpart.symm hs2_R j.1 j.2
    exact ⟨⟨i, hil⟩, hiv⟩
  choose f hf using hto
  choose g hg using hfrom
  exact ⟨⟨f, g, fun i => Subtype.ext (Subtype.ext ((hg (f i)).trans (hf i).1)),
    fun j => Subtype.ext (Subtype.ext ((hf (g j)).1.trans (hg j)))⟩,
    fun i => (hf i).1.symm, fun i => (hf i).2⟩

/-- Shared right pockets strictly after a common right contact `t₁, t₂` with
`x₁.part t₁ 1 = x₂.part t₂ 1` have identical domains and identical `sideDiskLaw`s. -/
private theorem shared_after_equiv {k a : ℝ} (hk : flowing k) {wY : Word} (hwY : wY.legal)
    (hρ : -2 < a - 2) {x₁ x₂ : Curve} (hc₁ : x₁.Simple ∧ halfChord x₁) (hc₂ : x₂.Simple ∧ halfChord x₂)
    {t₁ t₂ : ℝ} (ht10 : 0 < t₁) (ht11 : t₁ < 1) (ht20 : 0 < t₂) (ht21 : t₂ < 1)
    (hpart : x₁.part t₁ 1 = x₂.part t₂ 1) (ht1_R : x₁.run t₁ ∈ Side.right.physicalRay) :
    ∃ e : {i : N5_3.SideDisks .right x₁ // t₁ ≤ (N5_3.sideRepresentative i).first} ≃
          {j : N5_3.SideDisks .right x₂ // t₂ ≤ (N5_3.sideRepresentative j).first},
      (∀ i, i.1.val = (e i).1.val) ∧
      (∀ i, N5_3.sideDiskLaw k wY (a - 2) i.1 = N5_3.sideDiskLaw k wY (a - 2) (e i).1) := by
  have hmem2 : ∀ (c₁ c₂ : Curve) (hc₁ : c₁.Simple ∧ halfChord c₁) (hc₂ : c₂.Simple ∧ halfChord c₂)
      (a₁ a₂ : ℝ) (ha10 : 0 < a₁) (ha11 : a₁ < 1) (ha20 : 0 < a₂) (ha21 : a₂ < 1)
      (hpeq : c₁.part a₁ 1 = c₂.part a₂ 1) (ha1R : c₁.run a₁ ∈ Side.right.physicalRay)
      (i : N5_3.SideDisks .right c₁) (hi : a₁ ≤ (N5_3.sideRepresentative i).first),
      ∃ (j : N5_3.SideDisks .right c₂) (q : Pocket),
        j.val = i.val ∧ a₂ ≤ (N5_3.sideRepresentative j).first ∧
        q.ofChord c₂ ∧ q.side = .right ∧ q.dom = i.val ∧ q.chart = (N5_3.sideRepresentative i).chart := by
    intro c₁ c₂ hc₁ hc₂ a₁ a₂ ha10 ha11 ha20 ha21 hpeq ha1R i hi
    set p := N5_3.sideRepresentative i
    obtain ⟨hp, hps, hpdom⟩ := N5_3.side_rep_info i
    obtain ⟨φ, hφm, hφmaps, hφsurj, hφa, -, hφrun⟩ :=
      N6_4.retime hc₁.1 hc₂.1 ha10.le ha11 le_rfl ha20.le ha21 le_rfl hpeq
    have hrun_a : c₂.run a₂ = c₁.run a₁ := by rw [← hφa]; exact hφrun a₁ ⟨le_rfl, ha11.le⟩
    have hM_pre : IsPreconnected (c₂.run '' Ioo 0 a₂) :=
      isPreconnected_Ioo.image _ ((N1_2.continuousOn_run c₂).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha21.le)))
    have hbase_disj : Disjoint p.base c₂.trace := by
      rw [Set.disjoint_left]; rintro z hzb ⟨t, ht, rfl⟩
      rcases lt_or_ge t a₂ with hlt | hge
      · have htc : t ∈ N5_3.sideContacts .right c₂ := ⟨ht, N5_3.side_base hp hps hzb⟩
        have hac : a₂ ∈ N5_3.sideContacts .right c₂ := ⟨⟨ha20.le, ha21.le⟩, subset_closure (hrun_a ▸ ha1R)⟩
        have hord2 := (N5_3.side_contact_order hc₂) htc hac hlt
        have hord1 := (N5_3.side_contact_order hc₁).monotoneOn ⟨⟨ha10.le, ha11.le⟩, subset_closure ha1R⟩
          (N5_3.side_contacts hp hps).1 hi
        have hhb := N5_3.height_base hc₁ hp hps
        have hmem_h : N3_2.heightOf (c₂.run t) ∈ N3_2.heightOf '' p.base := ⟨c₂.run t, hzb, rfl⟩
        rw [hhb] at hmem_h
        change N3_2.heightOf (c₂.run t) < N3_2.heightOf (c₂.run a₂) at hord2
        change N3_2.heightOf (c₁.run a₁) ≤ N3_2.heightOf (c₁.run p.first) at hord1
        rw [hrun_a] at hord2
        linarith [hmem_h.1, hord2, hord1]
      · obtain ⟨σ, hσ, rfl⟩ := hφsurj ⟨hge, ht.2⟩
        rw [hφrun σ hσ] at hzb
        exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hzb (N9_8.run_mem_trace c₁ σ)
    have hdom_disj : Disjoint (onSphere p.dom) c₂.trace := by
      rw [Set.disjoint_left]; rintro z hzd ⟨t, ht, rfl⟩
      rcases lt_or_ge t a₂ with hlt | hge
      · rcases ht.1.eq_or_lt with rfl | ht0
        · rw [show c₂.run 0 = c₂.start from rfl, hc₂.2.1] at hzd
          exact (N4_5B.realPt_mem_frontier 0).2 (N6_6Region.dom_in hp hzd).1
        · have hcl_sub : closure (onSphere p.dom) ∩ (c₂.run '' Ioo 0 a₂) ⊆ onSphere p.dom := by
            rintro w ⟨hwcl, s, hs, rfl⟩
            rcases N6_6Region.closed_cases hp hwcl with h | h | ⟨σ, hσ, hσe⟩
            · exact h
            · exact (Set.disjoint_left.1 hbase_disj h (N9_8.run_mem_trace c₂ s)).elim
            · have hσI : σ ∈ Icc a₁ 1 := ⟨hi.trans hσ.1, hσ.2.trans hp.2.2.1⟩
              have hφs : φ σ ∈ Icc a₂ 1 := hφmaps hσI
              have := hc₂.1 ⟨ha20.le.trans hφs.1, hφs.2⟩ ⟨hs.1.le, hs.2.le.trans ha21.le⟩
                ((hφrun σ hσI).trans hσe)
              linarith [hφs.1, hs.2]
          have hsub := hM_pre.subset_of_closure_inter_subset (N6_6Region.dom_region hp).1
            ⟨c₂.run t, ⟨t, ⟨ht0, hlt⟩, rfl⟩, hzd⟩ hcl_sub
          have h0_cl : pt 0 ∈ closure (c₂.run '' Ioo 0 a₂) := by
            have hlim := ((N17_2Window.continuous_run c₂).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
            rw [show c₂.run 0 = c₂.start from rfl, hc₂.2.1] at hlim
            exact mem_closure_of_tendsto hlim (by
              filter_upwards [Ioo_mem_nhdsGT ha20] with s hs; exact ⟨s, hs, rfl⟩)
          have h0_p : pt 0 ∈ closure (onSphere p.dom) := closure_mono hsub h0_cl
          rcases N6_6Region.closed_cases hp h0_p with h | h | ⟨σ, hσ, hσe⟩
          · exact (N4_5B.realPt_mem_frontier 0).2 (N6_6Region.dom_in hp h).1
          · obtain ⟨x0, hx0, hx0e⟩ := hp.2.2.2.2.2.1 h
            have : x0 = 0 := Complex.ofReal_injective (OnePoint.coe_injective hx0e)
            rw [hps] at hx0; have : (0 : ℝ) < (1 : ℝ) * x0 := hx0; linarith
          · have := hc₁.1 ⟨hp.1.trans hσ.1, hσ.2.trans hp.2.2.1⟩ unitInterval.zero_mem (hσe.trans hc₁.2.1.symm)
            linarith [hσ.1, hi, ha10]
      · obtain ⟨σ, hσ, rfl⟩ := hφsurj ⟨hge, ht.2⟩
        rw [hφrun σ hσ] at hzd
        exact (N6_6Region.dom_in hp hzd).2 (N9_8.run_mem_trace c₁ σ)
    set q := N6_4.retimed p φ
    have hq : q.ofChord c₂ := N6_4.retimed_ofChord hc₁.1 hc₂.1 hp hφm hφmaps hφsurj
      ha20.le le_rfl ha10.le le_rfl hφrun hi hp.2.2.1 hdom_disj hbase_disj
    have hqs : q.side = .right := hps
    set j := N5_3.sideDiskOf hq hqs
    obtain ⟨hf_j, -⟩ := N5_3.times_of_dom hc₂ (N5_3.side_rep_info j).1 hq (N5_3.side_rep_info j).2.2
    exact ⟨j, q, hpdom, by rw [hf_j]; exact (hφmaps ⟨hi, hp.2.1.le.trans hp.2.2.1⟩).1, hq, hqs, hpdom, rfl⟩
  have hto : ∀ i : {i : N5_3.SideDisks .right x₁ // t₁ ≤ (N5_3.sideRepresentative i).first},
      ∃ j : {j : N5_3.SideDisks .right x₂ // t₂ ≤ (N5_3.sideRepresentative j).first},
        j.1.val = i.1.val ∧ N5_3.sideDiskLaw k wY (a - 2) i.1 = N5_3.sideDiskLaw k wY (a - 2) j.1 := fun i => by
    obtain ⟨j, q, hjv, hjf, hq, hqs, hqd, hqc⟩ :=
      hmem2 x₁ x₂ hc₁ hc₂ t₁ t₂ ht10 ht11 ht20 ht21 hpart ht1_R i.1 i.2
    exact ⟨⟨j, hjf⟩, hjv, N6_4.sideDiskLaw_transfer hk.1 hwY hρ hc₂ hjv hq hqs hqd hqc⟩
  have hfrom : ∀ j : {j : N5_3.SideDisks .right x₂ // t₂ ≤ (N5_3.sideRepresentative j).first},
      ∃ i : {i : N5_3.SideDisks .right x₁ // t₁ ≤ (N5_3.sideRepresentative i).first}, i.1.val = j.1.val := fun j => by
    have ht2_R : x₂.run t₂ ∈ Side.right.physicalRay := by
      have := congrArg Curve.start hpart; rw [N1_1J.part_start, N1_1J.part_start] at this; rwa [← this]
    obtain ⟨i, -, hiv, hif, -⟩ := hmem2 x₂ x₁ hc₂ hc₁ t₂ t₁ ht20 ht21 ht10 ht11 hpart.symm ht2_R j.1 j.2
    exact ⟨⟨i, hif⟩, hiv⟩
  choose f hf using hto
  choose g hg using hfrom
  exact ⟨⟨f, g, fun i => Subtype.ext (Subtype.ext ((hg (f i)).trans (hf i).1)),
    fun j => Subtype.ext (Subtype.ext ((hf (g j)).1.trans (hg j)))⟩,
    fun i => (hf i).1.symm, fun i => (hf i).2⟩

/-- Strictly positive probability that all middle right pockets on `[s, t]` avoid
`closure Side.left.physicalRay` under their independent product law. -/
private theorem mid_avoid_left_pos {k a : ℝ} (hk : flowing k) {wY : Word} (hwY : wY.legal)
    (hρ : -2 < a - 2) (c : Curve) (hc : c.Simple ∧ halfChord c)
    (L : N5_3.SideDisks .right c → Measure Curve) [∀ i, IsProbabilityMeasure (L i)]
    (hL : ∀ i, L i = N5_3.sideDiskLaw k wY (a - 2) i)
    (s t : ℝ) (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hsR : c.run s ∈ Side.right.physicalRay) (htR : c.run t ∈ Side.right.physicalRay) :
    letI := N5_3.countable_disks (side := .right) hc
    let Mid := {i : N5_3.SideDisks .right c // s ≤ (N5_3.sideRepresentative i).first ∧ (N5_3.sideRepresentative i).last ≤ t}
    0 < Measure.infinitePi (fun i : Mid => L i.1)
      {Y : Mid → Curve | ∀ i : Mid, Disjoint (Y i).trace (closure Side.left.physicalRay)} := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  letI := N5_3.countable_disks (side := .right) hc
  set Mid := {i : N5_3.SideDisks .right c // s ≤ (N5_3.sideRepresentative i).first ∧ (N5_3.sideRepresentative i).last ≤ t}
  have hfin := finite_middle_touching_left hc hs0 hst ht1 hsR htR
  set BadS : Set Mid := {i : Mid | ¬ Disjoint (closure (onSphere (N5_3.sideRepresentative i.1).dom)) (closure Side.left.physicalRay)}
  have hBad_fin : BadS.Finite := by
    refine (hfin.preimage (Subtype.val_injective.injOn)).subset ?_
    intro i hi; exact ⟨i.2.1, i.2.2, hi⟩
  set F_bad : Finset Mid := hBad_fin.toFinset
  have hclL_c : IsCompact (closure Side.left.physicalRay) := isClosed_closure.isCompact
  set A_good : Set Curve := {y : Curve | Disjoint y.trace (closure Side.left.physicalRay)}
  have hAm : MeasurableSet A_good := N4_1.measurableSet_disjoint_trace hclL_c
  have hpos_i : ∀ i : F_bad, 0 < L i.1.1 A_good := by
    intro i
    rw [hL i.1.1]
    set p := N5_3.sideRepresentative i.1.1
    obtain ⟨hp, hps, hpdom⟩ := N5_3.side_rep_info i.1.1
    have hmono := N5_3.side_contact_order (side := .right) hc
    obtain ⟨hf_c, hl_c⟩ := N5_3.side_contacts hp hps
    have hsc : s ∈ N5_3.sideContacts .right c := ⟨⟨hs0.le, hst.trans ht1.le⟩, subset_closure hsR⟩
    have htc : t ∈ N5_3.sideContacts .right c := ⟨⟨hs0.le.trans hst, ht1.le⟩, subset_closure htR⟩
    have hent_R : p.entry ∈ Side.right.physicalRay := by
      rw [show p.entry = c.run p.first from hp.2.2.2.2.1.1.2.1]
      have h1 : N3_2.heightOf (c.run s) ≤ N3_2.heightOf (c.run p.first) :=
        hmono.monotoneOn hsc hf_c i.1.2.1
      have h2 : N3_2.heightOf (c.run p.first) ≤ N3_2.heightOf (c.run t) :=
        hmono.monotoneOn hf_c htc (hp.2.1.le.trans i.1.2.2)
      exact mem_physicalRay_of_height_between hsR htR h1 h2 hf_c.2
    have hext_R : p.exit ∈ Side.right.physicalRay := by
      rw [show p.exit = c.run p.last from hp.2.2.2.2.1.1.2.2]
      have h1 : N3_2.heightOf (c.run s) ≤ N3_2.heightOf (c.run p.last) :=
        hmono.monotoneOn hsc hl_c (i.1.2.1.trans hp.2.1.le)
      have h2 : N3_2.heightOf (c.run p.last) ≤ N3_2.heightOf (c.run t) :=
        hmono.monotoneOn hl_c htc i.1.2.2
      exact mem_physicalRay_of_height_between hsR htR h1 h2 hl_c.2
    have hdisk_eq : N5_3.sideDiskOf hp hps = i.1.1 := Subtype.ext hpdom
    rw [← hdisk_eq]
    exact pos_middle_disk_miss_left hk hwY hρ hc hp hps hent_R hext_R
  have hcyl_pos : 0 < Measure.infinitePi (fun i : Mid => L i.1)
      {Y : Mid → Curve | ∀ i ∈ F_bad, Y i ∈ A_good} := by
    have heq_set : {Y : Mid → Curve | ∀ i ∈ F_bad, Y i ∈ A_good} =
        F_bad.restrict ⁻¹' (Set.univ.pi fun _ : F_bad => A_good) := by
      ext Y; simp [Finset.restrict]
    rw [heq_set, ← Measure.map_apply (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)
      (MeasurableSet.univ_pi fun _ => hAm),
      Measure.infinitePi_map_restrict, Measure.pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (hpos_i i).ne')
  have hae_sp : ∀ᵐ Y ∂Measure.infinitePi (fun i : Mid => L i.1), ∀ i : Mid, N5_3.SidePiece .right c i.1 (Y i) := by
    rw [ae_all_iff]; intro i
    have h1 := N5_3.sideDisk_piece hk' hwY hρ i.1
    rw [← hL i.1, ← Measure.infinitePi_map_eval (fun j : Mid => L j.1) i] at h1
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1
  refine hcyl_pos.trans_le (measure_mono_ae ?_)
  filter_upwards [hae_sp] with Y hY hF i
  by_cases hi : i ∈ F_bad
  · exact hF i hi
  · have hdisj_cl : Disjoint (closure (onSphere (N5_3.sideRepresentative i.1).dom)) (closure Side.left.physicalRay) := by
      by_contra hnot; exact hi (hBad_fin.mem_toFinset.2 hnot)
    have hdom := (N5_3.side_rep_info i.1).2.2
    exact hdisj_cl.mono_left (hdom ▸ (hY i).2.2.2)

/-- **Full-holder coupling into `SameEndsOff .left`** when at least one end has cofinal right
visits (`C0 ∨ Cinf`). Given two good holders `x₁, x₂` with matching nontrivial initial and terminal
arcs, couples `holderDraw k wY .right (a - 2) x₁` and `holderDraw k wY .right (a - 2) x₂` via a
probability measure `P` on `Curve × Curve` whose marginals are `≪` the two holder draws and which
assigns strictly positive probability to `SameEndsOff .left`. -/
theorem couple_holderDraws_sameEndsOff {k a : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    {wX wY : Word} (hwX : wX.legal) (hwY : wY.legal) (hatY : wY.atMostOne)
    {x₁ x₂ : Curve} (hx₁ : Holder x₁ .right wY) (hx₂ : Holder x₂ .right wY)
    (hGX₁ : GoodX k wX x₁) (hGX₂ : GoodX k wX x₂)
    (hvisit : wX.check.cum .right 0 < avoid k ∨ wX.check.total .right < avoid k)
    {u₀ u₁ v₀ v₁ : ℝ} (hu0 : 0 < u₀) (hu01 : u₀ < u₁) (hu1 : u₁ < 1)
    (hv0 : 0 < v₀) (hv01 : v₀ < v₁) (hv1 : v₁ < 1)
    (hinit : x₁.part 0 u₀ = x₂.part 0 v₀) (hterm : x₁.part u₁ 1 = x₂.part v₁ 1)
    (h32 : Input3_2) (hrect : InputRect k) (hOne : InputOneSided k) :
    ∃ P : Measure (Curve × Curve), IsProbabilityMeasure P ∧
      P.map Prod.fst ≪ holderDraw k wY .right (a - 2) x₁ ∧
      P.map Prod.snd ≪ holderDraw k wY .right (a - 2) x₂ ∧
      0 < P {p : Curve × Curve | SameEndsOff .left p.1 p.2} := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hρ : -2 < a - 2 := by linarith
  have hc₁ : x₁.Simple ∧ halfChord x₁ := ⟨hx₁.1, hx₁.2.1⟩
  have hc₂ : x₂.Simple ∧ halfChord x₂ := ⟨hx₂.1, hx₂.2.1⟩
  letI : Countable (N5_3.SideDisks .right x₁) := N5_3.countable_disks hc₁
  letI : Countable (N5_3.SideDisks .right x₂) := N5_3.countable_disks hc₂
  set L₁ : N5_3.SideDisks .right x₁ → Measure Curve := N5_3.sideDiskLaw k wY (a - 2)
  set L₂ : N5_3.SideDisks .right x₂ → Measure Curve := N5_3.sideDiskLaw k wY (a - 2)
  haveI : ∀ i, IsProbabilityMeasure (L₁ i) := fun i => N5_3.sideDisk_prob hk' hwY hρ i
  haveI : ∀ j, IsProbabilityMeasure (L₂ j) := fun j => N5_3.sideDisk_prob hk' hwY hρ j
  -- Realize `holderDraw k wY .right (a - 2) xᵢ` as `(Measure.infinitePi Lᵢ).map Fᵢ` via `N6_4.holder_eq_map`!
  have hHL₁ := N6_4.holderLaw_holderDraw hk hwY.1 (fun r hr => hwY.2 .right r hr) hρ hx₁
  have hHL₂ := N6_4.holderLaw_holderDraw hk hwY.1 (fun r hr => hwY.2 .right r hr) hρ hx₂
  obtain ⟨F₁, hF₁m, hF₁_good, hlaw₁'⟩ := N6_4.holder_eq_map hk' hwY hρ hc₁ hx₁.2.2.1 hHL₁
  obtain ⟨F₂, hF₂m, hF₂_good, hlaw₂'⟩ := N6_4.holder_eq_map hk' hwY hρ hc₂ hx₂.2.2.1 hHL₂
  have hlaw₁ : (Measure.infinitePi L₁).map F₁ = holderDraw k wY .right (a - 2) x₁ := hlaw₁'.symm
  have hlaw₂ : (Measure.infinitePi L₂).map F₂ = holderDraw k wY .right (a - 2) x₂ := hlaw₂'.symm
  have hP₁_piece : ∀ᵐ Y ∂Measure.infinitePi L₁, ∀ i, N5_3.SidePiece .right x₁ i (Y i) := by
    refine ae_all_iff.mpr fun i => ?_
    have h := N5_3.sideDisk_piece hk' hwY hρ i
    rw [← Measure.infinitePi_map_eval (N5_3.sideDiskLaw k wY (a - 2)) i] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  have hP₂_piece : ∀ᵐ Y ∂Measure.infinitePi L₂, ∀ j, N5_3.SidePiece .right x₂ j (Y j) := by
    refine ae_all_iff.mpr fun j => ?_
    have h := N5_3.sideDisk_piece hk' hwY hρ j
    rw [← Measure.infinitePi_map_eval (N5_3.sideDiskLaw k wY (a - 2)) j] at h
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h
  -- Step 1: Select left boundary time `s₁, s₂` and right boundary time `t₁, t₂` on `x₁, x₂`!
  -- * At `0`:
  --   - If `C0`: pick a common open right visit `s₁ ∈ (0, u₀)`, `s₂ ∈ (0, v₀)` with `x₁.part 0 s₁ = x₂.part 0 s₂` and `x₁.run s₁ = x₂.run s₂ ∈ .right.physicalRay`!
  --   - If `¬ C0`: `xᵢ` misses `(0, δᵢ)` and has a right visit (since `Cinf` holds!), so `sᵢ` is the FIRST right visit of `xᵢ`,
  --     and `(0, sᵢ)` is an initial right pocket `i₁_init, i₂_init`!
  -- * At `pole`:
  --   - If `Cinf`: pick a common open right visit `t₁ ∈ (u₁, 1)`, `t₂ ∈ (v₁, 1)` with `x₁.part t₁ 1 = x₂.part t₂ 1` and `x₁.run t₁ = x₂.run t₂ ∈ .right.physicalRay`!
  --   - If `¬ Cinf`: `xᵢ` misses `(Mᵢ, ∞)` and has a right visit (since `C0` holds!), so `tᵢ` is the LAST right visit of `xᵢ`,
  --     and `(tᵢ, 1)` is a terminal right pocket `i₁_term, i₂_term`!
  -- In ALL 3 cases, we have `0 < s₁ ≤ t₁ < 1`, `0 < s₂ ≤ t₂ < 1`, `x₁.run s₁, x₁.run t₁, x₂.run s₂, x₂.run t₂ ∈ .right.physicalRay`!
  -- Helper: from a common right contact `s₁ ∈ (0, u₀)`, `s₂ ∈ (0, v₀)` with `x₁.part 0 s₁ = x₂.part 0 s₂`,
  -- identify the pockets strictly before `s₁` and strictly before `s₂` (same `Window`, same `sideDiskLaw`)!
  have hshared_before : ∀ (s₁ s₂ : ℝ), 0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 →
      x₁.part 0 s₁ = x₂.part 0 s₂ → x₁.run s₁ ∈ Side.right.physicalRay →
      ∃ e : {i : N5_3.SideDisks .right x₁ // (N5_3.sideRepresentative i).last ≤ s₁} ≃
            {j : N5_3.SideDisks .right x₂ // (N5_3.sideRepresentative j).last ≤ s₂},
        (∀ i, i.1.val = (e i).1.val) ∧ (∀ i, L₁ i.1 = L₂ (e i).1) :=
    fun _ _ hs10 hs11 hs20 hs21 hpart hs1_R =>
      shared_before_equiv hk hwY hρ hc₁ hc₂ hs10 hs11 hs20 hs21 hpart hs1_R
  have hshared_after : ∀ (t₁ t₂ : ℝ), 0 < t₁ → t₁ < 1 → 0 < t₂ → t₂ < 1 →
      x₁.part t₁ 1 = x₂.part t₂ 1 → x₁.run t₁ ∈ Side.right.physicalRay →
      ∃ e : {i : N5_3.SideDisks .right x₁ // t₁ ≤ (N5_3.sideRepresentative i).first} ≃
            {j : N5_3.SideDisks .right x₂ // t₂ ≤ (N5_3.sideRepresentative j).first},
        (∀ i, i.1.val = (e i).1.val) ∧ (∀ i, L₁ i.1 = L₂ (e i).1) :=
    fun _ _ ht10 ht11 ht20 ht21 hpart ht1_R =>
      shared_after_equiv hk hwY hρ hc₁ hc₂ ht10 ht11 ht20 ht21 hpart ht1_R
  have hmid_pos : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c)
      (L : N5_3.SideDisks .right c → Measure Curve) [∀ i, IsProbabilityMeasure (L i)]
      (hL : ∀ i, L i = N5_3.sideDiskLaw k wY (a - 2) i)
      (s t : ℝ) (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
      (hsR : c.run s ∈ Side.right.physicalRay) (htR : c.run t ∈ Side.right.physicalRay),
      letI := N5_3.countable_disks (side := .right) hc
      let Mid := {i : N5_3.SideDisks .right c // s ≤ (N5_3.sideRepresentative i).first ∧ (N5_3.sideRepresentative i).last ≤ t}
      0 < Measure.infinitePi (fun i : Mid => L i.1)
        {Y : Mid → Curve | ∀ i : Mid, Disjoint (Y i).trace (closure Side.left.physicalRay)} :=
    fun c hc L _ hL s t hs0 hst ht1 hsR htR =>
      mid_avoid_left_pos hk hwY hρ c hc L hL s t hs0 hst ht1 hsR htR
  -- Helper: given a coupling `μ` of `(Measure.infinitePi L₁, Measure.infinitePi L₂)` with marginals `≪`
  -- giving positive mass to a good `(Y₁, Y₂)` event that implies `SameEndsOff .left (pastedPath Y₁) (pastedPath Y₂)`,
  -- push forward by `(F₁, F₂)` to finish!
  have hpush_finish : ∀ (μ : Measure ((N5_3.SideDisks .right x₁ → Curve) × (N5_3.SideDisks .right x₂ → Curve))),
      IsProbabilityMeasure μ →
      μ.map Prod.fst ≪ Measure.infinitePi L₁ →
      μ.map Prod.snd ≪ Measure.infinitePi L₂ →
      0 < μ {q | (∃ h₁ : ∀ i, N5_3.SidePiece .right x₁ i (q.1 i),
                  ∃ h₂ : ∀ j, N5_3.SidePiece .right x₂ j (q.2 j),
                  SameEndsOff .left (N5_3.pastedPath hc₁ h₁) (N5_3.pastedPath hc₂ h₂))} →
      ∃ P : Measure (Curve × Curve), IsProbabilityMeasure P ∧
        P.map Prod.fst ≪ holderDraw k wY .right (a - 2) x₁ ∧
        P.map Prod.snd ≪ holderDraw k wY .right (a - 2) x₂ ∧
        0 < P {p : Curve × Curve | SameEndsOff .left p.1 p.2} := by
    intro μ hμ hμ1 hμ2 hμpos
    set Φ := Prod.map F₁ F₂
    have hΦm : Measurable Φ := hF₁m.prodMap hF₂m
    set P := μ.map Φ
    haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 hμ
    have hP1 : P.map Prod.fst ≪ holderDraw k wY .right (a - 2) x₁ := by
      rw [← hlaw₁, Measure.map_map measurable_fst hΦm, show Prod.fst ∘ Φ = F₁ ∘ Prod.fst from rfl,
        ← Measure.map_map hF₁m measurable_fst]
      exact hμ1.map hF₁m
    have hP2 : P.map Prod.snd ≪ holderDraw k wY .right (a - 2) x₂ := by
      rw [← hlaw₂, Measure.map_map measurable_snd hΦm, show Prod.snd ∘ Φ = F₂ ∘ Prod.snd from rfl,
        ← Measure.map_map hF₂m measurable_snd]
      exact hμ2.map hF₂m
    have hae_F : ∀ᵐ q ∂μ,
        (∃ h₁ : ∀ i : N5_3.SideDisks .right x₁, N5_3.SidePiece .right x₁ i (q.1 i),
          F₁ q.1 = N5_3.pastedPath hc₁ h₁) ∧
        (∃ h₂ : ∀ j : N5_3.SideDisks .right x₂, N5_3.SidePiece .right x₂ j (q.2 j),
          F₂ q.2 = N5_3.pastedPath hc₂ h₂) := by
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hμ1.ae_le hF₁_good),
        ae_of_ae_map measurable_snd.aemeasurable (hμ2.ae_le hF₂_good)] with q h1 h2
      exact ⟨h1, h2⟩
    have hPpos : 0 < P {p : Curve × Curve | SameEndsOff .left p.1 p.2} := by
      have hle : μ {q | ∃ (h₁ : ∀ i : N5_3.SideDisks .right x₁, N5_3.SidePiece .right x₁ i (q.1 i))
          (h₂ : ∀ j : N5_3.SideDisks .right x₂, N5_3.SidePiece .right x₂ j (q.2 j)),
          SameEndsOff .left (N5_3.pastedPath hc₁ h₁) (N5_3.pastedPath hc₂ h₂)} ≤
          μ (Φ ⁻¹' {p : Curve × Curve | SameEndsOff .left p.1 p.2}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae_F] with q hqF hqSE
        rcases hqF with ⟨⟨h₁', e₁⟩, ⟨h₂', e₂⟩⟩
        rcases hqSE with ⟨h₁, h₂, hSE⟩
        show SameEndsOff .left (F₁ q.1) (F₂ q.2)
        rw [e₁, e₂]; exact hSE
      exact hμpos.trans_le (hle.trans (Measure.le_map_apply hΦm.aemeasurable _))
    exact ⟨P, inferInstance, hP1, hP2, hPpos⟩
  -- Now split into the 3 cases of `hvisit : C0 ∨ Cinf`:
  -- Case A: `C0 ∧ Cinf` (shared visits near BOTH ends!)
  -- Case B: `¬ C0 ∧ Cinf` (initial right pocket at `0` via `initial_pocket_couple`, shared visits near `pole`!)
  -- Case C: `C0 ∧ ¬ Cinf` (shared visits near `0`, terminal right pocket at `pole` via `terminal_pocket_couple`!)
  by_cases hC0 : wX.check.cum .right 0 < avoid k
  · -- `C0` holds: pick a common open right visit `s₁ ∈ (0, u₀)`, `s₂ ∈ (0, v₀)`!
    have hs_ex : ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < u₀ ∧ 0 < s₂ ∧ s₂ < v₀ ∧
        x₁.run s₁ = x₂.run s₂ ∧ x₁.run s₁ ∈ Side.right.physicalRay ∧ x₁.part 0 s₁ = x₂.part 0 s₂ := by
      obtain ⟨s₁, hs1, hs1R⟩ := hGX₁.2.2.2.2.1 hC0 u₀ hu0
      have hs1_lt : s₁ < u₀ := lt_of_lt_of_le hs1.2 (min_le_right 1 u₀)
      have hmem2 : x₁.run s₁ ∈ (x₂.part 0 v₀).trace := by
        rw [← hinit, N15_1.trace_part x₁ le_rfl hu0.le (hu01.trans hu1).le]
        exact ⟨s₁, ⟨hs1.1.le, hs1_lt.le⟩, rfl⟩
      rw [N15_1.trace_part x₂ le_rfl hv0.le (hv01.trans hv1).le] at hmem2
      obtain ⟨s₂, hs2, hs2e⟩ := hmem2
      have hs2_pos : 0 < s₂ := lt_of_le_of_ne hs2.1 (fun h0 => by
        have : x₁.run s₁ = pt 0 := hs2e.symm.trans (h0 ▸ hx₂.2.1.1)
        obtain ⟨r, hr, hre⟩ := hs1R
        have : r = 0 := Complex.ofReal_injective (OnePoint.coe_injective (hre.trans this))
        have : (0 : ℝ) < (1 : ℝ) * r := hr; linarith)
      have hs2_lt : s₂ < v₀ := lt_of_le_of_ne hs2.2 (fun h1 => by
        have heq_fin : x₁.run u₀ = x₂.run v₀ := by
          have := congrArg Curve.finish hinit; rwa [N1_1J.part_finish, N1_1J.part_finish] at this
        have := hx₁.1 ⟨hs1.1.le, (hs1_lt.trans (hu01.trans hu1)).le⟩ ⟨hu0.le, (hu01.trans hu1).le⟩
          (hs2e.symm.trans (h1 ▸ heq_fin.symm))
        exact hs1_lt.ne this)
      have hpart_eq : x₁.part 0 s₁ = x₂.part 0 s₂ := by
        have h1 := between_part_eq hx₁.1 le_rfl hu0.le (hu01.trans hu1).le ⟨le_rfl, hu0.le⟩ ⟨hs1.1.le, hs1_lt.le⟩ hs1.1.le
        have h2 := between_part_eq hx₂.1 le_rfl hv0.le (hv01.trans hv1).le ⟨le_rfl, hv0.le⟩ ⟨hs2_pos.le, hs2_lt.le⟩ hs2_pos.le
        rw [← h1, ← h2, hinit, show x₁.run 0 = x₁.start from rfl, show x₂.run 0 = x₂.start from rfl,
          hx₁.2.1.1, hx₂.2.1.1, hs2e]
      exact ⟨s₁, s₂, hs1.1, hs1_lt, hs2_pos, hs2_lt, hs2e.symm, hs1R, hpart_eq⟩
    obtain ⟨s₁, s₂, hs10, hs1u, hs20, hs2v, hs_eq, hs1R, hs_part⟩ := hs_ex
    by_cases hCinf : wX.check.total .right < avoid k
    · -- **Case A (`C0 ∧ Cinf`)**: pick a common open right visit `t₁ ∈ (u₁, 1)`, `t₂ ∈ (v₁, 1)` too!
      have ht_ex : ∃ t₁ t₂ : ℝ, u₁ < t₁ ∧ t₁ < 1 ∧ v₁ < t₂ ∧ t₂ < 1 ∧
          x₁.run t₁ = x₂.run t₂ ∧ x₁.run t₁ ∈ Side.right.physicalRay ∧ x₁.part t₁ 1 = x₂.part t₂ 1 := by
        obtain ⟨t₁, ht1, ht1R⟩ := hGX₁.2.2.2.2.2.2.1 hCinf (1 - u₁) (by linarith)
        have ht1_gt : u₁ < t₁ := by have := ht1.1; simp [max_lt_iff] at this; linarith
        have hmem2 : x₁.run t₁ ∈ (x₂.part v₁ 1).trace := by
          rw [← hterm, N15_1.trace_part x₁ (hu0.trans hu01).le hu1.le le_rfl]
          exact ⟨t₁, ⟨ht1_gt.le, ht1.2.le⟩, rfl⟩
        rw [N15_1.trace_part x₂ (hv0.trans hv01).le hv1.le le_rfl] at hmem2
        obtain ⟨t₂, ht2, ht2e⟩ := hmem2
        have ht2_lt : t₂ < 1 := lt_of_le_of_ne ht2.2 (fun h1 => by
          have : x₁.run t₁ = pole := ht2e.symm.trans (h1 ▸ hx₂.2.1.2.1)
          obtain ⟨r, -, hre⟩ := ht1R; exact OnePoint.coe_ne_infty _ (hre.trans this))
        have ht2_gt : v₁ < t₂ := lt_of_le_of_ne ht2.1 (fun h0 => by
          have heq_st : x₁.run u₁ = x₂.run v₁ := by
            have := congrArg Curve.start hterm; rwa [N1_1J.part_start, N1_1J.part_start] at this
          have := hx₁.1 ⟨(hu0.trans (hu01.trans ht1_gt)).le, ht1.2.le⟩ ⟨(hu0.trans hu01).le, hu1.le⟩
            (ht2e.symm.trans (h0 ▸ heq_st.symm))
          exact ht1_gt.ne' this)
        have hpart_eq : x₁.part t₁ 1 = x₂.part t₂ 1 := by
          have h1 := between_part_eq hx₁.1 (hu0.trans hu01).le hu1.le le_rfl ⟨ht1_gt.le, ht1.2.le⟩ ⟨hu1.le, le_rfl⟩ ht1.2.le
          have h2 := between_part_eq hx₂.1 (hv0.trans hv01).le hv1.le le_rfl ⟨ht2_gt.le, ht2_lt.le⟩ ⟨hv1.le, le_rfl⟩ ht2_lt.le
          rw [← h1, ← h2, hterm, show x₁.run 1 = x₁.finish from rfl, show x₂.run 1 = x₂.finish from rfl,
            hx₁.2.1.2.1, hx₂.2.1.2.1, ht2e]
        exact ⟨t₁, t₂, ht1_gt, ht1.2, ht2_gt, ht2_lt, ht2e.symm, ht1R, hpart_eq⟩
      obtain ⟨t₁, t₂, hu1t, ht11, hv1t, ht21, ht_eq, ht1R, ht_part⟩ := ht_ex
      have hs1t1 : s₁ < t₁ := hs1u.trans (hu01.trans hu1t)
      have hs2t2 : s₂ < t₂ := hs2v.trans (hv01.trans hv1t)
      obtain ⟨eL, heL_dom, heL_law⟩ := hshared_before s₁ s₂ hs10 (hs1t1.trans ht11) hs20 (hs2t2.trans ht21) hs_part hs1R
      obtain ⟨eR, heR_dom, heR_law⟩ := hshared_after t₁ t₂ (hs10.trans hs1t1) ht11 (hs20.trans hs2t2) ht21 ht_part ht1R
      -- Partition `SideDisks .right x₁` into `Shared₁ := {last ≤ s₁ ∨ t₁ ≤ first}` vs `Mid₁ := {s₁ ≤ first ∧ last ≤ t₁}`!
      -- (Since `s₁` and `t₁` are right contacts of `x₁`, NO pocket can straddle `s₁` or `t₁` by `N5_3.gap_side`!)
      let P₁ : N5_3.SideDisks .right x₁ → Prop := fun i =>
        (N5_3.sideRepresentative i).last ≤ s₁ ∨ t₁ ≤ (N5_3.sideRepresentative i).first
      let P₂ : N5_3.SideDisks .right x₂ → Prop := fun j =>
        (N5_3.sideRepresentative j).last ≤ s₂ ∨ t₂ ≤ (N5_3.sideRepresentative j).first
      -- Build bijection `eS : {i // P₁ i} ≃ {j // P₂ j}` combining `eL` and `eR` (disjoint since `s₁ < t₁`)!
      have hdisj1 : ∀ i : N5_3.SideDisks .right x₁,
          ¬ ((N5_3.sideRepresentative i).last ≤ s₁ ∧ t₁ ≤ (N5_3.sideRepresentative i).first) := fun i ⟨h1, h2⟩ =>
        by linarith [(N5_3.side_rep_info i).1.2.1, hs1t1]
      have hdisj2 : ∀ j : N5_3.SideDisks .right x₂,
          ¬ ((N5_3.sideRepresentative j).last ≤ s₂ ∧ t₂ ≤ (N5_3.sideRepresentative j).first) := fun j ⟨h1, h2⟩ =>
        by linarith [(N5_3.side_rep_info j).1.2.1, hs2t2]
      let eS : {i // P₁ i} ≃ {j // P₂ j} :=
        { toFun := fun i =>
            if h : (N5_3.sideRepresentative i.1).last ≤ s₁ then ⟨(eL ⟨i.1, h⟩).1, Or.inl (eL ⟨i.1, h⟩).2⟩
            else ⟨(eR ⟨i.1, i.2.resolve_left h⟩).1, Or.inr (eR ⟨i.1, i.2.resolve_left h⟩).2⟩
          invFun := fun j =>
            if h : (N5_3.sideRepresentative j.1).last ≤ s₂ then ⟨(eL.symm ⟨j.1, h⟩).1, Or.inl (eL.symm ⟨j.1, h⟩).2⟩
            else ⟨(eR.symm ⟨j.1, j.2.resolve_left h⟩).1, Or.inr (eR.symm ⟨j.1, j.2.resolve_left h⟩).2⟩
          left_inv := fun i => by
            by_cases h : (N5_3.sideRepresentative i.1).last ≤ s₁
            · simp [h, (eL ⟨i.1, h⟩).2]
            · have h2 : ¬ (N5_3.sideRepresentative (eR ⟨i.1, i.2.resolve_left h⟩).1).last ≤ s₂ :=
                fun hl => hdisj2 _ ⟨hl, (eR ⟨i.1, i.2.resolve_left h⟩).2⟩
              simp [h, h2]
          right_inv := fun j => by
            by_cases h : (N5_3.sideRepresentative j.1).last ≤ s₂
            · simp [h, (eL.symm ⟨j.1, h⟩).2]
            · have h2 : ¬ (N5_3.sideRepresentative (eR.symm ⟨j.1, j.2.resolve_left h⟩).1).last ≤ s₁ :=
                fun hl => hdisj1 _ ⟨hl, (eR.symm ⟨j.1, j.2.resolve_left h⟩).2⟩
              simp [h, h2] }
      have heS_law : ∀ i : {i // P₁ i}, L₁ i.1 = L₂ (eS i).1 := fun i => by
        by_cases h : (N5_3.sideRepresentative i.1).last ≤ s₁
        · simp [eS, h, heL_law ⟨i.1, h⟩]
        · simp [eS, h, heR_law ⟨i.1, i.2.resolve_left h⟩]
      -- Couple `{i // P₁ i}` and `{j // P₂ j}` DIAGONALLY, and `{i // ¬ P₁ i}` and `{j // ¬ P₂ j}` INDEPENDENTLY!
      set μS1 := Measure.infinitePi (fun i : {i // P₁ i} => L₁ i.1)
      set μM1 := Measure.infinitePi (fun i : {i // ¬ P₁ i} => L₁ i.1)
      set μM2 := Measure.infinitePi (fun j : {j // ¬ P₂ j} => L₂ j.1)
      let diagS : ({i // P₁ i} → Curve) → ({i // P₁ i} → Curve) × ({j // P₂ j} → Curve) :=
        fun Y => (Y, fun j => Y (eS.symm j))
      have hdiagS_m : Measurable diagS := measurable_id.prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply (eS.symm j))
      set JS := μS1.map diagS
      set JM := μM1.prod μM2
      -- Reassemble into a measure `μ` on `(SideDisks .right x₁ → Curve) × (SideDisks .right x₂ → Curve)`!
      let re1 : ({i // P₁ i} → Curve) × ({i // ¬ P₁ i} → Curve) → (N5_3.SideDisks .right x₁ → Curve) :=
        fun p i => if h : P₁ i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      let re2 : ({j // P₂ j} → Curve) × ({j // ¬ P₂ j} → Curve) → (N5_3.SideDisks .right x₂ → Curve) :=
        fun p j => if h : P₂ j then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
      let re : (({i // P₁ i} → Curve) × ({j // P₂ j} → Curve)) × (({i // ¬ P₁ i} → Curve) × ({j // ¬ P₂ j} → Curve)) →
          (N5_3.SideDisks .right x₁ → Curve) × (N5_3.SideDisks .right x₂ → Curve) :=
        fun q => (re1 (q.1.1, q.2.1), re2 (q.1.2, q.2.2))
      have hre1_m : Measurable re1 := measurable_pi_iff.2 fun i => by
        by_cases h : P₁ i
        · simp only [re1, dif_pos h]; exact (measurable_pi_apply (⟨i, h⟩ : {i // P₁ i})).comp measurable_fst
        · simp only [re1, dif_neg h]; exact (measurable_pi_apply (⟨i, h⟩ : {i // ¬ P₁ i})).comp measurable_snd
      have hre2_m : Measurable re2 := measurable_pi_iff.2 fun j => by
        by_cases h : P₂ j
        · simp only [re2, dif_pos h]; exact (measurable_pi_apply (⟨j, h⟩ : {j // P₂ j})).comp measurable_fst
        · simp only [re2, dif_neg h]; exact (measurable_pi_apply (⟨j, h⟩ : {j // ¬ P₂ j})).comp measurable_snd
      have hre_m : Measurable re :=
        (hre1_m.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
          (hre2_m.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
      set μ := (JS.prod JM).map re
      haveI : IsProbabilityMeasure JS := (Measure.isProbabilityMeasure_map_iff hdiagS_m.aemeasurable).2 inferInstance
      haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hre_m.aemeasurable).2 inferInstance
      -- Marginals of `μ` are LITERALLY `Measure.infinitePi L₁` and `Measure.infinitePi L₂` (by `infinitePi_equiv_prod`!)!
      have hμ1 : μ.map Prod.fst = Measure.infinitePi L₁ := by
        rw [Measure.map_map measurable_fst hre_m]
        have hfac : Prod.fst ∘ re = re1 ∘ Prod.map Prod.fst Prod.fst := rfl
        rw [hfac, ← Measure.map_map hre1_m (measurable_fst.prodMap measurable_fst),
          (Measure.map_prod_map JS JM measurable_fst measurable_fst).symm]
        have hJS1 : JS.map Prod.fst = μS1 := by rw [Measure.map_map measurable_fst hdiagS_m]; exact Measure.map_id
        have hJM1 : JM.map Prod.fst = μM1 := by
          unfold JM; rw [Measure.map_fst_prod, measure_univ, one_smul]
        rw [hJS1, hJM1]; dsimp only [re1, μS1, μM1]; convert infinitePi_equiv_prod L₁ P₁
      have hμ2 : μ.map Prod.snd = Measure.infinitePi L₂ := by
        rw [Measure.map_map measurable_snd hre_m]
        have hfac : Prod.snd ∘ re = re2 ∘ Prod.map Prod.snd Prod.snd := rfl
        rw [hfac, ← Measure.map_map hre2_m (measurable_snd.prodMap measurable_snd),
          (Measure.map_prod_map JS JM measurable_snd measurable_snd).symm]
        have hJS2 : JS.map Prod.snd = Measure.infinitePi (fun j : {j // P₂ j} => L₂ j.1) := by
          rw [Measure.map_map measurable_snd hdiagS_m]
          exact infinitePi_map_reindex _ _ eS fun i => heS_law i
        have hJM2 : JM.map Prod.snd = μM2 := by
          unfold JM; rw [Measure.map_snd_prod, measure_univ, one_smul]
        rw [hJS2, hJM2]; dsimp only [re2, μM2]; convert infinitePi_equiv_prod L₂ P₂
      -- Every `i : {i // ¬ P₁ i}` satisfies `s₁ ≤ first` and `last ≤ t₁` (by `N5_3.gap_side`!), and similarly for `x₂`!
      have hmid1_sub : ∀ i : {i // ¬ P₁ i}, s₁ ≤ (N5_3.sideRepresentative i.1).first ∧ (N5_3.sideRepresentative i.1).last ≤ t₁ := by
        intro i
        have hnot := i.2; simp only [P₁, not_or, not_le] at hnot
        obtain ⟨hp, hps, -⟩ := N5_3.side_rep_info i.1
        have hgap := N5_3.gap_side hc₁ hp hps
        have hsc : s₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨hs10.le, (hs1t1.trans ht11).le⟩, subset_closure hs1R⟩
        have htc : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans hs1t1).le, ht11.le⟩, subset_closure ht1R⟩
        exact ⟨by by_contra hlt; push_neg at hlt; exact Set.disjoint_left.1 hgap ⟨hlt, hnot.1⟩ hsc,
          by by_contra hgt; push_neg at hgt; exact Set.disjoint_left.1 hgap ⟨hnot.2, hgt⟩ htc⟩
      have hmid2_sub : ∀ j : {j // ¬ P₂ j}, s₂ ≤ (N5_3.sideRepresentative j.1).first ∧ (N5_3.sideRepresentative j.1).last ≤ t₂ := by
        intro j
        have hnot := j.2; simp only [P₂, not_or, not_le] at hnot
        obtain ⟨hp, hps, -⟩ := N5_3.side_rep_info j.1
        have hgap := N5_3.gap_side hc₂ hp hps
        have hsc : s₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨hs20.le, (hs2t2.trans ht21).le⟩, subset_closure (hs_eq ▸ hs1R)⟩
        have htc : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans hs2t2).le, ht21.le⟩, subset_closure (ht_eq ▸ ht1R)⟩
        exact ⟨by by_contra hlt; push_neg at hlt; exact Set.disjoint_left.1 hgap ⟨hlt, hnot.1⟩ hsc,
          by by_contra hgt; push_neg at hgt; exact Set.disjoint_left.1 hgap ⟨hnot.2, hgt⟩ htc⟩
      -- Show `0 < JM (GoodM₁ ×ˢ GoodM₂)` from `hmid_pos`, hence `0 < μ {q | SameEndsOff .left ...}`!
      have hposM1 : 0 < μM1 {Y | ∀ i : {i // ¬ P₁ i}, Disjoint (Y i).trace (closure Side.left.physicalRay)} := by
        -- Pull back from `hmid_pos` via the equivalence `{i // ¬ P₁ i} ≃ Mid₁`!
        let eM : {i // ¬ P₁ i} ≃ {i : N5_3.SideDisks .right x₁ // s₁ ≤ (N5_3.sideRepresentative i).first ∧ (N5_3.sideRepresentative i).last ≤ t₁} :=
          { toFun := fun i => ⟨i.1, hmid1_sub i⟩
            invFun := fun i => ⟨i.1, fun h => h.elim (fun h1 => by linarith [i.2.1, (N5_3.side_rep_info i.1).1.2.1])
              (fun h2 => by linarith [i.2.2, (N5_3.side_rep_info i.1).1.2.1])⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have h1 := hmid_pos x₁ hc₁ L₁ (fun _ => rfl) s₁ t₁ hs10 hs1t1.le ht11 hs1R ht1R
        exact infinitePi_pos_disjoint_reindex (fun i : {i // ¬ P₁ i} => L₁ i.1) _ eM (fun _ => rfl) isClosed_closure.isCompact h1
      have hposM2 : 0 < μM2 {Y | ∀ j : {j // ¬ P₂ j}, Disjoint (Y j).trace (closure Side.left.physicalRay)} := by
        let eM : {j // ¬ P₂ j} ≃ {j : N5_3.SideDisks .right x₂ // s₂ ≤ (N5_3.sideRepresentative j).first ∧ (N5_3.sideRepresentative j).last ≤ t₂} :=
          { toFun := fun j => ⟨j.1, hmid2_sub j⟩
            invFun := fun j => ⟨j.1, fun h => h.elim (fun h1 => by linarith [j.2.1, (N5_3.side_rep_info j.1).1.2.1])
              (fun h2 => by linarith [j.2.2, (N5_3.side_rep_info j.1).1.2.1])⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have h1 := hmid_pos x₂ hc₂ L₂ (fun _ => rfl) s₂ t₂ hs20 hs2t2.le ht21 (hs_eq ▸ hs1R) (ht_eq ▸ ht1R)
        exact infinitePi_pos_disjoint_reindex (fun j : {j // ¬ P₂ j} => L₂ j.1) _ eM (fun _ => rfl) isClosed_closure.isCompact h1
      -- Combine via `hpush_finish`: on `re (q)` with `q.1 ∈ range diagS` and `q.2 ∈ GoodM₁ ×ˢ GoodM₂` and `SidePiece` a.e.,
      -- `pastedPath hc₁ h₁` and `pastedPath hc₂ h₂` agree on `[0, Phi sᵢ]` and `[Phi tᵢ, 1]`, and avoid `closure (.left.physicalRay)` on `[Phi sᵢ, Phi tᵢ]`!
      refine hpush_finish μ inferInstance (by rw [hμ1]) (by rw [hμ2]) ?_
      have hprod_pos : 0 < (JS.prod JM) (univ ×ˢ ({Y | ∀ i, Disjoint (Y i).trace (closure Side.left.physicalRay)} ×ˢ
          {Y | ∀ j, Disjoint (Y j).trace (closure Side.left.physicalRay)})) := by
        rw [Measure.prod_prod, measure_univ, one_mul, Measure.prod_prod]
        exact ENNReal.mul_pos hposM1.ne' hposM2.ne'
      have hae_sp1 : ∀ᵐ q ∂JS.prod JM, ∀ i, N5_3.SidePiece .right x₁ i ((re q).1 i) := by
        have h1 : ∀ᵐ p ∂μ, ∀ i, N5_3.SidePiece .right x₁ i (p.1 i) :=
          ae_of_ae_map measurable_fst.aemeasurable (hμ1.symm ▸ hP₁_piece)
        exact ae_of_ae_map hre_m.aemeasurable h1
      have hae_sp2 : ∀ᵐ q ∂JS.prod JM, ∀ j, N5_3.SidePiece .right x₂ j ((re q).2 j) := by
        have h2 : ∀ᵐ p ∂μ, ∀ j, N5_3.SidePiece .right x₂ j (p.2 j) :=
          ae_of_ae_map measurable_snd.aemeasurable (hμ2.symm ▸ hP₂_piece)
        exact ae_of_ae_map hre_m.aemeasurable h2
      have hae_diag : ∀ᵐ q ∂JS.prod JM, ∀ i : {i // P₁ i}, (re q).1 i.1 = (re q).2 (eS i).1 := by
        have h1 : ∀ᵐ p ∂JS, p.2 = fun j => p.1 (eS.symm j) := by
          unfold JS; refine (ae_map_iff hdiagS_m.aemeasurable
            (measurableSet_eq_fun measurable_snd (measurable_pi_iff.2 fun j => (measurable_pi_apply (eS.symm j)).comp measurable_fst))).2
            (Eventually.of_forall fun _ => rfl)
        have hJS_fst : (JS.prod JM).map Prod.fst = JS := by rw [Measure.map_fst_prod, measure_univ, one_smul]
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (by rwa [hJS_fst])] with q hq i
        have hq' := congrFun hq (eS i)
        change (if h : P₁ i.1 then q.1.1 ⟨i.1, h⟩ else q.2.1 ⟨i.1, h⟩) =
          (if h : P₂ (eS i).1 then q.1.2 ⟨(eS i).1, h⟩ else q.2.2 ⟨(eS i).1, h⟩)
        rw [dif_pos i.2, dif_pos (eS i).2, hq', Equiv.symm_apply_apply]
      refine hprod_pos.trans_le ((measure_mono_ae ?_).trans (Measure.le_map_apply hre_m.aemeasurable _))
      filter_upwards [hae_sp1, hae_sp2, hae_diag] with q hsp1 hsp2 hdiag ⟨_, hM1, hM2⟩
      refine ⟨hsp1, hsp2, ?_⟩
      -- Prove `SameEndsOff .left (pastedPath hc₁ hsp1) (pastedPath hc₂ hsp2)` at the pasted times of `s₁, t₁` and `s₂, t₂`!
      set y₁ := N5_3.pastedPath hc₁ hsp1
      set y₂ := N5_3.pastedPath hc₂ hsp2
      set a₁ := StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) s₁
      set b₁ := StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) t₁
      set a₂ := StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) s₂
      set b₂ := StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) t₂
      have hsc1 : s₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨hs10.le, (hs1t1.trans ht11).le⟩, subset_closure hs1R⟩
      have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans hs1t1).le, ht11.le⟩, subset_closure ht1R⟩
      have hsc2 : s₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨hs20.le, (hs2t2.trans ht21).le⟩, subset_closure (hs_eq ▸ hs1R)⟩
      have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans hs2t2).le, ht21.le⟩, subset_closure (ht_eq ▸ ht1R)⟩
      have hrun_s1 : y₁.run a₁ = x₁.run s₁ := by
        rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) s₁]
        change N5_3.pasteRun hc₁ (re q).1 (projIcc 0 1 zero_le_one s₁ : ℝ) = x₁.run s₁
        rw [projIcc_of_mem zero_le_one hsc1.1]; exact N5_3.paste_contact hc₁ hsc1
      have hrun_t1 : y₁.run b₁ = x₁.run t₁ := by
        rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) t₁]
        change N5_3.pasteRun hc₁ (re q).1 (projIcc 0 1 zero_le_one t₁ : ℝ) = x₁.run t₁
        rw [projIcc_of_mem zero_le_one htc1.1]; exact N5_3.paste_contact hc₁ htc1
      have hrun_s2 : y₂.run a₂ = x₂.run s₂ := by
        rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) s₂]
        change N5_3.pasteRun hc₂ (re q).2 (projIcc 0 1 zero_le_one s₂ : ℝ) = x₂.run s₂
        rw [projIcc_of_mem zero_le_one hsc2.1]; exact N5_3.paste_contact hc₂ hsc2
      have hrun_t2 : y₂.run b₂ = x₂.run t₂ := by
        rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) t₂]
        change N5_3.pasteRun hc₂ (re q).2 (projIcc 0 1 zero_le_one t₂ : ℝ) = x₂.run t₂
        rw [projIcc_of_mem zero_le_one htc2.1]; exact N5_3.paste_contact hc₂ htc2
      have ha1_pos : 0 < a₁ := lt_of_le_of_ne (StrongMarkov.phr_mem _ _).1 (fun h0 => by
        have := (N5_3.pasted_chord hc₁ hsp1).1
        rw [show (N5_3.pastedPath hc₁ hsp1).start = y₁.run 0 from rfl, h0, hrun_s1] at this
        exact hs10.ne' (hx₁.1 hsc1.1 unitInterval.zero_mem (this.trans hx₁.2.1.1.symm)))
      have hb1_lt1 : b₁ < 1 := lt_of_le_of_ne (StrongMarkov.phr_mem _ _).2 (fun h1 => by
        have := (N5_3.pasted_chord hc₁ hsp1).2.1
        rw [show (N5_3.pastedPath hc₁ hsp1).finish = y₁.run 1 from rfl, ← h1, hrun_t1] at this
        exact ht11.ne (hx₁.1 htc1.1 unitInterval.one_mem (this.trans hx₁.2.1.2.1.symm)))
      have ha2_pos : 0 < a₂ := lt_of_le_of_ne (StrongMarkov.phr_mem _ _).1 (fun h0 => by
        have := (N5_3.pasted_chord hc₂ hsp2).1
        rw [show (N5_3.pastedPath hc₂ hsp2).start = y₂.run 0 from rfl, h0, hrun_s2] at this
        exact hs20.ne' (hx₂.1 hsc2.1 unitInterval.zero_mem (this.trans hx₂.2.1.1.symm)))
      have hb2_lt1 : b₂ < 1 := lt_of_le_of_ne (StrongMarkov.phr_mem _ _).2 (fun h1 => by
        have := (N5_3.pasted_chord hc₂ hsp2).2.1
        rw [show (N5_3.pastedPath hc₂ hsp2).finish = y₂.run 1 from rfl, ← h1, hrun_t2] at this
        exact ht21.ne (hx₂.1 htc2.1 unitInterval.one_mem (this.trans hx₂.2.1.2.1.symm)))
      have ha1b1 : a₁ ≤ b₁ := StrongMarkov.monotone_phr _ hs1t1.le
      have ha2b2 : a₂ ≤ b₂ := StrongMarkov.monotone_phr _ hs2t2.le
      -- Agreement on `[0, a₁]` / `[0, a₂]` and `[b₁, 1]` / `[b₂, 1]` via `N6_4.eq_of_trace`!
      have htr_init : (y₁.part 0 a₁).trace = (y₂.part 0 a₂).trace := by
        conv_lhs => rw [← StrongMarkov.phr_zero (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1))]
        conv_rhs => rw [← StrongMarkov.phr_zero (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2))]
        rw [trace_pasted_part hc₁ hsp1 ⟨le_rfl, zero_le_one⟩ hsc1.1 hs10.le,
          trace_pasted_part hc₂ hsp2 ⟨le_rfl, zero_le_one⟩ hsc2.1 hs20.le]
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          by_cases htc : t ∈ N5_3.sideContacts .right x₁
          · rw [N5_3.paste_contact hc₁ htc]
            have hmem2 : x₁.run t ∈ (x₂.part 0 s₂).trace := by
              rw [← hs_part, N15_1.trace_part x₁ le_rfl hs10.le (hs1t1.trans ht11).le]; exact ⟨t, ht, rfl⟩
            rw [N15_1.trace_part x₂ le_rfl hs20.le (hs2t2.trans ht21).le] at hmem2
            obtain ⟨r, hr, hre⟩ := hmem2
            exact ⟨r, hr, (N5_3.paste_contact hc₂ ⟨⟨hr.1, hr.2.trans (hs2t2.trans ht21).le⟩, by change x₂.run r ∈ N5_3.sideShore .right; rw [hre]; exact htc.2⟩).trans hre⟩
          · obtain ⟨p, hp, hps, htp⟩ := N5_3.interval_exists hc₁ ⟨ht.1, ht.2.trans (hs1t1.trans ht11).le⟩ htc
            set i := N5_3.sideDiskOf hp hps
            have hi_last : (N5_3.sideRepresentative i).last ≤ s₁ := by
              obtain ⟨-, hl_eq⟩ := N5_3.times_of_dom hc₁ (N5_3.side_rep_info i).1 hp (N5_3.side_rep_info i).2.2
              rw [hl_eq]
              by_contra hgt; push_neg at hgt
              exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp hps) ⟨htp.1.trans_le ht.2, hgt⟩ hsc1
            have hz_in : N5_3.pasteRun hc₁ (re q).1 t ∈ ((re q).1 i).trace := by
              rw [N5_3.in_pasted hc₁ hsp1 hp hps]; exact ⟨t, Ioo_subset_Icc_self htp, rfl⟩
            have hdiag_i := hdiag ⟨i, Or.inl hi_last⟩
            have heS_i : eS ⟨i, Or.inl hi_last⟩ = ⟨(eL ⟨i, hi_last⟩).1, Or.inl (eL ⟨i, hi_last⟩).2⟩ := by simp [eS, hi_last]
            rw [heS_i] at hdiag_i
            rw [hdiag_i] at hz_in
            set j := (eL ⟨i, hi_last⟩).1
            obtain ⟨hp2, hp2s, hp2dom⟩ := N5_3.side_rep_info j
            have hj_eq : N5_3.sideDiskOf hp2 hp2s = j := Subtype.ext hp2dom
            rw [← hj_eq, N5_3.in_pasted hc₂ hsp2 hp2 hp2s] at hz_in
            obtain ⟨r, hr, hre⟩ := hz_in
            exact ⟨r, ⟨hp2.1.trans hr.1, hr.2.trans (eL ⟨i, hi_last⟩).2⟩, hre⟩
        · rintro ⟨t, ht, rfl⟩
          by_cases htc : t ∈ N5_3.sideContacts .right x₂
          · rw [N5_3.paste_contact hc₂ htc]
            have hmem1 : x₂.run t ∈ (x₁.part 0 s₁).trace := by
              rw [hs_part, N15_1.trace_part x₂ le_rfl hs20.le (hs2t2.trans ht21).le]; exact ⟨t, ht, rfl⟩
            rw [N15_1.trace_part x₁ le_rfl hs10.le (hs1t1.trans ht11).le] at hmem1
            obtain ⟨r, hr, hre⟩ := hmem1
            exact ⟨r, hr, (N5_3.paste_contact hc₁ ⟨⟨hr.1, hr.2.trans (hs1t1.trans ht11).le⟩, by change x₁.run r ∈ N5_3.sideShore .right; rw [hre]; exact htc.2⟩).trans hre⟩
          · obtain ⟨p, hp, hps, htp⟩ := N5_3.interval_exists hc₂ ⟨ht.1, ht.2.trans (hs2t2.trans ht21).le⟩ htc
            set j := N5_3.sideDiskOf hp hps
            have hj_last : (N5_3.sideRepresentative j).last ≤ s₂ := by
              obtain ⟨-, hl_eq⟩ := N5_3.times_of_dom hc₂ (N5_3.side_rep_info j).1 hp (N5_3.side_rep_info j).2.2
              rw [hl_eq]
              by_contra hgt; push_neg at hgt
              exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp hps) ⟨htp.1.trans_le ht.2, hgt⟩ hsc2
            have hz_in : N5_3.pasteRun hc₂ (re q).2 t ∈ ((re q).2 j).trace := by
              rw [N5_3.in_pasted hc₂ hsp2 hp hps]; exact ⟨t, Ioo_subset_Icc_self htp, rfl⟩
            set i := (eL.symm ⟨j, hj_last⟩).1
            have hdiag_i' : (re q).1 i = (re q).2 j := by
              have h := hdiag ⟨i, Or.inl (eL.symm ⟨j, hj_last⟩).2⟩
              have he : (eS ⟨i, Or.inl (eL.symm ⟨j, hj_last⟩).2⟩).1 = j := by
                have hif : eS ⟨i, Or.inl (eL.symm ⟨j, hj_last⟩).2⟩ = ⟨(eL ⟨i, (eL.symm ⟨j, hj_last⟩).2⟩).1, Or.inl (eL ⟨i, (eL.symm ⟨j, hj_last⟩).2⟩).2⟩ := by
                  change (if h' : (N5_3.sideRepresentative i).last ≤ s₁ then _ else _) = _; rw [dif_pos (eL.symm ⟨j, hj_last⟩).2]
                rw [hif]
                change (eL (eL.symm ⟨j, hj_last⟩)).1 = j
                rw [Equiv.apply_symm_apply]
              rwa [he] at h
            rw [← hdiag_i'] at hz_in
            obtain ⟨hp1, hp1s, hp1dom⟩ := N5_3.side_rep_info i
            have hi_eq : N5_3.sideDiskOf hp1 hp1s = i := Subtype.ext hp1dom
            rw [← hi_eq, N5_3.in_pasted hc₁ hsp1 hp1 hp1s] at hz_in
            obtain ⟨r, hr, hre⟩ := hz_in
            exact ⟨r, ⟨hp1.1.trans hr.1, hr.2.trans (eL.symm ⟨j, hj_last⟩).2⟩, hre⟩
      have htr_term : (y₁.part b₁ 1).trace = (y₂.part b₂ 1).trace := by
        conv_lhs => rw [← StrongMarkov.phr_one (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1))]
        conv_rhs => rw [← StrongMarkov.phr_one (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2))]
        rw [trace_pasted_part hc₁ hsp1 htc1.1 ⟨zero_le_one, le_rfl⟩ ht11.le,
          trace_pasted_part hc₂ hsp2 htc2.1 ⟨zero_le_one, le_rfl⟩ ht21.le]
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          by_cases htc : t ∈ N5_3.sideContacts .right x₁
          · rw [N5_3.paste_contact hc₁ htc]
            have hmem2 : x₁.run t ∈ (x₂.part t₂ 1).trace := by
              rw [← ht_part, N15_1.trace_part x₁ (hs10.trans hs1t1).le ht11.le le_rfl]; exact ⟨t, ht, rfl⟩
            rw [N15_1.trace_part x₂ (hs20.trans hs2t2).le ht21.le le_rfl] at hmem2
            obtain ⟨r, hr, hre⟩ := hmem2
            exact ⟨r, hr, (N5_3.paste_contact hc₂ ⟨⟨(hs20.trans hs2t2).le.trans hr.1, hr.2⟩, by change x₂.run r ∈ N5_3.sideShore .right; rw [hre]; exact htc.2⟩).trans hre⟩
          · obtain ⟨p, hp, hps, htp⟩ := N5_3.interval_exists hc₁ ⟨(hs10.trans hs1t1).le.trans ht.1, ht.2⟩ htc
            set i := N5_3.sideDiskOf hp hps
            have hi_first : t₁ ≤ (N5_3.sideRepresentative i).first := by
              obtain ⟨hf_eq, -⟩ := N5_3.times_of_dom hc₁ (N5_3.side_rep_info i).1 hp (N5_3.side_rep_info i).2.2
              rw [hf_eq]
              by_contra hlt; push_neg at hlt
              exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp hps) ⟨hlt, ht.1.trans_lt htp.2⟩ htc1
            have hz_in : N5_3.pasteRun hc₁ (re q).1 t ∈ ((re q).1 i).trace := by
              rw [N5_3.in_pasted hc₁ hsp1 hp hps]; exact ⟨t, Ioo_subset_Icc_self htp, rfl⟩
            have hdiag_i := hdiag ⟨i, Or.inr hi_first⟩
            have hnotL : ¬ (N5_3.sideRepresentative i).last ≤ s₁ := fun hl => hdisj1 i ⟨hl, hi_first⟩
            have heS_i : (eS ⟨i, Or.inr hi_first⟩).1 = (eR ⟨i, hi_first⟩).1 := by simp [eS, hnotL]
            rw [heS_i] at hdiag_i; rw [hdiag_i] at hz_in
            set j := (eR ⟨i, hi_first⟩).1
            obtain ⟨hp2, hp2s, hp2dom⟩ := N5_3.side_rep_info j
            have hj_eq : N5_3.sideDiskOf hp2 hp2s = j := Subtype.ext hp2dom
            rw [← hj_eq, N5_3.in_pasted hc₂ hsp2 hp2 hp2s] at hz_in
            obtain ⟨r, hr, hre⟩ := hz_in
            exact ⟨r, ⟨(eR ⟨i, hi_first⟩).2.trans hr.1, hr.2.trans hp2.2.2.1⟩, hre⟩
        · rintro ⟨t, ht, rfl⟩
          by_cases htc : t ∈ N5_3.sideContacts .right x₂
          · rw [N5_3.paste_contact hc₂ htc]
            have hmem1 : x₂.run t ∈ (x₁.part t₁ 1).trace := by
              rw [ht_part, N15_1.trace_part x₂ (hs20.trans hs2t2).le ht21.le le_rfl]; exact ⟨t, ht, rfl⟩
            rw [N15_1.trace_part x₁ (hs10.trans hs1t1).le ht11.le le_rfl] at hmem1
            obtain ⟨r, hr, hre⟩ := hmem1
            exact ⟨r, hr, (N5_3.paste_contact hc₁ ⟨⟨(hs10.trans hs1t1).le.trans hr.1, hr.2⟩, by change x₁.run r ∈ N5_3.sideShore .right; rw [hre]; exact htc.2⟩).trans hre⟩
          · obtain ⟨p, hp, hps, htp⟩ := N5_3.interval_exists hc₂ ⟨(hs20.trans hs2t2).le.trans ht.1, ht.2⟩ htc
            set j := N5_3.sideDiskOf hp hps
            have hj_first : t₂ ≤ (N5_3.sideRepresentative j).first := by
              obtain ⟨hf_eq, -⟩ := N5_3.times_of_dom hc₂ (N5_3.side_rep_info j).1 hp (N5_3.side_rep_info j).2.2
              rw [hf_eq]
              by_contra hlt; push_neg at hlt
              exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp hps) ⟨hlt, ht.1.trans_lt htp.2⟩ htc2
            have hz_in : N5_3.pasteRun hc₂ (re q).2 t ∈ ((re q).2 j).trace := by
              rw [N5_3.in_pasted hc₂ hsp2 hp hps]; exact ⟨t, Ioo_subset_Icc_self htp, rfl⟩
            set i := (eR.symm ⟨j, hj_first⟩).1
            have hnotL : ¬ (N5_3.sideRepresentative i).last ≤ s₁ := fun hl => hdisj1 i ⟨hl, (eR.symm ⟨j, hj_first⟩).2⟩
            have hdiag_i' : (re q).1 i = (re q).2 j := by
              have h := hdiag ⟨i, Or.inr (eR.symm ⟨j, hj_first⟩).2⟩
              have he : (eS ⟨i, Or.inr (eR.symm ⟨j, hj_first⟩).2⟩).1 = j := by
                have hif : eS ⟨i, Or.inr (eR.symm ⟨j, hj_first⟩).2⟩ = ⟨(eR ⟨i, (eR.symm ⟨j, hj_first⟩).2⟩).1, Or.inr (eR ⟨i, (eR.symm ⟨j, hj_first⟩).2⟩).2⟩ := by
                  change (if h' : (N5_3.sideRepresentative i).last ≤ s₁ then _ else _) = _; rw [dif_neg hnotL]
                rw [hif]
                change (eR (eR.symm ⟨j, hj_first⟩)).1 = j
                rw [Equiv.apply_symm_apply]
              rwa [he] at h
            rw [← hdiag_i'] at hz_in
            obtain ⟨hp1, hp1s, hp1dom⟩ := N5_3.side_rep_info i
            have hi_eq : N5_3.sideDiskOf hp1 hp1s = i := Subtype.ext hp1dom
            rw [← hi_eq, N5_3.in_pasted hc₁ hsp1 hp1 hp1s] at hz_in
            obtain ⟨r, hr, hre⟩ := hz_in
            exact ⟨r, ⟨(eR.symm ⟨j, hj_first⟩).2.trans hr.1, hr.2.trans hp1.2.2.1⟩, hre⟩
      -- Middle disjointness from `closure (.left.physicalRay)`!
      have hdisj_mid : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c)
          {Y : N5_3.SideDisks .right c → Curve} (hY : ∀ i, N5_3.SidePiece .right c i (Y i))
          {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
          (hsR : c.run s ∈ Side.right.physicalRay) (htR : c.run t ∈ Side.right.physicalRay)
          (hmid_av : ∀ i : N5_3.SideDisks .right c, s ≤ (N5_3.sideRepresentative i).first →
            (N5_3.sideRepresentative i).last ≤ t → Disjoint (Y i).trace (closure Side.left.physicalRay)),
          Disjoint ((N5_3.pastedPath hc hY).part (StrongMarkov.phr (N5_3.pasteRaw hc hY) s)
            (StrongMarkov.phr (N5_3.pasteRaw hc hY) t)).trace (closure Side.left.physicalRay) := by
        intro c hc Y hY s t hs0 hst ht1 hsR htR hmid_av
        rw [trace_pasted_part hc hY ⟨hs0.le, hst.trans ht1.le⟩ ⟨hs0.le.trans hst, ht1.le⟩ hst, Set.disjoint_left]
        rintro _ ⟨r, hr, rfl⟩ hmemL
        by_cases hrc : r ∈ N5_3.sideContacts .right c
        · rw [N5_3.paste_contact hc hrc] at hmemL
          have hmono := N5_3.side_contact_order (side := .right) hc
          have h1 := hmono.monotoneOn ⟨⟨hs0.le, hst.trans ht1.le⟩, subset_closure hsR⟩ hrc hr.1
          have h2 := hmono.monotoneOn hrc ⟨⟨hs0.le.trans hst, ht1.le⟩, subset_closure htR⟩ hr.2
          have hR := mem_physicalRay_of_height_between hsR htR h1 h2 hrc.2
          obtain ⟨x0, hx0, hx0e⟩ := hR
          rw [← hx0e, closure_left_physicalRay] at hmemL
          rcases hmemL with ⟨x', hx', hxe⟩ | hpole
          · have : x' = x0 := Complex.ofReal_injective (OnePoint.coe_injective hxe)
            have h1 : (0 : ℝ) < (1 : ℝ) * x0 := hx0
            have h2 : x' ≤ 0 := hx'
            linarith
          · exact OnePoint.coe_ne_infty _ hpole
        · obtain ⟨p, hp, hps, hrp⟩ := N5_3.interval_exists hc ⟨hs0.le.trans hr.1, hr.2.trans ht1.le⟩ hrc
          set i := N5_3.sideDiskOf hp hps
          obtain ⟨hf_eq, hl_eq⟩ := N5_3.times_of_dom hc (N5_3.side_rep_info i).1 hp (N5_3.side_rep_info i).2.2
          have hi1 : s ≤ (N5_3.sideRepresentative i).first := by
            rw [hf_eq]; by_contra hlt; push_neg at hlt
            exact Set.disjoint_left.1 (N5_3.gap_side hc hp hps) ⟨hlt, hr.1.trans_lt hrp.2⟩ ⟨⟨hs0.le, hst.trans ht1.le⟩, subset_closure hsR⟩
          have hi2 : (N5_3.sideRepresentative i).last ≤ t := by
            rw [hl_eq]; by_contra hgt; push_neg at hgt
            exact Set.disjoint_left.1 (N5_3.gap_side hc hp hps) ⟨hrp.1.trans_le hr.2, hgt⟩ ⟨⟨hs0.le.trans hst, ht1.le⟩, subset_closure htR⟩
          have hmem_Y : N5_3.pasteRun hc Y r ∈ (Y i).trace := by
            rw [N5_3.in_pasted hc hY hp hps]; exact ⟨r, Ioo_subset_Icc_self hrp, rfl⟩
          exact Set.disjoint_left.1 (hmid_av i hi1 hi2) hmem_Y hmemL
      refine ⟨a₁, b₁, a₂, b₂, ha1_pos, ha1b1, hb1_lt1, ha2_pos, ha2b2, hb2_lt1,
        N6_4.eq_of_trace (N4_5B.simple_part (N5_3.pasted_simple hc₁ hsp1) le_rfl ha1_pos (ha1b1.trans hb1_lt1.le))
          (N4_5B.simple_part (N5_3.pasted_simple hc₂ hsp2) le_rfl ha2_pos (ha2b2.trans hb2_lt1.le))
          htr_init (by rw [N1_1J.part_start, N1_1J.part_start]; exact (N5_3.pasted_chord hc₁ hsp1).1.trans (N5_3.pasted_chord hc₂ hsp2).1.symm)
          (by rw [N1_1J.part_finish, N1_1J.part_finish, hrun_s1, hrun_s2, hs_eq]),
        N6_4.eq_of_trace (N4_5B.simple_part (N5_3.pasted_simple hc₁ hsp1) (ha1_pos.le.trans ha1b1) hb1_lt1 le_rfl)
          (N4_5B.simple_part (N5_3.pasted_simple hc₂ hsp2) (ha2_pos.le.trans ha2b2) hb2_lt1 le_rfl)
          htr_term (by rw [N1_1J.part_start, N1_1J.part_start, hrun_t1, hrun_t2, ht_eq])
          (by rw [N1_1J.part_finish, N1_1J.part_finish]; exact (N5_3.pasted_chord hc₁ hsp1).2.1.trans (N5_3.pasted_chord hc₂ hsp2).2.1.symm),
        Set.disjoint_union_left.2 ⟨hdisj_mid x₁ hc₁ hsp1 hs10 hs1t1.le ht11 hs1R ht1R fun i hi1 hi2 => by
            have hnotP : ¬ P₁ i := fun h => h.elim (fun h1 => by linarith [(N5_3.side_rep_info i).1.2.1])
              (fun h2 => by linarith [(N5_3.side_rep_info i).1.2.1])
            simpa [re, re1, hnotP] using hM1 ⟨i, hnotP⟩,
          hdisj_mid x₂ hc₂ hsp2 hs20 hs2t2.le ht21 (hs_eq ▸ hs1R) (ht_eq ▸ ht1R) fun j hj1 hj2 => by
            have hnotP : ¬ P₂ j := fun h => h.elim (fun h1 => by linarith [(N5_3.side_rep_info j).1.2.1])
              (fun h2 => by linarith [(N5_3.side_rep_info j).1.2.1])
            simpa [re, re2, hnotP] using hM2 ⟨j, hnotP⟩⟩⟩
    · -- **Case C (`C0 ∧ ¬ Cinf`)**: shared visits near `0` up to `s₁, s₂`; LAST right visit `t₁, t₂` and terminal right pocket coupled by `terminal_pocket_couple`!
      -- Find the last right contact `t₁ ∈ [s₁, 1)` of `x₁` and `t₂ ∈ [s₂, 1)` of `x₂`!
      have hlast_pocket : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c) (hGX : GoodX k wX c)
          (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hsR : c.run s ∈ Side.right.physicalRay),
          ∃ (t r0 : ℝ) (q : Pocket), s ≤ t ∧ t < 1 ∧ 0 < r0 ∧ c.run t = realPt r0 ∧
            q.ofChord c ∧ q.side = .right ∧ q.first = t ∧ q.last = 1 ∧ q.entry = realPt r0 := by
        intro c hc hGX s hs0 hs1 hsR
        obtain ⟨M, hM, hdisjM⟩ := hGX.2.2.2.2.2.2.2.1 hCinf
        let S_R : Set ℝ := {u ∈ unitInterval | c.run u ∈ Side.right.physicalRay}
        have hSR_ne : S_R.Nonempty := ⟨s, ⟨hs0.le, hs1.le⟩, hsR⟩
        -- Since `c` misses `(M, ∞)`, `S_R` is contained in `{u ∈ [0, 1] | c.run u ∈ realPt '' Icc 0 M}`, which is compact!
        -- In fact, `S_R = {u ∈ [s, 1] | c.run u ∈ realPt '' Icc r_s M}` (closed in `[0, 1]`) has a MAXIMUM `t < 1`!
        obtain ⟨rs, hrs, hrse⟩ := hsR
        have hrs_pos : 0 < rs := by have : (0 : ℝ) < (1 : ℝ) * rs := hrs; linarith
        have hSR_cl : IsCompact {u ∈ Icc s 1 | c.run u ∈ realPt '' Icc rs M} :=
          isCompact_Icc.inter_right ((isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.preimage
            (N17_2Window.continuous_run c))
        have hs_mem : s ∈ {u ∈ Icc s 1 | c.run u ∈ realPt '' Icc rs M} := by
          refine ⟨⟨le_rfl, hs1.le⟩, rs, ⟨le_rfl, ?_⟩, hrse⟩
          by_contra hgt; push_neg at hgt
          exact Set.disjoint_left.1 hdisjM (by rw [Curve.realTrace, mem_preimage, hrse]; exact N9_8.run_mem_trace c s) hgt
        obtain ⟨t, ⟨htI, ⟨r0, hr0I, hr0e⟩⟩, htmax⟩ := hSR_cl.exists_isMaxOn ⟨s, hs_mem⟩ continuous_id.continuousOn
        have hr0_pos : 0 < r0 := lt_of_lt_of_le hrs_pos hr0I.1
        have ht_lt1 : t < 1 := lt_of_le_of_ne htI.2 (fun h1 => by
          have : realPt r0 = pole := hr0e.trans (h1 ▸ hc.2.2.1)
          exact OnePoint.coe_ne_infty _ this)
        have hgap : Disjoint (Ioo t 1) (N5_3.sideContacts .right c) := by
          rw [Set.disjoint_left]; intro u hu huc
          rcases N5_3.shore_cases huc.2 with hpole | ⟨x0, hx0, hx0e⟩
          · exact hu.2.ne (hc.1 huc.1 unitInterval.one_mem (hpole.trans hc.2.2.1.symm))
          · have hx0_nn : 0 ≤ x0 := by have : (0 : ℝ) ≤ (1 : ℝ) * x0 := hx0; linarith
            have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0_nn (fun h0 => by
              have : c.run u = pt 0 := hx0e.trans (by rw [← h0]; rfl)
              exact (hs0.trans_le (htI.1.trans hu.1.le)).ne' (hc.1 huc.1 unitInterval.zero_mem (this.trans hc.2.1.symm)))
            have hx0_leM : x0 ≤ M := by
              by_contra hgt; push_neg at hgt
              exact Set.disjoint_left.1 hdisjM (by rw [Curve.realTrace, mem_preimage, ← hx0e]; exact N9_8.run_mem_trace c u) hgt
            have hrs_le : rs ≤ x0 := by
              have hmono := N5_3.side_contact_order (side := .right) hc
              have hle := hmono.monotoneOn ⟨⟨hs0.le, hs1.le⟩, subset_closure ⟨rs, hrs, hrse⟩⟩ huc (htI.1.trans hu.1.le)
              simp only [Function.comp_apply, ← hrse, hx0e] at hle
              exact le_of_heightOf_realPt_le hrs_pos.le hx0_pos.le hle
            exact hu.1.not_ge (htmax ⟨⟨htI.1.trans hu.1.le, hu.2.le⟩, x0, ⟨hrs_le, hx0_leM⟩, hx0e.symm⟩)
        have htc : t ∈ N5_3.sideContacts .right c := ⟨⟨hs0.le.trans htI.1, htI.2⟩,
          subset_closure ⟨r0, by show 0 < (1 : ℝ) * r0; linarith, hr0e⟩⟩
        have h1c : 1 ∈ N5_3.sideContacts .right c := (N5_3.side_end_contacts (side := .right) hc.2).2
        obtain ⟨q, hq, hqs, hqf, hql⟩ := N5_3.between_contacts hc htc h1c ht_lt1 hgap
        exact ⟨t, r0, q, htI.1, ht_lt1, hr0_pos, hr0e.symm, hq, hqs, hqf, hql,
          hq.2.2.2.2.1.1.2.1.trans (hqf.symm ▸ hr0e.symm)⟩
      obtain ⟨t₁, r₁, q₁, hs1t1, ht11, hr1, ht1_eq, hq₁, hq₁s, hq₁f, hq₁l, hq₁e⟩ := hlast_pocket x₁ hc₁ hGX₁ s₁ hs10 (hs1u.trans (hu01.trans hu1)) hs1R
      obtain ⟨t₂, r₂, q₂, hs2t2, ht21, hr2, ht2_eq, hq₂, hq₂s, hq₂f, hq₂l, hq₂e⟩ := hlast_pocket x₂ hc₂ hGX₂ s₂ hs20 (hs2v.trans (hv01.trans hv1)) (hs_eq ▸ hs1R)
      set i₁_term := N5_3.sideDiskOf hq₁ hq₁s
      set i₂_term := N5_3.sideDiskOf hq₂ hq₂s
      -- Apply `terminal_pocket_couple` to `(q₁, q₂)`!
      set vt₁ := N5_3.pocketWord (N5_3.sideRepresentative i₁_term) wY (a - 2)
      set vt₂ := N5_3.pocketWord (N5_3.sideRepresentative i₂_term) wY (a - 2)
      obtain ⟨hqt1, hqt1s, hqt1dom⟩ := N5_3.side_rep_info i₁_term
      obtain ⟨hqt2, hqt2s, hqt2dom⟩ := N5_3.side_rep_info i₂_term
      obtain ⟨hf1_eq, hl1_eq⟩ := N5_3.times_of_dom hc₁ hqt1 hq₁ hqt1dom
      obtain ⟨hf2_eq, hl2_eq⟩ := N5_3.times_of_dom hc₂ hqt2 hq₂ hqt2dom
      obtain ⟨JT, hJT_prob, hJT1, hJT2, hJT_pos⟩ :=
        terminal_pocket_couple hk ha0 ha2 hwY hatY hc₁ hc₂ ⟨hu0.trans hu01, hu1⟩ ⟨hv0.trans hv01, hv1⟩ hterm
          hqt1 hqt1s (hl1_eq.trans hq₁l) hqt2 hqt2s (hl2_eq.trans hq₂l)
          hr1 (hqt1.2.2.2.2.1.1.2.1.trans (by rw [hf1_eq, hq₁f]; exact ht1_eq))
          hr2 (hqt2.2.2.2.2.1.1.2.1.trans (by rw [hf2_eq, hq₂f]; exact ht2_eq))
          (N5_3.representative_word hwY hρ i₁_term).1 (N5_3.pocketWord_reads hqt1 wY (a - 2))
          (N5_3.representative_word hwY hρ i₂_term).1 (N5_3.pocketWord_reads hqt2 wY (a - 2))
          h32 hrect hOne
      -- Partition `SideDisks .right x₁` into 3 disjoint blocks: `{last ≤ s₁}` (diagonal via `eL`), `{i₁_term}` (coupled via `JT`), and `Mid₁` (independent)!
      obtain ⟨eL, heL_dom, heL_law⟩ := hshared_before s₁ s₂ hs10 (hs1t1.trans_lt ht11) hs20 (hs2t2.trans_lt ht21) hs_part hs1R
      let P_S1 : N5_3.SideDisks .right x₁ → Prop := fun i => (N5_3.sideRepresentative i).last ≤ s₁
      let P_S2 : N5_3.SideDisks .right x₂ → Prop := fun j => (N5_3.sideRepresentative j).last ≤ s₂
      have hterm_not_S1 : ¬ P_S1 i₁_term := by
        show ¬ (N5_3.sideRepresentative i₁_term).last ≤ s₁; rw [hl1_eq, hq₁l]; linarith [hs1t1.trans_lt ht11]
      have hterm_not_S2 : ¬ P_S2 i₂_term := by
        show ¬ (N5_3.sideRepresentative i₂_term).last ≤ s₂; rw [hl2_eq, hq₂l]; linarith [hs2t2.trans_lt ht21]
      -- Build the 3-block coupling measure `μ := ((JS × JT) × JM).map re3`!
      set μS1 := Measure.infinitePi (fun i : {i // P_S1 i} => L₁ i.1)
      let diagL : ({i // P_S1 i} → Curve) → ({i // P_S1 i} → Curve) × ({j // P_S2 j} → Curve) :=
        fun Y => (Y, fun j => Y (eL.symm j))
      have hdiagL_m : Measurable diagL := measurable_id.prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply (eL.symm j))
      set JL := μS1.map diagL
      let Q1 : N5_3.SideDisks .right x₁ → Prop := fun i => ¬ P_S1 i ∧ i ≠ i₁_term
      let Q2 : N5_3.SideDisks .right x₂ → Prop := fun j => ¬ P_S2 j ∧ j ≠ i₂_term
      set μM1 := Measure.infinitePi (fun i : {i // Q1 i} => L₁ i.1)
      set μM2 := Measure.infinitePi (fun j : {j // Q2 j} => L₂ j.1)
      set JM := μM1.prod μM2
      let re1 : ({i // P_S1 i} → Curve) × Curve × ({i // Q1 i} → Curve) → (N5_3.SideDisks .right x₁ → Curve) :=
        fun p i => if h1 : P_S1 i then p.1 ⟨i, h1⟩ else if h2 : i = i₁_term then p.2.1 else p.2.2 ⟨i, h1, h2⟩
      let re2 : ({j // P_S2 j} → Curve) × Curve × ({j // Q2 j} → Curve) → (N5_3.SideDisks .right x₂ → Curve) :=
        fun p j => if h1 : P_S2 j then p.1 ⟨j, h1⟩ else if h2 : j = i₂_term then p.2.1 else p.2.2 ⟨j, h1, h2⟩
      let re3 : (({i // P_S1 i} → Curve) × ({j // P_S2 j} → Curve)) × (Curve × Curve) ×
          (({i // Q1 i} → Curve) × ({j // Q2 j} → Curve)) →
          (N5_3.SideDisks .right x₁ → Curve) × (N5_3.SideDisks .right x₂ → Curve) :=
        fun q => (re1 (q.1.1, q.2.1.1, q.2.2.1), re2 (q.1.2, q.2.1.2, q.2.2.2))
      have hre1_m : Measurable re1 := measurable_pi_iff.2 fun i => by
        by_cases h1 : P_S1 i
        · simp only [re1, dif_pos h1]; exact (measurable_pi_apply (⟨i, h1⟩ : {i // P_S1 i})).comp measurable_fst
        · by_cases h2 : i = i₁_term
          · simp only [re1, dif_neg h1, dif_pos h2]; exact measurable_fst.comp measurable_snd
          · simp only [re1, dif_neg h1, dif_neg h2]; exact (measurable_pi_apply (⟨i, h1, h2⟩ : {i // Q1 i})).comp (measurable_snd.comp measurable_snd)
      have hre2_m : Measurable re2 := measurable_pi_iff.2 fun j => by
        by_cases h1 : P_S2 j
        · simp only [re2, dif_pos h1]; exact (measurable_pi_apply (⟨j, h1⟩ : {j // P_S2 j})).comp measurable_fst
        · by_cases h2 : j = i₂_term
          · simp only [re2, dif_neg h1, dif_pos h2]; exact measurable_fst.comp measurable_snd
          · simp only [re2, dif_neg h1, dif_neg h2]; exact (measurable_pi_apply (⟨j, h1, h2⟩ : {j // Q2 j})).comp (measurable_snd.comp measurable_snd)
      have hre3_m : Measurable re3 :=
        (hre1_m.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
        (hre2_m.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
      set μ := (JL.prod (JT.prod JM)).map re3
      haveI : IsProbabilityMeasure JL := (Measure.isProbabilityMeasure_map_iff hdiagL_m.aemeasurable).2 inferInstance
      haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hre3_m.aemeasurable).2 inferInstance
      -- Check `μ.map Prod.fst ≪ Measure.infinitePi L₁` and `μ.map Prod.snd ≪ Measure.infinitePi L₂`!
      have hμ1 : μ.map Prod.fst ≪ Measure.infinitePi L₁ := by
        rw [← infinitePi_3block_eq L₁ P_S1 i₁_term hterm_not_S1]
        rw [Measure.map_map measurable_fst hre3_m]
        have hfac : Prod.fst ∘ re3 = re1 ∘ Prod.map Prod.fst (Prod.map Prod.fst Prod.fst) := rfl
        rw [hfac, ← Measure.map_map hre1_m (measurable_fst.prodMap (measurable_fst.prodMap measurable_fst)),
          ← Measure.map_prod_map _ _ measurable_fst (measurable_fst.prodMap measurable_fst),
          ← Measure.map_prod_map _ _ measurable_fst measurable_fst]
        have hJL1 : JL.map Prod.fst = μS1 := by rw [Measure.map_map measurable_fst hdiagL_m]; exact Measure.map_id
        have hJM1 : JM.map Prod.fst = μM1 := by
          unfold JM; rw [Measure.map_fst_prod, measure_univ, one_smul]
        rw [hJL1, hJM1]
        exact ac_prod_triple_map (ν₂ := L₁ i₁_term) Measure.AbsolutelyContinuous.rfl hJT1 Measure.AbsolutelyContinuous.rfl hre1_m
      have hμ2 : μ.map Prod.snd ≪ Measure.infinitePi L₂ := by
        rw [← infinitePi_3block_eq L₂ P_S2 i₂_term hterm_not_S2]
        rw [Measure.map_map measurable_snd hre3_m]
        have hfac : Prod.snd ∘ re3 = re2 ∘ Prod.map Prod.snd (Prod.map Prod.snd Prod.snd) := rfl
        rw [hfac, ← Measure.map_map hre2_m (measurable_snd.prodMap (measurable_snd.prodMap measurable_snd)),
          ← Measure.map_prod_map _ _ measurable_snd (measurable_snd.prodMap measurable_snd),
          ← Measure.map_prod_map _ _ measurable_snd measurable_snd]
        have hJL2 : JL.map Prod.snd = Measure.infinitePi (fun j : {j // P_S2 j} => L₂ j.1) := by
          rw [Measure.map_map measurable_snd hdiagL_m]
          exact infinitePi_map_reindex _ _ eL fun i => heL_law i
        have hJM2 : JM.map Prod.snd = μM2 := by
          unfold JM; rw [Measure.map_snd_prod, measure_univ, one_smul]
        rw [hJL2, hJM2]
        exact ac_prod_triple_map (ν₂ := L₂ i₂_term) Measure.AbsolutelyContinuous.rfl hJT2 Measure.AbsolutelyContinuous.rfl hre2_m
      -- Show every `i` with `Q1 i` lies in `[s₁, t₁]` (and `Q2 j` lies in `[s₂, t₂]`), so `JM` gives positive mass to middle avoidance,
      -- `JT` gives positive mass to terminal agreement + prefix avoidance, and `JL` copies `[0, sᵢ]` diagonally!
      have hQ1_mid : ∀ i : {i // Q1 i}, s₁ ≤ (N5_3.sideRepresentative i.1).first ∧ (N5_3.sideRepresentative i.1).last ≤ t₁ := by
        intro i
        obtain ⟨hnotS, hneT⟩ := i.2
        set p := N5_3.sideRepresentative i.1
        have hgt : s₁ < p.last := not_le.1 hnotS
        obtain ⟨hp, hps, hpdom⟩ := N5_3.side_rep_info i.1
        have hsc1 : s₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨hs10.le, (hs1t1.trans_lt ht11).le⟩, subset_closure hs1R⟩
        have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans_le hs1t1).le, ht11.le⟩,
          subset_closure ⟨r₁, by show 0 < (1 : ℝ) * r₁; linarith, ht1_eq.symm⟩⟩
        have hf_ge : s₁ ≤ p.first := by
          by_contra hlt; push_neg at hlt
          exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp hps) ⟨hlt, hgt⟩ hsc1
        have hl_le : p.last ≤ t₁ := by
          by_contra hgt2; push_neg at hgt2
          -- Since `t₁` is the LAST right visit `< 1` (`gap_side` of `q₁` is `(t₁, 1)`!), `p.last > t₁` forces `p.last = 1` and `p.first = t₁`, so `i.1 = i₁_term`!
          have hl1 : p.last = 1 := by
            rcases (hp.2.2.1).lt_or_eq with hlt1 | heq1
            · exfalso
              obtain ⟨-, hl_c⟩ := N5_3.side_contacts hp hps
              exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hq₁ hq₁s) ⟨hq₁f.symm ▸ hgt2, hq₁l.symm ▸ hlt1⟩ hl_c
            · exact heq1
          have hf_eq_t1 : p.first = t₁ := by
            have hle1 : t₁ ≤ p.first := by
              by_contra hlt1; push_neg at hlt1
              exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp hps) ⟨hlt1, hgt2⟩ htc1
            rcases hle1.lt_or_eq with hlt1 | heq1
            · exfalso
              obtain ⟨hf_c, -⟩ := N5_3.side_contacts hp hps
              exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hq₁ hq₁s) ⟨hq₁f.symm ▸ hlt1, hq₁l.symm ▸ (hl1 ▸ hp.2.1)⟩ hf_c
            · exact heq1.symm
          exact hneT (Subtype.ext (hpdom.symm.trans (N5_3.dom_of_times hc₁ hp hps hq₁ hq₁s (hf_eq_t1.trans hq₁f.symm) (hl1.trans hq₁l.symm))))
        exact ⟨hf_ge, hl_le⟩
      have hQ2_mid : ∀ j : {j // Q2 j}, s₂ ≤ (N5_3.sideRepresentative j.1).first ∧ (N5_3.sideRepresentative j.1).last ≤ t₂ := by
        intro j
        obtain ⟨hnotS, hneT⟩ := j.2
        set p := N5_3.sideRepresentative j.1
        have hgt : s₂ < p.last := not_le.1 hnotS
        obtain ⟨hp, hps, hpdom⟩ := N5_3.side_rep_info j.1
        have hsc2 : s₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨hs20.le, (hs2t2.trans_lt ht21).le⟩, subset_closure (hs_eq ▸ hs1R)⟩
        have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans_le hs2t2).le, ht21.le⟩,
          subset_closure ⟨r₂, by show 0 < (1 : ℝ) * r₂; linarith, ht2_eq.symm⟩⟩
        have hf_ge : s₂ ≤ p.first := by
          by_contra hlt; push_neg at hlt
          exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp hps) ⟨hlt, hgt⟩ hsc2
        have hl_le : p.last ≤ t₂ := by
          by_contra hgt2; push_neg at hgt2
          have hl1 : p.last = 1 := by
            rcases (hp.2.2.1).lt_or_eq with hlt1 | heq1
            · exfalso; exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hq₂ hq₂s) ⟨hq₂f.symm ▸ hgt2, hq₂l.symm ▸ hlt1⟩ (N5_3.side_contacts hp hps).2
            · exact heq1
          have hf_eq_t2 : p.first = t₂ := by
            have hle1 : t₂ ≤ p.first := by
              by_contra hlt1; push_neg at hlt1
              exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp hps) ⟨hlt1, hgt2⟩ htc2
            rcases hle1.lt_or_eq with hlt1 | heq1
            · exfalso; exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hq₂ hq₂s) ⟨hq₂f.symm ▸ hlt1, hq₂l.symm ▸ (hl1 ▸ hp.2.1)⟩ (N5_3.side_contacts hp hps).1
            · exact heq1.symm
          exact hneT (Subtype.ext (hpdom.symm.trans (N5_3.dom_of_times hc₂ hp hps hq₂ hq₂s (hf_eq_t2.trans hq₂f.symm) (hl1.trans hq₂l.symm))))
        exact ⟨hf_ge, hl_le⟩
      have hposM1 : 0 < μM1 {Y | ∀ i : {i // Q1 i}, Disjoint (Y i).trace (closure Side.left.physicalRay)} := by
        let eM : {i // Q1 i} ≃ {i : N5_3.SideDisks .right x₁ // s₁ ≤ (N5_3.sideRepresentative i).first ∧ (N5_3.sideRepresentative i).last ≤ t₁} :=
          { toFun := fun i => ⟨i.1, hQ1_mid i⟩
            invFun := fun i => ⟨i.1, fun h1 => by linarith [i.2.1, (N5_3.side_rep_info i.1).1.2.1],
              fun heq => by have := i.2.2; rw [heq, hl1_eq, hq₁l] at this; linarith⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have h1 := hmid_pos x₁ hc₁ L₁ (fun _ => rfl) s₁ t₁ hs10 hs1t1 ht11 hs1R ⟨r₁, by show 0 < (1 : ℝ) * r₁; linarith, ht1_eq.symm⟩
        exact infinitePi_pos_disjoint_reindex (fun i : {i // Q1 i} => L₁ i.1) _ eM (fun _ => rfl) isClosed_closure.isCompact h1
      have hposM2 : 0 < μM2 {Y | ∀ j : {j // Q2 j}, Disjoint (Y j).trace (closure Side.left.physicalRay)} := by
        let eM : {j // Q2 j} ≃ {j : N5_3.SideDisks .right x₂ // s₂ ≤ (N5_3.sideRepresentative j).first ∧ (N5_3.sideRepresentative j).last ≤ t₂} :=
          { toFun := fun j => ⟨j.1, hQ2_mid j⟩
            invFun := fun j => ⟨j.1, fun h1 => by linarith [j.2.1, (N5_3.side_rep_info j.1).1.2.1],
              fun heq => by have := j.2.2; rw [heq, hl2_eq, hq₂l] at this; linarith⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have h1 := hmid_pos x₂ hc₂ L₂ (fun _ => rfl) s₂ t₂ hs20 hs2t2 ht21 (hs_eq ▸ hs1R) ⟨r₂, by show 0 < (1 : ℝ) * r₂; linarith, ht2_eq.symm⟩
        exact infinitePi_pos_disjoint_reindex (fun j : {j // Q2 j} => L₂ j.1) _ eM (fun _ => rfl) isClosed_closure.isCompact h1
      refine hpush_finish μ inferInstance hμ1 hμ2 ?_
      set EvT : Set (Curve × Curve) := {p | p.1.Simple ∧ p.2.Simple ∧
        ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ < 1 ∧ 0 < b₂ ∧ b₂ < 1 ∧
          p.1.part b₁ 1 = p.2.part b₂ 1 ∧
          Disjoint ((p.1.part 0 b₁).trace ∪ (p.2.part 0 b₂).trace) (closure Side.left.physicalRay)}
      have hprod_pos : 0 < (JL.prod (JT.prod JM)) (univ ×ˢ (EvT ×ˢ
          ({Y | ∀ i, Disjoint (Y i).trace (closure Side.left.physicalRay)} ×ˢ
           {Y | ∀ j, Disjoint (Y j).trace (closure Side.left.physicalRay)}))) := by
        rw [Measure.prod_prod, measure_univ, one_mul, Measure.prod_prod, Measure.prod_prod]
        exact ENNReal.mul_pos hJT_pos.ne' (ENNReal.mul_pos hposM1.ne' hposM2.ne').ne'
      have hae_sp1 : ∀ᵐ q ∂JL.prod (JT.prod JM), ∀ i, N5_3.SidePiece .right x₁ i ((re3 q).1 i) :=
        ae_of_ae_map hre3_m.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable (hμ1.ae_le hP₁_piece))
      have hae_sp2 : ∀ᵐ q ∂JL.prod (JT.prod JM), ∀ j, N5_3.SidePiece .right x₂ j ((re3 q).2 j) :=
        ae_of_ae_map hre3_m.aemeasurable (ae_of_ae_map measurable_snd.aemeasurable (hμ2.ae_le hP₂_piece))
      have hae_diag : ∀ᵐ q ∂JL.prod (JT.prod JM), ∀ i : {i // P_S1 i}, (re3 q).1 i.1 = (re3 q).2 (eL i).1 := by
        have h1 : ∀ᵐ p ∂JL, p.2 = fun j => p.1 (eL.symm j) := by
          unfold JL; refine (ae_map_iff hdiagL_m.aemeasurable
            (measurableSet_eq_fun measurable_snd (measurable_pi_iff.2 fun j => (measurable_pi_apply (eL.symm j)).comp measurable_fst))).2
            (Eventually.of_forall fun _ => rfl)
        have hJL_fst : (JL.prod (JT.prod JM)).map Prod.fst = JL := by
          rw [Measure.map_fst_prod, measure_univ, one_smul]
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (by rwa [hJL_fst])] with q hq i
        have hq' := congrFun hq (eL i)
        change (if h1 : P_S1 i.1 then q.1.1 ⟨i.1, h1⟩ else if h2 : i.1 = i₁_term then q.2.1.1 else q.2.2.1 ⟨i.1, h1, h2⟩) =
          (if h1 : P_S2 (eL i).1 then q.1.2 ⟨(eL i).1, h1⟩ else if h2 : (eL i).1 = i₂_term then q.2.1.2 else q.2.2.2 ⟨(eL i).1, h1, h2⟩)
        rw [dif_pos i.2, dif_pos (eL i).2, hq', Equiv.symm_apply_apply]
      refine hprod_pos.trans_le ((measure_mono_ae ?_).trans (Measure.le_map_apply hre3_m.aemeasurable _))
      filter_upwards [hae_sp1, hae_sp2, hae_diag] with q hsp1 hsp2 hdiag ⟨_, ⟨hsT1, hsT2, b₁', b₂', hb10, hb11, hb20, hb21, hT_eq, hT_disj⟩, hM1, hM2⟩
      refine ⟨hsp1, hsp2, ?_⟩
      -- In `yᵢ := pastedPath hcᵢ hspᵢ`, the initial arc `[0, aᵢ]` (`sᵢ`) matches diagonally,
      -- the terminal pocket `iᵢ_term` sits on `[Phr tᵢ, 1]` with `yᵢ.between (xᵢ.run tᵢ) pole = q.2.1.i`,
      -- so the terminal subarc `q.2.1.i.part bᵢ' 1` is a terminal arc `yᵢ.part Bᵢ 1` of `yᵢ` (`y₁.part B₁ 1 = y₂.part B₂ 1`),
      -- and the middle `yᵢ.part aᵢ Bᵢ` is covered by middle pockets (`[sᵢ, tᵢ]`) + `q.2.1.i.part 0 bᵢ'`, BOTH disjoint from `closure (.left.physicalRay)`!
      set y₁ := N5_3.pastedPath hc₁ hsp1
      set y₂ := N5_3.pastedPath hc₂ hsp2
      set a₁ := StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) s₁
      set a₂ := StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) s₂
      -- Locate the exact time `Bᵢ` on `yᵢ` corresponding to `bᵢ'` on the terminal piece `q.2.1.i = yᵢ.between (xᵢ.run tᵢ) pole`!
      have hT1_eq : (re3 q).1 i₁_term = q.2.1.1 := by simp [re3, re1, hterm_not_S1]
      have hT2_eq : (re3 q).2 i₂_term = q.2.1.2 := by simp [re3, re2, hterm_not_S2]
      have hbet1 : y₁.between q₁.entry q₁.exit = q.2.1.1 := by
        rw [← hT1_eq]; exact N5_3.between_pasted hc₁ hsp1 hq₁ hq₁s
      have hbet2 : y₂.between q₂.entry q₂.exit = q.2.1.2 := by
        rw [← hT2_eq]; exact N5_3.between_pasted hc₂ hsp2 hq₂ hq₂s
      have hT1_fin : q₁.exit = pole := hq₁.2.2.2.2.1.1.2.2.trans (hq₁l.symm ▸ hc₁.2.2.1)
      have hT2_fin : q₂.exit = pole := hq₂.2.2.2.2.1.1.2.2.trans (hq₂l.symm ▸ hc₂.2.2.1)
      set ptT : Sph := q.2.1.1.run b₁'
      have hptT_eq : q.2.1.2.run b₂' = ptT := by
        have := congrArg Curve.start hT_eq; rw [N1_1J.part_start, N1_1J.part_start] at this; exact this.symm
      have hptT_in1 : ptT ∈ (y₁.part (StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) t₁) 1).trace := by
        have h1 : y₁.part (StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) t₁) 1 = q.2.1.1 := by
          rw [← hbet1, Curve.between, hT1_fin,
            firstTime_eq_of_simple (N5_3.pasted_simple hc₁ hsp1) unitInterval.one_mem (show (N5_3.pastedPath hc₁ hsp1).run 1 = pole from (N5_3.pasted_chord hc₁ hsp1).2.1)]
          have hft_t1 : y₁.firstTime {q₁.entry} = StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) t₁ := by
            have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans_le hs1t1).le, ht11.le⟩,
              subset_closure ⟨r₁, by show 0 < (1 : ℝ) * r₁; linarith, ht1_eq.symm⟩⟩
            have hrun_t1 : y₁.run (StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) t₁) = q₁.entry := by
              rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
                StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) t₁]
              change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one t₁ : ℝ) = q₁.entry
              rw [projIcc_of_mem zero_le_one htc1.1, N5_3.paste_contact hc₁ htc1, ht1_eq, hq₁e]
            exact firstTime_eq_of_simple (N5_3.pasted_simple hc₁ hsp1) (StrongMarkov.phr_mem _ _) hrun_t1
          rw [hft_t1]
        rw [h1]; exact ⟨b₁', ⟨hb10.le, hb11.le⟩, rfl⟩
      have hptT_in2 : ptT ∈ (y₂.part (StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) t₂) 1).trace := by
        have h2 : y₂.part (StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) t₂) 1 = q.2.1.2 := by
          rw [← hbet2, Curve.between, hT2_fin,
            firstTime_eq_of_simple (N5_3.pasted_simple hc₂ hsp2) unitInterval.one_mem (show (N5_3.pastedPath hc₂ hsp2).run 1 = pole from (N5_3.pasted_chord hc₂ hsp2).2.1)]
          have hft_t2 : y₂.firstTime {q₂.entry} = StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) t₂ := by
            have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans_le hs2t2).le, ht21.le⟩,
              subset_closure ⟨r₂, by show 0 < (1 : ℝ) * r₂; linarith, ht2_eq.symm⟩⟩
            have hrun_t2 : y₂.run (StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) t₂) = q₂.entry := by
              rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
                StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) t₂]
              change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one t₂ : ℝ) = q₂.entry
              rw [projIcc_of_mem zero_le_one htc2.1, N5_3.paste_contact hc₂ htc2, ht2_eq, hq₂e]
            exact firstTime_eq_of_simple (N5_3.pasted_simple hc₂ hsp2) (StrongMarkov.phr_mem _ _) hrun_t2
          rw [hft_t2]
        rw [h2, ← hptT_eq]; exact ⟨b₂', ⟨hb20.le, hb21.le⟩, rfl⟩
      -- Extract `B₁, B₂` from `hptT_in1, hptT_in2`!
      set τ₁ := StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) t₁
      set τ₂ := StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) t₂
      rw [N15_1.trace_part y₁ (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 le_rfl] at hptT_in1
      rw [N15_1.trace_part y₂ (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 le_rfl] at hptT_in2
      obtain ⟨B₁, hB1I, hB1e⟩ := hptT_in1
      obtain ⟨B₂, hB2I, hB2e⟩ := hptT_in2
      have hB1_lt1 : B₁ < 1 := lt_of_le_of_ne hB1I.2 (fun h1 => by
        have : ptT = pole := hB1e.symm.trans (h1 ▸ (N5_3.pasted_chord hc₁ hsp1).2.1)
        exact hb11.ne (hsT1 ⟨hb10.le, hb11.le⟩ unitInterval.one_mem (this.trans ((hsp1 i₁_term).2.2.1.trans (by rw [hl1_eq, hq₁l]; exact hc₁.2.2.1) |> fun h => (hT1_eq ▸ h).symm))))
      have hB2_lt1 : B₂ < 1 := lt_of_le_of_ne hB2I.2 (fun h1 => by
        have : ptT = pole := hB2e.symm.trans (h1 ▸ (N5_3.pasted_chord hc₂ hsp2).2.1)
        exact hb21.ne (hsT2 ⟨hb20.le, hb21.le⟩ unitInterval.one_mem ((hptT_eq.trans this).trans ((hsp2 i₂_term).2.2.1.trans (by rw [hl2_eq, hq₂l]; exact hc₂.2.2.1) |> fun h => (hT2_eq ▸ h).symm))))
      have ha1_le_B1 : a₁ ≤ B₁ := (StrongMarkov.monotone_phr _ hs1t1).trans hB1I.1
      have ha2_le_B2 : a₂ ≤ B₂ := (StrongMarkov.monotone_phr _ hs2t2).trans hB2I.1
      have ha1_pos : 0 < a₁ := lt_of_le_of_ne (StrongMarkov.phr_mem _ _).1 (fun h0 => by
        have hsc1 : s₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨hs10.le, (hs1t1.trans_lt ht11).le⟩, subset_closure hs1R⟩
        have hrun_s1 : y₁.run a₁ = x₁.run s₁ := by
          rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
            StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) s₁]
          change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one s₁ : ℝ) = x₁.run s₁
          rw [projIcc_of_mem zero_le_one hsc1.1]; exact N5_3.paste_contact hc₁ hsc1
        have := (N5_3.pasted_chord hc₁ hsp1).1
        rw [show (N5_3.pastedPath hc₁ hsp1).start = y₁.run 0 from rfl, h0, hrun_s1] at this
        exact hs10.ne' (hx₁.1 hsc1.1 unitInterval.zero_mem (this.trans hx₁.2.1.1.symm)))
      have ha2_pos : 0 < a₂ := lt_of_le_of_ne (StrongMarkov.phr_mem _ _).1 (fun h0 => by
        have hsc2 : s₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨hs20.le, (hs2t2.trans_lt ht21).le⟩, subset_closure (hs_eq ▸ hs1R)⟩
        have hrun_s2 : y₂.run a₂ = x₂.run s₂ := by
          rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
            StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) s₂]
          change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one s₂ : ℝ) = x₂.run s₂
          rw [projIcc_of_mem zero_le_one hsc2.1]; exact N5_3.paste_contact hc₂ hsc2
        have := (N5_3.pasted_chord hc₂ hsp2).1
        rw [show (N5_3.pastedPath hc₂ hsp2).start = y₂.run 0 from rfl, h0, hrun_s2] at this
        exact hs20.ne' (hx₂.1 hsc2.1 unitInterval.zero_mem (this.trans hx₂.2.1.1.symm)))
      -- Terminal arc agreement: `y₁.part B₁ 1 = q.2.1.1.part b₁' 1 = q.2.1.2.part b₂' 1 = y₂.part B₂ 1`!
      have hy1_term_eq : y₁.part B₁ 1 = q.2.1.1.part b₁' 1 := by
        have h1 : y₁.part τ₁ 1 = q.2.1.1 := by
          rw [← hbet1, Curve.between, hT1_fin,
            firstTime_eq_of_simple (N5_3.pasted_simple hc₁ hsp1) unitInterval.one_mem (show (N5_3.pastedPath hc₁ hsp1).run 1 = pole from (N5_3.pasted_chord hc₁ hsp1).2.1)]
          have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans_le hs1t1).le, ht11.le⟩,
            subset_closure ⟨r₁, by show 0 < (1 : ℝ) * r₁; linarith, ht1_eq.symm⟩⟩
          have hrun_t1 : y₁.run τ₁ = q₁.entry := by
            rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
              StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) t₁]
            change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one t₁ : ℝ) = q₁.entry
            rw [projIcc_of_mem zero_le_one htc1.1, N5_3.paste_contact hc₁ htc1, ht1_eq, hq₁e]
          rw [firstTime_eq_of_simple (N5_3.pasted_simple hc₁ hsp1) (StrongMarkov.phr_mem _ _) hrun_t1]
        have hb_eq1 := between_part_eq (N5_3.pasted_simple hc₁ hsp1) (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 le_rfl hB1I ⟨(StrongMarkov.phr_mem _ _).2, le_rfl⟩ hB1I.2
        rw [h1, hB1e, show y₁.run 1 = y₁.finish from rfl, (N5_3.pasted_chord hc₁ hsp1).2.1] at hb_eq1
        rw [← hb_eq1, Curve.between,
          firstTime_eq_of_simple hsT1 ⟨hb10.le, hb11.le⟩ rfl,
          firstTime_eq_of_simple hsT1 unitInterval.one_mem ((hT1_eq ▸ (hsp1 i₁_term).2.2.1).trans (by rw [hl1_eq, hq₁l]; exact hc₁.2.2.1))]
      have hy2_term_eq : y₂.part B₂ 1 = q.2.1.2.part b₂' 1 := by
        have h2 : y₂.part τ₂ 1 = q.2.1.2 := by
          rw [← hbet2, Curve.between, hT2_fin,
            firstTime_eq_of_simple (N5_3.pasted_simple hc₂ hsp2) unitInterval.one_mem (show (N5_3.pastedPath hc₂ hsp2).run 1 = pole from (N5_3.pasted_chord hc₂ hsp2).2.1)]
          have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans_le hs2t2).le, ht21.le⟩,
            subset_closure ⟨r₂, by show 0 < (1 : ℝ) * r₂; linarith, ht2_eq.symm⟩⟩
          have hrun_t2 : y₂.run τ₂ = q₂.entry := by
            rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
              StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) t₂]
            change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one t₂ : ℝ) = q₂.entry
            rw [projIcc_of_mem zero_le_one htc2.1, N5_3.paste_contact hc₂ htc2, ht2_eq, hq₂e]
          rw [firstTime_eq_of_simple (N5_3.pasted_simple hc₂ hsp2) (StrongMarkov.phr_mem _ _) hrun_t2]
        have hb_eq2 := between_part_eq (N5_3.pasted_simple hc₂ hsp2) (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 le_rfl hB2I ⟨(StrongMarkov.phr_mem _ _).2, le_rfl⟩ hB2I.2
        rw [h2, hB2e, show y₂.run 1 = y₂.finish from rfl, (N5_3.pasted_chord hc₂ hsp2).2.1] at hb_eq2
        rw [← hb_eq2, Curve.between,
          firstTime_eq_of_simple hsT2 ⟨hb20.le, hb21.le⟩ hptT_eq,
          firstTime_eq_of_simple hsT2 unitInterval.one_mem ((hT2_eq ▸ (hsp2 i₂_term).2.2.1).trans (by rw [hl2_eq, hq₂l]; exact hc₂.2.2.1))]
      -- Initial arc agreement: identical to Case A!
      have hy_init_eq : y₁.part 0 a₁ = y₂.part 0 a₂ := by
        have hsc1 : s₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨hs10.le, (hs1t1.trans_lt ht11).le⟩, subset_closure hs1R⟩
        have hsc2 : s₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨hs20.le, (hs2t2.trans_lt ht21).le⟩, subset_closure (hs_eq ▸ hs1R)⟩
        have hrun_s1 : y₁.run a₁ = x₁.run s₁ := by
          rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
            StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) s₁]
          change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one s₁ : ℝ) = x₁.run s₁
          rw [projIcc_of_mem zero_le_one hsc1.1]; exact N5_3.paste_contact hc₁ hsc1
        have hrun_s2 : y₂.run a₂ = x₂.run s₂ := by
          rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
            StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) s₂]
          change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one s₂ : ℝ) = x₂.run s₂
          rw [projIcc_of_mem zero_le_one hsc2.1]; exact N5_3.paste_contact hc₂ hsc2
        refine N6_4.eq_of_trace (N4_5B.simple_part (N5_3.pasted_simple hc₁ hsp1) le_rfl ha1_pos (ha1_le_B1.trans hB1_lt1.le))
          (N4_5B.simple_part (N5_3.pasted_simple hc₂ hsp2) le_rfl ha2_pos (ha2_le_B2.trans hB2_lt1.le)) ?_
          (by rw [N1_1J.part_start, N1_1J.part_start, show y₁.run 0 = y₁.start from rfl, show y₂.run 0 = y₂.start from rfl,
            (N5_3.pasted_chord hc₁ hsp1).1, (N5_3.pasted_chord hc₂ hsp2).1])
          (by rw [N1_1J.part_finish, N1_1J.part_finish, hrun_s1, hrun_s2, hs_eq])
        conv_lhs => rw [← StrongMarkov.phr_zero (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1))]
        conv_rhs => rw [← StrongMarkov.phr_zero (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2))]
        rw [trace_pasted_part hc₁ hsp1 ⟨le_rfl, zero_le_one⟩ hsc1.1 hs10.le,
          trace_pasted_part hc₂ hsp2 ⟨le_rfl, zero_le_one⟩ hsc2.1 hs20.le]
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          by_cases htc : t ∈ N5_3.sideContacts .right x₁
          · rw [N5_3.paste_contact hc₁ htc]
            have hmem2 : x₁.run t ∈ (x₂.part 0 s₂).trace := by
              rw [← hs_part, N15_1.trace_part x₁ le_rfl hs10.le (hs1t1.trans_lt ht11).le]; exact ⟨t, ht, rfl⟩
            rw [N15_1.trace_part x₂ le_rfl hs20.le (hs2t2.trans_lt ht21).le] at hmem2
            obtain ⟨r, hr, hre⟩ := hmem2
            exact ⟨r, hr, (N5_3.paste_contact hc₂ ⟨⟨hr.1, hr.2.trans (hs2t2.trans_lt ht21).le⟩, by change x₂.run r ∈ N5_3.sideShore .right; rw [hre]; exact htc.2⟩).trans hre⟩
          · obtain ⟨p, hp, hps, htp⟩ := N5_3.interval_exists hc₁ ⟨ht.1, ht.2.trans (hs1t1.trans_lt ht11).le⟩ htc
            set i := N5_3.sideDiskOf hp hps
            have hi_last : P_S1 i := by
              show (N5_3.sideRepresentative i).last ≤ s₁
              obtain ⟨-, hl_eq⟩ := N5_3.times_of_dom hc₁ (N5_3.side_rep_info i).1 hp (N5_3.side_rep_info i).2.2
              rw [hl_eq]; by_contra hgt; push_neg at hgt
              exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp hps) ⟨htp.1.trans_le ht.2, hgt⟩ hsc1
            have hz_in : N5_3.pasteRun hc₁ (re3 q).1 t ∈ ((re3 q).1 i).trace := by
              rw [N5_3.in_pasted hc₁ hsp1 hp hps]; exact ⟨t, Ioo_subset_Icc_self htp, rfl⟩
            rw [hdiag ⟨i, hi_last⟩] at hz_in
            set j := (eL ⟨i, hi_last⟩).1
            obtain ⟨hp2, hp2s, hp2dom⟩ := N5_3.side_rep_info j
            rw [← (Subtype.ext hp2dom : N5_3.sideDiskOf hp2 hp2s = j), N5_3.in_pasted hc₂ hsp2 hp2 hp2s] at hz_in
            obtain ⟨r, hr, hre⟩ := hz_in
            exact ⟨r, ⟨hp2.1.trans hr.1, hr.2.trans (eL ⟨i, hi_last⟩).2⟩, hre⟩
        · rintro ⟨t, ht, rfl⟩
          by_cases htc : t ∈ N5_3.sideContacts .right x₂
          · rw [N5_3.paste_contact hc₂ htc]
            have hmem1 : x₂.run t ∈ (x₁.part 0 s₁).trace := by
              rw [hs_part, N15_1.trace_part x₂ le_rfl hs20.le (hs2t2.trans_lt ht21).le]; exact ⟨t, ht, rfl⟩
            rw [N15_1.trace_part x₁ le_rfl hs10.le (hs1t1.trans_lt ht11).le] at hmem1
            obtain ⟨r, hr, hre⟩ := hmem1
            exact ⟨r, hr, (N5_3.paste_contact hc₁ ⟨⟨hr.1, hr.2.trans (hs1t1.trans_lt ht11).le⟩, by change x₁.run r ∈ N5_3.sideShore .right; rw [hre]; exact htc.2⟩).trans hre⟩
          · obtain ⟨p, hp, hps, htp⟩ := N5_3.interval_exists hc₂ ⟨ht.1, ht.2.trans (hs2t2.trans_lt ht21).le⟩ htc
            set j := N5_3.sideDiskOf hp hps
            have hj_last : P_S2 j := by
              show (N5_3.sideRepresentative j).last ≤ s₂
              obtain ⟨-, hl_eq⟩ := N5_3.times_of_dom hc₂ (N5_3.side_rep_info j).1 hp (N5_3.side_rep_info j).2.2
              rw [hl_eq]; by_contra hgt; push_neg at hgt
              exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp hps) ⟨htp.1.trans_le ht.2, hgt⟩ hsc2
            have hz_in : N5_3.pasteRun hc₂ (re3 q).2 t ∈ ((re3 q).2 j).trace := by
              rw [N5_3.in_pasted hc₂ hsp2 hp hps]; exact ⟨t, Ioo_subset_Icc_self htp, rfl⟩
            set i := (eL.symm ⟨j, hj_last⟩).1
            have hdi : (re3 q).1 i = (re3 q).2 j := by
              have h := hdiag ⟨i, (eL.symm ⟨j, hj_last⟩).2⟩
              have he : (eL ⟨i, (eL.symm ⟨j, hj_last⟩).2⟩).1 = j := by
                change (eL (eL.symm ⟨j, hj_last⟩)).1 = j; rw [Equiv.apply_symm_apply]
              rwa [he] at h
            rw [← hdi] at hz_in
            obtain ⟨hp1, hp1s, hp1dom⟩ := N5_3.side_rep_info i
            rw [← (Subtype.ext hp1dom : N5_3.sideDiskOf hp1 hp1s = i), N5_3.in_pasted hc₁ hsp1 hp1 hp1s] at hz_in
            obtain ⟨r, hr, hre⟩ := hz_in
            exact ⟨r, ⟨hp1.1.trans hr.1, hr.2.trans (eL.symm ⟨j, hj_last⟩).2⟩, hre⟩
      -- Middle disjointness: `(yᵢ.part aᵢ Bᵢ).trace = (yᵢ.part aᵢ τᵢ).trace ∪ (yᵢ.part τᵢ Bᵢ).trace`,
      -- where `yᵢ.part aᵢ τᵢ` avoids `closure (.left.physicalRay)` by `hMᵢ` and `yᵢ.part τᵢ Bᵢ = q.2.1.i.part 0 bᵢ'` avoids it by `hT_disj`!
      have hmid_split : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c)
          (Y : N5_3.SideDisks .right c → Curve) (hY : ∀ i, N5_3.SidePiece .right c i (Y i))
          (s t a τ B : ℝ) (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
          (hsR : c.run s ∈ Side.right.physicalRay) (htR : c.run t ∈ Side.right.physicalRay)
          (ha : a = StrongMarkov.phr (N5_3.pasteRaw hc hY) s) (hτ : τ = StrongMarkov.phr (N5_3.pasteRaw hc hY) t)
          (haτ : a ≤ τ) (hτB : τ ≤ B) (hB1 : B ≤ 1)
          (hmid_av : ∀ i : N5_3.SideDisks .right c, s ≤ (N5_3.sideRepresentative i).first →
            (N5_3.sideRepresentative i).last ≤ t → Disjoint (Y i).trace (closure Side.left.physicalRay))
          (hpref_av : Disjoint ((N5_3.pastedPath hc hY).part τ B).trace (closure Side.left.physicalRay)),
          Disjoint ((N5_3.pastedPath hc hY).part a B).trace (closure Side.left.physicalRay) := by
        intro c hc Y hY s t a τ B hs0 hst ht1 hsR htR ha hτ haτ hτB hB1 hmid_av hpref_av
        rw [N15_1.trace_part _ (ha ▸ (StrongMarkov.phr_mem _ _).1) (haτ.trans hτB) hB1, Set.disjoint_left]
        rintro _ ⟨r, hr, rfl⟩ hmemL
        rcases le_or_gt r τ with hrτ | hrτ
        · -- `r ∈ [a, τ]` -> in `(pastedPath.part a τ).trace`!
          have hmem_m : (N5_3.pastedPath hc hY).run r ∈ ((N5_3.pastedPath hc hY).part a τ).trace := by
            rw [N15_1.trace_part _ (ha ▸ (StrongMarkov.phr_mem _ _).1) haτ (hτB.trans hB1)]; exact ⟨r, ⟨hr.1, hrτ⟩, rfl⟩
          rw [ha, hτ, trace_pasted_part hc hY ⟨hs0.le, hst.trans_lt ht1 |>.le⟩ ⟨hs0.le.trans hst, ht1.le⟩ hst] at hmem_m
          obtain ⟨u, hu, hue⟩ := hmem_m
          rw [← hue] at hmemL
          by_cases huc : u ∈ N5_3.sideContacts .right c
          · rw [N5_3.paste_contact hc huc] at hmemL
            have hmono := N5_3.side_contact_order (side := .right) hc
            have h1 := hmono.monotoneOn ⟨⟨hs0.le, (hst.trans_lt ht1).le⟩, subset_closure hsR⟩ huc hu.1
            have h2 := hmono.monotoneOn huc ⟨⟨hs0.le.trans hst, ht1.le⟩, subset_closure htR⟩ hu.2
            obtain ⟨x0, hx0, hx0e⟩ := mem_physicalRay_of_height_between hsR htR h1 h2 huc.2
            rw [← hx0e, closure_left_physicalRay] at hmemL
            rcases hmemL with ⟨x', hx', hxe⟩ | hpole
            · have : x' = x0 := Complex.ofReal_injective (OnePoint.coe_injective hxe)
              have h1 : (0 : ℝ) < (1 : ℝ) * x0 := hx0
              have h2 : x' ≤ 0 := hx'
              linarith
            · exact OnePoint.coe_ne_infty _ hpole
          · obtain ⟨p, hp, hps, hup⟩ := N5_3.interval_exists hc ⟨hs0.le.trans hu.1, hu.2.trans ht1.le⟩ huc
            set i := N5_3.sideDiskOf hp hps
            obtain ⟨hf_eq, hl_eq⟩ := N5_3.times_of_dom hc (N5_3.side_rep_info i).1 hp (N5_3.side_rep_info i).2.2
            have hi1 : s ≤ (N5_3.sideRepresentative i).first := by
              rw [hf_eq]; by_contra hlt; push_neg at hlt
              exact Set.disjoint_left.1 (N5_3.gap_side hc hp hps) ⟨hlt, hu.1.trans_lt hup.2⟩ ⟨⟨hs0.le, (hst.trans_lt ht1).le⟩, subset_closure hsR⟩
            have hi2 : (N5_3.sideRepresentative i).last ≤ t := by
              rw [hl_eq]; by_contra hgt; push_neg at hgt
              exact Set.disjoint_left.1 (N5_3.gap_side hc hp hps) ⟨hup.1.trans_le hu.2, hgt⟩ ⟨⟨hs0.le.trans hst, ht1.le⟩, subset_closure htR⟩
            exact Set.disjoint_left.1 (hmid_av i hi1 hi2) (by rw [N5_3.in_pasted hc hY hp hps]; exact ⟨u, Ioo_subset_Icc_self hup, rfl⟩) hmemL
        · -- `r ∈ (τ, B]` -> in `(pastedPath.part τ B).trace`!
          exact Set.disjoint_left.1 hpref_av (by
            rw [N15_1.trace_part _ (hτ ▸ (StrongMarkov.phr_mem _ _).1) hτB hB1]; exact ⟨r, ⟨hrτ.le, hr.2⟩, rfl⟩) hmemL
      have hpref1_eq : y₁.part τ₁ B₁ = q.2.1.1.part 0 b₁' := by
        have h1 : y₁.part τ₁ 1 = q.2.1.1 := by
          rw [← hbet1, Curve.between, hT1_fin,
            firstTime_eq_of_simple (N5_3.pasted_simple hc₁ hsp1) unitInterval.one_mem (show (N5_3.pastedPath hc₁ hsp1).run 1 = pole from (N5_3.pasted_chord hc₁ hsp1).2.1)]
          have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans_le hs1t1).le, ht11.le⟩,
            subset_closure ⟨r₁, by show 0 < (1 : ℝ) * r₁; linarith, ht1_eq.symm⟩⟩
          have hrun_t1 : y₁.run τ₁ = q₁.entry := by
            rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
              StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) t₁]
            change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one t₁ : ℝ) = q₁.entry
            rw [projIcc_of_mem zero_le_one htc1.1, N5_3.paste_contact hc₁ htc1, ht1_eq, hq₁e]
          rw [firstTime_eq_of_simple (N5_3.pasted_simple hc₁ hsp1) (StrongMarkov.phr_mem _ _) hrun_t1]
        have hb_eq := between_part_eq (N5_3.pasted_simple hc₁ hsp1) (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 le_rfl ⟨le_rfl, (StrongMarkov.phr_mem _ _).2⟩ hB1I hB1I.1
        rw [h1, hB1e] at hb_eq
        have hrun_t1 : y₁.run τ₁ = q.2.1.1.start := by
          have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans_le hs1t1).le, ht11.le⟩,
            subset_closure ⟨r₁, by show 0 < (1 : ℝ) * r₁; linarith, ht1_eq.symm⟩⟩
          rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
            StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) t₁]
          change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one t₁ : ℝ) = q.2.1.1.start
          rw [projIcc_of_mem zero_le_one htc1.1, N5_3.paste_contact hc₁ htc1,
            ← hq₁f, ← hf1_eq, ← (hsp1 i₁_term).2.1, hT1_eq]
        rw [hrun_t1] at hb_eq
        rw [← hb_eq, Curve.between, firstTime_eq_of_simple hsT1 unitInterval.zero_mem (show q.2.1.1.run 0 = q.2.1.1.start from rfl),
          firstTime_eq_of_simple hsT1 ⟨hb10.le, hb11.le⟩ rfl]
      have hpref2_eq : y₂.part τ₂ B₂ = q.2.1.2.part 0 b₂' := by
        have h2 : y₂.part τ₂ 1 = q.2.1.2 := by
          rw [← hbet2, Curve.between, hT2_fin,
            firstTime_eq_of_simple (N5_3.pasted_simple hc₂ hsp2) unitInterval.one_mem (show (N5_3.pastedPath hc₂ hsp2).run 1 = pole from (N5_3.pasted_chord hc₂ hsp2).2.1)]
          have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans_le hs2t2).le, ht21.le⟩,
            subset_closure ⟨r₂, by show 0 < (1 : ℝ) * r₂; linarith, ht2_eq.symm⟩⟩
          have hrun_t2 : y₂.run τ₂ = q₂.entry := by
            rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
              StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) t₂]
            change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one t₂ : ℝ) = q₂.entry
            rw [projIcc_of_mem zero_le_one htc2.1, N5_3.paste_contact hc₂ htc2, ht2_eq, hq₂e]
          rw [firstTime_eq_of_simple (N5_3.pasted_simple hc₂ hsp2) (StrongMarkov.phr_mem _ _) hrun_t2]
        have hb_eq := between_part_eq (N5_3.pasted_simple hc₂ hsp2) (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 le_rfl ⟨le_rfl, (StrongMarkov.phr_mem _ _).2⟩ hB2I hB2I.1
        rw [h2, hB2e] at hb_eq
        have hrun_t2 : y₂.run τ₂ = q.2.1.2.start := by
          have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans_le hs2t2).le, ht21.le⟩,
            subset_closure ⟨r₂, by show 0 < (1 : ℝ) * r₂; linarith, ht2_eq.symm⟩⟩
          rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
            StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) t₂]
          change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one t₂ : ℝ) = q.2.1.2.start
          rw [projIcc_of_mem zero_le_one htc2.1, N5_3.paste_contact hc₂ htc2,
            ← hq₂f, ← hf2_eq, ← (hsp2 i₂_term).2.1, hT2_eq]
        rw [hrun_t2] at hb_eq
        rw [← hb_eq, Curve.between, firstTime_eq_of_simple hsT2 unitInterval.zero_mem (show q.2.1.2.run 0 = q.2.1.2.start from rfl),
          firstTime_eq_of_simple hsT2 ⟨hb20.le, hb21.le⟩ hptT_eq]
      refine ⟨a₁, B₁, a₂, B₂, ha1_pos, ha1_le_B1, hB1_lt1, ha2_pos, ha2_le_B2, hB2_lt1,
        hy_init_eq, hy1_term_eq.trans (hT_eq.trans hy2_term_eq.symm),
        Set.disjoint_union_left.2 ⟨hmid_split x₁ hc₁ (re3 q).1 hsp1 s₁ t₁ a₁ τ₁ B₁ hs10 hs1t1 ht11 hs1R
            ⟨r₁, by show 0 < (1 : ℝ) * r₁; linarith, ht1_eq.symm⟩ rfl rfl (StrongMarkov.monotone_phr _ hs1t1) hB1I.1 hB1_lt1.le
            (fun i hi1 hi2 => by
              have hQ : Q1 i := ⟨fun h1 => by linarith [(N5_3.side_rep_info i).1.2.1],
                fun h2 => by rw [h2, hl1_eq, hq₁l] at hi2; linarith⟩
              simpa [re3, re1, hQ.1, hQ.2] using hM1 ⟨i, hQ⟩)
            (hpref1_eq ▸ (Set.disjoint_union_left.1 hT_disj).1),
          hmid_split x₂ hc₂ (re3 q).2 hsp2 s₂ t₂ a₂ τ₂ B₂ hs20 hs2t2 ht21 (hs_eq ▸ hs1R)
            ⟨r₂, by show 0 < (1 : ℝ) * r₂; linarith, ht2_eq.symm⟩ rfl rfl (StrongMarkov.monotone_phr _ hs2t2) hB2I.1 hB2_lt1.le
            (fun j hj1 hj2 => by
              have hQ : Q2 j := ⟨fun h1 => by linarith [(N5_3.side_rep_info j).1.2.1],
                fun h2 => by rw [h2, hl2_eq, hq₂l] at hj2; linarith⟩
              simpa [re3, re2, hQ.1, hQ.2] using hM2 ⟨j, hQ⟩)
            (hpref2_eq ▸ (Set.disjoint_union_left.1 hT_disj).2)⟩⟩
  · -- **Case B (`¬ C0 ∧ Cinf`)**: exact symmetric mirror of Case C, using `initial_pocket_couple` at `0` and `hshared_after` at `pole`!
    have hCinf : wX.check.total .right < avoid k := hvisit.resolve_left hC0
    -- Pick a common open right visit `t₁ ∈ (u₁, 1)`, `t₂ ∈ (v₁, 1)`!
    have ht_ex : ∃ t₁ t₂ : ℝ, u₁ < t₁ ∧ t₁ < 1 ∧ v₁ < t₂ ∧ t₂ < 1 ∧
        x₁.run t₁ = x₂.run t₂ ∧ x₁.run t₁ ∈ Side.right.physicalRay ∧ x₁.part t₁ 1 = x₂.part t₂ 1 := by
      obtain ⟨t₁, ht1, ht1R⟩ := hGX₁.2.2.2.2.2.2.1 hCinf (1 - u₁) (by linarith)
      have ht1_gt : u₁ < t₁ := by have := ht1.1; simp [max_lt_iff] at this; linarith
      have hmem2 : x₁.run t₁ ∈ (x₂.part v₁ 1).trace := by
        rw [← hterm, N15_1.trace_part x₁ (hu0.trans hu01).le hu1.le le_rfl]
        exact ⟨t₁, ⟨ht1_gt.le, ht1.2.le⟩, rfl⟩
      rw [N15_1.trace_part x₂ (hv0.trans hv01).le hv1.le le_rfl] at hmem2
      obtain ⟨t₂, ht2, ht2e⟩ := hmem2
      have ht2_lt : t₂ < 1 := lt_of_le_of_ne ht2.2 (fun h1 => by
        have : x₁.run t₁ = pole := ht2e.symm.trans (h1 ▸ hx₂.2.1.2.1)
        obtain ⟨r, -, hre⟩ := ht1R; exact OnePoint.coe_ne_infty _ (hre.trans this))
      have ht2_gt : v₁ < t₂ := lt_of_le_of_ne ht2.1 (fun h0 => by
        have heq_st : x₁.run u₁ = x₂.run v₁ := by
          have := congrArg Curve.start hterm; rwa [N1_1J.part_start, N1_1J.part_start] at this
        have := hx₁.1 ⟨(hu0.trans (hu01.trans ht1_gt)).le, ht1.2.le⟩ ⟨(hu0.trans hu01).le, hu1.le⟩
          (ht2e.symm.trans (h0 ▸ heq_st.symm))
        exact ht1_gt.ne' this)
      have hpart_eq : x₁.part t₁ 1 = x₂.part t₂ 1 := by
        have h1 := between_part_eq hx₁.1 (hu0.trans hu01).le hu1.le le_rfl ⟨ht1_gt.le, ht1.2.le⟩ ⟨hu1.le, le_rfl⟩ ht1.2.le
        have h2 := between_part_eq hx₂.1 (hv0.trans hv01).le hv1.le le_rfl ⟨ht2_gt.le, ht2_lt.le⟩ ⟨hv1.le, le_rfl⟩ ht2_lt.le
        rw [← h1, ← h2, hterm, show x₁.run 1 = x₁.finish from rfl, show x₂.run 1 = x₂.finish from rfl,
          hx₁.2.1.2.1, hx₂.2.1.2.1, ht2e]
      exact ⟨t₁, t₂, ht1_gt, ht1.2, ht2_gt, ht2_lt, ht2e.symm, ht1R, hpart_eq⟩
    obtain ⟨t₁, t₂, hu1t, ht11, hv1t, ht21, ht_eq, ht1R, ht_part⟩ := ht_ex
    -- Find the FIRST right visit `s₁ ∈ (0, t₁]` of `x₁` and `s₂ ∈ (0, t₂]` of `x₂`, giving initial right pockets `p₁, p₂`!
    have hfirst_pocket : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c) (hGX : GoodX k wX c)
        (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (htR : c.run t ∈ Side.right.physicalRay),
        ∃ (s q0 : ℝ) (p : Pocket), 0 < s ∧ s ≤ t ∧ 0 < q0 ∧ c.run s = realPt q0 ∧
          p.ofChord c ∧ p.side = .right ∧ p.first = 0 ∧ p.last = s ∧ p.exit = realPt q0 := by
      intro c hc hGX t ht0 ht1 htR
      obtain ⟨δ, hδ, hdisjδ⟩ := hGX.2.2.2.2.2.1 hC0
      obtain ⟨rt, hrt, hrte⟩ := htR
      have hrt_pos : 0 < rt := by have : (0 : ℝ) < (1 : ℝ) * rt := hrt; linarith
      have hSR_cl : IsCompact {u ∈ Icc 0 t | c.run u ∈ realPt '' Icc δ rt} :=
        isCompact_Icc.inter_right ((isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.preimage
          (N17_2Window.continuous_run c))
      have ht_mem : t ∈ {u ∈ Icc 0 t | c.run u ∈ realPt '' Icc δ rt} := by
        refine ⟨⟨ht0.le, le_rfl⟩, rt, ⟨?_, le_rfl⟩, hrte⟩
        by_contra hlt; push_neg at hlt
        exact Set.disjoint_left.1 hdisjδ (by rw [Curve.realTrace, mem_preimage, hrte]; exact N9_8.run_mem_trace c t) ⟨hrt_pos, hlt⟩
      obtain ⟨s, ⟨hsI, ⟨q0, hq0I, hq0e⟩⟩, hsmin⟩ := hSR_cl.exists_isMinOn ⟨t, ht_mem⟩ continuous_id.continuousOn
      have hq0_pos : 0 < q0 := lt_of_lt_of_le hδ hq0I.1
      have hs_pos : 0 < s := lt_of_le_of_ne hsI.1 (fun h0 => by
        have : realPt q0 = pt 0 := hq0e.trans (h0.symm ▸ hc.2.1)
        exact hq0_pos.ne' (Complex.ofReal_injective (OnePoint.coe_injective this)))
      have hgap : Disjoint (Ioo 0 s) (N5_3.sideContacts .right c) := by
        rw [Set.disjoint_left]; intro u hu huc
        rcases N5_3.shore_cases huc.2 with hpole | ⟨x0, hx0, hx0e⟩
        · exact (hu.2.trans_le (hsI.2.trans ht1.le)).ne (hc.1 huc.1 unitInterval.one_mem (hpole.trans hc.2.2.1.symm))
        · have hx0_nn : 0 ≤ x0 := by have : (0 : ℝ) ≤ (1 : ℝ) * x0 := hx0; linarith
          have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0_nn (fun h0 => by
            have : c.run u = pt 0 := hx0e.trans (by rw [← h0]; rfl)
            exact hu.1.ne' (hc.1 huc.1 unitInterval.zero_mem (this.trans hc.2.1.symm)))
          have hx0_geδ : δ ≤ x0 := by
            by_contra hlt; push_neg at hlt
            exact Set.disjoint_left.1 hdisjδ (by rw [Curve.realTrace, mem_preimage, ← hx0e]; exact N9_8.run_mem_trace c u) ⟨hx0_pos, hlt⟩
          have hx0_lert : x0 ≤ rt := by
            have hmono := N5_3.side_contact_order (side := .right) hc
            have hle := hmono.monotoneOn huc ⟨⟨ht0.le, ht1.le⟩, subset_closure ⟨rt, hrt, hrte⟩⟩ (hu.2.le.trans hsI.2)
            simp only [Function.comp_apply, ← hrte, hx0e] at hle
            exact le_of_heightOf_realPt_le hx0_pos.le hrt_pos.le hle
          exact hu.2.not_ge (hsmin ⟨⟨hu.1.le, hu.2.le.trans hsI.2⟩, x0, ⟨hx0_geδ, hx0_lert⟩, hx0e.symm⟩)
      have h0c : 0 ∈ N5_3.sideContacts .right c := (N5_3.side_end_contacts (side := .right) hc.2).1
      have hsc : s ∈ N5_3.sideContacts .right c := ⟨⟨hsI.1, hsI.2.trans ht1.le⟩,
        subset_closure ⟨q0, by show 0 < (1 : ℝ) * q0; linarith, hq0e⟩⟩
      obtain ⟨p, hp, hps, hpf, hpl⟩ := N5_3.between_contacts hc h0c hsc hs_pos hgap
      exact ⟨s, q0, p, hs_pos, hsI.2, hq0_pos, hq0e.symm, hp, hps, hpf, hpl,
        hp.2.2.2.2.1.1.2.2.trans (hpl.symm ▸ hq0e.symm)⟩
    obtain ⟨s₁, q₁, p₁, hs10, hs1t1, hq1, hs1_eq, hp₁, hp₁s, hp₁f, hp₁l, hp₁e⟩ :=
      hfirst_pocket x₁ hc₁ hGX₁ t₁ (hu0.trans (hu01.trans hu1t)) ht11 ht1R
    obtain ⟨s₂, q₂, p₂, hs20, hs2t2, hq2, hs2_eq, hp₂, hp₂s, hp₂f, hp₂l, hp₂e⟩ :=
      hfirst_pocket x₂ hc₂ hGX₂ t₂ (hv0.trans (hv01.trans hv1t)) ht21 (ht_eq ▸ ht1R)
    set i₁_init := N5_3.sideDiskOf hp₁ hp₁s
    set i₂_init := N5_3.sideDiskOf hp₂ hp₂s
    obtain ⟨hpi1, hpi1s, hpi1dom⟩ := N5_3.side_rep_info i₁_init
    obtain ⟨hpi2, hpi2s, hpi2dom⟩ := N5_3.side_rep_info i₂_init
    obtain ⟨hf1_eq, hl1_eq⟩ := N5_3.times_of_dom hc₁ hpi1 hp₁ hpi1dom
    obtain ⟨hf2_eq, hl2_eq⟩ := N5_3.times_of_dom hc₂ hpi2 hp₂ hpi2dom
    obtain ⟨JI, hJI_prob, hJI1, hJI2, hJI_pos⟩ :=
      initial_pocket_couple hk ha0 ha2 hwY hc₁ hc₂ ⟨hu0, hu01.trans hu1⟩ ⟨hv0, hv01.trans hv1⟩ hinit
        hpi1 hpi1s (hf1_eq.trans hp₁f) hpi2 hpi2s (hf2_eq.trans hp₂f)
        hq1 (hpi1.2.2.2.2.1.1.2.2.trans (by rw [hl1_eq, hp₁l]; exact hs1_eq))
        hq2 (hpi2.2.2.2.2.1.1.2.2.trans (by rw [hl2_eq, hp₂l]; exact hs2_eq))
        (N5_3.representative_word hwY hρ i₁_init).1 (N5_3.pocketWord_reads hpi1 wY (a - 2))
        (N5_3.representative_word hwY hρ i₂_init).1 (N5_3.pocketWord_reads hpi2 wY (a - 2))
    obtain ⟨eR, heR_dom, heR_law⟩ := hshared_after t₁ t₂ (hu0.trans (hu01.trans hu1t)) ht11 (hv0.trans (hv01.trans hv1t)) ht21 ht_part ht1R
    let P_R1 : N5_3.SideDisks .right x₁ → Prop := fun i => t₁ ≤ (N5_3.sideRepresentative i).first
    let P_R2 : N5_3.SideDisks .right x₂ → Prop := fun j => t₂ ≤ (N5_3.sideRepresentative j).first
    have hinit_not_R1 : ¬ P_R1 i₁_init := by
      show ¬ t₁ ≤ (N5_3.sideRepresentative i₁_init).first; rw [hf1_eq, hp₁f]; linarith [hs10.trans_le hs1t1]
    have hinit_not_R2 : ¬ P_R2 i₂_init := by
      show ¬ t₂ ≤ (N5_3.sideRepresentative i₂_init).first; rw [hf2_eq, hp₂f]; linarith [hs20.trans_le hs2t2]
    -- Identical 3-block assembly to Case C (with `{t₁ ≤ first}` diagonal via `eR`, `{i₁_init}` coupled via `JI`, and `Mid` independent)!
    set μR1 := Measure.infinitePi (fun i : {i // P_R1 i} => L₁ i.1)
    let diagR : ({i // P_R1 i} → Curve) → ({i // P_R1 i} → Curve) × ({j // P_R2 j} → Curve) :=
      fun Y => (Y, fun j => Y (eR.symm j))
    have hdiagR_m : Measurable diagR := measurable_id.prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply (eR.symm j))
    set JR := μR1.map diagR
    let Q1 : N5_3.SideDisks .right x₁ → Prop := fun i => ¬ P_R1 i ∧ i ≠ i₁_init
    let Q2 : N5_3.SideDisks .right x₂ → Prop := fun j => ¬ P_R2 j ∧ j ≠ i₂_init
    set μM1 := Measure.infinitePi (fun i : {i // Q1 i} => L₁ i.1)
    set μM2 := Measure.infinitePi (fun j : {j // Q2 j} => L₂ j.1)
    set JM := μM1.prod μM2
    let re1 : ({i // P_R1 i} → Curve) × Curve × ({i // Q1 i} → Curve) → (N5_3.SideDisks .right x₁ → Curve) :=
      fun p i => if h1 : P_R1 i then p.1 ⟨i, h1⟩ else if h2 : i = i₁_init then p.2.1 else p.2.2 ⟨i, h1, h2⟩
    let re2 : ({j // P_R2 j} → Curve) × Curve × ({j // Q2 j} → Curve) → (N5_3.SideDisks .right x₂ → Curve) :=
      fun p j => if h1 : P_R2 j then p.1 ⟨j, h1⟩ else if h2 : j = i₂_init then p.2.1 else p.2.2 ⟨j, h1, h2⟩
    let re3 : (({i // P_R1 i} → Curve) × ({j // P_R2 j} → Curve)) × (Curve × Curve) ×
        (({i // Q1 i} → Curve) × ({j // Q2 j} → Curve)) →
        (N5_3.SideDisks .right x₁ → Curve) × (N5_3.SideDisks .right x₂ → Curve) :=
      fun q => (re1 (q.1.1, q.2.1.1, q.2.2.1), re2 (q.1.2, q.2.1.2, q.2.2.2))
    have hre1_m : Measurable re1 := measurable_pi_iff.2 fun i => by
      by_cases h1 : P_R1 i
      · simp only [re1, dif_pos h1]; exact (measurable_pi_apply (⟨i, h1⟩ : {i // P_R1 i})).comp measurable_fst
      · by_cases h2 : i = i₁_init
        · simp only [re1, dif_neg h1, dif_pos h2]; exact measurable_fst.comp measurable_snd
        · simp only [re1, dif_neg h1, dif_neg h2]; exact (measurable_pi_apply (⟨i, h1, h2⟩ : {i // Q1 i})).comp (measurable_snd.comp measurable_snd)
    have hre2_m : Measurable re2 := measurable_pi_iff.2 fun j => by
      by_cases h1 : P_R2 j
      · simp only [re2, dif_pos h1]; exact (measurable_pi_apply (⟨j, h1⟩ : {j // P_R2 j})).comp measurable_fst
      · by_cases h2 : j = i₂_init
        · simp only [re2, dif_neg h1, dif_pos h2]; exact measurable_fst.comp measurable_snd
        · simp only [re2, dif_neg h1, dif_neg h2]; exact (measurable_pi_apply (⟨j, h1, h2⟩ : {j // Q2 j})).comp (measurable_snd.comp measurable_snd)
    have hre3_m : Measurable re3 :=
      (hre1_m.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
      (hre2_m.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    set μ := (JR.prod (JI.prod JM)).map re3
    haveI : IsProbabilityMeasure JR := (Measure.isProbabilityMeasure_map_iff hdiagR_m.aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hre3_m.aemeasurable).2 inferInstance
    have hμ1 : μ.map Prod.fst ≪ Measure.infinitePi L₁ := by
      rw [← infinitePi_3block_eq L₁ P_R1 i₁_init hinit_not_R1, Measure.map_map measurable_fst hre3_m]
      have hfac : Prod.fst ∘ re3 = re1 ∘ Prod.map Prod.fst (Prod.map Prod.fst Prod.fst) := rfl
      rw [hfac, ← Measure.map_map hre1_m (measurable_fst.prodMap (measurable_fst.prodMap measurable_fst)),
        ← Measure.map_prod_map _ _ measurable_fst (measurable_fst.prodMap measurable_fst),
        ← Measure.map_prod_map _ _ measurable_fst measurable_fst]
      have hJR1 : JR.map Prod.fst = μR1 := by rw [Measure.map_map measurable_fst hdiagR_m]; exact Measure.map_id
      have hJM1 : JM.map Prod.fst = μM1 := by
        unfold JM; rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [hJR1, hJM1]
      exact ac_prod_triple_map (ν₂ := L₁ i₁_init) Measure.AbsolutelyContinuous.rfl hJI1 Measure.AbsolutelyContinuous.rfl hre1_m
    have hμ2 : μ.map Prod.snd ≪ Measure.infinitePi L₂ := by
      rw [← infinitePi_3block_eq L₂ P_R2 i₂_init hinit_not_R2, Measure.map_map measurable_snd hre3_m]
      have hfac : Prod.snd ∘ re3 = re2 ∘ Prod.map Prod.snd (Prod.map Prod.snd Prod.snd) := rfl
      rw [hfac, ← Measure.map_map hre2_m (measurable_snd.prodMap (measurable_snd.prodMap measurable_snd)),
        ← Measure.map_prod_map _ _ measurable_snd (measurable_snd.prodMap measurable_snd),
        ← Measure.map_prod_map _ _ measurable_snd measurable_snd]
      have hJR2 : JR.map Prod.snd = Measure.infinitePi (fun j : {j // P_R2 j} => L₂ j.1) := by
        rw [Measure.map_map measurable_snd hdiagR_m]
        exact infinitePi_map_reindex _ _ eR fun i => heR_law i
      have hJM2 : JM.map Prod.snd = μM2 := by
        unfold JM; rw [Measure.map_snd_prod, measure_univ, one_smul]
      rw [hJR2, hJM2]
      exact ac_prod_triple_map (ν₂ := L₂ i₂_init) Measure.AbsolutelyContinuous.rfl hJI2 Measure.AbsolutelyContinuous.rfl hre2_m
    have hQ1_mid : ∀ i : {i // Q1 i}, s₁ ≤ (N5_3.sideRepresentative i.1).first ∧ (N5_3.sideRepresentative i.1).last ≤ t₁ := by
      intro i
      obtain ⟨hnotR, hneI⟩ := i.2
      set p := N5_3.sideRepresentative i.1
      have hlt : p.first < t₁ := not_le.1 hnotR
      obtain ⟨hp, hps, hpdom⟩ := N5_3.side_rep_info i.1
      have hsc1 : s₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨hs10.le, (hs1t1.trans_lt ht11).le⟩,
        subset_closure ⟨q₁, by show 0 < (1 : ℝ) * q₁; linarith, hs1_eq.symm⟩⟩
      have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans_le hs1t1).le, ht11.le⟩, subset_closure ht1R⟩
      have hl_le : p.last ≤ t₁ := by
        by_contra hgt; push_neg at hgt
        exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp hps) ⟨hlt, hgt⟩ htc1
      have hf_ge : s₁ ≤ p.first := by
        by_contra hlt2; push_neg at hlt2
        have hf0 : p.first = 0 := by
          rcases hp.1.lt_or_eq with hpos | heq0
          · exfalso; exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp₁ hp₁s) ⟨hp₁f.symm ▸ hpos, hp₁l.symm ▸ hlt2⟩ (N5_3.side_contacts hp hps).1
          · exact heq0.symm
        have hl_eq_s1 : p.last = s₁ := by
          have hle1 : p.last ≤ s₁ := by
            by_contra hgt1; push_neg at hgt1
            exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp hps) ⟨hlt2, hgt1⟩ hsc1
          rcases hle1.lt_or_eq with hlt1 | heq1
          · exfalso; exact Set.disjoint_left.1 (N5_3.gap_side hc₁ hp₁ hp₁s) ⟨hp₁f.symm ▸ (hf0 ▸ hp.2.1), hp₁l.symm ▸ hlt1⟩ (N5_3.side_contacts hp hps).2
          · exact heq1
        exact hneI (Subtype.ext (hpdom.symm.trans (N5_3.dom_of_times hc₁ hp hps hp₁ hp₁s (hf0.trans hp₁f.symm) (hl_eq_s1.trans hp₁l.symm))))
      exact ⟨hf_ge, hl_le⟩
    have hQ2_mid : ∀ j : {j // Q2 j}, s₂ ≤ (N5_3.sideRepresentative j.1).first ∧ (N5_3.sideRepresentative j.1).last ≤ t₂ := by
      intro j
      obtain ⟨hnotR, hneI⟩ := j.2
      set p := N5_3.sideRepresentative j.1
      have hlt : p.first < t₂ := not_le.1 hnotR
      obtain ⟨hp, hps, hpdom⟩ := N5_3.side_rep_info j.1
      have hsc2 : s₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨hs20.le, (hs2t2.trans_lt ht21).le⟩,
        subset_closure ⟨q₂, by show 0 < (1 : ℝ) * q₂; linarith, hs2_eq.symm⟩⟩
      have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans_le hs2t2).le, ht21.le⟩, subset_closure (ht_eq ▸ ht1R)⟩
      have hl_le : p.last ≤ t₂ := by
        by_contra hgt; push_neg at hgt
        exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp hps) ⟨hlt, hgt⟩ htc2
      have hf_ge : s₂ ≤ p.first := by
        by_contra hlt2; push_neg at hlt2
        have hf0 : p.first = 0 := by
          rcases hp.1.lt_or_eq with hpos | heq0
          · exfalso; exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp₂ hp₂s) ⟨hp₂f.symm ▸ hpos, hp₂l.symm ▸ hlt2⟩ (N5_3.side_contacts hp hps).1
          · exact heq0.symm
        have hl_eq_s2 : p.last = s₂ := by
          have hle1 : p.last ≤ s₂ := by
            by_contra hgt1; push_neg at hgt1
            exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp hps) ⟨hlt2, hgt1⟩ hsc2
          rcases hle1.lt_or_eq with hlt1 | heq1
          · exfalso; exact Set.disjoint_left.1 (N5_3.gap_side hc₂ hp₂ hp₂s) ⟨hp₂f.symm ▸ (hf0 ▸ hp.2.1), hp₂l.symm ▸ hlt1⟩ (N5_3.side_contacts hp hps).2
          · exact heq1
        exact hneI (Subtype.ext (hpdom.symm.trans (N5_3.dom_of_times hc₂ hp hps hp₂ hp₂s (hf0.trans hp₂f.symm) (hl_eq_s2.trans hp₂l.symm))))
      exact ⟨hf_ge, hl_le⟩
    have hposM1 : 0 < μM1 {Y | ∀ i : {i // Q1 i}, Disjoint (Y i).trace (closure Side.left.physicalRay)} := by
      let eM : {i // Q1 i} ≃ {i : N5_3.SideDisks .right x₁ // s₁ ≤ (N5_3.sideRepresentative i).first ∧ (N5_3.sideRepresentative i).last ≤ t₁} :=
        { toFun := fun i => ⟨i.1, hQ1_mid i⟩
          invFun := fun i => ⟨i.1, fun h1 => by linarith [i.2.2, (N5_3.side_rep_info i.1).1.2.1],
            fun heq => by have := i.2.1; rw [heq, hf1_eq, hp₁f] at this; linarith⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h1 := hmid_pos x₁ hc₁ L₁ (fun _ => rfl) s₁ t₁ hs10 hs1t1 ht11 ⟨q₁, by show 0 < (1 : ℝ) * q₁; linarith, hs1_eq.symm⟩ ht1R
      exact infinitePi_pos_disjoint_reindex (fun i : {i // Q1 i} => L₁ i.1) _ eM (fun _ => rfl) isClosed_closure.isCompact h1
    have hposM2 : 0 < μM2 {Y | ∀ j : {j // Q2 j}, Disjoint (Y j).trace (closure Side.left.physicalRay)} := by
      let eM : {j // Q2 j} ≃ {j : N5_3.SideDisks .right x₂ // s₂ ≤ (N5_3.sideRepresentative j).first ∧ (N5_3.sideRepresentative j).last ≤ t₂} :=
        { toFun := fun j => ⟨j.1, hQ2_mid j⟩
          invFun := fun j => ⟨j.1, fun h1 => by linarith [j.2.2, (N5_3.side_rep_info j.1).1.2.1],
            fun heq => by have := j.2.1; rw [heq, hf2_eq, hp₂f] at this; linarith⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h1 := hmid_pos x₂ hc₂ L₂ (fun _ => rfl) s₂ t₂ hs20 hs2t2 ht21 ⟨q₂, by show 0 < (1 : ℝ) * q₂; linarith, hs2_eq.symm⟩ (ht_eq ▸ ht1R)
      exact infinitePi_pos_disjoint_reindex (fun j : {j // Q2 j} => L₂ j.1) _ eM (fun _ => rfl) isClosed_closure.isCompact h1
    refine hpush_finish μ inferInstance hμ1 hμ2 ?_
    set EvI : Set (Curve × Curve) := {p | p.1.Simple ∧ p.2.Simple ∧
      ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < 1 ∧ 0 < a₂ ∧ a₂ < 1 ∧
        p.1.part 0 a₁ = p.2.part 0 a₂ ∧
        Disjoint ((p.1.part a₁ 1).trace ∪ (p.2.part a₂ 1).trace) (closure Side.left.physicalRay)}
    have hprod_pos : 0 < (JR.prod (JI.prod JM)) (univ ×ˢ (EvI ×ˢ
        ({Y | ∀ i, Disjoint (Y i).trace (closure Side.left.physicalRay)} ×ˢ
         {Y | ∀ j, Disjoint (Y j).trace (closure Side.left.physicalRay)}))) := by
      rw [Measure.prod_prod, measure_univ, one_mul, Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_pos hJI_pos.ne' (ENNReal.mul_pos hposM1.ne' hposM2.ne').ne'
    have hae_sp1 : ∀ᵐ q ∂JR.prod (JI.prod JM), ∀ i, N5_3.SidePiece .right x₁ i ((re3 q).1 i) :=
      ae_of_ae_map hre3_m.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable (hμ1.ae_le hP₁_piece))
    have hae_sp2 : ∀ᵐ q ∂JR.prod (JI.prod JM), ∀ j, N5_3.SidePiece .right x₂ j ((re3 q).2 j) :=
      ae_of_ae_map hre3_m.aemeasurable (ae_of_ae_map measurable_snd.aemeasurable (hμ2.ae_le hP₂_piece))
    have hae_diag : ∀ᵐ q ∂JR.prod (JI.prod JM), ∀ i : {i // P_R1 i}, (re3 q).1 i.1 = (re3 q).2 (eR i).1 := by
      have h1 : ∀ᵐ p ∂JR, p.2 = fun j => p.1 (eR.symm j) := by
        unfold JR; refine (ae_map_iff hdiagR_m.aemeasurable
          (measurableSet_eq_fun measurable_snd (measurable_pi_iff.2 fun j => (measurable_pi_apply (eR.symm j)).comp measurable_fst))).2
          (Eventually.of_forall fun _ => rfl)
      have hJR_fst : (JR.prod (JI.prod JM)).map Prod.fst = JR := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (by rwa [hJR_fst])] with q hq i
      have hq' := congrFun hq (eR i)
      change (if h1 : P_R1 i.1 then q.1.1 ⟨i.1, h1⟩ else if h2 : i.1 = i₁_init then q.2.1.1 else q.2.2.1 ⟨i.1, h1, h2⟩) =
        (if h1 : P_R2 (eR i).1 then q.1.2 ⟨(eR i).1, h1⟩ else if h2 : (eR i).1 = i₂_init then q.2.1.2 else q.2.2.2 ⟨(eR i).1, h1, h2⟩)
      rw [dif_pos i.2, dif_pos (eR i).2, hq', Equiv.symm_apply_apply]
    refine hprod_pos.trans_le ((measure_mono_ae ?_).trans (Measure.le_map_apply hre3_m.aemeasurable _))
    filter_upwards [hae_sp1, hae_sp2, hae_diag] with q hsp1 hsp2 hdiag ⟨_, ⟨hsI1, hsI2, a₁', a₂', ha10, ha11, ha20, ha21, hI_eq, hI_disj⟩, hM1, hM2⟩
    refine ⟨hsp1, hsp2, ?_⟩
    -- Exact symmetric assembly to Case C: initial pocket on `[0, σᵢ]`, shared terminal arc on `[bᵢ, 1]`, middle on `[Aᵢ, bᵢ]`!
    set y₁ := N5_3.pastedPath hc₁ hsp1
    set y₂ := N5_3.pastedPath hc₂ hsp2
    set σ₁ := StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) s₁
    set σ₂ := StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) s₂
    set b₁ := StrongMarkov.phr (N5_3.pasteRaw hc₁ hsp1) t₁
    set b₂ := StrongMarkov.phr (N5_3.pasteRaw hc₂ hsp2) t₂
    have hI1_eq : (re3 q).1 i₁_init = q.2.1.1 := by simp [re3, re1, hinit_not_R1]
    have hI2_eq : (re3 q).2 i₂_init = q.2.1.2 := by simp [re3, re2, hinit_not_R2]
    have hbet1 : y₁.between p₁.entry p₁.exit = q.2.1.1 := by rw [← hI1_eq]; exact N5_3.between_pasted hc₁ hsp1 hp₁ hp₁s
    have hbet2 : y₂.between p₂.entry p₂.exit = q.2.1.2 := by rw [← hI2_eq]; exact N5_3.between_pasted hc₂ hsp2 hp₂ hp₂s
    have hI1_st : p₁.entry = pt 0 := hp₁.2.2.2.2.1.1.2.1.trans (hp₁f.symm ▸ hc₁.2.1)
    have hI2_st : p₂.entry = pt 0 := hp₂.2.2.2.2.1.1.2.1.trans (hp₂f.symm ▸ hc₂.2.1)
    have hy1_init_p : y₁.part 0 σ₁ = q.2.1.1 := by
      rw [← hbet1, Curve.between, hI1_st,
        firstTime_eq_of_simple (N5_3.pasted_simple hc₁ hsp1) unitInterval.zero_mem (N5_3.pasted_chord hc₁ hsp1).1]
      have hsc1 : s₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨hs10.le, (hs1t1.trans_lt ht11).le⟩,
        subset_closure ⟨q₁, by show 0 < (1 : ℝ) * q₁; linarith, hs1_eq.symm⟩⟩
      have hrun_s1 : y₁.run σ₁ = p₁.exit := by
        rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) s₁]
        change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one s₁ : ℝ) = p₁.exit
        rw [projIcc_of_mem zero_le_one hsc1.1, N5_3.paste_contact hc₁ hsc1, hs1_eq, hp₁e]
      rw [firstTime_eq_of_simple (N5_3.pasted_simple hc₁ hsp1) (StrongMarkov.phr_mem _ _) hrun_s1]
    have hy2_init_p : y₂.part 0 σ₂ = q.2.1.2 := by
      rw [← hbet2, Curve.between, hI2_st,
        firstTime_eq_of_simple (N5_3.pasted_simple hc₂ hsp2) unitInterval.zero_mem (N5_3.pasted_chord hc₂ hsp2).1]
      have hsc2 : s₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨hs20.le, (hs2t2.trans_lt ht21).le⟩,
        subset_closure ⟨q₂, by show 0 < (1 : ℝ) * q₂; linarith, hs2_eq.symm⟩⟩
      have hrun_s2 : y₂.run σ₂ = p₂.exit := by
        rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) s₂]
        change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one s₂ : ℝ) = p₂.exit
        rw [projIcc_of_mem zero_le_one hsc2.1, N5_3.paste_contact hc₂ hsc2, hs2_eq, hp₂e]
      rw [firstTime_eq_of_simple (N5_3.pasted_simple hc₂ hsp2) (StrongMarkov.phr_mem _ _) hrun_s2]
    set ptI : Sph := q.2.1.1.run a₁'
    have hptI_eq : q.2.1.2.run a₂' = ptI := by
      have := congrArg Curve.finish hI_eq; rw [N1_1J.part_finish, N1_1J.part_finish] at this; exact this.symm
    have hptI_in1 : ptI ∈ (y₁.part 0 σ₁).trace := hy1_init_p.symm ▸ ⟨a₁', ⟨ha10.le, ha11.le⟩, rfl⟩
    have hptI_in2 : ptI ∈ (y₂.part 0 σ₂).trace := hy2_init_p.symm ▸ (hptI_eq ▸ ⟨a₂', ⟨ha20.le, ha21.le⟩, rfl⟩)
    rw [N15_1.trace_part y₁ le_rfl (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2] at hptI_in1
    rw [N15_1.trace_part y₂ le_rfl (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2] at hptI_in2
    obtain ⟨A₁, hA1I, hA1e⟩ := hptI_in1
    obtain ⟨A₂, hA2I, hA2e⟩ := hptI_in2
    have hA1_pos : 0 < A₁ := lt_of_le_of_ne hA1I.1 (fun h0 => by
      have : ptI = pt 0 := hA1e.symm.trans (h0.symm ▸ (N5_3.pasted_chord hc₁ hsp1).1)
      exact ha10.ne' (hsI1 ⟨ha10.le, ha11.le⟩ unitInterval.zero_mem (this.trans ((hI1_eq ▸ (hsp1 i₁_init).2.1).trans (by rw [hf1_eq, hp₁f]; exact hc₁.2.1)).symm)))
    have hA2_pos : 0 < A₂ := lt_of_le_of_ne hA2I.1 (fun h0 => by
      have : ptI = pt 0 := hA2e.symm.trans (h0.symm ▸ (N5_3.pasted_chord hc₂ hsp2).1)
      exact ha20.ne' (hsI2 ⟨ha20.le, ha21.le⟩ unitInterval.zero_mem ((hptI_eq.trans this).trans ((hI2_eq ▸ (hsp2 i₂_init).2.1).trans (by rw [hf2_eq, hp₂f]; exact hc₂.2.1)).symm)))
    have hb1_lt1 : b₁ < 1 := lt_of_le_of_ne (StrongMarkov.phr_mem _ _).2 (fun h1 => by
      have htc1 : t₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨(hs10.trans_le hs1t1).le, ht11.le⟩, subset_closure ht1R⟩
      have hrun_t1 : y₁.run b₁ = x₁.run t₁ := by
        rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) t₁]
        change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one t₁ : ℝ) = x₁.run t₁
        rw [projIcc_of_mem zero_le_one htc1.1, N5_3.paste_contact hc₁ htc1]
      have := (N5_3.pasted_chord hc₁ hsp1).2.1
      rw [show (N5_3.pastedPath hc₁ hsp1).finish = y₁.run 1 from rfl, ← h1, hrun_t1] at this
      exact ht11.ne (hx₁.1 htc1.1 unitInterval.one_mem (this.trans hx₁.2.1.2.1.symm)))
    have hb2_lt1 : b₂ < 1 := lt_of_le_of_ne (StrongMarkov.phr_mem _ _).2 (fun h1 => by
      have htc2 : t₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨(hs20.trans_le hs2t2).le, ht21.le⟩, subset_closure (ht_eq ▸ ht1R)⟩
      have hrun_t2 : y₂.run b₂ = x₂.run t₂ := by
        rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) t₂]
        change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one t₂ : ℝ) = x₂.run t₂
        rw [projIcc_of_mem zero_le_one htc2.1, N5_3.paste_contact hc₂ htc2]
      have := (N5_3.pasted_chord hc₂ hsp2).2.1
      rw [show (N5_3.pastedPath hc₂ hsp2).finish = y₂.run 1 from rfl, ← h1, hrun_t2] at this
      exact ht21.ne (hx₂.1 htc2.1 unitInterval.one_mem (this.trans hx₂.2.1.2.1.symm)))
    have hA1_le_b1 : A₁ ≤ b₁ := hA1I.2.trans (StrongMarkov.monotone_phr _ hs1t1)
    have hA2_le_b2 : A₂ ≤ b₂ := hA2I.2.trans (StrongMarkov.monotone_phr _ hs2t2)
    have hy1_init_eq : y₁.part 0 A₁ = q.2.1.1.part 0 a₁' := by
      have hb := between_part_eq (N5_3.pasted_simple hc₁ hsp1) le_rfl (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 ⟨le_rfl, (StrongMarkov.phr_mem _ _).1⟩ hA1I hA1I.1
      rw [hy1_init_p, show y₁.run 0 = y₁.start from rfl, (N5_3.pasted_chord hc₁ hsp1).1, hA1e] at hb
      rw [← hb, Curve.between, firstTime_eq_of_simple hsI1 unitInterval.zero_mem ((hI1_eq ▸ (hsp1 i₁_init).2.1).trans (by rw [hf1_eq, hp₁f]; exact hc₁.2.1)),
        firstTime_eq_of_simple hsI1 ⟨ha10.le, ha11.le⟩ rfl]
    have hy2_init_eq : y₂.part 0 A₂ = q.2.1.2.part 0 a₂' := by
      have hb := between_part_eq (N5_3.pasted_simple hc₂ hsp2) le_rfl (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 ⟨le_rfl, (StrongMarkov.phr_mem _ _).1⟩ hA2I hA2I.1
      rw [hy2_init_p, show y₂.run 0 = y₂.start from rfl, (N5_3.pasted_chord hc₂ hsp2).1, hA2e] at hb
      rw [← hb, Curve.between, firstTime_eq_of_simple hsI2 unitInterval.zero_mem ((hI2_eq ▸ (hsp2 i₂_init).2.1).trans (by rw [hf2_eq, hp₂f]; exact hc₂.2.1)),
        firstTime_eq_of_simple hsI2 ⟨ha20.le, ha21.le⟩ hptI_eq]
    have hsuf1_eq : y₁.part A₁ σ₁ = q.2.1.1.part a₁' 1 := by
      have hb := between_part_eq (N5_3.pasted_simple hc₁ hsp1) le_rfl (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 hA1I ⟨(StrongMarkov.phr_mem _ _).1, le_rfl⟩ hA1I.2
      rw [hy1_init_p, hA1e] at hb
      have hsc1 : s₁ ∈ N5_3.sideContacts .right x₁ := ⟨⟨hs10.le, (hs1t1.trans_lt ht11).le⟩, subset_closure ⟨q₁, by show 0 < (1 : ℝ) * q₁; linarith, hs1_eq.symm⟩⟩
      have hrun_s1 : y₁.run σ₁ = q.2.1.1.finish := by
        rw [show y₁ = Curve.ofRaw (N5_3.pasteRaw hc₁ hsp1) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₁ hsp1)) s₁]
        change N5_3.pasteRun hc₁ (re3 q).1 (projIcc 0 1 zero_le_one s₁ : ℝ) = q.2.1.1.finish
        rw [projIcc_of_mem zero_le_one hsc1.1, N5_3.paste_contact hc₁ hsc1, ← hp₁l, ← hl1_eq, ← (hsp1 i₁_init).2.2.1, hI1_eq]
      rw [hrun_s1] at hb
      rw [← hb, Curve.between, firstTime_eq_of_simple hsI1 ⟨ha10.le, ha11.le⟩ rfl,
        firstTime_eq_of_simple hsI1 unitInterval.one_mem (show q.2.1.1.run 1 = q.2.1.1.finish from rfl)]
    have hsuf2_eq : y₂.part A₂ σ₂ = q.2.1.2.part a₂' 1 := by
      have hb := between_part_eq (N5_3.pasted_simple hc₂ hsp2) le_rfl (StrongMarkov.phr_mem _ _).1 (StrongMarkov.phr_mem _ _).2 hA2I ⟨(StrongMarkov.phr_mem _ _).1, le_rfl⟩ hA2I.2
      rw [hy2_init_p, hA2e] at hb
      have hsc2 : s₂ ∈ N5_3.sideContacts .right x₂ := ⟨⟨hs20.le, (hs2t2.trans_lt ht21).le⟩, subset_closure ⟨q₂, by show 0 < (1 : ℝ) * q₂; linarith, hs2_eq.symm⟩⟩
      have hrun_s2 : y₂.run σ₂ = q.2.1.2.finish := by
        rw [show y₂ = Curve.ofRaw (N5_3.pasteRaw hc₂ hsp2) from rfl,
          StrongMarkov.run_phr (N4_5B.clock_pos (N5_3.raw_inj hc₂ hsp2)) s₂]
        change N5_3.pasteRun hc₂ (re3 q).2 (projIcc 0 1 zero_le_one s₂ : ℝ) = q.2.1.2.finish
        rw [projIcc_of_mem zero_le_one hsc2.1, N5_3.paste_contact hc₂ hsc2, ← hp₂l, ← hl2_eq, ← (hsp2 i₂_init).2.2.1, hI2_eq]
      rw [hrun_s2] at hb
      rw [← hb, Curve.between, firstTime_eq_of_simple hsI2 ⟨ha20.le, ha21.le⟩ hptI_eq,
        firstTime_eq_of_simple hsI2 unitInterval.one_mem (show q.2.1.2.run 1 = q.2.1.2.finish from rfl)]
    have hy_term_eq : y₁.part b₁ 1 = y₂.part b₂ 1 :=
      pasted_term_eq_of_shared_after hc₁ hc₂ hsp1 hsp2
        (hu0.trans (hu01.trans hu1t)) ht11 (hv0.trans (hv01.trans hv1t)) ht21
        ht_eq ht1R ht_part eR hdiag rfl rfl (hA1_pos.le.trans hA1_le_b1) hb1_lt1 (hA2_pos.le.trans hA2_le_b2) hb2_lt1
    refine ⟨A₁, b₁, A₂, b₂, hA1_pos, hA1_le_b1, hb1_lt1, hA2_pos, hA2_le_b2, hb2_lt1,
      hy1_init_eq.trans (hI_eq.trans hy2_init_eq.symm), hy_term_eq,
      Set.disjoint_union_left.2 ⟨pasted_mid_split_disjoint x₁ hc₁ (re3 q).1 hsp1 s₁ t₁ A₁ σ₁ b₁ hs10 hs1t1 ht11
          ⟨q₁, by show 0 < (1 : ℝ) * q₁; linarith, hs1_eq.symm⟩ ht1R rfl rfl hA1_pos.le hA1I.2 (StrongMarkov.monotone_phr _ hs1t1) hb1_lt1.le
          (fun i hi1 hi2 => by
            have hQ : Q1 i := ⟨fun h1 => by linarith [(N5_3.side_rep_info i).1.2.1],
              fun h2 => by rw [h2, hf1_eq, hp₁f] at hi1; linarith⟩
            have hval : (re3 q).1 i = q.2.2.1 ⟨i, hQ⟩ := by
              change (if h1 : P_R1 i then q.1.1 ⟨i, h1⟩ else if h2 : i = i₁_init then q.2.1.1 else q.2.2.1 ⟨i, h1, h2⟩) = _
              rw [dif_neg hQ.1, dif_neg hQ.2]
            rw [hval]; exact hM1 ⟨i, hQ⟩)
          (hsuf1_eq ▸ (Set.disjoint_union_left.1 hI_disj).1),
        pasted_mid_split_disjoint x₂ hc₂ (re3 q).2 hsp2 s₂ t₂ A₂ σ₂ b₂ hs20 hs2t2 ht21
          ⟨q₂, by show 0 < (1 : ℝ) * q₂; linarith, hs2_eq.symm⟩ (ht_eq ▸ ht1R) rfl rfl hA2_pos.le hA2I.2 (StrongMarkov.monotone_phr _ hs2t2) hb2_lt1.le
          (fun j hj1 hj2 => by
            have hQ : Q2 j := ⟨fun h1 => by linarith [(N5_3.side_rep_info j).1.2.1],
              fun h2 => by rw [h2, hf2_eq, hp₂f] at hj1; linarith⟩
            have hval : (re3 q).2 j = q.2.2.2 ⟨j, hQ⟩ := by
              change (if h1 : P_R2 j then q.1.2 ⟨j, h1⟩ else if h2 : j = i₂_init then q.2.1.2 else q.2.2.2 ⟨j, h1, h2⟩) = _
              rw [dif_neg hQ.1, dif_neg hQ.2]
            rw [hval]; exact hM2 ⟨j, hQ⟩)
          (hsuf2_eq ▸ (Set.disjoint_union_left.1 hI_disj).2)⟩⟩

/-! ### Main stub-constancy theorem: `g x₁ = g x₂` for matching small stubs on `G_X` -/

/-- **Stub-constancy of `g`**: for any two typical `x₁, x₂` with matching small `r`-stubs at both
ends, `g x₁ = g x₂`. Combines Case 1 (`¬ C0 ∧ ¬ Cinf`, direct `Input6_4` on `(x₁, x₂)`) and Cases
2–4 (`C0 ∨ Cinf`, `couple_holderDraws_sameEndsOff` + `Input6_4` on a coupled pair `(y₁, y₂)`). -/
theorem stub_eq_implies_g_eq {k a : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    {wX wY : Word} (hwX : wX.legal) (hwY : wY.legal) (hatY : wY.atMostOne)
    {g h : Curve → ℝ}
    {GX GY : Set Curve}
    (hGX_good : ∀ x ∈ GX, GoodX k wX x ∧ Holder x .right wY)
    (hGX_K : ∀ x ∈ GX, ∀ᵐ y ∂holderDraw k wY .right (a - 2) x, y ∈ GY ∧ h y = g x)
    (hGY_H : ∀ y ∈ GY, Holder y .left wX.check ∧ ∀ᵐ x ∂holderDraw k wX.check .left (a - 2) y, g x = h y)
    (h32 : Input3_2) (h64 : Input6_4) (hrect : InputRect k) (hOne : InputOneSided k)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < dist (pt 0 : Sph) pole / 3)
    {x₁ x₂ : Curve} (hx₁ : x₁ ∈ GX) (hx₂ : x₂ ∈ GX)
    (hstub0 : x₁.stub r = x₂.stub r) (hstub1 : x₁.rev.stub r = x₂.rev.stub r) :
    g x₁ = g x₂ := by
  have hρ : -2 < a - 2 := by linarith
  obtain ⟨hG1, hH1⟩ := hGX_good x₁ hx₁
  obtain ⟨hG2, hH2⟩ := hGX_good x₂ hx₂
  obtain ⟨u₀, u₁, v₀, v₁, hu0, hu01, hu1, hv0, hv01, hv1, hinit, hterm⟩ :=
    stub_eq_implies_end_arcs ⟨hH1.1, hH1.2.1⟩ ⟨hH2.1, hH2.2.1⟩ hr0 hr1 hstub0 hstub1
  by_cases hvisit : wX.check.cum .right 0 < avoid k ∨ wX.check.total .right < avoid k
  · -- Cases 2–4: couple `K x₁` and `K x₂` into `SameEndsOff .left`!
    obtain ⟨P, hP_prob, hP1, hP2, hP_pos⟩ :=
      couple_holderDraws_sameEndsOff hk ha0 ha2 hwX hwY hatY hH1 hH2 hG1 hG2 hvisit
        hu0 hu01 hu1 hv0 hv01 hv1 hinit hterm h32 hrect hOne
    have hP_good : ∀ᵐ p ∂P, (p.1 ∈ GY ∧ h p.1 = g x₁) ∧ (p.2 ∈ GY ∧ h p.2 = g x₂) := by
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hP1.ae_le (hGX_K x₁ hx₁)),
        ae_of_ae_map measurable_snd.aemeasurable (hP2.ae_le (hGX_K x₂ hx₂))] with p h1 h2
      exact ⟨h1, h2⟩
    -- Since `0 < P {p | SameEndsOff .left p.1 p.2}` and `hP_good` holds `P`-a.e., pick ONE pair `(y₁, y₂)`!
    have hne : ({p : Curve × Curve | SameEndsOff .left p.1 p.2} ∩
        {p : Curve × Curve | (p.1 ∈ GY ∧ h p.1 = g x₁) ∧ (p.2 ∈ GY ∧ h p.2 = g x₂)}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : P {p : Curve × Curve | SameEndsOff .left p.1 p.2} = 0 := by
        refine measure_mono_null_ae ?_ (measure_empty (μ := P))
        filter_upwards [hP_good] with p hp hSE
        rw [← hempty]; exact ⟨hSE, hp⟩
      exact hP_pos.ne' h0
    obtain ⟨⟨y₁, y₂⟩, hSE, ⟨hy1G, hy1h⟩, ⟨hy2G, hy2h⟩⟩ := hne
    obtain ⟨hy1H, hy1_ae⟩ := hGY_H y₁ hy1G
    obtain ⟨hy2H, hy2_ae⟩ := hGY_H y₂ hy2G
    have hchk_leg : wX.check.legal := N7_1K.legal_check hwX
    obtain ⟨-, -, ⟨μc, hμc_prob, hμc1, hμc2⟩⟩ :=
      h64 k .left wX.check (a - 2) hk hchk_leg.1 (fun r hr => hchk_leg.2 .left r hr) hρ y₁ y₂ hy1H hy2H hSE
    have hae_c : ∀ᵐ x ∂μc, g x = h y₁ ∧ g x = h y₂ :=
      Filter.Eventually.and (hμc1.ae_le hy1_ae) (hμc2.ae_le hy2_ae)
    obtain ⟨x, hx1_eq, hx2_eq⟩ := hae_c.exists
    exact hy1h.symm.trans (hx1_eq.symm.trans (hx2_eq.trans hy2h))
  · -- Case 1 (`¬ C0 ∧ ¬ Cinf`): `x₁, x₂` miss ALL of `Side.right.physicalRay`, so `SameEndsOff .right x₁ x₂` holds directly!
    push_neg at hvisit
    have hd1 : Disjoint x₁.trace Side.right.physicalRay := hG1.2.2.2.2.2.2.2.2 (not_lt.2 hvisit.1) (not_lt.2 hvisit.2)
    have hd2 : Disjoint x₂.trace Side.right.physicalRay := hG2.2.2.2.2.2.2.2.2 (not_lt.2 hvisit.1) (not_lt.2 hvisit.2)
    have hclR_eq : closure Side.right.physicalRay = Side.right.physicalRay ∪ {pt 0, pole} := by
      ext z; constructor
      · intro hz
        have hcl : IsClosed (Side.right.physicalRay ∪ {pt 0, pole}) := by
          have h1 : (Side.right.physicalRay ∪ {pt 0, pole})ᶜ =
              pt '' ({w : ℂ | w.im ≠ 0} ∪ {w : ℂ | w.re < 0}) := by
            ext y; cases y using OnePoint.rec with
            | infty =>
              exact iff_of_false (not_not.2 (Or.inr (Or.inr rfl))) (by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw)
            | coe w =>
              simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff,
                mem_image, mem_setOf_eq, Side.physicalRay, Side.ray]
              constructor
              · intro h; refine ⟨w, ?_, rfl⟩
                by_cases him : w.im = 0
                · right; by_contra hge; push_neg at hge
                  rcases hge.eq_or_lt with h0 | hpos
                  · exact h (Or.inr (Or.inl (congrArg pt (Complex.ext h0.symm (by simpa using him)))))
                  · exact h (Or.inl ⟨w.re, by show 0 < (1 : ℝ) * w.re; linarith, congrArg pt (Complex.ext rfl (by simp [him]))⟩)
                · exact Or.inl him
              · rintro ⟨w', hw', hww⟩ (⟨t, ht, hte⟩ | h0 | hp)
                · have h1 := OnePoint.coe_injective hww; have h2 := OnePoint.coe_injective hte
                  subst h1; rw [← h2] at hw'
                  rcases hw' with hne | hneg
                  · exact hne (by simp)
                  · simp only [Complex.ofReal_re] at hneg; have : (0 : ℝ) < (1 : ℝ) * t := ht; linarith
                · have h1 := OnePoint.coe_injective hww; have h2 := OnePoint.coe_injective h0
                  subst h1; rw [h2] at hw'; rcases hw' with hne | hneg
                  · exact hne rfl
                  · simp at hneg
                · exact OnePoint.coe_ne_infty _ hp
          rw [← isOpen_compl_iff, h1]
          exact OnePoint.isOpenEmbedding_coe.isOpenMap _
            ((isOpen_ne_fun Complex.continuous_im continuous_const).union
              (isOpen_lt Complex.continuous_re continuous_const))
        exact closure_minimal subset_union_left hcl hz
      · rintro (hR | h0 | hp)
        · exact subset_closure hR
        · rw [h0]
          have hseq : Tendsto (fun n : ℕ => realPt (1 / ((n : ℝ) + 1))) atTop (𝓝 (pt 0)) := by
            have h1 := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            exact h1
          exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n =>
            ⟨1 / ((n : ℝ) + 1), by show 0 < (1 : ℝ) * (1 / ((n : ℝ) + 1)); positivity, rfl⟩)
        · rw [hp]
          have hseq : Tendsto (fun n : ℕ => realPt ((n : ℝ) + 1)) atTop (𝓝 pole) := by
            have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ)) atTop (cocompact ℂ) := by
              rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
              refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
              change (n : ℝ) ≤ ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
            have h2 := OnePoint.tendsto_coe_infty (X := ℂ); rw [coclosedCompact_eq_cocompact] at h2
            exact h2.comp h1
          exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n =>
            ⟨(n : ℝ) + 1, by show 0 < (1 : ℝ) * ((n : ℝ) + 1); positivity, rfl⟩)
    have hmiss_mid : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c) (hd : Disjoint c.trace Side.right.physicalRay)
        (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1),
        Disjoint (c.part a b).trace (closure Side.right.physicalRay) := by
      intro c hc hd a b ha hab hb
      rw [N15_1.trace_part c ha.le hab hb.le, hclR_eq, Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ (hR | h0 | hp)
      · exact Set.disjoint_left.1 hd ⟨t, ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩, rfl⟩ hR
      · exact (ha.trans_le ht.1).ne' (hc.1 ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩ unitInterval.zero_mem (h0.trans hc.2.1.symm))
      · exact (ht.2.trans_lt hb).ne (hc.1 ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩ unitInterval.one_mem (hp.trans hc.2.2.1.symm))
    have hSE_R : SameEndsOff .right x₁ x₂ :=
      ⟨u₀, u₁, v₀, v₁, hu0, hu01.le, hu1, hv0, hv01.le, hv1, hinit, hterm,
        Set.disjoint_union_left.2 ⟨hmiss_mid x₁ ⟨hH1.1, hH1.2.1⟩ hd1 u₀ u₁ hu0 hu01.le hu1,
          hmiss_mid x₂ ⟨hH2.1, hH2.2.1⟩ hd2 v₀ v₁ hv0 hv01.le hv1⟩⟩
    obtain ⟨-, -, ⟨μc, hμc_prob, hμc1, hμc2⟩⟩ :=
      h64 k .right wY (a - 2) hk hwY.1 (fun r hr => hwY.2 .right r hr) hρ x₁ x₂ hH1 hH2 hSE_R
    have hae_c : ∀ᵐ y ∂μc, h y = g x₁ ∧ h y = g x₂ :=
      Filter.Eventually.and (hμc1.ae_le ((hGX_K x₁ hx₁).mono fun _ h => h.2))
        (hμc2.ae_le ((hGX_K x₂ hx₂).mono fun _ h => h.2))
    obtain ⟨y, hy1, hy2⟩ := hae_c.exists
    exact hy1.symm.trans hy2

end IGBlueprint.Lib.N6_5
