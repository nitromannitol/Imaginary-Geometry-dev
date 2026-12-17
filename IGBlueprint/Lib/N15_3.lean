import IGBlueprint.Lib.N15_3Ins
import IGBlueprint.Lib.N2_7Life
import IGBlueprint.Lib.N2_5Stage
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N4_3Rep
import InteractingSLE.Spec.Supplement.CounterflowSeedGerm
import InteractingSLE.Spec.Supplement.GW4LeafConn
import InteractingSLE.Spec.Supplement.RLCG8DetApproach

/-!
# Node 15.3: the cumulative of a filled interval is above `-2` (steps B2 and B4)

IG.tex 7208-7215: "By the skipped-point argument the curve visits `y` before `z`. All right forces
through `y` coalesce at the support end, so `s > -2` by continuation."

Pathwise, on a generated stage of infinite lifetime solving the integrated equations of a word
with a passive mark `z` (B1):
* at the first visit `t₀` of `z` the mark `z` is swallowed (`swallows`): a real point visited
  is not alive afterwards (Leo, `RLC.G8Det.not_alive_of_real_visit`), and an earlier swallowing
  of `z` or of a farther point would mean a visit of `[z, ∞)` before `t₀`
  (`CfNoReturn.exists_visit_of_isSwallowedBy`), after which `z` is never visited
  (`Theorem14.GW4Leaf.trace_ne_of_real_swallowed`). This is B2, "first visits are first
  swallowings".
* So the force point of `z` meets the driver at `t₀` (`N2_7Contact.contact_of_swallows`), hence
  so do all nearer right force points, and no farther one does (a contact means a swallowing,
  `N2_7Contact.not_exposed_of_contact_local`).
* The continuation threshold fails before the lifetime, so the colliding right group, which is
  the cumulative through `z`, has weight above `-2`. This is B4.

`cum_gt_right` / `cum_gt_left` are the curve-level statements (the left one through the reflected
stage), `lower` the lower half of the first clause of node 15.3 on either side, and `assemble`
the node from the two remaining restart steps.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3

open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7Contact

/-- **B2 and B4 on the right, pathwise.** -/
theorem cum_gt_of_visit {q : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {a : Stage}
    {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q xL xR ρL ρR a.W vL vR b a.life)
    (hW : Continuous a.W) (hVc : ∀ i, Continuous (vR i)) (hg : a.generated) (hl : a.life = ⊤)
    (j0 : Fin nR) (hz : 0 < xR j0) (hgt : ∀ i, j0 < i → xR j0 < xR i)
    (t : ℝ≥0) (ht : a.η t = (xR j0 : ℂ)) :
    -2 < ∑ i, if xR i ≤ xR j0 then ρR i else 0 := by
  set z := xR j0 with hzdef
  obtain ⟨hw0, -, hvR0, -, -, -, -, -, hwle, hmono, -, hintR, -, -, hvReq, -, -, hnot, -⟩ := hp
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hηc : Continuous a.η := N2_5.continuous_eta_of_generated hg
  have hlt : ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life := fun v => by rw [hl]; exact ENNReal.coe_lt_top
  have hint : ∀ (i : Fin nR) (v : ℝ≥0),
      IntervalIntegrable (fun s => 2 / gapF (vR i) a.W s) MeasureTheory.volume 0 v := by
    intro i v
    refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlt v) i).const_mul (-2))
    show -2 * (a.W s.toNNReal - vR i s.toNNReal)⁻¹ = 2 / (vR i s.toNNReal - a.W s.toNNReal)
    rw [show vR i s.toNNReal - a.W s.toNNReal =
      -(a.W s.toNNReal - vR i s.toNNReal) by ring, div_neg, div_eq_mul_inv]
    ring
  -- the first visit of `z`
  have hS : IsClosed {s : ℝ≥0 | a.η s = (z : ℂ)} := isClosed_eq hηc continuous_const
  have hne : ({s : ℝ≥0 | a.η s = (z : ℂ)}).Nonempty := ⟨t, ht⟩
  set t0 := sInf {s : ℝ≥0 | a.η s = (z : ℂ)} with ht0def
  have ht0 : a.η t0 = (z : ℂ) := hS.csInf_mem hne (OrderBot.bddBelow _)
  have hmin : ∀ s, s < t0 → a.η s ≠ (z : ℂ) := fun s hs he =>
    not_le.2 hs (csInf_le (OrderBot.bddBelow _) he)
  have hγ0 : a.η 0 = 0 := by simpa using hγ.1
  -- nothing at or beyond `z` is visited before `t0`
  have key : ∀ s : ℝ≥0, s < t0 → ∀ r : ℝ, z ≤ r → a.η s ≠ (r : ℂ) := by
    intro s hs r hr hsr
    rcases hr.lt_or_eq with hr | hr
    · exact InteractingSLE.Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hw0 hγ hsr
        (Or.inr ⟨hz, hr⟩) (fun s' hs' => hmin s' (lt_of_le_of_lt hs' hs)) t0 ht0
    · exact hmin s hs (by rw [hsr, hr])
  have hvis : ∀ y : ℝ, 0 < y → ∀ v : ℝ≥0, ¬ a.toDrive.exposed y v →
      ∃ s : ℝ≥0, s ≤ v ∧ ∃ r : ℝ, y ≤ r ∧ a.η s = (r : ℂ) := fun y hy v hv =>
    InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy hγ hW hw0 hy hv
  -- B2: the first visit is the swallowing of `z`
  have ht0pos : t0 ≠ 0 := by
    intro h0
    rw [h0, hγ0] at ht0
    exact hz.ne' (by exact_mod_cast ht0.symm)
  have hsw : a.toDrive.swallows z t0 := by
    refine ⟨ht0pos, (hlt t0).le, ?_, ?_⟩
    · intro hex
      obtain ⟨u, hu, hexu⟩ := N2_7Life.exposed_extend a.toDrive hW (by rw [hw0]; exact hz) hex
      exact InteractingSLE.RLC.G8Det.not_alive_of_real_visit hηc hW hw0 hγ hu ht0 hexu
    · intro v hv
      by_contra hn
      obtain ⟨s, hs, r, hr, hsr⟩ := hvis z hz v hn
      exact key s (lt_of_le_of_lt hs hv) r hr hsr
  have hcont := contact_of_swallows a.toDrive hW hw0 (hVc j0) hz (hvR0 j0)
    (fun v _ => hwle v (hlt v) j0) (fun v _ => hvReq v (hlt v) j0) (fun v _ => hint j0 v) hsw
  -- the colliding right group at `t0` is the marks through `z`
  have hcoll : ∀ i : Fin nR, vR i t0 = a.W t0 ↔ xR i ≤ z := by
    intro i
    constructor
    · intro he
      by_contra hlt'
      push Not at hlt'
      have hxi : 0 < xR i := hz.trans hlt'
      have hne' := not_exposed_of_contact_local a.toDrive hW hw0 (hVc i) hxi (hvR0 i)
        (fun v _ => hvReq v (hlt v) i) (hint i t0) he
      obtain ⟨s, hs, r, hr, hsr⟩ := hvis _ hxi t0 hne'
      rcases hs.lt_or_eq with hs | hs
      · exact key s hs r (hlt'.le.trans hr) hsr
      · rw [hs, ht0] at hsr
        have : z = r := by exact_mod_cast hsr
        linarith
    · intro hle
      have hij : i ≤ j0 := by
        by_contra h
        push Not at h
        exact absurd hle (not_le.2 (hgt i h))
      exact le_antisymm ((hmono t0 (hlt t0) hij).trans_eq hcont.1) (hwle t0 (hlt t0) i)
  -- B4: the threshold fails at `t0`
  have hB := hnot t0 (hlt t0)
  unfold InteractingSLE.ForceWord.ThresholdCondition at hB
  push Not at hB
  obtain ⟨-, hB⟩ := hB
  rw [Finset.sum_filter] at hB
  refine lt_of_lt_of_eq hB (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : xR i ≤ z
  · simp [h, (hcoll i).2 h]
  · simp [h, mt (hcoll i).1 h]

/-- The right version on a stage of a word. -/
theorem cum_gt_of_visit_right {q : ℝ} {w : Word} (hw : w.ordered) {a : Stage} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.V .left (i : ℕ) t) (fun i t => a.V .right (i : ℕ) t) b a.life)
    (hfr : a.toDrive.frozen w) (hg : a.generated) (hl : a.life = ⊤)
    (j0 : Fin w.right.length) (hz : 0 < w.xR j0) (hgt : ∀ i, j0 < i → w.xR j0 < w.xR i)
    (t : ℝ≥0) (ht : a.η t = (w.xR j0 : ℂ)) :
    -2 < w.cum .right (w.xR j0) := by
  refine lt_of_lt_of_eq (cum_gt_of_visit hp hfr.1 (fun i => hfr.2.1 .right i) hg hl j0 hz hgt t ht)
    (Finset.sum_congr rfl fun i _ => ?_)
  show _ = if |w.xR i| ≤ w.xR j0 then w.ρR i else 0
  rw [abs_of_nonneg (hw.2.2.2 i)]

/-- The left version on a stage of a word, through the reflected stage. -/
theorem cum_gt_of_visit_left {q : ℝ} {w : Word} (hw : w.ordered) {a : Stage} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.V .left (i : ℕ) t) (fun i t => a.V .right (i : ℕ) t) b a.life)
    (hfr : a.toDrive.frozen w) (hg : a.generated) (hl : a.life = ⊤)
    (j0 : Fin w.left.length) (hz : w.xL j0 < 0) (hgt : ∀ i, j0 < i → w.xL i < w.xL j0)
    (t : ℝ≥0) (ht : a.η t = (w.xL j0 : ℂ)) :
    -2 < w.cum .left |w.xL j0| := by
  have h := cum_gt_of_visit (a := N1_1.reflStage a) hp.reflect
    (by show Continuous fun t => -a.W t; exact hfr.1.neg)
    (fun i => (hfr.2.1 .left i).neg) (N1_1.generated_refl hg) hl j0
    (by simp only [Pi.neg_apply]; linarith) (fun i hi => by simp only [Pi.neg_apply]; linarith [hgt i hi]) t
    (by
      show InteractingSLE.LP.reflectC (a.η t) = ((-w.xL j0 : ℝ) : ℂ)
      rw [ht]
      simp [InteractingSLE.LP.reflectC])
  refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun i _ => ?_)
  show _ = if |w.xL i| ≤ |w.xL j0| then w.ρL i else 0
  rw [abs_of_nonpos (hw.2.1 i), abs_of_neg hz]
  simp only [Pi.neg_apply]

/-- A run of an ordered word whose chord ends at the target and visits the real point `y`
almost surely has a stage of infinite lifetime visiting `y`. -/
theorem exists_good_stage {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) (y : ℝ)
    (hc : ∀ᵐ c ∂chordal q w, c.finish = pole) (hv : ∀ᵐ c ∂chordal q w, y ∈ c.realTrace) :
    ∃ (a : Stage) (b : ℝ≥0 → ℝ), InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.V .left (i : ℕ) t) (fun i t => a.V .right (i : ℕ) t) b a.life ∧
      a.toDrive.frozen w ∧ a.generated ∧ a.life = ⊤ ∧ ∃ t : ℝ≥0, a.η t = (y : ℂ) := by
  obtain ⟨e, X, hR, -⟩ : IsStageLaw q w (stageLaw q w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hq hw)
  have hch := N6_3.chordal_eq_raw hq hw hR
  obtain ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [hch] at hc hv
  have hc' := ae_of_ae_map hmeas.aemeasurable hc
  have hv' := ae_of_ae_map hmeas.aemeasurable hv
  have : IsProbabilityMeasure e.law := hP
  obtain ⟨ω, hω1, hω2, hω3, hω4⟩ := (hc'.and (hv'.and (hE.2.2.2.2.and hae))).exists
  have hgood := PathMeasurable.good_of_generated hω4.2
  have hl : (X ω).life = ⊤ := by
    rw [N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood] at hω1
    by_contra hne
    simp [Stage.fromTime, Stage.endPoint, hne, pt, pole] at hω1
  have hη : ∃ t : ℝ≥0, (X ω).η t = (y : ℂ) := by
    simp only [Curve.realTrace, mem_preimage, N15_3G1Cut.trace_ofRaw, mem_range] at hω2
    obtain ⟨u, hu⟩ := hω2
    rw [PathMeasurable.raw_apply, if_pos hgood] at hu
    unfold Stage.fromTime at hu
    split_ifs at hu with h1
    · exact ⟨_, OnePoint.coe_injective hu⟩
    · simp [Stage.endPoint, hl, pole, realPt, pt] at hu
  exact ⟨X ω, fun t => B t ω, hω3, hω4.1, hω4.2, hl, hη⟩

/-- **B2 and B4 on the right, for the chord.** If the chord of an ordered word ends at the
target and visits a positive mark `z` almost surely, and every farther right mark is strictly
farther, then the right cumulative through `z` is above `-2`. -/
theorem cum_gt_right {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) (j0 : Fin w.right.length)
    (hz : 0 < w.xR j0) (hgt : ∀ i, j0 < i → w.xR j0 < w.xR i)
    (hc : ∀ᵐ c ∂chordal q w, c.finish = pole)
    (hv : ∀ᵐ c ∂chordal q w, w.xR j0 ∈ c.realTrace) :
    -2 < w.cum .right (w.xR j0) := by
  obtain ⟨a, b, hp, hfr, hg, hl, t, ht⟩ := exists_good_stage hq hw _ hc hv
  exact cum_gt_of_visit_right hw hp hfr hg hl j0 hz hgt t ht

/-- **B2 and B4 on the left, for the chord.** -/
theorem cum_gt_left {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) (j0 : Fin w.left.length)
    (hz : w.xL j0 < 0) (hgt : ∀ i, j0 < i → w.xL i < w.xL j0)
    (hc : ∀ᵐ c ∂chordal q w, c.finish = pole)
    (hv : ∀ᵐ c ∂chordal q w, w.xL j0 ∈ c.realTrace) :
    -2 < w.cum .left |w.xL j0| := by
  obtain ⟨a, b, hp, hfr, hg, hl, t, ht⟩ := exists_good_stage hq hw _ hc hv
  exact cum_gt_of_visit_left hw hp hfr hg hl j0 hz hgt t ht

/-- A split index for an increasing list of positions. -/
theorem exists_split {m : ℕ} {f : Fin m → ℝ} (hf : Monotone f) (z : ℝ) :
    ∃ n ≤ m, (∀ i : Fin m, (i : ℕ) < n → f i ≤ z) ∧ ∀ i : Fin m, n ≤ (i : ℕ) → z < f i := by
  have hP : ∃ k, ∀ i : Fin m, k ≤ (i : ℕ) → z < f i :=
    ⟨m, fun i hi => absurd i.2 (not_lt.2 hi)⟩
  refine ⟨Nat.find hP, Nat.find_min' hP (fun i hi => absurd i.2 (not_lt.2 hi)),
    fun i hi => ?_, Nat.find_spec hP⟩
  by_contra h
  push Not at h
  exact absurd (Nat.find_min' hP fun i' hi' => h.trans_le (hf (show i ≤ i' from hi')))
    (not_le.2 hi)

/-- **The lower bound of node 15.3 on the right side.** A positive point `x` of an open
mark-free set visited in full by a chord ending at the target has right cumulative above `-2`. -/
theorem lower_right {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {I : Set ℝ} (hIo : IsOpen I)
    (hIm : Disjoint I w.marks) (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace) {x : ℝ} (hx : x ∈ I)
    (hx0 : 0 < x) : -2 < w.cum .right |x| := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIo x hx
  set z := x + ε / 2 with hzdef
  have hseg : ∀ y, x ≤ y → y ≤ z → y ∈ I := fun y h1 h2 => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith)
  have hzI : z ∈ I := hseg z (by linarith) le_rfl
  have hnomark : ∀ i : Fin w.right.length, ¬ (x < w.xR i ∧ w.xR i ≤ z) := fun i h =>
    hIm.ne_of_mem (hseg _ h.1.le h.2)
      (show w.xR i ∈ w.marks from Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)) rfl
  have hz0 : 0 < z := by linarith
  obtain ⟨n, hn, hlo, hhi⟩ := exists_split hw.2.2.1 z
  have hlen := len_insR hn z
  have hw' := ordered_insR hw hn hz0.le hlo (fun i h => (hhi i h).le)
  have hch := chordal_insR hK hw hn hz0.le hlo (fun i h => (hhi i h).le)
  let j0 : Fin (insR w n z).right.length := ⟨n, by rw [← hlen]; omega⟩
  have hxj : (insR w n z).xR j0 = z := by
    show ((insR w n z).right.get j0).1 = z
    rw [get_insR_self hn]
  have hgt : ∀ i, j0 < i → (insR w n z).xR j0 < (insR w n z).xR i := by
    intro i hi
    rw [hxj]
    have hi0 : n < (i : ℕ) := hi
    have hin : i ∈ Set.range (skip n hlen) := by
      by_contra h
      have := range_skip hn z i h
      omega
    obtain ⟨i', rfl⟩ := hin
    have hval := skip_val n hlen i'
    have hi' : n ≤ (i' : ℕ) := by
      by_contra h
      push Not at h
      rw [hval, if_pos h] at hi0
      omega
    show z < ((insR w n z).right.get (skip n hlen i')).1
    rw [get_skip hn]
    exact hhi i' hi'
  have hpos := cum_gt_right hK hw' j0 (by rw [hxj]; exact hz0) hgt (by rw [hch]; exact hc)
    (by rw [hch, hxj]; filter_upwards [hf] with c hc; exact hc hzI)
  rw [hxj, cum_insR w hn] at hpos
  refine lt_of_lt_of_eq hpos ?_
  rw [abs_of_pos hx0]
  show (∑ i : Fin w.right.length, if |w.xR i| ≤ z then w.ρR i else 0) =
    ∑ i : Fin w.right.length, if |w.xR i| ≤ x then w.ρR i else 0
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (hw.2.2.2 i)]
  have := hnomark i
  by_cases h1 : w.xR i ≤ x
  · simp [h1, h1.trans (show x ≤ z by linarith)]
  · have h2 : ¬ w.xR i ≤ z := fun h2 => this ⟨not_le.1 h1, h2⟩
    simp [h1, h2]

/-- **The lower bound of node 15.3 on the left side.** -/
theorem lower_left {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {I : Set ℝ} (hIo : IsOpen I)
    (hIm : Disjoint I w.marks) (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace) {x : ℝ} (hx : x ∈ I)
    (hx0 : x < 0) : -2 < w.cum .left |x| := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIo x hx
  set z := x - ε / 2 with hzdef
  have hseg : ∀ y, z ≤ y → y ≤ x → y ∈ I := fun y h1 h2 => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith)
  have hzI : z ∈ I := hseg z le_rfl (by linarith)
  have hnomark : ∀ i : Fin w.left.length, ¬ (z ≤ w.xL i ∧ w.xL i < x) := fun i h =>
    hIm.ne_of_mem (hseg _ h.1 h.2.le)
      (show w.xL i ∈ w.marks from Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)) rfl
  have hz0 : z < 0 := by linarith
  obtain ⟨n, hn, hlo', hhi'⟩ := exists_split (f := fun i => -w.xL i)
    (fun i j hij => neg_le_neg (hw.1 hij)) (-z)
  have hlo : ∀ i : Fin w.left.length, (i : ℕ) < n → z ≤ w.xL i := fun i h => by
    have := hlo' i h
    linarith
  have hhi : ∀ i : Fin w.left.length, n ≤ (i : ℕ) → w.xL i < z := fun i h => by
    have := hhi' i h
    linarith
  have hlen := len_insL hn z
  have hw' := ordered_insL hw hn hz0.le hlo (fun i h => (hhi i h).le)
  have hch := chordal_insL hK hw hn hz0.le hlo (fun i h => (hhi i h).le)
  let j0 : Fin (insL w n z).left.length := ⟨n, by rw [← hlen]; omega⟩
  have hxj : (insL w n z).xL j0 = z := by
    show ((insL w n z).left.get j0).1 = z
    rw [get_insL_self hn]
  have hgt : ∀ i, j0 < i → (insL w n z).xL i < (insL w n z).xL j0 := by
    intro i hi
    rw [hxj]
    have hi0 : n < (i : ℕ) := hi
    have hin : i ∈ Set.range (skip n hlen) := by
      by_contra h
      have := range_skipL hn z i h
      omega
    obtain ⟨i', rfl⟩ := hin
    have hval := skip_val n hlen i'
    have hi' : n ≤ (i' : ℕ) := by
      by_contra h
      push Not at h
      rw [hval, if_pos h] at hi0
      omega
    show ((insL w n z).left.get (skip n hlen i')).1 < z
    rw [get_skipL hn]
    exact hhi i' hi'
  have hpos := cum_gt_left hK hw' j0 (by rw [hxj]; exact hz0) hgt (by rw [hch]; exact hc)
    (by rw [hch, hxj]; filter_upwards [hf] with c hc; exact hc hzI)
  rw [hxj, cum_insL w hn] at hpos
  refine lt_of_lt_of_eq hpos ?_
  rw [abs_of_neg hz0, abs_of_neg hx0]
  show (∑ i : Fin w.left.length, if |w.xL i| ≤ -z then w.ρL i else 0) =
    ∑ i : Fin w.left.length, if |w.xL i| ≤ -x then w.ρL i else 0
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonpos (hw.2.1 i)]
  have := hnomark i
  by_cases h1 : -w.xL i ≤ -x
  · simp [h1, h1.trans (show -x ≤ -z by linarith)]
  · have h2 : ¬ -w.xL i ≤ -z := fun h2 => this ⟨by linarith, by linarith⟩
    simp [h1, h2]

/-- **The lower bound of node 15.3** (first clause, lower half), on either side. -/
theorem lower {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) {I : Set ℝ} (hIo : IsOpen I)
    (hs : I ⊆ s.ray) (hIm : Disjoint I w.marks) (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace)
    {x : ℝ} (hx : x ∈ I) : -2 < w.cum s |x| := by
  have hr := hs hx
  cases s with
  | left =>
    have : x < 0 := by simp only [Side.ray, Side.sign, mem_setOf_eq] at hr; linarith
    exact lower_left hK hw hc hIo hIm hf hx this
  | right =>
    have : 0 < x := by simp only [Side.ray, Side.sign, mem_setOf_eq] at hr; linarith
    exact lower_right hK hw hc hIo hIm hf hx this

/-- **Assembly of node 15.3.** The lower bound is `lower`. The upper bound `hup` and the
single visit with one access `hvis` are the steps of the printed proof that restart the chord at
a cut between visits and at the first visit (IG.tex 7215-7230). `A` stands for `soleAccess`,
which is defined in the frozen file of the node. -/
theorem assemble (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace) (A : Curve → Sph → Prop)
    (hup : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      -2 < w.cum s |x| → w.cum s |x| ≤ crit K)
    (hvis : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) →
        ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 ∧ A c (realPt x)) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 ∧ A c (realPt x) := by
  intro I hIJ hIo hIc hIm x hx
  have hlow : -2 < w.cum s |x| :=
    lower (by linarith [hK.1]) hw.1 hc s hIo (hIJ.trans hs) hIm
      (hf.mono fun c h => hIJ.trans h) hx
  have hmem : w.cum s |x| ∈ Ioc (-2) (crit K) := ⟨hlow, hup I hIJ hIo hIc hIm x hx hlow⟩
  exact ⟨hmem, hvis I hIJ hIo hIc hIm x hx hmem⟩

end IGBlueprint.Lib.N15_3
