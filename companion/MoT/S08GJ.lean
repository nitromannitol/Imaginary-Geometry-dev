import MoT.S08GI
import MoT.S05M2

/-!
# Piece 8g, part J: reading the cut chart from the future ray and the force

`off T`: the disk without the future ray, a measurable function of the ray. `Cut.read`: for one sample, the cut chart is the normalized
Riemann map of `off T` in the strip coordinate with the marks at the prime ends of `0` and `V`, translated so that the edges are on the
circle exactly for `x ≥ 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib MeasureTheory
open scoped Real NNReal
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S08G
open Anc8 MoT.S05M2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The first index with a measurable property. -/
theorem exists_first {A : Ω → ℕ → Prop} (hA : ∀ n, MeasurableSet {ω | A ω n}) :
    ∃ N : Ω → ℕ, Measurable N ∧ ∀ ω, (∃ n, A ω n) → A ω (N ω) := by
  classical
  have h1 : ∀ ω, ∃ n, A ω n ∨ ∀ m, ¬A ω m := fun ω => by
    by_cases h : ∃ n, A ω n
    · obtain ⟨n, hn⟩ := h; exact ⟨n, Or.inl hn⟩
    · push Not at h; exact ⟨0, Or.inr h⟩
  refine ⟨fun ω => Nat.find (h1 ω), measurable_find h1 fun n => ?_, fun ω ⟨n, hn⟩ => ?_⟩
  · refine (hA n).union ?_
    have e : {ω | ∀ m, ¬A ω m} = ⋂ m, {ω | A ω m}ᶜ := by ext ω; simp
    exact (show MeasurableSet {ω | ∀ m, ¬A ω m} by rw [e]; exact MeasurableSet.iInter fun m => (hA m).compl)
  · exact (Nat.find_spec (h1 ω)).resolve_right fun h => h n hn

theorem hits_iff {P : ℕ → ℂ} {q : ℂ} {r : ℝ} :
    (closedBall q r ∩ closure (range P)).Nonempty ↔ ∀ n : ℕ, ∃ i, dist (P i) q < r + 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨y, h1, h2⟩ n
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.1 h2 (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨i, ?_⟩
    have h3 := dist_triangle (P i) y q
    rw [dist_comm (P i) y] at h3
    linarith [mem_closedBall.1 h1]
  · intro h
    choose i hi using h
    have hb : ∀ n, P (i n) ∈ closedBall q (r + 1) := fun n => mem_closedBall.2 ((hi n).le.trans (by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith))
    obtain ⟨y, -, φ, hφ, hy⟩ := (isCompact_closedBall q (r + 1)).tendsto_subseq hb
    refine ⟨y, mem_closedBall.2 ?_, mem_closure_of_tendsto hy (Eventually.of_forall fun n => mem_range_self _)⟩
    have h1 : Tendsto (fun n => r + 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [add_zero] at h1
    exact le_of_tendsto_of_tendsto (hy.dist tendsto_const_nhds) h1 (Eventually.of_forall fun n => (hi (φ n)).le)

/-- The points of the future ray at a dense set of times, and zero. -/
def pts (T : ℝ≥0 → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => T (TopologicalSpace.denseSeq ℝ≥0 n)

/-- The disk without the closed future ray. -/
def off (T : ℝ≥0 → ℂ) : Window := win (closure (range (pts T)) ∪ (ball 0 1)ᶜ)ᶜ

theorem measurable_off {T : Ω → ℝ≥0 → ℂ} (hT : ∀ t, Measurable fun ω => T ω t) : Measurable fun ω => off (T ω) := by
  refine measurable_off_hits (F := fun ω => closure (range (pts (T ω))) ∪ (ball 0 1)ᶜ)
    (fun ω => isClosed_closure.union isOpen_ball.isClosed_compl) fun q r hr => ?_
  have hP : ∀ i, Measurable fun ω => pts (T ω) i := fun i => by
    cases i with
    | zero => exact measurable_const
    | succ n => exact hT _
  have e : {ω | (closedBall (rpt q) (r : ℝ) ∩ (closure (range (pts (T ω))) ∪ (ball 0 1)ᶜ)).Nonempty} =
      (⋂ n : ℕ, ⋃ i, {ω | dist (pts (T ω) i) (rpt q) < r + 1 / ((n : ℝ) + 1)}) ∪
        {_ω | (closedBall (rpt q) (r : ℝ) ∩ (ball 0 1)ᶜ).Nonempty} := by
    ext ω
    simp only [inter_union_distrib_left, union_nonempty, mem_ofPred_eq, hits_iff, mem_union, mem_iInter, mem_iUnion]
  rw [e]
  exact (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt ((hP i).dist measurable_const) measurable_const).union (MeasurableSet.const _)

theorem Cut.isOpen {T : ℝ≥0 → ℂ} {V : ℂ} {f : ℂ → ℂ} (c : Cut T V f) : IsOpen (f '' S) :=
  QuantumZipper.CA.isOpen_image_of_injOn' isOpen_S c.diff c.inj

theorem Cut.off_eq {T : ℝ≥0 → ℂ} {V : ℂ} {f : ℂ → ℂ} (c : Cut T V f) : points (off T) = f '' S := by
  have h1 : closure (range (pts T)) ∪ (ball 0 1)ᶜ = (f '' S)ᶜ := by
    have h2 : (f '' S)ᶜ = insert 0 (range T) ∪ (ball 0 1)ᶜ := by
      rw [c.image, sdiff_eq, compl_inter, compl_compl, union_comm]; rfl
    have h3 : range (pts T) ⊆ insert 0 (range T) := by
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨_, rfl⟩
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · exact closure_minimal ((h3.trans subset_union_left).trans h2.ge) c.isOpen.isClosed_compl
    · exact subset_union_right.trans h2.ge
    · rw [h2]
      refine union_subset_union_left _ (insert_subset (subset_closure ⟨0, rfl⟩) ?_)
      refine (c.cont.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq ℝ≥0)).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n + 1, rfl⟩
  rw [off, h1, compl_compl]; exact c.isOpen.interior_eq

theorem edge_seq (x : ℝ) : Tendsto (fun n : ℕ => (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (edge x 0) ∧
    Tendsto (fun n : ℕ => (x : ℂ) + ((π - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (edge x π) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc : Continuous fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hs : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
  have hp := Real.pi_gt_three
  constructor <;> refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · exact (hc.tendsto 0).comp h0
  · rw [mem_S]; simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    exact ⟨(hs n).1, by linarith [(hs n).2]⟩
  · have h1 := h0.const_sub π
    rw [sub_zero] at h1
    exact (hc.tendsto π).comp h1
  · rw [mem_S]; simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    exact ⟨by linarith [(hs n).2], by linarith [(hs n).1]⟩

/-- A chart of the strip onto the component of `z₀` with the two marks `a`, `b` of the disk at the ends. -/
def stripMap (U : Window) (z₀ a b z : ℂ) : ℂ := rmap U z₀ (mob a b z)

/-- The limit of `|g|` at a point of the lower and of the upper edge. -/
def lowL (g : ℂ → ℂ) (x : ℝ) : ℝ := limUnder atTop fun n : ℕ => ‖g ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)‖
def upL (g : ℂ → ℂ) (x : ℝ) : ℝ := limUnder atTop fun n : ℕ => ‖g ((x : ℂ) + ((π - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)‖

open Classical in
/-- The last coordinate before which one of the edges is inside the disk. -/
def cutAt (g : ℂ → ℂ) : ℝ := (⨆ q : ℚ, if lowL g q < 1 ∨ upL g q < 1 then (((q : ℝ) : EReal)) else ⊥).toReal

theorem lowL_eq {g : ℂ → ℂ} {x : ℝ} {ζ : ℂ} (h : Tendsto g (edge x 0) (𝓝 ζ)) : lowL g x = ‖ζ‖ :=
  (h.norm.comp (edge_seq x).1).limUnder_eq
theorem upL_eq {g : ℂ → ℂ} {x : ℝ} {ζ : ℂ} (h : Tendsto g (edge x π) (𝓝 ζ)) : upL g x = ‖ζ‖ :=
  (h.norm.comp (edge_seq x).2).limUnder_eq

theorem cutAt_eq {g : ℂ → ℂ} {s : ℝ} (h1 : ∀ x : ℝ, x < s → lowL g x < 1 ∨ upL g x < 1)
    (h2 : ∀ x : ℝ, s < x → ¬(lowL g x < 1 ∨ upL g x < 1)) : cutAt g = s := by
  classical
  have h : (⨆ q : ℚ, if lowL g q < 1 ∨ upL g q < 1 then (((q : ℝ) : EReal)) else ⊥) = (s : EReal) := by
    refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun y hy => ?_)
    · split_ifs with h3
      · exact EReal.coe_le_coe_iff.2 (not_lt.1 fun h4 => h2 q h4 h3)
      · exact bot_le
    · obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 hy
      have h4 : (q : ℝ) < s := EReal.coe_lt_coe_iff.1 hq2
      refine lt_of_lt_of_le hq1 (le_iSup_of_le q ?_)
      rw [ite_eq_left (h1 q h4)]
  unfold cutAt
  rw [show (⨆ q : ℚ, if lowL g q < 1 ∨ upL g q < 1 then (((q : ℝ) : EReal)) else ⊥) = (s : EReal) by convert h, EReal.toReal_coe]

/-- **The reading at one sample.** -/
theorem Cut.read {T : ℝ≥0 → ℂ} {V : ℂ} {f : ℂ → ℂ} (c : Cut T V f) {z₀ : ℂ} (hz₀ : z₀ ∈ points (off T)) {w₀ w₁ : ℕ → ℂ}
    (h₀ : ∀ k, w₀ k ∈ points (off T)) (l₀ : Tendsto w₀ atTop (𝓝 0)) (h₁ : ∀ k, w₁ k ∈ points (off T)) (l₁ : Tendsto w₁ atTop (𝓝 V))
    {g : ℂ → ℂ} (hg : g = stripMap (off T) z₀ (pend (off T) z₀ w₀) (pend (off T) z₀ w₁)) : ∀ z ∈ S, f z = g (z + cutAt g) := by
  have hOe := c.off_eq
  have hbij : BijOn f S (points (off T)) := by rw [hOe]; exact c.inj.bijOn_image
  have hconn : IsPreconnected (points (off T)) := by
    rw [hOe]; exact convex_S.isPreconnected.image f c.diff.continuousOn
  have hcpt : points (cpt (off T) z₀) = points (off T) := hconn.connectedComponentIn hz₀
  have hSS : IsSimplyConnected S := by
    have hI : Complex.I ∈ S := mem_S.2 ⟨by simp, by simp; linarith [Real.pi_gt_three]⟩
    have : ContractibleSpace S := convex_S.contractibleSpace ⟨_, hI⟩
    exact (inferInstance : SimplyConnectedSpace S)
  have hdisk : Disky (off T) z₀ := by
    refine ⟨hz₀, ?_, fun h => ?_⟩
    · rw [hcpt]; exact InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_S ⟨c.diff, hbij⟩ hSS
    · rw [hcpt, hOe, c.image] at h
      have h2 : (2 : ℂ) ∈ D := (h.ge (mem_univ (2 : ℂ))).1
      rw [D, mem_ball_zero_iff] at h2; norm_num at h2
  obtain ⟨hr, -, hr2⟩ := rinv_spec hdisk
  rw [hcpt] at hr hr2
  obtain ⟨a, b, s, ha, hb, hab, hH⟩ := strip_onto_ball (H := rinv (off T) z₀ ∘ f) (hr.1.comp c.diff hbij.mapsTo) (hr.2.comp hbij)
  have hpend : ∀ {w : ℕ → ℂ}, (∀ k, w k ∈ points (off T)) → (Tendsto w atTop (𝓝 0) → pend (off T) z₀ w = a) ∧
      (Tendsto w atTop (𝓝 V) → pend (off T) z₀ w = b) := fun {w} hw => by
    choose u hu hfu using fun k => hbij.surjOn (hw k)
    have e1 : f ∘ u = w := funext hfu
    have e2 : (fun k => rinv (off T) z₀ (w k)) = fun k => mob a b (u k + s) := funext fun k => by
      rw [← hH (u k) (hu k), Function.comp_apply, hfu]
    have hback := c.back (l := atTop) (g := u) (Eventually.of_forall hu)
    rw [e1] at hback
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [pend, e2]; exact ((mob_neg ha hb hab).comp ((endNeg_shift s).comp (hback.1 h))).limUnder_eq
    · rw [pend, e2]; exact ((mob_pos ha hb hab).comp ((endPos_shift s).comp (hback.2 h))).limUnder_eq
  rw [(hpend h₀).1 l₀, (hpend h₁).2 l₁] at hg
  have hgf : ∀ z ∈ S, g (z + s) = f z := fun z hz => by
    rw [hg, stripMap, ← hH z hz]; exact hr2 _ (hbij.mapsTo hz)
  have hgl : ∀ {x y : ℝ} {ζ : ℂ}, Tendsto f (edge (x - s) y) (𝓝 ζ) → Tendsto g (edge x y) (𝓝 ζ) := fun {x y ζ} h => by
    have h1 := edge_shift (-s) x y
    rw [← sub_eq_add_neg] at h1
    refine (h.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h2 := hgf _ ((add_mem_S (-s)).2 hz)
    simp only [Function.comp_apply]
    rw [← h2]; congr 1; push_cast; ring
  have hcut : cutAt g = s := by
    refine cutAt_eq (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨y, hy, ζ, hζ, h⟩ := c.left (x - s) (by linarith)
      have h3 := mem_ball_zero_iff.1 hζ
      rcases hy with rfl | rfl
      · exact Or.inl (by rw [lowL_eq (hgl h)]; exact h3)
      · exact Or.inr (by rw [upL_eq (hgl h)]; exact h3)
    · obtain ⟨ζ, hζ, h⟩ := c.right (x - s) (by linarith) 0 (Or.inl rfl)
      obtain ⟨ζ', hζ', h'⟩ := c.right (x - s) (by linarith) π (Or.inr rfl)
      rw [lowL_eq (hgl h), upL_eq (hgl h'), mem_sphere_zero_iff_norm.1 hζ, mem_sphere_zero_iff_norm.1 hζ']
      simp
  intro z hz
  rw [hcut, hgf z hz]

theorem Cut.zero_mem {T : ℝ≥0 → ℂ} {V : ℂ} {f : ℂ → ℂ} (c : Cut T V f) :
    (0 : ℂ) ∈ closure (points (off T)) ∧ V ∈ closure (points (off T)) := by
  have h1 := endNeg_neBot
  have h2 := endPos_neBot
  rw [c.off_eq]
  exact ⟨mem_closure_of_tendsto c.neg (by filter_upwards [mem_endNeg] with z hz using mem_image_of_mem f hz),
    mem_closure_of_tendsto c.pos (by filter_upwards [mem_endPos] with z hz using mem_image_of_mem f hz)⟩

end MoT.S08G
