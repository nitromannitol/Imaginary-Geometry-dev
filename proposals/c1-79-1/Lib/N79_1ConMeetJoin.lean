import IGBlueprint.Lib.N79_1ConMeetTwo
import IGBlueprint.Lib.N79_1ConMeetOldStep
import IGBlueprint.Lib.N62_4ChartUniform
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N79_1ConEdgeSmall
import IGBlueprint.Lib.N79_1ConEdgeHeights

/-! ## The join of `MeetOn2`: the old edge -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw
open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1
  IGBlueprint.Root79Tail IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_7Fin
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open QuantumZipper InteractingSLE
open scoped NNReal ENNReal Real Classical

/-! ### The named hypotheses -/

/-- No line 2 of a cut comes back to the inner edge at a later turn of its own force mark. -/
def ContactOffMarks (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → J.separated → ∀ᵐ h ∂J.gaussian p, ∀ K : Curve, J.lineBefore p h true K →
    ∀ t ∈ Ioo (0:ℝ) 1, K.run t ∈ J.base → ∀ n : ℤ, n ≠ 0 → (value (K.run t)).im ≠ J.force + fullTurn * n

/-- Lemma P on the cut: a line 2 which meets an edge line with no jump in its window on the inner edge does so with the
start of the edge line and the force mark on the same side. -/
def RootSide (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → J.separated → ∀ᵐ h ∂J.gaussian p, ∀ A : Curve, J.lineBefore p h true A →
    ∀ (c ε : ℚ) (y : ℝ), EdgeOk p J true (c,ε,y) →
      (∀ z ∈ Icc ((c:ℝ) - 2*ε) ((c:ℝ) + 2*ε), ∀ n : ℤ,
        z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n) →
      ∀ a t b : ℝ, 0 < a → a < t → t < b → b < 1 → (A.part a b).subarc (J.edgeLine p true c ε y h) →
        A.run t ∈ J.base → 0 < (y - (value (A.run t)).im) * (J.force - (value (A.run t)).im)

/-- `MeetOn2` where the rest of line 1 does not come from the old inner edge around the contact. -/
def MeetOn2New (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i, EdgeOk p J true i → ∀ s0 s q0 q : ℝ, 0 ≤ s0 → s0 < s → s < 1 →
      0 ≤ q0 → q0 < q → q < 1 →
      H.run '' Icc s0 s = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q0 q →
      H.run s0 = (lineOf p J (restrictField J.window h) true (.inr i)).run q0 →
      H.run s = (lineOf p J (restrictField J.window h) true (.inr i)).run q → H.run s ∈ J.base →
      ∀ K, J.lineBefore p (restrictField J.window h) true K → ∀ a t b : ℝ, 0 < a → a < t → t < b → b < 1 →
      H.run '' Icc 0 s = K.run '' Icc 0 t → H.run s = K.run t →
      (K.part a b).subarc (lineOf p J (restrictField J.window h) true (.inr i)) →
      ¬ (∀ᶠ y : ℝ in 𝓝 (value (H.run s)).im, (Φc ((y:ℂ)*Complex.I)).re = 0) →
        ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1,
          H.run '' Icc s u = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q v

/-! ### Simple arcs -/

/-- Traversal of an arc of a simple curve by an injective path. -/
lemma arc_through {L : Curve} (hL : L.Simple) {f : ℝ → Sph} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (hs : ∀ x ∈ Icc a b, f x ∈ L.run '' Icc 0 1) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧ InjOn m (Icc a b) ∧ MapsTo m (Icc a b) (Icc 0 1) ∧
      ∀ x ∈ Icc a b, L.run (m x) = f x := by
  set m : ℝ → ℝ := fun x => Function.invFunOn L.run (Icc 0 1) (f x) with hm
  have h1 : ∀ x ∈ Icc a b, m x ∈ Icc (0:ℝ) 1 ∧ L.run (m x) = f x := fun x hx => by
    have h := hs x hx
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  refine ⟨m, ?_, ?_, fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2⟩
  · haveI : CompactSpace (Icc (0:ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hr : Continuous fun u : Icc (0:ℝ) 1 => L.run u.1 :=
      (IGBlueprint.Root79Back.crun L).comp_continuous continuous_subtype_val fun u => u.2
    have he : IsEmbedding fun u : Icc (0:ℝ) 1 => L.run u.1 :=
      (hr.isClosedEmbedding fun u v e => Subtype.ext (hL u.2 v.2 e)).isEmbedding
    rw [continuousOn_iff_continuous_restrict]
    have : Continuous fun x : Icc a b => (⟨m x.1, (h1 x.1 x.2).1⟩ : Icc (0:ℝ) 1) := by
      refine he.continuous_iff.2 ?_
      have e : ((fun u : Icc (0:ℝ) 1 => L.run u.1) ∘ fun x : Icc a b => ⟨m x.1, (h1 x.1 x.2).1⟩) =
          fun x : Icc a b => f x.1 := funext fun x => (h1 x.1 x.2).2
      rw [e]
      exact continuousOn_iff_continuous_restrict.1 hf
    exact continuous_subtype_val.comp this
  · intro x hx y hy e
    exact hi hx hy (by rw [← (h1 x hx).2, ← (h1 y hy).2, e])

/-- The same, oriented. -/
lemma arc_mono {L : Curve} (hL : L.Simple) {f : ℝ → Sph} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (hs : ∀ x ∈ Icc a b, f x ∈ L.run '' Icc 0 1) {α β : ℝ} (hα : α ∈ Icc (0:ℝ) 1)
    (hβ : β ∈ Icc (0:ℝ) 1) (hαβ : α ≤ β) (ha : f a = L.run α) (hb : f b = L.run β) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧ StrictMonoOn m (Icc a b) ∧ MapsTo m (Icc a b) (Icc 0 1) ∧
      (∀ x ∈ Icc a b, L.run (m x) = f x) ∧ m a = α ∧ m b = β := by
  obtain ⟨m, mc, mi, mm, me⟩ := arc_through hL hf hi hs
  have ia : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have ib : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ea : m a = α := hL (mm ia) hα (by rw [me a ia, ha])
  have eb : m b = β := hL (mm ib) hβ (by rw [me b ib, hb])
  exact ⟨m, mc, mc.strictMonoOn_of_injOn_Icc hab.le (by rw [ea, eb]; exact hαβ) mi, mm, me, ea, eb⟩

lemma arc_image {f g : ℝ → Sph} {m : ℝ → ℝ} {a b : ℝ} (mc : ContinuousOn m (Icc a b))
    (mm : StrictMonoOn m (Icc a b)) (me : ∀ x ∈ Icc a b, g (m x) = f x) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y)
    (hy : y ≤ b) : f '' Icc x y = g '' Icc (m x) (m y) := by
  have s : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
  rw [← (mc.mono s).image_Icc_of_monotoneOn hxy (mm.monotoneOn.mono s), image_image]
  exact image_congr fun z hz => (me z (s hz)).symm

/-- A part of a curve which is a part of a simple curve runs along it in the same direction. -/
lemma sub_mono {K L : Curve} (hK : K.Simple) (hL : L.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : (K.part a b).subarc L) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧ StrictMonoOn m (Icc a b) ∧ MapsTo m (Icc a b) (Icc 0 1) ∧
      ∀ x ∈ Icc a b, L.run (m x) = K.run x := by
  obtain ⟨α, hα, β, hβ, e⟩ := h
  have hs : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have part : ∀ (c : Curve) (u w : ℝ), u ≤ w →
      (c.part u w).trace = c.run '' Icc u w ∧ (c.part u w).run 0 = c.run u ∧ (c.part u w).finish = c.run w := by
    intro c u w huw
    set Gf : ℝ → Sph := fun s => c.run (u + (w - u) * s) with hG
    have Gc : ContinuousOn Gf (Icc (0:ℝ) 1) :=
      ((run_cont_c c).comp (by fun_prop : Continuous fun s : ℝ => u + (w - u) * s)).continuousOn
    obtain ⟨κ, hκ⟩ := exists_clocked Gc
    have im : (fun s : ℝ => u + (w - u) * s) '' Icc (0:ℝ) 1 = Icc u w := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        have h1 := mul_nonneg (sub_nonneg.2 huw) hx.1
        have h2 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 huw)
        exact ⟨by linarith, by linarith⟩
      · have := intermediate_value_Icc (f := fun s : ℝ => u + (w - u) * s) (zero_le_one (α := ℝ))
          (by fun_prop : Continuous fun s : ℝ => u + (w - u) * s).continuousOn
        simpa using this
    refine ⟨?_, ?_, ?_⟩
    · show (Curve.ofFun Gf).trace = _
      rw [hκ.trace, ← im, image_image]
    · have h0 := hκ.run 0 ⟨le_rfl, zero_le_one⟩
      rw [hκ.toClk.zero] at h0
      show (Curve.ofFun Gf).run 0 = _
      rw [h0]; simp [hG]
    · show (Curve.ofFun Gf).finish = _
      rw [hκ.finish]; simp [hG]
  have hβ1 : β ∈ Icc (0:ℝ) 1 := ⟨hα.1.trans hβ.1, hβ.2⟩
  obtain ⟨t1, f1, e1⟩ := part K a b hab.le
  obtain ⟨t2, f2, e2⟩ := part L α β hβ.1
  have ht : K.run '' Icc a b = L.run '' Icc α β := by rw [← t1, ← t2, e]
  obtain ⟨m, mc, mm, mt, me, -, -⟩ := arc_mono hL hab (f := K.run) ((IGBlueprint.Root79Back.crun K).mono hs)
    (hK.mono hs) (fun x hx => image_mono (Icc_subset_Icc hα.1 hβ.2) (ht ▸ mem_image_of_mem K.run hx))
    hα hβ1 hβ.1 (by rw [← f1, ← f2, e]) (by rw [← e1, ← e2, e])
  exact ⟨m, mc, mm, mt, me⟩

/-- Two arcs from the same point, one of them an initial piece of the other. -/
lemma arc_initial {X Y : Curve} (hX : X.Simple) (hY : Y.Simple) {x0 x1 y0 y1 y2 : ℝ} (hx0 : 0 ≤ x0) (hx : x0 < x1)
    (hx1 : x1 ≤ 1) (hy0 : 0 ≤ y0) (hy : y0 < y1) (hy1 : y1 ≤ 1) (h : X.run '' Icc x0 x1 = Y.run '' Icc y0 y1)
    (h0 : X.run x0 = Y.run y0) (h2 : y0 < y2) (h21 : y2 ≤ y1) :
    ∃ x2 ∈ Ioc x0 x1, X.run '' Icc x0 x2 = Y.run '' Icc y0 y2 ∧ X.run x2 = Y.run y2 := by
  have sx : Icc x0 x1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx0 hx1
  have sy : Icc y0 y1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hy0 hy1
  obtain ⟨m, mc, mi, mm, me⟩ := arc_through hY (f := X.run) ((IGBlueprint.Root79Back.crun X).mono sx) (hX.mono sx)
    (fun x hx' => image_mono sy (h ▸ mem_image_of_mem X.run hx'))
  have i0 : x0 ∈ Icc x0 x1 := ⟨le_rfl, hx.le⟩
  have i1 : x1 ∈ Icc x0 x1 := ⟨hx.le, le_rfl⟩
  have img : m '' Icc x0 x1 = Icc y0 y1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx', rfl⟩
      obtain ⟨z, hz, e⟩ : X.run x ∈ Y.run '' Icc y0 y1 := h ▸ mem_image_of_mem X.run hx'
      rw [show m x = z from hY (mm hx') (sy hz) (by rw [me x hx', e])]
      exact hz
    · intro z hz
      obtain ⟨x, hx', e⟩ : Y.run z ∈ X.run '' Icc x0 x1 := h.symm ▸ mem_image_of_mem Y.run hz
      exact ⟨x, hx', hY (mm hx') (sy hz) (by rw [me x hx', e])⟩
  have m0 : m x0 = y0 := hY (mm i0) (sy ⟨le_rfl, hy.le⟩) (by rw [me x0 i0, h0])
  have le01 : m x0 ≤ m x1 := m0 ▸ (img ▸ mem_image_of_mem m i1 : m x1 ∈ Icc y0 y1).1
  have mono : StrictMonoOn m (Icc x0 x1) := mc.strictMonoOn_of_injOn_Icc hx.le le01 mi
  obtain ⟨x2, hx2, e2⟩ : y2 ∈ m '' Icc x0 x1 := img.symm ▸ ⟨h2.le, h21⟩
  have lt : x0 < x2 := hx2.1.lt_of_ne fun e => by
    rw [← e, m0] at e2
    exact h2.ne e2
  refine ⟨x2, ⟨lt, hx2.2⟩, ?_, by rw [← me x2 hx2, e2]⟩
  rw [arc_image (g := Y.run) mc mono me le_rfl lt.le hx2.2, m0, e2]

/-! ### Legality and the windows -/

lemma lattice_gap (x v : ℝ) (h : ∀ n : ℤ, x ≠ v + fullTurn * n) :
    ∃ d > 0, ∀ n : ℤ, d ≤ |x - (v + fullTurn * n)| := by
  have hT : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  set n0 : ℤ := ⌊(x - v)/fullTurn⌋ with hn0
  have h1 : (n0:ℝ) * fullTurn ≤ x - v := (le_div_iff₀ hT).1 (Int.floor_le _)
  have h2 : x - v < ((n0:ℝ) + 1) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
  have h3 : 0 < x - (v + fullTurn * n0) := by
    refine lt_of_le_of_ne (by nlinarith) fun e => h n0 (by linarith)
  have h4 : 0 < v + fullTurn * (n0 + 1) - x := by nlinarith
  refine ⟨min (x - (v + fullTurn * n0)) (v + fullTurn * (n0 + 1) - x), lt_min h3 h4, fun n => ?_⟩
  rcases le_or_gt n n0 with hn | hn
  · have : (n:ℝ) ≤ n0 := by exact_mod_cast hn
    exact (min_le_left _ _).trans (le_trans (by nlinarith) (le_abs_self _))
  · have : (n0:ℝ) + 1 ≤ n := by exact_mod_cast hn
    exact (min_le_right _ _).trans (le_trans (by nlinarith) (neg_le_abs _))

lemma leftHeight_window (p : PairParameters) (J : AnnularCut) {lo hi : ℝ}
    (hz : ∀ z ∈ Icc lo hi, ∀ n : ℤ, z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n)
    {u w : ℝ} (hu : u ∈ Icc lo hi) (hw : w ∈ Icc lo hi) : J.leftHeight p u = J.leftHeight p w := by
  have hT : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  wlog huw : u ≤ w generalizing u w
  · exact (this hw hu (le_of_not_ge huw)).symm
  have hs : Icc u w ⊆ Icc lo hi := Icc_subset_Icc hu.1 hw.2
  have fl : ⌊(u - J.driver)/fullTurn⌋ = ⌊(w - J.driver)/fullTurn⌋ := by
    have le : ⌊(u - J.driver)/fullTurn⌋ ≤ ⌊(w - J.driver)/fullTurn⌋ := Int.floor_le_floor (by gcongr)
    refine le_antisymm le (not_lt.1 fun lt => ?_)
    set n := ⌊(w - J.driver)/fullTurn⌋ with hn
    have h1 : (n:ℝ) * fullTurn ≤ w - J.driver := (le_div_iff₀ hT).1 (Int.floor_le _)
    have h2 : u - J.driver < (n:ℝ) * fullTurn := by
      have := Int.floor_lt.1 lt
      exact (div_lt_iff₀ hT).1 this
    exact (hz (J.driver + fullTurn * n) (hs ⟨by nlinarith, by nlinarith⟩) n).1 rfl
  set n := ⌊(w - J.driver)/fullTurn⌋ with hn
  have iff : u - fullTurn * n < J.force ↔ w - fullTurn * n < J.force := by
    refine ⟨fun h => ?_, fun h => by linarith⟩
    by_contra c
    exact (hz (J.force + fullTurn * n) (hs ⟨by linarith, by linarith [not_lt.1 c]⟩) n).2 rfl
  simp only [AnnularCut.leftHeight, fl, ← hn, iff]

lemma legal_of_off (p : PairParameters) (J : AnnularCut) (hk : (0:ℝ) < p.q) {c ε y : ℝ} (hε : 0 < ε)
    (hz : ∀ z ∈ Icc (c - 2*ε) (c + 2*ε), ∀ n : ℤ,
      z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n)
    (hr : (eWord p J true c ε y).ready) : (eWord p J true c ε y).legal := by
  have hb := edgeSteps_spec p J c hε
  set b := J.edgeSteps p c ε with hbd
  have hc : c ∈ Icc (c - 2*ε) (c + 2*ε) := ⟨by linarith, by linarith⟩
  set C : ℝ := J.leftHeight p c + π * chi p.q / 2 with hC
  have val : ∀ x ∉ b.changes, b.value x = C := by
    intro x hx
    rw [hb.2 x hx, hC, leftHeight_window p J hz ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩ hc]
  have R : ∀ z, InteractingSLE.PiecewiseConstantBoundaryData.rightLim b.value z = C := fun z =>
    InteractingSLE.Sec4.rightLim_eq_of_forall_notMem b.changes (lt_add_one z) fun u _ hu => val u hu
  have L : ∀ z, InteractingSLE.PiecewiseConstantBoundaryData.leftLim b.value z = C := fun z =>
    InteractingSLE.Sec4.leftLim_eq_of_forall_notMem b.changes (sub_one_lt z) fun u _ hu => val u hu
  have con : ∀ s r, 0 ≤ r → (eWord p J true c ε y).cum s r = (eWord p J true c ε y).cum s 0 := by
    intro s r hr0
    cases s
    · show (b.word p.q (-y) (pathAngle p true)).cum .left r = (b.word p.q (-y) (pathAngle p true)).cum .left 0
      rw [N5_2.left_cum_height hk hb.1 (-y) (pathAngle p true) hr0,
        N5_2.left_cum_height hk hb.1 (-y) (pathAngle p true) le_rfl, L, L]
    · show (b.word p.q (-y) (pathAngle p true)).cum .right r = (b.word p.q (-y) (pathAngle p true)).cum .right 0
      rw [N5_2.right_cum_height hk hb.1 (-y) (pathAngle p true) hr0,
        N5_2.right_cum_height hk hb.1 (-y) (pathAngle p true) le_rfl, R, R]
  refine ⟨hr.1, fun s r hr0 => ?_⟩
  rw [con s r hr0]
  have h := hr.2
  simp only [InteractingSLE.ForceWord.ThresholdCondition, not_or, not_le] at h
  cases s
  · refine h.1.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [abs_nonpos_iff]
    rfl
  · refine h.2.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [abs_nonpos_iff]
    rfl

/-! ### The facts of one cut, for all its edge lines at once -/

/-- What is used about the edge lines of a cut with field `X`. -/
def EdgeNice (p : PairParameters) (J : AnnularCut) (C : Set (Word × (Curve × HField))) (X : Fld J.window) : Prop :=
  ∀ (c ε : ℚ) (y : ℝ), EdgeOk p J true (c,ε,y) →
    (J.edgeLine p true c ε y X).Simple ∧
    (∀ u ∈ Icc (0:ℝ) 1, ∃ ζ ∈ closedBall (-((c:ℝ):ℂ)) ε, (J.edgeLine p true c ε y X).run u = pt (-Complex.I*ζ)) ∧
    ((eWord p J true c ε y).legal → ∃ a g, EdgeSample p J true c ε y C X a g ∧
      ∀ z ∈ (eWord p J true c ε y).marks, z ≠ 0 → realPt z ∉ a.path.trace)

lemma edgeNice_ae (p : PairParameters) (hp : p.good) (J : AnnularCut) (hJ : J.marked)
    {C : Set (Word × (Curve × HField))} (hC : MeasurableSet C)
    (hfull : ∀ u : Word, u.ready → ∀ᵐ z ∂paired p.q u, (u,z) ∈ C) :
    ∀ᵐ X ∂J.gaussian p, EdgeNice p J C X := by
  have hI := edgeFacts_marked p J hJ
  have w := J.edgeWords p hp true
  set T : Set (ℚ × ℚ × ℝ) := univ ×ˢ (univ ×ˢ insert J.force (range ((↑) : ℚ → ℝ))) with hT
  have hTc : T.Countable := countable_univ.prod (countable_univ.prod ((countable_range _).insert _))
  have one : ∀ i ∈ T, ∀ᵐ X ∂J.gaussian p, EdgeOk p J true i →
      (∀ u ∈ Icc (0:ℝ) 1, ∃ ζ ∈ closedBall (-((i.1:ℝ):ℂ)) i.2.1,
        (J.edgeLine p true i.1 i.2.1 i.2.2 X).run u = pt (-Complex.I*ζ)) ∧
      ((eWord p J true i.1 i.2.1 i.2.2).legal → ∃ a g, EdgeSample p J true i.1 i.2.1 i.2.2 C X a g ∧
        ∀ z ∈ (eWord p J true i.1 i.2.1 i.2.2).marks, z ≠ 0 → realPt z ∉ a.path.trace) := by
    rintro ⟨c,ε,y⟩ -
    by_cases hok : EdgeOk p J true (c,ε,y)
    swap
    · exact ae_of_all _ fun X h => absurd h hok
    have hok' : J.refOk p true (.inr (c,ε,y)) := hok
    have h2 : ∀ᵐ X ∂J.gaussian p, (eWord p J true c ε y).legal → ∃ a g, EdgeSample p J true c ε y C X a g ∧
        ∀ z ∈ (eWord p J true c ε y).marks, z ≠ 0 → realPt z ∉ a.path.trace := by
      by_cases hl : (eWord p J true c ε y).legal
      · filter_upwards [ae_edgeSample_marks p J hp hJ true c ε y hok' hl hC hfull] with X h _
        exact h
      · exact ae_of_all _ fun X h => absurd h hl
    filter_upwards [line_ae p J hI true w c ε y hok', h2] with X h1 h3 _
    refine ⟨fun u hu => ?_, h3⟩
    set R := J.rawLine p true c ε y X with hR
    have fin : ∀ v ∈ Icc (0:ℝ) 1, ∃ ζ ∈ closedBall (-((c:ℝ):ℂ)) ε, R.run v = pt ζ := fun v hv => by
      obtain ⟨ζ, hζ, e⟩ := h1.2.2 v hv
      exact ⟨ζ, hζ, e.symm⟩
    have Fc : ContinuousOn (fun v => pt (-Complex.I*value (R.run v))) (Icc (0:ℝ) 1) := by
      refine OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul ?_)
      refine (cont_value (closedBall (-((c:ℝ):ℂ)) ε)).comp (IGBlueprint.Root79Back.crun R) fun v hv => ?_
      obtain ⟨ζ, hζ, e⟩ := fin v hv
      exact ⟨ζ, hζ, e.symm⟩
    obtain ⟨κ, hκ⟩ := exists_clocked Fc
    have tr : (J.edgeLine p true c ε y X).trace = (fun v => pt (-Complex.I*value (R.run v))) '' Icc (0:ℝ) 1 :=
      hκ.trace
    have mt : (J.edgeLine p true c ε y X).run u ∈ (J.edgeLine p true c ε y X).trace := mem_image_of_mem _ hu
    rw [tr] at mt
    obtain ⟨v, hv, e⟩ := mt
    obtain ⟨ζ, hζ, eζ⟩ := fin v hv
    refine ⟨ζ, hζ, ?_⟩
    rw [← e]
    show pt (-Complex.I*value (R.run v)) = _
    rw [eζ]
    rfl
  filter_upwards [(ae_ball_iff hTc).2 one, lines_ae p J hI true w] with X h1 h2 c ε y hok
  have mem : ((c,ε,y) : ℚ × ℚ × ℝ) ∈ T := by
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    rcases hok.2.2.2.1 with h | ⟨x, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hx.symm⟩
  exact ⟨h2.1 (c,ε,y) hok, h1 _ mem hok⟩

/-! ### The join -/

theorem meetOn2_of_old (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hS : EdgeSmall p) (hH : EdgeHeights p) (hD : EdgeSides p) (hM : ContactOffMarks p) (hP : RootSide p)
    (hN : MeetOn2New p) : MeetOn2 p := by
  intro I good s hs K0 hKg
  have hk : flowing p.q := hp.1
  have hq0' : (0:ℝ) < p.q := hk.1
  obtain ⟨G, S, E, U, hU, hReady, hFull, hTest, hCode⟩ :=
    exists_chart_uniform hq0' (IGBlueprint.Lib.N4_1Final.n4_1 p.q hq0').1
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K0 J) := hKg.2.2.2.1
  filter_upwards [prob, fiber_given hKg, ae_given hKg grows.2.1, hH I good s hs K0 hKg, hD I good s hs K0 hKg,
    hN I good s hs K0 hKg, ae_given hKg (edgeNice_ae p hp I good.1 hU hFull), ae_given hKg (hS I good.1 good.2.1),
    ae_given hKg (hP I good.1 good.2.1)] with J hprob feq fgrow eH eD eN nI sI pI
  intro hm hs' hlaw hsep
  haveI := hprob
  have fib : ∀ᵐ h ∂K0 J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have houter : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  have onJ : ∀ (Q : Fld J.window → Prop), (∀ᵐ X ∂J.gaussian p, Q X) →
      ∀ᵐ h ∂K0 J, Q (restrictField J.window h) := by
    intro Q base
    rw [← hlaw.2] at base
    exact ae_of_ae_map hlaw.1 base
  filter_upwards [eH hm hs' hlaw hsep, eD hm hs' hlaw hsep, eN hm hs' hlaw hsep, nI, sI, pI,
    onJ _ (edgeNice_ae p hp J hm hU hFull), onJ _ (hS J hm hsep), onJ _ (hP J hm hsep), onJ _ (hM J hm hsep)]
    with h rH rD rN hnI eSI hpI hnJ hsJ hpJ hmJ
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hHt i hok s0 s q0 q h0 h1 h2 h3 h4 h5 himg e0 e1 hbase
    Kl hKl a t b ha hat htb hb himg0 eHK hsub
  by_cases hold : ∀ᶠ y : ℝ in 𝓝 (value (H.run s)).im, (Φc ((y:ℂ)*Complex.I)).re = 0
  swap
  · exact rN A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hHt i hok s0 s q0 q h0 h1 h2 h3 h4 h5 himg e0 e1 hbase
      Kl hKl a t b ha hat htb hb himg0 eHK hsub hold
  have hgr : IGBlueprint.Root79Tail.Grown I J A1 T Φ :=
    ⟨good.1, good.2.1, hm, hsep, houter, ⟨hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2.1⟩, hg.1, hg.2.1, hΦ⟩
  have mJ : 0 < J.modulus := hm.2.2.2.1
  set y0 : ℝ := (value (H.run s)).im with hy0
  have hHH := rH A1 T hA1 hg Φ hΦ l0 l1 Φc hc y0 hold
  obtain ⟨dJ, dI, dF, dS⟩ := rD A1 T hA1 hg Φ hΦ l0 l1 Φc hc y0 hold
  obtain ⟨⟨T₀, hT₀, hAH⟩, hHs, hHst, -, htr⟩ := hHt
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨h0.trans h1.le, h2.le⟩
  -- the contact point
  have hz0 : value (H.run s) = (y0:ℂ)*Complex.I := by
    obtain ⟨z, hz, e⟩ := hbase
    have e' : value (H.run s) = z := by rw [← e]; rfl
    refine Complex.ext ?_ ?_
    · rw [e', show z.re = 0 from hz]; simp
    · simp [hy0]
  have hKs : Kl.Simple := hKl.1
  have hKt : Kl.run t = H.run s := eHK.symm
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans hat, htb.trans hb⟩
  have hKb : Kl.run t ∈ J.base := hKt ▸ hbase
  -- the contact is not at the force mark of `J`
  have dF0 : ∀ n : ℤ, y0 ≠ J.force + fullTurn * n := by
    intro n e
    rcases eq_or_ne n 0 with rfl | hn
    · have est : Kl.run 0 = Kl.run t := by
        have k0 : Kl.run 0 = J.start true := hKl.2.1
        rw [k0, hKt]
        obtain ⟨z, hz, e'⟩ := hbase
        show pt ((J.startHeight true : ℂ)*Complex.I) = H.run s
        have : J.startHeight true = y0 := by
          show J.force = y0
          rw [e]; simp
        rw [this, ← hz0, ← e']
        rfl
      exact (htI.1.ne (hKs ⟨le_rfl, zero_le_one⟩ ⟨htI.1.le, htI.2.le⟩ est))
    · refine hmJ Kl hKl t htI hKb n hn ?_
      rw [hKt]
      exact e
  have pos : ∀ (z v w : ℝ), (∀ n : ℤ, z ≠ v + fullTurn * n) → (∀ n : ℤ, z ≠ w + fullTurn * n) →
      ∃ d > 0, ∀ u ∈ Icc (z - d) (z + d), ∀ n : ℤ, u ≠ v + fullTurn * n ∧ u ≠ w + fullTurn * n := by
    intro z v w hv hw
    obtain ⟨d1, d10, g1⟩ := lattice_gap z v hv
    obtain ⟨d2, d20, g2⟩ := lattice_gap z w hw
    refine ⟨min d1 d2 / 2, by have := lt_min d10 d20; linarith, fun u hu n => ?_⟩
    have hd := lt_min d10 d20
    have hu' : |z - u| < min d1 d2 := by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    constructor <;> intro e
    · exact absurd (g1 n) (not_le.2 (e ▸ hu'.trans_le (min_le_left _ _)))
    · exact absurd (g2 n) (not_le.2 (e ▸ hu'.trans_le (min_le_right _ _)))
  -- the small line of `J`
  obtain ⟨dj, dj0, gapJ⟩ := pos y0 J.driver J.force dJ dF0
  obtain ⟨c2, ε2, y2, a2, b2, ok2, small2, ha2, hat2, htb2, hb2, sub2⟩ :=
    hsJ Kl hKl (dj/4) (by linarith) t htI hKb
  set L2 := J.edgeLine p true c2 ε2 y2 (restrictField J.window h) with hL2
  set Li := lineOf p J (restrictField J.window h) true (.inr i) with hLi
  have hLis : Li.Simple := (hnJ i.1 i.2.1 i.2.2 hok).1
  obtain ⟨L2s, L2tr, L2smp⟩ := hnJ c2 ε2 y2 ok2
  obtain ⟨m2, m2c, m2m, m2t, m2e⟩ := sub_mono hKs L2s ha2.le (hat2.trans htb2) hb2.le sub2
  have it2 : t ∈ Icc a2 b2 := ⟨hat2.le, htb2.le⟩
  -- the contact height lies in the window of the small line
  have height : ∀ (ζ : ℂ) (c ε z : ℝ), ζ ∈ closedBall (-(c:ℂ)) ε → pt ((z:ℂ)*Complex.I) = pt (-Complex.I*ζ) →
      |z - c| ≤ ε := by
    intro ζ c ε z hζ e
    have e' : (z:ℂ)*Complex.I = -Complex.I*ζ := OnePoint.coe_injective e
    have eζ : ζ = -(z:ℂ) := by
      refine mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) ?_
      rw [← e']; ring
    rw [mem_closedBall, dist_eq_norm, eζ] at hζ
    have : -(z:ℂ) - -(c:ℂ) = ((c - z : ℝ) : ℂ) := by push_cast; ring
    rwa [this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hζ
  have window : ∀ (c ε d z0 : ℝ), |z0 - c| ≤ ε → ε < d/4 → Icc (c - 2*ε) (c + 2*ε) ⊆ Icc (z0 - d) (z0 + d) := by
    intro c ε d z0 h1 h2 u hu
    have := abs_le.1 h1
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have c2y : |y0 - c2| ≤ (ε2:ℝ) := by
    obtain ⟨ζ, hζ, e⟩ := L2tr (m2 t) (m2t it2)
    refine height ζ c2 ε2 y0 hζ ?_
    rw [← e, ← hz0]
    change _ = L2.run (m2 t)
    rw [m2e t it2, hKt]
    obtain ⟨z, -, ez⟩ := hbase
    rw [← ez]; rfl
  have off2 : ∀ z ∈ Icc ((c2:ℝ) - 2*ε2) ((c2:ℝ) + 2*ε2), ∀ n : ℤ,
      z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n :=
    fun z hz => gapJ z (window c2 ε2 dj y0 c2y small2 hz)
  have legal2 := legal_of_off p J hq0' (c := c2) (ε := ε2) (y := y2) (by exact_mod_cast ok2.1) off2 ok2.2.2.2.2
  obtain ⟨a2s, g2s, sa, hma⟩ := L2smp legal2
  have sideJ : 0 < (y2 - y0) * (J.force - y0) := by
    have := hpJ Kl hKl c2 ε2 y2 ok2 off2 a2 t b2 ha2 hat2 htb2 hb2 sub2 hKb
    rwa [hKt, ← hy0] at this
  -- the line 2 of `I` as a time change of the rest
  set f : ℝ → Sph := fun v => pt (Φc (value (H.run v))) with hf
  have closedH : H.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip J.modulus :=
    htr.trans (strip_base_closed J mJ)
  have zc : ContinuousOn (fun v => value (H.run v)) (Icc (0:ℝ) 1) :=
    (cont_value _).comp (IGBlueprint.Root79Back.crun H) fun x hx => closedH (mem_image_of_mem H.run hx)
  have zi : InjOn (fun v => value (H.run v)) (Icc (0:ℝ) 1) := by
    intro u hu v hv e
    obtain ⟨u', -, eu⟩ := closedH (mem_image_of_mem H.run hu)
    obtain ⟨v', -, ev⟩ := closedH (mem_image_of_mem H.run hv)
    refine hHs hu hv ?_
    have : u' = v' := by
      have e' := e
      simp only [← eu, ← ev] at e'
      exact e'
    rw [← eu, ← ev, this]
  have zm : ∀ x ∈ Icc (0:ℝ) 1, (value (H.run x)).re ∈ Ico 0 J.modulus := by
    intro x hx
    rcases htr (mem_image_of_mem H.run hx) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;>
      (have wv : value (H.run x) = v := by rw [← e]; rfl) <;> rw [wv]
    · exact Ioo_subset_Ico_self hv
    · rw [show v.re = 0 from hv]; exact ⟨le_rfl, mJ⟩
  have Fc : ContinuousOn f (Icc (0:ℝ) 1) := by
    refine OnePoint.continuous_coe.comp_continuousOn (hc.cont.comp zc fun x hx => ?_)
    exact ⟨(zm x hx).1, (zm x hx).2.le⟩
  obtain ⟨φ, hφ⟩ := exists_clocked Fc
  have φs : StrictMonoOn φ (Icc 0 1) := by
    refine hφ.strict fun u v hu huv hv => ?_
    have su : Icc u v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu hv
    obtain ⟨w, hw, hne⟩ := IGBlueprint.Root79Back.not_const hgr hc huv (zc.mono su) (zi.mono su)
      (fun x hx => zm x (su hx))
    exact ⟨w, hw, fun e => hne (OnePoint.coe_injective e)⟩
  set α : ℝ → ℝ := fun v => T₀ + (1 - T₀) * v with hα
  have hT1 : 0 < 1 - T₀ := by linarith [hT₀.2]
  have αI : ∀ v ∈ Icc (0:ℝ) 1, α v ∈ Icc (0:ℝ) 1 := by
    intro v hv
    have m1 := mul_le_mul_of_nonneg_left hv.2 hT1.le
    have m2 := mul_nonneg hT1.le hv.1
    exact ⟨by simp only [hα]; linarith [hT₀.1], by simp only [hα]; linarith⟩
  have αs : StrictMono α := fun u v huv => by
    have := mul_lt_mul_of_pos_left huv hT1
    simp only [hα]; linarith
  have hAs : A.Simple := hA.1
  have Gc : ContinuousOn (fun v => A.run (α v)) (Icc (0:ℝ) 1) :=
    (IGBlueprint.Root79Back.crun A).comp (by fun_prop : Continuous α).continuousOn αI
  obtain ⟨ψ, hψ⟩ := exists_clocked Gc
  have ψs : StrictMonoOn ψ (Icc 0 1) := by
    refine hψ.strict fun u v hu huv hv => ⟨v, ⟨huv.le, le_rfl⟩, fun e => ?_⟩
    have iu : u ∈ Icc (0:ℝ) 1 := ⟨hu, huv.le.trans hv⟩
    have iv : v ∈ Icc (0:ℝ) 1 := ⟨hu.trans huv.le, hv⟩
    exact huv.ne' (αs.injective (hAs (αI v iv) (αI u iu) e))
  have eAH : Curve.ofFun (fun v => A.run (α v)) = Curve.ofFun f := hAH
  have AH : ∀ v ∈ Icc (0:ℝ) 1, ∃ w ∈ Icc (0:ℝ) 1, f v = A.run (α w) := by
    intro v hv
    have m : f v ∈ (Curve.ofFun f).trace := by rw [hφ.trace]; exact mem_image_of_mem f hv
    rw [← eAH, hψ.trace] at m
    obtain ⟨w, hw, e⟩ := m
    exact ⟨w, hw, e.symm⟩
  have fi : InjOn f (Icc (0:ℝ) 1) := by
    intro u hu v hv e
    refine φs.injOn hu hv ?_
    have key : InjOn (Curve.ofFun f).run (Icc (0:ℝ) 1) := by
      rw [← eAH]
      intro x hx y hy exy
      obtain ⟨x', hx', rfl⟩ := hψ.surj hx
      obtain ⟨y', hy', rfl⟩ := hψ.surj hy
      rw [hψ.run x' hx', hψ.run y' hy'] at exy
      rw [αs.injective (hAs (αI x' hx') (αI y' hy') exy)]
    exact key (hφ.maps hu) (hφ.maps hv) (by rw [hφ.run u hu, hφ.run v hv, e])
  obtain ⟨κ, κc, κi, κI, κe⟩ := arc_through hAs (f := f) Fc fi (fun v hv => by
    obtain ⟨w, hw, e⟩ := AH v hv
    exact ⟨α w, αI w hw, e.symm⟩)
  have κ1 : κ 1 = 1 := by
    have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine hAs (κI i1) i1 ?_
    rw [κe 1 i1]
    have e1 : (Curve.ofFun f).run 1 = f 1 := hφ.finish
    have e2 : (Curve.ofFun (fun v => A.run (α v))).run 1 = A.run (α 1) := hψ.finish
    rw [← e1, ← eAH, e2]
    congr 1
    simp [hα]
  have κs : StrictMonoOn κ (Icc 0 1) := by
    refine κc.strictMonoOn_of_injOn_Icc zero_le_one ?_ κi
    rw [κ1]
    exact (κI ⟨le_rfl, zero_le_one⟩).2
  -- the small line of `I`
  set t' : ℝ := κ s with ht'
  set y0' : ℝ := (Φc ((y0:ℂ)*Complex.I)).im with hy0'
  have eAt : A.run t' = pt (Φc (value (H.run s))) := κe s hsI
  have hAb : A.run t' ∈ I.base := by
    refine ⟨Φc ((y0:ℂ)*Complex.I), hold.self_of_nhds, ?_⟩
    rw [eAt, hz0]
  have ht'I : t' ∈ Ioo (0:ℝ) 1 := by
    have l1 : κ s0 < κ s := κs ⟨h0, (h1.trans h2).le⟩ hsI h1
    have l2 : κ s < κ 1 := κs hsI ⟨zero_le_one, le_rfl⟩ h2
    exact ⟨(κI ⟨h0, (h1.trans h2).le⟩).1.trans_lt l1, κ1 ▸ l2⟩
  have dF' : ∀ n : ℤ, y0' ≠ I.force + fullTurn * n := fun n e => dF0 n (dF n e)
  obtain ⟨di, di0, gapI⟩ := pos y0' I.driver I.force dI dF'
  obtain ⟨c3, ε3, y3, a3, b3, ok3, small3, ha3, hat3, htb3, hb3, sub3⟩ :=
    eSI A hA (di/4) (by linarith) t' ht'I hAb
  set L3 := I.edgeLine p true c3 ε3 y3 h with hL3
  obtain ⟨L3s, L3tr, L3smp⟩ := hnI c3 ε3 y3 ok3
  have vAt : value (A.run t') = Φc ((y0:ℂ)*Complex.I) := by rw [eAt, hz0]; rfl
  have c3y : |y0' - c3| ≤ (ε3:ℝ) := by
    obtain ⟨m3, m3c, m3m, m3t, m3e⟩ := sub_mono hAs L3s ha3.le (hat3.trans htb3) hb3.le sub3
    have it3 : t' ∈ Icc a3 b3 := ⟨hat3.le, htb3.le⟩
    obtain ⟨ζ, hζ, e⟩ := L3tr (m3 t') (m3t it3)
    refine height ζ c3 ε3 y0' hζ ?_
    rw [← e]
    change _ = L3.run (m3 t')
    rw [m3e t' it3, eAt, hz0]
    congr 1
    have r0 : (Φc ((y0:ℂ)*Complex.I)).re = 0 := hold.self_of_nhds
    exact Complex.ext (by simp [r0]) (by simp [hy0'])
  have off3 : ∀ z ∈ Icc ((c3:ℝ) - 2*ε3) ((c3:ℝ) + 2*ε3), ∀ n : ℤ,
      z ≠ I.driver + fullTurn * n ∧ z ≠ I.force + fullTurn * n :=
    fun z hz => gapI z (window c3 ε3 di y0' c3y small3 hz)
  have legal3 := legal_of_off p I hq0' (c := c3) (ε := ε3) (y := y3) (by exact_mod_cast ok3.1) off3 ok3.2.2.2.2
  obtain ⟨a3s, g3s, sb, hmb⟩ := L3smp legal3
  have sideI : 0 < (y3 - y0') * (I.force - y0') := by
    have := hpI A hA c3 ε3 y3 ok3 off3 a3 t' b3 ha3 hat3 htb3 hb3 sub3 hAb
    rwa [vAt, ← hy0'] at this
  have side : 0 < (y2 - y0) * (y3 - y0') := by
    have hne : y0 ≠ J.force := fun e => dF0 0 (by simpa using e)
    have m : 0 < (J.force - y0) * (I.force - y0') := by
      have := dS hne
      nlinarith [this]
    have := mul_pos sideJ sideI
    have e : (y2 - y0) * (J.force - y0) * ((y3 - y0') * (I.force - y0')) =
        ((y2 - y0) * (y3 - y0')) * ((J.force - y0) * (I.force - y0')) := by ring
    rw [e] at this
    exact pos_of_mul_pos_left this m.le
  -- the rest has run along the small line of `J` before the contact
  obtain ⟨m0, m0c, m0m, m0t, m0e, m00, m0t'⟩ := arc_mono hHs (f := Kl.run) htI.1
    ((IGBlueprint.Root79Back.crun Kl).mono (Icc_subset_Icc le_rfl htI.2.le))
    (hKs.mono (Icc_subset_Icc le_rfl htI.2.le))
    (fun x hx => image_mono (Icc_subset_Icc le_rfl h2.le) (himg0.symm ▸ mem_image_of_mem Kl.run hx))
    (α := 0) (β := s) ⟨le_rfl, zero_le_one⟩ hsI hsI.1 (by
      have k0 : Kl.run 0 = J.start true := hKl.2.1
      have k1 : H.run 0 = J.start true := hHst
      rw [k0, k1]) hKt
  have ia2 : a2 ∈ Icc 0 t := ⟨ha2.le, hat2.le⟩
  have it : t ∈ Icc 0 t := ⟨htI.1.le, le_rfl⟩
  set s2 : ℝ := m0 a2 with hs2
  have s20 : 0 ≤ s2 := (m0t ia2).1
  have s2s : s2 < s := by
    have := m0m ia2 it hat2
    rwa [m0t'] at this
  have ja2 : a2 ∈ Icc a2 b2 := ⟨le_rfl, (hat2.trans htb2).le⟩
  have jb2 : b2 ∈ Icc a2 b2 := ⟨(hat2.trans htb2).le, le_rfl⟩
  have q20 : 0 ≤ m2 a2 := (m2t ja2).1
  have q2q : m2 a2 < m2 t := m2m ja2 it2 hat2
  have q2b : m2 t < m2 b2 := m2m it2 jb2 htb2
  have q21 : m2 t < 1 := q2b.trans_le (m2t jb2).2
  have img2 : H.run '' Icc s2 s = L2.run '' Icc (m2 a2) (m2 t) := by
    have i1 := arc_image (g := H.run) m0c m0m m0e ia2.1 hat2.le le_rfl
    rw [m0t', ← hs2] at i1
    rw [← i1]
    exact arc_image (g := L2.run) m2c m2m m2e le_rfl hat2.le htb2.le
  have st2 : H.run s2 = L2.run (m2 a2) := by rw [hs2, m0e a2 ia2, m2e a2 ja2]
  have fin2 : H.run s = L2.run (m2 t) := by rw [m2e t it2, hKt]
  have old := old_core p hp I J good.1 hm houter (Φ := Φ) (Φc := Φc) hΦ.2.1 hΦ.2.2.1 hc h
    (c := c2) (ε := ε2) (y := y2) (c' := c3) (ε' := ε3) (y' := y3) (by exact_mod_cast ok2.1) ok2.2.1
    (by exact_mod_cast ok3.1) ok3.2.1 ok2.2.2.1 ok3.2.2.1 ok2.2.2.2.2 ok3.2.2.2.2 (C := U) (G := G) (S := S)
    (E := E) hReady hTest hCode sa hma sb hmb hAs hHs htr κc κs κI κ1 κe (s0 := s2) (s := s) (q0 := m2 a2)
    (q := m2 t) s20 s2s h2 q20 q2q q21 img2 st2 fin2 hbase hold hHH (a_ := a3) (b_ := b3) ha3.le hat3 htb3 hb3
    sub3 (by rw [← hy0, hz0]; exact side)
  obtain ⟨u, hu, v, hv, hnew⟩ := old
  -- back to the line `i`
  set v1 : ℝ := min v (m2 b2) with hv1
  have v1q : m2 t < v1 := lt_min hv.1 q2b
  obtain ⟨u1, hu1, img3, end3⟩ := arc_initial hHs L2s hsI.1 hu.1 hu.2 (m2t it2).1 hv.1 hv.2 hnew fin2 v1q
    (min_le_left _ _)
  obtain ⟨t1, ht1, et1⟩ : v1 ∈ m2 '' Icc t b2 :=
    intermediate_value_Icc htb2.le (m2c.mono (Icc_subset_Icc hat2.le le_rfl)) ⟨v1q.le, min_le_right _ _⟩
  have tt1 : t < t1 := ht1.1.lt_of_ne fun e => v1q.ne (by rw [← et1, e])
  have img4 : H.run '' Icc s u1 = Kl.run '' Icc t t1 := by
    rw [img3, ← et1]
    exact (arc_image (g := L2.run) m2c m2m m2e hat2.le ht1.1 ht1.2).symm
  obtain ⟨m, mc, mm, mt, me⟩ := sub_mono hKs hLis ha.le (hat.trans htb) hb.le hsub
  have itab : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have mtq : m t = q := hLis (mt itab) ⟨h3.trans h4.le, h5.le⟩ (by rw [me t itab, hKt]; exact e1)
  set t2 : ℝ := min t1 b with ht2
  have tt2 : t < t2 := lt_min tt1 htb
  have t21 : t1 ≤ 1 := ht1.2.trans hb2.le
  obtain ⟨u2, hu2, img5, -⟩ := arc_initial hHs hKs hsI.1 hu1.1 (hu1.2.trans hu.2) htI.1.le tt1 t21 img4
    (by rw [hKt]) tt2 (min_le_left _ _)
  have it2' : t2 ∈ Icc a b := ⟨(hat.trans tt2).le, min_le_right _ _⟩
  have img6 := arc_image (g := Li.run) mc mm me hat.le tt2.le (min_le_right t1 b)
  rw [mtq] at img6
  have qv : q < m t2 := mtq ▸ mm itab it2' tt2
  exact ⟨u2, ⟨hu2.1, hu2.2.trans (hu1.2.trans hu.2)⟩, m t2, ⟨qv, (mt it2').2⟩, img5.trans img6⟩


end IGBlueprint.Root79Line2
