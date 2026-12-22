import IGBlueprint.Lib.N29_8NameUnique
import IGBlueprint.Lib.N29_5Uniformize

/-! Node 29.8, names: the event that the ground copy has a lens of a given name is null
measurable. A component of the open gap is a countable chain of balls missing the two walls,
so the whole event is a countable condition on the rational values of a lift of the logarithm
of the curve. A lens on each component comes from node 29.5. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib.N29_5

/-! ### Components as chains of balls -/

def ratBall (b : ℕ × ℕ) : Set ℂ :=
  ball (TopologicalSpace.denseSeq ℂ b.1) (1/((b.2 : ℝ)+1))

def ballStep (G : ℕ × ℕ → Prop) (b c : ℕ × ℕ) : Prop := G c ∧ (ratBall b ∩ ratBall c).Nonempty

def ballChain (G : ℕ × ℕ → Prop) (z w : ℂ) : Prop :=
  ∃ b c, G b ∧ z ∈ ratBall b ∧ Relation.ReflTransGen (ballStep G) b c ∧ w ∈ ratBall c

lemma ratBall_radius (b : ℕ × ℕ) : (0 : ℝ) < 1/((b.2 : ℝ)+1) := by positivity

lemma exists_ratBall {O : Set ℂ} (hO : IsOpen O) {u : ℂ} (hu : u ∈ O) :
    ∃ b, u ∈ ratBall b ∧ ratBall b ⊆ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO u hu
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt u
    (show (0 : ℝ) < 1/((n : ℝ)+1) by positivity)
  refine ⟨(k, n), hk, fun w hw => hεO ?_⟩
  rw [ratBall, mem_ball] at hw
  rw [mem_ball]
  have h1 := dist_triangle w (TopologicalSpace.denseSeq ℂ k) u
  rw [dist_comm (TopologicalSpace.denseSeq ℂ k) u] at h1
  linarith

lemma ballChain_iff {O : Set ℂ} (hO : IsOpen O) {G : ℕ × ℕ → Prop}
    (hG : ∀ b, G b ↔ ratBall b ⊆ O) (z w : ℂ) :
    w ∈ connectedComponentIn O z ↔ ballChain G z w := by
  constructor
  · intro hw
    have hz : z ∈ O := by
      by_contra hz
      rw [connectedComponentIn_eq_empty hz] at hw
      exact hw
    set R : Set ℂ := {u | ballChain G z u} with hR
    have hRo : IsOpen R := by
      rw [isOpen_iff_mem_nhds]
      rintro u ⟨b, c, h1, h2, h3, h4⟩
      exact mem_of_superset (isOpen_ball.mem_nhds h4) fun v hv => ⟨b, c, h1, h2, h3, hv⟩
    have hzR : z ∈ R := by
      obtain ⟨b, hb1, hb2⟩ := exists_ratBall hO hz
      exact ⟨b, b, (hG b).2 hb2, hb1, Relation.ReflTransGen.refl, hb1⟩
    have hsub : connectedComponentIn O z ⊆ R := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hRo
        ⟨z, mem_connectedComponentIn hz, hzR⟩ ?_
      rintro u ⟨hu1, hu2⟩
      obtain ⟨b', hb1, hb2⟩ := exists_ratBall hO (connectedComponentIn_subset _ _ hu2)
      obtain ⟨s, hs1, b, c, h1, h2, h3, h4⟩ :=
        mem_closure_iff.1 hu1 (ratBall b') isOpen_ball hb1
      exact ⟨b, b', h1, h2, h3.tail ⟨(hG b').2 hb2, ⟨s, h4, hs1⟩⟩, hb1⟩
    exact hsub hw
  · rintro ⟨b, c, h1, h2, h3, h4⟩
    have key : G c ∧ ratBall c ⊆ connectedComponentIn O z := by
      clear h4
      induction h3 with
      | refl =>
        exact ⟨h1, (convex_ball _ _).isPreconnected.subset_connectedComponentIn h2 ((hG b).1 h1)⟩
      | @tail d e _ hde ih =>
        obtain ⟨he, s, hsd, hse⟩ := hde
        refine ⟨he, ?_⟩
        have h := (convex_ball _ _).isPreconnected.subset_connectedComponentIn
          (F := O) hse ((hG e).1 he)
        rwa [← connectedComponentIn_eq (ih.2 hsd)] at h
    exact key.2 h4

def reach {α : Type} (r : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | n+1, a, b => ∃ c, reach r n a c ∧ r c b

lemma reflTransGen_iff_reach {α : Type} {r : α → α → Prop} {a b : α} :
    Relation.ReflTransGen r a b ↔ ∃ n, reach r n a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, _, hn, h⟩
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero => exact (show a = b from hn) ▸ Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨c, hc, h⟩ := hn
      exact (ih hc).tail h

lemma measurable_ballChain {Ω : Type} [MeasurableSpace Ω] {G : Ω → ℕ × ℕ → Prop}
    (hG : ∀ b, Measurable fun x => G x b) (z w : ℂ) : Measurable fun x => ballChain (G x) z w := by
  have hr : ∀ (n : ℕ) (a b : ℕ × ℕ), Measurable fun x => reach (ballStep (G x)) n a b := by
    intro n
    induction n with
    | zero => exact fun a b => measurable_const
    | succ n ih =>
      intro a b
      exact Measurable.exists fun c => (ih a c).and ((hG b).and measurable_const)
  have hT : ∀ a b, Measurable fun x => Relation.ReflTransGen (ballStep (G x)) a b := by
    intro a b
    simp only [reflTransGen_iff_reach]
    exact Measurable.exists fun n => hr n a b
  unfold ballChain
  exact Measurable.exists fun b => Measurable.exists fun c =>
    (hG b).and (measurable_const.and ((hT b c).and measurable_const))

/-! ### Countable tests on the rational values of a curve -/

def ratMiss (u : ℚ → ℂ) (b : ℕ × ℕ) : Prop :=
  ∀ q : ℚ, 1/((b.2 : ℝ)+1) ≤ dist (u q) (TopologicalSpace.denseSeq ℂ b.1)

def ratFar (u : ℚ → ℂ) (F : Set ℂ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, |(q : ℝ)| < n → 1/((m : ℝ)+1) ≤ infDist (u q) F

def upRay (N : ℕ) : Set ℂ := {z | z.re = 0 ∧ (N : ℝ) ≤ z.im}

def downRay (N : ℕ) : Set ℂ := {z | z.re = 0 ∧ z.im ≤ -(N : ℝ)}

def ratAbove (u : ℚ → ℂ) (z : ℂ) : Prop :=
  ∃ N : ℕ, ratFar u (upRay N) ∧ ballChain (ratMiss u) z ((N : ℂ) * Complex.I)

def ratBelow (u : ℚ → ℂ) (z : ℂ) : Prop :=
  ∃ N : ℕ, ratFar u (downRay N) ∧ ballChain (ratMiss u) z (-(N : ℂ) * Complex.I)

def ratUp (u : ℚ → ℂ) : ℚ → ℂ := fun q => deck 1 (u q)

def ratGap (u : ℚ → ℂ) (z : ℂ) : Prop := ratAbove u z ∧ ratBelow (ratUp u) z

def ratGood (u : ℚ → ℂ) (b : ℕ × ℕ) : Prop :=
  ratMiss u b ∧ ratMiss (ratUp u) b ∧ ratGap u (TopologicalSpace.denseSeq ℂ b.1)

def logPre (j : ℕ) (m : ℤ) : ℂ := Complex.log (planeList j) + m * (2 * π * Complex.I)

def ratNamed (u : ℚ → ℂ) (i : ℕ) : Prop :=
  planeList i ≠ 0 ∧ ∃ k : ℤ, ratGap u (logPre i k) ∧
    ∀ j < i, planeList j ≠ 0 → ∀ m : ℤ, ratGap u (logPre j m) →
      ¬ ballChain (ratGood u) (logPre i k) (logPre j m)

section Measurability

variable {Ω : Type} [MeasurableSpace Ω] {u : Ω → ℚ → ℂ}

lemma measurable_ratMiss (hu : ∀ q, Measurable fun x => u x q) (b : ℕ × ℕ) :
    Measurable fun x => ratMiss (u x) b :=
  Measurable.forall fun q => measurableSet_setOf.1
    (measurableSet_le measurable_const ((hu q).dist measurable_const))

lemma measurable_ratFar (hu : ∀ q, Measurable fun x => u x q) (F : Set ℂ) :
    Measurable fun x => ratFar (u x) F :=
  Measurable.forall fun _ => Measurable.exists fun _ => Measurable.forall fun q =>
    measurable_const.imp (measurableSet_setOf.1
      (measurableSet_le measurable_const ((continuous_infDist_pt F).measurable.comp (hu q))))

lemma measurable_ratAbove (hu : ∀ q, Measurable fun x => u x q) (z : ℂ) :
    Measurable fun x => ratAbove (u x) z :=
  Measurable.exists fun _ => (measurable_ratFar hu _).and
    (measurable_ballChain (measurable_ratMiss hu) _ _)

lemma measurable_ratBelow (hu : ∀ q, Measurable fun x => u x q) (z : ℂ) :
    Measurable fun x => ratBelow (u x) z :=
  Measurable.exists fun _ => (measurable_ratFar hu _).and
    (measurable_ballChain (measurable_ratMiss hu) _ _)

lemma measurable_ratUp (hu : ∀ q, Measurable fun x => u x q) (q : ℚ) :
    Measurable fun x => ratUp (u x) q := by
  unfold ratUp deck
  exact (hu q).add_const _

lemma measurable_ratGap (hu : ∀ q, Measurable fun x => u x q) (z : ℂ) :
    Measurable fun x => ratGap (u x) z :=
  (measurable_ratAbove hu z).and (measurable_ratBelow (measurable_ratUp hu) z)

lemma measurable_ratNamed (hu : ∀ q, Measurable fun x => u x q) (i : ℕ) :
    Measurable fun x => ratNamed (u x) i := by
  have hg : ∀ b, Measurable fun x => ratGood (u x) b := fun b =>
    (measurable_ratMiss hu b).and ((measurable_ratMiss (measurable_ratUp hu) b).and
      (measurable_ratGap hu _))
  refine measurable_const.and (Measurable.exists fun k => (measurable_ratGap hu _).and ?_)
  exact Measurable.forall fun j => measurable_const.imp (measurable_const.imp
    (Measurable.forall fun m => (measurable_ratGap hu _).imp (measurable_ballChain hg _ _).not))

end Measurability

/-! ### The tests read the gap of a continuous curve -/

lemma ratMiss_iff {w : ℝ → ℂ} (hw : Continuous w) {u : ℚ → ℂ} (hu : ∀ q : ℚ, u q = w q)
    (b : ℕ × ℕ) : ratMiss u b ↔ ratBall b ⊆ (range w)ᶜ := by
  constructor
  · rintro h z hz ⟨t, rfl⟩
    have h1 : ∀ t : ℝ, 1/((b.2 : ℝ)+1) ≤ dist (w t) (TopologicalSpace.denseSeq ℂ b.1) := by
      intro t
      refine Rat.denseRange_cast.induction_on (p := fun t : ℝ =>
        1/((b.2 : ℝ)+1) ≤ dist (w t) (TopologicalSpace.denseSeq ℂ b.1)) t
        (isClosed_le continuous_const (hw.dist continuous_const)) fun q => ?_
      rw [← hu q]
      exact h q
    exact absurd (mem_ball.1 hz) (not_lt.2 (h1 t))
  · intro h q
    rw [hu q]
    by_contra hc
    exact h (mem_ball.2 (not_le.1 hc)) (mem_range_self _)

lemma ratFar_iff {w : ℝ → ℂ} (hw : Continuous w) {u : ℚ → ℂ} (hu : ∀ q : ℚ, u q = w q)
    {F : Set ℂ} (hF : IsClosed F) (hne : F.Nonempty) : ratFar u F ↔ Disjoint (range w) F := by
  constructor
  · intro h
    rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ ht
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    obtain ⟨m, hm⟩ := h n
    have h0 : infDist (w t) F = 0 := infDist_zero_of_mem ht
    have ho : IsOpen {s : ℝ | |s| < n ∧ infDist (w s) F < 1/((m : ℝ)+1)} :=
      (isOpen_lt continuous_abs continuous_const).inter
        (isOpen_lt ((continuous_infDist_pt F).comp hw) continuous_const)
    have hmem : t ∈ {s : ℝ | |s| < n ∧ infDist (w s) F < 1/((m : ℝ)+1)} :=
      ⟨hn, by rw [h0]; positivity⟩
    obtain ⟨q, hq1, hq2⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨t, hmem⟩
    have := hm q hq1
    rw [hu q] at this
    exact absurd hq2 (not_lt.2 this)
  · intro h n
    have hpos : ∀ s : ℝ, 0 < infDist (w s) F := fun s =>
      (hF.notMem_iff_infDist_pos hne).1 (disjoint_left.1 h (mem_range_self s))
    obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := n)).exists_isMinOn
      (nonempty_Icc.2 (by have := n.cast_nonneg (α := ℝ); linarith))
      ((continuous_infDist_pt F).comp hw).continuousOn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hpos s)
    refine ⟨m, fun q hq => ?_⟩
    rw [hu q]
    have hq' := abs_lt.1 hq
    exact hm.le.trans (isMinOn_iff.1 hs _ ⟨hq'.1.le, hq'.2.le⟩)

lemma isClosed_upRay (N : ℕ) : IsClosed (upRay N) :=
  (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)

lemma isClosed_downRay (N : ℕ) : IsClosed (downRay N) :=
  (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le Complex.continuous_im continuous_const)

lemma convex_upRay (N : ℕ) : Convex ℝ (upRay N) :=
  (convex_hyperplane Complex.reLm.isLinear 0).inter (convex_halfSpace_im_ge N)

lemma convex_downRay (N : ℕ) : Convex ℝ (downRay N) :=
  (convex_hyperplane Complex.reLm.isLinear 0).inter (convex_halfSpace_im_le (-(N : ℝ)))

/-- Membership in a side of a curve, through one ray of the imaginary axis. -/
private lemma side_iff {O F : Set ℂ} {e : ℝ → ℂ} {l : Filter ℝ} {z z0 : ℂ}
    (hF : IsPreconnected F) (hz0 : z0 ∈ F)
    (hev : ∀ᶠ y in l, e y ∈ F)
    (hex : (∀ᶠ y in l, z ∈ connectedComponentIn O (e y)) → F ⊆ O → z0 ∈ connectedComponentIn O z →
      True) :
    F ⊆ O → z0 ∈ connectedComponentIn O z → ∀ᶠ y in l, z ∈ connectedComponentIn O (e y) := by
  intro hFO h
  have hz : z ∈ O := by
    by_contra hz
    rw [connectedComponentIn_eq_empty hz] at h
    exact h
  have h1 : F ⊆ connectedComponentIn O z := by
    rw [connectedComponentIn_eq h]
    exact hF.subset_connectedComponentIn hz0 hFO
  filter_upwards [hev] with y hy
  rw [← connectedComponentIn_eq (h1 hy)]
  exact mem_connectedComponentIn hz

lemma ratAbove_iff {a : Passage} (ha : Continuous a.pos) (hc : IsClosed (range a.pos))
    {u : ℚ → ℂ} (hu : ∀ q : ℚ, u q = a.pos q) (z : ℂ) : ratAbove u z ↔ z ∈ a.above := by
  have hO : IsOpen (range a.pos)ᶜ := hc.isOpen_compl
  have hchain := fun w => ballChain_iff hO (G := ratMiss u) (ratMiss_iff ha hu) z w
  have hdis : ∀ N, ratFar u (upRay N) ↔ upRay N ⊆ (range a.pos)ᶜ := fun N => by
    rw [ratFar_iff ha hu (isClosed_upRay N) ⟨(N : ℂ) * Complex.I, by simp [upRay]⟩]
    exact disjoint_comm.trans subset_compl_iff_disjoint_right.symm
  constructor
  · rintro ⟨N, h1, h2⟩
    show ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I)
    refine side_iff (e := fun y : ℝ => (y : ℂ) * Complex.I) (convex_upRay N).isPreconnected
      (z0 := (N : ℂ) * Complex.I) (by simp [upRay]) ?_ (fun _ _ _ => trivial)
      ((hdis N).1 h1) ((hchain _).2 h2)
    filter_upwards [eventually_ge_atTop (N : ℝ)] with y hy
    exact ⟨by simp, by simpa using hy⟩
  · intro h
    have h' : ∀ᶠ y : ℝ in atTop,
        z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I) := h
    obtain ⟨Y, hY⟩ := eventually_atTop.1 h'
    obtain ⟨N, hN⟩ := exists_nat_ge Y
    have hmem : ∀ y : ℝ, Y ≤ y → (y : ℂ) * Complex.I ∈ (range a.pos)ᶜ := by
      intro y hy
      by_contra hn
      have := hY y hy
      rw [connectedComponentIn_eq_empty hn] at this
      exact this
    refine ⟨N, (hdis N).2 ?_, (hchain _).1 ?_⟩
    · rintro x ⟨hx1, hx2⟩
      have e : x = (x.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hx1]
      rw [e]
      exact hmem _ (hN.trans hx2)
    · have hNm := hmem _ hN
      have h1 := hY _ hN
      rw [show (((N : ℝ)) : ℂ) = (N : ℂ) by norm_cast] at hNm h1
      rw [← connectedComponentIn_eq h1]
      exact mem_connectedComponentIn hNm

lemma ratBelow_iff {a : Passage} (ha : Continuous a.pos) (hc : IsClosed (range a.pos))
    {u : ℚ → ℂ} (hu : ∀ q : ℚ, u q = a.pos q) (z : ℂ) : ratBelow u z ↔ z ∈ a.below := by
  have hO : IsOpen (range a.pos)ᶜ := hc.isOpen_compl
  have hchain := fun w => ballChain_iff hO (G := ratMiss u) (ratMiss_iff ha hu) z w
  have hdis : ∀ N, ratFar u (downRay N) ↔ downRay N ⊆ (range a.pos)ᶜ := fun N => by
    rw [ratFar_iff ha hu (isClosed_downRay N) ⟨-(N : ℂ) * Complex.I, by simp [downRay]⟩]
    exact disjoint_comm.trans subset_compl_iff_disjoint_right.symm
  constructor
  · rintro ⟨N, h1, h2⟩
    show ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I)
    refine side_iff (e := fun y : ℝ => (y : ℂ) * Complex.I) (convex_downRay N).isPreconnected
      (z0 := -(N : ℂ) * Complex.I) (by simp [downRay]) ?_ (fun _ _ _ => trivial)
      ((hdis N).1 h1) ((hchain _).2 h2)
    filter_upwards [eventually_le_atBot (-(N : ℝ))] with y hy
    exact ⟨by simp, by simpa using hy⟩
  · intro h
    have h' : ∀ᶠ y : ℝ in atBot,
        z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I) := h
    obtain ⟨Y, hY⟩ := eventually_atBot.1 h'
    obtain ⟨N, hN⟩ := exists_nat_ge (-Y)
    have hN' : -(N : ℝ) ≤ Y := by linarith
    have hmem : ∀ y : ℝ, y ≤ Y → (y : ℂ) * Complex.I ∈ (range a.pos)ᶜ := by
      intro y hy
      by_contra hn
      have := hY y hy
      rw [connectedComponentIn_eq_empty hn] at this
      exact this
    refine ⟨N, (hdis N).2 ?_, (hchain _).1 ?_⟩
    · rintro x ⟨hx1, hx2⟩
      have e : x = (x.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hx1]
      rw [e]
      exact hmem _ (hx2.trans hN')
    · have hNm := hmem _ hN'
      have h1 := hY _ hN'
      rw [Complex.ofReal_neg, Complex.ofReal_natCast] at hNm h1
      rw [← connectedComponentIn_eq h1]
      exact mem_connectedComponentIn hNm

lemma above_saturated {a : Passage} {z w : ℂ} (hz : z ∈ a.above)
    (h : w ∈ connectedComponentIn (range a.pos)ᶜ z) : w ∈ a.above := by
  have hz' : ∀ᶠ y : ℝ in atTop,
      z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I) := hz
  show ∀ᶠ y : ℝ in atTop, w ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I)
  filter_upwards [hz'] with y hy
  rw [connectedComponentIn_eq hy]
  exact h

lemma below_saturated {a : Passage} {z w : ℂ} (hz : z ∈ a.below)
    (h : w ∈ connectedComponentIn (range a.pos)ᶜ z) : w ∈ a.below := by
  have hz' : ∀ᶠ y : ℝ in atBot,
      z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I) := hz
  show ∀ᶠ y : ℝ in atBot, w ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I)
  filter_upwards [hz'] with y hy
  rw [connectedComponentIn_eq hy]
  exact h

private lemma mem_compl_of_side {a : Passage} {z : ℂ} {l : Filter ℝ} [l.NeBot]
    (h : ∀ᶠ y : ℝ in l, z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I)) :
    z ∈ (range a.pos)ᶜ := by
  obtain ⟨y, hy⟩ := h.exists
  exact connectedComponentIn_subset _ _ hy

private lemma isOpen_above {a : Passage} (hc : IsClosed (range a.pos)) : IsOpen a.above := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hzO : z ∈ (range a.pos)ᶜ := mem_compl_of_side hz
  exact mem_of_superset (hc.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hzO)) fun w hw => above_saturated hz hw

private lemma isOpen_below {a : Passage} (hc : IsClosed (range a.pos)) : IsOpen a.below := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hzO : z ∈ (range a.pos)ᶜ := mem_compl_of_side hz
  exact mem_of_superset (hc.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hzO)) fun w hw => below_saturated hz hw

/-- The geometric form of the name test. -/
def gapNamed (a c : Passage) (i : ℕ) : Prop :=
  ∃ z ∈ a.gapRegion c, Complex.exp z = planeList i ∧
    ∀ j < i, ∀ w ∈ a.gapRegion c, Complex.exp w = planeList j →
      w ∉ connectedComponentIn (a.gapRegion c) z

lemma ratNamed_iff {a c : Passage} (ha : Continuous a.pos) (hac : IsClosed (range a.pos))
    (hc : Continuous c.pos) (hcc : IsClosed (range c.pos)) (hca : c.pos = deck 1 ∘ a.pos)
    {u : ℚ → ℂ} (hu : ∀ q : ℚ, u q = a.pos q) (i : ℕ) : ratNamed u i ↔ gapNamed a c i := by
  have hu1 : ∀ q : ℚ, ratUp u q = c.pos q := fun q => by
    rw [hca, Function.comp_apply, ← hu q]
    rfl
  have hgap : ∀ z, ratGap u z ↔ z ∈ a.gapRegion c := fun z => by
    unfold ratGap
    rw [ratAbove_iff ha hac hu, ratBelow_iff hc hcc hu1]
    exact Iff.rfl
  have hopen : IsOpen (a.gapRegion c) := (isOpen_above hac).inter (isOpen_below hcc)
  have hgood : ∀ b, ratGood u b ↔ ratBall b ⊆ a.gapRegion c := by
    intro b
    have hcen : TopologicalSpace.denseSeq ℂ b.1 ∈ ratBall b := mem_ball_self (ratBall_radius b)
    unfold ratGood
    rw [ratMiss_iff ha hu, ratMiss_iff hc hu1, hgap]
    constructor
    · rintro ⟨h1, h2, h3⟩ w hw
      exact ⟨above_saturated h3.1
          ((convex_ball _ _).isPreconnected.subset_connectedComponentIn hcen h1 hw),
        below_saturated h3.2
          ((convex_ball _ _).isPreconnected.subset_connectedComponentIn hcen h2 hw)⟩
    · intro h
      exact ⟨fun w hw => mem_compl_of_side (h hw).1, fun w hw => mem_compl_of_side (h hw).2,
        h hcen⟩
  have hconn : ∀ z w, ballChain (ratGood u) z w ↔ w ∈ connectedComponentIn (a.gapRegion c) z :=
    fun z w => (ballChain_iff hopen hgood z w).symm
  have hpre : ∀ (j : ℕ) (m : ℤ), planeList j ≠ 0 → Complex.exp (logPre j m) = planeList j := by
    intro j m h
    unfold logPre
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log h]
  have hsur : ∀ (j : ℕ) (w : ℂ), Complex.exp w = planeList j → ∃ m, w = logPre j m := by
    intro j w h
    have h0 : planeList j ≠ 0 := h ▸ Complex.exp_ne_zero w
    exact Complex.exp_eq_exp_iff_exists_int.1 (h.trans (Complex.exp_log h0).symm)
  constructor
  · rintro ⟨h0, k, hk, hmin⟩
    refine ⟨_, (hgap _).1 hk, hpre i k h0, fun j hj w hw he hcon => ?_⟩
    obtain ⟨m, rfl⟩ := hsur j w he
    exact hmin j hj (he ▸ Complex.exp_ne_zero _) m ((hgap _).2 hw) ((hconn _ _).2 hcon)
  · rintro ⟨z, hz, he, hmin⟩
    have h0 : planeList i ≠ 0 := he ▸ Complex.exp_ne_zero z
    obtain ⟨k, rfl⟩ := hsur i z he
    refine ⟨h0, k, (hgap _).2 hz, fun j hj hj0 m hm hcon => ?_⟩
    exact hmin j hj _ ((hgap _).1 hm) (hpre j m hj0) ((hconn _ _).1 hcon)

/-! ### Deck translation -/

private lemma deck_deck (k m : ℤ) (z : ℂ) : deck k (deck m z) = deck (k+m) z := by
  unfold deck
  push_cast
  ring

private lemma deck_zero' (z : ℂ) : deck 0 z = z := by
  unfold deck
  simp

private lemma exp_deck' (k : ℤ) (w : ℂ) : Complex.exp (deck k w) = Complex.exp w := by
  have h1 : Complex.exp (deck k w - w) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I k]
    unfold deck fullTurn
    push_cast
    ring_nf
  calc Complex.exp (deck k w) = Complex.exp (deck k w - w + w) := by rw [sub_add_cancel]
    _ = Complex.exp w := by rw [Complex.exp_add, h1, one_mul]

private lemma gapNamed_move {a c a' c' : Passage} {k : ℤ} (ha : a'.pos = deck k ∘ a.pos)
    (hc : c'.pos = deck k ∘ c.pos) {i : ℕ} (h : gapNamed a c i) : gapNamed a' c' i := by
  set τ : ℂ ≃ₜ ℂ := Homeomorph.addRight (fullTurn * k * Complex.I) with hτ
  have hτd : ∀ z, τ z = deck k z := fun _ => rfl
  have hback : ∀ {b b' : Passage}, b'.pos = deck k ∘ b.pos → b.pos = deck (-k) ∘ b'.pos := by
    intro b b' hb
    funext t
    rw [Function.comp_apply, hb, Function.comp_apply, deck_deck, neg_add_cancel, deck_zero']
  have himg : τ '' a.gapRegion c = a'.gapRegion c' := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨above_move ha (mem_image_of_mem _ hz.1), below_move hc (mem_image_of_mem _ hz.2)⟩
    · intro w hw
      have h1 := above_move (hback ha) (mem_image_of_mem _ hw.1)
      have h2 := below_move (hback hc) (mem_image_of_mem _ hw.2)
      refine ⟨deck (-k) w, ⟨h1, h2⟩, ?_⟩
      rw [hτd, deck_deck, add_neg_cancel, deck_zero']
  obtain ⟨z, hz, he, hmin⟩ := h
  refine ⟨τ z, himg ▸ mem_image_of_mem _ hz, by rw [hτd, exp_deck', he], fun j hj w hw hw' hcon => ?_⟩
  rw [← himg] at hw hcon
  obtain ⟨w0, hw0, rfl⟩ := hw
  rw [← τ.image_connectedComponentIn hz] at hcon
  obtain ⟨w1, hw1, e⟩ := hcon
  rw [τ.injective e] at hw1
  rw [hτd, exp_deck'] at hw'
  exact hmin j hj w0 hw0 hw' hw1

private lemma isClosed_range_line {a : Passage} (ha : a.line) : IsClosed (range a.pos) := by
  obtain ⟨-, hc, -, hb, ht⟩ := ha
  have hp : IsProperMap a.pos := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hc, ?_⟩
    rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact, tendsto_sup]
    constructor
    · rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun t => (neg_le_abs _).trans (Complex.abs_re_le_norm _))
        (tendsto_neg_atBot_atTop.comp hb)
    · rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm _)) ht
  exact hp.isClosedMap.isClosed_range

/-! ### A measurable lift of the logarithm of a curve -/

def logSum (η : ℝ → ℂ) (q : ℝ) (n : ℕ) : ℂ :=
  Complex.log (η 0) + ∑ i ∈ Finset.range (n+1),
    Complex.log (η (q*((i : ℝ)+1)/((n : ℝ)+1)) / η (q*(i : ℝ)/((n : ℝ)+1)))

private lemma logSum_tendsto {η w : ℝ → ℂ} (hw : Continuous w) (he : ∀ t, Complex.exp (w t) = η t)
    (q : ℝ) : Tendsto (logSum η q) atTop (𝓝 (w q + (Complex.log (η 0) - w 0))) := by
  have hu := (isCompact_uIcc (a := (0 : ℝ)) (b := q)).uniformContinuousOn_of_continuous
    hw.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hn.eventually_gt_atTop (|q|/δ)] with n hn'
  have hN : (0 : ℝ) < (n : ℝ)+1 := by positivity
  set s : ℕ → ℝ := fun i => q*(i : ℝ)/((n : ℝ)+1) with hs
  have hmem : ∀ i, i ≤ n+1 → s i ∈ uIcc 0 q := by
    intro i hi
    have h1 : (i : ℝ)/((n : ℝ)+1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN).2 (by exact_mod_cast hi)⟩
    have e : s i = q * ((i : ℝ)/((n : ℝ)+1)) := by rw [hs]; ring
    rw [e, mem_uIcc]
    rcases le_total 0 q with hq | hq
    · exact Or.inl ⟨mul_nonneg hq h1.1, mul_le_of_le_one_right hq h1.2⟩
    · refine Or.inr ⟨?_, mul_nonpos_of_nonpos_of_nonneg hq h1.1⟩
      nlinarith [h1.2]
  have hstep : ∀ i ∈ Finset.range (n+1),
      Complex.log (η (q*((i : ℝ)+1)/((n : ℝ)+1)) / η (q*(i : ℝ)/((n : ℝ)+1)))
        = w (s (i+1)) - w (s i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e1 : q*((i : ℝ)+1)/((n : ℝ)+1) = s (i+1) := by
      rw [hs]; push_cast; ring
    rw [e1, show q*(i : ℝ)/((n : ℝ)+1) = s i from rfl, ← he, ← he, ← Complex.exp_sub]
    have hd : dist (s (i+1)) (s i) < δ := by
      have e : s (i+1) - s i = q/((n : ℝ)+1) := by rw [hs]; push_cast; ring
      rw [Real.dist_eq, e, abs_div, abs_of_pos hN, div_lt_iff₀ hN]
      rw [div_lt_iff₀ hδ] at hn'
      linarith
    have hw' := h _ (hmem (i+1) (by omega)) _ (hmem i (by omega)) hd
    rw [dist_eq_norm] at hw'
    have him := (Complex.abs_im_le_norm (w (s (i+1)) - w (s i))).trans_lt hw'
    rw [abs_lt] at him
    exact Complex.log_exp him.1 him.2.le
  have hsum := Finset.sum_range_sub (fun i => w (s i)) (n+1)
  have hend : s (n+1) = q := by
    rw [hs]; push_cast; field_simp
  have h0 : s 0 = 0 := by simp [hs]
  unfold logSum
  rw [Finset.sum_congr rfl hstep, hsum, hend, h0]
  ring

private lemma measurable_planeRay_eta (t : ℝ) : Measurable fun a : PlaneRay => a.η t := by
  have h : Measurable fun a : PlaneRay =>
      (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp
    (measurable_snd.comp h)))

/-! ### The named event -/

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- A measurable reading of the rational values of a logarithm of the first curve. -/
lemma exists_ratLog (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∃ u : Ω → ℚ → ℂ, (∀ q, Measurable fun x => u x q) ∧
      ∀ᵐ x ∂P, ∃ w : ℝ → ℂ, ∃ m : ℤ, (∀ q : ℚ, u x q = w q) ∧ Continuous w ∧
        Ray.logPath ⊤ (γ x 0) = deck m ∘ w := by
  have hsample := hg.2.2.2.1 0
  obtain ⟨-, -, hs⟩ := hsample
  dsimp only at hs
  rw [if_pos (show (Background.plane p.r).U = ⊤ from rfl)] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have h1 : ∀ᵐ y ∂entrance p, Lib.N29_1.LogProps y.1 :=
    Lib.N29_1.ae_entrance_fst hp (Lib.N29_1.ae_logProps hp hk)
  rw [← hlaw.2] at h1
  have hprops := ae_of_ae_map hlaw.1 h1
  have heta : ∀ t : ℝ, AEMeasurable (fun x => (e x).η t) P := fun t =>
    (measurable_planeRay_eta t).comp_aemeasurable
      (measurable_fst.comp_aemeasurable hlaw.1)
  have hsum : ∀ (q : ℚ) (n : ℕ), AEMeasurable (fun x => logSum (e x).η q n) P := by
    intro q n
    unfold logSum
    refine (Complex.measurable_log.comp_aemeasurable (heta 0)).add ?_
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    exact Complex.measurable_log.comp_aemeasurable ((heta _).div (heta _))
  have hline := Lib.N29_1.ae_isLine' hp hk hg
  have hfacts : ∀ᵐ x ∂P, ∃ w : ℝ → ℂ, ∃ m : ℤ, Continuous w ∧
      Ray.logPath ⊤ (γ x 0) = deck m ∘ w ∧ ∀ t, Complex.exp (w t) = (e x).η t := by
    filter_upwards [hprops, hal, hline] with x hx hx' hl
    obtain ⟨n, -, hn⟩ := hx'
    have hpath : Ray.logPath ⊤ (γ x 0) = deck n ∘ (e x).tipLog := by
      funext t
      rw [hn]
      exact Lib.N29_1.logPath_sequence hx.toTipProps n t
    have hc : Continuous (deck 0 ∘ Ray.logPath ⊤ (γ x 0)) := (hl 0 0 0).2.1
    have hc' : Continuous (e x).tipLog := by
      have e1 : (e x).tipLog = fun t => deck (-n) (deck 0 (Ray.logPath ⊤ (γ x 0) t)) := by
        funext t
        rw [deck_zero', hpath, Function.comp_apply, deck_deck, neg_add_cancel, deck_zero']
      rw [e1]
      exact (continuous_id.add continuous_const).comp hc
    exact ⟨_, n, hc', hpath, fun t => Lib.N29_1.exp_tipLog (hx.tip t) (hx.ne t)⟩
  have hlim : ∀ q : ℚ, ∀ᵐ x ∂P,
      Tendsto (logSum (e x).η q) atTop (𝓝 (limUnder atTop (logSum (e x).η q))) := by
    intro q
    filter_upwards [hfacts] with x hx
    obtain ⟨w, -, hw, -, he⟩ := hx
    exact tendsto_nhds_limUnder ⟨_, logSum_tendsto hw he q⟩
  have hf : ∀ q : ℚ, AEMeasurable (fun x => limUnder atTop (logSum (e x).η q)) P := fun q =>
    aemeasurable_of_tendsto_metrizable_ae atTop (hsum q) (hlim q)
  refine ⟨fun x q => (hf q).mk _ x, fun q => (hf q).measurable_mk, ?_⟩
  have hmk := ae_all_iff.2 fun q => (hf q).ae_eq_mk
  filter_upwards [hfacts, hmk] with x hx hx'
  obtain ⟨w, n, hw, hpath, he⟩ := hx
  have h0 : Complex.exp (Complex.log ((e x).η 0)) = Complex.exp (w 0) := by
    rw [he 0, Complex.exp_log]
    rw [← he 0]
    exact Complex.exp_ne_zero _
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0
  refine ⟨deck j ∘ w, n - j, fun q => ?_, (continuous_id.add continuous_const).comp hw, ?_⟩
  · rw [← hx' q]
    have ht := logSum_tendsto hw he (q : ℝ)
    rw [ht.limUnder_eq, hj, Function.comp_apply]
    unfold deck fullTurn
    push_cast
    ring
  · rw [hpath]
    funext t
    simp only [Function.comp_apply, deck_deck, sub_add_cancel]

/-- A lens of name i exists on a strip exactly when its gap passes the name test. -/
private lemma tag_iff {a b c : Passage} (hs : StripData a b c) {u₀ : ℝ} {y : Ray}
    (h0 : sheets p u₀ y 0 = a) (h1 : sheets p u₀ y 1 = c)
    (hb : ∀ l : Lens, l.incident a c → ∃ j : Lens, j.based p u₀ y ∧ j.dom = l.dom ∧ j.scaled)
    (i : ℕ) : (∃ l, Tag p u₀ y i l) ↔ gapNamed a c i := by
  have ho := pinOrder hs
  constructor
  · rintro ⟨l, hl, -, hi⟩
    have hinc : l.incident a c := by
      have := hl.1
      rwa [h0, h1] at this
    have hne := physical_nonempty hinc.1
    have hmem : planeList i ∈ l.physical := hi ▸ Nat.sInf_mem hne
    obtain ⟨z, hz, he⟩ := hmem
    obtain ⟨w0, hw0, hd⟩ := hinc.2.1
    rw [hd] at hz
    refine ⟨z, connectedComponentIn_subset _ _ hz, he, fun j hj w _ hew hcon => ?_⟩
    have hmem' : j ∈ {m | planeList m ∈ l.physical} := by
      refine ⟨w, ?_, hew⟩
      rw [hd, connectedComponentIn_eq hz]
      exact hcon
    have := Nat.sInf_le hmem'
    omega
  · rintro ⟨z, hz, he, hmin⟩
    set U := connectedComponentIn (a.gapRegion c) z with hU
    have hcomp : IsComp (a.gapRegion c) U := ⟨z, hz, rfl⟩
    obtain ⟨x, y', hcell⟩ := (cells hs ho).1 U hcomp
    obtain ⟨l, hl, hd, -, -⟩ := uniformize hs ho hcell
    obtain ⟨j, hj, hjd, hjs⟩ := hb l hl
    refine ⟨j, hj, hjs, ?_⟩
    have hdom : points j.dom = U := by rw [hjd, hd]
    have hmem : i ∈ {m | planeList m ∈ j.physical} := by
      refine ⟨z, ?_, he⟩
      rw [hdom]
      exact mem_connectedComponentIn hz
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨i, hmem⟩ fun m hm => ?_)
    by_contra hlt
    obtain ⟨w, hw, hew⟩ := hm
    rw [hdom] at hw
    exact hmin m (not_le.1 hlt) w (connectedComponentIn_subset _ _ hw) hew hw

theorem names_event (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hb : ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
      ((γ x 0).companion (γ x 1))) (i : ℕ) :
    NullMeasurableSet {x | ∃ l, Tag p (θ 0) (γ x 0).ground i l} P := by
  obtain ⟨u, hu, hae⟩ := exists_ratLog hp hk hg
  have hm : MeasurableSet {x | ratNamed (u x) i} :=
    measurableSet_setOf.2 (measurable_ratNamed hu i)
  refine hm.nullMeasurableSet.congr ?_
  have hseq0 := ae_sequence hp hk hg 0
  filter_upwards [hae, ae_ground_strip hp hk hg hd (ae_sequence hp hk hg), hseq0, hb]
    with x hx hstr hseq hbx
  obtain ⟨w, m, huw, hw, hpath⟩ := hx
  obtain ⟨b, hs⟩ := hstr
  obtain ⟨e, n, he, hγ⟩ := hseq
  set a := sheets p (θ 0) (γ x 0).ground 0 with ha
  set c := sheets p (θ 0) (γ x 0).ground 1 with hc
  set k := (γ x 0).groundIndex with hk'
  have hak : a.pos = deck (k + m) ∘ w := by
    have h1 := (sheets_ground_pos (p := p) (θ := θ 0) he hγ k 0).2
    have h2 : a.pos = deck k ∘ (sheets p (θ 0) (γ x 0) 0).pos := h1
    rw [h2]
    funext t
    show deck k (deck 0 (Ray.logPath ⊤ (γ x 0) t)) = deck (k + m) (w t)
    rw [deck_zero', hpath, Function.comp_apply, deck_deck]
  set a0 : Passage := ⟨univ, w, a.arg, 0⟩ with ha0
  set c0 : Passage := ⟨univ, deck 1 ∘ w, a.arg, 0⟩ with hc0
  have hck : c.pos = deck (k + m) ∘ c0.pos := by
    funext t
    have := congrFun hs.2.2.2.1 t
    rw [Function.comp_apply] at this
    rw [this, hak]
    show deck 1 (deck (k + m) (w t)) = deck (k + m) (deck 1 (w t))
    rw [deck_deck, deck_deck, add_comm]
  have hback : ∀ {f g : ℝ → ℂ}, f = deck (k + m) ∘ g → g = deck (-(k+m)) ∘ f := by
    intro f g hfg
    funext t
    rw [Function.comp_apply, hfg, Function.comp_apply, deck_deck, neg_add_cancel, deck_zero']
  have hcw : Continuous c0.pos := (continuous_id.add continuous_const).comp hw
  have hline0 : a0.line := line_move (a := a) (k := -(k+m)) hs.1 rfl (hback hak)
  have hline1 : c0.line := line_move (a := c) (k := -(k+m)) hs.2.2.1 rfl (hback hck)
  have hrat : ratNamed (u x) i ↔ gapNamed a0 c0 i :=
    ratNamed_iff (a := a0) (c := c0) hw (isClosed_range_line hline0) hcw
      (isClosed_range_line hline1) rfl huw i
  have hmove : gapNamed a0 c0 i ↔ gapNamed a c i :=
    ⟨gapNamed_move (a := a0) (c := c0) hak hck,
      gapNamed_move (a := a) (c := c) (hback hak) (hback hck)⟩
  have htag := tag_iff (p := p) (u₀ := θ 0) (y := (γ x 0).ground) hs ha.symm hc.symm
    (fun l hl => (hbx l hl).1) i
  exact propext (hrat.trans (hmove.trans htag.symm))

end IGBlueprint.Lib.N29_8
