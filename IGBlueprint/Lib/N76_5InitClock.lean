import IGBlueprint.Lib.N76_5InitChart
import IGBlueprint.Lib.N76_5Glued
import IGBlueprint.Lib.N76_5Facts

/-! A seam clock for a chain of beads. Two chains with a clock which have the same beads up to a
given bead have equal clock values on their shores up to that bead, so their seams before the
meeting time of an overlap loop correspond. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N76_4Rigid (edge sgn pt_closure_half)
open IGBlueprint.N765 (OverlapAt overlapLoop)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {γ : ℝ} {D D' : BeadSequence} {A A' : Curve} {M : Maps D A} {M' : Maps D' A'}
  {Ts Ts' I I' : Set ℝ} {c c' : ℝ → ℝ} {n₀ : ℕ} {xs : Side → ℝ}

/-- The beads with times in `Ts`, hung on the seam, with a clock `c` of the seam on `I`. -/
structure Clocked (γ : ℝ) (D : BeadSequence) {A : Curve} (M : Maps D A) (Ts I : Set ℝ)
    (c : ℝ → ℝ) : Prop where
  down : ∀ t ∈ Ts, Ioc 0 t ⊆ Ts
  P : PastData D M {n | (D n).1 ∈ Ts}
  cover : A.traceᶜ ⊆ ⋃ n ∈ {n | (D n).1 ∈ Ts}, (D n).2.openDisk
  Idown : ∀ t ∈ I, Icc 0 t ⊆ I
  Isub : I ⊆ Icc 0 1
  Iopen : Ioo (0:ℝ) 1 ⊆ I
  cont : ContinuousOn c I
  mono : StrictMonoOn c I
  zero : c 0 = 0
  last : ∀ τ ∈ Ico (0:ℝ) 1, A.run τ ≠ A.run 1
  pos : ∀ n, (D n).1 ∈ Ts → 0 < (D n).1
  side : ∀ n, (D n).1 ∈ Ts → ∀ s, sideMass γ D s (Ioo 0 (D n).1) ≠ ⊤
  whl : ∀ n, (D n).1 ∈ Ts → ∀ s, whole γ D n s ≠ ⊤
  clock : ∀ n, (D n).1 ∈ Ts → ∀ s x,
    c (M.u n s x) = (sideMass γ D s (Ioo 0 (D n).1)).toReal + (upto γ D n s x).toReal
  quot : clockQuotient γ D Ts I A c

theorem sideMass_eq (s : Side) (J : Set ℝ) :
    sideMass γ D s J = ∑' n, {n | (D n).1 ∈ J}.indicator (fun n => whole γ D n s) n := by
  refine tsum_congr fun n => ?_
  simp only [indicator_apply, mem_setOf_eq, whole]

theorem sideMass_mono (s : Side) {J J' : Set ℝ} (h : J ⊆ J') :
    sideMass γ D s J ≤ sideMass γ D s J' := by
  rw [sideMass_eq, sideMass_eq]
  exact ENNReal.tsum_le_tsum fun n =>
    indicator_le_indicator_of_subset
    (show {n | (D n).1 ∈ J} ⊆ {n | (D n).1 ∈ J'} from fun _ hk => h hk) (fun _ => zero_le) n

theorem length_congr {B B' : QuantumBead} (h : B.field = B'.field) (s : Side) :
    B.length γ s = B'.length γ s := by
  unfold QuantumBead.length QuantumBead.shoreField
  rw [h]

namespace Clocked

theorem upto_ne (H : Clocked γ D M Ts I c) {n : ℕ} (hn : (D n).1 ∈ Ts) (s : Side) (x : ℝ) :
    upto γ D n s x ≠ ⊤ :=
  ne_top_of_le_ne_top (H.whl n hn s) (measure_mono (subset_univ _))

theorem mem_I (H : Clocked γ D M Ts I c) (n : ℕ) (s : Side) (x : ℝ) : M.u n s x ∈ I :=
  H.Iopen (u_mem01 M n s x)

theorem upto_mono (H : Clocked γ D M Ts I c) {n : ℕ} (hn : (D n).1 ∈ Ts) (s : Side) :
    StrictMono fun x => (upto γ D n s x).toReal := by
  intro x y hxy
  have h := H.mono (H.mem_I n s x) (H.mem_I n s y) (M.umono n s hxy)
  rw [H.clock n hn, H.clock n hn] at h
  change (upto γ D n s x).toReal < (upto γ D n s y).toReal
  linarith

theorem upto_cont (H : Clocked γ D M Ts I c) {n : ℕ} (hn : (D n).1 ∈ Ts) (s : Side) :
    Continuous fun x => (upto γ D n s x).toReal := by
  have h : (fun x => (upto γ D n s x).toReal) =
      fun x => c (M.u n s x) - (sideMass γ D s (Ioo 0 (D n).1)).toReal := by
    funext x
    rw [H.clock n hn]
    ring
  rw [h]
  exact (H.cont.comp_continuous (M.ucont n s) fun x => H.mem_I n s x).sub continuous_const

/-- The shore measures have no atom. -/
theorem single (H : Clocked γ D M Ts I c) {n : ℕ} (hn : (D n).1 ∈ Ts) (s : Side) (y : ℝ) :
    (D n).2.length γ s {y} = 0 := by
  set x := sgn s y with hx
  have hsub : ∀ x' < x, {y} ⊆ {y' | sgn s y' ≤ x} \ {y' | sgn s y' ≤ x'} := by
    intro x' hx' y' hy'
    rw [mem_singleton_iff] at hy'
    subst hy'
    exact ⟨le_of_eq hx.symm, not_le.2 (hx ▸ hx')⟩
  have hm : ∀ x', MeasurableSet {y' : ℝ | sgn s y' ≤ x'} := fun x' =>
    (isClosed_le (N76_4Rigid.sgn_continuous s) continuous_const).measurableSet
  have hle : ∀ x' < x, ((D n).2.length γ s {y}).toReal ≤
      (upto γ D n s x).toReal - (upto γ D n s x').toReal := by
    intro x' hx'
    have h1 : (D n).2.length γ s {y} ≤ upto γ D n s x - upto γ D n s x' := by
      refine (measure_mono (hsub x' hx')).trans_eq ?_
      exact measure_sdiff (μ := (D n).2.length γ s) (s₁ := {y' | sgn s y' ≤ x})
        (s₂ := {y' | sgn s y' ≤ x'}) (fun y' (h : sgn s y' ≤ x') => h.trans hx'.le)
        (hm x').nullMeasurableSet (H.upto_ne hn s x')
    have h2 := ENNReal.toReal_mono (ENNReal.sub_ne_top (H.upto_ne hn s x)) h1
    have h3 : upto γ D n s x' ≤ upto γ D n s x :=
      measure_mono fun y' (h : sgn s y' ≤ x') => h.trans hx'.le
    rwa [ENNReal.toReal_sub_of_le h3 (H.upto_ne hn s x)] at h2
  have h0 : ((D n).2.length γ s {y}).toReal ≤ 0 := by
    have ht : Tendsto (fun x' => (upto γ D n s x).toReal - (upto γ D n s x').toReal) (𝓝[<] x)
        (𝓝 ((upto γ D n s x).toReal - (upto γ D n s x).toReal)) :=
      tendsto_const_nhds.sub ((H.upto_cont hn s).tendsto x |>.mono_left nhdsWithin_le_nhds)
    rw [sub_self] at ht
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun x' hx' => hle x' hx')
  have hfin : (D n).2.length γ s {y} ≠ ⊤ :=
    ne_top_of_le_ne_top (H.whl n hn s) (measure_mono (subset_univ _))
  exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg) |>.resolve_right hfin

/-- An overlap of the two shores of a bead is a meeting point of its loop. -/
theorem overlap_meets (H : Clocked γ D M Ts I c) {n : ℕ} (hn : (D n).1 ∈ Ts) {x₀ yL yR : ℝ}
    (hO : OverlapAt γ D n x₀ yL yR) :
    Meets M n (fun s => if s = .right then yR else -yL) ∧
      c (tmeet M n (fun s => if s = .right then yR else -yL)) = x₀ := by
  have hL : c (M.u n .left (-yL)) = x₀ := by
    have e : upto γ D n .left (-yL) = (D n).2.length γ .left (Ioi yL) := by
      have e : {y : ℝ | sgn .left y ≤ -yL} = Ici yL := by
        ext y
        simp [N76_4Rigid.sgn]
      rw [upto, e]
      exact (measure_congr (Ioi_ae_eq_Ici' (H.single hn .left yL))).symm
    rw [H.clock n hn, e]
    exact hO.1.symm
  have hR : c (M.u n .right yR) = x₀ := by
    have e : upto γ D n .right yR = (D n).2.length γ .right (Iio yR) := by
      have e : {y : ℝ | sgn .right y ≤ yR} = Iic yR := by
        ext y
        simp [N76_4Rigid.sgn]
      rw [upto, e]
      exact (measure_congr (Iio_ae_eq_Iic' (H.single hn .right yR))).symm
    rw [H.clock n hn, e]
    exact hO.2.symm
  have h := H.mono.injOn (H.mem_I _ _ _) (H.mem_I _ _ _) (hL.trans hR.symm)
  have tm : tmeet M n (fun s => if s = .right then yR else -yL) = M.u n .left (-yL) := by
    simp [tmeet]
  refine ⟨fun s => ?_, by rw [tm]; exact hL⟩
  rw [tm]
  cases s
  · simp
  · simpa using h.symm

theorem sideMass_Ioc (H : Clocked γ D M Ts I c) {k : ℕ} (hk : (D k).1 ∈ Ts) (s : Side) :
    sideMass γ D s (Ioc 0 (D k).1) = sideMass γ D s (Ioo 0 (D k).1) + whole γ D k s := by
  have e : {n | (D n).1 ∈ Ioc 0 (D k).1} = {n | (D n).1 ∈ Ioo 0 (D k).1} ∪ {k} := by
    ext j
    simp only [mem_union, mem_setOf_eq, mem_singleton_iff]
    constructor
    · intro hj
      rcases hj.2.lt_or_eq with h | h
      · exact Or.inl ⟨hj.1, h⟩
      · exact Or.inr (H.P.inj (H.down _ hk hj) hk h)
    · rintro (hj | rfl)
      · exact ⟨hj.1, hj.2.le⟩
      · exact ⟨H.pos _ hk, le_rfl⟩
  have d : Disjoint {n | (D n).1 ∈ Ioo 0 (D k).1} {k} :=
    disjoint_singleton_right.2 fun h => lt_irrefl _ h.2
  rw [sideMass_eq, sideMass_eq, e, indicator_union_of_disjoint d, ENNReal.tsum_add]
  congr 1
  exact (tsum_eq_single k fun j hj => indicator_of_notMem (by simpa using hj) _).trans
    (indicator_of_mem (mem_singleton k) _)

/-- The early pinches: those of the beads before the bead `n`, and the pinch before it. -/
def earlyP (γ : ℝ) (D : BeadSequence) (Ts : Set ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ k, (D k).1 ∈ Ts ∧
    ((D k).1 ≤ (D n).1 ∧ z = beadTotals γ D (Ioo 0 (D k).1) ∨
      (D k).1 < (D n).1 ∧ z = beadTotals γ D (Ioc 0 (D k).1))}

/-- No pinch joins the two sides of a meeting point. -/
theorem split_pinch (H : Clocked γ D M Ts I c) (hn₀ : (D n₀).1 ∈ Ts) (h : Meets M n₀ xs)
    {x y : ℝ} (hxy : seamRelation γ D Ts x y) :
    (x < c (tmeet M n₀ xs) ∧ y < c (tmeet M n₀ xs) ∧ (x, y) ∈ closure (earlyP γ D Ts n₀)) ∨
      (c (tmeet M n₀ xs) < x ∧ c (tmeet M n₀ xs) < y) := by
  set x₀ := c (tmeet M n₀ xs) with hx₀
  set bef : ℕ → Side → ℝ := fun n s => (sideMass γ D s (Ioo 0 (D n).1)).toReal with hbef
  have xeq : ∀ s, x₀ = bef n₀ s + (upto γ D n₀ s (xs s)).toReal := by
    intro s
    rw [hx₀, ← h s, H.clock n₀ hn₀]
  have blt : ∀ s, bef n₀ s < x₀ := by
    intro s
    have h1 := H.upto_mono hn₀ s (show xs s - 1 < xs s by linarith)
    have h2 := xeq s
    have h3 : (0:ℝ) ≤ (upto γ D n₀ s (xs s - 1)).toReal := ENNReal.toReal_nonneg
    change (upto γ D n₀ s (xs s - 1)).toReal < (upto γ D n₀ s (xs s)).toReal at h1
    linarith
  have alt : ∀ s, x₀ < bef n₀ s + (whole γ D n₀ s).toReal := by
    intro s
    have h1 := H.upto_mono hn₀ s (show xs s < xs s + 1 by linarith)
    have h2 := xeq s
    have h3 : (upto γ D n₀ s (xs s + 1)).toReal ≤ (whole γ D n₀ s).toReal :=
      ENNReal.toReal_mono (H.whl n₀ hn₀ s) (measure_mono (subset_univ _))
    change (upto γ D n₀ s (xs s)).toReal < (upto γ D n₀ s (xs s + 1)).toReal at h1
    linarith
  have post : ∀ k, (D k).1 ∈ Ts → ∀ s,
      (sideMass γ D s (Ioc 0 (D k).1)).toReal = bef k s + (whole γ D k s).toReal := by
    intro k hk s
    rw [H.sideMass_Ioc hk, ENNReal.toReal_add (H.side k hk s) (H.whl k hk s)]
  have badd : ∀ k n, (D k).1 ∈ Ts → (D n).1 ∈ Ts → (D k).1 < (D n).1 → ∀ s,
      bef k s + (whole γ D k s).toReal ≤ bef n s := by
    intro k n hk hn hkn s
    rw [← post k hk]
    exact ENNReal.toReal_mono (H.side n hn s) (sideMass_mono s (Ioc_subset_Ioo_right hkn))
  have bmono : ∀ k n, (D n).1 ∈ Ts → (D k).1 ≤ (D n).1 → ∀ s, bef k s ≤ bef n s :=
    fun k n hn hkn s =>
      ENNReal.toReal_mono (H.side n hn s) (sideMass_mono s (Ioo_subset_Ioo_right hkn))
  set lo := max (bef n₀ .left) (bef n₀ .right) with hlo
  set hi := min (bef n₀ .left + (whole γ D n₀ .left).toReal)
    (bef n₀ .right + (whole γ D n₀ .right).toReal) with hhi
  have h1 : lo < x₀ := max_lt (blt _) (blt _)
  have h2 : x₀ < hi := lt_min (alt _) (alt _)
  have hsub : {z : ℝ × ℝ | ∃ n, (D n).1 ∈ Ts ∧
        (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))} ⊆
      (earlyP γ D Ts n₀ ∩ (Iic lo ×ˢ Iic lo)) ∪ (Ici hi ×ˢ Ici hi) := by
    rintro z ⟨k, hk, hz⟩
    have inlo : ∀ a b : ℝ, a ≤ bef n₀ .left → b ≤ bef n₀ .right → (a, b) ∈ Iic lo ×ˢ Iic lo :=
      fun a b ha hb => ⟨ha.trans (le_max_left _ _), hb.trans (le_max_right _ _)⟩
    have inhi : ∀ a b : ℝ, bef n₀ .left + (whole γ D n₀ .left).toReal ≤ a →
        bef n₀ .right + (whole γ D n₀ .right).toReal ≤ b → (a, b) ∈ Ici hi ×ˢ Ici hi :=
      fun a b ha hb => ⟨(min_le_left _ _).trans ha, (min_le_right _ _).trans hb⟩
    rcases hz with rfl | rfl
    · rcases le_or_gt (D k).1 (D n₀).1 with hkn | hkn
      · exact Or.inl ⟨⟨k, hk, Or.inl ⟨hkn, rfl⟩⟩,
          inlo _ _ (bmono k n₀ hn₀ hkn _) (bmono k n₀ hn₀ hkn _)⟩
      · exact Or.inr (inhi _ _ (badd n₀ k hn₀ hk hkn _) (badd n₀ k hn₀ hk hkn _))
    · have e : beadTotals γ D (Ioc 0 (D k).1) =
          (bef k .left + (whole γ D k .left).toReal,
            bef k .right + (whole γ D k .right).toReal) := by
        rw [beadTotals, post k hk, post k hk]
      rcases lt_trichotomy (D k).1 (D n₀).1 with hkn | hkn | hkn
      · refine Or.inl ⟨⟨k, hk, Or.inr ⟨hkn, rfl⟩⟩, ?_⟩
        rw [e]
        exact inlo _ _ (badd k n₀ hk hn₀ hkn _) (badd k n₀ hk hn₀ hkn _)
      · have : k = n₀ := H.P.inj hk hn₀ hkn
        subst this
        refine Or.inr ?_
        rw [e]
        exact inhi _ _ le_rfl le_rfl
      · refine Or.inr ?_
        rw [e]
        exact inhi _ _
          ((badd n₀ k hn₀ hk hkn _).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg))
          ((badd n₀ k hn₀ hk hkn _).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg))
  have hmem' := closure_mono hsub hxy
  rw [closure_union] at hmem'
  rcases hmem' with hm | hm
  · have hq : (x, y) ∈ Iic lo ×ˢ Iic lo :=
      closure_minimal inter_subset_right (isClosed_Iic.prod isClosed_Iic) hm
    exact Or.inl ⟨lt_of_le_of_lt hq.1 h1, lt_of_le_of_lt hq.2 h1, closure_mono inter_subset_left hm⟩
  · rw [(isClosed_Ici.prod isClosed_Ici).closure_eq] at hm
    exact Or.inr ⟨lt_of_lt_of_le h2 hm.1, lt_of_lt_of_le h2 hm.2⟩

/-- Chains of pinches do not cross a meeting point, and below it use early pinches only. -/
theorem transport (H : Clocked γ D M Ts I c) (hn₀ : (D n₀).1 ∈ Ts) (h : Meets M n₀ xs)
    {S : Set (ℝ × ℝ)} (hS : earlyP γ D Ts n₀ ⊆ S) {x y : ℝ}
    (hxy : Relation.EqvGen (seamRelation γ D Ts) x y) :
    (x < c (tmeet M n₀ xs) ↔ y < c (tmeet M n₀ xs)) ∧
      (c (tmeet M n₀ xs) < x ↔ c (tmeet M n₀ xs) < y) ∧
      (x < c (tmeet M n₀ xs) → Relation.EqvGen (fun a b => (a, b) ∈ closure S) x y) := by
  induction hxy with
  | rel x y hr =>
    rcases H.split_pinch hn₀ h hr with ⟨hx, hy, hc⟩ | ⟨hx, hy⟩
    · exact ⟨iff_of_true hx hy, iff_of_false (not_lt.2 hx.le) (not_lt.2 hy.le),
        fun _ => Relation.EqvGen.rel _ _ (closure_mono hS hc)⟩
    · exact ⟨iff_of_false (not_lt.2 hx.le) (not_lt.2 hy.le), iff_of_true hx hy,
        fun h' => absurd h' (not_lt.2 hx.le)⟩
  | refl x => exact ⟨Iff.rfl, Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
  | symm x y _ ih =>
    exact ⟨ih.1.symm, ih.2.1.symm, fun hy => (ih.2.2 (ih.1.2 hy)).symm _ _⟩
  | trans x y z _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1,
      fun hx => (ih1.2.2 hx).trans _ _ _ (ih2.2.2 (ih1.1.1 hx))⟩

/-- A time at or before the meeting time which is glued to one at or after it, both with clock
values, has a smaller clock value than the meeting point, or the two times are equal. -/
theorem below_or_eq (H : Clocked γ D M Ts I c) (hn₀ : (D n₀).1 ∈ Ts) (h : Meets M n₀ xs)
    {τ τ' : ℝ} (hτ : τ ∈ I) (hτ' : τ' ∈ I) (h1 : c τ ≤ c (tmeet M n₀ xs))
    (e : A.run τ = A.run τ') : c τ < c (tmeet M n₀ xs) ∨
      (c τ = c (tmeet M n₀ xs) ∧ c τ' = c (tmeet M n₀ xs)) := by
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · have T := H.transport hn₀ h (subset_univ _) ((H.quot τ hτ τ' hτ').1 e)
    refine Or.inr ⟨h1, le_antisymm (not_lt.1 fun h3 => ?_) (not_lt.1 fun h3 => ?_)⟩
    · exact absurd (T.2.1.2 h3) (by rw [h1]; exact lt_irrefl _)
    · exact absurd (T.1.2 h3) (by rw [h1]; exact lt_irrefl _)

theorem splits (H : Clocked γ D M Ts I c) (hn₀ : (D n₀).1 ∈ Ts) (h : Meets M n₀ xs) :
    Splits M n₀ xs := by
  intro τ hτ τ' hτ' e
  have tm : tmeet M n₀ xs ∈ Ioo (0:ℝ) 1 := u_mem01 M _ _ _
  by_cases h1 : τ' ∈ I
  · have hτI : τ ∈ I := H.Idown τ' h1 ⟨hτ.1, hτ.2.trans hτ'.1⟩
    have le1 : c τ ≤ c (tmeet M n₀ xs) := H.mono.monotoneOn hτI (H.Iopen tm) hτ.2
    have le2 : c (tmeet M n₀ xs) ≤ c τ' := H.mono.monotoneOn (H.Iopen tm) h1 hτ'.1
    rcases H.below_or_eq hn₀ h hτI h1 le1 e with lt | ⟨e1, e2⟩
    · have T := H.transport hn₀ h (subset_univ _) ((H.quot τ hτI τ' h1).1 e)
      exact absurd (T.1.1 lt) (not_lt.2 le2)
    · exact H.mono.injOn hτI h1 (e1.trans e2.symm)
  · have e1 : τ' = 1 := by
      refine le_antisymm hτ'.2 (not_lt.1 fun h2 => h1 (H.Iopen ⟨tm.1.trans_le hτ'.1, h2⟩))
    subst e1
    exact absurd e (H.last τ ⟨hτ.1, hτ.2.trans_lt tm.2⟩)

theorem start (H : Clocked γ D M Ts I c) (hn₀ : (D n₀).1 ∈ Ts) (h : Meets M n₀ xs) :
    A.run 0 ∉ loopSet M n₀ xs := by
  rintro ⟨θ, hθ, e⟩
  have tm : tmeet M n₀ xs ∈ Ioo (0:ℝ) 1 := u_mem01 M _ _ _
  have key : loopPt M n₀ xs θ = A.run (tmeet M n₀ xs) → False := by
    intro e1
    have := H.splits hn₀ h 0 ⟨le_rfl, tm.1.le⟩ (tmeet M n₀ xs) ⟨le_rfl, tm.2.le⟩
      (e.symm.trans e1)
    exact tm.1.ne this
  rcases hθ.1.lt_or_eq with h0 | h0
  · rcases hθ.2.lt_or_eq with h1 | h1
    · exact loop_off M ⟨h0, h1⟩ 0 ⟨le_rfl, zero_le_one⟩ e
    · exact key (h1 ▸ loopPt_pi M)
  · exact key (h0 ▸ loopPt_zero M h)

end Clocked

/-- Two clocks with the same value at the ends of two intervals give a map between them. -/
theorem time_of_clocks {T T' : ℝ} (hT' : 0 ≤ T') (hc : ContinuousOn c (Icc 0 T))
    (hc' : ContinuousOn c' (Icc 0 T')) (mc : StrictMonoOn c (Icc 0 T))
    (mc' : StrictMonoOn c' (Icc 0 T')) (z : c 0 = 0) (z' : c' 0 = 0) (e : c T = c' T') :
    ∃ g : ℝ → ℝ, MapsTo g (Icc 0 T) (Icc 0 T') ∧ ContinuousOn g (Icc 0 T) ∧
      ∀ τ ∈ Icc 0 T, c' (g τ) = c τ := by
  have hex : ∀ τ ∈ Icc 0 T, ∃ σ ∈ Icc 0 T', c' σ = c τ := by
    intro τ hτ
    have hT : 0 ≤ T := hτ.1.trans hτ.2
    have h1 : c τ ∈ Icc (c' 0) (c' T') := by
      rw [z', ← e, ← z]
      exact ⟨mc.monotoneOn ⟨le_rfl, hT⟩ hτ hτ.1, mc.monotoneOn hτ ⟨hT, le_rfl⟩ hτ.2⟩
    exact intermediate_value_Icc hT' hc' h1
  have hex' : ∀ τ, ∃ σ, τ ∈ Icc 0 T → σ ∈ Icc 0 T' ∧ c' σ = c τ := by
    intro τ
    by_cases hτ : τ ∈ Icc 0 T
    · obtain ⟨σ, hσ⟩ := hex τ hτ
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose g hg using hex'
  refine ⟨g, fun τ hτ => (hg τ hτ).1, ?_, fun τ hτ => (hg τ hτ).2⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  have h1 : IsClosed (c' '' (C ∩ Icc 0 T')) :=
    ((isCompact_Icc.inter_left hC).image_of_continuousOn (hc'.mono inter_subset_right)).isClosed
  obtain ⟨u, hu, e1⟩ := (continuousOn_iff_isClosed.1 hc) _ h1
  refine ⟨u, hu, ?_⟩
  rw [← e1]
  ext τ
  constructor
  · rintro ⟨h2, hτ⟩
    exact ⟨⟨g τ, ⟨h2, (hg τ hτ).1⟩, (hg τ hτ).2⟩, hτ⟩
  · rintro ⟨⟨σ, ⟨hσC, hσ⟩, e2⟩, hτ⟩
    have : σ = g τ := mc'.injOn hσ (hg τ hτ).1 (e2.trans (hg τ hτ).2.symm)
    exact ⟨by rw [mem_preimage, ← this]; exact hσC, hτ⟩

/-- The time map given by two clocks which agree on the shores up to the bead `n₀`. -/
theorem timeMap_of (H : Clocked γ D M Ts I c) (H' : Clocked γ D' M' Ts' I' c') {σ : ℕ → ℕ}
    (hn₀ : (D n₀).1 ∈ Ts) (hn₀' : (D' (σ n₀)).1 ∈ Ts') (meet : Meets M n₀ xs)
    (meet' : Meets M' (σ n₀) xs) (cm : c (tmeet M n₀ xs) = c' (tmeet M' (σ n₀) xs))
    (early : ∀ n, (D n).1 ∈ Ts → (D n).1 ≤ (D n₀).1 → (D' (σ n)).1 = (D n).1 ∧
      (D' (σ n)).1 ∈ Ts' ∧ ∀ s y, c' (M'.u (σ n) s y) = c (M.u n s y))
    (pin : Clocked.earlyP γ D Ts n₀ ⊆ {z | ∃ n, (D' n).1 ∈ Ts' ∧
      (z = beadTotals γ D' (Ioo 0 (D' n).1) ∨ z = beadTotals γ D' (Ioc 0 (D' n).1))})
    {g : ℝ → ℝ} (gm : MapsTo g (Icc 0 (tmeet M n₀ xs)) (Icc 0 (tmeet M' (σ n₀) xs)))
    (gc : ContinuousOn g (Icc 0 (tmeet M n₀ xs)))
    (ge : ∀ τ ∈ Icc 0 (tmeet M n₀ xs), c' (g τ) = c τ) :
    TimeMap D M M' {n | (D n).1 ∈ Ts} n₀ xs σ g := by
  have tm : tmeet M n₀ xs ∈ Ioo (0:ℝ) 1 := u_mem01 M _ _ _
  have tm' : tmeet M' (σ n₀) xs ∈ Ioo (0:ℝ) 1 := u_mem01 M' _ _ _
  have sub : Icc 0 (tmeet M n₀ xs) ⊆ I := H.Idown _ (H.Iopen tm)
  have sub' : Icc 0 (tmeet M' (σ n₀) xs) ⊆ I' := H'.Idown _ (H'.Iopen tm')
  have htop : (tmeet M n₀ xs) ∈ Icc 0 (tmeet M n₀ xs) := ⟨tm.1.le, le_rfl⟩
  refine ⟨gm, gc, ?_, ?_, ?_⟩
  · exact H'.mono.injOn (sub' (gm htop)) (H'.Iopen tm') (by rw [ge _ htop, cm])
  · intro τ hτ τ' hτ' e
    have le1 : c τ ≤ c (tmeet M n₀ xs) := H.mono.monotoneOn (sub hτ) (sub htop) hτ.2
    rcases H.below_or_eq hn₀ meet (sub hτ) (sub hτ') le1 e with lt | ⟨e1, e2⟩
    · have T := H.transport hn₀ meet pin ((H.quot τ (sub hτ) τ' (sub hτ')).1 e)
      refine (H'.quot _ (sub' (gm hτ)) _ (sub' (gm hτ'))).2 ?_
      rw [ge _ hτ, ge _ hτ']
      exact T.2.2 lt
    · rw [H.mono.injOn (sub hτ) (sub hτ') (e1.trans e2.symm)]
  · intro n hn s y hy
    obtain ⟨et, -, ec⟩ := early n hn.1 hn.2
    have below : M.u n s y ∈ Icc 0 (tmeet M n₀ xs) := by
      refine ⟨(u_mem01 M n s y).1.le, ?_⟩
      rcases hn.2.lt_or_eq with h | h
      · rw [← meet s]
        exact (H.P.later n hn.1 n₀ hn₀ h s y (xs s)).le
      · have : n = n₀ := H.P.inj hn.1 hn₀ h
        subst this
        rw [← meet s]
        exact (M.umono n s).monotone (hy rfl)
    have below' : M'.u (σ n) s y ∈ Icc 0 (tmeet M' (σ n₀) xs) := by
      refine ⟨(u_mem01 M' (σ n) s y).1.le, ?_⟩
      rcases hn.2.lt_or_eq with h | h
      · have h' : (D' (σ n)).1 < (D' (σ n₀)).1 := by
          rw [et, (early n₀ hn₀ le_rfl).1]
          exact h
        rw [← meet' s]
        exact (H'.P.later _ (early n hn.1 hn.2).2.1 _ hn₀' h' s y (xs s)).le
      · have : n = n₀ := H.P.inj hn.1 hn₀ h
        subst this
        rw [← meet' s]
        exact (M'.umono _ s).monotone (hy rfl)
    exact H'.mono.injOn (sub' below') (sub' (gm below)) (by rw [ge _ below, ec])

/-- **Two chains with the same beads up to the bead `n₀` have matched initial sides** at every
overlap of the two shores of that bead. -/
theorem matched_of (H : Clocked γ D M Ts I c) (H' : Clocked γ D' M' Ts' I' c')
    (hn₀ : (D n₀).1 ∈ Ts) (hn₀' : (D n₀).1 ∈ Ts') (σ σi : ℕ → ℕ)
    (hσ : ∀ n, (D n).1 ∈ Ts → (D n).1 ≤ (D n₀).1 →
      (D' (σ n)).1 = (D n).1 ∧ (D' (σ n)).2.field = (D n).2.field)
    (hσi : ∀ n, (D' n).1 ∈ Ts' → (D' n).1 ≤ (D n₀).1 →
      (D (σi n)).1 = (D' n).1 ∧ (D (σi n)).2.field = (D' n).2.field)
    {x₀ yL yR : ℝ} (hO : OverlapAt γ D n₀ x₀ yL yR) :
    ∃ g gi : ℝ → ℝ, Matched M M' {n | (D n).1 ∈ Ts} {n | (D' n).1 ∈ Ts'} n₀
      (fun s => if s = .right then yR else -yL) σ σi g gi := by
  set xs : Side → ℝ := fun s => if s = .right then yR else -yL with hxs
  have pos₀ : 0 < (D n₀).1 := H.pos n₀ hn₀
  have inT : ∀ n, (D n).1 ∈ Ts → (D n).1 ≤ (D n₀).1 → (D' (σ n)).1 ∈ Ts' := fun n hn h => by
    rw [(hσ n hn h).1]
    exact H'.down _ hn₀' ⟨H.pos n hn, h⟩
  have inT' : ∀ n, (D' n).1 ∈ Ts' → (D' n).1 ≤ (D n₀).1 → (D (σi n)).1 ∈ Ts := fun n hn h => by
    rw [(hσi n hn h).1]
    exact H.down _ hn₀ ⟨H'.pos n hn, h⟩
  have left : ∀ n, (D n).1 ∈ Ts → (D n).1 ≤ (D n₀).1 → σi (σ n) = n := fun n hn h => by
    have e := (hσ n hn h).1
    have e' := hσi (σ n) (inT n hn h) (e.trans_le h)
    exact H.P.inj (inT' (σ n) (inT n hn h) (e.trans_le h)) hn (e'.1.trans e)
  have right : ∀ n, (D' n).1 ∈ Ts' → (D' n).1 ≤ (D n₀).1 → σ (σi n) = n := fun n hn h => by
    have e := (hσi n hn h).1
    have e' := hσ (σi n) (inT' n hn h) (e.trans_le h)
    exact H'.P.inj (inT (σi n) (inT' n hn h) (e.trans_le h)) hn (e'.1.trans e)
  have e₀ : (D' (σ n₀)).1 = (D n₀).1 := (hσ n₀ hn₀ le_rfl).1
  have m₀' : (D' (σ n₀)).1 ∈ Ts' := inT n₀ hn₀ le_rfl
  have side : ∀ J ⊆ Ioc 0 (D n₀).1, ∀ s, sideMass γ D s J = sideMass γ D' s J := by
    intro J hJ s
    have f : ∀ k, (D k).1 ∈ J → (D' (σ k)).1 ∈ J := fun k hk => by
      rw [(hσ k (H.down _ hn₀ (hJ hk)) (hJ hk).2).1]
      exact hk
    have f' : ∀ k, (D' k).1 ∈ J → (D (σi k)).1 ∈ J := fun k hk => by
      rw [(hσi k (H'.down _ hn₀' (hJ hk)) (hJ hk).2).1]
      exact hk
    let E : {k | (D k).1 ∈ J} ≃ {k | (D' k).1 ∈ J} :=
      { toFun := fun k => ⟨σ k.1, f _ k.2⟩
        invFun := fun k => ⟨σi k.1, f' _ k.2⟩
        left_inv := fun k => Subtype.ext
          (left _ (H.down _ hn₀ (hJ k.2)) (hJ k.2).2)
        right_inv := fun k => Subtype.ext
          (right _ (H'.down _ hn₀' (hJ k.2)) (hJ k.2).2) }
    rw [sideMass_eq, sideMass_eq, ← tsum_subtype, ← tsum_subtype, ← E.tsum_eq]
    refine tsum_congr fun k => ?_
    have h := hσ k.1 (H.down _ hn₀ (hJ k.2)) (hJ k.2).2
    change whole γ D k.1 s = whole γ D' (σ k.1) s
    unfold whole
    rw [length_congr h.2]
  have tot : ∀ J ⊆ Ioc 0 (D n₀).1, beadTotals γ D J = beadTotals γ D' J := by
    intro J hJ
    unfold beadTotals
    rw [side J hJ, side J hJ]
  have sIoo : ∀ n, (D n).1 ≤ (D n₀).1 → Ioo 0 (D n).1 ⊆ Ioc 0 (D n₀).1 :=
    fun n h t ht => ⟨ht.1, ht.2.le.trans h⟩
  have early : ∀ n, (D n).1 ∈ Ts → (D n).1 ≤ (D n₀).1 → (D' (σ n)).1 = (D n).1 ∧
      (D' (σ n)).1 ∈ Ts' ∧ ∀ s y, c' (M'.u (σ n) s y) = c (M.u n s y) := by
    intro n hn h
    refine ⟨(hσ n hn h).1, inT n hn h, fun s y => ?_⟩
    rw [H'.clock _ (inT n hn h), H.clock n hn, (hσ n hn h).1, ← side _ (sIoo n h), upto, upto,
      length_congr (hσ n hn h).2]
  have early' : ∀ n, (D' n).1 ∈ Ts' → (D' n).1 ≤ (D' (σ n₀)).1 → (D (σi n)).1 = (D' n).1 ∧
      (D (σi n)).1 ∈ Ts ∧ ∀ s y, c (M.u (σi n) s y) = c' (M'.u n s y) := by
    intro n hn h
    rw [e₀] at h
    refine ⟨(hσi n hn h).1, inT' n hn h, fun s y => ?_⟩
    have h1 := (early (σi n) (inT' n hn h) ((hσi n hn h).1.trans_le h)).2.2 s y
    rw [right n hn h] at h1
    exact h1.symm
  obtain ⟨meet, cm⟩ := H.overlap_meets hn₀ hO
  have hO' : OverlapAt γ D' (σ n₀) x₀ yL yR := by
    have h := hσ n₀ hn₀ le_rfl
    unfold OverlapAt
    rw [e₀, ← tot _ (sIoo n₀ le_rfl), length_congr h.2, length_congr h.2]
    exact hO
  obtain ⟨meet', cm'⟩ := H'.overlap_meets m₀' hO'
  have tm : tmeet M n₀ xs ∈ Ioo (0:ℝ) 1 := u_mem01 M _ _ _
  have tm' : tmeet M' (σ n₀) xs ∈ Ioo (0:ℝ) 1 := u_mem01 M' _ _ _
  have sub : Icc 0 (tmeet M n₀ xs) ⊆ I := H.Idown _ (H.Iopen tm)
  have sub' : Icc 0 (tmeet M' (σ n₀) xs) ⊆ I' := H'.Idown _ (H'.Iopen tm')
  have ce : c (tmeet M n₀ xs) = c' (tmeet M' (σ n₀) xs) := cm.trans cm'.symm
  obtain ⟨g, gm, gc, ge⟩ := time_of_clocks tm'.1.le (H.cont.mono sub) (H'.cont.mono sub')
    (H.mono.mono sub) (H'.mono.mono sub') H.zero H'.zero ce
  obtain ⟨gi, gim, gic, gie⟩ := time_of_clocks tm.1.le (H'.cont.mono sub') (H.cont.mono sub)
    (H'.mono.mono sub') (H.mono.mono sub) H'.zero H.zero ce.symm
  have maps : MapsTo σ (earlySet D {n | (D n).1 ∈ Ts} n₀)
      (earlySet D' {n | (D' n).1 ∈ Ts'} (σ n₀)) := fun n hn =>
    ⟨inT n hn.1 hn.2, by rw [e₀, (hσ n hn.1 hn.2).1]; exact hn.2⟩
  have maps' : MapsTo σi (earlySet D' {n | (D' n).1 ∈ Ts'} (σ n₀))
      (earlySet D {n | (D n).1 ∈ Ts} n₀) := fun n hn => by
    have h : (D' n).1 ≤ (D n₀).1 := hn.2.trans_eq e₀
    exact ⟨inT' n hn.1 h, (hσi n hn.1 h).1.trans_le h⟩
  have inv : InvOn σi σ (earlySet D {n | (D n).1 ∈ Ts} n₀)
      (earlySet D' {n | (D' n).1 ∈ Ts'} (σ n₀)) :=
    ⟨fun n hn => left n hn.1 hn.2, fun n hn => right n hn.1 (hn.2.trans_eq e₀)⟩
  have tmap : TimeMap D M M' {n | (D n).1 ∈ Ts} n₀ xs σ g := by
    refine timeMap_of H H' hn₀ m₀' meet meet' ce early ?_ gm gc ge
    rintro z ⟨k, hk, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · refine ⟨σ k, inT k hk h, Or.inl ?_⟩
      rw [(hσ k hk h).1]
      exact tot _ (sIoo k h)
    · refine ⟨σ k, inT k hk h.le, Or.inr ?_⟩
      rw [(hσ k hk h.le).1]
      exact tot _ (Ioc_subset_Ioc_right h.le)
  have n₀e : σi (σ n₀) = n₀ := left n₀ hn₀ le_rfl
  have tmap' : TimeMap D' M' M {n | (D' n).1 ∈ Ts'} (σ n₀) xs σi gi := by
    have key := timeMap_of (σ := σi) (n₀ := σ n₀) (xs := xs) (g := gi) H' H m₀'
      (by rw [n₀e]; exact hn₀) meet' (by rw [n₀e]; exact meet) (by rw [n₀e]; exact ce.symm)
      early' ?_ (by rw [n₀e]; exact gim) gic gie
    · exact key
    rintro z ⟨k, hk, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · have h' : (D' k).1 ≤ (D n₀).1 := h.trans_eq e₀
      refine ⟨σi k, inT' k hk h', Or.inl ?_⟩
      rw [(hσi k hk h').1]
      exact (tot _ (fun t ht => ⟨ht.1, ht.2.le.trans h'⟩)).symm
    · have h' : (D' k).1 ≤ (D n₀).1 := h.le.trans_eq e₀
      refine ⟨σi k, inT' k hk h', Or.inr ?_⟩
      rw [(hσi k hk h').1]
      exact (tot _ (Ioc_subset_Ioc_right h')).symm
  refine ⟨g, gi, ⟨H.P, H'.P, hn₀, m₀', meet, meet', H.splits hn₀ meet, H'.splits m₀' meet',
    H.start hn₀ meet, H'.start m₀' meet', H.cover, H'.cover, inv.bijOn maps maps',
    inv.symm.bijOn maps' maps, inv, tmap, tmap', ?_, ?_, ?_⟩⟩
  · intro τ hτ
    exact H.mono.injOn (sub (gim (gm hτ))) (sub hτ) (by rw [gie _ (gm hτ), ge _ hτ])
  · intro τ hτ
    exact H'.mono.injOn (sub' (gm (gim hτ))) (sub' hτ) (by rw [ge _ (gim hτ), gie _ hτ])
  · have h0 : (0:ℝ) ∈ Icc 0 (tmeet M n₀ xs) := ⟨le_rfl, tm.1.le⟩
    exact H'.mono.injOn (sub' (gm h0)) (sub' ⟨le_rfl, tm'.1.le⟩)
      (by rw [ge _ h0, H.zero, H'.zero])

/-! ### The loop of a bead as a segment of its strip -/

theorem overlapLoop_eq (M : Maps D A) (n : ℕ) (yL yR : ℝ) :
    overlapLoop (D n).2 yL yR = loopSet M n (fun s => if s = .right then yR else -yL) := by
  set xs : Side → ℝ := fun s => if s = .right then yR else -yL with hxs
  have e : Icc 0 π = (fun r : ℝ => r * π) '' Icc 0 1 := by
    rw [image_mul_right_Icc zero_le_one Real.pi_pos.le, zero_mul, one_mul]
  unfold loopSet overlapLoop
  rw [e, image_image]
  refine image_congr fun r hr => ?_
  have hθ : r * π ∈ Icc 0 π :=
    ⟨mul_nonneg hr.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hr.2⟩
  have ez : (1 - (r:ℂ)) * (yR:ℂ) + (r:ℂ) * (-(yL:ℂ) + π * Complex.I) =
      (line xs (r * π) : ℂ) + ((r * π : ℝ) : ℂ) * Complex.I := by
    have h1 : xs .right = yR := by simp [hxs]
    have h2 : xs .left = -yL := by simp [hxs]
    rw [line, h1, h2, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    push_cast
    ring
  have hz : (line xs (r * π) : ℂ) + ((r * π : ℝ) : ℂ) * Complex.I ∈ closure stripArea := by
    have h : stripArea = Complex.im ⁻¹' Ioo 0 π := rfl
    rw [h, Complex.closure_preimage_im, closure_Ioo Real.pi_pos.ne, mem_preimage]
    rwa [show ((line xs (r * π) : ℂ) + ((r * π : ℝ) : ℂ) * Complex.I).im = r * π by
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
        zero_add]]
  rw [ez, M.strip n _ hz, loopPt, clamp_eq hθ, stretchS_pt, stretch_exp hθ]

end IGBlueprint.Lib.N76_5Tail.Init
