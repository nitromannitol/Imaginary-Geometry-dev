import IGBlueprint.Lib.N78_Pockets
import IGBlueprint.Lib.N78_LastCore
import IGBlueprint.Lib.N78_LastTail
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N6_4Retime
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_2Chart
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Pockets

/-!
# Node 78.2: the pockets below an entrance determine the path up to it

Two logarithmic legs `β` below `γ`, and a moving path `χ` between them.  The pockets are the
Jordan domains between consecutive common points of the two legs.  A path between the legs
passes every common point, in the order of the legs, so its trace up to a common point is
determined by its pieces in the pockets before that point.
-/

noncomputable section

open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N78_Determine

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N77_4 (Cross extPath uc)
open IGBlueprint.Lib.N78_LastChamber (Held Path)
open IGBlueprint.Lib.N78_Pockets
open Complex (I)

/-! ## the two legs against the sides of a line -/

section Lines

variable {m H y h h' : ℝ} {x b c : ℝ → ℂ}

theorem quad_up (hm : 0 < m) (hx : Cross m y x) {z : ℂ} (zr : z.re < 0) (zi : y < z.im) :
    z ∈ upSet (extPath x) := by
  refine (hx.properLine hm).mem_upSet_of_ray fun s _ r => ?_
  have re : (z + (s : ℂ) * I).re < 0 := by simpa using zr
  have := N78_LastChamber.middle_left hx r re
  simp at this
  linarith

theorem quad_down (hm : 0 < m) (hx : Cross m y x) {z : ℂ} (zr : z.re < 0) (zi : z.im < y) :
    z ∈ downSet (extPath x) := by
  refine (hx.properLine hm).mem_downSet_of_ray fun s _ r => ?_
  have re : (z - (s : ℂ) * I).re < 0 := by simpa using zr
  have := N78_LastChamber.middle_left hx r re
  simp at this
  linarith

private theorem ends (hm : 0 < m) (x0 : Path m y h x) (b0 : Path m H h' b)
    {S : Set ℝ} (hS : b '' Icc 0 1 ⊆ (fun t : ℝ => (t : ℂ) * I) '' S ∪ x '' Icc 0 1) :
    b 0 = (H : ℂ) * I ∧ b 1 = x 1 := by
  refine ⟨b0.zero, ?_⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hS (mem_image_of_mem b one) with ⟨t, -, e⟩ | ⟨t, ht, e⟩
  · have := b0.one
    rw [← e] at this
    simp at this
    linarith
  · have r : (x t).re = m := by rw [e, b0.one]
    rw [← e, x0.far t ht r]

/-- A leg that starts above a line and runs on it or on the imaginary axis lies above it. -/
theorem below_start (hm : 0 < m) (x0 : Path m y h x) (b0 : Path m H h' b) (le : y ≤ H)
    (hS : b '' Icc 0 1 ⊆ (fun t : ℝ => (t : ℂ) * I) '' Icc y H ∪ x '' Icc 0 1) :
    Below (extPath x) (extPath b) := by
  have L := x0.toCross.properLine hm
  have onx : range (extPath x) ⊆ closure (upSet (extPath x)) :=
    fun z hz => (L.subset_closure_sides hz).1
  obtain ⟨e0, e1⟩ := ends hm x0 b0 hS
  refine N29_5Fin.below_of_up L (b0.toCross.properLine hm) fun z hz => ?_
  rcases N77_4.mem_range_extPath.1 hz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [e0]
    rcases hs.lt_or_eq with neg | rfl
    · rcases le.lt_or_eq with lt | rfl
      · exact subset_closure (quad_up hm x0.toCross (by simpa using neg) (by simpa using lt))
      · exact onx (N78_LastChamber.middle_ray hm x0.toCross (by simpa using hs) (by simp))
    · exact N78_LastChamber.seg_up hm x0.toCross (by simp) (by simpa using le)
  · rcases hS (mem_image_of_mem b ht) with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
    · rw [← e]
      exact N78_LastChamber.seg_up hm x0.toCross (by simp) (by simpa using hu.1)
    · rw [← e]
      exact onx (N77_4.mem_range_extPath.2 (Or.inr (Or.inl (mem_image_of_mem x hu))))
  · rw [e1]
    exact onx (N77_4.mem_range_extPath.2 (Or.inr (Or.inr ⟨s, hs, rfl⟩)))

/-- The mirror statement. -/
theorem above_start (hm : 0 < m) (x0 : Path m y h x) (b0 : Path m H h' b) (le : H ≤ y)
    (hS : b '' Icc 0 1 ⊆ (fun t : ℝ => (t : ℂ) * I) '' Icc H y ∪ x '' Icc 0 1) :
    Below (extPath b) (extPath x) := by
  have L := x0.toCross.properLine hm
  have onx : range (extPath x) ⊆ closure (downSet (extPath x)) :=
    fun z hz => (L.subset_closure_sides hz).2
  obtain ⟨e0, e1⟩ := ends hm x0 b0 hS
  refine N29_5Fin.below_of_down (b0.toCross.properLine hm) L fun z hz => ?_
  rcases N77_4.mem_range_extPath.1 hz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [e0]
    rcases hs.lt_or_eq with neg | rfl
    · rcases le.lt_or_eq with lt | rfl
      · exact subset_closure (quad_down hm x0.toCross (by simpa using neg) (by simpa using lt))
      · exact onx (N78_LastChamber.middle_ray hm x0.toCross (by simpa using hs) (by simp))
    · exact N78_LastChamber.seg_down hm x0.toCross (by simp) (by simpa using le)
  · rcases hS (mem_image_of_mem b ht) with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
    · rw [← e]
      exact N78_LastChamber.seg_down hm x0.toCross (by simp) (by simpa using hu.2)
    · rw [← e]
      exact onx (N77_4.mem_range_extPath.2 (Or.inr (Or.inl (mem_image_of_mem x hu))))
  · rw [e1]
    exact onx (N77_4.mem_range_extPath.2 (Or.inr (Or.inr ⟨s, hs, rfl⟩)))

/-- The line of a leg depends on the leg only through its image. -/
theorem range_eq (b0 : Path m H h b) (c0 : Path m H h' c) (e : b '' Icc 0 1 = c '' Icc 0 1) :
    range (extPath b) = range (extPath c) := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e1 : b 1 = c 1 := by
    have : b 1 ∈ c '' Icc 0 1 := e ▸ mem_image_of_mem b one
    obtain ⟨t, ht, et⟩ := this
    have r : (c t).re = m := by rw [et, b0.one]
    rw [← et, c0.far t ht r]
  have e0 : b 0 = c 0 := by rw [b0.zero, c0.zero]
  ext z
  rw [N77_4.mem_range_extPath, N77_4.mem_range_extPath, e, e0, e1]

/-- The real part along the line of a leg. -/
theorem re_ext {σ : ℝ} {u : ℝ → ℂ} (hu : Cross m σ u) :
    (∀ t < 0, (extPath u t).re = t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (extPath u t).re ∈ Icc 0 m) ∧
      ∀ t, 1 < t → (extPath u t).re = m + (t - 1) := by
  refine ⟨fun t ht => hu.re_left ht.le, fun t ht => ?_, fun t ht => ?_⟩
  · rw [N77_4.extPath_mid _ ht]
    exact hu.re t ht
  · have : extPath u t = u 1 + ((t - 1 : ℝ) : ℂ) := by
      rw [N77_4.extPath, min_eq_left ht.le, max_eq_right zero_le_one,
        min_eq_right (zero_le_one.trans ht.le), max_eq_left (by linarith), zero_add]
    rw [this]
    simp [hu.one]

theorem param_mem {σ : ℝ} {u : ℝ → ℂ} (hm : 0 < m) (hu : Cross m σ u) {t : ℝ}
    (lo : 0 ≤ (extPath u t).re) (hi : (extPath u t).re ≤ m) : t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨l, -, r⟩ := re_ext hu
  refine ⟨not_lt.1 fun c => ?_, not_lt.1 fun c => ?_⟩
  · rw [l t c] at lo
    linarith
  · rw [r t c] at hi
    linarith

end Lines

/-- A common point of the two legs lies on every line between them. -/
theorem on_line {β γ χ : ℝ → ℂ} (hβ : ProperLine β) (hγ : ProperLine γ) (hχ : ProperLine χ)
    (a : Below β χ) (b : Below χ γ) {s r : ℝ} (e : β s = γ r) : β s ∈ range χ := by
  refine mem_range_of_closures hχ ?_ ?_
  · rw [e]
    exact closure_mono b.2 (hγ.subset_closure_sides (mem_range_self r)).1
  · exact closure_mono a.1 (hβ.subset_closure_sides (mem_range_self s)).2

/-! ## cuts of a simple curve -/

section Cuts

variable {m σ : ℝ} {B : Curve}

theorem run_pt (B0 : Held m σ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : B.run t = pt (uc B t) :=
  B0.run ht

theorem first_eq (hB : B.Simple) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : Sph} (e : B.run t = p) :
    B.firstTime {p} = t := by
  have : insert (1 : ℝ) {s | s ∈ unitInterval ∧ B.run s ∈ ({p} : Set Sph)} = {1, t} := by
    ext s
    constructor
    · rintro (rfl | ⟨hs, es⟩)
      · exact Or.inl rfl
      · exact Or.inr (hB hs ht (es.trans e.symm))
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨ht, e⟩
  unfold Curve.firstTime
  rw [this, csInf_pair]
  exact min_eq_right ht.2

end Cuts

/-! ## the determination -/

section Determine

variable {m H h h' : ℝ} {b c : ℝ → ℂ} {B B' : Curve}

/-- A moving path between the two legs. -/
structure Between (m H : ℝ) (b c : ℝ → ℂ) (B : Curve) : Prop where
  held : Held m H B
  low : Below (extPath b) (extPath (uc B))
  high : Below (extPath (uc B)) (extPath c)

/-- The pockets before the parameter `s` of the lower leg. -/
def Pocket (b c : ℝ → ℂ) (s q1 q2 r1 r2 : ℝ) : Prop :=
  0 ≤ q1 ∧ q2 ≤ s ∧ N78_Pockets.Lens (extPath b) (extPath c) q1 q2 r1 r2

private theorem same_time (hm : 0 < m) (b0 : Path m H h b) (W : Between m H b c B)
    {s t : ℝ} (e : extPath b s = extPath (uc B) t) {s' t' : ℝ}
    (e' : extPath b s' = extPath (uc B) t') : s < s' ↔ t < t' :=
  order_iff (b0.toCross.properLine hm) ((W.held.cross hm).properLine hm) W.low e e'

private theorem start_line (b0 : Path m H h b) (W : Between m H b c B) (hm : 0 < m) :
    extPath b 0 = extPath (uc B) 0 := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [N77_4.extPath_mid _ z, N77_4.extPath_mid _ z, b0.zero, (W.held.cross hm).zero]

/-- The time at which a path between the legs passes a common point before `s`. -/
private theorem contact_time (hm : 0 < m) (b0 : Path m H h b) (c0 : Path m H h' c)
    (W : Between m H b c B) {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (e : extPath b s = extPath c r) :
    ∃ t ∈ Icc (0 : ℝ) 1, extPath (uc B) t = extPath b s := by
  obtain ⟨t, et⟩ := on_line (b0.toCross.properLine hm) (c0.toCross.properLine hm)
    ((W.held.cross hm).properLine hm) W.low W.high e
  have re := (re_ext b0.toCross).2.1 s hs
  exact ⟨t, param_mem hm (W.held.cross hm) (et ▸ re.1) (et ▸ re.2), et⟩

private theorem step (hm : 0 < m) (b0 : Path m H h b) (c0 : Path m H h' c)
    (W : Between m H b c B) (W' : Between m H b c B') {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (e : extPath b s = extPath c r)
    (same : ∀ q1 q2 r1 r2, Pocket b c s q1 q2 r1 r2 →
      B.between (pt (extPath b q1)) (pt (extPath b q2)) =
        B'.between (pt (extPath b q1)) (pt (extPath b q2)))
    {tm tm' : ℝ} (htm : tm ∈ Icc (0 : ℝ) 1) (htm' : tm' ∈ Icc (0 : ℝ) 1)
    (em : extPath (uc B) tm = extPath b s) (em' : extPath (uc B') tm' = extPath b s) :
    ∀ t ∈ Icc (0 : ℝ) tm, ∃ t' ∈ Icc (0 : ℝ) tm', extPath (uc B') t' = extPath (uc B) t := by
  intro t ht
  have Lb := b0.toCross.properLine hm
  have Lc := c0.toCross.properLine hm
  have Lx := (W.held.cross hm).properLine hm
  have s0 := start_line b0 W hm
  have s0' := start_line b0 W' hm
  have zero : extPath b 0 = extPath c 0 := by
    have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    rw [N77_4.extPath_mid _ z, N77_4.extPath_mid _ z, b0.zero, c0.zero]
  -- times of the legs and of `B` correspond
  have le_of : ∀ {q t : ℝ}, extPath b q = extPath (uc B) t → t ∈ Icc (0 : ℝ) tm → q ∈ Icc 0 s := by
    intro q t eq ht
    refine ⟨not_lt.1 fun d => ?_, not_lt.1 fun d => ?_⟩
    · exact absurd ((same_time hm b0 W eq s0).1 d) (not_lt.2 ht.1)
    · exact absurd ((same_time hm b0 W em.symm eq).1 d) (not_lt.2 ht.2)
  have le_to : ∀ {q t' : ℝ}, extPath b q = extPath (uc B') t' → q ∈ Icc 0 s → t' ∈ Icc 0 tm' := by
    intro q t' eq hq
    refine ⟨not_lt.1 fun d => ?_, not_lt.1 fun d => ?_⟩
    · exact absurd ((same_time hm b0 W' eq s0').2 d) (not_lt.2 hq.1)
    · exact absurd ((same_time hm b0 W' em'.symm eq).2 d) (not_lt.2 hq.2)
  -- the common points of the legs, as times of `B`
  set K : Set ℝ := {u | extPath (uc B) u ∈ range (extPath b) ∩ range (extPath c)} with hK
  have Kc : IsClosed K :=
    ((isClosedMap_of Lb).isClosed_range.inter (isClosedMap_of Lc).isClosed_range).preimage Lx.cont
  have K0 : (0 : ℝ) ∈ K := by
    show extPath (uc B) 0 ∈ range (extPath b) ∩ range (extPath c)
    exact ⟨⟨0, s0⟩, ⟨0, zero.symm.trans s0⟩⟩
  have Km : tm ∈ K := by
    show extPath (uc B) tm ∈ range (extPath b) ∩ range (extPath c)
    rw [em]
    exact ⟨mem_range_self _, ⟨r, e.symm⟩⟩
  by_cases contact : t ∈ K
  · obtain ⟨q, eq⟩ := contact.1
    obtain ⟨p, ep⟩ := contact.2
    have hq := le_of eq ht
    obtain ⟨t', -, et'⟩ := contact_time hm b0 c0 W' ⟨hq.1, hq.2.trans hs.2⟩ (eq.trans ep.symm)
    exact ⟨t', le_to et'.symm hq, et'.trans eq⟩
  · have n1 : (K ∩ Icc 0 t).Nonempty := ⟨0, K0, left_mem_Icc.2 ht.1⟩
    have n2 : (K ∩ Icc t tm).Nonempty := ⟨tm, Km, right_mem_Icc.2 ht.2⟩
    have b1 : BddAbove (K ∩ Icc 0 t) := ⟨t, fun u hu => hu.2.2⟩
    have b2 : BddBelow (K ∩ Icc t tm) := ⟨t, fun u hu => hu.2.1⟩
    set t1 := sSup (K ∩ Icc 0 t) with ht1
    set t2 := sInf (K ∩ Icc t tm) with ht2
    have m1 : t1 ∈ K ∩ Icc 0 t := (Kc.inter isClosed_Icc).csSup_mem n1 b1
    have m2 : t2 ∈ K ∩ Icc t tm := (Kc.inter isClosed_Icc).csInf_mem n2 b2
    have l1 : t1 < t := lt_of_le_of_ne m1.2.2 fun d => contact (d ▸ m1.1)
    have l2 : t < t2 := lt_of_le_of_ne m2.2.1 fun d => contact (d ▸ m2.1)
    obtain ⟨q1, e1⟩ := m1.1.1
    obtain ⟨p1, f1⟩ := m1.1.2
    obtain ⟨q2, e2⟩ := m2.1.1
    obtain ⟨p2, f2⟩ := m2.1.2
    have h1 := le_of e1 ⟨m1.2.1, l1.le.trans ht.2⟩
    have h2 := le_of e2 ⟨ht.1.trans l2.le, m2.2.2⟩
    have lt : q1 < q2 := (same_time hm b0 W e1 e2).2 (l1.trans l2)
    have lens : N78_Pockets.Lens (extPath b) (extPath c) q1 q2 p1 p2 := by
      refine ⟨Lb, Lc, W.low.trans W.high, e1.trans f1.symm, e2.trans f2.symm, lt, ?_⟩
      rintro q hq ⟨p, ep⟩
      obtain ⟨u, eu⟩ := on_line Lb Lc Lx W.low W.high ep.symm
      have u1 : t1 < u := (same_time hm b0 W e1 eu.symm).1 hq.1
      have u2 : u < t2 := (same_time hm b0 W eu.symm e2).1 hq.2
      have uK : u ∈ K := by
        show extPath (uc B) u ∈ range (extPath b) ∩ range (extPath c)
        rw [eu]
        exact ⟨mem_range_self _, ⟨p, ep⟩⟩
      rcases le_or_gt u t with d | d
      · exact absurd (le_csSup b1 ⟨uK, (m1.2.1.trans u1.le), d⟩) (not_le.2 u1)
      · exact absurd (csInf_le b2 ⟨uK, d.le, u2.le.trans m2.2.2⟩) (not_le.2 u2)
    have piece := same q1 q2 p1 p2 ⟨h1.1, h2.2, lens⟩
    have i1 : t1 ∈ Icc (0 : ℝ) 1 := ⟨m1.2.1, l1.le.trans (ht.2.trans htm.2)⟩
    have i2 : t2 ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans l2.le, m2.2.2.trans htm.2⟩
    obtain ⟨t1', j1, g1⟩ := contact_time hm b0 c0 W' ⟨h1.1, h1.2.trans hs.2⟩
      (e1.trans f1.symm)
    obtain ⟨t2', j2, g2⟩ := contact_time hm b0 c0 W' ⟨h2.1, h2.2.trans hs.2⟩
      (e2.trans f2.symm)
    have lt' : t1' < t2' := (same_time hm b0 W' g1.symm g2.symm).1 lt
    have run : ∀ (C : Curve) (V : Between m H b c C) (q u : ℝ), u ∈ Icc (0 : ℝ) 1 →
        extPath (uc C) u = extPath b q → C.firstTime {pt (extPath b q)} = u := by
      intro C V q u hu eq
      refine first_eq V.held.simple hu ?_
      rw [V.held.run hu, ← N77_4.extPath_mid (uc C) hu, eq]
    unfold Curve.between at piece
    rw [run B W q1 t1 i1 e1.symm, run B W q2 t2 i2 e2.symm, run B' W' q1 t1' j1 g1,
      run B' W' q2 t2' j2 g2] at piece
    have traces := congrArg Curve.trace piece
    rw [N15_1.trace_part B i1.1 (l1.trans l2).le i2.2,
      N15_1.trace_part B' j1.1 lt'.le j2.2] at traces
    have mem : B.run t ∈ B.run '' Icc t1 t2 := mem_image_of_mem _ ⟨l1.le, l2.le⟩
    rw [traces] at mem
    obtain ⟨t', ht', et'⟩ := mem
    have i : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans htm.2⟩
    have i' : t' ∈ Icc (0 : ℝ) 1 := ⟨j1.1.trans ht'.1, ht'.2.trans j2.2⟩
    refine ⟨t', ⟨i'.1, ht'.2.trans ?_⟩, ?_⟩
    · exact (le_to g2.symm h2).2
    · rw [N77_4.extPath_mid _ i', N77_4.extPath_mid _ i]
      rw [W'.held.run i', W.held.run i] at et'
      exact OnePoint.coe_injective et'

/-- Two paths between the legs with the same pieces in the pockets before a common point of
the legs have the same initial record up to that point. -/
theorem through_eq (hm : 0 < m) (b0 : Path m H h b) (c0 : Path m H h' c)
    (W : Between m H b c B) (W' : Between m H b c B') {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (e : extPath b s = extPath c r)
    (same : ∀ q1 q2 r1 r2, Pocket b c s q1 q2 r1 r2 →
      B.between (pt (extPath b q1)) (pt (extPath b q2)) =
        B'.between (pt (extPath b q1)) (pt (extPath b q2))) :
    B.through {pt (extPath b s)} = B'.through {pt (extPath b s)} := by
  obtain ⟨tm, htm, em⟩ := contact_time hm b0 c0 W hs e
  obtain ⟨tm', htm', em'⟩ := contact_time hm b0 c0 W' hs e
  have first : ∀ (C : Curve) (V : Between m H b c C) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      extPath (uc C) u = extPath b s → C.firstTime {pt (extPath b s)} = u := by
    intro C V u hu eq
    refine first_eq V.held.simple hu ?_
    rw [V.held.run hu, ← N77_4.extPath_mid (uc C) hu, eq]
  unfold Curve.through
  rw [first B W tm htm em, first B' W' tm' htm' em']
  have start : B.run 0 = B'.run 0 := W.held.start.trans W'.held.start.symm
  have z0 : tm = 0 ↔ s = 0 := by
    have a := same_time hm b0 W em.symm (start_line b0 W hm)
    have a' := same_time hm b0 W (start_line b0 W hm) em.symm
    constructor <;> intro d
    · exact le_antisymm (not_lt.1 fun k => by linarith [a'.1 k]) hs.1
    · exact le_antisymm (not_lt.1 fun k => by linarith [a'.2 k]) htm.1
  have z0' : tm' = 0 ↔ s = 0 := by
    have a' := same_time hm b0 W' (start_line b0 W' hm) em'.symm
    constructor <;> intro d
    · exact le_antisymm (not_lt.1 fun k => by linarith [a'.1 k]) hs.1
    · exact le_antisymm (not_lt.1 fun k => by linarith [a'.2 k]) htm'.1
  rcases htm.1.lt_or_eq with pos | zero
  swap
  · have s0 : s = 0 := z0.1 zero.symm
    rw [← zero, z0'.2 s0]
    unfold Curve.part
    simp only [sub_self, zero_mul, add_zero, start]
  have pos' : 0 < tm' :=
    lt_of_le_of_ne htm'.1 fun d => pos.ne' (z0.2 (z0'.1 d.symm))
  have sub : ∀ (C C' : Curve) (V : Between m H b c C) (V' : Between m H b c C') (u u' : ℝ),
      0 < u → u ∈ Icc (0 : ℝ) 1 → 0 < u' → u' ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) u, ∃ t' ∈ Icc (0 : ℝ) u', extPath (uc C') t' = extPath (uc C) t) →
      (C.part 0 u).trace ⊆ (C'.part 0 u').trace := by
    intro C C' V V' u u' p hu p' hu' k
    rw [N15_1.trace_part C le_rfl p.le hu.2, N15_1.trace_part C' le_rfl p'.le hu'.2]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', et'⟩ := k t ht
    have i : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hu.2⟩
    have i' : t' ∈ Icc (0 : ℝ) 1 := ⟨ht'.1, ht'.2.trans hu'.2⟩
    refine ⟨t', ht', ?_⟩
    rw [V'.held.run i', V.held.run i, ← N77_4.extPath_mid (uc C') i',
      ← N77_4.extPath_mid (uc C) i, et']
  refine N6_4.eq_of_trace (N4_5B.simple_part W.held.simple le_rfl pos htm.2)
    (N4_5B.simple_part W'.held.simple le_rfl pos' htm'.2) ?_ ?_ ?_
  · refine Subset.antisymm ?_ ?_
    · exact sub B B' W W' tm tm' pos htm pos' htm'
        (step hm b0 c0 W W' hs e same htm htm' em em')
    · exact sub B' B W' W tm' tm pos' htm' pos htm
        (step hm b0 c0 W' W hs e (fun q1 q2 r1 r2 p => (same q1 q2 r1 r2 p).symm) htm' htm em' em)
  · rw [N1_1J.part_start, N1_1J.part_start, start]
  · rw [N1_1J.part_finish, N1_1J.part_finish, W.held.run htm, W'.held.run htm',
      ← N77_4.extPath_mid (uc B) htm, ← N77_4.extPath_mid (uc B') htm', em, em']

end Determine

/-! ## a pocket is a chamber -/

section Chamber

variable {m H h h' : ℝ} {b c : ℝ → ℂ}

theorem isRegion_image {U : Set ℂ} (o : IsOpen U) (p : IsPreconnected U) (n : U.Nonempty) :
    IsRegion (pt '' U) :=
  ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ o,
    ⟨n.image _, p.image _ OnePoint.continuous_coe.continuousOn⟩⟩

/-- A Jordan domain with two marked boundary points has a strip chart. -/
theorem jordan_chart {J : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J) {x y : ℂ}
    (hx : x ∈ J) (hy : y ∈ J) (ne : x ≠ y) (o : IsOpen (InteractingSLE.WangWu.jordanIn J))
    (p : IsPreconnected (InteractingSLE.WangWu.jordanIn J))
    (n : (InteractingSLE.WangWu.jordanIn J).Nonempty) :
    ∃ f, StripChart f (pt '' InteractingSLE.WangWu.jordanIn J) (pt x) (pt y) := by
  obtain ⟨F, cont, inj, img, f0, f1, conf⟩ := N25_6.exists_two_ended_jordan_chart hJ hx hy ne
  obtain ⟨diff, bij⟩ : DifferentiableOn ℂ (localCoord F) H ∧
      BijOn (localCoord F) H (InteractingSLE.WangWu.jordanIn J) := conf
  have finite : ∀ z : ℂ, pt z ∈ half → F (pt z) = pt (localCoord F z) := by
    intro z hz
    have : F (pt z) ∈ F '' closure half := mem_image_of_mem F (subset_closure hz)
    rw [img] at this
    obtain ⟨w, -, e⟩ := this
    show F (pt z) = pt (value (F (pt z)))
    rw [← e]
    rfl
  have mem_half : ∀ z : ℂ, pt z ∈ half ↔ z ∈ QuantumZipper.H := by
    intro z
    constructor
    · rintro ⟨w, hw, e⟩
      exact OnePoint.coe_injective e ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩
  have maps : BijOn F half (pt '' InteractingSLE.WangWu.jordanIn J) := by
    refine ⟨?_, inj.mono subset_closure, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz' : pt z ∈ half := ⟨z, hz, rfl⟩
      show F (pt z) ∈ _
      rw [finite z hz']
      exact mem_image_of_mem _ (bij.mapsTo hz)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := bij.surjOn hw
      have hz' : pt z ∈ half := ⟨z, hz, rfl⟩
      exact ⟨pt z, hz', by rw [finite z hz', e]⟩
  refine ⟨F, ⟨⟨⟨N1_2.isRegion_half, isRegion_image o p n, maps, cont.mono subset_closure,
    fun z hz _ => ?_⟩, cont⟩, f0, f1⟩, inj⟩
  have hz' := (mem_half z).1 hz
  have oH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  exact (diff z hz').differentiableAt (oH.mem_nhds hz')

/-- The chamber bounded by one pocket. -/
def chamber (b c : ℝ → ℂ) (q1 q2 r1 r2 : ℝ) : Chamber :=
  ⟨pt '' N78_Pockets.Lens.body (extPath b) (extPath c) q1 q2 r1 r2, pt (extPath b q1), pt (extPath b q2)⟩

/-- What the root needs of a pocket below a common point short of the far edge. -/
structure Facts (m : ℝ) (b c : ℝ → ℂ) (q1 q2 r1 r2 : ℝ) : Prop where
  comp : IsComp (pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)))
    (chamber b c q1 q2 r1 r2).U
  chart : ∃ f, StripChart f (chamber b c q1 q2 r1 r2).U (chamber b c q1 q2 r1 r2).enter
    (chamber b c q1 q2 r1 r2).leave
  enter : (chamber b c q1 q2 r1 r2).enter ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1)
  leave : (chamber b c q1 q2 r1 r2).leave ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1)
  far : Disjoint (closure (chamber b c q1 q2 r1 r2).U) (pt '' {z : ℂ | z.re = m})
  above : N78_Pockets.Lens.body (extPath b) (extPath c) q1 q2 r1 r2 ⊆ upSet (extPath b)
  below : N78_Pockets.Lens.body (extPath b) (extPath c) q1 q2 r1 r2 ⊆ downSet (extPath c)

theorem facts (hm : 0 < m) (b0 : Path m H h b) (c0 : Path m H h' c) {s q1 q2 r1 r2 : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (short : (extPath b s).re < m)
    (P : Pocket b c s q1 q2 r1 r2) : Facts m b c q1 q2 r1 r2 := by
  obtain ⟨p0, ps, L⟩ := P
  set β := extPath b with hβ
  set γ := extPath c with hγ
  have q1s : q1 ∈ Icc (0 : ℝ) 1 := ⟨p0, L.lt.le.trans (ps.trans hs.2)⟩
  have q2s : q2 ∈ Icc (0 : ℝ) 1 := ⟨p0.trans L.lt.le, ps.trans hs.2⟩
  have reb := (re_ext b0.toCross)
  have rec' := (re_ext c0.toCross)
  have rmem : ∀ r q : ℝ, β q = γ r → q ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 := by
    intro r q e hq
    have := reb.2.1 q hq
    rw [← hβ, e] at this
    exact param_mem hm c0.toCross this.1 this.2
  have r1s := rmem r1 q1 L.fst q1s
  have r2s := rmem r2 q2 L.snd q2s
  -- only the last time of a leg reaches the far edge
  have sm : s < 1 := lt_of_le_of_ne hs.2 fun d => by
    have : (β s).re = m := by
      rw [d, hβ, N77_4.extPath_mid _ (right_mem_Icc.2 zero_le_one)]
      exact b0.one
    exact short.ne this
  have bs : ∀ t ∈ Icc (0 : ℝ) 1, t < 1 → (β t).re < m := by
    intro t ht lt
    rw [hβ, N77_4.extPath_mid _ ht]
    exact lt_of_le_of_ne (b0.re t ht).2 fun d => lt.ne (b0.far t ht d)
  have cs : ∀ r ∈ Icc (0 : ℝ) 1, r < 1 → (γ r).re < m := by
    intro r hr lt
    rw [hγ, N77_4.extPath_mid _ hr]
    exact lt_of_le_of_ne (c0.re r hr).2 fun d => lt.ne (c0.far r hr d)
  have q2m : q2 < 1 := ps.trans_lt sm
  have r2m : r2 < 1 := lt_of_le_of_ne r2s.2 fun d => by
    have a : (γ r2).re = m := by
      rw [d, hγ, N77_4.extPath_mid _ (right_mem_Icc.2 zero_le_one)]
      exact c0.one
    rw [← L.snd] at a
    exact (bs q2 q2s q2m).ne a
  have rimre : ∀ z ∈ rim β γ q1 q2 r1 r2, 0 ≤ z.re ∧ z.re < m := by
    rintro z (⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩)
    · have i : t ∈ Icc (0 : ℝ) 1 := ⟨p0.trans ht.1, ht.2.trans q2s.2⟩
      exact ⟨(reb.2.1 t i).1, bs t i (ht.2.trans_lt q2m)⟩
    · have i : r ∈ Icc (0 : ℝ) 1 := ⟨r1s.1.trans hr.1, hr.2.trans r2s.2⟩
      exact ⟨(rec'.2.1 r i).1, cs r i (hr.2.trans_lt r2m)⟩
  have compact : IsCompact (rim β γ q1 q2 r1 r2) :=
    (isCompact_Icc.image L.low.cont).union (isCompact_Icc.image L.high.cont)
  have ne : (rim β γ q1 q2 r1 r2).Nonempty :=
    ⟨β q1, Or.inl (mem_image_of_mem _ (left_mem_Icc.2 L.lt.le))⟩
  obtain ⟨zM, hzM, maxM⟩ := compact.exists_isMaxOn ne Complex.continuous_re.continuousOn
  have upper := L.re_le (M := zM.re) fun z hz => maxM hz
  have lower := L.le_re (M := 0) fun z hz => (rimre z hz).1
  set U := N78_Pockets.Lens.body β γ q1 q2 r1 r2 with hU
  have Uo := L.isOpen
  have Up := L.preconnected
  have Un := L.nonempty
  have ea : β q1 ∈ rim β γ q1 q2 r1 r2 := Or.inl (mem_image_of_mem _ (left_mem_Icc.2 L.lt.le))
  have eb : β q2 ∈ rim β γ q1 q2 r1 r2 := Or.inl (mem_image_of_mem _ (right_mem_Icc.2 L.lt.le))
  have diff : β q1 ≠ β q2 := fun d => L.lt.ne (L.low.inj d)
  have chartE : ∃ f, StripChart f (pt '' U) (pt (β q1)) (pt (β q2)) :=
    jordan_chart L.jordan ea eb diff Uo Up Un
  have cl : closure (pt '' U) ⊆ pt '' closure U := by
    obtain ⟨F, cont, -, img, -, -, -⟩ := N25_6.exists_two_ended_jordan_chart L.jordan ea eb diff
    have : IsCompact (pt '' closure U) := by
      rw [hU]
      show IsCompact (pt '' closure (InteractingSLE.WangWu.jordanIn (rim β γ q1 q2 r1 r2)))
      rw [← img]
      exact isClosed_closure.isCompact.image_of_continuousOn cont
    exact closure_minimal (image_mono subset_closure) this.isClosed
  have inside : U ⊆ {z : ℂ | z.re ∈ Ioo 0 m} := by
    intro z hz
    obtain ⟨d, dpos, ball⟩ := Metric.isOpen_iff.1 Uo z hz
    refine ⟨not_le.1 fun k => ?_, (upper z (subset_closure hz)).trans_lt (rimre _ hzM).2⟩
    have mem : z - ((d / 2 : ℝ) : ℂ) ∈ U := by
      refine ball ?_
      rw [mem_ball, dist_eq_norm]
      simp [abs_of_pos dpos]
      linarith
    have := lower _ (subset_closure mem)
    simp at this
    linarith
  have bb : b '' Icc 0 1 ⊆ range β := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, by rw [hβ, N77_4.extPath_mid _ ht]⟩
  have cc : c '' Icc 0 1 ⊆ range γ := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, by rw [hγ, N77_4.extPath_mid _ ht]⟩
  have rimsub : rim β γ q1 q2 r1 r2 ⊆ b '' Icc 0 1 ∪ c '' Icc 0 1 := by
    rintro z (⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩)
    · have i : t ∈ Icc (0 : ℝ) 1 := ⟨p0.trans ht.1, ht.2.trans q2s.2⟩
      exact Or.inl ⟨t, i, by rw [hβ, N77_4.extPath_mid _ i]⟩
    · have i : r ∈ Icc (0 : ℝ) 1 := ⟨r1s.1.trans hr.1, hr.2.trans r2s.2⟩
      exact Or.inr ⟨r, i, by rw [hγ, N77_4.extPath_mid _ i]⟩
  have at_b : ∀ q ∈ Icc (0 : ℝ) 1, pt (β q) ∈ pt '' (b '' Icc 0 1) := fun q hq =>
    mem_image_of_mem _ ⟨q, hq, by rw [hβ, N77_4.extPath_mid _ hq]⟩
  have at_c : ∀ q r : ℝ, β q = γ r → r ∈ Icc (0 : ℝ) 1 → pt (β q) ∈ pt '' (c '' Icc 0 1) := by
    intro q r e hr
    rw [e]
    exact mem_image_of_mem _ ⟨r, hr, by rw [hγ, N77_4.extPath_mid _ hr]⟩
  refine ⟨?_, chartE, ⟨at_b q1 q1s, at_c q1 r1 L.fst r1s⟩, ⟨at_b q2 q2s, at_c q2 r2 L.snd r2s⟩,
    ?_, L.above_low, L.below_high⟩
  · show IsComp _ (pt '' U)
    set A : Set Sph := pt '' {z : ℂ | z.re ∈ Ioo 0 m} \
      (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)) with hA
    have UA : pt '' U ⊆ A := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem _ (inside hz), ?_⟩
      rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
      · exact disjoint_left.1 L.off_low (OnePoint.coe_injective e ▸ bb hw) hz
      · exact disjoint_left.1 L.off_high (OnePoint.coe_injective e ▸ cc hw) hz
    obtain ⟨z, hz⟩ := Un.image pt
    refine ⟨z, UA hz, Subset.antisymm ?_ ?_⟩
    · exact (Up.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn hz UA
    · have pre : IsPreconnected (connectedComponentIn A z) := isPreconnected_connectedComponentIn
      have Vo : IsOpen (pt '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Uo
      refine pre.subset_left_of_subset_union Vo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) ?_
        ⟨z, mem_connectedComponentIn (UA hz), hz⟩
      intro w hw
      have wA := connectedComponentIn_subset A z hw
      by_cases k : w ∈ closure (pt '' U)
      · obtain ⟨v, hv, rfl⟩ := cl k
        rw [closure_eq_interior_union_frontier, Uo.interior_eq, L.frontier_eq] at hv
        rcases hv with hv | hv
        · exact Or.inl (mem_image_of_mem _ hv)
        · rcases rimsub hv with d | d
          · exact absurd (Or.inl (mem_image_of_mem _ d)) wA.2
          · exact absurd (Or.inr (mem_image_of_mem _ d)) wA.2
      · exact Or.inr k
  · show Disjoint (closure (pt '' U)) _
    rw [disjoint_left]
    rintro w hw ⟨v, hv, rfl⟩
    obtain ⟨v', hv', e⟩ := cl hw
    rw [OnePoint.coe_injective e] at hv'
    have := (upper v hv').trans_lt (rimre _ hzM).2
    exact this.ne hv

end Chamber

/-! ## equal laws of the pieces give equal laws of the record -/

section Law

/-- If on a set of full measure the value of `T` is determined by the value of `P`, two
laws with the same image under `P` have the same image under `T`. -/
theorem map_determined {Ω Y Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSpace Z] {P : Ω → Y} {T : Ω → Z} (mP : Measurable P)
    (mT : Measurable T) {G : Set Ω} (mG : MeasurableSet G) (det : ∀ x ∈ G, ∀ y ∈ G, P x = P y → T x = T y)
    {ν ν' : Measure Ω} (n : ν Gᶜ = 0) (n' : ν' Gᶜ = 0) (e : ν.map P = ν'.map P) :
    ν.map T = ν'.map T := by
  ext A mA
  rw [Measure.map_apply mT mA, Measure.map_apply mT mA]
  have s1 := (mG.inter (mT mA)).analyticSet_image mP
  have s2 := (mG.inter (mT mA.compl)).analyticSet_image mP
  have dis : Disjoint (P '' (G ∩ T ⁻¹' A)) (P '' (G ∩ T ⁻¹' Aᶜ)) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, exy⟩
    have := det y hy.1 x hx.1 exy
    exact hy.2 (show T y ∈ A from this ▸ hx.2)
  obtain ⟨W, sub, out, mW⟩ := s1.measurablySeparable s2 dis
  have key : ∀ μ : Measure Ω, μ Gᶜ = 0 → μ (T ⁻¹' A) = μ.map P W := by
    intro μ z
    have ae : ∀ᵐ x ∂μ, x ∈ G := z
    rw [Measure.map_apply mP mW]
    refine measure_congr ?_
    filter_upwards [ae] with x hx
    refine propext ⟨fun k => sub (mem_image_of_mem P ⟨hx, k⟩), fun k => ?_⟩
    by_contra c
    exact disjoint_left.1 out (mem_image_of_mem P ⟨hx, c⟩) k
  rw [key ν n, key ν' n', e]

/-- The same, the image under `P` being a family of independent variables with given laws. -/
theorem map_determined_indep {Ω ι Y Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Countable ι] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] {P : ι → Ω → Y} {T : Ω → Z} (mP : ∀ i, Measurable (P i))
    (mT : Measurable T) {G : Set Ω} (mG : MeasurableSet G)
    (det : ∀ x ∈ G, ∀ y ∈ G, (∀ i, P i x = P i y) → T x = T y)
    {ν ν' : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (n : ν Gᶜ = 0) (n' : ν' Gᶜ = 0) (ind : iIndepFun P ν) (ind' : iIndepFun P ν')
    (marg : ∀ i, ν.map (P i) = ν'.map (P i)) : ν.map T = ν'.map T := by
  refine map_determined (P := fun x i => P i x) (measurable_pi_iff.2 mP) mT mG
    (fun x hx y hy k => det x hx y hy fun i => congrFun k i) n n' ?_
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map mP).1 ind,
    (iIndepFun_iff_map_fun_eq_infinitePi_map mP).1 ind']
  simp only [marg]

end Law

end IGBlueprint.Lib.N78_Determine
