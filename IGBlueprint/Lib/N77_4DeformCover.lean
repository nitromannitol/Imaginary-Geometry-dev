import IGBlueprint.Lib.N77_4DeformSqueeze
import IGBlueprint.Lib.N77_4DeformCurve

/-! Node 77.4, second clause of the deformation: countably many pairs of ribbons serve every crossing
pair at level zero. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N77_4Band renaming Wall → BWall, Lt → BLt, Line → BLine, between → bBetween,
  lineOf → bLineOf, line_of → bLine_of, ribbon → bRibbon, Tube → BTube, Band → BBand, flanks → bFlanks

namespace IGBlueprint.Lib.N77_4

open IGBlueprint

variable {m : ℝ} {f g h k : ℝ → ℂ} {z : ℂ}

/-! ### Curves and planar crossings -/

theorem lineOf_eq (c : Curve) : bLineOf c = extPath (uc c) := by
  funext t
  unfold bLineOf
  split_ifs with h0 h1
  · rw [extPath_left _ h0.le]
    rfl
  · rw [extPath_mid _ ⟨not_lt.1 h0, h1⟩]
    rfl
  · rw [extPath_right _ (not_le.1 h1).le]
    first
      | rfl
      | (push_cast; rfl)

theorem band_pole {y0 y1 : ℝ} {c : Curve} (C : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 c) :
    pole ∉ c.trace := by
  rintro ⟨t, ht, e⟩
  rcases eq_or_lt_of_le ht.1 with a | a
  · rw [← a, show c.run 0 = c.start from rfl, C.start] at e
    exact OnePoint.coe_ne_infty _ e
  rcases eq_or_lt_of_le ht.2 with b | b
  · rw [b, show c.run 1 = c.finish from rfl, C.finish] at e
    exact OnePoint.coe_ne_infty _ e
  obtain ⟨w, -, hw⟩ := C.inside ⟨t, ⟨a, b⟩, rfl⟩
  rw [e] at hw
  exact OnePoint.coe_ne_infty _ hw

theorem band_value {y0 y1 : ℝ} {c : Curve} (C : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 c) :
    uc c 0 = (y0 : ℂ) * I ∧ uc c 1 = (m : ℂ) + (y1 : ℂ) * I ∧
      ∀ t ∈ Ioo (0:ℝ) 1, (uc c t).re ∈ Ioo 0 m := by
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · show value c.start = _
    rw [C.start]
    rfl
  · show value c.finish = _
    rw [C.finish]
    rfl
  · obtain ⟨w, hw, e⟩ := C.inside ⟨t, ht, rfl⟩
    have : uc c t = w := by
      show value (c.run t) = w
      rw [← e]
      rfl
    rw [this]
    exact hw

theorem band_re {y0 y1 : ℝ} {c : Curve} (hm : 0 < m) (C : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 c) :
    ∀ t ∈ Icc (0:ℝ) 1, (uc c t).re ∈ Icc 0 m := by
  intro t ht
  obtain ⟨v0, v1, inner⟩ := band_value C
  rcases eq_or_lt_of_le ht.1 with a | a
  · rw [← a, v0]
    simp [hm.le]
  rcases eq_or_lt_of_le ht.2 with b | b
  · rw [b, v1]
    simp [hm.le]
  exact Ioo_subset_Icc_self (inner t ⟨a, b⟩)

theorem band_cross {y0 y1 : ℝ} {c : Curve} (hm : 0 < m) (C : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 c) :
    Cross m y0 (uc c) := by
  have pc := band_pole C
  obtain ⟨v0, v1, -⟩ := band_value C
  refine ⟨continuousOn_uc pc, fun s hs t ht e => ?_, v0, band_re hm C, by rw [v1]; simp⟩
  exact C.simple hs ht (by rw [run_eq_pt pc hs, run_eq_pt pc ht, e])

/-- A planar crossing with open interior is the planar path of a crossing curve. -/
theorem cross_curve {y0 : ℝ} {w : ℝ → ℂ} (W : Cross m y0 w)
    (inner : ∀ t ∈ Ioo (0:ℝ) 1, (w t).re ∈ Ioo 0 m) :
    ∃ c : Curve, IGBlueprint.Lib.N77_4Band.Cross m y0 (w 1).im c ∧
      range (extPath (uc c)) = range (extPath w) := by
  obtain ⟨sc, pc, r, es, ef⟩ := curveOf_spec W
  refine ⟨curveOf w, ⟨sc, ?_, ?_, ?_⟩, Re.range_eq r⟩
  · rw [es, W.zero]
  · rw [ef]
    congr 1
    apply Complex.ext <;> simp [W.one]
  · rintro _ ⟨t, ht, rfl⟩
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨uc (curveOf w) t, ?_, (run_eq_pt pc ht').symm⟩
    obtain ⟨ψ, hψ, e⟩ := r
    have mem : ψ t ∈ Ioo (0:ℝ) 1 := by
      have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have r1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have a := hψ.mono l ht' ht.1
      have b := hψ.mono ht' r1 ht.2
      rw [hψ.zero] at a
      rw [hψ.one] at b
      exact ⟨a, b⟩
    rw [e ht']
    exact inner _ mem

/-! ### Heights of walls -/

theorem wall_up_left {a0 a1 : ℝ} (W : BWall m a0 a1 f) (hz : z.re ≤ 0) (hu : z ∈ upSet f) :
    a0 < z.im := by
  rcases lt_trichotomy a0 z.im with l | e | l
  · exact l
  · exact absurd ((W.left z hz).2 e.symm) (W.not_range_of_up hu)
  · exact (W.disj.le_bot ⟨hu, W.down_left hz l⟩).elim

theorem wall_down_left {a0 a1 : ℝ} (W : BWall m a0 a1 f) (hz : z.re ≤ 0) (hu : z ∈ downSet f) :
    z.im < a0 := by
  rcases lt_trichotomy z.im a0 with l | e | l
  · exact l
  · exact absurd ((W.left z hz).2 e) (W.not_range_of_down hu)
  · exact (W.disj.le_bot ⟨W.up_left hz l, hu⟩).elim

theorem wall_down_right' {a0 a1 : ℝ} (W : BWall m a0 a1 f) (hz : m ≤ z.re) (hy : z.im < a1) :
    z ∈ downSet f := by
  refine W.proper.mem_downSet_of_ray fun t ht hc => ?_
  have := (W.right _ (by simpa using hz)).1 hc
  simp at this
  linarith

theorem wall_up_right {a0 a1 : ℝ} (W : BWall m a0 a1 f) (hz : m ≤ z.re) (hu : z ∈ upSet f) :
    a1 < z.im := by
  rcases lt_trichotomy a1 z.im with l | e | l
  · exact l
  · exact absurd ((W.right z hz).2 e.symm) (W.not_range_of_up hu)
  · exact (W.disj.le_bot ⟨hu, wall_down_right' W hz l⟩).elim

theorem wall_down_right {a0 a1 : ℝ} (W : BWall m a0 a1 f) (hz : m ≤ z.re) (hu : z ∈ downSet f) :
    z.im < a1 := by
  rcases lt_trichotomy z.im a1 with l | e | l
  · exact l
  · exact absurd ((W.right z hz).2 e) (W.not_range_of_down hu)
  · exact (W.disj.le_bot ⟨W.up_right hz l, hu⟩).elim

theorem mem_flanks {a0 a1 b0 b1 : ℝ} (Wf : BWall m a0 a1 f) (Wg : BWall m b0 b1 g) (hm : 0 < m)
    (hz : z.re = 0 ∨ z.re = m) (hu : z ∈ upSet f) (hd : z ∈ downSet g) :
    z ∈ bFlanks m a0 b0 a1 b1 := by
  rcases hz with e | e
  · exact Or.inl ⟨e, wall_up_left Wf e.le hu, wall_down_left Wg e.le hd⟩
  · exact Or.inr ⟨e, wall_up_right Wf e.ge hu, wall_down_right Wg e.ge hd⟩

/-- A wall built from a crossing whose interior lies in the open strip. -/
theorem wall_of_line {y0 y1 : ℝ} {c : Curve} (hm : 0 < m)
    (C : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 c) : BWall m y0 y1 (bLineOf c) :=
  (bLine_of hm C).wall hm

/-! ### Lines on one side of a crossing which may touch the edges -/

theorem line_downSet {d a0 a1 : ℝ} {u : ℝ → ℂ} (U : Cross m d u) (hm : 0 < m)
    (W : BWall m a0 a1 f) (dj : Disjoint (range f) (range (extPath u))) (l : a0 < d) :
    range f ⊆ downSet (extPath u) := by
  have mem : (a0 : ℂ) * I ∈ range f := (W.left _ (by simp)).2 (by simp)
  refine sub_downSet (U.properLine hm) (isPreconnected_range W.proper.cont) dj mem ?_
  exact (U.side_left hm (by simp) (disjoint_left.1 dj mem)).2 (by simpa using l)

theorem line_upSet {d a0 a1 : ℝ} {u : ℝ → ℂ} (U : Cross m d u) (hm : 0 < m)
    (W : BWall m a0 a1 f) (dj : Disjoint (range f) (range (extPath u))) (l : d < a0) :
    range f ⊆ upSet (extPath u) := by
  have mem : (a0 : ℂ) * I ∈ range f := (W.left _ (by simp)).2 (by simp)
  refine sub_upSet (U.properLine hm) (isPreconnected_range W.proper.cont) dj mem ?_
  exact (U.side_left hm (by simp) (disjoint_left.1 dj mem)).1 (by simpa using l)

/-- Two walls separated by a crossing are disjoint. -/
theorem lt_across {d a0 a1 b0 b1 : ℝ} {u : ℝ → ℂ} (U : Cross m d u) (hm : 0 < m)
    (W : BWall m a0 a1 f) (W' : BWall m b0 b1 g) (dj : Disjoint (range f) (range (extPath u)))
    (dj' : Disjoint (range g) (range (extPath u))) (l : a0 < d) (l' : d < b0) (r : a1 < b1) :
    BLt m a0 a1 b0 b1 f g := by
  refine ⟨W, W', l.trans l', r, disjoint_left.2 fun x hx hx' => ?_⟩
  obtain ⟨-, -, dd, -⟩ := (U.properLine hm).sides
  exact dd.le_bot ⟨line_upSet U hm W' dj' l' hx', line_downSet U hm W dj l hx⟩

/-! ### The order of the translates -/

def sh (n : ℤ) (f : ℝ → ℂ) : ℝ → ℂ := fun t => f t + turn n

theorem sh_zero (f : ℝ → ℂ) : sh 0 f = f := by
  funext t
  simp [sh, turn_zero]

theorem sh_sh (n k : ℤ) (f : ℝ → ℂ) : sh n (sh k f) = sh (k + n) f := by
  funext t
  simp [sh, turn_add, add_assoc]

theorem wall_sh {a0 a1 : ℝ} (W : BWall m a0 a1 f) (n : ℤ) :
    BWall m (a0 + fullTurn * n) (a1 + fullTurn * n) (sh n f) :=
  W.shift _

/-- `f` is below `g`, as far as the sides tell. -/
def Under (f g : ℝ → ℂ) : Prop := downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f

theorem Under.trans (a : Under f g) (b : Under g h) : Under f h :=
  ⟨a.1.trans b.1, b.2.trans a.2⟩

theorem under_of_lt {a0 a1 b0 b1 : ℝ} (L : BLt m a0 a1 b0 b1 f g) (hm : 0 < m) : Under f g :=
  ⟨L.down_mono hm, L.up_mono hm⟩

theorem Under.shift {a0 a1 b0 b1 : ℝ} (H : Under f g) (W : BWall m a0 a1 f) (W' : BWall m b0 b1 g)
    (n : ℤ) : Under (sh n f) (sh n g) := by
  have key : ∀ x : ℂ, x = x - turn n + ((fullTurn * n : ℝ) : ℂ) * I := fun x => by
    simp [turn]
  constructor
  · intro x hx
    rw [key x] at hx ⊢
    exact (W'.shift_sides _ _).2.2 (H.1 ((W.shift_sides _ _).2.1 hx))
  · intro x hx
    rw [key x] at hx ⊢
    exact (W.shift_sides _ _).1.2 (H.2 ((W'.shift_sides _ _).1.1 hx))

theorem under_periods {a0 a1 : ℝ} (W : BWall m a0 a1 f) (H : Under f (sh 1 f)) {n k : ℤ}
    (l : n ≤ k) : Under (sh n f) (sh k f) := by
  induction k, l using Int.le_induction with
  | base => exact ⟨Subset.rfl, Subset.rfl⟩
  | succ k _ ih =>
    refine ih.trans ?_
    have := H.shift W (wall_sh W 1) k
    rwa [sh_sh, add_comm 1 k] at this

/-! ### The pair of ribbons -/

/-- Two ribbons and their two models. -/
structure Ribbons where
  a : Curve
  a' : Curve
  A : SphereMap
  V : Set Sph
  U : Set Sph
  E : Set Sph
  B : SphereMap
  W : Set Sph
  Z : Set Sph
  E' : Set Sph

/-- What the pair of ribbons satisfies. -/
structure Good (F : Frame) (R : Bool → Set Sph) (k : Ribbons) : Prop where
  first : BTube F.modulus k.a k.A k.V k.U k.E
  second : BTube F.modulus k.a' k.B k.W k.Z k.E'
  xing : Xing F R (k.a, k.a')
  strip : k.U ∪ k.Z ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 F.modulus}
  apart : ∀ j : ℤ, Disjoint k.U (OnePoint.map (fun w : ℂ => w + turn j) '' k.Z)
  self : ∀ j : ℤ, j ≠ 0 → Disjoint k.U (OnePoint.map (fun w : ℂ => w + turn j) '' k.U) ∧
    Disjoint k.Z (OnePoint.map (fun w : ℂ => w + turn j) '' k.Z)

/-- The path `X` lands in the first bRibbon and crosses the second model. -/
def Serves (F : Frame) (R : Bool → Set Sph) (k : Ribbons) (X : Curve) : Prop :=
  X.start = k.a.start ∧ X.openTrace ⊆ k.V ∪ k.E ∧ Xing F R (X, k.a')

theorem band_translate {f g : ℝ → ℂ} {a0 a1 b0 b1 : ℝ} (Wf : BWall m a0 a1 f) (Wg : BWall m b0 b1 g)
    (j : ℤ) {x : Sph} (hx : x ∈ OnePoint.map (fun w : ℂ => w + turn j) '' (pt '' BBand m f g)) :
    ∃ w : ℂ, x = pt w ∧ w ∈ upSet (sh j f) ∧ w ∈ downSet (sh j g) := by
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hx
  exact ⟨w + turn j, rfl, (Wf.shift_sides _ _).1.2 hw.1.1, (Wg.shift_sides _ _).2.2 hw.1.2⟩

/-- Bands are apart when one of them is wholly below the other. -/
theorem band_apart {f g h k : ℝ → ℂ} {a0 a1 b0 b1 c0 c1 d0 d1 : ℝ} (Wh : BWall m c0 c1 h)
    (Wk : BWall m d0 d1 k) (j : ℤ) (Wf : BWall m a0 a1 f) (Wg : BWall m b0 b1 g)
    (sep : Under g (sh j h) ∨ Under (sh j k) f) :
    Disjoint (pt '' BBand m f g) (OnePoint.map (fun w : ℂ => w + turn j) '' (pt '' BBand m h k)) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨w, e, up, down⟩ := band_translate Wh Wk j hx'
  obtain ⟨v, hv, e'⟩ := hx
  have : v = w := OnePoint.coe_injective (e'.trans e)
  subst this
  rcases sep with s | s
  · exact (wall_sh Wh j).disj.le_bot ⟨up, s.1 hv.1.2⟩
  · exact (wall_sh Wk j).disj.le_bot ⟨s.2 hv.1.1, down⟩

/-- A crossing pair at level zero: its lines are disjoint and alternate. -/
theorem zero_apart {d e : ℝ} {u v : ℝ → ℂ} (W : Walls m d e u v) (hl : lev u v = 0) {n k : ℤ}
    (ne : n ≠ k) : Disjoint (range (line u v n)) (range (line u v k)) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have two : 2 ≤ (through u v x).ncard := by
    have sub : ({n, k} : Set ℤ) ⊆ through u v x := by
      rintro i (rfl | rfl)
      exacts [hx, hx']
    have := ncard_le_ncard sub (W.through_finite x)
    rwa [ncard_pair ne] at this
  have : 2 ≤ lev u v := by
    unfold lev
    rw [if_pos ⟨x, two⟩]
    exact two.trans (le_csSup W.bdd ⟨x, rfl⟩)
  omega

/-- The data found for one crossing pair at level zero. -/
theorem pair_data (F : Frame) (hm : 0 < F.modulus) (hs : F.force - F.driver ∈ Ioo 0 fullTurn)
    (R : Bool → Set Sph) (X Y : Curve) (h : Xing F R (X,Y)) (hl : level X Y = 0) :
    ∃ (k : Ribbons) (d1 d2 : Curve), Good F R k ∧
      (ProperLine (bLineOf d1) ∧ ProperLine (bLineOf d2)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, uc X t ∈ upSet (bLineOf d1) ∩ downSet (bLineOf d2)) ∧
      ∀ X' Y', Xing F R (X',Y') →
        (∀ t ∈ Icc (0:ℝ) 1, uc X' t ∈ upSet (bLineOf d1) ∩ downSet (bLineOf d2)) →
          Serves F R k X' := by
  obtain ⟨-, -, -, -, W, -⟩ := walls_of_xing hm hs h
  have rX : X.finish ∈ R false := h.2.1
  have rY : Y.finish ∈ R true := h.2.2
  have eX : X.finish = pt (uc X 1) := by
    obtain ⟨-, -, pX, -⟩ := walls_of_xing hm hs h
    exact run_eq_pt pX ⟨zero_le_one, le_rfl⟩
  have eY : Y.finish = pt (uc Y 1) := by
    obtain ⟨-, -, -, pY, -⟩ := walls_of_xing hm hs h
    exact run_eq_pt pY ⟨zero_le_one, le_rfl⟩
  set m := F.modulus with hmd
  set d := F.driver with hd
  set e := F.force with he
  set u := uc X with hu
  set v := uc Y with hv
  have U := W.U
  have V := W.V
  have de : d < e := W.hdf
  have ed : e < d + fullTurn := W.hfd
  have tp : (0:ℝ) < fullTurn := fullTurn_pos'
  -- the translate of `v` below `u`
  set vm : ℝ → ℂ := fun t => v t + turn (-1) with hvm
  have Vm : Cross m (e - fullTurn) vm := by
    have maps : ∀ t ∈ Icc (0:ℝ) 1, (vm t).re = (v t).re := fun t _ => by simp [hvm, turn_re]
    refine ⟨V.cont.add continuousOn_const, fun a ha b hb q => V.inj ha hb (add_right_cancel q),
      ?_, fun t ht => by rw [maps t ht]; exact V.re t ht,
      by rw [maps 1 ⟨zero_le_one, le_rfl⟩]; exact V.one⟩
    show v 0 + turn (-1) = _
    rw [V.zero]
    apply Complex.ext
    · simp [turn_re]
    · simp [turn_im]
      ring
  have extm : extPath vm = fun t => extPath v t + turn (-1) := by
    funext t
    simp only [extPath, hvm]
    ring
  have dU : Disjoint (range (extPath vm)) (range (extPath u)) := by
    have := zero_apart W hl (n := -1) (k := 0) (by norm_num)
    have e1 : line u v (-1) = extPath vm := by
      rw [show (-1:ℤ) = 2 * (-1) + 1 by norm_num, line_odd, extm]
    have e0 : line u v 0 = extPath u := by
      rw [show (0:ℤ) = 2 * 0 by norm_num, line_even]
      funext t
      simp [turn_zero]
    rwa [e1, e0] at this
  have dV : Disjoint (range (extPath u)) (range (extPath v)) := by
    have := zero_apart W hl (n := 0) (k := 1) (by norm_num)
    have e1 : line u v 1 = extPath v := by
      rw [show (1:ℤ) = 2 * 0 + 1 by norm_num, line_odd]
      funext t
      simp [turn_zero]
    have e0 : line u v 0 = extPath u := by
      rw [show (0:ℤ) = 2 * 0 by norm_num, line_even]
      funext t
      simp [turn_zero]
    rwa [e0, e1] at this
  -- the order of the end heights
  have re2 : ∀ (y : ℝ → ℂ), (y 1).re = m → (extPath y 1).re = m ∧ extPath y 1 = y 1 := by
    intro y hy
    have : extPath y 1 = y 1 := extPath_mid y ⟨zero_le_one, le_rfl⟩
    exact ⟨this ▸ hy, this⟩
  have uv1 : (u 1).im < (v 1).im := by
    have mem : u 1 ∈ range (extPath u) := ⟨1, (re2 u U.one).2⟩
    have off : u 1 ∉ range (extPath v) := disjoint_left.1 dV mem
    have down : range (extPath u) ⊆ downSet (extPath v) := by
      have p : extPath u (-1) ∈ downSet (extPath v) := by
        have q : extPath u (-1) = -1 + (d:ℂ) * I := by
          rw [extPath_left u (by norm_num), U.zero]
          push_cast
          ring
        refine (V.side_left hm (by rw [q]; simp) (disjoint_left.1 dV ⟨-1, rfl⟩)).2 ?_
        rw [q]
        simpa using de
      exact sub_downSet (V.properLine hm) (isPreconnected_range (U.properLine hm).cont) dV
        ⟨-1, rfl⟩ p
    rcases lt_trichotomy (u 1).im (v 1).im with l | q | l
    · exact l
    · exact absurd (V.right_mem U.one.ge q) off
    · have := (V.side_right hm U.one.ge off).1 l
      obtain ⟨-, -, dd, -⟩ := (V.properLine hm).sides
      exact (dd.le_bot ⟨this, down mem⟩).elim
  have vu1 : (v 1).im - fullTurn < (u 1).im := by
    have vm1 : (vm 1).im = (v 1).im - fullTurn := by
      simp [hvm, turn_im]
      ring
    have vmr : (vm 1).re = m := Vm.one
    have mem : vm 1 ∈ range (extPath vm) := ⟨1, (re2 vm vmr).2⟩
    have off : vm 1 ∉ range (extPath u) := disjoint_left.1 dU mem
    have down : range (extPath vm) ⊆ downSet (extPath u) := by
      have p : extPath vm (-1) ∈ downSet (extPath u) := by
        have q : extPath vm (-1) = -1 + ((e - fullTurn : ℝ) : ℂ) * I := by
          rw [extPath_left vm (by norm_num), Vm.zero]
          push_cast
          ring
        refine (U.side_left hm (by rw [q]; simp) (disjoint_left.1 dU ⟨-1, rfl⟩)).2 ?_
        rw [q]
        simp
        linarith
      exact sub_downSet (U.properLine hm) (isPreconnected_range (Vm.properLine hm).cont) dU
        ⟨-1, rfl⟩ p
    rw [← vm1]
    rcases lt_trichotomy (vm 1).im (u 1).im with l | q | l
    · exact l
    · exact absurd (U.right_mem vmr.ge q) off
    · have := (U.side_right hm vmr.ge off).1 l
      obtain ⟨-, -, dd, -⟩ := (U.properLine hm).sides
      exact (dd.le_bot ⟨this, down mem⟩).elim
  have vm1 : (vm 1).im = (v 1).im - fullTurn := by
    simp [hvm, turn_im]
    ring
  -- the two inner arcs about `u`
  obtain ⟨p1, hp1, w1, W1, in1, end1, da1, db1⟩ := squeeze_between hm Vm U (by linarith)
    (by rw [vm1]; exact vu1) dU
  obtain ⟨p2, hp2, w2, W2, in2, end2, da2, db2⟩ := squeeze_between hm U V de uv1 dV
  obtain ⟨d1, D1, r1⟩ := cross_curve W1 in1
  obtain ⟨d2, D2, r2⟩ := cross_curve W2 in2
  set q1 := (w1 1).im with hq1
  set q2 := (w2 1).im with hq2
  have r1' : range (bLineOf d1) = range (extPath w1) := by rw [lineOf_eq, r1]
  have r2' : range (bLineOf d2) = range (extPath w2) := by rw [lineOf_eq, r2]
  have Wd1 := wall_of_line hm D1
  have Wd2 := wall_of_line hm D2
  have E1 := band_cross hm D1
  have E2 := band_cross hm D2
  have E1one : (uc d1 1).im = q1 := by rw [(band_value D1).2.1]; simp
  have E2one : (uc d2 1).im = q2 := by rw [(band_value D2).2.1]; simp
  -- the two outer arcs about `u`
  obtain ⟨o1, ho1, w3, W3, in3, end3, da3, db3⟩ := squeeze_between hm Vm E1 hp1.1
    (by rw [vm1, E1one]; rw [vm1] at end1; exact end1.1)
    (by rw [← lineOf_eq d1, r1']; exact da1)
  obtain ⟨o2, ho2, w4, W4, in4, end4, da4, db4⟩ := squeeze_between hm E2 V hp2.2
    (by rw [E2one]; exact end2.2) (by rw [← lineOf_eq d2, r2']; exact db2)
  obtain ⟨c1, C1, r3⟩ := cross_curve W3 in3
  obtain ⟨c2, C2, r4⟩ := cross_curve W4 in4
  set s1 := (w3 1).im with hs1
  set s2 := (w4 1).im with hs2
  have r3' : range (bLineOf c1) = range (extPath w3) := by rw [lineOf_eq, r3]
  have r4' : range (bLineOf c2) = range (extPath w4) := by rw [lineOf_eq, r4]
  have Wc1 := wall_of_line hm C1
  have Wc2 := wall_of_line hm C2
  have s1q : s1 < q1 := by rw [← E1one]; exact end3.2
  have s1v : (v 1).im - fullTurn < s1 := by rw [← vm1]; exact end3.1
  have q2s : q2 < s2 := by rw [← E2one]; exact end4.1
  have s2v : s2 < (v 1).im := end4.2
  have o1q : o1 < p1 := ho1.2
  have o1e : e - fullTurn < o1 := ho1.1
  have p2o : p2 < o2 := ho2.1
  have o2e : o2 < e := ho2.2
  have c1d1 : BLt m o1 s1 p1 q1 (bLineOf c1) (bLineOf d1) := by
    refine ⟨Wc1, Wd1, o1q, s1q, ?_⟩
    rw [r3', lineOf_eq d1]
    exact db3
  have d2c2 : BLt m p2 q2 o2 s2 (bLineOf d2) (bLineOf c2) := by
    refine ⟨Wd2, Wc2, p2o, q2s, ?_⟩
    rw [r4']
    have := da4
    rwa [← lineOf_eq d2] at this
  have d1u : Disjoint (range (bLineOf d1)) (range (extPath u)) := by rw [r1']; exact db1
  have d2u : Disjoint (range (bLineOf d2)) (range (extPath u)) := by rw [r2']; exact da2.symm
  -- the model of the first bRibbon
  have d1d2 : BLt m p1 q1 p2 q2 (bLineOf d1) (bLineOf d2) :=
    lt_across U hm Wd1 Wd2 d1u d2u hp1.2 hp2.1 (end1.2.trans end2.1)
  obtain ⟨a, La, d1a, ad2⟩ := bBetween hm d1d2 (y0 := d) (y1 := (u 1).im) ⟨hp1.2, hp2.1⟩
    ⟨end1.2, end2.1⟩
  -- the model of the second bRibbon and its arcs
  have c2v : Disjoint (range (bLineOf c2)) (range (extPath v)) := by rw [r4']; exact db4
  have c1v : Disjoint (range (bLineOf c1)) (range (extPath vm)) := by rw [r3']; exact da3.symm
  have Dc1 : BWall m (o1 + fullTurn) (s1 + fullTurn) (sh 1 (bLineOf c1)) := by
    simpa only [Int.cast_one, mul_one] using wall_sh Wc1 1
  have Dc1v : Disjoint (range (sh 1 (bLineOf c1))) (range (extPath v)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨s, q⟩
    refine disjoint_left.1 c1v (mem_range_self t) ⟨s, ?_⟩
    rw [extm]
    show extPath v s + turn (-1) = bLineOf c1 t
    change extPath v s = bLineOf c1 t + turn 1 at q
    rw [q, add_assoc, ← turn_add, show (1:ℤ) + -1 = 0 by norm_num, turn_zero, add_zero]
  have c2Dc1 : BLt m o2 s2 (o1 + fullTurn) (s1 + fullTurn) (bLineOf c2) (sh 1 (bLineOf c1)) :=
    lt_across V hm Wc2 Dc1 c2v Dc1v o2e (by linarith) (by linarith)
  have mid : ∀ {a b : ℝ}, a < b → (a + b) / 2 ∈ Ioo a b := fun h => ⟨by linarith, by linarith⟩
  obtain ⟨e1, Le1, c2e1, e1D⟩ := bBetween hm c2Dc1 (y0 := (o2 + e) / 2) (y1 := (s2 + (v 1).im) / 2)
    ⟨(mid o2e).1, (mid o2e).2.trans (by linarith)⟩
    ⟨(mid s2v).1, (mid s2v).2.trans (by linarith)⟩
  have h1 : (o2 + e) / 2 < e := (mid o2e).2
  have h2 : (s2 + (v 1).im) / 2 < (v 1).im := (mid s2v).2
  obtain ⟨e2, Le2, e1e2, e2D⟩ := bBetween hm e1D (y0 := (e + (o1 + fullTurn)) / 2)
    (y1 := ((v 1).im + (s1 + fullTurn)) / 2)
    ⟨h1.trans (mid (show e < o1 + fullTurn by linarith)).1,
      (mid (show e < o1 + fullTurn by linarith)).2⟩
    ⟨h2.trans (mid (show (v 1).im < s1 + fullTurn by linarith)).1,
      (mid (show (v 1).im < s1 + fullTurn by linarith)).2⟩
  obtain ⟨a', La', e1a, ae2⟩ := bBetween hm e1e2 (y0 := e) (y1 := (v 1).im)
    ⟨h1, (mid (show e < o1 + fullTurn by linarith)).1⟩
    ⟨h2, (mid (show (v 1).im < s1 + fullTurn by linarith)).1⟩
  obtain ⟨t1, Lt1, e1t, ta⟩ := bBetween hm e1a (mid e1a.h0) (mid e1a.h1)
  obtain ⟨t2, Lt2, at2, te2⟩ := bBetween hm ae2 (mid ae2.h0) (mid ae2.h1)
  have c1c2 := (c1d1.trans d1d2 hm).trans d2c2 hm
  have below : ∀ {a0 a1 b0 b1 : ℝ} {c c' : Curve}, BLine m a0 a1 c (bLineOf c) →
      BLine m b0 b1 c' (bLineOf c') → BLt m a0 a1 b0 b1 (bLineOf c) (bLineOf c') →
      IGBlueprint.Lib.N77_4Band.Below m a0 a1 b0 b1 c c' (bLineOf c) (bLineOf c') :=
    fun a b h => ⟨a, b, h.h0, h.h1, h.disj⟩
  have Lc1 := bLine_of hm C1
  have Lc2 := bLine_of hm C2
  have Ld1 := bLine_of hm D1
  have Ld2 := bLine_of hm D2
  have e1e2' := (e1a.trans ae2 hm)
  obtain ⟨A, hA⟩ := bRibbon hm (below Lc1 Ld1 c1d1) (below Ld1 La d1a) (below La Ld2 ad2)
    (below Ld2 Lc2 d2c2) (below Lc1 Lc2 c1c2)
  obtain ⟨B, hB⟩ := bRibbon hm (below Le1 Lt1 e1t) (below Lt1 La' ta) (below La' Lt2 at2)
    (below Lt2 Le2 te2) (below Le1 Le2 e1e2')
  -- the crossing pairs
  have Ca := band_cross hm La.cross
  have Ca' := band_cross hm La'.cross
  have pa := band_pole La.cross
  have pa' := band_pole La'.cross
  have av : ∀ {y0 y1 : ℝ} {c : Curve}, IGBlueprint.Lib.N77_4Band.Cross m y0 y1 c →
      ∀ t ∈ Ioo (0:ℝ) 1, ∀ j : ℤ, uc c t ≠ (d : ℂ) * I + turn j ∧ uc c t ≠ (e : ℂ) * I + turn j := by
    intro y0 y1 c C t ht j
    have := ((band_value C).2.2 t ht).1
    constructor <;>
    · intro q
      rw [q] at this
      simp [turn_re] at this
  have lt1 : ∀ {y0 y1 : ℝ} {c : Curve}, IGBlueprint.Lib.N77_4Band.Cross m y0 y1 c →
      ∀ t ∈ Ico (0:ℝ) 1, (uc c t).re < m := by
    intro y0 y1 c C t ht
    rcases eq_or_lt_of_le ht.1 with q | q
    · rw [← q, (band_value C).1]
      simpa using hm
    exact ((band_value C).2.2 t ⟨q, ht.2⟩).2
  have finX : a.finish ∈ R false := by
    have : a.finish = X.finish := by rw [La.cross.finish, eX]; congr 1
                                     apply Complex.ext <;> simp [U.one]
    rw [this]
    exact rX
  have finY : a'.finish ∈ R true := by
    have : a'.finish = Y.finish := by
      rw [La'.cross.finish, eY]
      congr 1
      apply Complex.ext <;> simp [V.one]
    rw [this]
    exact rY
  -- the translate of `a'` below `d1`
  have Wa' : BWall m e (v 1).im (bLineOf a') := La'.wall hm
  have c1e1 := (c1c2.trans c2e1 hm)
  have low : Under (sh (-1) (bLineOf a')) (bLineOf c1) := by
    have k : Under (bLineOf a') (sh 1 (bLineOf c1)) :=
      (under_of_lt ae2 hm).trans (under_of_lt e2D hm)
    have := k.shift Wa' Dc1 (-1)
    rwa [sh_sh, show (1:ℤ) + -1 = 0 by norm_num, sh_zero] at this
  have xing : ∀ Z : Curve, Z.Simple → pole ∉ Z.trace → Cross m d (uc Z) →
      (∀ t ∈ Ico (0:ℝ) 1, (uc Z t).re < m) →
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ j : ℤ, uc Z t ≠ (d : ℂ) * I + turn j ∧ uc Z t ≠ (e : ℂ) * I + turn j) →
      Base e (uc Z) → Z.finish ∈ R false →
      range (extPath (uc a')) ⊆ upSet (extPath (uc Z)) →
      range (extPath (uc Z)) ⊆ upSet (sh (-1) (bLineOf a')) → Xing F R (Z, a') := by
    intro Z sZ pZ CZ ltZ avZ bZ rZ ab ba
    have offUp : ∀ {f : ℝ → ℂ}, ProperLine f → ∀ x ∈ upSet f, x ∉ range f := by
      intro f hf x hx
      obtain ⟨-, -, -, hcov, -⟩ := hf.sides
      have : x ∈ (range f)ᶜ := hcov ▸ Or.inl hx
      exact this
    have noShare : ∀ {f g : ℝ → ℂ}, Disjoint (range f) (range g) → ¬ Shares f g := by
      rintro f g dj ⟨s, v', l, H⟩
      exact disjoint_left.1 dj ⟨s, rfl⟩ (H ⟨s, ⟨le_rfl, l.le⟩, rfl⟩)
    have shEq : (fun t => extPath (uc a') t + turn (-1)) = sh (-1) (bLineOf a') := by
      funext t
      rw [lineOf_eq]
      rfl
    have W' : Walls m d e (uc Z) (uc a') := by
      refine ⟨hm, de, ed, CZ, Ca', ltZ, lt1 La'.cross, avZ, av La'.cross, ?_, ?_, ?_, ?_⟩
      · exact fun x hx => subset_closure (ab hx)
      · intro x hx
        rw [shEq]
        exact subset_closure (ba hx)
      · exact noShare (disjoint_left.2 fun x hx hx' =>
          offUp (CZ.properLine hm) x (ab hx') hx)
      · rw [shEq]
        exact noShare (disjoint_left.2 fun x hx hx' =>
          offUp (wall_sh Wa' (-1)).proper x (ba hx') hx)
    exact xing_of_walls sZ La'.cross.simple pZ pa' W' bZ rZ finY
  have modelBase : Base e (uc a) := by
    intro t ht q
    exfalso
    have : 0 < (uc a t).re := by
      rcases eq_or_lt_of_le ht.2 with b | b
      · rw [b, (band_value La.cross).2.1]
        simpa using hm
      exact ((band_value La.cross).2.2 t ⟨ht.1, b⟩).1
    linarith
  have a'up : range (bLineOf a') ⊆ upSet (bLineOf d2) := by
    have k := (d2c2.trans c2e1 hm).trans e1a hm
    exact k.range_hi hm
  -- paths bBetween the two inner arcs
  have inside : ∀ (Z : Curve), pole ∉ Z.trace → Cross m d (uc Z) →
      (∀ t ∈ Icc (0:ℝ) 1, uc Z t ∈ upSet (bLineOf d1) ∩ downSet (bLineOf d2)) →
      range (extPath (uc Z)) ⊆ upSet (bLineOf d1) ∩ downSet (bLineOf d2) := by
    intro Z pZ CZ H x hx
    rcases mem_range_extPath.1 hx with ⟨s, hs0, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs0, rfl⟩
    · have r : (uc Z 0 + (s:ℂ)).re ≤ 0 := by rw [CZ.zero]; simpa using hs0
      have i : (uc Z 0 + (s:ℂ)).im = d := by rw [CZ.zero]; simp
      exact ⟨Wd1.up_left r (by rw [i]; exact hp1.2), Wd2.down_left r (by rw [i]; exact hp2.1)⟩
    · exact H t ht
    · have r : m ≤ (uc Z 1 + (s:ℂ)).re := by
        rw [add_re, CZ.one, ofReal_re]
        linarith
      have one := H 1 ⟨zero_le_one, le_rfl⟩
      have l1 := wall_up_right Wd1 CZ.one.ge one.1
      have l2 := wall_down_right Wd2 CZ.one.ge one.2
      have i : (uc Z 1 + (s:ℂ)).im = (uc Z 1).im := by simp
      exact ⟨Wd1.up_right r (by rw [i]; exact l1), wall_down_right' Wd2 r (by rw [i]; exact l2)⟩
  have serves : ∀ X' Y', Xing F R (X',Y') →
      (∀ t ∈ Icc (0:ℝ) 1, uc X' t ∈ upSet (bLineOf d1) ∩ downSet (bLineOf d2)) →
      X'.start = a.start ∧ X'.openTrace ⊆
        pt '' BBand m (bLineOf d1) (bLineOf d2) ∪ pt '' bFlanks m o1 o2 s1 s2 ∧ Xing F R (X', a') := by
    intro X' Y' h' H
    obtain ⟨sX', -, pX', -, W', B'⟩ := walls_of_xing hm hs h'
    have CX : Cross m d (uc X') := W'.U
    have all := inside X' pX' CX H
    refine ⟨?_, ?_, ?_⟩
    · have : X'.start = pt ((d:ℂ) * I) := by
        have q := run_eq_pt pX' (t := 0) ⟨le_rfl, zero_le_one⟩
        rw [show X'.start = X'.run 0 from rfl, q, CX.zero]
      rw [this, La.cross.start]
    · rintro _ ⟨t, ht, rfl⟩
      have ht' := Ioo_subset_Icc_self ht
      rw [run_eq_pt pX' ht']
      have mem := H t ht'
      have re := CX.re t ht'
      rcases eq_or_lt_of_le re.1 with q | q
      · refine Or.inr ⟨_, mem_flanks Wc1 Wc2 hm (Or.inl q.symm) ((under_of_lt c1d1 hm).2 mem.1)
          ((under_of_lt d2c2 hm).1 mem.2), rfl⟩
      rcases eq_or_lt_of_le re.2 with q' | q'
      · refine Or.inr ⟨_, mem_flanks Wc1 Wc2 hm (Or.inr q') ((under_of_lt c1d1 hm).2 mem.1)
          ((under_of_lt d2c2 hm).1 mem.2), rfl⟩
      exact Or.inl ⟨_, ⟨mem, q, q'⟩, rfl⟩
    · refine xing X' sX' pX' CX W'.ult W'.uav B' h'.2.1 ?_ ?_
      · have fX := CX.properLine hm
        have big : ∀ x ∈ upSet (bLineOf d2), x ∈ upSet (bLineOf d2) := fun _ q => q
        set y := max (d + 1) (p2 + 1) with hy
        have y1 : d < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have y2 : p2 < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have pre : IsPreconnected (upSet (bLineOf d2)) := Wd2.pre_up
        have dj : Disjoint (upSet (bLineOf d2)) (range (extPath (uc X'))) := by
          refine disjoint_left.2 fun x hx hx' => ?_
          exact Wd2.disj.le_bot ⟨hx, (all hx').2⟩
        have pUp : (y:ℂ) * I ∈ upSet (bLineOf d2) := Wd2.up_left (by simp) (by simpa using y2)
        have pX : (y:ℂ) * I ∈ upSet (extPath (uc X')) :=
          (CX.side_left hm (by simp) (disjoint_left.1 dj pUp)).1 (by simpa using y1)
        have := sub_upSet fX pre dj pUp pX
        refine Subset.trans ?_ this
        rw [← lineOf_eq a']
        exact a'up
      · intro x hx
        exact (under_of_lt d1a hm |> fun _ => low.trans (under_of_lt c1d1 hm)).2 (all hx).1
  have aIn : ∀ t ∈ Icc (0:ℝ) 1, uc a t ∈ upSet (bLineOf d1) ∩ downSet (bLineOf d2) := by
    intro t _
    have mem : uc a t ∈ range (bLineOf a) := by
      rw [lineOf_eq]
      exact ⟨t, extPath_mid _ (by assumption)⟩
    exact ⟨d1a.range_hi hm mem, ad2.range_lo hm mem⟩
  have modelXing : Xing F R (a, a') := by
    refine xing a La.cross.simple pa Ca (lt1 La.cross) (av La.cross) modelBase finX ?_ ?_
    · have k := (under_of_lt ad2 hm)
      have all := inside a pa Ca aIn
      have dj : Disjoint (upSet (bLineOf d2)) (range (extPath (uc a))) := by
        refine disjoint_left.2 fun x hx hx' => Wd2.disj.le_bot ⟨hx, (all hx').2⟩
      set y := max (d + 1) (p2 + 1) with hy
      have y1 : d < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have y2 : p2 < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have pUp : (y:ℂ) * I ∈ upSet (bLineOf d2) := Wd2.up_left (by simp) (by simpa using y2)
      have pX : (y:ℂ) * I ∈ upSet (extPath (uc a)) :=
        (Ca.side_left hm (by simp) (disjoint_left.1 dj pUp)).1 (by simpa using y1)
      have := sub_upSet (Ca.properLine hm) Wd2.pre_up dj pUp pX
      refine Subset.trans ?_ this
      rw [← lineOf_eq a']
      exact a'up
    · intro x hx
      exact (low.trans (under_of_lt c1d1 hm)).2 (inside a pa Ca aIn hx).1
  -- the translates
  have We1 := Le1.wall hm
  have We2 := Le2.wall hm
  have D1c1 : Under (bLineOf c1) (sh 1 (bLineOf c1)) :=
    (((under_of_lt c1c2 hm).trans (under_of_lt c2e1 hm)).trans (under_of_lt e1e2 hm)).trans
      (under_of_lt e2D hm)
  have D1e1 : Under (bLineOf e1) (sh 1 (bLineOf e1)) :=
    ((under_of_lt e1e2 hm).trans (under_of_lt e2D hm)).trans
      (((under_of_lt c1c2 hm).trans (under_of_lt c2e1 hm)).shift Wc1 We1 1)
  have Pc := fun {n k : ℤ} (l : n ≤ k) => under_periods Wc1 D1c1 l
  have Pe := fun {n k : ℤ} (l : n ≤ k) => under_periods We1 D1e1 l
  have c2D : Under (bLineOf c2) (sh 1 (bLineOf c1)) := under_of_lt c2Dc1 hm
  have e2D' : Under (bLineOf e2) (sh 1 (bLineOf c1)) := under_of_lt e2D hm
  have e1c : Under (bLineOf c1) (bLineOf e1) :=
    (under_of_lt c1c2 hm).trans (under_of_lt c2e1 hm)
  -- a translate by `j ≤ -1` of a line below `D c1` is below `c1`
  have under_c1 : ∀ {f : ℝ → ℂ} {a0 a1 : ℝ}, BWall m a0 a1 f → Under f (sh 1 (bLineOf c1)) →
      ∀ j : ℤ, j ≤ -1 → Under (sh j f) (bLineOf c1) := by
    intro f a0 a1 Wf H j hj
    have k := (H.shift Wf Dc1 j).trans (by
      rw [sh_sh]
      exact Pc (show 1 + j ≤ 0 by omega))
    rwa [sh_zero] at k
  have above_c1 : ∀ {f : ℝ → ℂ}, Under f (sh 1 (bLineOf c1)) → ∀ j : ℤ, 1 ≤ j →
      Under f (sh j (bLineOf c1)) := fun H j hj => H.trans (Pc hj)
  have above_e1 : ∀ j : ℤ, 0 ≤ j → Under (bLineOf e1) (sh j (bLineOf e1)) := fun j hj => by
    have := Pe hj
    rwa [sh_zero] at this
  have dc1c2 := Wc1
  have UZ : ∀ j : ℤ, Disjoint (pt '' BBand m (bLineOf c1) (bLineOf c2))
      (OnePoint.map (fun w : ℂ => w + turn j) '' (pt '' BBand m (bLineOf e1) (bLineOf e2))) := by
    intro j
    refine band_apart We1 We2 j Wc1 Wc2 ?_
    rcases le_or_gt 0 j with q | q
    · exact Or.inl ((under_of_lt c2e1 hm).trans (above_e1 j q))
    · exact Or.inr (under_c1 We2 e2D' j (by omega))
  have UU : ∀ j : ℤ, j ≠ 0 → Disjoint (pt '' BBand m (bLineOf c1) (bLineOf c2))
      (OnePoint.map (fun w : ℂ => w + turn j) '' (pt '' BBand m (bLineOf c1) (bLineOf c2))) := by
    intro j hj
    refine band_apart Wc1 Wc2 j Wc1 Wc2 ?_
    rcases lt_or_gt_of_ne hj with q | q
    · exact Or.inr (under_c1 Wc2 c2D j (by omega))
    · exact Or.inl (above_c1 c2D j (by omega))
  have ZZ : ∀ j : ℤ, j ≠ 0 → Disjoint (pt '' BBand m (bLineOf e1) (bLineOf e2))
      (OnePoint.map (fun w : ℂ => w + turn j) '' (pt '' BBand m (bLineOf e1) (bLineOf e2))) := by
    intro j hj
    refine band_apart We1 We2 j We1 We2 ?_
    rcases lt_or_gt_of_ne hj with q | q
    · exact Or.inr ((under_c1 We2 e2D' j (by omega)).trans e1c)
    · refine Or.inl ((above_c1 e2D' j (by omega)).trans ?_)
      exact e1c.shift Wc1 We1 j
  refine ⟨⟨a, a', A, _, _, _, B, _, _, _⟩, d1, d2, ⟨hA, hB, modelXing, ?_, UZ,
    fun j hj => ⟨UU j hj, ZZ j hj⟩⟩, ⟨Wd1.proper, Wd2.proper⟩, ?_, serves⟩
  · show pt '' BBand m (bLineOf c1) (bLineOf c2) ∪ pt '' BBand m (bLineOf e1) (bLineOf e2) ⊆
      pt '' {z : ℂ | z.re ∈ Ioo 0 m}
    rw [← image_union]
    exact image_mono (union_subset (fun z hz => hz.2) fun z hz => hz.2)
  · intro t ht
    have mem : u t ∈ range (extPath u) := ⟨t, extPath_mid u ht⟩
    have fu := U.properLine hm
    have pu := isPreconnected_range fu.cont
    have one : ∀ {a0 a1 : ℝ} {f : ℝ → ℂ}, BWall m a0 a1 f → a0 < d →
        Disjoint (range f) (range (extPath u)) → range (extPath u) ⊆ upSet f := by
      intro a0 a1 f Wf l dj
      have q : extPath u (-1) = -1 + (d:ℂ) * I := by
        rw [extPath_left u (by norm_num), U.zero]
        push_cast
        ring
      have p : extPath u (-1) ∈ upSet f := by
        refine Wf.up_left (by rw [q]; simp) ?_
        rw [q]
        simpa using l
      exact sub_upSet Wf.proper pu dj.symm ⟨-1, rfl⟩ p
    have two : ∀ {a0 a1 : ℝ} {f : ℝ → ℂ}, BWall m a0 a1 f → d < a0 →
        Disjoint (range f) (range (extPath u)) → range (extPath u) ⊆ downSet f := by
      intro a0 a1 f Wf l dj
      have q : extPath u (-1) = -1 + (d:ℂ) * I := by
        rw [extPath_left u (by norm_num), U.zero]
        push_cast
        ring
      have p : extPath u (-1) ∈ downSet f := by
        refine Wf.down_left (by rw [q]; simp) ?_
        rw [q]
        simpa using l
      exact sub_downSet Wf.proper pu dj.symm ⟨-1, rfl⟩ p
    exact ⟨one Wd1 hp1.2 d1u mem, two Wd2 hp2.1 d2u mem⟩

/-- Countably many pairs of ribbons serve every crossing pair at level zero. -/
theorem cover (F : Frame) (hm : 0 < F.modulus) (hs : F.force - F.driver ∈ Ioo 0 fullTurn)
    (R : Bool → Set Sph) :
    ∃ C : Set Ribbons, C.Countable ∧ (∀ k ∈ C, Good F R k) ∧
      ∀ X Y, Xing F R (X,Y) → level X Y = 0 → ∃ k ∈ C, Serves F R k X := by
  set P := {p : Curve × Curve // Xing F R p ∧ level p.1 p.2 = 0} with hP
  have data : ∀ p : P, ∃ (k : Ribbons) (d1 d2 : Curve), Good F R k ∧
      (ProperLine (bLineOf d1) ∧ ProperLine (bLineOf d2)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, uc p.1.1 t ∈ upSet (bLineOf d1) ∩ downSet (bLineOf d2)) ∧
      ∀ X' Y', Xing F R (X',Y') →
        (∀ t ∈ Icc (0:ℝ) 1, uc X' t ∈ upSet (bLineOf d1) ∩ downSet (bLineOf d2)) →
          Serves F R k X' :=
    fun p => pair_data F hm hs R p.1.1 p.1.2 p.2.1 p.2.2
  choose k d1 d2 good proper self serve using data
  set O : P → Set C(unitInterval, ℂ) := fun p =>
    {g | MapsTo g univ (upSet (bLineOf (d1 p)) ∩ downSet (bLineOf (d2 p)))} with hO
  have opens : ∀ p, IsOpen (O p) := by
    intro p
    refine ContinuousMap.isOpen_setOf_mapsTo isCompact_univ (IsOpen.inter ?_ ?_)
    · exact (proper p).1.sides.1
    · exact (proper p).2.sides.2.1
  obtain ⟨T, Tc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable O opens
  refine ⟨k '' T, Tc.image k, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact good p
  · intro X Y h hl
    have pX : pole ∉ X.trace := (walls_of_xing hm hs h).2.2.1
    have cont : Continuous fun t : unitInterval => uc X t :=
      (continuousOn_uc pX).comp_continuous continuous_subtype_val fun t => t.2
    set g : C(unitInterval, ℂ) := ⟨_, cont⟩ with hg
    have mem : g ∈ ⋃ p, O p := by
      refine mem_iUnion.2 ⟨⟨(X,Y), h, hl⟩, fun t _ => ?_⟩
      exact self ⟨(X,Y), h, hl⟩ t t.2
    rw [← hT] at mem
    obtain ⟨p, hp, q⟩ := mem_iUnion₂.1 mem
    refine ⟨k p, ⟨p, hp, rfl⟩, serve p X Y h fun t ht => ?_⟩
    exact q (mem_univ (⟨t, ht⟩ : unitInterval))

end IGBlueprint.Lib.N77_4
