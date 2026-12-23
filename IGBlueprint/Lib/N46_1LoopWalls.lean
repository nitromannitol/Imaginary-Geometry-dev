import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_5Cells
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_8PropWalls
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N29_2D

/-! Node 46.1, the two walls of the sector at `K ≥ 8`: two proper lines which do not meet, with a nonempty
connected strip between them on which `exp` is injective. The only points of the walls which `exp` identifies are
a point of the first wall and its translate by `-2πi` on the second, and these identifications keep the order. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

/-- The turn `-2π` in the imaginary direction. -/
def turn : ℝ := -(2 * Real.pi)

/-- The two walls of a sector at `K ≥ 8`. -/
structure TwoWalls (f g : ℝ → ℂ) : Prop where
  hf : ProperLine f
  hg : ProperLine g
  dis : Disjoint (range f) (range g)
  ne : (upSet f ∩ downSet g).Nonempty
  conn : IsPreconnected (upSet f ∩ downSet g)
  inj : InjOn Complex.exp (upSet f ∩ downSet g)

section Sides

variable {h : ℝ → ℂ}

theorem side_of (hh : ProperLine h) {C : Set ℂ} (hC : IsPreconnected C) (hd : Disjoint C (range h)) :
    C ⊆ upSet h ∨ C ⊆ downSet h := by
  obtain ⟨ou, od, dud, un, -⟩ := hh.sides'
  refine hC.subset_or_subset ou od dud fun z hz => ?_
  rw [un]
  exact fun hr => disjoint_left.1 hd hz hr

theorem up_of_mem (hh : ProperLine h) {C : Set ℂ} (hC : IsPreconnected C) (hd : Disjoint C (range h))
    {z : ℂ} (hz : z ∈ C) (hu : z ∈ upSet h) : C ⊆ upSet h := by
  rcases side_of hh hC hd with hc | hc
  · exact hc
  · exact absurd (hc hz) fun hdn => disjoint_left.1 hh.sides'.2.2.1 hu hdn

theorem exists_high (hh : ProperLine h) : ∃ Y : ℝ, ∀ y ≥ Y, (y : ℂ) * I ∈ upSet h :=
  hh.sides'.2.2.2.2.2.2.1

theorem exists_low (hh : ProperLine h) : ∃ Y : ℝ, ∀ y ≤ Y, (y : ℂ) * I ∈ downSet h :=
  hh.sides'.2.2.2.2.2.2.2.1

theorem range_up (hh : ProperLine h) : range h ⊆ closure (upSet h) :=
  fun _ hz => (hh.subset_closure_sides hz).1

theorem range_down (hh : ProperLine h) : range h ⊆ closure (downSet h) :=
  fun _ hz => (hh.subset_closure_sides hz).2

theorem up_disj_range (hh : ProperLine h) : Disjoint (upSet h) (range h) := by
  have un := hh.sides'.2.2.2.1
  refine disjoint_left.2 fun z hz hr => ?_
  have : z ∈ (range h)ᶜ := un ▸ Or.inl hz
  exact this hr

theorem down_disj_range (hh : ProperLine h) : Disjoint (downSet h) (range h) := by
  have un := hh.sides'.2.2.2.1
  refine disjoint_left.2 fun z hz hr => ?_
  have : z ∈ (range h)ᶜ := un ▸ Or.inr hz
  exact this hr

theorem mem_side (hh : ProperLine h) {z : ℂ} (hz : z ∉ range h) : z ∈ upSet h ∨ z ∈ downSet h := by
  have un := hh.sides'.2.2.2.1
  have : z ∈ (range h)ᶜ := hz
  rwa [← un] at this

end Sides

/-- The translate of a line by `-2πi`. -/
def sh (h : ℝ → ℂ) : ℝ → ℂ := fun t => h t + (turn : ℂ) * I

theorem sh_line {h : ℝ → ℂ} (hh : ProperLine h) : ProperLine (sh h) :=
  IGBlueprint.Lib.N29_8Prop.properLine_add hh _

theorem up_sh (h : ℝ → ℂ) : upSet (sh h) = vshift turn '' upSet h := upSet_translate turn h

theorem down_sh (h : ℝ → ℂ) : downSet (sh h) = vshift turn '' downSet h := downSet_translate turn h

theorem range_sh (h : ℝ → ℂ) : range (sh h) = vshift turn '' range h := range_vshift turn h

theorem exp_turn (z : ℂ) : Complex.exp (vshift turn z) = Complex.exp z := by
  rw [vshift_apply, Complex.exp_add]
  have : Complex.exp ((turn : ℂ) * I) = 1 := by
    have e : (turn : ℂ) * I = -(2 * Real.pi * I) := by
      unfold turn; push_cast; ring
    rw [e, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [this, mul_one]

theorem vshift_ne (z : ℂ) : vshift turn z ≠ z := by
  intro h
  rw [vshift_apply] at h
  have : (turn : ℂ) * I = 0 := by linear_combination h
  have h2 : (turn : ℂ) = 0 := (mul_eq_zero.1 this).resolve_right I_ne_zero
  have h3 : turn = 0 := by exact_mod_cast h2
  unfold turn at h3
  linarith [Real.pi_pos]

/-- `n` turns. -/
def turns (n : ℕ) (z : ℂ) : ℂ := z + (n : ℂ) * ((turn : ℂ) * I)

theorem turns_zero (z : ℂ) : turns 0 z = z := by simp [turns]

theorem turns_succ (n : ℕ) (z : ℂ) : turns (n + 1) z = vshift turn (turns n z) := by
  rw [vshift_apply]; unfold turns; push_cast; ring

theorem turns_succ' (n : ℕ) (z : ℂ) : turns (n + 1) z = turns n (vshift turn z) := by
  rw [vshift_apply]; unfold turns; push_cast; ring

theorem turns_mem {S : Set ℂ} (hS : MapsTo (vshift turn) S S) {z : ℂ} (hz : z ∈ S) (n : ℕ) :
    turns n z ∈ S := by
  induction n with
  | zero => rwa [turns_zero]
  | succ n ih => rw [turns_succ]; exact hS ih

/-- Two points with the same exponential differ by a whole number of turns. -/
theorem turns_of_exp {z w : ℂ} (h : Complex.exp z = Complex.exp w) :
    ∃ n : ℕ, z = turns n w ∨ w = turns n z := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨n, Or.inr ?_⟩
    unfold turns turn
    rw [hk]; push_cast; ring
  · refine ⟨n, Or.inl ?_⟩
    unfold turns turn
    rw [hk]; push_cast; ring

namespace TwoWalls

variable {f g : ℝ → ℂ} (w : TwoWalls f g)
include w

theorem range_g_up : range g ⊆ upSet f := by
  have hgp : IsPreconnected (range g) := isPreconnected_range w.hg.cont
  rcases side_of w.hf hgp w.dis.symm with h | h
  · exact h
  exfalso
  have cl : IsPreconnected (closure (upSet f)) := w.hf.sides'.2.2.2.2.1.closure
  have d : Disjoint (closure (upSet f)) (range g) :=
    (w.hf.disjoint_closure_up.mono_left h).symm
  obtain ⟨Y1, h1⟩ := exists_high w.hf
  obtain ⟨Y2, h2⟩ := exists_high w.hg
  have m := h1 (max Y1 Y2) (le_max_left _ _)
  have sub : closure (upSet f) ⊆ upSet g :=
    up_of_mem w.hg cl d (subset_closure m) (h2 _ (le_max_right _ _))
  obtain ⟨z, hz1, hz2⟩ := w.ne
  exact disjoint_left.1 w.hg.sides'.2.2.1 (sub (subset_closure hz1)) hz2

theorem above : Above f g := w.range_g_up.trans subset_closure

theorem range_f_down : range f ⊆ downSet g := by
  intro z hz
  have c := Above.dual w.hf w.hg w.above hz
  rcases mem_side w.hg (fun h => disjoint_left.1 w.dis hz h) with h | h
  · exact absurd c fun c => disjoint_left.1 w.hg.disjoint_closure_down h c
  · exact h

theorem range_f_closure : range f ⊆ closure (upSet f ∩ downSet g) := by
  intro z hz
  rw [inter_comm]
  exact w.hg.sides'.2.1.inter_closure ⟨w.range_f_down hz, range_up w.hf hz⟩

theorem range_g_closure : range g ⊆ closure (upSet f ∩ downSet g) := by
  intro z hz
  exact w.hf.sides'.1.inter_closure ⟨w.range_g_up hz, range_down w.hg hz⟩

/-- The closed sector of the walls is the closure of the open one. -/
theorem closed_eq : closure (upSet f) ∩ closure (downSet g) = closure (upSet f ∩ downSet g) := by
  refine Subset.antisymm ?_ (subset_inter (closure_mono inter_subset_left) (closure_mono inter_subset_right))
  rintro z ⟨hu, hd⟩
  by_cases hf : z ∈ range f
  · exact w.range_f_closure hf
  by_cases hg : z ∈ range g
  · exact w.range_g_closure hg
  refine subset_closure ⟨?_, ?_⟩
  · rcases mem_side w.hf hf with h | h
    · exact h
    · exact absurd hu fun c => disjoint_left.1 w.hf.disjoint_closure_up h c
  · rcases mem_side w.hg hg with h | h
    · exact absurd hd fun c => disjoint_left.1 w.hg.disjoint_closure_down h c
    · exact h

theorem shifted_down : vshift turn '' (upSet f ∩ downSet g) ⊆ downSet f := by
  set V := upSet f ∩ downSet g with hV
  have Vo : IsOpen V := w.hf.sides'.1.inter w.hg.sides'.2.1
  have eV : vshift turn '' V = upSet (sh f) ∩ downSet (sh g) := by
    rw [up_sh, down_sh, hV, image_inter (vshift turn).injective]
  have d1 : Disjoint (vshift turn '' V) V := by
    refine disjoint_left.2 ?_
    rintro z ⟨y, hy, rfl⟩ hz
    exact vshift_ne y (w.inj hz hy (exp_turn y))
  have d2 : Disjoint (vshift turn '' V) (closure V) :=
    d1.closure_right ((vshift turn).isOpenMap _ Vo)
  have df : Disjoint (vshift turn '' V) (range f) := d2.mono_right w.range_f_closure
  have dg : Disjoint (vshift turn '' V) (range g) := d2.mono_right w.range_g_closure
  have pc : IsPreconnected (vshift turn '' V) := w.conn.image _ (vshift turn).continuous.continuousOn
  rcases side_of w.hf pc df with hu | hd
  swap
  · exact hd
  exfalso
  rcases side_of w.hg pc dg with hgu | hgd
  swap
  · obtain ⟨y, hy⟩ := w.ne
    have m : vshift turn y ∈ vshift turn '' V := mem_image_of_mem _ hy
    exact disjoint_left.1 d1 m ⟨hu m, hgd m⟩
  have rsub : range (sh f) ⊆ closure (upSet g) := by
    rw [range_sh]
    refine (image_mono w.range_f_closure).trans ?_
    rw [(vshift turn).image_closure]
    exact closure_mono hgu
  have s1 : upSet (sh f) ⊆ upSet g := Above.up_subset w.hg (sh_line w.hf) rsub
  have s2 : upSet g ⊆ upSet f := Above.up_subset w.hf w.hg w.above
  have maps : MapsTo (vshift turn) (upSet f) (upSet f) := by
    intro z hz
    refine s2 (s1 ?_)
    rw [up_sh]
    exact mem_image_of_mem _ hz
  obtain ⟨Y1, h1⟩ := exists_high w.hf
  obtain ⟨Y2, h2⟩ := exists_low w.hf
  obtain ⟨n, hn⟩ := exists_nat_ge ((Y1 - Y2) / (2 * Real.pi))
  have hn' : Y1 - Y2 ≤ n * (2 * Real.pi) := (div_le_iff₀ (by positivity)).1 hn
  have m := turns_mem maps (h1 Y1 le_rfl) n
  have e : turns n ((Y1 : ℂ) * I) = ((Y1 - n * (2 * Real.pi) : ℝ) : ℂ) * I := by
    unfold turns turn; push_cast; ring
  rw [e] at m
  exact disjoint_left.1 w.hf.sides'.2.2.1 m (h2 _ (by linarith))

theorem sh_g_closure : range (sh g) ⊆ closure (downSet f) := by
  rw [range_sh]
  refine (image_mono w.range_g_closure).trans ?_
  rw [(vshift turn).image_closure]
  exact closure_mono w.shifted_down

theorem up_f_sh_g : upSet f ⊆ upSet (sh g) := by
  have d : Disjoint (upSet f) (range (sh g)) :=
    w.hf.disjoint_closure_down.mono_right w.sh_g_closure
  obtain ⟨Y1, h1⟩ := exists_high w.hf
  obtain ⟨Y2, h2⟩ := exists_high (sh_line w.hg)
  exact up_of_mem (sh_line w.hg) w.hf.sides'.2.2.2.2.1 d (h1 (max Y1 Y2) (le_max_left _ _))
    (h2 _ (le_max_right _ _))

theorem above_sh_g_f : Above (sh g) f := (range_up w.hf).trans (closure_mono w.up_f_sh_g)

theorem sh_f_down : range (sh f) ⊆ downSet f := by
  have s1 : downSet (sh g) ⊆ downSet f := Above.down_subset (sh_line w.hg) w.hf w.above_sh_g_f
  refine Subset.trans ?_ s1
  rw [range_sh, down_sh]
  exact image_mono w.range_f_down

theorem sh_f_disj : Disjoint (range f) (range (sh f)) :=
  ((down_disj_range w.hf).mono_left w.sh_f_down).symm

theorem up_f_sh_f : upSet f ⊆ upSet (sh f) := by
  have a1 : range (sh g) ⊆ upSet (sh f) := by
    rw [range_sh, up_sh]
    exact image_mono w.range_g_up
  have s1 : upSet (sh g) ⊆ upSet (sh f) :=
    Above.up_subset (sh_line w.hf) (sh_line w.hg) (a1.trans subset_closure)
  exact w.up_f_sh_g.trans s1

theorem down_maps : MapsTo (vshift turn) (downSet f) (downSet f) := by
  have a : Above (sh f) f := (range_up w.hf).trans (closure_mono w.up_f_sh_f)
  have s : downSet (sh f) ⊆ downSet f := Above.down_subset (sh_line w.hf) w.hf a
  intro z hz
  refine s ?_
  rw [down_sh]
  exact mem_image_of_mem _ hz

theorem turns_f (t : ℝ) (n : ℕ) : turns (n + 1) (f t) ∈ downSet f := by
  rw [turns_succ']
  refine turns_mem w.down_maps (w.sh_f_down ?_) n
  rw [range_sh]
  exact mem_image_of_mem _ (mem_range_self t)

theorem down_closure_maps : MapsTo (vshift turn) (closure (downSet f)) (closure (downSet f)) :=
  w.down_maps.closure (vshift turn).continuous

theorem turns_g (t : ℝ) (n : ℕ) : turns (n + 1) (g t) ∈ closure (downSet f) := by
  rw [turns_succ']
  refine turns_mem w.down_closure_maps (w.sh_g_closure ?_) n
  rw [range_sh]
  exact mem_image_of_mem _ (mem_range_self t)

theorem injective_f {s t : ℝ} (h : Complex.exp (f s) = Complex.exp (f t)) : s = t := by
  have key : ∀ s t : ℝ, ∀ n : ℕ, f s = turns n (f t) → s = t := by
    intro s t n e
    cases n with
    | zero => rw [turns_zero] at e; exact w.hf.inj e
    | succ n =>
      exact absurd (mem_range_self s) fun hr =>
        disjoint_left.1 (down_disj_range w.hf) (e ▸ w.turns_f t n) hr
  obtain ⟨n, e | e⟩ := turns_of_exp h
  · exact key s t n e
  · exact (key t s n e).symm

theorem injective_g {s t : ℝ} (h : Complex.exp (g s) = Complex.exp (g t)) : s = t := by
  have key : ∀ s t : ℝ, ∀ n : ℕ, g s = turns n (g t) → s = t := by
    intro s t n e
    cases n with
    | zero => rw [turns_zero] at e; exact w.hg.inj e
    | succ n =>
      exact absurd (e ▸ w.turns_g t n : g s ∈ closure (downSet f)) fun c =>
        disjoint_left.1 w.hf.disjoint_closure_down (w.range_g_up (mem_range_self s)) c
  obtain ⟨n, e | e⟩ := turns_of_exp h
  · exact key s t n e
  · exact (key t s n e).symm

/-- The walls meet through `exp` only at a point of the first and its translate on the second. -/
theorem meet {s t : ℝ} (h : Complex.exp (f s) = Complex.exp (g t)) : f s = sh g t := by
  obtain ⟨n, e | e⟩ := turns_of_exp h
  · -- the point of the first wall is below the point of the second
    cases n with
    | zero =>
      rw [turns_zero] at e
      exact absurd (mem_range_self s) fun hr => disjoint_left.1 w.dis hr (e ▸ mem_range_self t)
    | succ n =>
      cases n with
      | zero =>
        rw [e]
        show turns 1 (g t) = g t + (turn : ℂ) * I
        unfold turns; push_cast; ring
      | succ n =>
        exfalso
        have m : turns (n + 2) (g t) ∈ closure (downSet (sh f)) := by
          have maps : MapsTo (vshift turn) (closure (downSet (sh f))) (closure (downSet (sh f))) := by
            refine MapsTo.closure ?_ (vshift turn).continuous
            intro z hz
            rw [down_sh] at hz ⊢
            obtain ⟨y, hy, rfl⟩ := hz
            exact mem_image_of_mem _ (w.down_maps hy)
          rw [turns_succ']
          have m1 : turns 0 (vshift turn (g t)) ∈ closure (downSet f) := by
            rw [turns_zero]
            refine w.sh_g_closure ?_
            rw [range_sh]
            exact mem_image_of_mem _ (mem_range_self t)
          have m2 : turns 1 (vshift turn (g t)) ∈ closure (downSet (sh f)) := by
            rw [turns_succ, turns_zero, down_sh, ← (vshift turn).image_closure]
            rw [turns_zero] at m1
            exact mem_image_of_mem _ m1
          have e2 : turns (n + 1) (vshift turn (g t)) = turns n (turns 1 (vshift turn (g t))) := by
            unfold turns; push_cast; ring
          rw [e2]
          exact turns_mem maps m2 n
        rw [← e] at m
        have dr : Disjoint (range f) (downSet (sh f)) := by
          have a : Above (sh f) f := (range_up w.hf).trans (closure_mono w.up_f_sh_f)
          refine disjoint_left.2 fun z hz hd => ?_
          have : z ∈ downSet f := Above.down_subset (sh_line w.hf) w.hf a hd
          exact disjoint_left.1 (down_disj_range w.hf) this hz
        have up : f s ∈ upSet (sh f) := by
          rcases mem_side (sh_line w.hf) (fun h => disjoint_left.1 w.sh_f_disj (mem_range_self s) h) with
            h' | h'
          · exact h'
          · exact absurd h' fun hd => disjoint_left.1 dr (mem_range_self s) hd
        exact disjoint_left.1 (sh_line w.hf).disjoint_closure_down up m
  · -- the point of the second wall is below the point of the first
    exfalso
    cases n with
    | zero =>
      rw [turns_zero] at e
      exact disjoint_left.1 w.dis (mem_range_self s) (e ▸ mem_range_self t)
    | succ n =>
      have m : g t ∈ downSet f := e ▸ w.turns_f s n
      exact disjoint_left.1 w.hf.sides'.2.2.1 (w.range_g_up (mem_range_self t)) m

/-- The identifications keep the order. -/
theorem order {s s' t t' : ℝ} (h : f s = sh g t) (h' : f s' = sh g t') (hs : s < s') : t < t' := by
  by_contra hlt
  have htt : t' ≤ t := not_lt.1 hlt
  set a : Passage := ⟨univ, sh g, fun _ _ => 0, 0⟩ with ha
  set c : Passage := ⟨univ, f, fun _ _ => 0, 0⟩ with hc
  have al : a.line := ⟨rfl, (sh_line w.hg).cont, (sh_line w.hg).inj, (sh_line w.hg).lo, (sh_line w.hg).hi⟩
  have cl : c.line := ⟨rfl, w.hf.cont, w.hf.inj, w.hf.lo, w.hf.hi⟩
  have ap : ProperLine a.pos := sh_line w.hg
  have cp : ProperLine c.pos := w.hf
  have mem : ∀ (p : Passage), ProperLine p.pos → ∀ r : ℝ, pt (dia (p.pos r)) ∈ p.packedLine.trace := by
    intro p hp r
    rw [packedLine_eq, (curve_facts (line_facts hp).1 (line_facts hp).2).2.1]
    refine ⟨logistic r, Ioo_subset_Icc_self (logistic_mem r), ?_⟩
    show pt (phi p.pos (logistic r)) = _
    rw [phi_logistic]
  have pins : ∀ (q r : ℝ), f q = sh g r → pt (dia (f q)) ∈ Pins a c := by
    intro q r e
    refine ⟨?_, mem c cp q⟩
    rw [e]
    exact mem a ap r
  have prec : ∀ (p : Passage), ProperLine p.pos → ∀ q r : ℝ,
      (p.packedLine.precedes (pt (dia (p.pos q))) (pt (dia (p.pos r))) ↔ q ≤ r) := by
    intro p hp q r
    rw [← phi_logistic p.pos q, ← phi_logistic p.pos r,
      precedes_line p hp (Ioo_subset_Icc_self (logistic_mem q)) (Ioo_subset_Icc_self (logistic_mem r))]
    constructor
    · intro hh
      rcases le_or_gt q r with h1 | h1
      · exact h1
      · have l1 : logistic r < logistic q := by
          rcases lt_trichotomy (logistic r) (logistic q) with h2 | h2 | h2
          · exact h2
          · have h3 := congrArg logit h2
            rw [logit_logistic, logit_logistic] at h3
            exact absurd h3 h1.ne
          · have h3 := logit_lt_logit (logistic_mem q) (logistic_mem r) h2
            rw [logit_logistic, logit_logistic] at h3
            exact absurd h3 (not_lt.2 h1.le)
        exact absurd hh (not_le.2 l1)
    · intro hh
      rcases le_or_gt (logistic q) (logistic r) with h1 | h1
      · exact h1
      · have h3 := logit_lt_logit (logistic_mem r) (logistic_mem q) h1
        rw [logit_logistic, logit_logistic] at h3
        exact absurd h3 (not_lt.2 hh)
  have key := order_of_above al cl (show Above a.pos c.pos from w.above_sh_g_f)
  have p1 : a.packedLine.precedes (pt (dia (f s'))) (pt (dia (f s))) := by
    rw [h, h']
    exact (prec a ap t' t).2 htt
  have p2 := key _ (pins s' t' h') _ (pins s t h) p1
  exact absurd ((prec c cp s' s).1 p2) (not_le.2 hs)

end TwoWalls

end IGBlueprint.Lib.N46_1
