import IGBlueprint.Lib.N49_5FinDefs
import IGBlueprint.Lib.N57_2FinSep
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 49.5: the outer part of a band

`c` is a contact of the band `Z`. `Zo Z c`: the two banks behind `c`; `Xo X c`: the path before its visit of `c`.
`pre_out`: if `Z` is a band of `X`, then `Zo Z c` is a band of `Xo X c`, with the disks behind `c` (`disk_out`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {c x y z w p q : Sph} {X a : Curve} {s : Side} {Z : BankPair} {G : Set Chamber} {C : Chamber}

/-! ### The path before a time -/

theorem first_mem (a : Curve) (z : Sph) : a.firstTime {z} ∈ I := N4_1.firstTime_mem a _

theorem first_le {t : ℝ} (ht : t ∈ I) (h : a.run t = z) : a.firstTime {z} ≤ t := N4_1.firstTime_le ht h

theorem scale_mem {T v : ℝ} (hT : T ∈ I) (hv : v ∈ I) : T * v ∈ I := ⟨mul_nonneg hT.1 hv.1, (mul_le_mul hT.2 hv.2 hv.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem head_run {T v : ℝ} (hT : T ∈ I) (hv : v ∈ I) : (X.part 0 T).run v = X.run (T * v) := N48_3Fin.part_run X hT hv

section Head

variable {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
include hT

theorem div_mem {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ T) : t / T ∈ I := ⟨div_nonneg h0 hT.1.le, (div_le_one hT.1).2 ht⟩

theorem head_times {v : ℝ} : v ∈ (X.part 0 T).times z ↔ v ∈ I ∧ T * v ∈ X.times z := by
  have hTI : T ∈ I := ⟨hT.1.le, hT.2⟩
  constructor
  · rintro ⟨h1, h2⟩; rw [head_run hTI h1] at h2; exact ⟨h1, scale_mem hTI h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [head_run hTI h1]; exact h2.2⟩

theorem head_trace : z ∈ (X.part 0 T).trace ↔ z ∈ X.trace ∧ X.firstTime {z} ≤ T := by
  have hTI : T ∈ I := ⟨hT.1.le, hT.2⟩
  constructor
  · rintro ⟨v, hv, h⟩
    rw [head_run hTI hv] at h
    have h1 := scale_mem hTI hv
    exact ⟨⟨_, h1, h⟩, (first_le h1 h).trans (mul_le_of_le_one_right hT.1.le hv.2)⟩
  · rintro ⟨h1, h2⟩
    have h3 := div_mem hT (first_mem X z).1 h2
    refine ⟨_, h3, ?_⟩
    rw [head_run hTI h3, mul_div_cancel₀ _ hT.1.ne']; exact first_run h1

theorem head_first (h : z ∈ (X.part 0 T).trace) : T * (X.part 0 T).firstTime {z} = X.firstTime {z} := by
  have hTI : T ∈ I := ⟨hT.1.le, hT.2⟩
  have h1 := first_mem (X.part 0 T) z
  have h2 := (head_trace hT).1 h
  refine le_antisymm ?_ ?_
  · have h3 := div_mem hT (first_mem X z).1 h2.2
    have h4 : (X.part 0 T).run (X.firstTime {z} / T) = z := by
      rw [head_run hTI h3, mul_div_cancel₀ _ hT.1.ne']; exact first_run h2.1
    have h5 := first_le h3 h4
    rw [le_div_iff₀ hT.1] at h5; linarith
  · refine first_le (scale_mem hTI h1) ?_
    rw [← head_run hTI h1]; exact first_run h

theorem head_prec (hx : x ∈ (X.part 0 T).trace) (hy : y ∈ (X.part 0 T).trace) : (X.part 0 T).precedes x y ↔ X.precedes x y := by
  have h1 := head_first hT hx
  have h2 := head_first hT hy
  have h3 := ((head_trace hT).1 hx).1
  have h4 := ((head_trace hT).1 hy).1
  constructor
  · rintro ⟨-, -, h⟩; exact ⟨h3, h4, by rw [← h1, ← h2]; exact mul_le_mul_of_nonneg_left h hT.1.le⟩
  · rintro ⟨-, -, h⟩; rw [← h1, ← h2] at h; exact ⟨hx, hy, le_of_mul_le_mul_left h hT.1⟩

theorem head_between (hx : x ∈ (X.part 0 T).trace) (hy : y ∈ (X.part 0 T).trace) (h : X.precedes x y) :
    (X.part 0 T).between x y = X.between x y := by
  have hTI : T ∈ I := ⟨hT.1.le, hT.2⟩
  have h1 := head_first hT hx
  have h2 := head_first hT hy
  have h3 := (head_prec hT hx hy).2 h
  unfold Curve.between Curve.part
  refine N62_7Fin.ofFun_congr ?_ fun r hr => ?_
  · exact ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  · have hm := first_mem (X.part 0 T) x
    have hm' := first_mem (X.part 0 T) y
    have h4 : (X.part 0 T).firstTime {x} ≤ (X.part 0 T).firstTime {y} := h3.2.2
    have h5 : (X.part 0 T).firstTime {x} + ((X.part 0 T).firstTime {y} - (X.part 0 T).firstTime {x}) * r ∈ I :=
      ⟨by nlinarith [hm.1, hr.1], by nlinarith [hm'.2, hr.2, hr.1]⟩
    symm
    show (X.part 0 T).run _ = X.run _
    rw [show X.firstTime {x} + (X.firstTime {y} - X.firstTime {x}) * r =
      T * ((X.part 0 T).firstTime {x} + ((X.part 0 T).firstTime {y} - (X.part 0 T).firstTime {x}) * r) by rw [← h1, ← h2]; ring]
    exact head_run hTI h5

end Head

/-! ### The banks behind a point -/

theorem tail_facts (hs : a.Simple) (hc : c ∈ a.trace) (hc1 : c ≠ a.finish) :
    (a.part (a.firstTime {c}) 1).Simple ∧ (a.part (a.firstTime {c}) 1).start = c ∧ (a.part (a.firstTime {c}) 1).finish = a.finish ∧
      (a.part (a.firstTime {c}) 1).trace = {p | a.precedes c p} ∧
      ∀ p q, a.precedes c p → a.precedes c q → ((a.part (a.firstTime {c}) 1).precedes p q ↔ a.precedes p q) := by
  have h1 := first_mem a c
  have h2 : a.firstTime {c} < 1 := lt_of_le_of_ne h1.2 fun e => hc1 (by rw [← first_run hc, e]; rfl)
  have h3 := part_arc hs h1 mem1 h2
  have h4 : (a.part (a.firstTime {c}) 1).trace = {p | a.precedes c p} := by
    rw [N15_1.trace_part a h1.1 h2.le le_rfl, (N57_2Fin.prec_run hs h1 (first_run hc)).2]
  exact ⟨h3.simple, h3.start.trans (first_run hc), h3.finish, h4, fun p q hp hq => h3.prec p (h4 ▸ hp) q (h4 ▸ hq)⟩

/-- The banks behind the contact `c`. -/
def Zo (Z : BankPair) (c : Sph) : BankPair := fun s => (Z s).part ((Z s).firstTime {c}) 1

/-- The path before its first visit of `c`. -/
def Xo (X : Curve) (c : Sph) : Curve := X.part 0 (X.firstTime {c})

/-- The two walks: simple, with one order of the contacts. -/
structure Two (Z : BankPair) : Prop where
  simple : ∀ s, (Z s).Simple
  order : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y

namespace Two

variable (h : Two Z)
include h

theorem side (hx : x ∈ Z.contacts) (hy : y ∈ Z.contacts) {s r : Side} (hp : (Z s).precedes x y) : (Z r).precedes x y := by
  have h1 := h.order x hx y hy
  cases s <;> cases r <;> first | exact hp | exact h1.1 hp | exact h1.2 hp

/-- A contact lies on one side of a disk. -/
theorem dich (hz : c ∈ Z.contacts) (hC : C ∈ Z.disks) : (∀ s, (Z s).precedes c C.leave) ∨ ∀ s, (Z s).precedes C.enter c := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨s, h1⟩, r, h2⟩ := hn
  have h1' : ¬ (Z .left).precedes c C.leave := fun h' => h1 (h.side hz hC.2.1 h')
  have h2' : ¬ (Z .left).precedes C.enter c := fun h' => h2 (h.side hC.1 hz h')
  have p1 := (prec_total hC.1.1 hz.1).resolve_left h2'
  have p2 := (prec_total hz.1 hC.2.1.1).resolve_left h1'
  have hm : c ∈ (Z.across C .left).trace := (mem_arc (h.simple _) (hC.2.2.1 _)).2 ⟨p2, p1⟩
  rw [trace_ends] at hm
  have q := between_arc (h.simple .left) (hC.2.2.1 .left) (disk_ne hC)
  rcases hm with hm | hm | hm
  · exact h1' (by rw [hm, show (Z.across C .left).start = C.leave from q.start]; exact ⟨hC.2.1.1, hC.2.1.1, le_rfl⟩)
  · exact h2' (by rw [hm, show (Z.across C .left).finish = C.enter from q.finish]; exact ⟨hC.1.1, hC.1.1, le_rfl⟩)
  · exact edge_free h.simple h.order hC hm hz

variable (hc : c ∈ Z.contacts) (h1 : ∀ s, c ≠ (Z s).finish)
include hc h1

theorem tail (s : Side) : (Zo Z c s).Simple ∧ (Zo Z c s).start = c ∧ (Zo Z c s).finish = (Z s).finish ∧
    (Zo Z c s).trace = {p | (Z s).precedes c p} ∧
      ∀ p q, (Z s).precedes c p → (Z s).precedes c q → ((Zo Z c s).precedes p q ↔ (Z s).precedes p q) :=
  tail_facts (h.simple s) (contact_on s hc) (h1 s)

theorem out_contact : p ∈ (Zo Z c).contacts ↔ p ∈ Z.contacts ∧ (Z .left).precedes c p := by
  show p ∈ (Zo Z c .left).trace ∩ (Zo Z c .right).trace ↔ _
  rw [(h.tail hc h1 .left).2.2.2.1, (h.tail hc h1 .right).2.2.2.1]
  constructor
  · rintro ⟨a, b⟩; exact ⟨⟨a.2.1, b.2.1⟩, a⟩
  · rintro ⟨a, b⟩; exact ⟨b, h.side hc a b⟩

theorem out_two : Two (Zo Z c) := by
  refine ⟨fun s => (h.tail hc h1 s).1, fun x hx y hy => ?_⟩
  have hx' := (h.out_contact hc h1).1 hx
  have hy' := (h.out_contact hc h1).1 hy
  rw [(h.tail hc h1 .left).2.2.2.2 x y hx'.2 hy'.2, (h.tail hc h1 .right).2.2.2.2 x y (h.side hc hx'.1 hx'.2) (h.side hc hy'.1 hy'.2)]
  exact h.order x hx'.1 y hy'.1

/-- The arcs behind `c` are arcs of the banks. -/
theorem out_between (s : Side) (hx : (Z s).precedes c x) (hp : (Z s).precedes x y) (hxy : x ≠ y) :
    (Zo Z c s).between x y = (Z s).between x y := by
  obtain ⟨t1, -, -, t4, t5⟩ := h.tail hc h1 s
  have hy : (Z s).precedes c y := N57_2Fin.prec_trans hx hp
  have hp' := (t5 x y hx hy).2 hp
  have a1 := between_arc t1 hp' hxy
  have a2 := between_arc (h.simple s) hp hxy
  refine N9_4Fin.simple_eq a1.simple a2.simple ?_ (a1.start.trans a2.start.symm) (a1.finish.trans a2.finish.symm)
  ext w
  rw [mem_arc t1 hp', mem_arc (h.simple s) hp]
  constructor
  · rintro ⟨b1, b2⟩
    have hw : (Z s).precedes c w := by have := b1.2.1; rw [t4] at this; exact this
    exact ⟨(t5 x w hx hw).1 b1, (t5 w y hw hy).1 b2⟩
  · rintro ⟨b1, b2⟩
    have hw : (Z s).precedes c w := N57_2Fin.prec_trans hx b1
    exact ⟨(t5 x w hx hw).2 b1, (t5 w y hw hy).2 b2⟩

theorem out_across (hC : C ∈ Z.disks) (hl : ∀ s, (Z s).precedes c C.leave) (s : Side) : (Zo Z c).across C s = Z.across C s :=
  h.out_between hc h1 s (hl s) (hC.2.2.1 s) (disk_ne hC)

/-- **The disks behind `c`.** -/
theorem disk_out : C ∈ (Zo Z c).disks ↔ C ∈ Z.disks ∧ ∀ s, (Z s).precedes c C.leave := by
  constructor
  · intro hC
    have hne := disk_ne hC
    obtain ⟨e1, e2, e3, f, hf, hb⟩ := hC
    have e1' := (h.out_contact hc h1).1 e1
    have e2' := (h.out_contact hc h1).1 e2
    have hl : ∀ s, (Z s).precedes c C.leave := fun s => h.side hc e2'.1 e2'.2
    have he : ∀ s, (Z s).precedes c C.enter := fun s => h.side hc e1'.1 e1'.2
    have e3' : ∀ s, (Z s).precedes C.leave C.enter := fun s => ((h.tail hc h1 s).2.2.2.2 _ _ (hl s) (he s)).1 (e3 s)
    refine ⟨⟨e1'.1, e2'.1, e3', f, hf, fun s => ?_⟩, hl⟩
    rw [hb s]; unfold BankPair.across
    rw [h.out_between hc h1 s (hl s) (e3' s) hne]
  · rintro ⟨hC, hl⟩
    have hac := h.out_across hc h1 hC hl
    have hne := disk_ne hC
    obtain ⟨e1, e2, e3, f, hf, hb⟩ := hC
    have he : ∀ s, (Z s).precedes c C.enter := fun s => N57_2Fin.prec_trans (hl s) (e3 s)
    exact ⟨(h.out_contact hc h1).2 ⟨e1, he _⟩, (h.out_contact hc h1).2 ⟨e2, hl _⟩,
      fun s => ((h.tail hc h1 s).2.2.2.2 _ _ (hl s) (he s)).2 (e3 s), f, hf, fun s => by rw [hac]; exact hb s⟩

end Two

theorem two_of (h : Pre Z G X) : Two Z := ⟨fun s => (h.walk s).1, h.order⟩

end IGBlueprint.Lib.N49_5Fin
