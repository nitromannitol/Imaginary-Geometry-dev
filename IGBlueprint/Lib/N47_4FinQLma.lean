import IGBlueprint.Lib.N47_4FinClk
import IGBlueprint.Lib.N64_5FinWek
import IGBlueprint.Lib.N64_5FinSid

/-!
# Node 47.4: the limit of late bands, part 1

`Lm K X Z`: the walks `Z` start at the target zero, the path `X` ends there and is there only at the end, and for every neighbourhood `V` of zero there
are late times `τ` and bands `Y` of `X.part 0 τ` whose walks are those of `Z` outside of `V` (`Lt`).

* `trace_iff`, `prec_iff'`, `cell_tr`: points, order and cells away from `V` agree.
* `inner`: zero is the only contact in the disc. `exists_first`: the first contact `e` behind zero; it is the end of the last cell of every late band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free prec_iff contact_on disk_ne mem0 mem1 run_mem prec_eq first_run prec_total)

local notation "I" => unitInterval

/-- A late band `Y` of the path `X` up to the time `τ`. -/
structure Lt (K : ℝ) (X : Curve) (Z Y : BankPair) (τ : ℝ) (V : Region) : Prop where
  time : τ ∈ Ioo (0 : ℝ) 1
  bnd : Bnd K Y (X.part 0 τ) (X.run τ)
  sub : V ⊆ disc
  tail : ∀ s, Joined V (Z s) (Y s)

/-- Two walks which are limits of the walks of late bands. -/
structure Lm (K : ℝ) (X : Curve) (Z : BankPair) : Prop where
  hK : 8 ≤ K
  simple : ∀ s, (Z s).Simple
  start : ∀ s, (Z s).run 0 = pt 0
  finish : ∀ s, (Z s).run 1 = X.run 0
  opening : X.run 0 ∉ disc
  stop : X.run 1 = pt 0
  zero : ∀ t ∈ Ico (0 : ℝ) 1, X.run t ≠ pt 0
  late : ∀ V ∈ 𝓝 (pt 0), ∀ t < (1 : ℝ), ∃ τ Y V', t < τ ∧ V' ⊆ V ∧ Lt K X Z Y τ V'

theorem zero_disc : pt 0 ∈ disc := ⟨0, by simp [IGBlueprint.D], rfl⟩

/-- Cells away from `V` are cells of the other pair. -/
theorem cell_tr {Z Y : BankPair} {V : Region} (hZ : ∀ s, (Z s).Simple) (hY : ∀ s, (Y s).Simple) (hJ : ∀ s, Joined V (Z s) (Y s)) {C : Chamber}
    (hC : C ∈ Z.disks) (hl : C.leave ∉ V) (he : C.enter ∉ V) :
    C ∈ Y.disks ∧ ∀ s, (Y.across C s).openTrace = (Z.across C s).openTrace := by
  have h1 : ∀ s, (Y s).precedes C.leave C.enter ∧ (Y.across C s).openTrace = (Z.across C s).openTrace := fun s => by
    obtain ⟨φ, a, b, hφ⟩ := exists_clk (hZ s) (hY s) (hJ s)
    exact hφ.arc (hZ s) (hY s) hl (disk_ne hC) (hC.2.2.1 s)
  have h2 : ∀ {w}, w ∈ Z.contacts → w ∉ V → w ∈ Y.contacts := fun {w} hw hn => by
    have h3 : ∀ s, w ∈ (Y s).trace := fun s => by
      obtain ⟨φ, a, b, hφ⟩ := exists_clk (hZ s) (hY s) (hJ s)
      exact hφ.trace (contact_on s hw) hn
    exact ⟨h3 .left, h3 .right⟩
  obtain ⟨f, hf, hb⟩ := hC.2.2.2
  exact ⟨⟨h2 hC.1 he, h2 hC.2.1 hl, fun s => (h1 s).1, f, hf, fun s => (hb s).trans (h1 s).2.symm⟩, fun s => (h1 s).2⟩

variable {K τ : ℝ} {X : Curve} {Z Y : BankPair} {V : Region} {s : Side} {w p q e : Sph} {C T : Chamber}

namespace Lm

variable (h : Lm K X Z) (y : Lt K X Z Y τ V)
include h y

theorem trace_iff (hw : w ∉ V) : w ∈ (Z s).trace ↔ w ∈ (Y s).trace := by
  obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple s) (y.bnd.simple s) (y.tail s)
  obtain ⟨φ', a', b', hφ'⟩ := exists_clk (y.bnd.simple s) (h.simple s) (y.tail s).symm
  exact ⟨fun h1 => hφ.trace h1 hw, fun h1 => hφ'.trace h1 hw⟩

theorem con_iff (hw : w ∉ V) : w ∈ Z.contacts ↔ w ∈ Y.contacts :=
  and_congr (h.trace_iff y hw) (h.trace_iff y hw)

theorem tip_mem : X.run τ ∈ V := by
  obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple .left) (y.bnd.simple .left) (y.tail .left)
  rw [← y.bnd.start .left]; exact hφ.ind 0 ⟨le_rfl, hφ.hb.1.le⟩

omit h y in
theorem prec_self {c : Curve} : c.precedes p p ↔ p ∈ c.trace := by unfold Curve.precedes; simp

theorem prec_iff' (hp : p ∉ V) : (Z s).precedes p q ↔ (Y s).precedes p q := by
  by_cases hpq : p = q
  · subst hpq; rw [prec_self, prec_self]; exact h.trace_iff y hp
  obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple s) (y.bnd.simple s) (y.tail s)
  obtain ⟨φ', a', b', hφ'⟩ := exists_clk (y.bnd.simple s) (h.simple s) (y.tail s).symm
  exact ⟨fun h1 => (hφ.arc (h.simple s) (y.bnd.simple s) hp hpq h1).1, fun h1 => (hφ'.arc (y.bnd.simple s) (h.simple s) hp hpq h1).1⟩

/-- A cell of the late band which is not the last one is a cell of the limit. -/
theorem old (hC : C ∈ Y.disks) (hl : C.leave ∉ disc) : C ∈ Z.disks ∧ ∀ s, (Z.across C s).openTrace = (Y.across C s).openTrace :=
  cell_tr y.bnd.simple h.simple (fun s => (y.tail s).symm) hC (fun hh => hl (y.sub hh)) fun hh => y.bnd.enter_off hC (y.sub hh)

/-- A cell of the limit with ends on the circle is a cell of every late band. -/
theorem new (hC : C ∈ Z.disks) (hl : C.leave ∉ disc) (he : C.enter ∉ disc) :
    C ∈ Y.disks ∧ ∀ s, (Y.across C s).openTrace = (Z.across C s).openTrace :=
  cell_tr h.simple y.bnd.simple y.tail hC (fun hh => hl (y.sub hh)) fun hh => he (y.sub hh)

/-- The closed late band is the trace of the path up to its time. -/
theorem band_eq : Y.closed = X.run '' Icc 0 τ := by
  rw [← y.bnd.band.2.2.2 h.hK]
  exact N47_3Fin.trace_part X le_rfl y.time.1.le y.time.2.le

theorem zero_off : pt 0 ∉ Y.closed := by
  rw [h.band_eq y]
  rintro ⟨t, ht, e⟩
  exact h.zero t ⟨ht.1, ht.2.trans_lt y.time.2⟩ e

omit y in
/-- A late band outside of a point. -/
theorem off (hw : w ≠ pt 0) {t : ℝ} (ht : t < 1) : ∃ τ Y V, t < τ ∧ w ∉ V ∧ Lt K X Z Y τ V := by
  obtain ⟨τ, Y, V, h1, h2, h3⟩ := h.late {w}ᶜ (isOpen_compl_singleton.mem_nhds hw.symm) t ht
  exact ⟨τ, Y, V, h1, fun hh => h2 hh rfl, h3⟩

omit y in
theorem zero_mem : pt 0 ∈ Z.contacts := ⟨⟨0, mem0, h.start .left⟩, ⟨0, mem0, h.start .right⟩⟩

omit y in
/-- **The only contact in the disc is zero.** -/
theorem inner (hw : w ∈ Z.contacts) (hd : w ∈ disc) : w = pt 0 := by
  by_contra hne
  obtain ⟨τ, Y, V, -, h2, y⟩ := h.off hne one_pos
  exact h2 ((y.bnd.inner ((h.con_iff y h2).1 hw) hd).symm ▸ h.tip_mem y)

omit y in
theorem meet : Z.contacts ∩ disc = {pt 0} := by
  ext w
  constructor
  · exact fun hw => h.inner hw.1 hw.2
  · rintro rfl; exact ⟨h.zero_mem, zero_disc⟩

omit y in
/-- Zero comes first. -/
theorem zero_prec : (Z s).precedes (pt 0) p ↔ p ∈ (Z s).trace := by
  constructor
  · exact fun h1 => h1.2.1
  · rintro ⟨t, ht, rfl⟩
    rw [← h.start s]; exact (prec_iff (h.simple s) mem0 ht).2 ht.1

omit y in
theorem prec_zero : (Z s).precedes p (pt 0) ↔ p = pt 0 := by
  constructor
  · exact fun h1 => prec_eq h1 (h.zero_prec.2 h1.1)
  · rintro rfl; exact h.zero_prec.2 (contact_on s h.zero_mem)

/-- The end of the last cell of a late band comes before every contact but zero. -/
theorem first_con (hT : T ∈ Y.disks) (hTl : T.leave = X.run τ) :
    T.enter ∈ Z.contacts ∧ T.enter ∉ disc ∧ ∀ p ∈ Z.contacts, p ≠ pt 0 → ∀ s, (Z s).precedes T.enter p := by
  have he := y.bnd.enter_off hT
  have heV : T.enter ∉ V := fun hh => he (y.sub hh)
  refine ⟨(h.con_iff y heV).2 hT.1, he, fun p hp hp0 s => ?_⟩
  have hpd : p ∉ disc := fun hh => hp0 (h.inner hp hh)
  have hpV : p ∉ V := fun hh => hpd (y.sub hh)
  have hpY := (h.con_iff y hpV).1 hp
  by_cases hpe : p = T.enter
  · rw [hpe]; exact prec_self.2 (contact_on s ((h.con_iff y heV).2 hT.1))
  rw [h.prec_iff' y heV]
  refine (prec_total (contact_on s hT.1) (contact_on s hpY)).resolve_right fun h1 => ?_
  obtain ⟨l, hl, t, ht, hlt, e1, e2, e3⟩ := edge_times (y.bnd.simple s) hT
  have hl0 : l = 0 := y.bnd.simple s hl mem0 (by rw [e1, hTl, y.bnd.start s])
  obtain ⟨u, hu, rfl⟩ := contact_on s hpY
  rw [← e2] at h1 hpe
  have h2 := (prec_iff (y.bnd.simple s) hu ht).1 h1
  refine edge_free y.bnd.simple y.bnd.order hT (s := s) (w := (Y s).run u) ?_ hpY
  rw [e3]
  refine ⟨u, ⟨?_, h2.lt_of_ne fun e => hpe (by rw [e])⟩, rfl⟩
  rw [hl0]
  refine hu.1.lt_of_ne fun e => hpV ?_
  rw [← e, y.bnd.start s]; exact h.tip_mem y

omit y in
/-- **The first contact behind zero** is the end of the last cell of every late band. -/
theorem exists_first : ∃ e ∈ Z.contacts, e ∉ disc ∧ (∀ p ∈ Z.contacts, p ≠ pt 0 → ∀ s, (Z s).precedes e p) ∧
    ∀ {Y τ V T}, Lt K X Z Y τ V → T ∈ Y.disks → T.leave = X.run τ → T.enter = e := by
  obtain ⟨τ, Y, V, -, -, y⟩ := h.late univ univ_mem 0 one_pos
  obtain ⟨T, hT, hTl⟩ := y.bnd.last_ex
  obtain ⟨h1, h2, h3⟩ := h.first_con y hT hTl
  refine ⟨T.enter, h1, h2, h3, fun {Y' τ' V' T'} y' hT' hTl' => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h.first_con y' hT' hTl'
  exact prec_eq (k3 _ h1 (fun e => h2 (e ▸ zero_disc)) .left) (h3 _ k1 (fun e => k2 (e ▸ zero_disc)) .left)

end Lm

end IGBlueprint.Lib.N47_4Fin
