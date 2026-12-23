import IGBlueprint.Lib.N57_2FinTru

/-!
# Node 50.2: one part of a band

`Pc c d a b τ`: `d` is the part of `c` between `a` and `b`, and the first visits of the points of `d` are in this part. `Prt`: the curve `X'` and the
banks `T` are parts of `X` and `Z`. The data of the disks of `T` are the same for `Z` and `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N57_2Fin (Rest fmem first_inj)

local notation "I" => unitInterval

/-- A part of a curve which contains the first visits of its points. -/
structure Pc (c d : Curve) (a b : ℝ) (τ : ℝ → ℝ) : Prop where
  rest : Rest c d a b τ
  mem : ∀ w ∈ d.trace, c.firstTime {w} ∈ Icc a b

namespace Pc
variable {c d : Curve} {a b : ℝ} {τ : ℝ → ℝ} (h : Pc c d a b τ) {x y : Sph}
include h

theorem sub (hx : x ∈ d.trace) : x ∈ c.trace := h.rest.trace_sub hx
theorem first (hx : x ∈ d.trace) : d.firstTime {x} = τ (c.firstTime {x}) := h.rest.first (h.sub hx) (h.mem x hx)
theorem prec (hx : x ∈ d.trace) (hy : y ∈ d.trace) : d.precedes x y ↔ c.precedes x y := h.rest.prec (h.sub hx) (h.mem x hx) (h.sub hy) (h.mem y hy)
theorem between (hx : x ∈ d.trace) (hy : y ∈ d.trace) (hxy : d.precedes x y) : d.between x y = c.between x y :=
  h.rest.between (h.sub hx) (h.mem x hx) (h.sub hy) (h.mem y hy) ((h.prec hx hy).1 hxy).2.2

end Pc

theorem pc_simple {c d : Curve} {a b : ℝ} {τ : ℝ → ℝ} (h : Rest c d a b τ) (hc : c.Simple) : Pc c d a b τ := ⟨h, fun _ hw => h.first_mem hc hw⟩

/-- **A part of a band.** -/
structure Prt (Z T : BankPair) (G : Set Chamber) (X X' : Curve) (a b : ℝ) (τ : ℝ → ℝ) (α β : Side → ℝ) : Prop where
  pre : Pre T G X'
  path : Pc X X' a b τ
  bank : ∀ s, ∃ σ, Pc (Z s) (T s) (α s) (β s) σ

namespace Prt
variable {Z T : BankPair} {G : Set Chamber} {X X' : Curve} {a b : ℝ} {τ : ℝ → ℝ} {α β : Side → ℝ} (h : Prt Z T G X X' a b τ α β) {C B : Chamber}
  {x y w : Sph} {s : Side}
include h

theorem tsub : (T s).trace ⊆ (Z s).trace := fun w hw => by obtain ⟨σ, p⟩ := h.bank s; exact p.sub hw
theorem csub : T.contacts ⊆ Z.contacts := fun _ hw => ⟨h.tsub hw.1, h.tsub hw.2⟩
theorem prec (hx : x ∈ (T s).trace) (hy : y ∈ (T s).trace) : (T s).precedes x y ↔ (Z s).precedes x y := by
  obtain ⟨σ, p⟩ := h.bank s; exact p.prec hx hy
theorem bmem (hx : x ∈ (T s).trace) : (Z s).firstTime {x} ∈ Icc (α s) (β s) := by obtain ⟨σ, p⟩ := h.bank s; exact p.mem x hx

theorem onX (hw : w ∈ (T s).trace) : w ∈ X'.trace := (h.pre.back s).1 hw

theorem ends (hC : C ∈ G) : C.enter ∈ T.contacts ∧ C.leave ∈ T.contacts ∧ C.enter ∈ X'.trace ∧ C.leave ∈ X'.trace := by
  have hD := h.pre.fit hC
  exact ⟨hD.1, hD.2.1, h.onX hD.1.1, h.onX hD.2.1.1⟩

theorem across (hC : C ∈ G) : T.across C s = Z.across C s := by
  obtain ⟨σ, p⟩ := h.bank s
  obtain ⟨h1, h2, -, -⟩ := h.ends hC
  exact p.between (contact_on s h2) (contact_on s h1) ((h.pre.fit hC).2.2.1 s)

theorem first (hC : C ∈ G) : C.first X' = τ (C.first X) ∧ C.first X ∈ Icc a b := by
  obtain ⟨-, -, h1, -⟩ := h.ends hC; exact ⟨h.path.first h1, h.path.mem _ h1⟩

theorem last (hC : C ∈ G) : C.last X' = τ (C.last X) ∧ C.last X ∈ Icc a b := by
  obtain ⟨-, -, -, h1⟩ := h.ends hC; exact ⟨h.path.first h1, h.path.mem _ h1⟩

theorem lt (hC : C ∈ G) : C.first X < C.last X := by
  have h1 := (h.pre.tiled.1 C hC).2.2.2.1
  rw [(h.first hC).1, (h.last hC).1] at h1
  exact (h.path.rest.lt_iff (h.first hC).2 (h.last hC).2).1 h1

theorem piece (hC : C ∈ G) : C.piece X' = C.piece X := by
  obtain ⟨-, -, h1, h2⟩ := h.ends hC
  exact h.path.between h1 h2 ⟨h1, h2, (h.pre.tiled.1 C hC).2.2.2.1.le⟩

theorem covered (hC : C ∈ G) : C.marked ∧ C.covered X := by
  obtain ⟨hm, h1, h2, -, h4, h5⟩ := h.pre.tiled.1 C hC
  rw [h.piece hC] at h4 h5
  exact ⟨hm, h.path.sub h1, h.path.sub h2, h.lt hC, h4, h5⟩

theorem fit (hC : C ∈ G) : C ∈ Z.disks := by
  obtain ⟨h1, h2, h3, f, hf, hb⟩ := h.pre.fit hC
  refine ⟨h.csub h1, h.csub h2, fun s => (h.prec (contact_on s h2) (contact_on s h1)).1 (h3 s), f, hf, fun s => ?_⟩
  rw [← h.across hC]; exact hb s

theorem prior (hC : C ∈ G) (hB : B ∈ G) (hne : C ≠ B) : (C.prior B X ↔ (Z .left).precedes B.enter C.leave) ∧ (C.prior B X ∨ B.prior C X) := by
  have h1 := h.pre.prior C hC B hB hne
  have h2 := h.pre.tiled.2.1 C hC B hB hne
  have key : ∀ {C B : Chamber}, C ∈ G → B ∈ G → (C.prior B X' ↔ C.prior B X) := fun {C B} hC hB => by
    unfold Chamber.prior
    rw [(h.last hC).1, (h.first hB).1]
    exact h.path.rest.le_iff (h.last hC).2 (h.first hB).2
  rw [key hC hB, h.prec (contact_on _ (h.ends hB).1) (contact_on _ (h.ends hC).2.1)] at h1
  rw [key hC hB, key hB hC] at h2
  exact ⟨h1, h2⟩

theorem back (hx : x ∈ (T s).trace) (hy : y ∈ (T s).trace) : (Z s).precedes x y ↔ X.precedes y x := by
  rw [← h.prec hx hy, ← h.path.prec (h.onX hy) (h.onX hx)]
  exact (h.pre.back s).2 x hx y hy

theorem edge (hw : w ∈ (T s).trace) (hn : w ∉ T.contacts) : ∃ C ∈ G, w ∈ (Z.across C s).openTrace ∧ ∀ B ∈ G, w ∈ (Z.across B s).openTrace → B = C := by
  obtain ⟨C, ⟨hC, h1⟩, h2⟩ := h.pre.edge s w ⟨hw, hn⟩
  exact ⟨C, hC, by rw [← h.across hC]; exact h1, fun B hB h3 => h2 B ⟨hB, by rw [h.across hB]; exact h3⟩⟩

theorem inside (hw : w ∈ X'.trace) (hn : w ∉ T.contacts) (hall : X.times w ⊆ Icc a b) : ∃ C ∈ G, (w ∈ closure C.U ∧ X.times w ⊆ C.interval X) ∧
    ∀ B ∈ G, (w ∈ closure B.U ∧ X.times w ⊆ B.interval X) → B = C := by
  have hint : ∀ {C}, C ∈ G → (X'.times w ⊆ C.interval X' ↔ X.times w ⊆ C.interval X) := fun {C} hC => by
    have h9 := (h.first hC).2
    have h10 := (h.last hC).2
    unfold Chamber.interval
    rw [(h.first hC).1, (h.last hC).1, h.path.rest.times, inter_eq_left.2 hall]
    constructor
    · intro h1 u hu
      have h4 := h1 (mem_image_of_mem τ hu)
      exact ⟨(h.path.rest.le_iff h9 (hall hu)).1 h4.1, (h.path.rest.le_iff (hall hu) h10).1 h4.2⟩
    · rintro h1 _ ⟨u, hu, rfl⟩
      exact ⟨(h.path.rest.le_iff h9 (hall hu)).2 (h1 hu).1, (h.path.rest.le_iff (hall hu) h10).2 (h1 hu).2⟩
  obtain ⟨C, ⟨hC, h1, h2⟩, h3⟩ := h.pre.inside w ⟨hw, hn⟩
  exact ⟨C, hC, ⟨h1, (hint hC).1 h2⟩, fun B hB hB' => h3 B ⟨hB, hB'.1, (hint hB).2 hB'.2⟩⟩

theorem dense {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) : ∃ C ∈ G, (Ioo u v ∩ C.inside X).Nonempty := by
  have m := h.path.rest
  obtain ⟨C, hC, r, hr, hr'⟩ := h.pre.tiled.2.2 (τ u) (τ v) (m.mem hu).1 (m.mono hu hv huv) (m.mem hv).2
  obtain ⟨t, ht, rfl⟩ := m.surj ⟨(m.mem hu).1.trans hr.1.le, hr.2.le.trans (m.mem hv).2⟩
  refine ⟨C, hC, t, ⟨(m.lt_iff hu ht).1 hr.1, (m.lt_iff ht hv).1 hr.2⟩, ?_⟩
  have hr' : τ t ∈ Ioo (C.first X') (C.last X') := hr'
  rw [(h.first hC).1, (h.last hC).1] at hr'
  exact ⟨(m.lt_iff (h.first hC).2 ht).1 hr'.1, (m.lt_iff ht (h.last hC).2).1 hr'.2⟩

theorem once (hw : w ∈ T.contacts) (hall : X.times w ⊆ Icc a b) : X.visits w = 1 := by
  have h1 := h.pre.once w hw
  unfold Curve.visits at h1 ⊢
  rw [h.path.rest.times, inter_eq_left.2 hall, (h.path.rest.mono.injOn.mono hall).encard_image] at h1
  exact h1

end Prt

end IGBlueprint.Lib.N50_2Fin
