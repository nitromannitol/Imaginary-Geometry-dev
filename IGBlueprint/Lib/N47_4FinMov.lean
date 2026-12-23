import IGBlueprint.Lib.N47_4FinEsc
import IGBlueprint.Lib.N47_4FinUnq
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 47.4: the data of a cell in two bands with a common tail

`Rnd`: a band in the closed disc from an inner point to the opening. `Rnd.valid_move`, `Rnd.strong_move`: a cell which does not end inside has the same data in
both bands.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (trace_part)
open IGBlueprint.Lib.N47_2Fin (exists_seen edge_times disk_ne contact_on)

local notation "I" => unitInterval

variable {c d : Curve} {V : Region}

theorem Joined.map {F : SphereMap} {M : Region} (h : Joined V c d) (hF : ContinuousOn F M) (hi : InjOn F M) (hc : c.trace ⊆ M) (hd : d.trace ⊆ M) :
    Joined (F '' V) (c.map F) (d.map F) := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h
  obtain ⟨σ, hσ⟩ := exists_seen (hF.mono hc) (hi.mono hc)
  obtain ⟨σ', hσ'⟩ := exists_seen (hF.mono hd) (hi.mono hd)
  have haI : a ∈ I := ⟨ha.1.le, ha.2.le⟩
  have hbI : b ∈ I := ⟨hb.1.le, hb.2.le⟩
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have key : ∀ {c : Curve} {σ : ℝ → ℝ} {a : ℝ}, N47_2Fin.Seen c (c.map F) F σ → a ∈ Ioo (0 : ℝ) 1 → (c.part 0 a).trace ⊆ V →
      σ a ∈ Ioo (0 : ℝ) 1 ∧ ((c.map F).part 0 (σ a)).trace ⊆ F '' V := fun {c σ a} hσ ha hh => by
    have haI : a ∈ I := ⟨ha.1.le, ha.2.le⟩
    have e1 : 0 < σ a := by have := hσ.mono h0 haI ha.1; rwa [hσ.zero] at this
    have e2 : σ a < 1 := by have := hσ.mono haI h1' ha.2; rwa [hσ.one] at this
    refine ⟨⟨e1, e2⟩, ?_⟩
    rw [trace_part _ le_rfl e1.le e2.le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hσ.surj (show y ∈ I from ⟨hy.1, hy.2.trans e2.le⟩)
    rw [hσ.run x hx]
    refine mem_image_of_mem F (hh ?_)
    rw [trace_part c le_rfl ha.1.le ha.2.le]
    exact ⟨x, ⟨hx.1, (hσ.mono.le_iff_le hx haI).1 hy.2⟩, rfl⟩
  rw [union_subset_iff] at h1
  obtain ⟨k1, k2⟩ := key hσ ha h1.1
  obtain ⟨m1, m2⟩ := key hσ' hb h1.2
  refine ⟨σ a, k1, σ' b, m1, union_subset k2 m2, ?_⟩
  have e1 := hσ.part haI h1' ha.2.le
  have e2 := hσ'.part hbI h1' hb.2.le
  rw [hσ.one] at e1
  rw [hσ'.one] at e2
  rw [e1, e2, h2]

theorem Clk.image_Icc {φ : ℝ → ℝ} {a b : ℝ} (h : Clk c d V φ a b) {l e : ℝ} (hl : l ∈ Icc a 1) (he : e ∈ Icc a 1) :
    d.run '' Icc (φ l) (φ e) = c.run '' Icc l e := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨r, hr, rfl⟩ := h.bij.surjOn (show t ∈ Icc b 1 from ⟨(h.bij.mapsTo hl).1.trans ht.1, ht.2.trans (h.bij.mapsTo he).2⟩)
    exact ⟨r, ⟨(h.mono.le_iff_le hl hr).1 ht.1, (h.mono.le_iff_le hr he).1 ht.2⟩, (h.run r hr).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc a 1 := ⟨hl.1.trans ht.1, ht.2.trans he.2⟩
    exact ⟨φ t, ⟨h.mono.monotoneOn hl ht' ht.1, h.mono.monotoneOn ht' he ht.2⟩, h.run t ht'⟩

/-! ### The map to the outward half-plane -/

theorem out_cont' {u : ℂ} (hu : u ∈ H) : ContinuousOn (toOut u) (closure disc) :=
  N17_2Rev.continuous_exchange.comp_continuousOn (N59_2Fin.continuous_diskToHalf u hu).continuousOn

theorem out_inj' {u : ℂ} (hu : u ∈ H) : InjOn (toOut u) (closure disc) := fun x hx y hy e =>
  N47_2Fin.injOn_dth hu hx hy (by
    have h1 : exchange (diskToHalf u x) = exchange (diskToHalf u y) := e
    rw [← N3_2.exchange_exchange (diskToHalf u x), h1, N3_2.exchange_exchange])

theorem out_cl {u : ℂ} (hu : u ∈ H) : MapsTo (toOut u) (closure disc) (closure half) := fun x hx => by
  have h1 : diskToHalf u x ∈ closure half := by rw [← N47_2Fin.image_dth hu]; exact mem_image_of_mem _ hx
  exact N17_2Raw.mapsTo_exchange_half.closure N17_2Rev.continuous_exchange h1

theorem out_opening {u : ℂ} (hu : u ∈ H) : toOut u (pt (cis (2*u.arg))) = pole := by
  show exchange (diskToHalf u _) = pole
  rw [← N47_2Fin.roundIn_zero hu, (N47_2Fin.dth_roundIn hu (N47_2Fin.mem_chalf.2 (by simp))).2]
  exact N6_3.exchange_zero

/-- A band in the closed disc from an inner point to the opening. -/
structure Rnd (K : ℝ) (u : ℂ) (Z : BankPair) (X : Curve) (τ : Sph) : Prop extends Bnd K Z X τ where
  hu : u ∈ H
  opening : X.start = pt (cis (2*u.arg))

namespace Rnd

variable {K : ℝ} {u : ℂ} {Z Y : BankPair} {X X' : Curve} {τ τ' : Sph} (h : Rnd K u Z X τ)
include h

theorem sub (s : Side) : (Z s).trace ⊆ closure disc := fun x hx => h.band.2.2.1 (Or.inr (by cases s; exacts [Or.inl hx, Or.inr hx]))

theorem seen (s : Side) : ∃ σ, N47_2Fin.Seen (Z s) ((Z s).map (toOut u)) (toOut u) σ :=
  exists_seen ((out_cont' h.hu).mono (h.sub s)) ((out_inj' h.hu).mono (h.sub s))

theorem wsimple (s : Side) : ((Z s).map (toOut u)).Simple := by
  obtain ⟨σ, hσ⟩ := h.seen s
  exact hσ.simple.2 (h.simple s)

/-- **The walks have normalised secants.** -/
theorem esc (s : Side) : ∃ a, escapingSecants ((Z s).map (toOut u)) a := by
  obtain ⟨σ, hσ⟩ := h.seen s
  refine esc_exists (h.wsimple s) ?_ ?_
  · rw [hσ.trace]; rintro _ ⟨x, hx, rfl⟩; exact out_cl h.hu (h.sub s hx)
  · have h1 := hσ.finish
    rw [(h.band.1.1 s).2.2, h.opening, out_opening h.hu] at h1; exact h1

theorem clk (h' : Rnd K u Y X' τ') (hJ : ∀ s, Joined V (Z s) (Y s)) (s : Side) :
    ∃ φ a b, Clk ((Z s).map (toOut u)) ((Y s).map (toOut u)) (toOut u '' V) φ a b :=
  exists_clk (h.wsimple s) (h'.wsimple s) ((hJ s).map (out_cont' h.hu) (out_inj' h.hu) (h.sub s) (h'.sub s))

/-- A time after a point outside of `V`. -/
theorem after (hV : V ⊆ disc) {s : Side} {φ : ℝ → ℝ} {a b : ℝ} (hφ : Clk ((Z s).map (toOut u)) d (toOut u '' V) φ a b) {p : Sph} (hp : p ∈ (Z s).trace)
    (hpV : p ∉ V) {t₀ t : ℝ} (h0 : t₀ ∈ I) (e : ((Z s).map (toOut u)).run t₀ = toOut u p) (h1 : t₀ ≤ t) : a < t := by
  refine (hφ.late h0 ?_).1.trans_le h1
  rw [e]
  rintro ⟨q, hq, e'⟩
  exact hpV (out_inj' h.hu (subset_closure (hV hq)) (h.sub s hp) e' ▸ hq)

/-- The pins of a cell which does not end inside lie in the tail. -/
theorem late_pin (hV : V ⊆ disc) {s : Side} {φ : ℝ → ℝ} {a b : ℝ} (hφ : Clk ((Z s).map (toOut u)) d (toOut u '' V) φ a b) {C : Chamber} (hC : C ∈ Z.disks)
    (hl : C.leave ∉ disc) {f : SphereMap} (hf : bank f s = (Z.across C s).openTrace) {x t : ℝ} (hx : x ∈ s.ray) (ht : t ∈ I)
    (e : ((Z s).map (toOut u)).run t = toOut u (f (realPt x))) : a < t := by
  obtain ⟨σ, hσ⟩ := h.seen s
  obtain ⟨l, hl', m, hm, hlm, e1, e2, e3⟩ := edge_times (h.simple s) hC
  have h1 : f (realPt x) ∈ bank f s := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [hf, e3] at h1
  obtain ⟨r, hr, e4⟩ := h1
  have hrI : r ∈ I := ⟨hl'.1.trans hr.1.le, hr.2.le.trans hm.2⟩
  have e5 : t = σ r := h.wsimple s ht (hσ.mem hrI) (by rw [e, hσ.run r hrI, e4])
  refine h.after hV hφ (contact_on s hC.2.1) (fun hh => hl (hV hh)) (hσ.mem hl') (by rw [hσ.run l hl', e1]) ?_
  rw [e5]; exact (hσ.mono hl' hrI hr.1).le

omit h in
/-- **The normalisation of the lift goes over to the other band**, at pins in the tail. -/
theorem strong_at (h' : Rnd K u Y X' τ') {s : Side} {φ : ℝ → ℝ} {a b : ℝ} (hφ : Clk ((Z s).map (toOut u)) ((Y s).map (toOut u)) (toOut u '' V) φ a b)
    {R : RoundCell} (hS : Strong R u Y) {t v x y : ℝ} (ht : a < t) (htv : t < v) (hv : v < 1) (hx : x ∈ s.ray) (hy : y ∈ s.ray)
    (hp : (((Z s).map (toOut u)).part t v).trace ⊆ half) (e1 : ((Z s).map (toOut u)).run t = R.chart u (realPt x))
    (e2 : ((Z s).map (toOut u)).run v = R.chart u (realPt y)) {q : ℝ → ℝ → ℝ} (hq : escapingSecants ((Z s).map (toOut u)) q) :
    q t v = R.turn x y + s.select π 0 := by
  obtain ⟨q', hq'⟩ := h'.esc s
  have ht' : t ∈ Icc a 1 := ⟨ht.le, (htv.trans hv).le⟩
  have hv' : v ∈ Icc a 1 := ⟨(ht.trans htv).le, hv.le⟩
  have h1' : (1 : ℝ) ∈ Icc a 1 := ⟨hφ.ha.2.le, le_rfl⟩
  have k1 : φ t < φ v := hφ.mono ht' hv' htv
  have k2 : φ v < 1 := by rw [← hφ.one]; exact hφ.mono hv' h1' hv
  have k3 : 0 ≤ φ t := (hφ.mem ht').1
  rw [esc_clk hq hq' hφ.ha.1.le hφ.hb.1.le hφ.cont hφ.mono hφ.bij.mapsTo hφ.one hφ.run ht.le htv hv]
  refine hS s (φ t) ⟨k3, k1.trans k2⟩ (φ v) ⟨k1, k2⟩ x hx y hy ?_ ((hφ.run t ht').trans e1) ((hφ.run v hv').trans e2) q' hq'
  rw [trace_part _ k3 k1.le k2.le, hφ.image_Icc ht' hv']
  rwa [trace_part _ (hφ.ha.1.le.trans ht.le) htv.le hv.le] at hp

/-- **A cell which does not end inside: strong lifts go over.** -/
theorem strong_move (h' : Rnd K u Y X' τ') (hV : V ⊆ disc) (hJ : ∀ s, Joined V (Z s) (Y s)) {C : Chamber} (hC : C ∈ Z.disks) (hl : C.leave ∉ disc)
    {R : RoundCell} (hf : Y.fits C R.f) (hS : Strong R u Y) : Strong R u Z := by
  intro s t ht v hv x hx y hy hp e1 e2 q hq
  obtain ⟨φ, a, b, hφ⟩ := h.clk h' hJ s
  have h1 := (h.toBnd.move h'.toBnd hV hJ hC hl).2 s
  exact strong_at h' hφ hS (h.late_pin hV hφ hC hl ((hf.2 s).trans h1) hx ⟨ht.1, ht.2.le⟩ e1) hv.1 hv.2 hx hy hp e1 e2 hq

/-- **A cell which does not end inside: valid data go over.** -/
theorem valid_move {w : Word} (h' : Rnd K u Y X' τ') (hV : V ⊆ disc) (hJ : ∀ s, Joined V (Z s) (Y s)) {C : Chamber} (hC : C ∈ Z.disks) (hl : C.leave ∉ disc)
    {R : RoundCell} (hR : R.valid K w u Z C) : R.valid K w u Y C := by
  obtain ⟨⟨f1, b1⟩, n1, ⟨T1, T2, s, t, ht, v, hv, x, hx, y, hy, p1, p2, p3, q, p4, p5⟩, i1⟩ := hR
  obtain ⟨φ, a, b, hφ⟩ := h.clk h' hJ s
  have h1 := (h.toBnd.move h'.toBnd hV hJ hC hl).2
  obtain ⟨q', hq'⟩ := h'.esc s
  have hta : a < t := h.late_pin hV hφ hC hl (b1 s) hx ⟨ht.1, ht.2.le⟩ p2
  have ht' : t ∈ Icc a 1 := ⟨hta.le, ht.2.le⟩
  have hv' : v ∈ Icc a 1 := ⟨(hta.trans hv.1).le, hv.2.le⟩
  have k1 : φ t < φ v := hφ.mono ht' hv' hv.1
  have k2 : φ v < 1 := by rw [← hφ.one]; exact hφ.mono hv' ⟨hφ.ha.2.le, le_rfl⟩ hv.2
  have k3 : 0 ≤ φ t := (hφ.mem ht').1
  refine ⟨⟨f1, fun s => (b1 s).trans (h1 s).symm⟩, n1, ⟨T1, T2, s, φ t, ⟨k3, k1.trans k2⟩, φ v, ⟨k1, k2⟩, x, hx, y, hy, ?_, (hφ.run t ht').trans p2,
    (hφ.run v hv').trans p3, q', hq', ?_⟩, i1⟩
  · rw [trace_part _ k3 k1.le k2.le, hφ.image_Icc ht' hv']
    rwa [trace_part _ ht.1 hv.1.le hv.2.le] at p1
  · rw [← p5, esc_clk p4 hq' hφ.ha.1.le hφ.hb.1.le hφ.cont hφ.mono hφ.bij.mapsTo hφ.one hφ.run hta.le hv.1 hv.2]

end Rnd

end IGBlueprint.Lib.N47_4Fin
