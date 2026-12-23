import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N47_2FinCovCls
import IGBlueprint.Lib.N43_4FinCrv
import IGBlueprint.Lib.N47_3FinLim

/-!
# Node 47.4: cells of two bands with a common tail

`Clk`: the change of clock between two simple curves with a common tail. `Bnd`: a band whose path ends inside the disc, the only inner contact.
`Bnd.last_ex`: the last cell. `move_cell`: a cell which does not end inside belongs to both bands.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (trace_part run_part_one run_part_zero)
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free edge_unique prec_iff contact_on contact_of disk_ne)

local notation "I" => unitInterval

/-- The change of clock between two curves with a common tail; the beginnings lie in `V`. -/
structure Clk (c d : Curve) (V : Region) (φ : ℝ → ℝ) (a b : ℝ) : Prop where
  ha : a ∈ Ioo (0 : ℝ) 1
  hb : b ∈ Ioo (0 : ℝ) 1
  cont : ContinuousOn φ (Icc a 1)
  mono : StrictMonoOn φ (Icc a 1)
  bij : BijOn φ (Icc a 1) (Icc b 1)
  zero : φ a = b
  one : φ 1 = 1
  run : ∀ t ∈ Icc a 1, d.run (φ t) = c.run t
  inc : ∀ t ∈ Icc 0 a, c.run t ∈ V
  ind : ∀ t ∈ Icc 0 b, d.run t ∈ V

variable {c d : Curve} {V : Region}

theorem Joined.symm (h : Joined V c d) : Joined V d c := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h
  exact ⟨b, hb, a, ha, by rwa [union_comm], h2.symm⟩

theorem Joined.mono {V' : Region} (h : Joined V c d) (hV : V ⊆ V') : Joined V' c d := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h
  exact ⟨a, ha, b, hb, h1.trans hV, h2⟩

theorem exists_clk (hc : c.Simple) (hd : d.Simple) (h : Joined V c d) : ∃ φ a b, Clk c d V φ a b := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h
  rw [union_subset_iff, trace_part c le_rfl ha.1.le ha.2.le, trace_part d le_rfl hb.1.le hb.2.le] at h1
  have hs : N43_4Fin.Same c a 1 d b 1 := by
    refine ⟨?_, ?_⟩
    · have := congrArg Curve.start h2; rwa [run_part_zero, run_part_zero] at this
    · have := congrArg Curve.trace h2
      rwa [trace_part c ha.1.le ha.2.le le_rfl, trace_part d hb.1.le hb.2.le le_rfl] at this
  obtain ⟨φ, k1, k2, k3, k4, k5, k6⟩ := hs.clock hc hd ha.1.le ha.2.le le_rfl hb.1.le hb.2.le le_rfl
  exact ⟨φ, a, b, ha, hb, k1, k2, k5, k3, k4, k6, fun t ht => h1.1 ⟨t, ht, rfl⟩, fun t ht => h1.2 ⟨t, ht, rfl⟩⟩

namespace Clk

variable {φ : ℝ → ℝ} {a b : ℝ} (h : Clk c d V φ a b)
include h

theorem late {t : ℝ} (ht : t ∈ I) (hV : c.run t ∉ V) : t ∈ Ioc a 1 :=
  ⟨not_le.1 fun h1 => hV (h.inc t ⟨ht.1, h1⟩), ht.2⟩

theorem mem {t : ℝ} (ht : t ∈ Icc a 1) : φ t ∈ I := ⟨h.hb.1.le.trans (h.bij.mapsTo ht).1, (h.bij.mapsTo ht).2⟩

theorem inI {t : ℝ} (ht : t ∈ Icc a 1) : t ∈ I := ⟨h.ha.1.le.trans ht.1, ht.2⟩

theorem trace {w : Sph} (hw : w ∈ c.trace) (hV : w ∉ V) : w ∈ d.trace := by
  obtain ⟨t, ht, rfl⟩ := hw
  have h1 := h.late ht hV
  exact ⟨φ t, h.mem ⟨h1.1.le, h1.2⟩, h.run t ⟨h1.1.le, h1.2⟩⟩

theorem image_Ioo {l e : ℝ} (hl : l ∈ Icc a 1) (he : e ∈ Icc a 1) : c.run '' Ioo l e = d.run '' Ioo (φ l) (φ e) := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc a 1 := ⟨hl.1.trans ht.1.le, ht.2.le.trans he.2⟩
    exact ⟨φ t, ⟨h.mono hl ht' ht.1, h.mono ht' he ht.2⟩, h.run t ht'⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨r, hr, rfl⟩ := h.bij.surjOn (show t ∈ Icc b 1 from ⟨(h.bij.mapsTo hl).1.trans ht.1.le, ht.2.le.trans (h.bij.mapsTo he).2⟩)
    exact ⟨r, ⟨(h.mono.lt_iff_lt hl hr).1 ht.1, (h.mono.lt_iff_lt hr he).1 ht.2⟩, (h.run r hr).symm⟩

theorem arc (hc : c.Simple) (hd : d.Simple) {p q : Sph} (hp : p ∉ V) (hpq : p ≠ q) (h1 : c.precedes p q) :
    d.precedes p q ∧ (d.between p q).openTrace = (c.between p q).openTrace := by
  obtain ⟨l, hl, e, he, hle, rfl, rfl⟩ := N15_8Fin.order_times hc h1 hpq
  have a1 := h.late hl hp
  have a1' : l ∈ Icc a 1 := ⟨a1.1.le, a1.2⟩
  have a2 : e ∈ Icc a 1 := ⟨a1.1.le.trans hle.le, he.2⟩
  have a3 := h.mono a1' a2 hle
  rw [← h.run l a1', ← h.run e a2]
  refine ⟨(prec_iff hd (h.mem a1') (h.mem a2)).2 a3.le, ?_⟩
  rw [(N15_8Fin.run_arc hd (h.mem a1') (h.mem a2) a3).2, h.run l a1', h.run e a2, (N15_8Fin.run_arc hc hl he hle).2, h.image_Ioo a1' a2]

end Clk

/-- A band whose path ends inside the disc, at the only inner contact. -/
structure Bnd (K : ℝ) (Z : BankPair) (X : Curve) (τ : Sph) : Prop where
  band : Z.bandLaw K X
  fin : X.finish = τ
  mem : τ ∈ disc
  meet : Z.contacts ∩ disc = {τ}

theorem disc_open : IsOpen disc := SphereRiemann.isRegion_disc.1

namespace Bnd

variable {K : ℝ} {Z Y : BankPair} {X X' : Curve} {τ τ' : Sph} (h : Bnd K Z X τ)
include h

theorem simple (s : Side) : (Z s).Simple := (h.band.1.1 s).1
theorem order : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y := h.band.1.2.1
theorem start (s : Side) : (Z s).run 0 = τ := (h.band.1.1 s).2.1.trans h.fin

theorem inner {w : Sph} (hw : w ∈ Z.contacts) (hd : w ∈ disc) : w = τ := by
  have h1 : w ∈ Z.contacts ∩ disc := ⟨hw, hd⟩
  rwa [h.meet] at h1

theorem early (s : Side) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico 0 δ, (Z s).run t ∈ disc := by
  have h1 : (Z s).run ⁻¹' disc ∈ 𝓝 (0 : ℝ) := (N17_2Window.continuous_run (Z s)).continuousAt.preimage_mem_nhds
    (disc_open.mem_nhds (by rw [h.start s]; exact h.mem))
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨min δ (1 / 2), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ht => h2 ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_le (min_le_left _ _)

/-- **The last cell.** -/
theorem last_ex : ∃ T ∈ Z.disks, T.leave = τ := by
  obtain ⟨δ, hδ, h1⟩ := h.early .left
  have ht : δ / 2 ∈ Ico 0 δ := ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
  have htI : δ / 2 ∈ I := ⟨ht.1, by linarith [ht.2, hδ.2]⟩
  have h2 : (Z .left).run (δ / 2) ∉ Z.contacts := fun hh => by
    have h3 := h.inner hh (h1 _ ht)
    rw [← h.start .left] at h3
    have := h.simple .left htI ⟨le_rfl, zero_le_one⟩ h3
    linarith [hδ.1]
  obtain ⟨T, ⟨hT, h3⟩, -⟩ := h.band.1.2.2.2.1 .left _ ⟨⟨_, htI, rfl⟩, h2⟩
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.simple .left) hT
  rw [e3] at h3
  obtain ⟨t, ht', e4⟩ := h3
  have e5 : t = δ / 2 := h.simple .left ⟨hl.1.trans ht'.1.le, ht'.2.le.trans he.2⟩ htI e4
  refine ⟨T, hT, h.inner hT.2.1 ?_⟩
  rw [← e1]; exact h1 l ⟨hl.1, by rw [e5] at ht'; linarith [ht'.1, ht.2]⟩

theorem enter_off {C : Chamber} (hC : C ∈ Z.disks) : C.enter ∉ disc := fun hd => by
  obtain ⟨l, hl, e, he, hle, e1, e2, -⟩ := edge_times (h.simple .left) hC
  have h1 := h.inner hC.1 hd
  rw [← e2, ← h.start .left] at h1
  have := h.simple .left he ⟨le_rfl, zero_le_one⟩ h1
  linarith [hl.1]

theorem last_uniq {B C : Chamber} (hB : B ∈ Z.disks) (hC : C ∈ Z.disks) (h1 : B.leave = τ) (h2 : C.leave = τ) : B = C := by
  have key : ∀ {C : Chamber}, C ∈ Z.disks → C.leave = τ → ∃ e ∈ I, 0 < e ∧ (Z.across C .left).openTrace = (Z .left).run '' Ioo 0 e := fun {C} hC h1 => by
    obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.simple .left) hC
    have : l = 0 := h.simple .left hl ⟨le_rfl, zero_le_one⟩ (by rw [e1, h1, h.start])
    subst this
    exact ⟨e, he, hle, e3⟩
  obtain ⟨e, he, h0, h3⟩ := key hB h1
  obtain ⟨e', he', h0', h3'⟩ := key hC h2
  have hm : 0 < min e e' := lt_min h0 h0'
  refine edge_unique (s := .left) (w := (Z .left).run (min e e' / 2)) h.simple h.order hB hC ?_ ?_
  · rw [h3]; exact ⟨_, ⟨by linarith, by linarith [min_le_left e e']⟩, rfl⟩
  · rw [h3']; exact ⟨_, ⟨by linarith, by linarith [min_le_right e e']⟩, rfl⟩

/-- **A cell which does not end inside is a cell of the other band.** -/
theorem move (h' : Bnd K Y X' τ') (hV : V ⊆ disc) (hJ : ∀ s, Joined V (Z s) (Y s)) {C : Chamber} (hC : C ∈ Z.disks) (hl : C.leave ∉ disc) :
    C ∈ Y.disks ∧ ∀ s, (Y.across C s).openTrace = (Z.across C s).openTrace := by
  have h1 : ∀ s, (Y s).precedes C.leave C.enter ∧ (Y.across C s).openTrace = (Z.across C s).openTrace := fun s => by
    obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple s) (h'.simple s) (hJ s)
    exact hφ.arc (h.simple s) (h'.simple s) (fun hh => hl (hV hh)) (disk_ne hC) (hC.2.2.1 s)
  have h2 : ∀ {w}, w ∈ Z.contacts → w ∉ disc → w ∈ Y.contacts := fun {w} hw hn => by
    have h3 : ∀ s, w ∈ (Y s).trace := fun s => by
      obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple s) (h'.simple s) (hJ s)
      exact hφ.trace (contact_on s hw) fun hh => hn (hV hh)
    exact ⟨h3 .left, h3 .right⟩
  obtain ⟨f, hf, hb⟩ := hC.2.2.2
  exact ⟨⟨h2 hC.1 (h.enter_off hC), h2 hC.2.1 hl, fun s => (h1 s).1, f, hf, fun s => (hb s).trans (h1 s).2.symm⟩, fun s => (h1 s).2⟩

theorem occ_rim : Disjoint Z.occupied Z.rim := by
  refine Set.disjoint_left.2 fun w hw hr => ?_
  obtain ⟨C, hC, hw⟩ := mem_iUnion₂.1 hw
  obtain ⟨f, hf, -⟩ := hC.2.2.2
  have h1 : C.U ⊆ interior Z.closed := interior_maximal (fun x hx => Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩)) hf.1.1.1.2.1.1
  rw [← h.band.1.2.2.2.2.2.2.2.2.2.2.2.2] at hr
  exact hr.2 (h1 hw)

/-- The cells of a band inside of the other band lie in its cells. -/
theorem occ_sub (hs : Y.closed ⊆ Z.closed) : Y.occupied ⊆ Z.occupied := by
  intro w hw
  obtain ⟨C, hC, hw⟩ := mem_iUnion₂.1 hw
  obtain ⟨f, hf, -⟩ := hC.2.2.2
  have h1 : C.U ⊆ interior Z.closed := interior_maximal (fun x hx => hs (Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩))) hf.1.1.1.2.1.1
  rcases interior_subset (h1 hw) with h2 | h2
  · exact h2
  · rw [← h.band.1.2.2.2.2.2.2.2.2.2.2.2.2] at h2
    exact absurd (h1 hw) h2.2

omit h in
theorem cell_open {C : Chamber} (hC : C ∈ Z.disks) : IsOpen C.U ∧ IsPreconnected C.U := by
  obtain ⟨f, hf, -⟩ := hC.2.2.2
  exact ⟨hf.1.1.1.2.1.1, hf.1.1.1.2.1.2.2⟩

/-- A connected set in the cells lies in one cell. -/
theorem one_cell {S : Set Sph} (hS : IsPreconnected S) (hsub : S ⊆ Z.occupied) {w : Sph} {C : Chamber} (hC : C ∈ Z.disks) (hw : w ∈ S) (hw' : w ∈ C.U) :
    S ⊆ C.U := by
  refine hS.subset_left_of_subset_union (cell_open hC).1 (v := ⋃ B ∈ Z.disks \ {C}, B.U)
    (isOpen_biUnion fun B hB => (cell_open hB.1).1) ?_ (fun x hx => ?_) ⟨w, hw, hw'⟩
  · refine disjoint_iUnion₂_right.2 fun B hB => h.band.1.2.2.2.2.1 C hC B hB.1 fun e => hB.2 e.symm
  · obtain ⟨B, hB, h1⟩ := mem_iUnion₂.1 (hsub hx)
    by_cases e : B = C
    · exact Or.inl (e ▸ h1)
    · exact Or.inr (mem_iUnion₂.2 ⟨B, ⟨hB, e⟩, h1⟩)

end Bnd

end IGBlueprint.Lib.N47_4Fin
