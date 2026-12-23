import IGBlueprint.Lib.N57_2FinTai
import IGBlueprint.Lib.N47_2FinEdgCut
import IGBlueprint.Lib.N17_3FinDet
import IGBlueprint.Lib.N47_4FinQMap
import IGBlueprint.Lib.N47_2FinBanPre

/-!
# Node 69.2: a part of a band is given by its banks and its pieces

**`band_part`**: `Z` are the banks of the path `X`, and `T` are the banks of the path `Y` with the disks `G`. If the banks `T` are the parts of `Z` between `x` and
`y` and the pieces of `X` and `Y` in the disks of `G` agree, then `Y` is the part of `X` between `y` and `x`. (The pieces determine the path, `N17_3Fin.runs_eq`.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Pre pre_of_ordered contact_on edge_times free_point edge_unique edge_free first_run run_mem)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest simple_move)

local notation "I" => unitInterval

variable {Z T : BankPair} {G : Set Chamber} {X Y : Curve} {x y : Sph}

theorem ftm (c : Curve) (A : Set Sph) : c.firstTime A ∈ I := N4_1.firstTime_mem c A

/-- **A part of a band.** -/
theorem band_part (h : Z.ordered X) (p : Pre T G Y) (hT : ∀ s, (Z s).precedes x y ∧ T s = (Z s).between x y)
    (hp : ∀ C ∈ G, C.piece X = C.piece Y) : X.precedes y x ∧ Y = X.between y x := by
  have hZ := pre_of_ordered h
  have hs : ∀ s, (Z s).Simple := fun s => (hZ.walk s).1
  have hb : ∀ s, ∀ {w z}, w ∈ (Z s).trace → z ∈ (Z s).trace → ((Z s).precedes w z ↔ X.precedes z w) := fun s w z hw hz => (hZ.back s).2 w hw z hz
  have hxy : X.precedes y x := (hb .left (hT .left).1.1 (hT .left).1.2.1).1 (hT .left).1
  refine ⟨hxy, ?_⟩
  have hne : x ≠ y := fun e => by
    have h1 := (p.walk .left).1
    have h2 : (T .left).trace = {x} := by
      rw [(hT .left).2, ← e]
      unfold Curve.between
      rw [N15_1.trace_part _ (ftm _ _).1 le_rfl (ftm _ _).2, Icc_self, image_singleton, first_run (hT .left).1.1]
    have h3 := run_mem (T .left) (t := 0) ⟨le_rfl, zero_le_one⟩
    have h4 := run_mem (T .left) (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [h2] at h3 h4
    exact zero_ne_one (h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (h3.trans h4.symm))
  have hlt : ∀ {c : Curve} {w z : Sph}, w ≠ z → c.precedes w z → c.firstTime {w} < c.firstTime {z} := fun {c w z} hwz h1 =>
    h1.2.2.lt_of_ne fun e => hwz (by rw [← first_run h1.1, e, first_run h1.2.1])
  -- the parts of the banks and of the path
  have hR : ∀ s, ∃ σ, Rest (Z s) (T s) ((Z s).firstTime {x}) ((Z s).firstTime {y}) σ := fun s => by
    rw [(hT s).2]
    exact exists_rest (simple_move (hs s)) (ftm _ _) (ftm _ _) (hlt hne (hT s).1)
  choose σ hσ using hR
  have hm : ∃ t ∈ I, X.run t ≠ X.run 0 := ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => by
    have h1 : (Z .left).run 0 = (Z .left).run 1 := (hZ.walk .left).2.1.trans (e.trans (hZ.walk .left).2.2.symm)
    exact zero_ne_one (hs .left ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, Rest X (X.between y x) (X.firstTime {y}) (X.firstTime {x}) τ := exists_rest hm (ftm _ _) (ftm _ _) (hlt hne.symm hxy)
  have hsub : ∀ s, (T s).trace ⊆ (Z s).trace := fun s => (hσ s).trace_sub
  have hfm : ∀ s, ∀ {w}, w ∈ (T s).trace → X.firstTime {w} ∈ Icc (X.firstTime {y}) (X.firstTime {x}) := fun s w hw => by
    have h1 := (hσ s).first_mem (hs s) hw
    have h2 := hsub s hw
    exact ⟨((hb s h2 (hT s).1.2.1).1 ⟨h2, (hT s).1.2.1, h1.2⟩).2.2, ((hb s (hT s).1.1 h2).1 ⟨(hT s).1.1, h2, h1.1⟩).2.2⟩
  have hprec : ∀ s, ∀ {w z}, w ∈ (T s).trace → z ∈ (T s).trace → ((T s).precedes w z ↔ (Z s).precedes w z) := fun s w z hw hz =>
    (hσ s).prec (hsub s hw) ((hσ s).first_mem (hs s) hw) (hsub s hz) ((hσ s).first_mem (hs s) hz)
  have hcon : T.contacts ⊆ Z.contacts := fun w hw => ⟨hsub _ hw.1, hsub _ hw.2⟩
  have hac : ∀ C ∈ G, ∀ s, T.across C s = Z.across C s := fun C hC s => by
    have h1 := contact_on s (p.fit hC).1
    have h2 := contact_on s (p.fit hC).2.1
    exact (hσ s).between (hsub s h2) ((hσ s).first_mem (hs s) h2) (hsub s h1) ((hσ s).first_mem (hs s) h1) ((hprec s h2 h1).1 ((p.fit hC).2.2.1 s)).2.2
  have hfit : ∀ C ∈ G, C ∈ Z.disks := fun C hC => by
    obtain ⟨h1, h2, h3, f, hf, hfb⟩ := p.fit hC
    refine ⟨hcon h1, hcon h2, fun s => (hprec s (contact_on s h2) (contact_on s h1)).1 (h3 s), f, hf, fun s => ?_⟩
    rw [← hac C hC]; exact hfb s
  have hXt : ∀ s, ∀ {w}, w ∈ (T s).trace → w ∈ X.trace := fun s w hw => (hZ.back s).1 (hsub s hw)
  have hin : ∀ C ∈ G, (C.enter ∈ X.trace ∧ C.first X ∈ Icc (X.firstTime {y}) (X.firstTime {x})) ∧ C.leave ∈ X.trace ∧
      C.last X ∈ Icc (X.firstTime {y}) (X.firstTime {x}) := fun C hC =>
    ⟨⟨hXt .left (p.fit hC).1.1, hfm .left (p.fit hC).1.1⟩, hXt .left (p.fit hC).2.1.1, hfm .left (p.fit hC).2.1.1⟩
  have hcov : ∀ C ∈ G, C.marked ∧ C.covered X := fun C hC => hZ.tiled.1 C (hfit C hC)
  have hpc : ∀ C ∈ G, C.piece (X.between y x) = C.piece X := fun C hC =>
    hτ.between (hin C hC).1.1 (hin C hC).1.2 (hin C hC).2.1 (hin C hC).2.2 (hcov C hC).2.2.2.1.le
  have hfst : ∀ C ∈ G, C.first (X.between y x) = τ (C.first X) := fun C hC => hτ.first (hin C hC).1.1 (hin C hC).1.2
  have hlst : ∀ C ∈ G, C.last (X.between y x) = τ (C.last X) := fun C hC => hτ.first (hin C hC).2.1 (hin C hC).2.2
  have hpr : ∀ C ∈ G, ∀ B ∈ G, (C.prior B (X.between y x) ↔ C.prior B X) := fun C hC B hB => by
    unfold Chamber.prior; rw [hlst C hC, hfst B hB]; exact hτ.le_iff (hin C hC).2.2 (hin B hB).1.2
  -- a disk which is visited in the part belongs to the part
  have hall : ∀ D ∈ Z.disks, (Ioo (X.firstTime {y}) (X.firstTime {x}) ∩ D.inside X).Nonempty → D ∈ G := by
    rintro D hD ⟨t, ht, ht'⟩
    have hyc : y ∈ Z.contacts := ⟨(hT .left).1.2.1, (hT .right).1.2.1⟩
    have hxc : x ∈ Z.contacts := ⟨(hT .left).1.1, (hT .right).1.1⟩
    have out : ∀ {q}, q ∈ Z.contacts → D.first X < X.firstTime {q} → X.firstTime {q} < D.last X → False := fun {q} hq h1 h2 => by
      have hXc : ∀ {w}, w ∈ Z.contacts → w ∈ X.trace := fun hw => (hZ.back .left).1 hw.1
      rcases N47_2Fin.between_ends hs hD.2.2.2 (z := q)
        (fun s => (hb s (contact_on s hD.2.1) (contact_on s hq)).2 ⟨hXc hq, hXc hD.2.1, h2.le⟩)
        (fun s => (hb s (contact_on s hq) (contact_on s hD.1)).2 ⟨hXc hD.1, hXc hq, h1.le⟩) with h3 | h3
      · rw [h3] at h2; exact lt_irrefl _ h2
      · rw [h3] at h1; exact lt_irrefl _ h1
    have h1 : X.firstTime {y} ≤ D.first X := not_lt.1 fun h' => out hyc h' (ht.1.trans ht'.2)
    have h2 : D.last X ≤ X.firstTime {x} := not_lt.1 fun h' => out hxc (ht'.1.trans ht.2) h'
    obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (hs .left) hD
    obtain ⟨r, hr, hr'⟩ := free_point (hs .left) hZ.thin hl he hle
    have hw : (Z .left).run r ∈ (Z.across D .left).openTrace := by rw [e3]; exact mem_image_of_mem _ hr
    have hrI : r ∈ I := ⟨hl.1.trans hr.1.le, hr.2.le.trans he.2⟩
    have hXl : ∀ {w}, w ∈ (Z .left).trace → w ∈ X.trace := fun hw => (hZ.back .left).1 hw
    have hwT : (Z .left).run r ∈ (T .left).trace := by
      refine (hσ .left).mem_trace (run_mem _ hrI) ?_
      rw [N15_1.firstTime_run (hs .left) hrI]
      constructor
      · have h3 := (hb .left (hT .left).1.1 hD.2.1.1).2 ⟨hXl hD.2.1.1, hXl (hT .left).1.1, h2⟩
        have h4 := h3.2.2
        rw [← e1, N15_1.firstTime_run (hs .left) hl] at h4
        exact h4.trans hr.1.le
      · have h3 := (hb .left hD.1.1 (hT .left).1.2.1).2 ⟨hXl (hT .left).1.2.1, hXl hD.1.1, h1⟩
        have h4 := h3.2.2
        rw [← e2, N15_1.firstTime_run (hs .left) he] at h4
        exact hr.2.le.trans h4
    obtain ⟨C, ⟨hC, h5⟩, -⟩ := p.edge .left _ ⟨hwT, fun h' => hr' (hcon h')⟩
    rw [hac C hC] at h5
    exact edge_unique hs hZ.order hD (hfit C hC) hw h5 ▸ hC
  -- both paths run through the same disks in the same order
  have r1 : N17_3Fin.Runs (T .left) G Y := ⟨p.tiled, p.prior⟩
  have r2 : N17_3Fin.Runs (T .left) G (X.between y x) := by
    refine ⟨⟨fun C hC => ⟨(hcov C hC).1, ?_⟩, fun C hC D hD hne => ?_, fun s t h0 hst h1 => ?_⟩, fun C hC B hB hne => ?_⟩
    · obtain ⟨-, -, -, h3, h4, h5⟩ := hcov C hC
      refine ⟨hτ.mem_trace (hin C hC).1.1 (hin C hC).1.2, hτ.mem_trace (hin C hC).2.1 (hin C hC).2.2, ?_, by rw [hpc C hC]; exact h4, by rw [hpc C hC]; exact h5⟩
      rw [hfst C hC, hlst C hC]; exact (hτ.lt_iff (hin C hC).1.2 (hin C hC).2.2).2 h3
    · rw [hpr C hC D hD, hpr D hD C hC]; exact hZ.tiled.2.1 C (hfit C hC) D (hfit D hD) hne
    · obtain ⟨s', hs', rfl⟩ := hτ.surj ⟨h0, hst.le.trans h1⟩
      obtain ⟨t', ht', rfl⟩ := hτ.surj ⟨h0.trans hst.le, h1⟩
      have hst' := (hτ.lt_iff hs' ht').1 hst
      obtain ⟨D, hD, r, hr, hr'⟩ := hZ.tiled.2.2 s' t' (hτ.sub hs').1 hst' (hτ.sub ht').2
      have hrm : r ∈ Icc (X.firstTime {y}) (X.firstTime {x}) := ⟨hs'.1.trans hr.1.le, hr.2.le.trans ht'.2⟩
      have hDG := hall D hD ⟨r, ⟨hs'.1.trans_lt hr.1, hr.2.trans_le ht'.2⟩, hr'⟩
      refine ⟨D, hDG, τ r, ⟨(hτ.lt_iff hs' hrm).2 hr.1, (hτ.lt_iff hrm ht').2 hr.2⟩, ?_, ?_⟩
      · rw [hfst D hDG]; exact (hτ.lt_iff (hin D hDG).1.2 hrm).2 hr'.1
      · rw [hlst D hDG]; exact (hτ.lt_iff hrm (hin D hDG).2.2).2 hr'.2
    · rw [hpr C hC B hB, hprec .left (contact_on _ (p.fit hB).1) (contact_on _ (p.fit hC).2.1)]
      exact hZ.prior C (hfit C hC) B (hfit B hB) hne
  exact N17_3Fin.runs_eq r1 r2 fun C hC => by rw [hpc C hC, hp C hC]

end IGBlueprint.Lib.N69_2Fin
