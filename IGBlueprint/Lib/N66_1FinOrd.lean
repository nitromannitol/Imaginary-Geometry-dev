import IGBlueprint.Lib.N66_1FinDefs
import IGBlueprint.Lib.N64_6FinKnd
import IGBlueprint.Lib.N47_2FinCovCls
import IGBlueprint.Lib.N57_2FinTai
import IGBlueprint.Lib.N57_2FinUnq

/-!
# Node 66.1: a criterion for ordered bands (deterministic)

`ordered_of_times`: banks with the clauses `bounds` which run backwards on the path are ordered, if each contact is visited once and all visits of a
point which is no contact and lies in the closure of a disk are during the passage of this disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (first_run run_mem front_cases across_sub open_sub walk_closed disk_ne prec_iff contact_on contact_of Pre ordered_of front_rim)
open IGBlueprint.Lib.N60_4Fin (ft ft_mem ft_inj Bk)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve}

/-- The disks of a band with the clauses `bounds` do not meet the banks. -/
theorem off_rim (hf : frontier Z.closed = Z.rim) {C : Chamber} (hC : C ∈ Z.disks) : Disjoint C.U Z.rim := by
  have h1 : C.U ⊆ interior Z.closed := interior_maximal (fun w hw => Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩)) (N60_4Fin.disk_open hC)
  rw [← hf]; exact disjoint_left.2 fun w hw hw' => hw'.2 (h1 hw)

/-- A point which is no contact lies in the closure of at most one disk. -/
theorem one_disk (hb : N64_6Fin.bounds Z X) {C D : Chamber} (hC : C ∈ Z.disks) (hD : D ∈ Z.disks) {z : Sph} (hz : z ∉ Z.contacts)
    (h1 : z ∈ closure C.U) (h2 : z ∈ closure D.U) : C = D := by
  obtain ⟨-, -, -, hf, -, -, -, -, hedge, hap⟩ := hb
  by_contra hne
  have hoC := N60_4Fin.disk_open hC
  have hoD := N60_4Fin.disk_open hD
  have a1 : z ∉ C.U := fun h => by
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h2 _ hoC h
    exact disjoint_left.1 (hap C hC D hD hne) w1 w2
  have a2 : z ∉ D.U := fun h => by
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h1 _ hoD h
    exact disjoint_left.1 (hap C hC D hD hne) w2 w1
  have key : ∀ {E : Chamber}, E ∈ Z.disks → z ∈ closure E.U → z ∉ E.U → ∃ s, z ∈ (Z.across E s).openTrace := fun hE h h' => by
    rcases front_cases hE (by rw [(N60_4Fin.disk_open hE).frontier_eq]; exact ⟨h, h'⟩) with rfl | rfl | h
    · exact absurd hE.2.1 hz
    · exact absurd hE.1 hz
    · exact h
  obtain ⟨s, h3⟩ := key hC h1 a1
  obtain ⟨s', h4⟩ := key hD h2 a2
  have hs : s = s' := by
    by_contra hs
    exact hz (contact_of (across_sub hC (open_sub _ h3)) (across_sub hD (open_sub _ h4)) hs)
  subst hs
  exact hne ((hedge s z ⟨across_sub hC (open_sub _ h3), hz⟩).unique ⟨hC, h3⟩ ⟨hD, h4⟩)

/-- **A criterion for ordered bands.** -/
theorem ordered_of_times (hb : N64_6Fin.bounds Z X) (hB : ∀ s, BackwardsOn X (Z s)) (hcl : X.trace ⊆ Z.closed)
    (h1 : ∀ z ∈ Z.contacts, ∀ t ∈ X.times z, t = ft X z) (hc : IsClosed Z.closed)
    (hT : ∀ C ∈ Z.disks, ∀ z ∈ closure C.U, z ∉ Z.contacts → X.times z ⊆ C.interval X) : Z.ordered X := by
  have K : Bk X Z := ⟨fun s => (hb.1 s).1, hB⟩
  have huniq := fun {C D : Chamber} => one_disk (C := C) (D := D) hb
  obtain ⟨hw, hrX, hfill, hf, hcon, -, hord, hthin, hedge, hap⟩ := id hb
  -- each point which is no contact is in the closure of a disk
  have hex : ∀ z ∈ X.trace, z ∉ Z.contacts → ∃ C ∈ Z.disks, z ∈ closure C.U := fun z hz hn => by
    rcases hcl hz with h | h
    · obtain ⟨C, hC, h⟩ := mem_iUnion₂.1 h; exact ⟨C, hC, subset_closure h⟩
    · obtain ⟨s, h⟩ := N57_2Fin.of_rim h
      obtain ⟨C, ⟨hC, h2⟩, -⟩ := hedge s z ⟨h, hn⟩
      obtain ⟨f, hfC, hfb⟩ := hC.2.2.2
      have h3 : z ∈ frontier C.U := by
        rw [(N38_1Fin.frontier_strip hfC).1]
        rw [← hfb s] at h2
        obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := h2
        exact ⟨_, N47_2Fin.realPt_front _, rfl⟩
      exact ⟨C, hC, frontier_subset_closure h3⟩
  -- a time in the closures of two passages
  have hends : ∀ C ∈ Z.disks, ∀ t ∈ I, ft X C.enter ≤ t → t ≤ ft X C.leave → X.run t ∈ closure C.U := fun C hC t ht h2 h3 => by
    by_cases hn : X.run t ∈ Z.contacts
    · have e := h1 _ hn t ⟨ht, rfl⟩
      rcases h2.eq_or_lt with h | h
      · have : X.run t = C.enter := by rw [← h]; exact first_run (K.sub hC.1.1)
        rw [this]; exact frontier_subset_closure ((N57_2Fin.enter_front hC).1)
      · rw [e] at h
        have h4 := K.free hC hn h
        have : X.run t = C.leave := ft_inj (run_mem _ ht) (K.sub hC.2.1.1) (le_antisymm (e ▸ h3) h4)
        rw [this]; exact frontier_subset_closure ((N57_2Fin.enter_front hC).2)
    · obtain ⟨D, hD, h4⟩ := hex _ (run_mem _ ht) hn
      have h5 := hT D hD _ h4 hn ⟨ht, rfl⟩
      by_cases hDC : D = C
      · exact hDC ▸ h4
      · exfalso
        have hlC := K.lt hC
        have hlD := K.lt hD
        have h6 : ft X D.enter ≤ t := h5.1
        have h7 : t ≤ ft X D.leave := h5.2
        -- the entrances differ
        have key : ∀ {A B : Chamber}, A ∈ Z.disks → B ∈ Z.disks → A ≠ B → ft X A.enter ≤ ft X B.enter → ft X A.leave ≤ ft X B.enter := fun {A B} hA hB hne hle => by
          rcases hle.eq_or_lt with h | h
          · exfalso
            have hm : ∃ z ∈ (Z .left).trace, ft X A.enter < ft X z ∧ ft X z < ft X A.leave ∧ ft X z < ft X B.leave := by
              obtain ⟨a, ha, ea⟩ := hA.1.1
              obtain ⟨b, hb', eb⟩ := hA.2.1.1
              obtain ⟨c, hc', ec⟩ := hB.2.1.1
              have hba : b < a := ((prec_iff (hw .left).1 hb' ha).1 (by rw [ea, eb]; exact hA.2.2.1 .left)).lt_of_ne fun e => disk_ne hA (by rw [← ea, ← eb, e])
              have hca : c < a := by
                have h8 : B.enter = A.enter := ft_inj (K.sub hB.1.1) (K.sub hA.1.1) h.symm
                exact ((prec_iff (hw .left).1 hc' ha).1 (by rw [ea, ec, ← h8]; exact hB.2.2.1 .left)).lt_of_ne fun e => disk_ne hB (by rw [h8, ← ea, ← ec, e])
              have hm := max_lt hba hca
              have hmI : (max b c + a) / 2 ∈ I := ⟨by linarith [ha.1, (hb'.1.trans (le_max_left b c))], by linarith [ha.2]⟩
              have lt_of : ∀ {x y : ℝ}, x ∈ I → y ∈ I → x < y → ft X ((Z .left).run y) < ft X ((Z .left).run x) := fun {x y} hx hy hxy =>
                lt_of_le_of_ne ((K.prec (run_mem _ hx) (run_mem _ hy)).1 ((prec_iff (hw .left).1 hx hy).2 hxy.le)) fun e =>
                  hxy.ne ((hw .left).1 hx hy (ft_inj (K.sub (run_mem _ hy)) (K.sub (run_mem _ hx)) e).symm)
              refine ⟨_, run_mem _ hmI, ?_, ?_, ?_⟩
              · rw [← ea]; exact lt_of hmI ha (by linarith)
              · rw [← eb]; exact lt_of hb' hmI (by linarith [le_max_left b c])
              · rw [← ec]; exact lt_of hc' hmI (by linarith [le_max_right b c])
            obtain ⟨z, z1, z2, z3, z4⟩ := hm
            have hzn : z ∉ Z.contacts := fun hc => absurd z3 (not_lt.2 (K.free hA hc z2))
            exact hne ((hedge .left z ⟨z1, hzn⟩).unique ⟨hA, (K.mem_edge hA).2 ⟨z1, z2, z3⟩⟩ ⟨hB, (K.mem_edge hB).2 ⟨z1, h ▸ z2, z4⟩⟩)
          · exact K.free hA hB.1 h
        have hcase : X.run t ∈ Z.contacts := by
          rcases le_total (ft X C.enter) (ft X D.enter) with h | h
          · have h8 := key hC hD (Ne.symm hDC) h
            have e : t = ft X D.enter := le_antisymm (h3.trans h8) h6
            rw [e, first_run (K.sub hD.1.1)]; exact hD.1
          · have h8 := key hD hC hDC h
            have e : t = ft X C.enter := le_antisymm (h7.trans h8) h2
            rw [e, first_run (K.sub hC.1.1)]; exact hC.1
        exact hn hcase
  have hprior : ∀ C ∈ Z.disks, ∀ B ∈ Z.disks, (C.prior B X ↔ (Z .left).precedes B.enter C.leave) := fun C hC B hB => by
    rw [K.prec hB.1.1 hC.2.1.1]; exact Iff.rfl
  have hpt : ∀ C ∈ Z.disks, (C.piece X).trace = X.run '' Icc (ft X C.enter) (ft X C.leave) := fun C hC =>
    N15_1.trace_part X (ft_mem _ _).1 (K.lt hC).le (ft_mem _ _).2
  refine ordered_of (G := Z.disks) ⟨hw, hord, hthin, hedge, hap, ⟨fun C hC => ⟨?_, K.sub hC.1.1, K.sub hC.2.1.1, K.lt hC, ?_, ?_⟩, ?_, ?_⟩, hB, fun C hC B hB _ => hprior C hC B hB,
    fun z hz => ?_, ?_, Subset.rfl⟩ hc hcon
  · obtain ⟨f, hfC, -⟩ := hC.2.2.2
    exact ⟨_, DefectA03.stripChart_exchange hfC⟩
  · rw [hpt C hC]; rintro _ ⟨t, ht, rfl⟩
    exact hends C hC t ⟨(ft_mem _ _).1.trans ht.1, ht.2.trans (ft_mem _ _).2⟩ ht.1 ht.2
  · rw [hpt C hC]; intro z hz
    have : z ∈ X.trace ∧ ft X C.enter ≤ ft X z ∧ ft X z ≤ ft X C.leave := by
      rcases front_cases hC hz with rfl | rfl | ⟨s, h⟩
      · exact ⟨K.sub hC.2.1.1, (K.lt hC).le, le_rfl⟩
      · exact ⟨K.sub hC.1.1, le_rfl, (K.lt hC).le⟩
      · obtain ⟨h2, h3, h4⟩ := (K.mem_edge hC).1 h
        exact ⟨K.sub h2, h3.le, h4.le⟩
    exact ⟨_, this.2, first_run this.1⟩
  · -- two passages
    intro C hC D hD hne
    by_contra hcon
    push Not at hcon
    obtain ⟨k1, k2⟩ := hcon
    have k1 : ft X D.enter < ft X C.leave := not_le.1 k1
    have k2 : ft X C.enter < ft X D.leave := not_le.1 k2
    -- a common time which is no contact
    obtain ⟨a, ha⟩ : ∃ a, a = max (ft X C.enter) (ft X D.enter) := ⟨_, rfl⟩
    obtain ⟨b, hb'⟩ : ∃ b, b = min (ft X C.leave) (ft X D.leave) := ⟨_, rfl⟩
    have hab : a < b := by rw [ha, hb']; exact max_lt (lt_min (K.lt hC) k2) (lt_min k1 (K.lt hD))
    have hmI : (a + b) / 2 ∈ I := ⟨by linarith [(ft_mem X C.enter).1.trans (le_max_left _ (ft X D.enter))], by linarith [(min_le_left (ft X C.leave) (ft X D.leave)).trans (ft_mem X C.leave).2]⟩
    have m1 : ft X C.enter < (a + b) / 2 := by linarith [le_max_left (ft X C.enter) (ft X D.enter)]
    have m2 : (a + b) / 2 < ft X C.leave := by linarith [min_le_left (ft X C.leave) (ft X D.leave)]
    have m3 : ft X D.enter < (a + b) / 2 := by linarith [le_max_right (ft X C.enter) (ft X D.enter)]
    have m4 : (a + b) / 2 < ft X D.leave := by linarith [min_le_right (ft X C.leave) (ft X D.leave)]
    have hn : X.run ((a + b) / 2) ∉ Z.contacts := fun h => by
      have e := h1 _ h _ ⟨hmI, rfl⟩
      exact absurd (K.free hC h (e ▸ m1)) (not_le.2 (e ▸ m2))
    exact hne (huniq hC hD hn (hends C hC _ hmI m1.le m2.le) (hends D hD _ hmI m3.le m4.le))
  · -- density
    intro s t hs hst ht
    obtain ⟨r, hr, hrn⟩ : ∃ r ∈ Ioo s t, X.run r ∉ Z.contacts := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a, ha⟩ : ∃ a, a = (2 * s + t) / 3 := ⟨_, rfl⟩
      obtain ⟨b, hb'⟩ : ∃ b, b = (s + 2 * t) / 3 := ⟨_, rfl⟩
      have hab : a < b := by linarith
      have hsub : Icc a b ⊆ Ioo s t := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hI : Icc a b ⊆ I := fun x hx => ⟨by linarith [(hsub hx).1], by linarith [(hsub hx).2]⟩
      have hinj : InjOn X.run (Icc a b) := fun x hx y hy e => by
        rw [h1 _ (hcon x (hsub hx)) x ⟨hI hx, rfl⟩, h1 _ (hcon y (hsub hy)) y ⟨hI hy, rfl⟩, e]
      have hnc : ∃ t ∈ I, X.run t ≠ X.run 0 := by
        by_contra h; push Not at h
        exact hab.ne (hinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ ((h a (hI ⟨le_rfl, hab.le⟩)).trans (h b (hI ⟨hab.le, le_rfl⟩)).symm))
      obtain ⟨τ, hτ⟩ := exists_rest hnc (hI ⟨le_rfl, hab.le⟩) (hI ⟨hab.le, le_rfl⟩) hab
      refine hthin (X.part a b) (fun x hx y hy e => ?_) ?_
      · obtain ⟨u, hu, rfl⟩ := hτ.surj hx
        obtain ⟨v, hv, rfl⟩ := hτ.surj hy
        rw [hτ.run u hu, hτ.run v hv] at e
        rw [hinj hu hv e]
      · rw [N15_1.trace_part X (hI ⟨le_rfl, hab.le⟩).1 hab.le (hI ⟨hab.le, le_rfl⟩).2]
        rintro _ ⟨x, hx, rfl⟩; exact hcon x (hsub hx)
    have hrI : r ∈ I := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨C, hC, h⟩ := hex _ (run_mem _ hrI) hrn
    have h2 := hT C hC _ h hrn ⟨hrI, rfl⟩
    refine ⟨C, hC, r, hr, lt_of_le_of_ne h2.1 fun e => hrn ?_, lt_of_le_of_ne h2.2 fun e => hrn ?_⟩
    · rw [← e]; show X.run (ft X C.enter) ∈ _; rw [first_run (K.sub hC.1.1)]; exact hC.1
    · rw [e]; show X.run (ft X C.leave) ∈ _; rw [first_run (K.sub hC.2.1.1)]; exact hC.2.1
  · -- once
    have hzX : z ∈ X.trace := K.sub hz.1
    unfold Curve.visits
    rw [show X.times z = {ft X z} from Subset.antisymm (fun t ht => h1 z hz t ht) (singleton_subset_iff.2 ⟨ft_mem _ _, first_run hzX⟩), encard_singleton]
  · rintro z ⟨hz, hn⟩
    obtain ⟨C, hC, h⟩ := hex z hz hn
    exact ⟨C, ⟨hC, h, hT C hC z h hn⟩, fun D hD => huniq hD.1 hC hn hD.2.1 h⟩

end IGBlueprint.Lib.N66_1Fin
