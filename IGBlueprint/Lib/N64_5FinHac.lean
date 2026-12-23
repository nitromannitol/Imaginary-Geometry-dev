import IGBlueprint.Lib.N64_5FinHam

/-!
# Node 64.5: a band in the half-plane with one walk replaced by a ray (the closed band)

The closed band of the pair `C` contains the closed band of `A` (`Dome.contains`), lies in the closed half-plane (`Dome.below`) and has a connected complement
(`Dome.conn'`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_times edge_free edge_unique across_sub open_sub contact_of contact_on disk_ne disk_closed front_rim across_open region_eq)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed south_out)

local notation "I" => unitInterval

namespace Dome

variable {σ : Side} {A C : BankPair} {R : Curve} {r₀ τ m : ℝ} {χ₁ χ₂ : ℝ → ℝ} (h : Dome σ A C R r₀ τ m χ₁ χ₂)
include h

theorem endC : ∀ s, (C s).run 1 = pole := both σ (by
  have := h.runR h.t2.mR
  rw [h.t2.right] at this; exact this.trans h.r1) (by rw [h.runO]; exact h.fi _)

/-- The disks of `A` after the last contact lie in the new region. -/
theorem far_in {l o : ℝ} {U V : Region} {f : SphereMap} (r : Region' σ A C l o (χ₁ l) U V f) (hl : l ∈ Ico 0 τ) {B : Chamber} (hB : B ∈ A.disks)
    (hfar : Far A B ((A σ).run l)) : B.U ⊆ U := by
  have hlI : l ∈ Icc 0 τ := ⟨hl.1, hl.2.le⟩
  have hs := h.simpleC
  have hoI : o ∈ I := ⟨r.ho.1, r.ho.2.le⟩
  have eo : (A σ.opp).run o = (A σ).run l := by rw [← h.runO, ← r.meet, h.runA hlI]
  have hBh := h.disks B hB
  have hoff : B.U ⊆ U ∪ V := by
    rw [r.un]
    rintro x hx (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases h.times ⟨r.hl.1.trans ht.1, ht.2⟩ with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [h.runA ha] at hx
        exact disjoint_left.1 (h.weak.clean hB) hx (rim_of (run_mem _ (h.tau_mem ha)))
      · rw [h.runR ha] at hx
        have := h.ray_front (run_mem _ (h.ray_mem ha))
        rw [N1_1.isOpen_half.frontier_eq] at this
        exact this.2 (hBh hx)
    · rw [h.runO] at hx
      exact disjoint_left.1 (h.weak.clean hB) hx (rim_of (run_mem _ ⟨r.ho.1.trans ht.1, ht.2⟩))
  refine (isPreconnected_iff_subset_of_disjoint.1 (disk_conn hB).isPreconnected U V r.regU.1 r.regV.1 hoff ?_).resolve_right fun hBV => ?_
  · rw [r.dis.inter_eq, inter_empty]
  -- a disk on the other side would have its right edge on the wrong side
  have dJ : Disjoint V (((C σ).part (χ₁ l) 1).trace ∪ ((C σ.opp).part o 1).trace) := by
    have ta := (Trk.of_part h.simple (h.t1.mem hlI) mem1 r.hl.2).choose_spec.imageC
    have tb := (Trk.of_part (hs σ.opp) hoI mem1 r.ho.2).choose_spec.imageC
    rw [image_id] at ta tb
    rw [show ((C σ).part (χ₁ l) 1).trace = _ from ta, show ((C σ.opp).part o 1).trace = _ from tb, disjoint_left]
    intro x hx h1
    have h2 : x ∈ U ∪ V := Or.inr hx
    rw [r.un] at h2; exact h2 h1
  have ta : ((C σ).part (χ₁ l) 1).trace = (C σ).run '' Icc (χ₁ l) 1 := by
    have := (Trk.of_part h.simple (h.t1.mem hlI) mem1 r.hl.2).choose_spec.imageC
    rwa [image_id] at this
  have tb : ((C σ.opp).part o 1).trace = (C σ.opp).run '' Icc o 1 := by
    have := (Trk.of_part (hs σ.opp) hoI mem1 r.ho.2).choose_spec.imageC
    rwa [image_id] at this
  have oa : ((C σ).part (χ₁ l) 1).openTrace = (C σ).run '' Ioo (χ₁ l) 1 := by
    have := (Trk.of_part h.simple (h.t1.mem hlI) mem1 r.hl.2).choose_spec.image
    rwa [image_id] at this
  have ob : ((C σ.opp).part o 1).openTrace = (C σ.opp).run '' Ioo o 1 := by
    have := (Trk.of_part (hs σ.opp) hoI mem1 r.ho.2).choose_spec.image
    rwa [image_id] at this
  obtain ⟨u₀, hu₀⟩ := r.regU.2.nonempty
  have hUoff : ∀ x ∈ U, x ∉ ((C σ).part (χ₁ l) 1).trace ∧ x ∉ ((C σ.opp).part o 1).trace := fun x hx => by
    have h2 : x ∈ U ∪ V := Or.inl hx
    rw [r.un, ← ta, ← tb] at h2
    exact ⟨fun h3 => h2 (Or.inl h3), fun h3 => h2 (Or.inr h3)⟩
  obtain ⟨-, g, hg, hgb⟩ := strip_sides r.loop r.regV (by
    rw [ta, tb]; exact side_front r.regV.1 r.regU.1 r.dis.symm (by rw [union_comm]; exact r.un)) dJ (p := u₀) (fun h1 => disjoint_left.1 r.dis hu₀ h1)
    (hUoff u₀ hu₀).1 (hUoff u₀ hu₀).2
  rw [N60_4Fin.part_start, N60_4Fin.part_finish, h.endC] at hg
  rw [oa, ob] at hgb
  obtain ⟨-, -, -, fB, hfB, hbB⟩ := id hB
  obtain ⟨⟨t, ht, e⟩, t', ht', e'⟩ := hfar σ.opp o hoI eo
  have htI : t ∈ I := ⟨hoI.1.trans ht.1, ht.2⟩
  have htI' : t' ∈ I := ⟨hoI.1.trans ht'.1, ht'.2⟩
  obtain ⟨htt, hedge⟩ := edge_at h.weak.simple hB (s := σ.opp) htI htI' e e'
  have hpV : pole ∉ V := fun h1 => disjoint_left.1 dJ h1 (Or.inl (by rw [ta]; exact ⟨1, ⟨r.hl.2.le, le_rfl⟩, h.endC _⟩))
  have key : ∀ s, bank g s = (C σ.opp).run '' Ioo o 1 → σ.opp = s := fun s hgs =>
    side_part (c := A σ.opp) (h.weak.simple _) (l := t) (e := t') (l' := o) (e' := 1) (u := (2 * t + t') / 3) (v := (t + 2 * t') / 3) htI htI' hoI mem1
      (by rw [e, e']; exact hfB) ((hbB _).trans hedge) (by rw [eo, show (A σ.opp).run 1 = pole from h.fi _, ← h.runA hlI]; exact hg)
      (by rw [hgs]; exact image_congr fun u _ => h.runO u) hBV hpV (by linarith) (by linarith) (by linarith) (by linarith [ht.1]) (by linarith [ht'.2])
  have hgg : ∀ s, bank g s = bank f s := by
    rcases hgb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := key _ h2
      have e2 : σ = .left := by cases σ; rfl; cases e1
      subst e2
      exact both .left (by rw [h1, r.bankS]) (by rw [r.bankO]; exact h2)
    · have e1 := key _ h1
      have e2 : σ = .right := by cases σ; cases e1; rfl
      subst e2
      exact both .right (by rw [h2, r.bankS]) (by rw [r.bankO]; exact h1)
  have hUV : V = U := region_eq hg r.chart hgg
  exact disjoint_left.1 r.dis hu₀ (hUV ▸ hu₀)

/-- **The new band contains the old one.** -/
theorem contains {l o : ℝ} {U V : Region} {f : SphereMap} (r : Region' σ A C l o (χ₁ l) U V f) (hl : l ∈ Ico 0 τ) (hlc : (A σ).run l ∈ A.contacts)
    (hc : Cut σ C (χ₁ l) o ⟨U, pole, (C σ).run (χ₁ l)⟩) (hnear : ∀ B ∈ A.disks, Near A B ((A σ).run l) → B ∈ C.disks) : A.closed ⊆ C.closed := by
  have hlI : l ∈ Icc 0 τ := ⟨hl.1, hl.2.le⟩
  have hdisk : ∀ B ∈ A.disks, B.U ⊆ C.closed := fun B hB => by
    rcases near_or h.weak hB hlc with h1 | h1
    · exact subset_closure.trans (disk_closed (hnear B hB h1))
    · exact (h.far_in r hl hB h1).trans (subset_closure.trans (disk_closed hc.disk))
  have hcl := band_closed C
  rintro x (hx | hx)
  · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
    exact hdisk B hB hxB
  rcases (rim_iff σ x).1 hx with ⟨t, ht, rfl⟩ | hx
  · rcases le_or_gt t τ with h1 | h1
    · rw [← h.runA ⟨ht.1, h1⟩]; exact Or.inr (rim_of (run_mem _ (h.t1.mem ⟨ht.1, h1⟩)))
    · by_contra hn
      obtain ⟨t', ht', h2, h3⟩ := h.weak.dense (s := σ) (run_mem _ ht) (hcl.isOpen_compl.inter (closed_run (A σ) 0 τ).isOpen_compl)
        ⟨hn, fun h4 => h1.not_ge ((mem_run_Icc (h.weak.simple σ) mem0 h.t1.hv ht).1 h4).2⟩
      obtain ⟨B, hB, h4⟩ := h.weak.edge σ t' ht' h3
      have h5 : B.U ⊆ C.closed := hdisk B hB
      exact h2.1 (hcl.closure_subset_iff.2 h5 (frontier_subset_closure (across_open hB h4)))
  · exact Or.inr ((rim_iff σ x).2 (Or.inr (by rw [h.eqO]; exact hx)))

/-- **The new band lies in the closed half-plane.** -/
theorem below {l' o : ℝ} {D : Chamber} (hc : Cut σ C l' o D) : C.closed ⊆ closure half := by
  rintro x (hx | hx)
  · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
    exact subset_closure (hc.half B hB hxB)
  rcases (rim_iff σ x).1 hx with ⟨t, ht, rfl⟩ | hx
  · rcases h.times ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · rw [h.runA hr]; exact h.sub (Or.inr (rim_of (run_mem _ (h.tau_mem hr))))
    · rw [h.runR hr]; exact frontier_subset_closure (h.ray_front (run_mem _ (h.ray_mem hr)))
  · rw [h.eqO] at hx; exact h.sub (Or.inr (rim_of hx))

/-- **The complement of the new band is connected.** -/
theorem conn' {l' o : ℝ} {D : Chamber} (hc : Cut σ C l' o D) (hl' : l' < m) (hsub : A.closed ⊆ C.closed) : IsPreconnected C.closedᶜ := by
  have hcl := band_closed C
  have hbelow := h.below hc
  have hlow : lower ⊆ C.closedᶜ := fun x hx h1 => disjoint_left.1 lower_off hx (hbelow h1)
  have hs0 : north (-1) ∈ C.closedᶜ := hlow south_lower
  suffices key : ∀ x ∈ C.closedᶜ, north (-1) ∈ connectedComponentIn C.closedᶜ x by
    have : C.closedᶜ = connectedComponentIn C.closedᶜ (north (-1)) := Subset.antisymm (fun x hx => by
      rw [← connectedComponentIn_eq (key x hx)]; exact mem_connectedComponentIn hx) (connectedComponentIn_subset _ _)
    rw [this]; exact isPreconnected_connectedComponentIn
  intro x hx
  by_contra hn
  set N := connectedComponentIn C.closedᶜ x with hN
  have hxN : x ∈ N := mem_connectedComponentIn hx
  have hNo : IsOpen N := N47_2Fin.isOpen_comp hcl.isOpen_compl x
  have hNC : N ⊆ C.closedᶜ := connectedComponentIn_subset _ _
  have hNlow : Disjoint N lower := by
    rw [disjoint_left]
    intro y hy hy'
    refine hn ?_
    rw [hN, connectedComponentIn_eq hy]
    exact lower_conn.subset_connectedComponentIn hy' hlow south_lower
  have hpC : pole ∈ C.closed := Or.inr (rim_of (s := σ) (h.endC σ ▸ run_mem _ mem1))
  have hNh : N ⊆ half := in_half hNo hNlow fun h1 => hNC h1 hpC
  -- a frontier point outside of the old band
  obtain ⟨y, hyA, hyN⟩ : ∃ y ∈ A.closedᶜ, y ∈ frontier N := by
    by_contra hnn
    push Not at hnn
    exact hn (N14_1.subset_of_frontier h.conn hNo hnn ⟨x, fun h1 => hx (hsub h1), hxN⟩ fun h1 => hs0 (hsub h1))
  have hyC : y ∈ C.closed := by
    by_contra h1
    obtain ⟨z, h2, h3⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hyN) _ (N47_2Fin.isOpen_comp hcl.isOpen_compl y) (mem_connectedComponentIn h1)
    rw [hNo.frontier_eq] at hyN
    refine hyN.2 ?_
    rw [hN, connectedComponentIn_eq h3, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn h1
  have hyr : y ∈ C.rim := hyC.resolve_left fun h1 => by
    obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.1 h1
    obtain ⟨z, h2, h3⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hyN) _ (disk_open hB) hyB
    exact hNC h3 (subset_closure.trans (disk_closed hB) h2)
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ioo r₀ 1, R.run r = y := by
    rcases (rim_iff σ y).1 hyr with ⟨t, ht, rfl⟩ | h1
    · rcases h.times ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact absurd (Or.inr (rim_of (s := σ) (h.runA hr ▸ run_mem _ (h.tau_mem hr)))) hyA
      · refine ⟨r, ⟨hr.1.lt_of_ne fun e => hyA ?_, hr.2.lt_of_ne fun e => hyA ?_⟩, (h.runR hr).symm⟩
        · rw [← e, h.t2.left, ← h.t1.right, h.runA h.t1.mR]
          exact Or.inr (rim_of (run_mem _ (h.tau_mem h.t1.mR)))
        · rw [e, h.t2.right, h.endC, ← h.fi σ]
          exact Or.inr (rim_of (run_mem _ mem1))
    · exact absurd (Or.inr (rim_of (s := σ.opp) (h.eqO ▸ h1))) hyA
  -- near this point the half-plane is in the last disk
  have hyR : R.run r ∈ σ.physicalRay := h.ray ▸ ⟨r, ⟨h.hr.trans hr.1, hr.2⟩, rfl⟩
  obtain ⟨a, -, ea⟩ := hyR
  obtain ⟨K, hK, hKs, O', hO', hyO', -, hhO'⟩ := strip_loc half_chart.1 a (band_closed A).isOpen_compl (by rw [id, show realPt a = R.run r from ea]; exact hyA)
  rw [id, show realPt a = R.run r from ea] at hyO'
  have hKC : ∀ z ∈ K, z ∉ C.rim := fun z hz h1 => by
    rcases (rim_iff σ z).1 h1 with ⟨t, ht, rfl⟩ | h1
    · rcases h.times ht with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact (hKs hz).2 (Or.inr (rim_of (s := σ) (h.runA hq ▸ run_mem _ (h.tau_mem hq))))
      · have h2 := h.ray_front (run_mem R (h.ray_mem hq))
        rw [N1_1.isOpen_half.frontier_eq, ← h.runR hq] at h2
        exact h2.2 (hKs hz).1
    · exact (hKs hz).2 (Or.inr (rim_of (s := σ.opp) (h.eqO ▸ h1)))
  have hDh := hc.half D hc.disk
  have hyD : R.run r ∈ frontier D.U := by
    refine across_open (s := σ) hc.disk ?_
    rw [hc.edgeS, ← h.runR (Ioo_subset_Icc_self hr)]
    have := h.t2.mapsO hr
    exact ⟨_, ⟨hl'.trans this.1, this.2⟩, rfl⟩
  have hKD : K ⊆ D.U := by
    refine N14_1.subset_of_frontier hK (disk_open hc.disk) (fun z hz h1 => hKC z hz (front_rim hc.disk h1)) ?_
    obtain ⟨z, h1, h2⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hyD) _ hO' hyO'
    exact ⟨z, hhO' ⟨hDh h2, h1⟩, h2⟩
  obtain ⟨z, h1, h2⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hyN) _ hO' hyO'
  exact hNC h2 (subset_closure.trans (disk_closed hc.disk) (hKD (hhO' ⟨hNh h2, h1⟩)))

/-- **The band in the half-plane with one walk replaced by a ray.** -/
theorem main : ∃ l' o D, Cut σ C l' o D ∧ l' < m ∧ A.closed ⊆ C.closed ∧ C.closed ⊆ closure half ∧ IsPreconnected C.closedᶜ := by
  obtain ⟨l, hl, hlc, hlast⟩ := h.last_contact
  obtain ⟨o, U, V, f, r, -, freeS⟩ := h.exists_region hl hlc hlast
  obtain ⟨hc, hnear⟩ := h.cut r hl hlc freeS
  have hlm : χ₁ l < m := h.t1.right ▸ h.t1.mono ⟨hl.1, hl.2.le⟩ h.t1.mR hl.2
  have h1 := h.contains r hl hlc hc hnear
  exact ⟨_, _, _, hc, hlm, h1, h.below hc, h.conn' hc hlm h1⟩

end Dome

end IGBlueprint.Lib.N64_5Fin
