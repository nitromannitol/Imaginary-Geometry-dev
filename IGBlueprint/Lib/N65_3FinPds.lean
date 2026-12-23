import IGBlueprint.Lib.N65_3FinPhs
import IGBlueprint.Lib.N57_2FinLmt
import IGBlueprint.Lib.N57_2FinDet

/-!
# Node 65.3: a disk of the later path in a disk of the path

`disk_side`: the transfer of `half_side` to two disks with charts. `img_disk`: the image of a later disk lies in one disk of the path.
`first_le`: the lifted chart keeps the order of the first visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 open_sub Whole pre_of_ordered trace_closed rim_trace walk_closed across_open front_rim open_image pt_value first_run)
open IGBlueprint.Lib.N57_2Fin (Stp Is Ph wp lc liftC split_trace Ph_open Ph_half Ph_cont Ph_inj Ph_conf half_free disk_open disk_conn band_closed south_out lift_tail lift_ok lift_end exists_rest)
open IGBlueprint.Lib.N23_1Fin (AllGen)

local notation "I" => unitInterval

/-- **Two nested disks have their edges on the same side.** -/
theorem disk_side {f g Φ : SphereMap} {U U' : Region} {x y p q m : Sph} {s σ : Side} (hf : StripChart f U x y) (hU : pole ∉ U)
    (hg : StripChart g U' p q) (hU' : pole ∉ U') (hΦ : ContinuousOn Φ (closure U')) (hm : MapsTo Φ U' U) (hi : InjOn Φ U')
    (hd : ∀ z, pt z ∈ U' → DifferentiableAt ℂ (localCoord Φ) z) (hp : Φ p = x) (hq : Φ q = y) (h1 : m ∈ bank g σ) (h2 : Φ m ∈ bank f s) : σ = s := by
  have hfs := N38_1Fin.frontier_strip hf
  have hgs := N38_1Fin.frontier_strip hg
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set J := InverseOn f (closure half) with hJ
  have hΦcl : MapsTo Φ (closure U') (closure U) := hm.closure_of_continuousOn hΦ
  have hgcl : MapsTo g (closure half) (closure U') := fun z hz => hgs.2.1 ▸ mem_image_of_mem g hz
  have hin : ∀ z ∈ closure half, Φ (g z) ∈ f '' closure half := fun z hz => hfs.2.1 ▸ hΦcl (hgcl hz)
  have hF : ∀ z ∈ closure half, J (Φ (g z)) ∈ closure half ∧ f (J (Φ (g z))) = Φ (g z) := fun z hz => N14_1.inverseOn_spec (hin z hz)
  have hinv : ∀ z ∈ closure half, ∀ w ∈ closure half, Φ (g z) = f w → J (Φ (g z)) = w := fun z hz w hw e =>
    hf.2 (hF z hz).1 hw ((hF z hz).2.trans e)
  have hgU : MapsTo g half U' := hg.1.1.1.2.2.1.mapsTo
  have hhalf : MapsTo (J ∘ Φ ∘ g) half half := fun z hz => by
    have h3 : Φ (g z) ∈ U := hm (hgU hz)
    rw [hfs.2.2] at h3
    obtain ⟨w, hw, e⟩ := h3
    show J (Φ (g z)) ∈ half
    rw [hinv z (subset_closure hz) w (subset_closure hw) e.symm]; exact hw
  have hinj : InjOn (J ∘ Φ ∘ g) half := fun z hz w hw e => by
    have e' : J (Φ (g z)) = J (Φ (g w)) := e
    have h3 : Φ (g z) = Φ (g w) := by rw [← (hF z (subset_closure hz)).2, e', (hF w (subset_closure hw)).2]
    exact hg.2 (subset_closure hz) (subset_closure hw) (hi (hgU hz) (hgU hw) h3)
  have hcf := N17_2Chart.conformal hU' hg
  have hch := N17_2Chart.conformal hU hf
  have hci := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hch
  have hpol : ∀ {z : Sph}, z ∈ half → z ≠ pole := fun h e => N17_2Comp.pole_not_mem_half (e ▸ h)
  have hgpt : ∀ z ∈ H, pt (localCoord g z) = g (pt z) := fun z hz => pt_value fun e => hU' (e ▸ hgU (N17_2Chart.mem_half.2 hz))
  have hdiff : DifferentiableOn ℂ (localCoord (J ∘ Φ ∘ g)) H := by
    have hΦd : DifferentiableOn ℂ (fun z => localCoord Φ (localCoord g z)) H := fun z hz =>
      (DifferentiableAt.comp z (hd _ (by rw [hgpt z hz]; exact hgU (N17_2Chart.mem_half.2 hz)))
        ((hcf.1 z hz).differentiableAt (N1_1.isOpen_H.mem_nhds hz))).differentiableWithinAt
    have hval : ∀ z ∈ H, localCoord Φ (localCoord g z) = value (Φ (g (pt z))) := fun z hz => by
      show value (Φ (pt (localCoord g z))) = _; rw [hgpt z hz]
    refine (hci.1.comp hΦd fun z hz => ?_).congr fun z hz => ?_
    · show pt (localCoord Φ (localCoord g z)) ∈ U
      have h3 : Φ (g (pt z)) ∈ U := hm (hgU (N17_2Chart.mem_half.2 hz))
      rw [hval z hz, pt_value fun e => hU (e ▸ h3)]; exact h3
    · have h4 : (J ∘ Φ ∘ g) (pt z) ∈ half := hhalf (N17_2Chart.mem_half.2 hz)
      have h5 : pt (localCoord (J ∘ Φ ∘ g) z) = J (Φ (g (pt z))) := pt_value (hpol h4)
      have h6 : localCoord (J ∘ Φ ∘ g) z ∈ H := N17_2Chart.mem_half.1 (by rw [h5]; exact h4)
      have h7 : localCoord f (localCoord (J ∘ Φ ∘ g) z) = localCoord Φ (localCoord g z) := by
        show value (f (pt (localCoord (J ∘ Φ ∘ g) z))) = _
        rw [h5, (hF _ (subset_closure (N17_2Chart.mem_half.2 hz))).2, hval z hz]
      show _ = Function.invFunOn (localCoord f) QuantumZipper.H (localCoord Φ (localCoord g z))
      rw [← h7]
      exact (hch.2.injOn.leftInvOn_invFunOn h6).symm
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := h1
  obtain ⟨_, ⟨t', ht', rfl⟩, e⟩ := h2
  refine half_side ((N14_1.continuousOn_inverseOn hK hf.1.1.2 hf.2).comp (hΦ.comp hg.1.1.2 hgcl) hin) hhalf hinj
    (fun z hz => (hdiff z (N17_2Chart.mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz)))
    ?_ ?_ ht ht' ?_
  · exact hinv _ N17_2Chart.pt_zero_mem _ N17_2Chart.pt_zero_mem (by rw [hg.1.2.1, hp, hf.1.2.1])
  · exact hinv _ N17_2Chart.pole_mem _ N17_2Chart.pole_mem (by rw [hg.1.2.2, hq, hf.1.2.2])
  · exact hinv _ (N47_2Fin.real_cl _) _ (N47_2Fin.real_cl _) e.symm

section Path

variable {r r' : Radial} {T : ℝ≥0} {v' : ℂ} {Z Z' : BankPair} (hw : Whole r) (hA : AllGen r.W) (S : Stp r T r' v' Z') (hZ : Is Z (liftC r))
include hw hA S hZ

/-- The image of a later disk is in the closed band. -/
theorem img_closed {C : Chamber} (hC : C ∈ Z'.disks) : Ph r.W T '' C.U ⊆ Z.closed := by
  have hFc : IsPreconnected Z.closedᶜ := hZ.ord.2.2.2.2.2.2.2.2.2.2.2.1.isPreconnected
  have hsF : north (-1) ∉ Z.closed := fun h => south_out (hZ.sub h)
  obtain ⟨-, -, b3⟩ := split_trace hw hA S
  have hrim : Ph r.W T '' Z'.rim ⊆ Z.closed := (image_mono (rim_trace (pre_of_ordered S.is.ord))).trans (b3.trans (trace_closed (pre_of_ordered hZ.ord)))
  have hCh := S.is.disk C hC
  have hCo : IsOpen C.U := disk_open hC
  have hD := Ph_open hA (T := T) hCo hCh
  by_contra hn
  obtain ⟨_, ⟨x, hxC, rfl⟩, hn⟩ := not_subset.1 hn
  have h1 : Z.closedᶜ ⊆ Ph r.W T '' C.U := by
    refine N14_1.subset_of_frontier hFc hD (fun y hy hf => ?_) ⟨_, hn, ⟨x, hxC, rfl⟩⟩
    rw [hD.frontier_eq] at hf
    have hcl : closure (Ph r.W T '' C.U) ⊆ Ph r.W T '' closure C.U := by
      refine closure_minimal (image_mono subset_closure) ?_
      exact (isClosed_closure.isCompact.image_of_continuousOn ((Ph_cont hA).mono (closure_mono hCh))).isClosed
    obtain ⟨z, hz, rfl⟩ := hcl hf.1
    by_cases hzC : z ∈ C.U
    · exact hf.2 ⟨z, hzC, rfl⟩
    · exact hy (hrim ⟨z, front_rim hC (by rw [hCo.frontier_eq]; exact ⟨hz, hzC⟩), rfl⟩)
  obtain ⟨z, hz, e⟩ := h1 hsF
  exact south_out (e ▸ subset_closure (Ph_half hA (hCh hz)))

/-- The image of a later disk does not meet the rim. -/
theorem img_free {C : Chamber} (hC : C ∈ Z'.disks) : Disjoint (Ph r.W T '' C.U) Z.rim := by
  have hD := Ph_open hA (T := T) (disk_open hC) (S.is.disk C hC)
  have h1 : Ph r.W T '' C.U ⊆ interior Z.closed := interior_maximal (img_closed hw hA S hZ hC) hD
  rw [← hZ.ord.2.2.2.2.2.2.2.2.2.2.2.2, disjoint_left]
  exact fun x hx hf => hf.2 (h1 hx)

/-- **The image of a later disk is in one disk.** -/
theorem img_disk {C C' : Chamber} (hC : C ∈ Z.disks) (hC' : C' ∈ Z'.disks) {s s' : Side} {p : Sph} (hp : p ∈ (Z'.across C' s').openTrace)
    (hx : Ph r.W T p ∈ (Z.across C s).openTrace) : MapsTo (Ph r.W T) C'.U C.U := by
  have hCh := S.is.disk C' hC'
  have hD := Ph_open hA (T := T) (disk_open hC') hCh
  refine mapsTo_iff_image_subset.2 (N14_1.subset_of_frontier ((disk_conn hC').isPreconnected.image _ ((Ph_cont hA).mono (hCh.trans subset_closure)))
    (disk_open hC) (fun y hy hf => disjoint_left.1 (img_free hw hA S hZ hC') hy (front_rim hC hf)) ?_)
  obtain ⟨B, hB, h1, h2⟩ := N60_4Fin.edge_near hZ.ord hC s
  have hpc : p ∈ closure C'.U := frontier_subset_closure (across_open hC' hp)
  have h3 : Ph r.W T ⁻¹' B ∈ 𝓝[C'.U] p :=
    nhdsWithin_mono _ (hCh.trans subset_closure) ((Ph_cont hA p (closure_mono hCh hpc)) (hB.mem_nhds (h1 hx)))
  have := mem_closure_iff_nhdsWithin_neBot.1 hpc
  obtain ⟨y, hy, hyC⟩ := Filter.nonempty_of_mem (Filter.inter_mem h3 self_mem_nhdsWithin)
  have h4 : Ph r.W T y ∈ closure C.U ∩ B := h2 ▸ ⟨img_closed hw hA S hZ hC' ⟨y, hyC, rfl⟩, hy⟩
  exact mem_closure_iff_nhds.1 h4.1 _ (hD.mem_nhds ⟨y, hyC, rfl⟩)

omit hZ in
/-- **The order of the first visits.** -/
theorem first_le {p q : Sph} (hp : p ∈ (liftC r').trace) (hq : q ∈ (liftC r').trace)
    (hp0 : Ph r.W T p ∉ (fun t => wp (lc r t)) '' Icc 0 T) (hq0 : Ph r.W T q ∉ (fun t => wp (lc r t)) '' Icc 0 T)
    (hpf : ∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T p → (liftC r').firstTime {p} ≤ (liftC r').firstTime {y})
    (hqf : ∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T q → (liftC r').firstTime {q} ≤ (liftC r').firstTime {y})
    (hle : (liftC r').firstTime {p} ≤ (liftC r').firstTime {q}) :
    (liftC r).firstTime {Ph r.W T p} ≤ (liftC r).firstTime {Ph r.W T q} := by
  obtain ⟨a, ha, h1, -, h3⟩ := lift_tail hA S.gen S.later hw S.whole
  have L' := lift_ok S.whole S.gen v' S.start
  have hc : (liftC r').trace ⊆ closure half := L'.1.2.2.1
  have hF : ContinuousOn (fun s => Ph r.W T ((liftC r').run s)) I :=
    ((Ph_cont hA).mono hc).comp (N17_2Window.continuous_run _).continuousOn fun t ht => run_mem _ ht
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hr : ∀ u ∈ Icc (0:ℝ) 1, ((liftC r').map (Ph r.W T)).run (φ u) = Ph r.W T ((liftC r').run u) := hφ.run
  have hfirst : ∀ p ∈ (liftC r').trace, (∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T p → (liftC r').firstTime {p} ≤ (liftC r').firstTime {y}) →
      ((liftC r').map (Ph r.W T)).firstTime {Ph r.W T p} = φ ((liftC r').firstTime {p}) ∧ Ph r.W T p ∈ ((liftC r').map (Ph r.W T)).trace := by
    intro p hp hu
    have h1 := N4_1.firstTime_mem (liftC r') {p}
    have h2 := first_run hp
    have hz' : Ph r.W T p ∈ ((liftC r').map (Ph r.W T)).trace := ⟨_, hφ.maps h1, by rw [hr _ h1, h2]⟩
    refine ⟨le_antisymm (N4_1.firstTime_le (hφ.maps h1) (by rw [hr _ h1, h2]; rfl)) ?_, hz'⟩
    obtain ⟨x, hx, e⟩ := hφ.surj (N4_1.firstTime_mem ((liftC r').map (Ph r.W T)) {Ph r.W T p})
    have h3 := first_run hz'
    rw [← e, hr x hx] at h3
    rw [← e]
    exact hφ.mono h1 hx ((hu _ (run_mem _ hx) h3).trans (N4_1.firstTime_le hx rfl))
  obtain ⟨e1, m1⟩ := hfirst p hp hpf
  obtain ⟨e2, m2⟩ := hfirst q hq hqf
  have hpast : ∀ x, x ∉ (fun t => wp (lc r t)) '' Icc 0 T → x ∈ ((liftC r').map (Ph r.W T)).trace → a < 1 ∧ x ∈ (liftC r).trace ∧
      (liftC r).firstTime {x} ∈ Icc a 1 := fun x hno hm => by
    rw [← h3] at hno
    rw [← h1, N15_1.trace_part _ ha.1 ha.2 le_rfl] at hm
    have hm' : x ∈ (liftC r).trace := image_mono (Icc_subset_Icc_left ha.1) hm
    have hI := N4_1.firstTime_mem (liftC r) {x}
    have hge : a < (liftC r).firstTime {x} := by
      by_contra hle
      exact hno ⟨_, ⟨hI.1, not_lt.1 hle⟩, first_run hm'⟩
    exact ⟨hge.trans_le hI.2, hm', hge.le, hI.2⟩
  obtain ⟨ha1, n1, n2⟩ := hpast _ hp0 m1
  obtain ⟨-, n3, n4⟩ := hpast _ hq0 m2
  have hne : ∃ t ∈ I, (liftC r).run t ≠ (liftC r).run 0 := by
    by_contra hn
    push Not at hn
    refine hp0 (h3 ▸ ⟨0, ⟨le_rfl, ha.1⟩, ?_⟩)
    rw [← hn _ (N4_1.firstTime_mem (liftC r) {Ph r.W T p}), first_run n1]
  obtain ⟨τ, hτ⟩ := exists_rest hne ha ⟨zero_le_one, le_rfl⟩ ha1
  rw [h1] at hτ
  rw [← hτ.le_iff n2 n4, ← hτ.first n1 n2, ← hτ.first n3 n4, e1, e2]
  exact hφ.mono (N4_1.firstTime_mem _ _) (N4_1.firstTime_mem _ _) hle

end Path

end IGBlueprint.Lib.N65_3Fin
