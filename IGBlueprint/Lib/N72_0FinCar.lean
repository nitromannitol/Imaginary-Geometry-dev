import IGBlueprint.Lib.N65_3FinPlt
import IGBlueprint.Lib.N51_4FinGrm

/-!
# Node 72.0: the banks after a time, for every `K > 4`

`bank_later` is `N65_3Fin.bank_later` for banks without the clause of the contacts near the target (`Aft` in the place of `Stp`), so that it can be used
for `8 ≤ K`. The proofs are those of `N65_3FinPds` and `N65_3FinPlt`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Car

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 open_sub Whole pre_of_ordered trace_closed rim_trace across_sub across_open edge_free free_dense
  first_run prec_iff contact_of contact_on front_rim walk_closed open_image pt_value)
open IGBlueprint.Lib.N57_2Fin (Later Is Ph wp lc liftC liftF_cont liftF_mem Ph_open Ph_half Ph_cont Ph_conf Ph_inj half_free disk_open disk_conn disks_count rim_of
  of_rim lc_cont wp_cont band_closed south_out lift_tail lift_end exists_rest)
open IGBlueprint.Lib.N60_4Fin (move_ends across_arc)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N65_3Fin (disk_side three_in first_pre)

local notation "I" => unitInterval

theorem lift_half {r : Radial} (h : Whole r) (hA : AllGen r.W) : (liftC r).trace ⊆ closure half := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (liftF_cont h hA)
  unfold liftC; rw [hφ.trace]; rintro _ ⟨s, -, rfl⟩; exact liftF_mem hA s

/-- A path after a time, with its banks. -/
structure Aft (r : Radial) (T : ℝ≥0) (r' : Radial) (Z' : BankPair) : Prop where
  later : Later r r' T
  whole : Whole r'
  gen : AllGen r'.W
  is : Is Z' (liftC r')

section Path

variable {r r' : Radial} {T : ℝ≥0} {Z Z' : BankPair}

theorem split_trace (hw : Whole r) (hA : AllGen r.W) (S : Aft r T r' Z') : (liftC r).trace ⊆ (fun t => wp (lc r t)) '' Icc 0 T ∪ Ph r.W T '' (liftC r').trace ∧
    (fun t => wp (lc r t)) '' Icc 0 T ⊆ (liftC r).trace ∧ Ph r.W T '' (liftC r').trace ⊆ (liftC r).trace := by
  obtain ⟨a, ha, h1, -, h3⟩ := lift_tail hA S.gen S.later hw S.whole
  have hc : (liftC r').trace ⊆ closure half := lift_half S.whole S.gen
  have h4 : ((liftC r').map (Ph r.W T)).trace = Ph r.W T '' (liftC r').trace := N54_1Fin.trace_map_on ((Ph_cont hA).mono hc)
  have h5 : ((liftC r).part a 1).trace = (liftC r).run '' Icc a 1 := N15_1.trace_part _ ha.1 ha.2 le_rfl
  rw [h1, h4] at h5
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_total x a with h | h
    · left; rw [← h3]; exact ⟨x, ⟨hx.1, h⟩, rfl⟩
    · right; rw [h5]; exact ⟨x, ⟨h, hx.2⟩, rfl⟩
  · rw [← h3]; exact image_mono (Icc_subset_Icc_right ha.2)
  · rw [h5]; exact image_mono (Icc_subset_Icc_left ha.1)

variable (hw : Whole r) (hA : AllGen r.W) (S : Aft r T r' Z') (hZ : Is Z (liftC r))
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
  have hc : (liftC r').trace ⊆ closure half := lift_half S.whole S.gen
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

/-- **A bank off the past is a bank of the later path**, also at the other lifts of the past. -/
theorem bank_later {r r' : Radial} {T : ℝ≥0} {Z Z' : BankPair} (hw : Whole r) (hA : AllGen r.W) (S : Aft r T r' Z') (hZ : Is Z (liftC r))
    (s : Side) {x : Sph} (hx : x ∈ (Z s).trace) (hoff : x ∉ (fun t => wp (lc r t)) '' Icc 0 T) : x ∈ Ph r.W T '' (Z' s).trace := by
  by_contra hbad
  have hP := pre_of_ordered hZ.ord
  have hP' := pre_of_ordered S.is.ord
  have hYc : (liftC r').trace ⊆ closure half := lift_half S.whole S.gen
  have hsub' : ∀ e, (Z' e).trace ⊆ (liftC r').trace := fun e => (hP'.back e).1
  have hcΦ := Ph_cont hA (T := T)
  obtain ⟨a1, -, -⟩ := split_trace hw hA S
  -- the bad set is open
  set P := (fun t => wp (lc r t)) '' Icc 0 T with hPd
  set F := P ∪ Ph r.W T '' (Z' s).trace with hFd
  have hF : IsClosed F := by
    refine IsClosed.union (isCompact_Icc.image (wp_cont.comp (lc_cont hA))).isClosed ?_
    exact ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn (hcΦ.mono ((hsub' s).trans hYc))).isClosed
  have hxF : x ∉ F := fun h => h.elim hoff hbad
  obtain ⟨w, hwF, hwZ, hwc⟩ := mem_closure_iff.1 (free_dense hP hx) _ hF.isOpen_compl hxF
  obtain ⟨C, ⟨hC, t₀, ht₀, rfl⟩, -⟩ := hP.edge s w ⟨hwZ, hwc⟩
  have ha := across_arc (hP.walk s).1 hC
  set c := Z.across C s with hcd
  obtain ⟨u, v, htuv, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 (((hF.isOpen_compl.preimage (N17_2Window.continuous_run c)).inter isOpen_Ioo).mem_nhds
    ⟨hwF, ht₀⟩)
  have hcZ : ∀ t ∈ Ioo u v, c.run t ∈ (Z s).trace := fun t ht => across_sub hC (run_mem _ (Ioo_subset_Icc_self (huv ht).2))
  -- the first preimages
  have hpre : ∀ t ∈ Ioo u v, ∃ C' ∈ Z'.disks, ∃ p ∈ (Z'.across C' s.opp).openTrace, Ph r.W T p = c.run t ∧
      ∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T p → (liftC r').firstTime {p} ≤ (liftC r').firstTime {y} := fun t ht => by
    have h1 := hcZ t ht
    have h2 : c.run t ∉ F := (huv ht).1
    obtain ⟨p, hp, e, hf⟩ := first_pre (hcΦ.mono hYc) ((a1 ((hP.back s).1 h1)).resolve_left fun h => h2 (Or.inl h))
    have hrim : p ∈ Z'.rim := by
      refine (trace_closed hP' hp).resolve_left fun h => ?_
      obtain ⟨C', hC', hpC⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (img_free hw hA S hZ hC') ⟨p, hpC, rfl⟩ (e ▸ rim_of h1)
    have hns : p ∉ (Z' s).trace := fun h => h2 (Or.inr ⟨p, h, e⟩)
    have hpo : p ∈ (Z' s.opp).trace := by
      obtain ⟨e', he'⟩ := of_rim hrim
      cases s <;> cases e' <;> first | exact absurd he' hns | exact he'
    obtain ⟨C', ⟨hC', hpC⟩, -⟩ := hP'.edge s.opp p ⟨hpo, fun h => hns (contact_on s h)⟩
    exact ⟨C', hC', p, hpC, e, hf⟩
  have hunc : ¬ (Ioo u v).Countable := fun h => by
    have := h.measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith [htuv.1, htuv.2]
  obtain ⟨C', hC', t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h23, ⟨p₁, hp₁, e₁, f₁⟩, ⟨p₂, hp₂, e₂, f₂⟩, p₃, hp₃, e₃, f₃⟩ := three_in hunc (disks_count hP') hpre
  have ha' := across_arc (hP'.walk s.opp).1 hC'
  set d := Z'.across C' s.opp with hdd
  have hdsub : d.trace ⊆ (Z' s.opp).trace := across_sub hC'
  -- the order
  have key : ∀ {t t' : ℝ} {ζ ζ' : ℝ}, t ∈ Ioo u v → t' ∈ Ioo u v → t < t' → ζ ∈ Ioo (0:ℝ) 1 → ζ' ∈ Ioo (0:ℝ) 1 → Ph r.W T (d.run ζ) = c.run t →
      Ph r.W T (d.run ζ') = c.run t' →
      (∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T (d.run ζ) → (liftC r').firstTime {d.run ζ} ≤ (liftC r').firstTime {y}) →
      (∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T (d.run ζ') → (liftC r').firstTime {d.run ζ'} ≤ (liftC r').firstTime {y}) → ζ < ζ' := by
    intro t t' ζ ζ' ht ht' hlt hζ hζ' e e' hf hf'
    by_contra hn
    have hζI := Ioo_subset_Icc_self hζ
    have hζI' := Ioo_subset_Icc_self hζ'
    have tI := Ioo_subset_Icc_self (huv ht).2
    have tI' := Ioo_subset_Icc_self (huv ht').2
    have m := hdsub (run_mem _ hζI)
    have m' := hdsub (run_mem _ hζI')
    have k1 : d.precedes (d.run ζ') (d.run ζ) := (prec_iff ha'.simple hζI' hζI).2 (not_lt.1 hn)
    have k2 := ((hP'.back s.opp).2 _ m' _ m).1 ((ha'.prec _ (run_mem _ hζI') _ (run_mem _ hζI)).1 k1)
    have k3 := first_le hw hA S (hsub' _ m) (hsub' _ m') (by rw [e]; exact fun h => (huv ht).1 (Or.inl h))
      (by rw [e']; exact fun h => (huv ht').1 (Or.inl h)) hf hf' k2.2.2
    rw [e, e'] at k3
    have k4 := ((hP.back s).2 _ (hcZ t' ht') _ (hcZ t ht)).2 ⟨(hP.back s).1 (hcZ t ht), (hP.back s).1 (hcZ t' ht'), k3⟩
    have k5 := (prec_iff ha.simple tI' tI).1 ((ha.prec _ (run_mem _ tI') _ (run_mem _ tI)).2 k4)
    linarith
  have hx₂ : Ph r.W T p₂ ∈ c.openTrace := e₂ ▸ ⟨t₂, (huv ht₂).2, rfl⟩
  have hmaps := img_disk hw hA S hZ hC hC' hp₂ hx₂
  obtain ⟨ζ₁, z₁, rfl⟩ := hp₁
  obtain ⟨ζ₂, z₂, rfl⟩ := hp₂
  obtain ⟨ζ₃, z₃, rfl⟩ := hp₃
  have o1 := key ht₁ ht₂ h12 z₁ z₂ e₁ e₂ f₁ f₂
  have o2 := key ht₂ ht₃ h23 z₂ z₃ e₂ e₃ f₂ f₃
  -- the two disks between the outer points
  obtain ⟨f, hf, hfb⟩ := hC.2.2.2
  obtain ⟨g, hg, hgb⟩ := hC'.2.2.2
  obtain ⟨f', hf', hfb'⟩ := move_ends (c := c) (s := s) (by rw [ha.start, ha.finish]; exact hf) ha.simple (hfb s) (huv ht₁).2.1 (h12.trans h23) (huv ht₃).2.2
  obtain ⟨g', hg', hgb'⟩ := move_ends (c := d) (s := s.opp) (by rw [ha'.start, ha'.finish]; exact hg) ha'.simple (hgb s.opp) z₁.1 (o1.trans o2) z₃.2
  have hCh := hZ.disk C hC
  have hCh' := S.is.disk C' hC'
  have hpH := N17_2Comp.pole_not_mem_half
  have := disk_side (Φ := Ph r.W T) (σ := s.opp) (s := s) (m := d.run ζ₂) hf' (fun h => hpH (hCh h)) hg' (fun h => hpH (hCh' h))
    (hcΦ.mono (closure_mono hCh')) hmaps
    (fun a ha b hb e => Ph_inj hA (subset_closure (hCh' ha)) (subset_closure (hCh' hb)) e fun _ => half_free hA (hCh' ha))
    (fun z hz => (Ph_conf hA (hCh' hz)).2) e₁ e₃ (by rw [hgb']; exact ⟨ζ₂, ⟨o1, o2⟩, rfl⟩) (by rw [hfb', e₂]; exact ⟨t₂, ⟨h12, h23⟩, rfl⟩)
  cases s <;> exact absurd this (by decide)

end IGBlueprint.Lib.N72_0Fin.Car
