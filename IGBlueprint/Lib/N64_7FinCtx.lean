import IGBlueprint.Lib.N64_7FinDefs
import IGBlueprint.Lib.N64_8FinCvr
import IGBlueprint.Lib.N64_8FinSur
import IGBlueprint.Lib.N67_2FinEnc

/-!
# Node 64.7: the joined band and the cover (deterministic)

Facts on a fusion in the context `Ctx`: the projection `F = coverIn d.u` is continuous on the joined band, commutes with the turns `dk n` of the cover, is
injective inside the joined band, and sends the inside off the image of the sides. Clauses 2 to 6 of 64.7.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem pre_of_ordered rim_trace disk_closed)
open IGBlueprint.Lib.N57_2Fin (wp lc ph liftC wp_inj wp_wc wc_wp wp_ne wp_closure wp_cont wp_half half_wc half_ne disk_open disk_conn band_closed)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Fusion (inclusion X old oldBanks)
open IGBlueprint.Fusion (Y)
open IGBlueprint.Lib.N64_5Fin (Weak weak_of)
open IGBlueprint.Lib.N66_3Fin (dk dk_half dk_ne dk_out)

variable {d : Fusion} {r' : Radial}

theorem dk_cl {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) (n : ℤ) : dk n x ∈ closure half := by
  refine wp_closure ?_
  have := N57_2Fin.wc_im h0 hx
  simpa using this

theorem dk_wp (n : ℤ) (z : ℂ) : dk n (wp z) = wp (z + 2 * π * n) := by unfold dk; rw [wc_wp]

theorem dk_cont (n : ℤ) {x : Sph} (hx : x ≠ pt 0) : ContinuousAt (dk n) x :=
  wp_cont.continuousAt.comp (f := fun y => wc y + 2 * π * n) ((N59_2Fin.continuousAt_wc hx).add continuousAt_const)

/-- The projection does not see the turns. -/
theorem in_dk (u : ℂ) {x : Sph} (hx : x ≠ pt 0) (n : ℤ) : coverIn u (dk n x) = coverIn u x := by
  show diskToHalf u _ = diskToHalf u _
  congr 1
  rw [← wp_wc hx, dk_wp, N57_2Fin.cover_wp, N57_2Fin.cover_wp, mul_add, Complex.exp_add]
  have : Complex.exp (Complex.I * (2 * π * n)) = 1 := by rw [Complex.exp_eq_one_iff]; exact ⟨n, by ring⟩
  rw [this, mul_one]

/-- An open edge of a disk is on its boundary. -/
theorem edge_front {Z : BankPair} {C : Chamber} {s : Side} {x : Sph} (hC : C ∈ Z.disks) (hx : x ∈ (Z.across C s).openTrace) : x ∈ frontier C.U := by
  obtain ⟨-, -, -, f, hf, hfb⟩ := hC
  rw [← hfb s] at hx
  obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hx
  rw [(N38_1Fin.frontier_strip hf).1]
  exact ⟨_, N47_2Fin.realPt_front t, rfl⟩

namespace Ctx

variable (c : Ctx d r')
include c

theorem enc : (joined d).encloses (X d) := N66_3Fin.joined_encloses c.base
theorem weak : Weak (joined d) := weak_of c.enc.1
theorem chartCont : ContinuousOn (Fusion.chart d) (closure half) := c.good.marked.2.1.2
theorem chartMaps : MapsTo (Fusion.chart d) half (Fusion.cell d) := c.good.marked.2.1.1.2.2.1.mapsTo

/-- **The square of the inclusion.** -/
theorem ovr {q : Sph} (hq : q ∈ closure half) : coverIn d.u (inclusion d q) = Fusion.chart d (coverOut Complex.I q) :=
  c.base.emb.2.2.2.2.2.2.2.2 hq

omit c in
theorem out_cl {q : Sph} (hq : q ∈ closure half) : coverOut Complex.I q ∈ closure half := N65_2Fin.out_half hq

theorem inc_half {q : Sph} (hq : q ∈ half) : inclusion d q ∈ half := c.base.emb.2.2.2.2.2.1 hq

theorem inc_zero : inclusion d (pt 0) = pt 0 := c.base.emb.1

theorem inc_ne {q : Sph} (hq : q ∈ closure half) (h0 : q ≠ pt 0) : inclusion d q ≠ pt 0 := fun h =>
  h0 (c.base.incl_inj hq N6_6.pt_zero_mem_closure_half (h.trans c.inc_zero.symm))

/-- **The inclusion commutes with the turns.** -/
theorem inc_dk {q : Sph} (hq : q ∈ closure half) (h0 : q ≠ pt 0) (n : ℤ) : inclusion d (dk n q) = dk n (inclusion d q) := by
  rw [show inclusion d q = _ from c.good.incl hq, show inclusion d (dk n q) = _ from c.good.incl (dk_cl hq h0 n)]
  unfold N57_2Fin.Ph
  rw [ite_eq_right h0, ite_eq_right (show dk n q ≠ pt 0 from wp_ne _), dk_wp, dk, wc_wp, c.good.ph_shift]

theorem trace₀ {x : Sph} (hx : x ∈ (X d).trace) : x = pt 0 ∨ ∃ t, x = wp (lc (Fusion.r d) t) := by
  rw [c.lift₀] at hx; exact N64_8Fin.lift_pts c.good.run.whole c.good.run.gen hx

theorem trace' {x : Sph} (hx : x ∈ (Y d).trace) : x = pt 0 ∨ ∃ t, x = wp (lc r' t) := by
  rw [c.lift] at hx; exact N64_8Fin.lift_pts c.whole c.gen hx

theorem mem' (t : ℝ≥0) : wp (lc r' t) ∈ (Y d).trace := by
  rw [c.lift]; exact N67_2Fin.lift_mem c.whole c.gen t

/-- **The projection is continuous on the joined band.** -/
theorem covCont : ContinuousOn (coverDisk d.u) (joined d).closed := by
  rw [N66_3Fin.joined_fill c.base, c.lift₀]
  exact N64_8Fin.cov_fill c.good.run.whole c.good.run.gen c.good.start

theorem fCont : ContinuousOn (coverIn d.u) (joined d).closed :=
  (N59_2Fin.continuous_diskToHalf d.u c.good.pos).comp_continuousOn c.covCont

theorem rimX : (joined d).rim ⊆ (X d).trace := rim_trace (pre_of_ordered c.enc.1)

theorem closedX : (X d).trace ⊆ (joined d).closed := by
  rw [N66_3Fin.joined_fill c.base]; exact N66_3Fin.fill_sup _

theorem occ_half : (joined d).occupied ⊆ half := N66_3Fin.occ_half c.base
theorem occ_open : IsOpen (joined d).occupied := N66_3Fin.occ_open c.base

theorem occ_rim : Disjoint (joined d).occupied (joined d).rim := by
  rw [disjoint_left]
  intro x hx
  obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hx
  exact disjoint_left.1 (N57_2Fin.disk_rim c.enc.1 hC) h1

theorem int_occ : interior (joined d).closed ⊆ (joined d).occupied := fun _ hx => N66_3Fin.in_occ c.base hx

theorem ch_int : interior (changed d).closed ⊆ interior (joined d).closed :=
  interior_mono (by rw [c.base.glue.2.2.2.2.2.2.2.2.2.2.1]; exact subset_union_left)

/-- **Clause 4.** -/
theorem fInj : InjOn (coverIn d.u) (joined d).occupied := fun _ ha _ hb e =>
  c.inj ha hb (N47_2Fin.injOn_dth c.good.pos (subset_closure (N57_2Fin.cov_disc _ (c.occ_half ha)))
    (subset_closure (N57_2Fin.cov_disc _ (c.occ_half hb))) e)

/-- A point of a side is a limit of inside points. -/
theorem rim_lim {y : Sph} (hy : y ∈ (joined d).rim) : y ∈ closure (joined d).occupied := by
  rw [_root_.mem_closure_iff]
  intro O hO hyO
  obtain ⟨s, hs⟩ := N57_2Fin.of_rim hy
  obtain ⟨t, ht, h1, h2⟩ := c.weak.dense hs hO hyO
  obtain ⟨C, hC, h3⟩ := c.weak.edge s t ht h2
  have h4 : (joined d s).run t ∈ closure C.U := frontier_subset_closure (edge_front hC h3)
  obtain ⟨v, hv, hv'⟩ := _root_.mem_closure_iff.1 h4 O hO h1
  exact ⟨v, hv, mem_iUnion₂.2 ⟨C, hC, hv'⟩⟩

/-- **A turn of a point of the band is not inside the band.** -/
theorem turn_off {p : Sph} (hp : p ∈ (joined d).closed) (h0 : p ≠ pt 0) {n : ℤ} (hn : n ≠ 0) : dk n p ∉ (joined d).occupied := by
  intro h
  have h1 : p ∈ closure (joined d).occupied := hp.elim (fun h => subset_closure h) c.rim_lim
  obtain ⟨v, ⟨h2, h3⟩, h4⟩ := mem_closure_iff_nhds.1 h1 ((dk n) ⁻¹' (joined d).occupied ∩ {pt 0}ᶜ)
    (inter_mem ((dk_cont n h0) (c.occ_open.mem_nhds h)) (isOpen_compl_singleton.mem_nhds h0))
  exact dk_ne n hn h3 (c.fInj h2 h4 (in_dk d.u h3 n))

/-- **Clause 5.** -/
theorem clause5 : Disjoint (coverIn d.u '' (joined d).occupied) (coverIn d.u '' (joined d).rim) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  have hx0 : x ≠ pt 0 := half_ne (c.occ_half hx)
  have hy0 : y ≠ pt 0 := by
    rintro rfl
    rw [N64_8Fin.P_zero] at e
    exact hx0 (N64_8Fin.P_eq_u c.good.pos e.symm)
  obtain ⟨n, hn⟩ := N65_2Fin.fibre_in c.good.pos hx0 hy0 e.symm
  have h1 : x = dk n y := by unfold dk; rw [← hn, wp_wc hx0]
  by_cases h0 : n = 0
  · subst h0
    have h2 : dk 0 y = y := by unfold dk; rw [Int.cast_zero, mul_zero, add_zero, wp_wc hy0]
    rw [h2] at h1; subst h1
    exact disjoint_left.1 c.occ_rim hx hy
  · exact c.turn_off (Or.inr hy) hy0 h0 (h1 ▸ hx)

/-- **Clause 6.** -/
theorem clause6 {C : Chamber} (hC : C ∈ (joined d).disks) :
    IsComp (half \ coverIn d.u '' (joined d).rim) (coverIn d.u '' C.U) ∧
      ∀ B ∈ (joined d).disks, C ≠ B → Disjoint (coverIn d.u '' C.U) (coverIn d.u '' B.U) := by
  have hsub : ∀ {B : Chamber}, B ∈ (joined d).disks → B.U ⊆ (joined d).occupied := fun hB x hx => mem_iUnion₂.2 ⟨_, hB, hx⟩
  have hCl : closure C.U ⊆ (joined d).closed := disk_closed hC
  refine ⟨N57_2Fin.comp_of ((disk_conn hC).image _ (c.fCont.mono (subset_closure.trans hCl)))
    (N64_8Fin.P_open c.good.pos (disk_open hC) ((hsub hC).trans c.occ_half)) ?_ ?_, fun B hB hne => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨N64_8Fin.P_half c.good.pos (c.occ_half (hsub hC hx)), fun h => disjoint_left.1 c.clause5 ⟨x, hsub hC hx, rfl⟩ h⟩
  · have h1 : IsClosed (coverIn d.u '' closure C.U) := (isClosed_closure.isCompact.image_of_continuousOn (c.fCont.mono hCl)).isClosed
    refine (closure_minimal (image_mono subset_closure) h1).trans ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases h2 : x ∈ C.U
    · exact Or.inl ⟨x, h2, rfl⟩
    · exact Or.inr ⟨x, N47_2Fin.front_rim hC (by rw [(disk_open hC).frontier_eq]; exact ⟨hx, h2⟩), rfl⟩
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have := c.fInj (hsub hB hy) (hsub hC hx) e
    subst this
    exact disjoint_left.1 (c.weak.apart hC hB hne) hx hy

/-- **The clauses 2 to 6 from the first one.** -/
theorem clauses {B : Curve} (h : (B.byLabel d.u).trace ∩ (Fusion.cell d \ coverIn d.u '' (changed d).rim) =
    coverIn d.u '' (changed d).occupied ∩ (Fusion.cell d \ coverIn d.u '' (changed d).rim)) : rootedPastOf d B :=
  ⟨h, c.fInj.mono (c.ch_int.trans c.int_occ), c.fInj.mono c.int_occ, c.fInj, c.clause5, fun _ hC => c.clause6 hC⟩

end Ctx

end IGBlueprint.Lib.N64_7Fin
