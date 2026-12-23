import IGBlueprint.Lib.N69_1FinCod
import IGBlueprint.Lib.N64_5FinWek
import IGBlueprint.Lib.N77_3FinInner
import IGBlueprint.Lib.N47_2FinLawCht
import IGBlueprint.Lib.ArcTurn

/-!
# Node 69.1: the code of a gap and its cell

`Gp`: what is used of one gap with a valid cell. `Gp.code`: the cell gives a code. `Gp.same`: each code of the gap gives the chart of the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (Cod ChtRel cl_iff dil_mem dil_memH)
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free front_cases front_rim across_sub open_sub disk_ne prec_iff mem1)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_eq ext_cont)
open IGBlueprint.Lib.N57_2Fin (gi gi_mem clH_half Cht)

theorem sem_of {L R : Curve} {n : ℕ} {c : Cod} (h : ChtRel L R n c) : N13_1Fin.Sem c.sp := by
  refine ⟨N47_2FinLaw.sp_cont c, h.inj.mono subset_closure, ?_, h.hol.congr fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; rw [h.val z (subset_closure hz)]; exact ⟨_, h.up z hz, rfl⟩
  · show value (c.sp (pt z)) = _
    rw [h.val z (subset_closure hz)]; rfl

/-- **One gap with a chart**: the gap `C` of the banks, the number `n` of its base point, and the cell `d`. -/
structure Gp (u : ℂ) (Z : BankPair) (X : Curve) (C : Chamber) (n : ℕ) (d : RoundCell) : Prop where
  ord : Z.ordered X
  start : X.start = pole
  up : C.U ⊆ half
  dis : C ∈ Z.disks
  cont : ContinuousOn (coverDisk u) (closure C.U)
  inj : InjOn (coverDisk u) C.U
  off : ∀ x ∈ frontier C.U, coverDisk u x ∉ coverDisk u '' C.U
  num : n = sInf {i | pt (planeList i) ∈ C.U}
  fit : Z.fits C d.f
  nrm : ∃ z ∈ H, ‖z‖ = 1 ∧ d.f (pt z) = pt (planeList n)
  pair : PairLift (closure H) (localCoord d.f) d.turn

namespace Gp

variable {u : ℂ} {Z : BankPair} {X : Curve} {C : Chamber} {n : ℕ} {d : RoundCell} (h : Gp u Z X C n d)
include h

theorem weak : N64_5Fin.Weak Z := N64_5Fin.weak_of h.ord

theorem simple (s : Side) : (Z s).Simple := (h.ord.1 s).1

theorem img : C.U = d.f '' half := (N38_1Fin.frontier_strip h.fit.1).2.2

theorem mem {z : ℂ} (hz : z ∈ H) : d.f (pt z) ∈ C.U := h.img ▸ ⟨_, ⟨z, hz, rfl⟩, rfl⟩

theorem fin (s : Side) : (Z s).finish = pole := (h.ord.1 s).2.2.trans h.start

theorem leave_ne : C.leave ≠ pole := fun e => by
  obtain ⟨l, hl, e', he, hle, e1, -, -⟩ := edge_times (h.simple .left) h.dis
  have h1 : (Z .left).run l = (Z .left).run 1 := e1.trans (e.trans (h.fin .left).symm)
  exact absurd (h.simple .left hl mem1 h1) (hle.trans_le he.2).ne

/-- The points of a side. -/
theorem side {s : Side} {x : ℝ} (hx : x ∈ s.ray) : d.f (realPt x) ∈ (Z.across C s).openTrace := by
  rw [← h.fit.2 s]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

theorem side_tr {s : Side} {x : ℝ} (hx : 0 ≤ s.sign * x) : d.f (realPt x) ∈ (Z s).trace := by
  rcases hx.lt_or_eq with h1 | h1
  · exact across_sub h.dis (open_sub _ (h.side h1))
  · have h2 : x = 0 := by
      rcases mul_eq_zero.1 h1.symm with h3 | h3
      · cases s <;> simp [Side.sign] at h3
      · exact h3
    have h3 : d.f (realPt x) = C.leave := by rw [h2]; exact h.fit.1.1.2.1
    rw [h3]; cases s
    exacts [h.dis.2.1.1, h.dis.2.1.2]

theorem ne_pole {z : ℂ} (hz : z ∈ closure H) : d.f (pt z) ≠ pole := fun e => by
  rcases (cl_iff.1 hz).lt_or_eq with h1 | h1
  · exact N17_2Comp.pole_not_mem_half (e ▸ h.up (h.mem h1))
  · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
    have h3 : d.f (realPt z.re) = pole := by rw [h2] at e; exact e
    by_cases h0 : z.re = 0
    · rw [h0] at h3; exact h.leave_ne (h.fit.1.1.2.1.symm.trans h3)
    · obtain ⟨s, hs⟩ : ∃ s : Side, z.re ∈ s.ray := by
        rcases lt_or_gt_of_ne h0 with h4 | h4
        · exact ⟨.left, by show 0 < (-1 : ℝ) * z.re; linarith⟩
        · exact ⟨.right, by show 0 < (1 : ℝ) * z.re; linarith⟩
      refine edge_free h.simple h.ord.2.1 h.dis (h.side hs) ?_
      rw [h3, ← h.fin .left]; exact h.weak.finish_con

theorem val {z : ℂ} (hz : z ∈ closure H) : d.f (pt z) = pt (localCoord d.f z) := (N59_2Fin.pt_value (h.ne_pole hz)).symm

theorem cF : ContinuousOn (localCoord d.f) (closure H) := fun z hz => by
  have h1 : ContinuousWithinAt (fun z => d.f (pt z)) (closure H) z :=
    ContinuousWithinAt.comp (g := d.f) (f := pt) (t := closure half) (h.fit.1.1.1.2 _ (clH_half hz)) OnePoint.continuous_coe.continuousWithinAt fun w hw => clH_half hw
  have h2 : ContinuousAt value (d.f (pt z)) := by rw [h.val hz]; exact N59_2Fin.continuousAt_value
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => d.f (pt z)) h2 h1

theorem dF : DifferentiableOn ℂ (localCoord d.f) H := (N17_2Chart.conformal (fun hp => N17_2Comp.pole_not_mem_half (h.up hp)) h.fit.1).1

theorem uF {z : ℂ} (hz : z ∈ H) : localCoord d.f z ∈ H := by
  have h1 := h.up (h.mem hz)
  rw [h.val (subset_closure hz)] at h1
  exact N17_2Chart.mem_half.1 h1

theorem iF : InjOn (localCoord d.f) H := fun _z hz _w hw e => OnePoint.coe_injective (h.fit.1.2 (clH_half (subset_closure hz)) (clH_half (subset_closure hw))
  ((h.val (subset_closure hz)).trans ((congrArg pt e).trans (h.val (subset_closure hw)).symm)))

theorem rim_off {x : Sph} (hx : x ∈ C.U) (s : Side) : x ∉ (Z s).trace := fun h1 =>
  disjoint_left.1 (N57_2Fin.disk_rim h.ord h.dis) hx (N57_2Fin.rim_of h1)

theorem cl_img : closure C.U = d.f '' closure half := (N38_1Fin.frontier_strip h.fit.1).2.1

theorem diag : Lift H (localCoord d.f) d.arg ∧ ∀ z ∈ H, Tendsto (d.turn z) (𝓝[≠] z) (𝓝 (d.arg z)) :=
  N57_2Fin.turn_arg h.dF h.iF (N27_3Fin.pairLift_mono h.pair subset_closure)

/-- **A cell gives a code.** -/
theorem code : ∃ y, Crl u (Z .left) (Z .right) n y := by
  obtain ⟨z₀, hz₀, hz1, e0⟩ := h.nrm
  have hcov : ContinuousOn (coverDisk u ∘ d.f) (closure half) := h.cont.comp h.fit.1.1.1.2 fun p hp => h.cl_img ▸ ⟨p, hp, rfl⟩
  let c₁ : C(N47_2FinLaw.Cp, Sph) := ⟨fun q => d.f q.1, continuousOn_iff_continuous_domRestrict.1 h.fit.1.1.1.2⟩
  let c₂ : C(N47_2FinLaw.Ch, ℂ) := ⟨fun q => localCoord d.f q.1, continuousOn_iff_continuous_domRestrict.1 h.cF⟩
  let c₃ : C(N47_2FinLaw.Dm, ℝ) := ⟨fun q => d.turn q.1.1.1 q.1.2.1, h.pair.1.comp_continuous (f := fun q : N47_2FinLaw.Dm => ((q.1.1.1, q.1.2.1) : ℂ × ℂ)) (by fun_prop)
    fun q => ⟨q.1.1.2, q.1.2.2, fun e => q.2 (Subtype.ext e)⟩⟩
  let c₄ : C(N29_8Plane.Hs, ℝ) := ⟨fun q => d.arg q.1, continuousOn_iff_continuous_domRestrict.1 h.diag.1.1⟩
  let c : Cod := ((c₁, c₂), (c₃, c₄), Word.bare, (ContinuousMap.const _ 0, (0, 0, 0, 0)))
  let m : Maps := ⟨fun p => coverDisk u (d.f p.1), continuousOn_iff_continuous_domRestrict.1 hcov⟩
  have kf : ∀ z ∈ closure H, c.f z = localCoord d.f z := fun z hz => c.f_mk hz
  have ks : ∀ q ∈ closure half, c.sp q = d.f q := fun q hq => c.sp_mk hq
  have kt : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → c.tn z w = d.turn z w := fun z hz w hw hzw => by
    rw [Cod.tn, dite_eq_left ⟨⟨hz, hw⟩, hzw⟩]; rfl
  have ka : ∀ z ∈ H, c.ar z = d.arg z := fun z hz => N29_8Plane.ext0_eq _ hz
  have hrun : ∀ z ∈ closure H, pt (c.f z) = d.f (pt z) := fun z hz => by rw [kf z hz, h.val hz]
  refine ⟨((c, z₀), m), ⟨h.dF.congr fun z hz => kf z (subset_closure hz), fun z hz => ?_, fun q hq r hr e => ?_, fun z hz => ?_, fun z hz => ?_, ?_,
    fun i hi z hz e => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun z hz w hw hzw => ?_, fun z hz => ?_⟩, hz₀, ?_, hz1, fun p hp => ?_, fun p r hp e => ?_⟩
  · exact (ks _ (clH_half hz)).trans (hrun z hz).symm
  · rw [ks q hq, ks r hr] at e; exact h.fit.1.2 hq hr e
  · rw [kf z (subset_closure hz)]; exact h.uF hz
  · rw [hrun z (subset_closure hz)]; exact ⟨h.rim_off (h.mem hz) .left, h.rim_off (h.mem hz) .right⟩
  · exact ⟨z₀, hz₀, OnePoint.coe_injective ((hrun _ (subset_closure hz₀)).trans e0)⟩
  · have h1 : pt (planeList i) ∈ C.U := by rw [← e]; exact (hrun z (subset_closure hz)) ▸ h.mem hz
    rw [h.num] at hi; exact Nat.notMem_of_lt_sInf hi h1
  · rw [hrun _ (N47_2FinLaw.real_cl x)]; exact h.side_tr (s := .right) (by show 0 ≤ (1 : ℝ) * x; linarith)
  · rw [hrun _ (N47_2FinLaw.real_cl x)]; exact h.side_tr (s := .left) (by show 0 ≤ (-1 : ℝ) * x; linarith)
  · rw [ks _ N17_2Chart.pole_mem, h.fit.1.1.2.2]; exact h.dis.1
  · rw [ks _ N17_2Chart.pole_mem, ks _ N17_2Chart.pt_zero_mem, h.fit.1.1.2.2, h.fit.1.1.2.1]; exact ⟨h.dis.2.2.1 .left, h.dis.2.2.1 .right⟩
  · rw [kt z hz w hw hzw, kt w hw z hz hzw.symm, kf z hz, kf w hw]; exact h.pair.2 z hz w hw hzw
  · rw [ka z hz]
    have h6 : Tendsto (fun m : ℕ => z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] z) :=
      tendsto_nhdsWithin_iff.2 ⟨N47_2FinLaw.Cht.step_lim z, Eventually.of_forall fun m => (N47_2FinLaw.Cht.step_ne z m).symm⟩
    exact ((h.diag.2 z hz).comp h6).congr fun m =>
      (kt z (subset_closure hz) _ (subset_closure (N47_2FinLaw.Cht.step_mem hz m)) (N47_2FinLaw.Cht.step_ne z m)).symm
  · exact OnePoint.coe_injective ((hrun _ (subset_closure hz₀)).trans e0)
  · show coverDisk u (d.f p.1) = coverDisk u (c.sp p.1); rw [ks _ p.2]
  · have e' : coverDisk u (d.f p.1) = coverDisk u (d.f r.1) := e
    have hp' : d.f p.1 ∈ C.U := h.img ▸ ⟨_, hp, rfl⟩
    by_cases hr : r.1 ∈ half
    · exact Subtype.ext (h.fit.1.2 p.2 r.2 (h.inj hp' (h.img ▸ ⟨_, hr, rfl⟩) e'))
    · refine absurd ⟨_, hp', e'⟩ (h.off (d.f r.1) ?_)
      rw [(N38_1Fin.frontier_strip h.fit.1).1]
      exact ⟨r.1, ⟨r.2, fun h2 => hr (interior_subset h2)⟩, rfl⟩

variable {y : Cx}

/-- The image of a code is the gap. -/
theorem code_img (hy : Crl u (Z .left) (Z .right) n y) : y.1.1.sp '' half = C.U := by
  have hS : N13_1Fin.Sem y.1.1.sp := sem_of hy.rel
  have hV : IsOpen (y.1.1.sp '' half) := (N77_3Fin.Sup.sem_cht hS).1.1.2.1.1
  have hcV : IsPreconnected (y.1.1.sp '' half) := N6_4Fin.half_conn.image _ (hS.cont.mono subset_closure)
  have hoff : ∀ p ∈ half, y.1.1.sp p ∉ Z.rim := by
    rintro _ ⟨z, hz, rfl⟩ h1
    rw [hy.sp_pt hz] at h1
    exact h1.elim (hy.rel.off z hz).1 (hy.rel.off z hz).2
  have hbd : ∀ p ∈ closure half, p ∉ half → y.1.1.sp p ∈ Z.rim := fun p hp hn => by
    rcases N7_3Fin.closed_cases hp with h1 | rfl | ⟨x, rfl⟩
    · exact absurd h1 hn
    · exact Or.inl hy.rel.far.1
    · have h1 : y.1.1.sp (realPt x) = pt (y.1.1.f x) := hy.rel.val _ (N47_2FinLaw.real_cl x)
      rw [h1]
      rcases le_total 0 x with h2 | h2
      · exact Or.inr (hy.rel.rgt x h2)
      · exact Or.inl (hy.rel.lft x h2)
  have hq1 : pt (planeList n) ∈ y.1.1.sp '' half := ⟨_, ⟨_, hy.h0, rfl⟩, by rw [hy.sp_pt hy.h0, hy.e0]⟩
  have hq2 : pt (planeList n) ∈ C.U := by obtain ⟨z, hz, -, e⟩ := h.nrm; exact e ▸ h.mem hz
  have hUo := N57_2Fin.disk_open h.dis
  refine Subset.antisymm ?_ ?_
  · refine hcV.subset_of_closure_inter_subset hUo ⟨_, hq1, hq2⟩ ?_
    rintro w ⟨h1, p, hp, rfl⟩
    by_contra hn
    exact hoff p hp (front_rim h.dis (by rw [hUo.frontier_eq]; exact ⟨h1, hn⟩))
  · refine (N57_2Fin.disk_conn h.dis).2.subset_of_closure_inter_subset hV ⟨_, hq2, hq1⟩ ?_
    rintro w ⟨h1, h2⟩
    have hcl : IsClosed (y.1.1.sp '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hS.cont).isClosed
    obtain ⟨p, hp, rfl⟩ := closure_minimal (image_mono subset_closure) hcl h1
    by_cases hh : p ∈ half
    · exact ⟨p, hh, rfl⟩
    · exact absurd (hbd p hp hh) fun h3 => disjoint_left.1 (N57_2Fin.disk_rim h.ord h.dis) h2 h3

/-- The ends of a code are the ends of the gap. -/
theorem code_ends (hy : Crl u (Z .left) (Z .right) n y) : y.1.1.sp (pt 0) = C.leave ∧ y.1.1.sp pole = C.enter := by
  have hS : N13_1Fin.Sem y.1.1.sp := sem_of hy.rel
  have hU := h.code_img hy
  have h0 : y.1.1.sp (pt 0) = pt (y.1.1.f 0) := hy.rel.val 0 (by simpa using N47_2FinLaw.real_cl 0)
  have c0 : y.1.1.sp (pt 0) ∈ Z.contacts := by
    rw [h0]; have a := hy.rel.lft 0 le_rfl; have b := hy.rel.rgt 0 le_rfl
    simp only [Complex.ofReal_zero] at a b
    exact ⟨a, b⟩
  have cp : y.1.1.sp pole ∈ Z.contacts := hy.rel.far
  have key : ∀ p ∈ closure half, y.1.1.sp p ∈ Z.contacts → y.1.1.sp p = C.leave ∨ y.1.1.sp p = C.enter := fun p hp hc => by
    have h1 : y.1.1.sp p ∈ closure C.U := hU ▸ hS.cont.image_closure ⟨p, hp, rfl⟩
    have h2 : y.1.1.sp p ∉ C.U := fun h3 => disjoint_left.1 (N57_2Fin.disk_rim h.ord h.dis) h3 (Or.inl hc.1)
    rcases front_cases h.dis (by rw [(N57_2Fin.disk_open h.dis).frontier_eq]; exact ⟨h1, h2⟩) with h3 | h3 | ⟨s, h3⟩
    · exact Or.inl h3
    · exact Or.inr h3
    · exact absurd hc (edge_free h.simple h.ord.2.1 h.dis h3)
  have hne : y.1.1.sp (pt 0) ≠ y.1.1.sp pole := fun e => OnePoint.coe_ne_infty _ (hy.rel.inj N17_2Chart.pt_zero_mem N17_2Chart.pole_mem e)
  rcases key _ N17_2Chart.pt_zero_mem c0 with h1 | h1
  · exact ⟨h1, (key _ N17_2Chart.pole_mem cp).resolve_left fun h2 => hne (h1.trans h2.symm)⟩
  · have h2 := (key _ N17_2Chart.pole_mem cp).resolve_right fun h2 => hne (h1.trans h2.symm)
    have h3 := hy.rel.ord.1
    rw [h1, h2] at h3
    exact absurd (N47_2Fin.prec_eq (h.dis.2.2.1 .left) h3) (disk_ne h.dis)

/-- **A code of the gap gives the chart of the cell.** -/
theorem same (hy : Crl u (Z .left) (Z .right) n y) : EqOn d.f (y.1.1.sp ∘ dilation (rh y)) (closure half) := by
  have hS : N13_1Fin.Sem y.1.1.sp := sem_of hy.rel
  have hstrip : StripChart y.1.1.sp C.U C.leave C.enter := by
    have h1 := N77_3Fin.Sup.sem_cht hS
    rw [h.code_img hy, (h.code_ends hy).1, (h.code_ends hy).2] at h1
    exact ⟨h1, hy.rel.inj⟩
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique (fun hp => N17_2Comp.pole_not_mem_half (h.up hp)) h.fit.1 hstrip
  obtain ⟨z, hz, hz1, e1⟩ := h.nrm
  have h2 := he (clH_half (subset_closure hz))
  rw [e1, ← hy.e0, ← hy.sp_pt hy.h0] at h2
  have h3 : y.1.2 = a * z := OnePoint.coe_injective (hy.rel.inj (clH_half (subset_closure hy.h0)) (clH_half (subset_closure (dil_memH ha hz))) h2)
  have h4 : rh y = a := by unfold rh; rw [h3, norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [h4]; exact he

theorem same1 (hy : Crl u (Z .left) (Z .right) n y) : EqOn d.f y.1.1.sp (closure half) := fun p hp => by
  have h1 := h.same hy hp
  rw [hy.one] at h1
  have h2 : dilation 1 p = p := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; simp
  simpa only [Function.comp_apply, h2] using h1

theorem coord (hy : Crl u (Z .left) (Z .right) n y) {z : ℂ} (hz : z ∈ H) : localCoord d.f z = y.1.1.f (rh y * z) := by
  have h1 := h.same hy (clH_half (subset_closure hz))
  have h2 : (y.1.1.sp ∘ dilation (rh y)) (pt z) = pt (y.1.1.f (rh y * z)) := hy.sp_pt (dil_memH hy.pos hz)
  exact congrArg value (h1.trans h2)

/-- **The lift of a code is the lift of the cell up to full turns.** -/
theorem same_arg (hy : Crl u (Z .left) (Z .right) n y) : ∃ k : ℤ, ∀ z ∈ H, d.arg z = y.1.1.ar (rh y * z) + k * fullTurn := by
  have hρ := hy.pos
  have hρ' : (rh y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hP : PairLift (closure H) y.1.1.f y.1.1.tn := ⟨y.1.1.tn_cont, hy.rel.pair⟩
  have hP' := N27_3Fin.pairLift_mono (N47_2FinLaw.pair_dil (g := fun z => y.1.1.f (rh y * z)) hρ hP fun z _ => rfl) (subset_closure (s := H))
  have hP2 : PairLift H (localCoord d.f) fun z w => y.1.1.tn (rh y * z) (rh y * w) := N57_2Fin.pair_congr hP' fun z hz => (h.coord hy hz).symm
  obtain ⟨h1, h2⟩ := N57_2Fin.turn_arg h.dF h.iF hP2
  have h3 : ∀ z ∈ H, limUnder (𝓝[≠] z) (fun w => y.1.1.tn (rh y * z) (rh y * w)) = y.1.1.ar (rh y * z) := fun z hz => by
    have h4 : Tendsto (fun m : ℕ => (rh y : ℂ)⁻¹ * (rh y * z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m e => ?_⟩
      · have := (N47_2FinLaw.Cht.step_lim (rh y * z)).const_mul (rh y : ℂ)⁻¹
        rwa [inv_mul_cancel_left₀ hρ'] at this
      · have e' : (rh y : ℂ)⁻¹ * (rh y * z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) = z := e
        exact N47_2FinLaw.Cht.step_ne (rh y * z) m (by rw [inv_mul_eq_iff_eq_mul₀ hρ'] at e'; exact e'.symm)
    refine tendsto_nhds_unique ((h2 z hz).comp h4) ((hy.rel.arg _ (dil_memH hρ hz)).congr fun m => ?_)
    show _ = y.1.1.tn (rh y * z) (rh y * ((rh y : ℂ)⁻¹ * _))
    rw [mul_inv_cancel_left₀ hρ']
  have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
  obtain ⟨k, hk⟩ := IGBlueprint.Lib.ArcTurn.argOf_sub (h.diag.1.2 _ hI) (h1.2 _ hI)
  refine ⟨k, fun z hz => ?_⟩
  have h5 := N4_1Gap.lifts_sub_const (convex_halfSpace_im_gt 0).isPreconnected h.diag.1.1 h1.1 (v := deriv (localCoord d.f))
    (fun t ht => ⟨h.diag.1.2 t ht, h1.2 t ht⟩) hz hI
  rw [hk] at h5
  rw [h3 z hz] at h5
  linarith

end Gp

end IGBlueprint.Lib.N69_1Fin
