import IGBlueprint.Lib.N68_1FinHed
import IGBlueprint.Lib.N68_1FinDes
import IGBlueprint.Lib.N67_2FinSep

/-!
# Node 68.1: the shore of the cell on the walk

`amb_start`, `amb_finish`, `amb_off`: the walk `d.ambient s` goes from the boundary point `e` to `0` and does not visit the target.
`shore`: between the exit and the entrance of the cell the walk is the image of the shore `s.opp` of the cell, traversed towards the entrance.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell} {a : ℝ} {P : SphereMap}

/-- The place of a point on the walk. -/
def plc (d : TargetFrame) (s : Side) (x : Sph) : ℝ := (d.ambient s).firstTime {x}

theorem sgn_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem ray_sgn (s : Side) {b : ℝ} (hb : 0 < b) : s.sign * b ∈ s.ray := by
  show 0 < s.sign * (s.sign * b); rw [← mul_assoc, sgn_sq, one_mul]; exact hb

theorem ray_abs {s : Side} {x : ℝ} (hx : x ∈ s.ray) : 0 < |x| ∧ s.sign * |x| = x := by
  have h1 : 0 < s.sign * x := hx
  cases s <;> simp only [Side.sign] at h1 ⊢
  · have h2 : x < 0 := by linarith
    rw [abs_of_neg h2]; exact ⟨by linarith, by ring⟩
  · have h2 : 0 < x := by linarith
    rw [abs_of_pos h2]; exact ⟨h2, by ring⟩

namespace Sit

variable (S : Sit d u C D₀)
include S

theorem amb_ends (s : Side) : (d.ambient s).start = d.e ∧ (d.ambient s).finish = pt 0 := by
  have hT := (N64_2Fin.turn_f S.he S.he0).comp turn_exchange
  have h1 := S.frame.ord
  have hw : (d.walks s).start = pt 0 ∧ (d.walks s).finish = pole := by
    cases s
    · exact ⟨h1.2.2.1.1, h1.2.2.1.2.1⟩
    · exact ⟨h1.2.2.2.1.1, h1.2.2.2.1.2.1⟩
  have h2 := N59_2.map_endpoints (A := d.walks s) (f := d.f ∘ exchange) hT.cont.continuousOn
  have e0 : d.f pole = d.e := by
    unfold TargetFrame.f
    split_ifs with h
    · exact h.symm
    · obtain ⟨p, hp⟩ := front_real S.he h
      show realPt d.p = _
      unfold TargetFrame.p; rw [hp]; rfl
  have e1 : d.f (pt 0) = pt 0 := by
    unfold TargetFrame.f
    split_ifs with h
    · rfl
    · obtain ⟨p, hp⟩ := front_real S.he h
      have h4 : d.p ≠ 0 := fun h3 => S.he0 (by
        unfold TargetFrame.p at h3
        rw [hp] at h3 ⊢
        rw [show p = 0 from h3]; exact N7_3Fin.realPt_zero)
      show (if (0:ℂ) = -d.p then pole else pt (d.p * 0 / (d.p + 0))) = _
      rw [ite_eq_right fun h5 => h4 (by exact_mod_cast (neg_eq_zero.1 h5.symm)), mul_zero, zero_div]
  constructor
  · refine h2.1.trans ?_
    show d.f (exchange (d.walks s).start) = _
    rw [hw.1, N59_2Fin.exchange_zero, e0]
  · refine h2.2.trans ?_
    show d.f (exchange (d.walks s).finish) = _
    rw [hw.2, N59_2Fin.exchange_pole, e1]

theorem amb_trace (s : Side) : (d.ambient s).trace = d.toParent '' (d.Z s).trace := by
  obtain ⟨σ, hσ⟩ := S.amb_seen s
  exact hσ.trace

theorem amb_half (s : Side) : (d.ambient s).trace ⊆ closure half := by
  rw [S.amb_trace, ← N64_2Fin.par_image S.he S.he0]; exact image_mono (S.zf_sub s)

/-- The walk is off the open cell. -/
theorem amb_cell (s : Side) {x : Sph} (hx : x ∈ (d.ambient s).trace) : x ∉ d.toParent '' C.U := by
  have h := S.frm
  rw [S.amb_trace] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rintro ⟨z, hz, e⟩
  have h1 := N64_2Fin.par_inj S.he S.he0 (h.cl_sub (subset_closure hz)) (S.zf_sub s hy) e
  exact h.rim_off (by cases s; exacts [Or.inl hy, Or.inr hy]) (h1 ▸ hz)

theorem plc_run (s : Side) {t : ℝ} (ht : t ∈ I) : plc d s ((d.ambient s).run t) = t := N15_1.firstTime_run (S.amb_simple s) ht

omit S in
theorem plc_mem (s : Side) (x : Sph) : plc d s x ∈ I := N4_1.firstTime_mem _ _

omit S in
theorem run_plc {s : Side} {x : Sph} (hx : x ∈ (d.ambient s).trace) : (d.ambient s).run (plc d s x) = x := first_run hx

theorem plc_cont (s : Side) : ContinuousOn (plc d s) (d.ambient s).trace := N67_2Fin.time_cont (S.amb_simple s)

/-- The image of the shore of the cell. -/
theorem shore_img (s : Side) : d.toCell D₀ '' s.opp.physicalRay = d.toParent '' (d.Z.across C s).openTrace := by
  rw [← S.red.1.1.2 s]
  have h1 : exchange '' s.opp.physicalRay = s.physicalRay := by
    have h2 : ∀ r : Side, exchange '' r.physicalRay ⊆ r.opp.physicalRay := fun r => by rintro _ ⟨x, hx, rfl⟩; exact N12_1Fin.ex_ray hx
    have h3 : s.opp.opp = s := by cases s <;> rfl
    refine Subset.antisymm (by have := h2 s.opp; rwa [h3] at this) fun x hx => ⟨exchange x, N12_1Fin.ex_ray hx, N3_2.exchange_exchange x⟩
  show (d.toParent ∘ D₀.f ∘ exchange) '' _ = d.toParent '' (D₀.f '' s.physicalRay)
  rw [← h1, image_comp, image_comp]

/-- The walk leaves the exit before the entrance. -/
theorem leave_lt (s : Side) : (d.Z s).firstTime {C.leave} < (d.Z s).firstTime {C.enter} := by
  have h := S.frm
  have hC := h.mem
  refine lt_of_le_of_ne (hC.2.2.1 s).2.2 fun e => ?_
  have h1 : C.leave = C.enter := by rw [← first_run (contact_on s hC.2.1), e, first_run (contact_on s hC.1)]
  have h2 : d.toCell D₀ pole = d.toCell D₀ (pt 0) := by rw [h.cell_pole, h.cell_zero, h1]
  exact OnePoint.coe_ne_infty (0:ℂ) (h.cell_strip.2 N17_2Chart.pole_mem N6_6.pt_zero_mem_closure_half h2).symm

/-- **The shore of the cell on the walk.** -/
theorem shore (s : Side) : ∃ cL ∈ I, ∃ cE ∈ I, cL < cE ∧ (d.ambient s).run cL = d.toCell D₀ pole ∧ (d.ambient s).run cE = d.toCell D₀ (pt 0) ∧
    d.toCell D₀ '' s.opp.physicalRay = (d.ambient s).run '' Ioo cL cE := by
  obtain ⟨σ, hσ⟩ := S.amb_seen s
  have h := S.frm
  have hC := h.mem
  have hsm := (S.frame.band.1.1.1 s).1
  have m1 := N4_1.firstTime_mem (d.Z s) {C.leave}
  have m2 := N4_1.firstTime_mem (d.Z s) {C.enter}
  have hlt := S.leave_lt s
  have hr1 := first_run (contact_on s hC.2.1)
  have hr2 := first_run (contact_on s hC.1)
  refine ⟨σ _, ?_, σ _, ?_, hσ.mono m1 m2 hlt, by rw [hσ.run _ m1, hr1, h.cell_pole], by rw [hσ.run _ m2, hr2, h.cell_zero], ?_⟩
  · exact ⟨hσ.zero ▸ hσ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ m1 m1.1, hσ.one ▸ hσ.mono.monotoneOn m1 ⟨zero_le_one, le_rfl⟩ m1.2⟩
  · exact ⟨hσ.zero ▸ hσ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ m2 m2.1, hσ.one ▸ hσ.mono.monotoneOn m2 ⟨zero_le_one, le_rfl⟩ m2.2⟩
  · rw [S.shore_img]
    have h1 : (d.Z.across C s).openTrace = (d.Z s).run '' Ioo ((d.Z s).firstTime {C.leave}) ((d.Z s).firstTime {C.enter}) :=
      N15_1.openTrace_part' hsm m1.1 hlt m2.2
    rw [h1]
    ext x; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have htI : t ∈ I := ⟨m1.1.trans ht.1.le, ht.2.le.trans m2.2⟩
      exact ⟨σ t, ⟨hσ.mono m1 htI ht.1, hσ.mono htI m2 ht.2⟩, hσ.run t htI⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc hlt.le hσ.cont.continuousOn (Ioo_subset_Icc_self ht)
      have h2 : t' ∈ Ioo ((d.Z s).firstTime {C.leave}) ((d.Z s).firstTime {C.enter}) := by
        refine ⟨lt_of_le_of_ne ht'.1 fun e => ?_, lt_of_le_of_ne ht'.2 fun e => ?_⟩
        · rw [← e] at ht; exact lt_irrefl _ ht.1
        · rw [e] at ht; exact lt_irrefl _ ht.2
      exact ⟨_, ⟨t', h2, rfl⟩, (hσ.run t' ⟨m1.1.trans ht'.1, ht'.2.trans m2.2⟩).symm⟩

theorem cell_cont : ContinuousOn (d.toCell D₀) (closure half) := S.frm.cell_strip.1.1.2

theorem cell_inj : InjOn (d.toCell D₀) (closure half) := S.frm.cell_strip.2

/-- The closed shore of the cell is on the walk. -/
theorem shore_sub (s : Side) : d.toCell D₀ '' closure s.opp.physicalRay ⊆ (d.ambient s).trace := by
  obtain ⟨cL, hL, cE, hE, hlt, -, -, e⟩ := S.shore s
  have h1 : closure s.opp.physicalRay ⊆ closure half := closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact N47_2Fin.mem_chalf.2 (by simp)) isClosed_closure
  refine ((S.cell_cont.mono h1).image_closure).trans (closure_minimal ?_ (N9_8.isClosed_trace _))
  rw [e]; rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨hL.1.trans ht.1.le, ht.2.le.trans hE.2⟩, rfl⟩

/-- **The places of the shore decrease with the distance from the entrance.** -/
theorem shore_anti (s : Side) : StrictAntiOn (fun b : ℝ => plc d s (d.toCell D₀ (realPt (s.opp.sign * b)))) (Ici 0) := by
  obtain ⟨cL, hL, cE, hE, hlt, -, h0, e⟩ := S.shore s
  set m := fun b : ℝ => plc d s (d.toCell D₀ (realPt (s.opp.sign * b))) with hm
  have hr : ∀ b : ℝ, realPt (s.opp.sign * b) ∈ closure half := fun b => N47_2Fin.mem_chalf.2 (by simp)
  have hin : ∀ b : ℝ, 0 < b → d.toCell D₀ (realPt (s.opp.sign * b)) ∈ (d.ambient s).run '' Ioo cL cE := fun b hb => by
    rw [← e]; exact ⟨_, ⟨_, ray_sgn _ hb, rfl⟩, rfl⟩
  have m0 : m 0 = cE := by
    show plc d s (d.toCell D₀ (realPt (s.opp.sign * 0))) = _
    rw [mul_zero, N7_3Fin.realPt_zero, ← h0]; exact S.plc_run s hE
  have mp : ∀ b : ℝ, 0 < b → m b < cE := fun b hb => by
    obtain ⟨t, ht, h1⟩ := hin b hb
    show plc d s (d.toCell D₀ _) < _
    rw [← h1, S.plc_run s ⟨hL.1.trans ht.1.le, ht.2.le.trans hE.2⟩]; exact ht.2
  have htr : ∀ b ∈ Ici (0:ℝ), d.toCell D₀ (realPt (s.opp.sign * b)) ∈ (d.ambient s).trace := fun b hb => by
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ b from hb) with h1 | h1
    · rw [← h1, mul_zero, N7_3Fin.realPt_zero, ← h0]; exact ⟨cE, hE, rfl⟩
    · obtain ⟨t, ht, h2⟩ := hin b h1
      exact ⟨t, ⟨hL.1.trans ht.1.le, ht.2.le.trans hE.2⟩, h2⟩
  have hc : ContinuousOn m (Ici 0) := (S.plc_cont s).comp (S.cell_cont.comp
    ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)).continuousOn fun b _ => hr b) htr
  have hi : InjOn m (Ici 0) := fun a ha b hb h1 => by
    have h2 : d.toCell D₀ (realPt (s.opp.sign * a)) = d.toCell D₀ (realPt (s.opp.sign * b)) := by
      rw [← run_plc (htr a ha), ← run_plc (htr b hb)]; exact congrArg _ h1
    have h3 := Complex.ofReal_injective (OnePoint.coe_injective (S.cell_inj (hr a) (hr b) h2))
    have h4 : s.opp.sign ≠ 0 := by cases s <;> simp [Side.opp, Side.sign]
    exact mul_left_cancel₀ h4 h3
  intro a ha b hb hab
  have hb0 : (0:ℝ) < b := lt_of_le_of_lt ha hab
  have hsub : Icc 0 b ⊆ Ici (0:ℝ) := fun x hx => hx.1
  exact ContinuousOn.strictAntiOn_of_injOn_Icc hb0.le (m0 ▸ (mp b hb0).le) (hc.mono hsub) (hi.mono hsub) ⟨ha, hab.le⟩ ⟨hb0.le, le_rfl⟩ hab

end Sit

end IGBlueprint.Lib.N68_1Fin
