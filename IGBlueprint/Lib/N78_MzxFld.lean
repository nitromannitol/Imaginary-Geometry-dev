import IGBlueprint.Lib.N78_MzxGap
import IGBlueprint.Lib.N78_MzxCod
import IGBlueprint.Lib.N78_MzrTxt
import IGBlueprint.Lib.N78_MsmFolTop
import IGBlueprint.Lib.N78_MsmGlu
import IGBlueprint.Lib.N78_MsmClk
import IGBlueprint.Lib.N78_MvsLow
import IGBlueprint.Lib.N79_1FedMrgCon
import IGBlueprint.Lib.N79_1FedRchAsm
import IGBlueprint.Lib.N63_2FinRul

/-!
# Node 78.1, `FactF`: the facts of one field

`Fld`: what is used of one field. `clock_on`: where the held line is on the boundary line, it runs along it with an increasing clock. `on_of_co`: from a common arc on, it stays there.
`runs_of_clock`, `runs_on`: the two forms of `RunsOn`. `rule_env`, `rule_con`: the local rule at a contact, with the ray or with the line as receiver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Fine Fol Co neg)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass path_of Env ride_twin)
open IGBlueprint.Lib.N78_Msm (Go Con rayPa)
open IGBlueprint.Lib.N78_Mld (ry lv)
open IGBlueprint.Lib.N78_Mzr (RunsOn Comes)

attribute [-instance] IGBlueprint.curveTopology

/-- **A line which runs along `X` with an increasing clock from `T` on.** -/
theorem runs_of_clock {X L : Curve} {T : ℝ} (hT : T ∈ Ico (0:ℝ) 1) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Ico T 1)) (hm : StrictMonoOn ψ (Ico T 1)) (hψ : ∀ r ∈ Ico T 1, ψ r ∈ Ioo (0:ℝ) 1 ∧ L.run r = X.run (ψ r)) : RunsOn X L T := by
  have m0 : T ∈ Ico T 1 := ⟨le_rfl, hT.2⟩
  -- the limit time
  have hbd : BddAbove (ψ '' Ico T 1) := ⟨1, by rintro _ ⟨r, hr, rfl⟩; exact (hψ r hr).1.2.le⟩
  set t' := sSup (ψ '' Ico T 1) with ht'
  have hle : ∀ r ∈ Ico T 1, ψ r ≤ t' := fun r hr => le_csSup hbd ⟨r, hr, rfl⟩
  have ht1 : t' ≤ 1 := csSup_le ⟨_, T, m0, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact (hψ r hr).1.2.le)
  have hTt : ψ T < t' := by
    have h1 : (T + 1) / 2 ∈ Ico T 1 := ⟨by linarith [hT.2], by linarith [hT.2]⟩
    exact (hm m0 h1 (by linarith [hT.2])).trans_le (hle _ h1)
  have hlim : Tendsto ψ (𝓝[<] 1) (𝓝 t') := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (s := ψ '' Ico T 1) ⟨ψ T, T, m0, rfl⟩ ha
      filter_upwards [Ico_mem_nhdsLT hr.2] with s hs
      exact h2.trans_le (hm.monotoneOn hr ⟨hr.1.trans hs.1, hs.2⟩ hs.1)
    · filter_upwards [Ico_mem_nhdsLT hT.2] with s hs
      exact (hle s hs).trans_lt ha
  have hend : L.run 1 = X.run t' := by
    have h1 : Tendsto L.run (𝓝[<] 1) (𝓝 (L.run 1)) := (N17_2Window.continuous_run L).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r => X.run (ψ r)) (𝓝[<] 1) (𝓝 (X.run t')) := (N17_2Window.continuous_run X).continuousAt.tendsto.comp hlim
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [Ico_mem_nhdsLT hT.2] with r hr using (hψ r hr).2
  refine ⟨ψ T, t', (hψ T m0).1.1, hTt, ht1, ?_⟩
  -- the clock on the closed interval
  let g : ℝ → ℝ := fun r => if r < 1 then ψ r else t'
  have g1 : ∀ r ∈ Icc T 1, L.run r = X.run (g r) := fun r hr => by
    by_cases h : r < 1
    · show _ = X.run (if r < 1 then ψ r else t'); rw [ite_eq_left h]; exact (hψ r ⟨hr.1, h⟩).2
    · show _ = X.run (if r < 1 then ψ r else t'); rw [ite_eq_right h, ← hend, le_antisymm hr.2 (not_lt.1 h)]
  have g2 : MonotoneOn g (Icc T 1) := fun r hr s hs hrs => by
    show (if r < 1 then ψ r else t') ≤ if s < 1 then ψ s else t'
    by_cases h : s < 1
    · rw [ite_eq_left h, ite_eq_left (hrs.trans_lt h)]; exact hm.monotoneOn ⟨hr.1, hrs.trans_lt h⟩ ⟨hs.1, h⟩ hrs
    · rw [ite_eq_right h]
      by_cases h' : r < 1
      · rw [ite_eq_left h']; exact hle r ⟨hr.1, h'⟩
      · rw [ite_eq_right h']
  have g3 : SurjOn g (Icc T 1) (Icc (ψ T) t') := fun v hv => by
    rcases hv.2.eq_or_lt with h | h
    · exact ⟨1, ⟨hT.2.le, le_rfl⟩, by show (if (1:ℝ) < 1 then ψ 1 else t') = v; rw [ite_eq_right (lt_irrefl _), h]⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (s := ψ '' Ico T 1) ⟨ψ T, T, m0, rfl⟩ h
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hr.1 (hc.mono fun s hs => ⟨hs.1, hs.2.trans_lt hr.2⟩) ⟨hv.1, h2.le⟩
      exact ⟨s, ⟨hs.1, hs.2.trans hr.2.le⟩, by show (if s < 1 then ψ s else t') = _; rw [ite_eq_left (hs.2.trans_lt hr.2)]⟩
  have g0 : g T = ψ T := ite_eq_left hT.2
  have d1 : 0 < 1 - T := by linarith [hT.2]
  have d2 : 0 < t' - ψ T := by linarith
  have k1 : ∀ u ∈ Icc (0:ℝ) 1, T + (1 - T) * u ∈ Icc T 1 := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have k2 : ∀ u ∈ Icc (0:ℝ) 1, g (T + (1 - T) * u) ∈ Icc (ψ T) t' := fun u hu => by
    refine ⟨g0 ▸ g2 ⟨le_rfl, hT.2.le⟩ (k1 u hu) (k1 u hu).1, ?_⟩
    have := g2 (k1 u hu) ⟨hT.2.le, le_rfl⟩ (k1 u hu).2
    rwa [show g 1 = t' from ite_eq_right (lt_irrefl _)] at this
  show Curve.ofFun _ = Curve.ofFun _
  refine N62_7Fin.ofFun_reparam (φ := fun u => (g (T + (1 - T) * u) - ψ T) / (t' - ψ T)) ?_ ⟨fun u hu v hv huv => ?_, fun u hu => ?_, fun v hv => ?_⟩ fun u hu => ?_
  · exact ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  · exact div_le_div_of_nonneg_right (sub_le_sub_right (g2 (k1 u hu) (k1 v hv) (by nlinarith)) _) d2.le
  · exact ⟨div_nonneg (by linarith [(k2 u hu).1]) d2.le, (div_le_one d2).2 (by linarith [(k2 u hu).2])⟩
  · obtain ⟨r, hr, e⟩ := g3 (show ψ T + (t' - ψ T) * v ∈ Icc (ψ T) t' from ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩)
    refine ⟨(r - T) / (1 - T), ⟨div_nonneg (by linarith [hr.1]) d1.le, (div_le_one d1).2 (by linarith [hr.2])⟩, ?_⟩
    show (g (T + (1 - T) * ((r - T) / (1 - T))) - ψ T) / (t' - ψ T) = v
    rw [mul_div_cancel₀ _ d1.ne', add_sub_cancel, e, add_sub_cancel_left, mul_div_cancel_left₀ _ d2.ne']
  · show X.run (ψ T + (t' - ψ T) * ((g (T + (1 - T) * u) - ψ T) / (t' - ψ T))) = _
    rw [mul_div_cancel₀ _ d2.ne', add_sub_cancel, ← g1 _ (k1 u hu)]

/-- What is used of the field `h`: the boundary line `X`, the ray from `z` and a dense list of rays. -/
structure Fld (q : ℝ) (w : Word) (z : ℂ) (d : ℕ → ℂ) (h : HField) (S : ℝ → ℝ → ℝ) : Prop where
  flow : flowing q
  go : Go q w z d h
  con : Con q (N7_1H.stepsOf q w) z d h
  env : Env q (N7_1H.stepsOf q w) z d h
  turns : Turns q h (graphPath q w h) 0 S
  good : N5_3Fin.Good (graphPath q w h)
  off : pt z ∉ (graphPath q w h).trace

variable {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField} {S : ℝ → ℝ → ℝ} {L : Curve} {κ : ℝ → ℝ} {r s t u : ℝ}

/-- The gaps of the rule are not negative. -/
theorem gap_nonneg {k : ℝ} (hχ : 0 < chi k) (e : Side) (j : ℤ) (h : -π * chi k < e.sign * (j * period k)) : 0 ≤ e.sign * (j * period k) := by
  have h0 := mul_pos Real.pi_pos hχ
  have hp : period k = 2 * (π * chi k) := by unfold period; ring
  rw [hp] at h ⊢
  cases e <;> simp only [Side.sign] at h ⊢
  · have h1 : (j : ℝ) < 1 := by nlinarith
    have h2 : j ≤ 0 := by have : j < 1 := by exact_mod_cast h1
                          omega
    have h3 : (j : ℝ) ≤ 0 := by exact_mod_cast h2
    nlinarith
  · have h1 : (-1 : ℝ) < j := by nlinarith
    have h2 : 0 ≤ j := by have : -1 < j := by exact_mod_cast h1
                          omega
    have h3 : (0 : ℝ) ≤ j := by exact_mod_cast h2
    nlinarith

/-- The point of the curve `L`. -/
def vl (L : Curve) (r : ℝ) : ℂ := value (L.run r)

theorem Fld.path (F : Fld q w z d h S) : IsPath (rayPa q (N7_1H.stepsOf q w) z h) :=
  N28_2Fin.Fine.isPath (p := .flow q 0 0) (θ := 0) (j := 0) (F.con.fine z (.inl rfl))

theorem Fld.pathX (F : Fld q w z d h S) : IsPath (linePass (graphPath q w h) S) :=
  path_of (F.turns.cont.mono Ioo_subset_Ico_self) (N27_5.liftedSecants_mono Ioo_subset_Ico_self F.turns.secants)

theorem Fld.ry_eq (F : Fld q w z d h S) {v : ℝ} (hv : v ∈ (rayPa q (N7_1H.stepsOf q w) z h).I) : v ∈ lv q w z h ∧
    (rayPa q (N7_1H.stepsOf q w) z h).pos v = ry q w z h v :=
  ⟨hv, N28_2Fin.Fine.pos_eq (p := .flow q 0 0) (θ := 0) (j := 0) (F.con.fine z (.inl rfl)) hv⟩

section
variable (F : Fld q w z d h S) (E : Held (rayPa q (N7_1H.stepsOf q w) z h) L κ)
include F E

theorem in_half (hr : r ∈ Ioo (0:ℝ) 1) : 0 < (vl L r).im ∧ L.run r = pt (vl L r) := by
  have h1 := E.run r hr
  have h2 : vl L r = _ := E.val hr
  rw [h2]; exact ⟨E.up _ h1.1, h1.2⟩

/-- Near a time the curve runs along the ray. -/
theorem co_ray (hr : r ∈ Ioo (0:ℝ) 1) : Co (vl L) (rayPa q (N7_1H.stepsOf q w) z h).pos r (κ r) ∧ Co (vl L) (ry q w z h) r (κ r) := by
  have hs : Icc r ((r + 1) / 2) ⊆ Ioo 0 1 := fun x hx => ⟨hr.1.trans_le hx.1, by linarith [hx.2, hr.2]⟩
  have h1 : ∀ x ∈ Icc r ((r + 1) / 2), (rayPa q (N7_1H.stepsOf q w) z h).pos (κ x) = vl L x := fun x hx => (E.val (hs hx)).symm
  refine ⟨⟨_, show r < (r + 1) / 2 by linarith [hr.2], κ, rfl, E.cont.mono hs, E.mono.mono hs, h1⟩,
    ⟨_, show r < (r + 1) / 2 by linarith [hr.2], κ, rfl, E.cont.mono hs, E.mono.mono hs, fun x hx => ?_⟩⟩
  rw [← (F.ry_eq (E.run x (hs hx)).1).2]; exact h1 x hx

/-- The curve is locally simple. -/
theorem loc_arc (hr : r ∈ Ioo (0:ℝ) 1) : N28_2Fin.LocArc (vl L) r := by
  obtain ⟨d', hd, -, dc, di, -⟩ := E.path.arc _ (E.run r hr).1
  have h1 := (E.cont.continuousAt (Ioo_mem_nhds hr.1 hr.2)).eventually (Icc_mem_nhds (show κ r - d' < κ r by linarith) (show κ r < κ r + d' by linarith))
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h1 (Ioo_mem_nhds hr.1 hr.2))
  rw [Real.closedBall_eq_Icc] at h2
  refine ⟨ε, hε, ?_, fun x hx y hy e => ?_⟩
  · refine (dc.comp (E.cont.mono fun x hx => (h2 hx).2) fun x hx => (h2 hx).1).congr fun x hx => E.val (h2 hx).2
  · have e' : (rayPa q (N7_1H.stepsOf q w) z h).pos (κ x) = (rayPa q (N7_1H.stepsOf q w) z h).pos (κ y) := by
      rw [← E.val (h2 hx).2, ← E.val (h2 hy).2]; exact e
    exact E.mono.injOn (h2 hx).2 (h2 hy).2 (di (h2 hx).1 (h2 hy).1 e')

/-- **The clock along the boundary line.** -/
theorem clock_on {A : Set ℝ} (hA : A.OrdConnected) (hA1 : A ⊆ Ioo 0 1) (hT : ∀ r ∈ A, L.run r ∈ (graphPath q w h).trace) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ A ∧ StrictMonoOn ψ A ∧ ∀ r ∈ A, ψ r ∈ Ioo (0:ℝ) 1 ∧ (graphPath q w h).run (ψ r) = L.run r := by
  have hp : ∀ r ∈ A, L.run r = pt (vl L r) := fun r hr => (in_half F E (hA1 hr)).2
  have hh : ∀ r ∈ A, pt (vl L r) ∈ half := fun r hr => ⟨_, (in_half F E (hA1 hr)).1, rfl⟩
  obtain ⟨ψ, p1, p2, p3, -⟩ := N78_Mld.run_time (X := graphPath q w h) (p := vl L) F.go.simple hA (fun r hr => loc_arc F E (hA1 hr))
    (fun r hr => hp r hr ▸ hT r hr)
    (fun r hr h1 => by
      obtain ⟨y, hy⟩ := F.go.start
      obtain ⟨v, hv, h2⟩ := hh r hr
      rw [h1, hy] at h2
      have h3 : 0 < v.im := hv
      rw [OnePoint.coe_injective h2, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3)
    (fun r hr h1 => OnePoint.coe_ne_infty _ (h1.trans F.go.last))
    (fun r hr τ hτ h1 => by
      obtain ⟨j, τ', h2⟩ := F.go.ride τ hτ (h1 ▸ hh r hr)
      exact ⟨_, τ', h2.germ, fun h3 => F.go.norev j _ (F.ry_eq (E.run r (hA1 hr)).1).1 τ' h2.mem ((co_ray F E (hA1 hr)).2.symm.trans h3)⟩)
  exact ⟨ψ, p1, p2, fun r hr => ⟨(p3 r hr).1, (p3 r hr).2.trans (hp r hr).symm⟩⟩

/-- **From a common arc on the curve stays on the boundary line.** -/
theorem on_of_co (hr : r ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) (hco : Co (vl L) (vl (graphPath q w h)) r u) :
    ∀ x ∈ Ico r 1, L.run x ∈ (graphPath q w h).trace := fun x hx => by
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hr.1.trans_le hx.1, hx.2⟩
  have h1 := F.go.stays (F.ry_eq (E.run r hr).1).1 hu ((co_ray F E hr).2.symm.trans hco) (F.ry_eq (E.run x hx').1).1 (E.mono.monotoneOn hr hx' hx.1)
  rw [← (F.ry_eq (E.run x hx').1).2, ← (E.run x hx').2] at h1
  exact h1

/-- A clock gives a common arc. -/
theorem co_of_clock {ψ : ℝ → ℝ} {r' : ℝ} (hrr : r < r') (h1 : ContinuousOn ψ (Ico r r')) (h2 : StrictMonoOn ψ (Ico r r'))
    (h3 : ∀ x ∈ Ico r r', (graphPath q w h).run (ψ x) = L.run x) : Co (vl L) (vl (graphPath q w h)) r (ψ r) := by
  have hs : Icc r ((r + r') / 2) ⊆ Ico r r' := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  exact ⟨_, show r < (r + r') / 2 by linarith, ψ, rfl, h1.mono hs, h2.mono hs, fun x hx => congrArg value (h3 x (hs hx))⟩

/-- **The rest of the curve on the boundary line**: `RunsOn` is a clock from the first contact on. -/
theorem clock_runs (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : (graphPath q w h).run t = L.run s)
    (hon : ∀ x ∈ Ico s 1, L.run x ∈ (graphPath q w h).trace) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Ico s 1) ∧ StrictMonoOn ψ (Ico s 1) ∧ (∀ r ∈ Ico s 1, ψ r ∈ Ioo (0:ℝ) 1 ∧ (graphPath q w h).run (ψ r) = L.run r) ∧ ψ s = t := by
  obtain ⟨ψ, p1, p2, p3⟩ := clock_on F E ordConnected_Ico (fun x hx => ⟨hs.1.trans_le hx.1, hx.2⟩) hon
  have h1 := p3 s ⟨le_rfl, hs.2⟩
  exact ⟨ψ, p1, p2, p3, F.go.simple (Ioo_subset_Icc_self h1.1) (Ioo_subset_Icc_self ht) (h1.2.trans hst.symm)⟩

theorem runs_on (hs : s ∈ Ioo (0:ℝ) 1) (hR : RunsOn (graphPath q w h) L s) : ∀ x ∈ Ico s 1, L.run x ∈ (graphPath q w h).trace := by
  obtain ⟨t₁, t', h0, h1, h2, h3⟩ := hR
  intro x hx
  have h4 : L.run x ∈ (L.part s 1).trace := by rw [N15_1.trace_part L hs.1.le hs.2.le le_rfl]; exact ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩
  rw [h3, N15_1.trace_part _ h0.le h1.le h2] at h4
  obtain ⟨y, hy, e⟩ := h4
  exact ⟨y, ⟨h0.le.trans hy.1, hy.2.trans h2⟩, e⟩

theorem runs_iff (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : (graphPath q w h).run t = L.run s) :
    RunsOn (graphPath q w h) L s ↔ Co (vl L) (vl (graphPath q w h)) s t := by
  constructor
  · intro hR
    obtain ⟨ψ, p1, p2, p3, p4⟩ := clock_runs F E hs ht hst (runs_on F E hs hR)
    exact p4 ▸ co_of_clock F E hs.2 p1 p2 fun x hx => (p3 x hx).2
  · intro hco
    obtain ⟨ψ, p1, p2, p3, p4⟩ := clock_runs F E hs ht hst (on_of_co F E hs ht hco)
    exact runs_of_clock ⟨hs.1.le, hs.2⟩ p1 p2 fun x hx => ⟨(p3 x hx).1, (p3 x hx).2.symm⟩

end

/-- The line is, near an inner time, a ray of the list. -/
theorem line_twin (F : Fld q w z d h S) (ht : t ∈ Ioo (0:ℝ) 1) (hX : (graphPath q w h).run t ∈ half) :
    ∃ j τ, Twin (linePass (graphPath q w h) S) (rayPa q (N7_1H.stepsOf q w) (d j) h) t τ := by
  have hχ : 0 < chi q := N43_1Fin.chi_pos F.flow
  have hXH : 0 < (value ((graphPath q w h).run t)).im := by
    obtain ⟨u, hu, hu'⟩ := hX
    rw [← hu']; exact hu
  obtain ⟨j, ρ, ε, hε, σ, hσ, hFol, hσL⟩ := F.go.ride t ht hX
  have hFj := F.con.fine (d j) (.inr ⟨j, rfl⟩)
  have pc : IsPath (rayPa q (N7_1H.stepsOf q w) (d j) h) := N28_2Fin.Fine.isPath (p := .flow q 0 0) (θ := 0) (j := 0) hFj
  set δ := min ε (min (t / 2) ((1 - t) / 2)) with hδ
  have δ0 : 0 < δ := lt_min hε (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have δ1 : δ ≤ ε := min_le_left _ _
  have δ2 : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have i2 : Icc (t - δ) (t + δ) ⊆ Icc (t - ε) (t + ε) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨j, σ t, ride_twin (u := t - δ) (t := t + δ) hχ F.pathX pc ?_ ⟨by linarith, by linarith⟩
    (fun s hs => ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩)
    ⟨hFol.cont.mono i2, hFol.mono.mono i2, fun s hs => ?_⟩ (fun s hs => (hσL s (i2 hs)).1) hXH (F.turns.banked t ht hXH)
    (F.con.seat (d j) (.inr ⟨j, rfl⟩) _ (hσL t (i2 ⟨by linarith, by linarith⟩)).1)⟩
  · show (0:ℝ) = -0 * (Seed.flow q 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow q 0 0).r
    push_cast; ring
  · have e1 : (rayPa q (N7_1H.stepsOf q w) (d j) h).pos (σ s) = _ := hFj.pos_eq (hσL s (i2 hs)).1
    rw [e1]; exact hFol.pos s (i2 hs)

/-- A path is its own twin. -/
theorem self_twin {a : Passage} (pa : IsPath a) {v : ℝ} (hv : v ∈ a.I) : Twin a a v v := by
  obtain ⟨δ', h1, h2, -⟩ := pa.arc v hv
  have h3 : N28_2Fin.Push a a v v := ⟨rfl, δ', h1, id, rfl, h2, h2, continuousOn_id, strictMonoOn_id, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  exact ⟨h3, h3, pa, pa, hv, hv⟩

/-- **The rule with the ray as receiver.** -/
theorem rule_env (F : Fld q w z d h S) {v : ℝ} (hv : v ∈ (rayPa q (N7_1H.stepsOf q w) z h).I) (ht : t ∈ Ioo (0:ℝ) 1) (hX : (graphPath q w h).run t ∈ half)
    (hp : (rayPa q (N7_1H.stepsOf q w) z h).pos v = vl (graphPath q w h) t)
    (hn : ¬ (rayPa q (N7_1H.stepsOf q w) z h).sameIn (linePass (graphPath q w h) S) v t) :
    (rayPa q (N7_1H.stepsOf q w) z h).rule (linePass (graphPath q w h) S) q v t := by
  obtain ⟨j, τ, T⟩ := line_twin F ht hX
  have T1 := self_twin F.path hv
  obtain ⟨A, C, s', t', T3, T4, hr⟩ := F.env.rule j v hv τ T.hb (hp.trans T.pos.symm) fun h1 => hn (N28_2Fin.sameIn_tr T1 T.symm h1)
  exact N28_2Fin.rule_tr T1 T.symm (N28_2Fin.rule_tr T3.symm T4.symm hr)

/-- **The rule with the line as receiver.** -/
theorem rule_con (F : Fld q w z d h S) {v : ℝ} (hv : v ∈ (rayPa q (N7_1H.stepsOf q w) z h).I) (ht : t ∈ Ioo (0:ℝ) 1) (hX : (graphPath q w h).run t ∈ half)
    (hp : (rayPa q (N7_1H.stepsOf q w) z h).pos v = vl (graphPath q w h) t)
    (hn : ¬ (linePass (graphPath q w h) S).sameIn (rayPa q (N7_1H.stepsOf q w) z h) t v) :
    (linePass (graphPath q w h) S).rule (rayPa q (N7_1H.stepsOf q w) z h) q t v := by
  obtain ⟨j, τ, T⟩ := line_twin F ht hX
  have T1 := self_twin F.path hv
  obtain ⟨A, C, s', t', T3, T4, hr⟩ := F.con.rule j τ T.hb v hv (T.pos.trans hp.symm) fun h1 => hn (N28_2Fin.sameIn_tr T.symm T1 h1)
  exact N28_2Fin.rule_tr T.symm T1 (N28_2Fin.rule_tr T3.symm T4.symm hr)

end IGBlueprint.Lib.N78_Mzx
