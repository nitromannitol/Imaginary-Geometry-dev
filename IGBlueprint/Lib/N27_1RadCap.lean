import IGBlueprint.Lib.N27_1RadStop
import IGBlueprint.Lib.N27_1CapBound
import IGBlueprint.Lib.N27_1ExitChainAE
import IGBlueprint.Lib.N27_1RayMarginal

/-! Node 27.1 (board draft, igc-c2): **the radial-clock cap stops of the chain.**

The cap target is read in disc coordinates through the opening chosen at the frozen state `x`:
`capDist o N x w = infDist ((o x).inv w) (pt ⁻¹' N.inner.edge.trace)`. The truncation is
`capLen o N x = CapBound.capBound (o x) N`. Then `capSeq σ0 A o N` iterates `RadStop.next`.

* `clockSet_cap` (deterministic): for the frozen ray `e.absolute T` of a generated `e`, if the cap
  conditions hold at the frozen state and the cap exit of `e` happens by `T`, the clock set is
  `Ici (exitClock)`. Hence (`next_cap`) the next stop is the stop plus the cap exit clock of the
  frozen ray's own inward path. This is the hypothesis `hnext` of `ExitChainAE.ae_exit_chain_step`,
  i.e. (S3) by definition. It combines:
  - the exit is attained (`CapExit.exit_mem`);
  - the path stays off the pole before the exit (`CapTrap.before_exit`);
  - the deterministic bound (`CapBound.exitClock_le_capBound`);
  - the prefix reading of the frozen driver (`StopAgree`, `DiskCongr`).
* `frozen_absolute`: the frozen ray of a generated ray with continuous gap satisfies
  `RadStop.Frozen` at any stop.
* `capSeq_le_exitTime`, `capSeq_succ`: along the exit ray of a generated ray, every cap stop is at
  most the exit time, and on the cap events each step is the cap exit clock.
* `chainStop_capSeq`, `exitStop_capSeq`: under the ray marginal of the exit law every cap stop is a
  chain stop, hence an `exitStop`. The cap selection is a fixed measurable rule of the frozen state:
  `MeasurableSet A`, the opening inverse jointly measurable, `capLen` measurable. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RadCap

/-- The distance of the opening read of a disc point to the inner edge. -/
def capDist (o : ℝ × PlaneRay → Opening) (N : Nest) (x : ℝ × PlaneRay) (w : ℂ) : ℝ :=
  infDist ((o x).inv w) (pt ⁻¹' N.inner.edge.trace)

/-- The truncation of the cap clock. -/
def capLen (o : ℝ × PlaneRay → Opening) (N : Nest) (x : ℝ × PlaneRay) : ℝ :=
  CapBound.capBound (o x) N

theorem measurable_capDist {o : ℝ × PlaneRay → Opening} (N : Nest)
    (hinv : Measurable fun z : (ℝ × PlaneRay) × ℂ => (o z.1).inv z.2) :
    Measurable fun z : (ℝ × PlaneRay) × ℂ => capDist o N z.1 z.2 :=
  (continuous_infDist_pt _).measurable.comp hinv

theorem continuous_U {e : PlaneRay} (hg : e.generated) : Continuous e.U :=
  continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.1 u (by simp)).continuousAt (Iic_mem_nhds (by linarith))

theorem good_of_generated {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X) :
    e ∈ N24_5.Good :=
  ⟨continuous_U hg, ExitChainAE.continuous_eta hg, hX⟩

theorem absolute_absolute_of_ge {a : PlaneRay} {s t : ℝ} (hts : t ≤ s) :
    (a.absolute t).absolute s = a.absolute t := by
  show (⟨fun u => a.U (min t (min s u)), fun u => a.X (min t (min s u)),
    fun u => a.η (min t (min s u))⟩ : PlaneRay) =
      ⟨fun u => a.U (min t u), fun u => a.X (min t u), fun u => a.η (min t u)⟩
  have h : ∀ u, min t (min s u) = min t u := fun u => by rw [← min_assoc, min_eq_left hts]
  simp only [h]

/-- **The frozen ray of a generated ray is `Frozen` at any stop.** -/
theorem frozen_absolute {σ : PlaneRay → ℝ} {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X)
    (T : ℝ) : RadStop.Frozen σ (e.absolute T) := by
  refine ⟨HitMeas.absolute_mem_good (good_of_generated hg hX) T, T,
    fun s hs => absolute_absolute_of_ge hs, fun u hu => ?_⟩
  obtain ⟨-, hv, hl⟩ := MapBack.inward_good_at hg (σ (e.absolute T))
  refine DiskCongr.diskGenerated_congr (W := (e.inward (σ (e.absolute T))).W)
    (fun u' hu' => ?_) (hv.2 u (by rw [hl]; exact ENNReal.coe_lt_top))
  have : (u' : ℝ) ≤ u := NNReal.coe_le_coe.2 hu'
  exact (StopAgree.inward_W_absolute (by linarith)).symm

/-- **The cap clock set of a frozen generated ray** is the half-line from the cap exit clock. -/
theorem clockSet_cap {o : ℝ × PlaneRay → Opening} {N : Nest} {σ : PlaneRay → ℝ} {e : PlaneRay}
    (hg : e.generated) {T : ℝ} (hN : N.inner.valid)
    (hz : 0 < (o (RadStop.frz σ (e.absolute T))).z.im)
    (hzN : (o (RadStop.frz σ (e.absolute T))).z ∉ closure (points N.inner.inside))
    (h0 : (e.inward (σ (e.absolute T))).tip 0 = cis (o (RadStop.frz σ (e.absolute T))).a.w)
    (hT : σ (e.absolute T) + ((o (RadStop.frz σ (e.absolute T))).exitClock N
      (e.inward (σ (e.absolute T))) : ℝ) ≤ T) :
    RadStop.clockSet σ (capDist o N) (capLen o N) (e.absolute T) =
      Ici ((o (RadStop.frz σ (e.absolute T))).exitClock N (e.inward (σ (e.absolute T))) : ℝ) := by
  set s := σ (e.absolute T) with hs
  set O := o (RadStop.frz σ (e.absolute T)) with hO
  set r := e.inward s with hr
  set κ := O.exitClock N r with hκdef
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg s
  have hτ := CapTrap.continuous_tip hv hl
  have hgen : ∀ u, diskGenerated r.W u := fun u => hv.2 u (by rw [hl]; exact ENNReal.coe_lt_top)
  have h0P : r.tip 0 ≠ O.poleImage := h0 ▸ CapTrap.cis_w_ne_poleImage O hz
  have h00 : O.inv (r.tip 0) ∈ closure (points N.inner.inside) := by
    rw [h0, CapTrap.inv_cis_w O hz]
    exact zero_mem_closure_points hN
  have hexit : pt (O.inv (r.tip κ)) ∈ N.inner.edge.trace := CapExit.exit_mem O hz N hN hv hl hW h0 hzN
  have hbef := CapTrap.before_exit O hz N hN hv hl h0P h00
  have hbound : (κ : ℝ) ≤ CapBound.capBound O N :=
    CapBound.exitClock_le_capBound O hz N hN hv hl hW h0 hzN
  have hEc : IsClosed N.inner.edge.trace :=
    (isCompact_Icc.image (N17_2Window.continuous_run N.inner.edge)).isClosed
  have hKc : IsClosed (pt ⁻¹' N.inner.edge.trace) :=
    hEc.preimage (OnePoint.continuous_coe : Continuous pt)
  have hWeq : ∀ u : ℝ≥0, s + u ≤ T → ((e.absolute T).inward s).W u = r.W u :=
    fun u hu => StopAgree.inward_W_absolute hu
  have htip : ∀ u : ℝ≥0, s + u ≤ T → ((e.absolute T).inward s).tip u = r.tip u :=
    fun u hu => StopAgree.inward_tip_absolute hu
  have hWa : Continuous ((e.absolute T).inward s).W :=
    RadStop.continuous_inward_W (a := e.absolute T)
      ((continuous_U hg).comp (continuous_const.min continuous_id)) s
  have hga : ∀ u : ℝ≥0, (u : ℝ) ≤ T - s → diskGenerated ((e.absolute T).inward s).W u := by
    intro u hu
    refine DiskCongr.diskGenerated_congr (W := r.W) (fun u' hu' => ?_) (hgen u)
    have : (u' : ℝ) ≤ u := NNReal.coe_le_coe.2 hu'
    exact (hWeq u' (by linarith)).symm
  have hκT : (κ : ℝ) ≤ T - s := by linarith
  refine RadStop.clockSet_eq_Ici (a := e.absolute T) hWa hga hκT (fun w => infDist_nonneg)
    ?_ ?_ ?_ hbound
  · show infDist (O.inv (((e.absolute T).inward s).tip κ)) (pt ⁻¹' N.inner.edge.trace) = 0
    rw [htip κ (by linarith)]
    exact infDist_zero_of_mem hexit
  · intro u hu hzero
    have hu' : (u : ℝ) < κ := NNReal.coe_lt_coe.2 hu
    have h2 : infDist (O.inv (((e.absolute T).inward s).tip u)) (pt ⁻¹' N.inner.edge.trace) = 0 :=
      hzero
    rw [htip u (by linarith)] at h2
    have hmem : O.inv (r.tip u) ∈ pt ⁻¹' N.inner.edge.trace := by
      have h3 := (mem_closure_iff_infDist_zero ⟨O.inv (r.tip κ), hexit⟩).2 h2
      rwa [hKc.closure_eq] at h3
    have hle : κ ≤ u := csInf_le (OrderBot.bddBelow _)
      (show u ∈ {t : ℝ≥0 | pt (O.inv (r.tip t)) ∈ N.inner.edge.trace} from hmem)
    exact absurd hu (not_lt.2 hle)
  · have h1 : ContinuousOn (fun u : ℝ≥0 => infDist (O.inv (r.tip u)) (pt ⁻¹' N.inner.edge.trace))
        (Iic κ) := fun u hu =>
      ((continuous_infDist_pt _).continuousAt.comp
        ((OpeningLift.continuousAt_inv O (hbef u hu).1).comp hτ.continuousAt)).continuousWithinAt
    refine h1.congr fun u hu => ?_
    show infDist (O.inv (((e.absolute T).inward s).tip u)) (pt ⁻¹' N.inner.edge.trace) =
      infDist (O.inv (r.tip u)) (pt ⁻¹' N.inner.edge.trace)
    have hu' : (u : ℝ) ≤ κ := NNReal.coe_le_coe.2 hu
    rw [htip u (by linarith)]

/-- **The next cap stop is the stop plus the frozen ray's own cap exit clock.** -/
theorem next_cap {o : ℝ × PlaneRay → Opening} {N : Nest} {σ : PlaneRay → ℝ}
    {A : Set (ℝ × PlaneRay)} {e : PlaneRay} (hg : e.generated) {T : ℝ} (hN : N.inner.valid)
    (hA : RadStop.frz σ (e.absolute T) ∈ A)
    (hz : 0 < (o (RadStop.frz σ (e.absolute T))).z.im)
    (hzN : (o (RadStop.frz σ (e.absolute T))).z ∉ closure (points N.inner.inside))
    (h0 : (e.inward (σ (e.absolute T))).tip 0 = cis (o (RadStop.frz σ (e.absolute T))).a.w)
    (hT : σ (e.absolute T) + ((o (RadStop.frz σ (e.absolute T))).exitClock N
      (e.inward (σ (e.absolute T))) : ℝ) ≤ T) :
    RadStop.next σ A (capDist o N) (capLen o N) (e.absolute T) = σ (e.absolute T) +
      ((o (RadStop.frz σ (e.absolute T))).exitClock N
        ((e.absolute T).inward (σ (e.absolute T))) : ℝ) := by
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg (σ (e.absolute T))
  have hexit := CapExit.exit_mem _ hz N hN hv hl hW h0 hzN
  unfold RadStop.next RadStop.clock
  rw [if_pos hA, RadStop.sInf_clockSet_of_eq (clockSet_cap hg hN hz hzN h0 hT),
    StopAgree.exitClock_absolute _ N hexit hT]

/-- Stop data read from a generated ray frozen at the stop: the only stop data at which the cap
rule is ever used. -/
def Reg (x : ℝ × PlaneRay) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ e ∈ N20_0.planeCont ∧ x.2 = e.absolute x.1

/-- The cap conditions of the selection rule, as in `ExitChainAE.ae_exit_chain_step`, asked at
regular stop data only. -/
def CapRule (o : ℝ × PlaneRay → Opening) (N : Nest) (ρ : ℝ) (V : Window)
    (A : Set (ℝ × PlaneRay)) : Prop :=
  ∀ x ∈ A, Reg x → 0 < (o x).z.im ∧ (o x).z ∉ closure (points N.inner.inside) ∧
    (o x).a = x.2.lifted ρ x.1 ∧
    MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.inner.inside)) (points V)

/-- **One cap step along the exit ray of a generated ray.** -/
theorem cap_step {o : ℝ × PlaneRay → Opening} {N : Nest} {ρ : ℝ} {V : Window}
    {A : Set (ℝ × PlaneRay)} (hrule : CapRule o N ρ V A) (hN : N.inner.valid)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {σ : PlaneRay → ℝ} {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X)
    (hσ : σ (e.exitRay V) ≤ e.exitTime V) (hA : RadStop.frz σ (e.exitRay V) ∈ A) :
    RadStop.clockSet σ (capDist o N) (capLen o N) (e.exitRay V) =
        Ici ((o (RadStop.frz σ (e.exitRay V))).exitClock N (e.inward (σ (e.exitRay V))) : ℝ) ∧
      RadStop.next σ A (capDist o N) (capLen o N) (e.exitRay V) = σ (e.exitRay V) +
        ((o (RadStop.frz σ (e.exitRay V))).exitClock N
          ((e.exitRay V).inward (σ (e.exitRay V))) : ℝ) ∧
      RadStop.next σ A (capDist o N) (capLen o N) (e.exitRay V) ≤ e.exitTime V := by
  set x := RadStop.frz σ (e.exitRay V) with hx
  have hxs : x.1 = σ (e.exitRay V) := rfl
  have hx2 : x.2 = e.absolute (σ (e.exitRay V)) := by
    show (e.exitRay V).absolute (σ (e.exitRay V)) = e.absolute (σ (e.exitRay V))
    exact Galmarino.absolute_absolute_of_le hσ
  obtain ⟨hz, hzN, hoa, hmaps⟩ := hrule x hA ⟨e, hg, RadStop.good_cont (good_of_generated hg hX), hx2⟩
  have h0 : (e.inward (σ (e.exitRay V))).tip 0 = cis (o x).a.w := by
    rw [CapExit.inward_tip_zero hg (σ (e.exitRay V)) ρ, hoa, hx2, hxs,
      ExitChainStep.lifted_absolute le_rfl]
  have hmaps' : MapsTo (localCoord (e.inv (σ (e.exitRay V))) ∘ (o x).f)
      (closure (points N.inner.inside)) (points V) := by
    have h1 : x.2.inv x.1 = e.inv (σ (e.exitRay V)) := by
      rw [hx2, hxs, StopAgree.inv_absolute le_rfl]
    rw [← h1]
    exact hmaps
  have hT := ExitChainStep.cap_exit_le_exitTime_of_le hg (o x) hz N hN hV0 hb h0 hmaps' hσ
  have hnext : RadStop.next σ A (capDist o N) (capLen o N) (e.exitRay V) = σ (e.exitRay V) +
      ((o x).exitClock N ((e.exitRay V).inward (σ (e.exitRay V))) : ℝ) :=
    next_cap (T := e.exitTime V) (A := A) hg hN hA hz hzN h0 hT
  have hcs : RadStop.clockSet σ (capDist o N) (capLen o N) (e.exitRay V) =
      Ici ((o x).exitClock N (e.inward (σ (e.exitRay V))) : ℝ) :=
    clockSet_cap (T := e.exitTime V) hg hN hz hzN h0 hT
  refine ⟨hcs, hnext, ?_⟩
  rw [hnext]
  have hcl : (o x).exitClock N ((e.exitRay V).inward (σ (e.exitRay V))) =
      (o x).exitClock N (e.inward (σ (e.exitRay V))) := by
    obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg (σ (e.exitRay V))
    exact StopAgree.exitClock_absolute _ N (CapExit.exit_mem _ hz N hN hv hl hW h0 hzN) hT
  rw [hcl]
  exact hT

/-- The radial-clock cap stops. -/
def capSeq (σ0 : PlaneRay → ℝ) (A : Set (ℝ × PlaneRay)) (o : ℝ × PlaneRay → Opening) (N : Nest) :
    ℕ → PlaneRay → ℝ
  | 0 => σ0
  | n + 1 => RadStop.next (capSeq σ0 A o N n) A (capDist o N) (capLen o N)

theorem capSeq_zero (σ0 : PlaneRay → ℝ) (A : Set (ℝ × PlaneRay)) (o : ℝ × PlaneRay → Opening)
    (N : Nest) : capSeq σ0 A o N 0 = σ0 := rfl

theorem capSeq_succ (σ0 : PlaneRay → ℝ) (A : Set (ℝ × PlaneRay)) (o : ℝ × PlaneRay → Opening)
    (N : Nest) (n : ℕ) :
    capSeq σ0 A o N (n + 1) = RadStop.next (capSeq σ0 A o N n) A (capDist o N) (capLen o N) :=
  rfl

theorem capSeq_mono (σ0 : PlaneRay → ℝ) (A : Set (ℝ × PlaneRay)) (o : ℝ × PlaneRay → Opening)
    (N : Nest) (a : PlaneRay) (n : ℕ) : capSeq σ0 A o N n a ≤ capSeq σ0 A o N (n + 1) a :=
  RadStop.le_next a

/-- **Along the exit ray of a generated ray every cap stop is at most the exit time.** -/
theorem capSeq_le_exitTime {o : ℝ × PlaneRay → Opening} {N : Nest} {ρ : ℝ} {V : Window}
    {A : Set (ℝ × PlaneRay)} (hrule : CapRule o N ρ V A) (hN : N.inner.valid)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {σ0 : PlaneRay → ℝ} {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X)
    (h0 : σ0 (e.exitRay V) ≤ e.exitTime V) (n : ℕ) :
    capSeq σ0 A o N n (e.exitRay V) ≤ e.exitTime V := by
  classical
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [capSeq_succ]
    by_cases hA : RadStop.frz (capSeq σ0 A o N n) (e.exitRay V) ∈ A
    · exact (cap_step hrule hN hV0 hb hg hX ih hA).2.2
    · unfold RadStop.next RadStop.clock
      rw [if_neg hA, add_zero]
      exact ih

/-- The almost sure facts used of the exit marginal. -/
theorem ae_capSeq {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (hrep : ExitPassive.CandidateRep p m V U)
    {o : ℝ × PlaneRay → Opening} {N : Nest} {A : Set (ℝ × PlaneRay)}
    (hrule : CapRule o N p.ρ V A) (hN : N.inner.valid)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V)) {σ0 : PlaneRay → ℝ}
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) :
    ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, ∀ n : ℕ,
      capSeq σ0 A o N n a ≤ a.exitTime V ∧ RadStop.Frozen (capSeq σ0 A o N n) a ∧
      (RadStop.frz (capSeq σ0 A o N n) a ∈ A →
        (∃ κ : ℝ≥0, RadStop.clockSet (capSeq σ0 A o N n) (capDist o N) (capLen o N) a =
          Ici (κ : ℝ)) ∧
        capSeq σ0 A o N (n + 1) a = capSeq σ0 A o N n a +
          ((o (RadStop.frz (capSeq σ0 A o N n) a)).exitClock N
            (a.inward (capSeq σ0 A o N n a)) : ℝ)) := by
  filter_upwards [RayMarginal.ae_marginal_generated hp hrep, h0] with a ha ha0 n
  obtain ⟨e, hg, hX, rfl⟩ := ha
  have hTe : (e.exitRay V).exitTime V = e.exitTime V := ExitChainAE.exitTime_exitRay hg hV0 hb
  rw [hTe] at ha0 ⊢
  have hle := capSeq_le_exitTime hrule hN hV0 hb hg hX ha0 n
  refine ⟨hle, frozen_absolute hg hX (e.exitTime V), fun hA => ?_⟩
  obtain ⟨hcs, hnx, -⟩ := cap_step hrule hN hV0 hb hg hX hle hA
  exact ⟨⟨_, hcs⟩, hnx⟩

/-- **Every radial-clock cap stop is a chain stop of the exit marginal.** -/
theorem chainStop_capSeq {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (hrep : ExitPassive.CandidateRep p m V U)
    {o : ℝ × PlaneRay → Opening} {N : Nest} {A : Set (ℝ × PlaneRay)}
    (hrule : CapRule o N p.ρ V A) (hN : N.inner.valid)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    (hAm : MeasurableSet A) (hinv : Measurable fun z : (ℝ × PlaneRay) × ℂ => (o z.1).inv z.2)
    (hlen : Measurable (capLen o N)) {σ0 : PlaneRay → ℝ}
    (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) (n : ℕ) :
    RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) (capSeq σ0 A o N n) := by
  have hae := ae_capSeq hp hrep hrule hN hV0 hb h0
  induction n with
  | zero => exact hσ0
  | succ n ih =>
    rw [show capSeq σ0 A o N (n + 1) = RadStop.next (capSeq σ0 A o N n) A (capDist o N)
      (capLen o N) from rfl]
    exact RadStop.chainStop_next ih hAm (measurable_capDist N hinv) hlen
      (hae.mono fun a ha => (ha n).2.1) (hae.mono fun a ha hA => ((ha n).2.2 hA).1)

/-- **Every radial-clock cap stop is an `exitStop` of the exit law.** -/
theorem exitStop_capSeq {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (hrep : ExitPassive.CandidateRep p m V U)
    {o : ℝ × PlaneRay → Opening} {N : Nest} {A : Set (ℝ × PlaneRay)}
    (hrule : CapRule o N p.ρ V A) (hN : N.inner.valid)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    (hAm : MeasurableSet A) (hinv : Measurable fun z : (ℝ × PlaneRay) × ℂ => (o z.1).inv z.2)
    (hlen : Measurable (capLen o N)) {σ0 : PlaneRay → ℝ}
    (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) (n : ℕ) :
    exitStop V (exitJoint p m V U) (capSeq σ0 A o N n) := by
  have hae := ae_capSeq hp hrep hrule hN hV0 hb h0
  have hgood : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, a ∈ N24_5.Good :=
    (RayMarginal.ae_marginal_generated hp hrep).mono fun a ha => by
      obtain ⟨e, hg, hX, rfl⟩ := ha
      exact HitMeas.absolute_mem_good (good_of_generated hg hX) _
  refine ⟨(chainStop_capSeq hp hrep hrule hN hV0 hb hAm hinv hlen hσ0 h0 n).recordStop hgood, ?_⟩
  exact ae_of_ae_map measurable_fst.aemeasurable (hae.mono fun a ha => (ha n).1)

end RadCap

end IGBlueprint.Lib.N27_1
