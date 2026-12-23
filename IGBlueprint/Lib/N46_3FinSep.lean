import IGBlueprint.Lib.N46_3FinMea
import IGBlueprint.Lib.N45_1FinOpen
import IGBlueprint.Lib.N45_1FinCuts
import IGBlueprint.Lib.N48_6FinMsr

/-!
# Node 46.3: the separator at an open end, and the test at a bounded end

`Mf.vop_eq`: at an open end the separator is read from points of the disk whose images run to infinity. `Mf.copy_meas`: a measurable point is in
a copy of the prefix. `Mf.tst_meas`, `Mf.tst_iff`: the test of the separator at a bounded end is a Borel condition.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib InwardLift
open IGBlueprint.Lib.N45_1Fin (drives_pre chart lg bd zero_D one_access fin_cl impression_cont ft mem_cl_D)
open IGBlueprint.Lib.N34_5Fin (chart_val chart_diff chart_inj)

variable {T : Type} [MeasurableSpace T] {d : T → InwardLift} {w : T → ℝ → ℝ} {σ : T → ℝ} {t : ℝ}

/-! ### The open end -/

instance neD : Nonempty D := ⟨⟨0, zero_D⟩⟩

/-- A dense sequence in the disk. -/
def dq' : ℕ → D := TopologicalSpace.denseSeq D

/-- The first point of the sequence whose image is large. -/
def ix (e : InwardLift) (s : ℝ) (n : ℕ) : ℕ := sInf {k | (n : ℝ) < ‖localCoord (e.f s) (dq' k)‖}

/-- The point of the circle where the chart is infinite. -/
def cv (e : InwardLift) (s : ℝ) : ℂ := limUnder atTop fun n => (dq' (ix e s n) : ℂ)

/-- The separator at an open end. -/
def vop (e : InwardLift) (u : ℝ → ℝ) (s : ℝ) : ℝ := u s - (π + (-(cis (u s) / cv e s)).arg)

theorem cv_lim {e : InwardLift} (hd : e.valid) (hc : e.clock) (ho : e.openEnd) {s v : ℝ} (hv : accesses (e.f s) pole = {cpt v}) :
    Tendsto (fun n => (dq' (ix e s n) : ℂ)) atTop (𝓝 (cis v)) := by
  have hC := chart hc s
  have hex : ∀ n : ℕ, ∃ k, (n : ℝ) < ‖localCoord (e.f s) (dq' k)‖ := fun n => by
    by_contra hn
    push Not at hn
    refine ho s ((isBounded_closedBall (x := (0:ℂ)) (r := n)).subset fun y hy => mem_closedBall_zero_iff.2 ?_)
    rw [← N45_1Fin.points_region hd] at hy
    obtain ⟨_, ⟨z, hz, rfl⟩, h3⟩ := hC.norm.1.2.2.1.surjOn (mem_image_of_mem pt hy)
    have h4 : localCoord (e.f s) z = y := congrArg value h3
    have h5 : IsClosed {z : D | ‖localCoord (e.f s) z‖ ≤ n} :=
      isClosed_le (continuousOn_iff_continuous_domRestrict.1 (chart_diff hC.norm).continuousOn).norm continuous_const
    have h6 : (⟨z, hz⟩ : D) ∈ {z : D | ‖localCoord (e.f s) z‖ ≤ n} :=
      closure_minimal (by rintro _ ⟨k, rfl⟩; exact hn k) h5 (TopologicalSpace.denseRange_denseSeq D ⟨z, hz⟩)
    rw [← h4]; exact h6
  have hbig : ∀ n : ℕ, (n : ℝ) < ‖localCoord (e.f s) (dq' (ix e s n))‖ := fun n => Nat.sInf_mem (hex n)
  refine (isCompact_closedBall (0:ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => ball_subset_closedBall (dq' (ix e s n)).2) fun ζ hζ hm => ?_
  obtain ⟨ψ, hψ, hl⟩ := hm.tendsto_subseq
  have hcl : ζ ∈ closure D := mem_cl_D.2 (mem_closedBall_zero_iff.1 hζ)
  have h1 : Tendsto (fun n => e.f s (pt (dq' (ix e s (ψ n)) : ℂ))) atTop (𝓝 (e.f s (pt ζ))) :=
    (hC.cont_pt ζ hcl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => subset_closure (dq' _).2⟩)
  have h2 : Tendsto (fun n => e.f s (pt (dq' (ix e s (ψ n)) : ℂ))) atTop (𝓝 pole) := by
    have h5 : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
      rw [SphereRiemann.cobounded_eq_coclosedCompact]; exact OnePoint.tendsto_coe_infty
    refine (h5.comp (tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun n => (hbig (ψ n)).le)
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)))).congr fun n => ?_
    exact (chart_val hC.norm (dq' _).2).2.symm
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : ‖ζ‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun h => hC.fin_D (mem_ball_zero_iff.2 h) h3)
  have h5 : pt ζ ∈ accesses (e.f s) pole := ⟨mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h4), h3⟩
  rw [hv] at h5
  exact OnePoint.coe_injective h5

/-- **The separator at an open end.** -/
theorem vop_eq {e : InwardLift} {u v : ℝ → ℝ} (hd : e.valid) (hc : e.clock) (ho : e.openEnd) {s : ℝ} (hv : accesses (e.f s) pole = {cpt (v s)})
    (h : u s - v s ∈ Ioo 0 fullTurn) : vop e u s = v s := by
  have h1 : cv e s = cis (v s) := (cv_lim hd hc ho hv).limUnder_eq
  have h2 : -(cis (u s) / cis (v s)) = Complex.exp (((u s - v s - π : ℝ) : ℂ) * Complex.I) := by
    rw [cis, cis, ← Complex.exp_sub, ← sub_eq_zero, ← neg_add', neg_eq_zero]
    rw [show ((u s - v s - π : ℝ) : ℂ) * Complex.I = ((u s : ℂ) * Complex.I - (v s : ℂ) * Complex.I) - π * Complex.I by push_cast; ring,
      Complex.exp_sub _ (π * Complex.I), Complex.exp_pi_mul_I]
    ring
  rw [ft] at h
  unfold vop
  rw [h1, h2, Complex.arg_exp_mul_I, toIocMod_eq_self (α := ℝ) Real.two_pi_pos |>.2 ⟨by linarith [h.1], by linarith [h.2]⟩]
  ring

theorem meas_first {p : T → ℕ → Prop} (h : ∀ k, MeasurableSet {x | p x k}) : Measurable fun x => sInf {k | p x k} := by
  refine measurable_to_countable' fun n => ?_
  have e : (fun x => sInf {k | p x k}) ⁻¹' {n} = ({x | p x n} ∩ ⋂ m : {m // m < n}, {x | p x m}ᶜ) ∪ ({_x | n = 0} ∩ ⋂ k, {x | p x k}ᶜ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · intro h1
      by_cases hx : ∃ k, p x k
      · have h2 : p x n := h1 ▸ Nat.sInf_mem (s := {k | p x k}) hx
        exact .inl ⟨h2, fun m hm => Nat.notMem_of_lt_sInf (s := {k | p x k}) (m := m) (m.2.trans_eq h1.symm) hm⟩
      · have h2 : {k | p x k} = ∅ := eq_empty_of_forall_notMem fun k hk => hx ⟨k, hk⟩
        rw [h2, Nat.sInf_empty] at h1
        exact .inr ⟨h1.symm, fun k hk => hx ⟨k, hk⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact le_antisymm (Nat.sInf_le h1) (not_lt.1 fun h3 => h2 ⟨_, h3⟩ (Nat.sInf_mem (s := {k | p x k}) ⟨n, h1⟩))
      · rw [show {k | p x k} = ∅ from eq_empty_of_forall_notMem h2, Nat.sInf_empty, h1]
  rw [e]
  exact ((h n).inter (.iInter fun m : {m // m < n} => (h m).compl)).union ((MeasurableSet.const _).inter (.iInter fun k => (h k).compl))

namespace Mf

variable (M : Mf d w)
include M

theorem vop_meas (hσ : Measurable σ) : Measurable fun x => vop (d x) (w x) (σ x) := by
  have h1 : ∀ n, Measurable fun x => ix (d x) (σ x) n := fun n =>
    meas_first fun k => measurableSet_lt measurable_const (M.f_meas hσ (dq' k).2).norm
  have h2 : Measurable fun x => cv (d x) (σ x) :=
    (StronglyMeasurable.limUnder fun n => (((measurable_from_top (f := fun k => (dq' k : ℂ))).comp (h1 n))).stronglyMeasurable).measurable
  exact (M.drv_meas hσ).sub (measurable_const.add (Complex.measurable_arg.comp ((M.cis_meas hσ).div h2).neg))

/-- **A measurable point is in a copy of the prefix.** -/
theorem copy_meas (hσ : Measurable σ) {c : T → ℂ} (hc : Measurable c) (i : ℤ) : MeasurableSet {x | c x ∈ (d x).prefixCopy (σ x) i} := by
  have e : {x | c x ∈ (d x).prefixCopy (σ x) i} = ⋂ n : ℕ, ⋃ q : ℚ, {x | (q : ℝ) < (d x).phys (σ x)} ∩
      {x | ‖deck i ((d x).L q) - c x‖ < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    have hLc := (M.val x).2.2.2.1
    have hdc : Continuous fun r => deck i ((d x).L r) := by unfold deck; fun_prop
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩ n
      have h1 : r ∈ closure (Iio ((d x).phys (σ x)) ∩ range ((↑) : ℚ → ℝ)) := by
        have h2 : r ∈ closure (Iio ((d x).phys (σ x))) := by rw [closure_Iio]; exact hr
        exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio) isClosed_closure h2
      have h3 : {r' | ‖deck i ((d x).L r') - c x‖ < 1 / ((n : ℝ) + 1)} ∈ 𝓝 r :=
        (isOpen_lt (hdc.sub continuous_const).norm continuous_const).mem_nhds (by
          show ‖deck i ((d x).L r) - c x‖ < _
          rw [h, sub_self, norm_zero]; positivity)
      obtain ⟨_, h4, h5, q, rfl⟩ := mem_closure_iff_nhds.1 h1 _ h3
      exact ⟨q, h5, h4⟩
    · intro h
      choose q hq hn using h
      have hlim : Tendsto (fun n => deck i ((d x).L (q n))) atTop (𝓝 (c x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hn n).le) tendsto_one_div_add_atTop_nhds_zero_nat
      have hX : Tendsto (fun n => (d x).X (q n)) atTop (𝓝 (Complex.exp (c x))) := by
        refine ((Complex.continuous_exp.tendsto _).comp hlim).congr fun n => ?_
        show Complex.exp (deck i _) = _
        rw [deck, Complex.exp_add, show (fullTurn : ℂ) * i * Complex.I = i * (2 * π * Complex.I) by rw [ft]; push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one, ((M.val x).2.2.2.2.1 _).1]
      obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ᶠ n in atTop, A ≤ q n := by
        have h1 : (pt '' closedBall 0 (‖Complex.exp (c x)‖ + 1))ᶜ ∈ 𝓝 pole :=
          (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds
            (by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty _ hz)
        obtain ⟨A, h2⟩ := eventually_atBot.1 ((M.val x).2.1 h1)
        refine ⟨A, ?_⟩
        filter_upwards [hX (closedBall_mem_nhds _ one_pos)] with n h3
        by_contra h4
        refine h2 (q n) (not_le.1 h4).le (mem_image_of_mem pt (mem_closedBall_zero_iff.2 ?_))
        have h5 := mem_closedBall_iff_norm.1 h3
        linarith [norm_le_norm_add_norm_sub' ((d x).X (q n)) (Complex.exp (c x))]
      obtain ⟨N, hN⟩ := eventually_atTop.1 hA
      obtain ⟨r, hr, ψ, hψ, hl⟩ := (isCompact_Icc (a := A) (b := (d x).phys (σ x))).tendsto_subseq (x := fun n => (q (n + N) : ℝ))
        fun n => ⟨hN _ (Nat.le_add_left _ _), (hq _).le⟩
      refine ⟨_, ⟨r, hr.2, rfl⟩, tendsto_nhds_unique ((hdc.tendsto r).comp hl) (hlim.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop))⟩
  rw [e]
  refine .iInter fun n => .iUnion fun q => (measurableSet_lt measurable_const (M.phys_meas hσ)).inter (measurableSet_lt ?_ measurable_const)
  unfold deck
  exact (((M.L _).add_const _).sub hc).norm

end Mf

end IGBlueprint.Lib.N46_3Fin
