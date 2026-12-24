import IGBlueprint.Lib.N72_7FinFstPth

/-!
# Node 72.7, `StartStep`: the driver up to the exit is read from the field

`Fx x R r`: the driver of `r` (from its start) at the rational times before the exit from the opening; at the other times the value is `(0, 0)`. So the exit is read too.
`Fx_eq`: paths with the same opened path have the same `Fx`. `Fx_inv`: `Fx` gives back the driver up to the exit. `read_ex`: ONE measurable function reads `Fx` from the local
field, for all words without marks near the start (`N72_0Fin.Loj.read_piece` with `Fx` instead of the first piece).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N24_2Fin (cut_inj prefix_match)
open IGBlueprint.Lib.N72_0Fin.Loj (op op_im Fit lc one_open graph_with loc_law cut_same reg_ae surv_disk meas_loc meas_W)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {U U' : CircleWord} {x R q b C C' : ℝ} {r r' u : Radial}

/-- The driver from its start. -/
def dr (r : Radial) : Angle := fun t => r.W t - r.W 0

theorem meas_dr : Measurable dr := measurable_pi_iff.2 fun t => (meas_W t).sub (meas_W 0)

open Classical in
/-- The driver at the rational times before the exit. -/
def Fx (x R : ℝ) (r : Radial) : ℚ≥0 → ℝ × ℝ := fun q => if dr r ∈ Esc (op U0 x R) (q : ℝ≥0) then (1, dr r q) else (0, 0)

theorem meas_Fx (x R : ℝ) : Measurable (Fx x R) :=
  measurable_pi_iff.2 fun _ => Measurable.ite (meas_dr (measurableSet_Esc _)) (measurable_const.prodMk ((measurable_pi_apply _).comp meas_dr)) measurable_const

theorem dr_reg (h : Reg (op U0 x R) r) : dr r = r.W := funext fun t => by
  show r.W t - r.W 0 = _
  rw [show r.W 0 = 0 from h.zero, sub_zero]

section
variable (hR : 0 < R) (hR1 : 8 * R < 1)
include hR hR1

theorem esc_iff (h : Reg (op U0 x R) r) (t : ℝ≥0) : dr r ∈ Esc (op U0 x R) t ↔ t < (op U0 x R).time r := by
  rw [dr_reg h]; exact h.mem_Esc (geo0 hR hR1) t

theorem Fx_eq (h : Reg (op U0 x R) r) (h' : Reg (op U0 x R) r') (hc : (op U0 x R).cut r = (op U0 x R).cut r') : Fx x R r = Fx x R r' := by
  have g := geo0 (x := x) hR hR1
  have e : (op U0 x R).time r = (op U0 x R).time r' := le_antisymm (prefix_match h h' g hc le_rfl).1 (prefix_match h' h g hc.symm le_rfl).1
  funext q
  unfold Fx
  by_cases hq : (q : ℝ≥0) < (op U0 x R).time r
  · rw [ite_eq_left ((esc_iff hR hR1 h _).2 hq), ite_eq_left ((esc_iff hR hR1 h' _).2 (e ▸ hq)), dr_reg h, dr_reg h', cut_inj h h' g hc _ hq.le]
  · rw [ite_eq_right fun h1 => hq ((esc_iff hR hR1 h _).1 h1), ite_eq_right fun h1 => hq (e ▸ (esc_iff hR hR1 h' _).1 h1)]

/-- **`Fx` gives back the driver up to the exit.** -/
theorem Fx_inv (h : Reg (op U0 x R) r) (hu : Continuous u.W) (he : Fx x R u = Fx x R r) : ∀ s ≤ (op U0 x R).time r, u.W s = u.W 0 + r.W s := by
  have h1 : ∀ q : ℚ≥0, (q : ℝ≥0) < (op U0 x R).time r → u.W q = u.W 0 + r.W q := fun q hq => by
    have h2 := congrFun he q
    unfold Fx at h2
    rw [ite_eq_left ((esc_iff hR hR1 h _).2 hq), dr_reg h] at h2
    by_cases h3 : dr u ∈ Esc (op U0 x R) (q : ℝ≥0)
    · rw [ite_eq_left h3] at h2
      have h4 : u.W q - u.W 0 = r.W q := congrArg Prod.snd h2
      linarith
    · rw [ite_eq_right h3] at h2
      exact absurd (congrArg Prod.fst h2) zero_ne_one
  have ht := (h.exit_spec (geo0 (x := x) hR hR1).z_big (geo0 (x := x) hR hR1).R_pos).1
  have hcl : IsClosed {s : ℝ≥0 | u.W s = u.W 0 + r.W s} := isClosed_eq hu (continuous_const.add h.cont)
  have h2 : Iio ((op U0 x R).time r) ⊆ {s : ℝ≥0 | u.W s = u.W 0 + r.W s} := fun s hs => by
    have h3 : s ∈ closure (Iio ((op U0 x R).time r) ∩ range ((↑) : ℚ≥0 → ℝ≥0)) := N24_2Fin.dense_nnrat.open_subset_closure_inter isOpen_Iio hs
    refine closure_minimal ?_ hcl h3
    rintro _ ⟨h4, q, rfl⟩
    exact h1 q h4
  intro s hs
  have h3 : s ∈ closure (Iio ((op U0 x R).time r)) := by
    rw [closure_Iio' (⟨0, ht⟩ : (Iio ((op U0 x R).time r)).Nonempty)]; exact hs
  exact closure_minimal h2 hcl h3

end

theorem fit_ready (hq : 0 < q) (hV : Fit U x R) : (op U x R).word.ready := by
  have hS := surv_disk hq hV.valid 0 0
  have := hS.prob
  obtain ⟨A⟩ := exists_gset (ae_gd hq hV.valid (geo_of_valid hV.valid) hS)
  obtain ⟨y, hy⟩ := A.ae.exists
  obtain ⟨B, hB⟩ := (A.good _ hy).sol
  exact ready_of_solves (geo_of_valid hV.valid) (A.good _ hy).reg hB

theorem reg0 (hV : Fit U x R) (h : Reg (op U x R) r) : Reg (op U0 x R) r := ⟨h.valid, h.life, h.cont, h.zero.trans hV.zero⟩

theorem cut0 (hV : Fit U x R) (r : Radial) : (op U x R).cut r = (op U0 x R).cut r := cut_same hV.zero r

/-- One function for two words. -/
theorem pair_ex (hq : 0 < q) (h : Fit U x R) (h' : Fit U' x R) (b C C' : ℝ) :
    ∃ f : Fld (hCap (2 * R)) → (ℚ≥0 → ℝ × ℝ), Measurable f ∧ (∀ᵐ y ∂diskK q b C U, f (lc U x R q b C y.2) = Fx x R y.1) ∧
      ∀ᵐ y ∂diskK q b C' U', f (lc U' x R q b C' y.2) = Fx x R y.1 := by
  obtain ⟨G, hGm, hG⟩ := one_open hq h.pos
  have : StandardBorelSpace (Fld (hCap (2 * R))) := LQGMetric.standardBorelSpace_distOn _
  set ψ : CircleWord → ℝ → DiskPair → Radial × Fld (hCap (2 * R)) := fun V c y => (y.1, lc V x R q b c y.2) with hψ
  have hψm : ∀ {V : CircleWord} (_ : Fit V x R) (c : ℝ), Measurable (ψ V c) := fun hV c => measurable_fst.prodMk ((meas_loc hV.valid b c).comp measurable_snd)
  set E : Set (Radial × Fld (hCap (2 * R))) := {z | Reg (op U0 x R) z.1 ∧ G z.2 = (op U0 x R).cut z.1} with hE
  have cod : ∀ {P : Measure (Radial × Fld (hCap (2 * R)))}, (∀ᵐ z ∂P, z.1 ∈ N21_3.Cset) → StdAe P := fun {P} hP =>
    ⟨RadialCode × Fld (hCap (2 * R)), inferInstance, inferInstance, fun z => (encodeRadial z.1, z.2), fun z => (decodeRadial z.1, z.2),
      (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd, (measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd,
      hP.mono fun z hz => Prod.ext (decodeRadial_encode hz) rfl⟩
  have key : ∀ {V : CircleWord} (hV : Fit V x R) (c : ℝ), IsProbabilityMeasure ((diskK q b c V).map (ψ V c)) ∧
      (∀ᵐ z ∂(diskK q b c V).map (ψ V c), z.1 ∈ N21_3.Cset) ∧ ∀ᵐ z ∂(diskK q b c V).map (ψ V c), z ∈ E := fun {V} hV c => by
    have hp : IsProbabilityMeasure (diskK q b c V) := (surv_disk hq hV.valid b c).prob
    have h0 := reg_ae hq hV b c
    have h1 := graph_with hq hV.valid b c (hG _ (fit_ready hq hV) hV.clear hV.off)
    have hs := N24_2Fin.stdAe_pair (h0.mono fun y hy => hy.1)
    have hc : ∀ᵐ z ∂(diskK q b c V).map (ψ V c), z.1 ∈ N21_3.Cset :=
      (ae_map_iff (hψm hV c).aemeasurable (N21_3.measurableSet_Cset.preimage measurable_fst)).2 (h0.mono fun y hy => hy.1)
    refine ⟨(Measure.isProbabilityMeasure_map_iff (hψm hV c).aemeasurable).2 hp, hc, ?_⟩
    refine ae_map_of_ae' (hψm hV c) hs (cod hc) ?_
    filter_upwards [h0, h1] with y h2 h3
    exact ⟨reg0 hV h2.2, h3.trans (cut0 hV _)⟩
  obtain ⟨p1, c1, e1⟩ := key h C
  obtain ⟨p2, c2, e2⟩ := key h' C'
  set P := (diskK q b C U).map (ψ U C) + (diskK q b C' U').map (ψ U' C') with hP
  obtain ⟨f, hf, hfe⟩ := N26_1Fin.inj_factor (P := P) (cod (ae_add_measure_iff.2 ⟨c1, c2⟩)) (F := Prod.snd) measurable_snd.aemeasurable
    (G := fun z => Fx x R z.1) ((meas_Fx _ _).comp measurable_fst).aemeasurable (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (E := E) (ae_add_measure_iff.2 ⟨e1, e2⟩) (by
      rintro z ⟨h1, h2⟩ y ⟨h3, h4⟩ hzy
      exact Fx_eq h.pos h.small h1 h3 (by rw [← h2, ← h4, hzy]))
  obtain ⟨f1, f2⟩ := ae_add_measure_iff.1 hfe
  exact ⟨f, hf, (ae_of_ae_map (hψm h C).aemeasurable f1).mono fun y hy => hy.symm, (ae_of_ae_map (hψm h' C').aemeasurable f2).mono fun y hy => hy.symm⟩

/-- **One function reads the driver up to the exit, for all words without marks near the start.** -/
theorem read_ex {V : CircleWord} (hV : Fit V x R) (hq : 0 < q) (b C₀ : ℝ) :
    ∃ g : Fld (hCap (2 * R)) → (ℚ≥0 → ℝ × ℝ), Measurable g ∧ ∀ (U : CircleWord) (C : ℝ), Fit U x R →
      ∀ᵐ y ∂diskK q b C U, g (lc U x R q b C y.2) = Fx x R y.1 := by
  obtain ⟨g, hg, h1, -⟩ := pair_ex hq hV hV b C₀ C₀
  refine ⟨g, hg, fun U C hU => ?_⟩
  obtain ⟨f, hf, h2, h3⟩ := pair_ex hq hU hV b C C₀
  have hlV : Measurable fun y : DiskPair => lc V x R q b C₀ y.2 := (meas_loc hV.valid b C₀).comp measurable_snd
  have hlU : Measurable fun y : DiskPair => lc U x R q b C y.2 := (meas_loc hU.valid b C).comp measurable_snd
  have h4 : ∀ᵐ l ∂(diskK q b C₀ V).map (fun y => lc V x R q b C₀ y.2), f l = g l :=
    (ae_map_iff hlV.aemeasurable (measurableSet_eq_fun hf hg)).2 (by filter_upwards [h1, h3] with y a b; exact b.trans a.symm)
  filter_upwards [h2, ae_of_ae_map hlU.aemeasurable ((loc_law hq hU hV b C C₀).ae_le h4)] with y a c
  exact c.symm.trans a

end IGBlueprint.Lib.N72_7Fin.Fst
