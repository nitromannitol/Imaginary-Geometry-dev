import IGBlueprint.Lib.N12_2FinOscRec
import IGBlueprint.Lib.N12_2FinOscTv
import IGBlueprint.Lib.N12_2FinMix
import IGBlueprint.Lib.N12_2FinDom

/-!
# Node 12.2: the ends given two outputs with the same observation

`meas_wh`: the event `Whole` is measurable. `fib_ok`: for almost every output the ends fit. `ref_mass`: the mass of the reference law.
`cutK`: the reference kernel, cut to finite mass. `pair_diff`: integrals over the ends for two good outputs with the same observation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem meas_steO (n : ℕ) : Measurable (steO n) := by
  have h := meas_ste n
  have r := N12_1Fin.measurable_rev
  exact ((h.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (h.comp (r.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))))).prodMk
    (((h.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (h.comp (r.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))).prodMk (h.comp measurable_snd))

theorem meas_fits' {Ω : Type} [MeasurableSpace Ω] {c : Ω → Curve} {a : Ω → Ends} (hc : Measurable c) (ha : Measurable a) :
    MeasurableSet {ω | Fits (c ω) (a ω)} := by
  have h1 : ∀ e, Measurable fun ω => (a ω e).finish := fun e => N1_1.measurable_finish.comp ((measurable_pi_apply e).comp ha)
  exact (measurableSet_eq_fun (h1 _) (N1_1.measurable_start.comp hc)).inter (measurableSet_eq_fun (h1 _) (N1_1.measurable_finish.comp hc))

theorem meas_wh : MeasurableSet {q : Output × Remainders | Whole q} := by
  have h1 : Measurable fun q : Output × Remainders => q.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun q : Output × Remainders => q.2.1 := measurable_fst.comp measurable_snd
  have h3 : MeasurableSet {q : Output × Remainders | FineO (whole q)} := meas_whole meas_fineO
  have h4 : MeasurableSet {q : Output × Remainders | Fits q.1.2 q.2.2} :=
    meas_fits' (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have h5 : ∀ s i, MeasurableSet {q : Output × Remainders | Fits (walkArc q.1.1 s i) (q.2.1 s i)} := fun s i =>
    meas_fits' ((meas_walkArc s i).comp h1) ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp h2))
  have h6 : {q : Output × Remainders | Whole q} = ({q | FineO (whole q)} ∩ {q | Fits q.1.2 q.2.2}) ∩
      ((({q | Fits (walkArc q.1.1 .left true) (q.2.1 .left true)} ∩ {q | Fits (walkArc q.1.1 .left false) (q.2.1 .left false)}) ∩
        ({q | Fits (walkArc q.1.1 .right true) (q.2.1 .right true)} ∩ {q | Fits (walkArc q.1.1 .right false) (q.2.1 .right false)}))) := by
    ext q
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, ⟨c _ _, c _ _⟩, c _ _, c _ _⟩
    · rintro ⟨⟨a, b⟩, ⟨c1, c2⟩, c3, c4⟩
      refine ⟨a, b, fun s i => ?_⟩
      cases s <;> cases i
      exacts [c2, c1, c4, c3]
  rw [h6]
  exact (h3.inter h4).inter (((h5 _ _).inter (h5 _ _)).inter ((h5 _ _).inter (h5 _ _)))

section Fib

variable (S : Sys k p) {C : Copy S.A} (hC : C.compatible) {D : ℝ} (hD : Adm S D)
include hC hD

/-- The reference kernel, cut to finite mass. -/
def cutK : Kernel Curve Output :=
  Kernel.piecewise (s := {X | rK (S.F C D) (ff S hC hD) X univ ≤ ENNReal.ofReal S.M})
    (measurableSet_le ((rK (S.F C D) (ff S hC hD)).measurable_coe .univ) measurable_const) (rK (S.F C D) (ff S hC hD)) 0

instance cut_fin : IsFiniteKernel (cutK S hC hD) := ⟨ENNReal.ofReal S.M, ENNReal.ofReal_lt_top, fun X => by
  unfold cutK
  rw [Kernel.piecewise_apply]
  split_ifs with h
  · exact h
  · simp⟩

theorem cut_eq' {X : Curve} (h : (S.F C D).reference X univ ≤ ENNReal.ofReal S.M) : cutK S hC hD X = (S.F C D).reference X := by
  unfold cutK
  rw [Kernel.piecewise_apply]
  have h' : X ∈ {X | rK (S.F C D) (ff S hC hD) X univ ≤ ENNReal.ofReal S.M} := by
    show rK _ _ X univ ≤ _
    rw [rK_eq]; exact h
  rw [ite_eq_left h', rK_eq]

variable (hk : ordinary k) (hp : p.valid) (hw : p.one = none)
include hk hp hw

/-- **For almost every output** the ends fit, and the output is typical. -/
theorem fib_ok {x : Curve} (hx : x ∈ C.mTest S.L D false false) : ∀ᵐ z ∂(S.F C D).reference (C.middle S.L D false x),
    z ∈ (S.F C D).typical (C.middle S.L D false x) (C.missing S.L D false x) ∧
    (S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z univ ≤ ENNReal.ofReal S.M ∧
      ∀ᵐ r ∂(S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z, Whole (z, r) := by
  have hs := spl S hC hD
  obtain ⟨h1, -, h3, -⟩ := hs.2.2 x hx
  have h40 : 40 * S.L ≤ D := by linarith [S.hD, hD.1]
  have h4 : ∀ᵐ q ∂C.projected p k S.L D x, q ∈ {q : Output × Remainders | Whole q} := by
    unfold Copy.projected
    refine (ae_map_iff (meas_observe S C D).aemeasurable meas_wh).2 ?_
    have h5 : ∀ᵐ z ∂p.forward k x, FineO z := by
      rw [N12_1Fin.forward_eq hw]
      exact (N12_1Fin.fw_good hk hp hx.1).mono fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
    filter_upwards [ae_restrict_of_ae h5, ae_restrict_mem (os S hC hD)] with z a b
    exact whole_obs S hs.1 h40 a b
  rw [h1] at h4
  have h6 : ∫⁻ q, ({q : Output × Remainders | Whole q}ᶜ).indicator 1 q ∂(S.F C D).total (C.middle S.L D false x) (C.missing S.L D false x) = 0 := by
    rw [lintegral_indicator_one meas_wh.compl]; exact h4
  have mi : Measurable (({q : Output × Remainders | Whole q}ᶜ).indicator (1 : Output × Remainders → ℝ≥0∞)) :=
    measurable_one.indicator meas_wh.compl
  rw [lint_total (ff S hC hD) mi] at h6
  have m2 : Measurable fun z : Output => ∫⁻ r, ({q : Output × Remainders | Whole q}ᶜ).indicator (1 : Output × Remainders → ℝ≥0∞) (z, r)
      ∂(S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z :=
    mi.lintegral_kernel_prod_right' (κ := (oK _ (ff S hC hD)).comap (fun z : Output => (C.middle S.L D false x, C.missing S.L D false x, z))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have h7 := (lintegral_eq_zero_iff m2).1 h6
  filter_upwards [h3, mass_bd S hC hD hx, h7] with z a b c
  refine ⟨a, b.1, ?_⟩
  have h8 := (lintegral_eq_zero_iff (mi.comp measurable_prodMk_left)).1 c
  filter_upwards [h8] with r hr
  by_contra hn
  have h9 : ({q : Output × Remainders | Whole q}ᶜ).indicator (1 : Output × Remainders → ℝ≥0∞) (z, r) = 0 := hr
  rw [indicator_of_mem (show (z, r) ∈ {q : Output × Remainders | Whole q}ᶜ from hn)] at h9
  exact one_ne_zero h9

/-- **The mass of the reference law**, for inputs on the longer label. -/
theorem ref_mass {x : Curve} (hx : x ∈ C.mTest S.L D false true) :
    (S.F C D).reference (C.middle S.L D false x) univ ≤ ENNReal.ofReal S.M := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  have hx' := broad_of_longer S C D _ hx
  have hs := spl S hC hD
  have h1 := (hs.2.2 x hx').1
  have h2 : C.projected p k S.L D x univ ≤ 1 := by
    have := N12_1Fin.fw_prob hk hp hx.1
    unfold Copy.projected
    rw [Measure.map_apply (meas_observe S C D) .univ, preimage_univ, Measure.restrict_apply_univ, N12_1Fin.forward_eq hw]
    exact prob_le_one
  have h3 : ∫⁻ z, (S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z univ ∂(S.F C D).reference (C.middle S.L D false x) ≤ 1 := by
    have h4 := lint_total (ff S hC hD) (X := C.middle S.L D false x) (a := C.missing S.L D false x) (f := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul] at h4
    rw [← h4, ← h1]; exact h2
  have h5 : ENNReal.ofReal (1 / S.M) * (S.F C D).reference (C.middle S.L D false x) univ ≤ 1 := by
    rw [← lintegral_const]
    exact (lintegral_mono_ae ((mass_bd S hC hD hx').mono fun z hz => hz.2 hx)).trans h3
  calc _ = ENNReal.ofReal S.M * (ENNReal.ofReal (1 / S.M) * (S.F C D).reference (C.middle S.L D false x) univ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le, mul_one_div_cancel hM.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal S.M * 1 := mul_le_mul' le_rfl h5
    _ = _ := mul_one _

/-- **Integrals over the ends** for two outputs with the same observation. -/
theorem pair_diff {n : ℕ} {τ : Kernel (Curve × SteO) Output} [IsMarkovKernel τ] {x : Curve} (hx : x ∈ C.mTest S.L D false false)
    (hr : (S.F C D).reference (C.middle S.L D false x) univ ≤ ENNReal.ofReal S.M)
    (h : ∀ h : SteO × Output → ℝ≥0∞, Measurable h → ∫⁻ z, h (steO n z, z) ∂cutK S hC hD (C.middle S.L D false x) =
      ∫⁻ z, ∫⁻ t, h (steO n z, t) ∂τ (C.middle S.L D false x, steO n z) ∂cutK S hC hD (C.middle S.L D false x))
    {g : Output × Remainders → ℝ≥0∞} (mg : Measurable g) (g1 : ∀ q, g q ≤ 1) {H R ε : ℝ}
    (hg : ∀ z t r, Whole (z, r) → Whole (t, r) → steO n z = steO n t → MatO H z t → g (z, r) = g (t, r))
    (hl : C.locality p S.L D R ε (S.F C D)) {B : Set Output}
    (hB : ∀ z ∉ B, ∀ t ∉ B, steO n z = steO n t → MatO H z t ∧ C.matchEnds p S.L D R z t) :
    ∀ᵐ q ∂twin (cutK S hC hD) τ (meas_steO n) (C.middle S.L D false x),
      ∫⁻ r, g (q.1, r) ∂(S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) q.1 ≤ ENNReal.ofReal S.M ∧
      ∫⁻ r, g (q.2, r) ∂(S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) q.2 ≤ ENNReal.ofReal S.M ∧
      (q.1 ∉ B → q.2 ∉ B → |(∫⁻ r, g (q.1, r) ∂(S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) q.1).toReal -
        (∫⁻ r, g (q.2, r) ∂(S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) q.2).toReal| ≤ 2 * ε) := by
  have hT := fib_ok S hC hD hk hp hw hx
  rw [← cut_eq' S hC hD hr] at hT
  have bd : ∀ z, (S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z univ ≤ ENNReal.ofReal S.M →
      ∫⁻ r, g (z, r) ∂(S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z ≤ ENNReal.ofReal S.M := fun z hz => by
    refine le_trans (lintegral_mono fun r => g1 (z, r)) ?_
    rw [lintegral_const, one_mul]; exact hz
  filter_upwards [twin_ae (meas_steO n) h hT] with q ⟨a, b, c⟩
  refine ⟨bd _ a.2.1, bd _ b.2.1, fun n1 n2 => ?_⟩
  obtain ⟨h1, h2⟩ := hB _ n1 _ n2 c
  have f1 := (ff S hC hD).2.2.2.2.2 (C.middle S.L D false x) (C.missing S.L D false x) q.1
  have f2 := (ff S hC hD).2.2.2.2.2 (C.middle S.L D false x) (C.missing S.L D false x) q.2
  exact ends_close (hl x hx q.1 a.1 q.2 b.1 h2) (f := fun r => g (q.1, r)) (g := fun r => g (q.2, r)) (mg.comp measurable_prodMk_left)
    (mg.comp measurable_prodMk_left) (fun r => g1 _) (fun r => g1 _) (U := {r | Whole (q.1, r)}) (V := {r | Whole (q.2, r)})
    a.2.2 b.2.2 fun r u v => hg _ _ r u v c h1

end Fib

end IGBlueprint.Lib.N12_2Fin.Osc
