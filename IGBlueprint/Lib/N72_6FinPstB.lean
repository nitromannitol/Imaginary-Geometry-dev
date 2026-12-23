import IGBlueprint.Lib.N72_6FinGraH
import IGBlueprint.Lib.N72_3FinNulRim
import IGBlueprint.Lib.N47_2FinSpa
import IGBlueprint.Lib.N66_3FinTim
import IGBlueprint.Lib.N72_6FinTwo

/-!
# Node 72.6, `PastStep`: the path of the cone, for every good `p` with `-2 < p.c`

`path_ae`: almost every path is tame, starts at the marks, and the marks are forces. `times_ae`: a dense sequence of times at which no mark is at the driver.
`trr`: the turned path, `cod_trr`: the code of the turned path from the code of the path. `pc_law'`, `pc_ae'`: from the path to the codes of the pairs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra.Pst
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Pth rad)
open IGBlueprint.Lib.N23_1Fin (ForceEq AllGen)
open IGBlueprint.Lib.N24_2Fin (cod pc pd measurable_pc measurable_pd stp cod_eq decode_cod)
open IGBlueprint.Lib.N21_1Pair (RadialCode encodeRadial decodeRadial measurable_encodeRadial measurable_decodeRadial)

variable {p : ConeProfile}

/-- What is used of a path. -/
structure Nic (p : ConeProfile) (r : Radial) : Prop extends Pth r where
  force : ∀ k : (markedWord p).Idx, ForceEq r.W (r.gap (markedWord p) k)
  start : ∀ k : (markedWord p).Idx, r.gap (markedWord p) k 0 = (markedWord p).gap k

theorem hK0' (hp : p.good) : 0 < p.K := by linarith [hp.1]

theorem path_ae (hp : p.good) (hc : -2 < p.c) : ∀ᵐ r ∂rad p, Nic p r := by
  have hl := N72_2Fin.marked_legal hp hc
  have hK := hK0' hp
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hl
  filter_upwards [N35_2Fin.ae_good (μ := -p.b / Real.sqrt p.K) hK hε hcl, N21_1Pair.ae_radialValidityEvent (μ := -p.b / Real.sqrt p.K) hK hl.1,
    N35_4FinRad.ae_fine (μ := -p.b / Real.sqrt p.K) hK hl (by show -2 < (N72_2Fin.markedWord p).total; rw [N72_2Fin.marked_total]; exact hc)] with r ⟨hr, h0⟩ hv hf
  have hA : AllGen r.W := N40_2Cor.allGen_of_event hr.life ⟨hr.contW, hr.contV⟩ hv
  have hw := N72_2Fin.fine_whole hf
  obtain ⟨B, -, -, hrun, hWB⟩ := hr.run
  refine ⟨⟨hw, hA, ⟨⟨hr.contW, hr.contV⟩, hr.life, hA.gen0, hw.tip_cont⟩⟩, N47_2Fin.run_force hrun hWB, fun k => ?_⟩
  have e1 : r.W 0 = (markedWord p).w := congrArg CircleWord.w h0
  have e2 : r.V k.val 0 = (markedWord p).v k := by
    have h1 := congrArg (fun d : CircleWord => (d.data[k.val]?).map fun z => z.1) h0
    have h2 : k.val < (N72_2Fin.markedWord p).data.length ∧ r.V k.val 0 = ((markedWord p).data[k.val]).1 := by simpa [Radial.atCut, k.2] using h1
    exact h2.2
  show r.V k.val 0 + _ - r.W 0 = (markedWord p).v k + _ - (markedWord p).w
  rw [e1, e2]

theorem prob_rad' (hp : p.good) : IsProbabilityMeasure (rad p) := N24_2Fin.prob_radial (hK0' hp) (N72_2Fin.marked_ordered hp)

/-- **The observed times.** -/
theorem times_ae (hp : p.good) (hc : -2 < p.c) : ∃ s : ℕ → ℝ≥0, Function.Injective s ∧ DenseRange s ∧
    ∀ i, ∀ᵐ r ∂rad p, ∀ k : (markedWord p).Idx, r.gap (markedWord p) k (s i) ∈ Ioo 0 (2 * π) := by
  have hprob := prob_rad' hp
  have h1 := N66_3Fin.ae_times (P := rad p) (f := fun (k : (markedWord p).Idx) r => r.gap (markedWord p) k) (fun k t => by
      have m1 : Measurable fun r : Radial => r.V k.val t := (measurable_pi_apply t).comp ((measurable_pi_apply k.val).comp N20_1Z.measurable_V)
      have m2 : Measurable fun r : Radial => r.W t := (measurable_pi_apply t).comp N20_1R.measurable_W
      exact ((m1.add_const _).sub m2).aemeasurable) (measurableSet_Ioo (a := (0:ℝ)) (b := 2 * π))
    (by filter_upwards [path_ae hp hc] with r hr k using ⟨(hr.force k).cont, fun T => ((hr.force k).coll T).1⟩)
  obtain ⟨s, a1, a2, a3⟩ := N66_3Fin.dense_seq h1
  refine ⟨s, a1, a2, fun i => ?_⟩
  have := a3 i (s i).coe_nonneg
  rwa [Real.toNNReal_coe] at this

/-! ### From the path to the codes -/

theorem marg (hp : p.good) : (markedLaw p).map Prod.fst = rad p := N72_2Fin.marked_fst hp

theorem pair_ae (hp : p.good) {A : Radial → Prop} (h : ∀ᵐ r ∂rad p, A r) : ∀ᵐ x ∂markedLaw p, A x.1 := by
  rw [← marg hp] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem pc_law' (hp : p.good) (hc : -2 < p.c) : (Pc p).map pd = markedLaw p :=
  dec_map measurable_pc measurable_pd ((pair_ae hp (path_ae hp hc)).mono fun _ h => N24_2Fin.pd_pc h.tame.cset)

theorem pc_prob' (hp : p.good) : IsProbabilityMeasure (Pc p) := by
  have : IsProbabilityMeasure (markedLaw p) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 (marg hp ▸ prob_rad' hp)
  exact (Measure.isProbabilityMeasure_map_iff measurable_pc.aemeasurable).2 inferInstance

theorem rc_ae (hp : p.good) (hc : -2 < p.c) {A : Radial → Prop} (h : ∀ᵐ r ∂rad p, A r) : ∀ᵐ y ∂Pc p, A (rc y) := by
  have h1 := pair_ae hp h
  rw [← pc_law' hp hc] at h1
  exact ae_of_ae_map measurable_pd.aemeasurable h1

theorem rc_meas : Measurable rc := measurable_fst.comp measurable_pd

/-! ### Turned paths -/

/-- The path turned by `c`. -/
def trr (c : ℝ) (r : Radial) : Radial := ⟨fun t => c + r.W t, fun i t => c + r.V i t, r.life⟩

theorem trr_back (c : ℝ) (r : Radial) : trr (-c) (trr c r) = r := by
  obtain ⟨W, V, l⟩ := r
  simp only [trr, neg_add_cancel_left]

open Classical in
theorem meas_trr (c : ℝ) : Measurable (trr c) := by
  have hc : ∀ f : ℝ≥0 → ℝ, Continuous (fun t => c + f t) ↔ Continuous f := fun f =>
    ⟨fun h => (((continuous_const (y := -c)).add h).congr fun t => by simp), fun h => continuous_const.add h⟩
  let Φ : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool := fun z => (fun t => c + z.1 t, fun i t => c + z.2.1 i t, z.2.2.1, z.2.2.2)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
    · exact Measurable.of_eval fun t => measurable_const.add ((measurable_pi_apply t).comp measurable_fst)
    · exact Measurable.of_eval fun i => Measurable.of_eval fun t =>
        measurable_const.add ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  refine measurable_comap_iff.2 ?_
  have e : (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ∘ trr c =
      Φ ∘ fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) := by
    funext r
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    exact decide_eq_decide.2 (and_congr (hc r.W) (forall_congr' fun i => hc (r.V i)))
  rw [e]
  exact hΦ.comp RadTransfer.measurable_obs

variable {r : Radial}

theorem trr_cset (c : ℝ) (h : r ∈ N21_3.Cset) : trr c r ∈ N21_3.Cset := ⟨continuous_const.add h.1, fun i => continuous_const.add (h.2 i)⟩

/-- The code of a turned path. -/
def gt (c : ℝ) (y : RadialCode) : RadialCode := encodeRadial (trr c (decodeRadial y))

theorem gt_meas (c : ℝ) : Measurable (gt c) := measurable_encodeRadial.comp ((meas_trr c).comp measurable_decodeRadial)

theorem cod_trr (c : ℝ) (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) (s : ℝ≥0) : cod s (trr c r) = gt c (cod s r) := by
  unfold gt
  rw [decode_cod h hl, cod_eq (trr_cset c h) hl]
  rfl

theorem tr_pth (h : Pth r) : Pth (tr r) := by
  have hA := tr_gen h.gen
  have hw := tr_whole h.whole h.gen
  exact ⟨hw, hA, ⟨trr_cset π h.tame.cset, h.tame.life, hA.gen0, hw.tip_cont⟩⟩

/-- What the past of the turned path leaves open. -/
theorem tr_res (hA : AllGen r.W) (t : ℝ≥0) : (tr r).residual t = D ∩ {z | cis π * z ∈ r.residual t} := by
  ext z
  have h1 : z ∈ (tr r).trace t ↔ cis (-π) * z ∈ r.trace t := N68_3Fin.rot_trace (r := r) hA π t
  have h2 : cis (-π) = cis π := by
    unfold cis; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [h2] at h1
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, N20_1.mem_D_rotate π a, fun h => b (h1.2 h)⟩
  · rintro ⟨a, -, b⟩; exact ⟨a, fun h => b (h1.1 h)⟩

end IGBlueprint.Lib.N72_6Fin.Gra.Pst
