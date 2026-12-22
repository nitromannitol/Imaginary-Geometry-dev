import IGBlueprint.Lib.N10_9FinRev
import IGBlueprint.Lib.N10_7FinPce
import IGBlueprint.Lib.N12_1FinRef

/-!
# Node 10.9: patterns of the image under a random chart

`given_occ`: if the conditional law of a curve gives small probability to patterns of its image under each good chart, then
the joint event is small. The chart is an observed map; the joint event is measurable up to charts that are not continuous.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The grid times. -/
def tm (N a : ℕ) : I := projIcc 0 1 zero_le_one ((a : ℝ) / N)

theorem occ_grid {g : I → Sph} (hg : Continuous g) {O : Set Tr} (hO : IsOpen O) :
    Occ g O ↔ ∃ N a b c : ℕ, a ≤ b ∧ b ≤ c ∧ (g (tm N a), g (tm N b), g (tm N c)) ∈ O := by
  constructor
  · rintro ⟨s, u, t, h1, h2, h3⟩
    have key : ∀ x : I, Tendsto (fun N : ℕ => tm N ⌊(x : ℝ) * N⌋₊) atTop (𝓝 x) := fun x => by
      have h4 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) x.2.1).comp tendsto_natCast_atTop_atTop
      have h5 := (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).tendsto (x : ℝ) |>.comp h4
      rwa [projIcc_val] at h5
    have h6 : Tendsto (fun N : ℕ => (g (tm N ⌊(s : ℝ) * N⌋₊), g (tm N ⌊(u : ℝ) * N⌋₊), g (tm N ⌊(t : ℝ) * N⌋₊))) atTop
        (𝓝 (g s, g u, g t)) :=
      ((hg.tendsto s).comp (key s)).prodMk_nhds (((hg.tendsto u).comp (key u)).prodMk_nhds ((hg.tendsto t).comp (key t)))
    obtain ⟨N, hN⟩ := (h6.eventually (hO.mem_nhds h3)).exists
    have h7 : ∀ x y : I, x ≤ y → ⌊(x : ℝ) * N⌋₊ ≤ ⌊(y : ℝ) * N⌋₊ := fun x y hxy =>
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (show (x : ℝ) ≤ y from hxy) (Nat.cast_nonneg N))
    exact ⟨N, _, _, _, h7 _ _ h1, h7 _ _ h2, hN⟩
  · rintro ⟨N, a, b, c, h1, h2, h3⟩
    have key : ∀ {a b : ℕ}, a ≤ b → tm N a ≤ tm N b := fun {a b} h =>
      monotone_projIcc _ (div_le_div_of_nonneg_right (show (a : ℝ) ≤ b from Nat.cast_le.2 h) (Nat.cast_nonneg N))
    exact ⟨_, _, _, key h1, key h2, h3⟩

/-- Points of the closed half-plane with finitely many values. -/
def ap (n : ℕ) : SimpleFunc Sph Sph :=
  SimpleFunc.approxOn id measurable_id (closure half) (pt 0) (N9_3Fin.rim_sub .left (Or.inl rfl)) n

theorem ap_mem (n : ℕ) (q : Sph) : ap n q ∈ closure half := SimpleFunc.approxOn_mem _ _ _ _

theorem ap_lim {q : Sph} (hq : q ∈ closure half) : Tendsto (fun n => ap n q) atTop (𝓝 q) :=
  SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure hq)

theorem meas_ap (n : ℕ) (s : I) : Measurable fun z : SphereMap × Curve => z.1 (ap n (z.2.rep s)) := by
  intro B hB
  have hr : Measurable fun z : SphereMap × Curve => ap n (z.2.rep s) :=
    (ap n).measurable.comp (((continuous_eval_const s).measurable.comp CurveRepMeasurable.measurable_rep).comp measurable_snd)
  have e : (fun z : SphereMap × Curve => z.1 (ap n (z.2.rep s))) ⁻¹' B =
      ⋃ v ∈ (ap n).range, {z : SphereMap × Curve | ap n (z.2.rep s) = v} ∩ {z | z.1 v ∈ B} := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨_, SimpleFunc.mem_range_self _ _, rfl, h⟩, by rintro ⟨v, -, rfl, h⟩; exact h⟩
  rw [e]
  exact Finset.measurableSet_biUnion _ fun v _ => (hr (measurableSet_singleton v)).inter
    (((measurable_pi_apply v).comp measurable_fst) hB)

/-- The measurable form of the joint pattern. -/
def Jo (O : Set Tr) : Set (SphereMap × Curve) := {z | ∃ N a b c : ℕ, a ≤ b ∧ b ≤ c ∧ ∃ m n₀ : ℕ, ∀ n, n₀ ≤ n →
  ((m : ℝ≥0∞) + 1)⁻¹ ≤ infEDist (z.1 (ap n (z.2.rep (tm N a))), z.1 (ap n (z.2.rep (tm N b))),
    z.1 (ap n (z.2.rep (tm N c)))) Oᶜ}

theorem measurableSet_jo (O : Set Tr) : MeasurableSet (Jo O) := by
  unfold Jo
  simp only [ofPred_exists, ofPred_and, ofPred_forall]
  refine .iUnion fun N => .iUnion fun a => .iUnion fun b => .iUnion fun c => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (.iUnion fun m => .iUnion fun n₀ => .iInter fun n => .iInter fun _ => ?_))
  exact measurableSet_le measurable_const (continuous_infEDist.measurable.comp
    ((meas_ap n _).prodMk ((meas_ap n _).prodMk (meas_ap n _))))

theorem mem_jo {O : Set Tr} (hO : IsOpen O) {f : SphereMap} (hf : ContinuousOn f (closure half)) {c : Curve}
    (hc : c.trace ⊆ closure half) : (f, c) ∈ Jo O ↔ Occ (f ∘ c.rep) O := by
  have hm : ∀ t, c.rep t ∈ closure half := fun t => hc (N17_2Chart.rep_mem_trace c t)
  have hg : Continuous (f ∘ c.rep) := hf.comp_continuous (ContinuousMap.continuous _) hm
  rw [occ_grid hg hO]
  refine exists_congr fun N => exists_congr fun a => exists_congr fun b => exists_congr fun c' =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have key : ∀ t, Tendsto (fun n => f (ap n (c.rep t))) atTop (𝓝 (f (c.rep t))) := fun t =>
    ((hf _ (hm t)).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨ap_lim (hm t), .of_forall fun n => ap_mem n _⟩)
  have h1 := ((continuous_infEDist (s := Oᶜ)).tendsto _).comp
    ((key (tm N a)).prodMk_nhds ((key (tm N b)).prodMk_nhds (key (tm N c'))))
  have h2 : ∀ x : Tr, x ∈ O ↔ 0 < infEDist x Oᶜ := fun x => by
    rw [pos_iff_ne_zero, Ne, ← mem_closure_iff_infEDist_zero, hO.isClosed_compl.closure_eq]
    exact (not_not (a := x ∈ O)).symm
  constructor
  · rintro ⟨m, n₀, h⟩
    refine (h2 _).2 (lt_of_lt_of_le ?_ (ge_of_tendsto h1 (eventually_atTop.2 ⟨n₀, h⟩)))
    exact ENNReal.inv_pos.2 (by finiteness)
  · intro h
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt ((h2 _).1 h).ne'
    have h3 : ((m : ℝ≥0∞) + 1)⁻¹ < infEDist (f (c.rep (tm N a)), f (c.rep (tm N b)), f (c.rep (tm N c'))) Oᶜ :=
      lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hm
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 (h1.eventually (lt_mem_nhds h3))
    exact ⟨m, n₀, fun n hn' => (hn n hn').le⟩

/-- **Patterns of the image under an observed chart.** -/
theorem given_occ {Ω X ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Curve} {K : X → Measure Curve} (h : Given P F G K) {f : X → SphereMap} (hf : Measurable f)
    (S : Finset ι) {O : ι → Set Tr} (hO : ∀ i, IsOpen (O i)) {good : X → Prop} {θ : ℝ≥0∞}
    (hK : ∀ x, good x → ContinuousOn (f x) (closure half) ∧ (∀ᵐ c ∂K x, c.trace ⊆ closure half) ∧
      K x {c | ∀ i ∈ S, Occ (f x ∘ c.rep) (O i)} ≤ θ) :
    P {ω | good (F ω) ∧ ((G ω).trace ⊆ closure half → ∀ i ∈ S, Occ (f (F ω) ∘ (G ω).rep) (O i))} ≤ θ * P univ := by
  set E : Set (X × Curve) := {z | z.2.trace ⊆ closure half → ∀ i ∈ S, (f z.1, z.2) ∈ Jo (O i)} with hE
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {z : X × Curve | z.2.trace ⊆ closure half} :=
      N12_1Fin.measurableSet_sub.preimage measurable_snd
    have h2 : MeasurableSet {z : X × Curve | ∀ i ∈ S, (f z.1, z.2) ∈ Jo (O i)} := by
      have e : {z : X × Curve | ∀ i ∈ S, (f z.1, z.2) ∈ Jo (O i)} = ⋂ i ∈ S, {z | (f z.1, z.2) ∈ Jo (O i)} := by
        ext; simp
      rw [e]
      exact Finset.measurableSet_biInter _ fun i _ =>
        (measurableSet_jo (O i)).preimage ((hf.comp measurable_fst).prodMk measurable_snd)
    have e : E = {z : X × Curve | z.2.trace ⊆ closure half}ᶜ ∪ {z | ∀ i ∈ S, (f z.1, z.2) ∈ Jo (O i)} := by
      ext z; exact imp_iff_not_or
    rw [e]; exact h1.compl.union h2
  obtain ⟨L, hL, hKL⟩ := N7_3Fin.exists_kernel_of_given h
  have hKL' := ae_of_ae_map h.1 hKL
  set B : Set X := {x | L x (Prod.mk x ⁻¹' E) ≤ θ} with hB
  have hBm : MeasurableSet B := measurableSet_le (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hEm) measurable_const
  have hgood : ∀ᵐ ω ∂P, good (F ω) → F ω ∈ B := by
    filter_upwards [hKL'] with ω hω hg
    obtain ⟨g1, g2, g3⟩ := hK _ hg
    show L (F ω) _ ≤ θ
    rw [← hω]
    refine (measure_mono_ae ?_).trans g3
    filter_upwards [g2] with c hc hcE i hi
    exact (mem_jo (hO i) g1 hc).1 (hcE hc i hi)
  have hsub : P {ω | good (F ω) ∧ ((G ω).trace ⊆ closure half → ∀ i ∈ S, Occ (f (F ω) ∘ (G ω).rep) (O i))} ≤
      ∫⁻ ω, (E ∩ Prod.fst ⁻¹' B).indicator 1 (F ω, G ω) ∂P := by
    have h3 : Given P F G K := h
    have hae : AEMeasurable (fun ω => (F ω, G ω)) P := h.1.prodMk h.2.1
    have h4 : NullMeasurableSet {ω | (F ω, G ω) ∈ E ∩ Prod.fst ⁻¹' B} P :=
      hae.nullMeasurableSet_preimage (hEm.inter (hBm.preimage measurable_fst))
    have h5 : ∫⁻ ω, (E ∩ Prod.fst ⁻¹' B).indicator 1 (F ω, G ω) ∂P = P {ω | (F ω, G ω) ∈ E ∩ Prod.fst ⁻¹' B} := by
      rw [← lintegral_indicator_one₀ h4]; rfl
    rw [h5]
    refine measure_mono_ae ?_
    filter_upwards [hgood] with ω hω hx
    refine ⟨fun hc i hi => (mem_jo (hO i) (hK _ hx.1).1 hc).2 (hx.2 hc i hi), hω hx.1⟩
  refine hsub.trans ?_
  rw [given_int h ((measurable_one.indicator (hEm.inter (hBm.preimage measurable_fst))))]
  calc _ ≤ ∫⁻ _, θ ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hKL'] with ω hω
        rw [hω]
        by_cases hb : F ω ∈ B
        · refine le_trans (le_of_eq ?_) hb
          rw [← lintegral_indicator_one (hEm.preimage measurable_prodMk_left)]
          refine lintegral_congr fun c => ?_
          by_cases hc : (F ω, c) ∈ E
          · rw [indicator_of_mem (show (F ω, c) ∈ E ∩ Prod.fst ⁻¹' B from ⟨hc, hb⟩),
              indicator_of_mem (show c ∈ Prod.mk (F ω) ⁻¹' E from hc)]; rfl
          · rw [indicator_of_notMem (fun h => hc h.1), indicator_of_notMem (show c ∉ Prod.mk (F ω) ⁻¹' E from hc)]
        · rw [lintegral_congr (g := fun _ => 0) fun c => indicator_of_notMem (fun h => hb h.2) _]
          simp
    _ = θ * P univ := by rw [lintegral_const]

end IGBlueprint.Lib.N10_9Fin
