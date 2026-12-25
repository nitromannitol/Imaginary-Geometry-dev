import IGBlueprint.Lib.N61_4FinBrs
import MoT.Pf.S01_E2
import MoT.Pf.S02_Hit

/-!
# Lemma 1.2, node E1: an excursion is positive strictly between its ends

The bridge on `[0,b]` is absolutely continuous with respect to three-dimensional Brownian motion (`bridge_ac`),
and two independent real Brownian motions do not vanish together at a positive time (points are polar for
planar Brownian motion, applied after a restart).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E1

open MoT.Pf.S01_E2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The restart of two good independent Brownian motions at a time `α > 0` does not meet the origin. -/
lemma ae_pair_ne_zero_after {B C : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hC : IsBrownianReal C P)
    (h : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) (hBm : ∀ t, Measurable (B t))
    (hCm : ∀ t, Measurable (C t)) (hBc : ∀ ω, Continuous (B · ω)) (hCc : ∀ ω, Continuous (C · ω))
    {α : ℝ≥0} (hα : α ≠ 0) : ∀ᵐ ω ∂P, ∀ s, ¬(B (α + s) ω = 0 ∧ C (α + s) ω = 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set β : ℝ≥0 → Ω → ℝ := fun s ω => B (α + s) ω - B α ω with hβ
  set γ : ℝ≥0 → Ω → ℝ := fun s ω => C (α + s) ω - C α ω with hγ
  have hβB : IsBrownianReal β P := hB.shift α
  have hγB : IsBrownianReal γ P := hC.shift α
  have hβm : ∀ t, Measurable (β t) := fun t => (hBm _).sub (hBm _)
  have hγm : ∀ t, Measurable (γ t) := fun t => (hCm _).sub (hCm _)
  have hβc : ∀ ω, Continuous (β · ω) := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hγc : ∀ ω, Continuous (γ · ω) := fun ω =>
    ((hCc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have mshift : Measurable fun (f : ℝ≥0 → ℝ) (s : ℝ≥0) => f (α + s) - f α :=
    measurable_pi_iff.2 fun s => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hβγ : IndepFun (fun ω t => β t ω) (fun ω t => γ t ω) P := h.comp mshift mshift
  have one : ∀ {A : ℝ≥0 → Ω → ℝ}, IsBrownianReal A P →
      IndepFun (A α) (fun ω s => A (α + s) ω - A α ω) P := fun {A} hA =>
    (hA.toIsPreBrownianReal.indepFun_shift α).symm.comp
      (measurable_pi_apply (X := fun _ : Set.Iic α => ℝ) ⟨α, Set.self_mem_Iic⟩) measurable_id
  -- the position at time `α` is independent of the motion afterwards
  have hsplit : IndepFun (fun ω => (B α ω, C α ω)) (fun ω => ((fun s => β s ω), fun s => γ s ω)) P :=
    IGBlueprint.Lib.N61_4Fin.indep_pairs (hBm α) (measurable_pi_iff.2 hβm) (hCm α)
      (measurable_pi_iff.2 hγm) (one hB) (one hC)
      (h.comp ((measurable_pi_apply α).prodMk mshift) ((measurable_pi_apply α).prodMk mshift))
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  set V : Ω → ℝ × ℝ := fun ω => (B α ω, C α ω) with hV
  set Y : Ω → (ℕ → ℝ) × (ℕ → ℝ) := fun ω => ((fun k => β (d k) ω), fun k => γ (d k) ω) with hY
  have mV : Measurable V := (hBm α).prodMk (hCm α)
  have mY : Measurable Y :=
    (measurable_pi_iff.2 fun k => hβm _).prodMk (measurable_pi_iff.2 fun k => hγm _)
  have hVY : IndepFun V Y P := by
    have m : Measurable fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => ((fun k => p.1 (d k)), fun k => p.2 (d k)) :=
      (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_snd)
    exact hsplit.comp measurable_id m
  set G : Set ((ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) := {p | ∃ N : ℕ, ∀ m : ℕ, ∃ k, d k ≤ N ∧
    |p.1.1 + p.2.1 k| < 1 / (m + 1) ∧ |p.1.2 + p.2.2 k| < 1 / (m + 1)} with hG
  have mG : MeasurableSet G := by
    have e : G = ⋃ N : ℕ, ⋂ m : ℕ, ⋃ k : ℕ, ⋃ _ : d k ≤ N,
        {p : (ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ) | |p.1.1 + p.2.1 k| < 1 / (m + 1)} ∩
          {p | |p.1.2 + p.2.2 k| < 1 / (m + 1)} := by
      ext p
      simp only [hG, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff, exists_prop]
    rw [e]
    refine .iUnion fun N => .iInter fun m => .iUnion fun k => .iUnion fun _ => .inter ?_ ?_
    · exact measurableSet_lt (by fun_prop) measurable_const
    · exact measurableSet_lt (by fun_prop) measurable_const
  have hnull : P.map (fun ω => (V ω, Y ω)) G = 0 := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mV.aemeasurable mY.aemeasurable).1 hVY,
      Measure.prod_apply mG, lintegral_eq_zero_iff (measurable_measure_prodMk_left mG)]
    have hne : ∀ᵐ v ∂P.map V, v ≠ 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) hα
      have h1 : ∀ᵐ ω ∂P, B α ω ≠ 0 := by
        have h2 : ∀ᵐ x ∂P.map (B α), x ≠ 0 := by
          rw [(hB.toIsPreBrownianReal.hasLaw_eval α).map_eq]
          exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
        exact ae_of_ae_map (hBm α).aemeasurable h2
      rw [ae_map_iff mV.aemeasurable (by exact (measurableSet_singleton (0 : ℝ × ℝ)).compl)]
      filter_upwards [h1] with ω hω h0
      exact hω (congrArg Prod.fst h0)
    filter_upwards [hne] with v hv
    rw [Pi.zero_apply, Measure.map_apply mY (measurable_prodMk_left mG), measure_eq_zero_iff_ae_notMem]
    set z : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * Complex.I with hz
    have hz0 : z ≠ 0 := fun h0 => hv <| by
      have h1 := congrArg Complex.re h0
      have h2 := congrArg Complex.im h0
      simp [hz] at h1 h2
      exact Prod.ext h1 h2
    have hZ := IGBlueprint.Lib.N61_4Fin.planar_of_good hβB hγB hβm hγm hβc hγc hβγ z
    have h0 : ∀ ω, z + (β 0 ω : ℂ) + (γ 0 ω : ℂ) * Complex.I = z := fun ω => by simp [hβ, hγ]
    filter_upwards [MoT.Pf.S02_Hit.ae_ne_of_ne hZ h0 hz0] with ω hω
    rintro ⟨N, hN⟩
    set φ : ℝ≥0 → ℝ := fun s => max |v.1 + β s ω| |v.2 + γ s ω| with hφ
    have cφ : Continuous φ :=
      (continuous_const.add (hβc ω)).abs.max (continuous_const.add (hγc ω)).abs
    obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := N)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ cφ.continuousOn
    have h1 : φ s ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨k, hk, k1, k2⟩ := hN m
      rw [zero_add]
      exact lt_of_le_of_lt (hs ⟨zero_le, hk⟩) (lt_trans (max_lt k1 k2) hm)
    have a1 : v.1 + β s ω = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans h1)
    have a2 : v.2 + γ s ω = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans h1)
    refine hω s ?_
    have e : z + (β s ω : ℂ) + (γ s ω : ℂ) * Complex.I
        = ((v.1 + β s ω : ℝ) : ℂ) + ((v.2 + γ s ω : ℝ) : ℂ) * Complex.I := by
      rw [hz]; push_cast; ring
    rw [e, a1, a2]
    simp
  have hae := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [ae_of_ae_map (mV.prodMk mY).aemeasurable hae] with ω hω s hs
  refine hω ?_
  obtain ⟨N, hN⟩ := exists_nat_gt s
  refine ⟨N, fun m => ?_⟩
  have hm : (0 : ℝ) < 1 / (m + 1) := by positivity
  have e1 : (V ω).1 + β s ω = 0 := by simp only [hV, hβ]; rw [add_sub_cancel]; exact hs.1
  have e2 : (V ω).2 + γ s ω = 0 := by simp only [hV, hγ]; rw [add_sub_cancel]; exact hs.2
  have o : IsOpen ({u : ℝ≥0 | u < N} ∩ ({u | |(V ω).1 + β u ω| < 1 / (m + 1)} ∩
      {u | |(V ω).2 + γ u ω| < 1 / (m + 1)})) :=
    (isOpen_lt continuous_id continuous_const).inter
      ((isOpen_lt (continuous_const.add (hβc ω)).abs continuous_const).inter
        (isOpen_lt (continuous_const.add (hγc ω)).abs continuous_const))
  obtain ⟨k, k0, k1, k2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open o
    ⟨s, hN, show |(V ω).1 + β s ω| < 1 / (m + 1) by rw [e1, abs_zero]; exact hm,
      show |(V ω).2 + γ s ω| < 1 / (m + 1) by rw [e2, abs_zero]; exact hm⟩
  exact ⟨k, le_of_lt k0, k1, k2⟩

/-- Two independent real Brownian motions do not vanish together at a positive time. -/
theorem ae_pair_ne_zero {B C : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hC : IsBrownianReal C P)
    (h : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) :
    ∀ᵐ ω ∂P, ∀ t, 0 < t → ¬(B t ω = 0 ∧ C t ω = 0) := by
  obtain ⟨B', b1, b2, -, b4, b5⟩ := QuantumZipper.RS.exists_good_version0 hB
  obtain ⟨C', c1, c2, -, c4, c5⟩ := QuantumZipper.RS.exists_good_version0 hC
  have h' : IndepFun (fun ω t => B' t ω) (fun ω t => C' t ω) P := by
    refine h.congr ?_ ?_
    · filter_upwards [b5] with ω hω; funext t; exact (hω t).symm
    · filter_upwards [c5] with ω hω; funext t; exact (hω t).symm
  have key : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ s, ¬(B' (1 / (n + 1) + s) ω = 0 ∧ C' (1 / (n + 1) + s) ω = 0) :=
    ae_all_iff.2 fun n => ae_pair_ne_zero_after b4 c4 h' b1 c1 b2 c2 (by positivity)
  filter_upwards [key, b5, c5] with ω hω hb hc t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  have := hω n (t - 1 / (n + 1))
  rwa [add_tsub_cancel_of_le hn.le, hb, hc] at this

/-- **E1.** An excursion vanishes at its ends and is positive strictly between them. -/
theorem excursion_pos {T : ℝ} {X : ℝ → Ω → ℝ} (hT : 0 < T) (hX : MoT.Top.IsBrownianExcursion T X P) :
    ∀ᵐ ω ∂P, X 0 ω = 0 ∧ X T ω = 0 ∧ ∀ t ∈ Ioo 0 T, 0 < X t ω := by
  obtain ⟨Ω', _, P', B, hB, hi, hlaw⟩ := hX.law
  have := (hB 0).isGaussianProcess.isProbabilityMeasure
  -- the two ends
  have hend : ∀ s : Icc (0 : ℝ) T, (∀ᵐ ω ∂P', MoT.Top.bridgeNorm T B s.1 ω = 0) → ∀ᵐ ω ∂P, X s.1 ω = 0 := by
    intro s hs
    obtain ⟨mX, mY, e⟩ := map_path_eq hlaw (J := Unit) (fun _ => s)
    have mG : MeasurableSet {g : Unit → ℝ | g () = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply (X := fun _ : Unit => ℝ) ())
    have h1 := (ae_map_iff mY mG).2 hs
    rw [← e] at h1
    exact (ae_map_iff mX mG).1 h1
  have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    refine hend ⟨0, le_rfl, hT.le⟩ ?_
    filter_upwards [ae_all_iff.2 fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    have e : (fun i => B i (0 : ℝ).toNNReal ω - 0 / T * B i T.toNNReal ω) = 0 := by
      funext i; simp [hω i]
    simp only [MoT.Top.bridgeNorm, e]
    simp
  have h1 : ∀ᵐ ω ∂P, X T ω = 0 := by
    refine hend ⟨T, hT.le, le_rfl⟩ (ae_of_all _ fun ω => ?_)
    have e : (fun i => B i T.toNNReal ω - T / T * B i T.toNNReal ω) = 0 := by
      funext i; simp [hT.ne']
    simp only [MoT.Top.bridgeNorm, e]
    simp
  -- no zero on a compact interval inside
  have hin : ∀ a b : ℝ, 0 < a → a < b → b < T →
      ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T) → ∀ t ∈ Icc a b, X t ω ≠ 0 := by
    intro a b ha hab hb
    obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
    have := hD.to_subtype
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.le hb.le
    obtain ⟨mX, mY, e⟩ := map_path_eq hlaw (J := D) (fun j => ⟨j.1.1, hsub j.1.2⟩)
    set G : Set (D → ℝ) := {g | ∀ m : ℕ, ∃ j, g j < 1 / (m + 1)} with hG
    have mG : MeasurableSet G := by
      have e' : G = ⋂ m : ℕ, ⋃ j : D, {g : D → ℝ | g j < 1 / (m + 1)} := by
        ext g; simp only [hG, mem_ofPred_eq, mem_iInter, mem_iUnion]
      rw [e']
      exact .iInter fun m => .iUnion fun j => measurableSet_lt (measurable_pi_apply _) measurable_const
    set T' : ℝ≥0 := T.toNNReal with hT'
    set τ : D → ℝ≥0 := fun j => (j.1.1 : ℝ).toNNReal with hτ
    set Φ : (Fin 3 → D → ℝ) → D → ℝ := fun g j => nrm fun i => g i j with hΦ
    have mΦ : Measurable Φ := measurable_pi_iff.2 fun j => measurable_nrm.comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply j).comp (measurable_pi_apply i))
    have mBr : ∀ i, AEMeasurable (br T' (B i) τ) P' := fun i =>
      aemeasurable_br (hB i).toIsPreBrownianReal T' τ
    have mBm : ∀ i, AEMeasurable (fun ω (j : D) => B i (τ j) ω) P' := fun i =>
      .of_eval fun j => (hB i).toIsPreBrownianReal.aemeasurable _
    have ac := (bridge_ac (fun i => (hB i).toIsPreBrownianReal) hi (b := b.toNNReal) (T := T')
      (Real.toNNReal_pos.2 (ha.trans hab)) ((Real.toNNReal_lt_toNNReal_iff hT).2 hb) τ
      (fun j => Real.toNNReal_le_toNNReal j.1.2.2)).map mΦ
    rw [AEMeasurable.map_map_of_aemeasurable mΦ.aemeasurable (.of_eval mBr),
      AEMeasurable.map_map_of_aemeasurable mΦ.aemeasurable (.of_eval mBm)] at ac
    have eY : (Φ ∘ fun ω i => br T' (B i) τ ω) = fun ω (j : D) => MoT.Top.bridgeNorm T B j.1.1 ω := by
      funext ω j
      have h1 : ((τ j : ℝ≥0) : ℝ) = j.1.1 := Real.coe_toNNReal _ (ha.le.trans j.1.2.1)
      have h2 : ((T' : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT.le
      change _ = nrm (fun i => B i (j.1.1 : ℝ).toNNReal ω - (j.1.1 : ℝ) / T * B i T.toNNReal ω)
      simp only [Function.comp, hΦ, br, h1, h2]
      rfl
    rw [eY] at ac
    have hW : P'.map (Φ ∘ fun ω i (j : D) => B i (τ j) ω) G = 0 := by
      rw [Measure.map_apply_of_aemeasurable (mΦ.comp_aemeasurable (.of_eval mBm)) mG,
        measure_eq_zero_iff_ae_notMem]
      have hz := ae_pair_ne_zero (hB 0) (hB 1) (hi.indepFun (by decide : (0 : Fin 3) ≠ 1))
      filter_upwards [hz, ae_all_iff.2 fun i => (hB i).cont] with ω hω hc
      intro hm
      set φ : ℝ → ℝ := fun t => nrm fun i => B i t.toNNReal ω with hφ
      have cφ : Continuous φ := by
        refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
        exact (hc i).comp continuous_real_toNNReal
      obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
        ⟨a, le_rfl, hab.le⟩ cφ.continuousOn
      have hle : φ t ≤ 0 := by
        refine le_of_forall_pos_lt_add fun ε hε => ?_
        obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
        obtain ⟨j, hj⟩ := hm m
        rw [zero_add]
        exact lt_of_le_of_lt (hmin j.1.2) (lt_trans hj hm')
      have h00 : (fun i => B i t.toNNReal ω) = 0 := by
        have := norm_le_zero_iff.1 hle
        rwa [WithLp.toLp_eq_zero] at this
      exact hω t.toNNReal (Real.toNNReal_pos.2 (ha.trans_le ht.1)) ⟨congrFun h00 0, congrFun h00 1⟩
    have hnull := ac hW
    rw [← e, Measure.map_apply_of_aemeasurable mX mG, measure_eq_zero_iff_ae_notMem] at hnull
    filter_upwards [hnull] with ω hω hc t ht h0
    refine hω fun m => ?_
    have hm : (0 : ℝ) < 1 / (m + 1) := by positivity
    have cX : Continuous fun s : Icc a b => X s.1 ω := (hc.mono hsub).domRestrict
    obtain ⟨j, hjD, hj⟩ := hDd.exists_mem_open (isOpen_lt cX continuous_const (g := fun _ => 1 / ((m : ℝ) + 1)))
      ⟨⟨t, ht⟩, by change X t ω < _; rw [h0]; exact hm⟩ |>.imp fun _ h => And.symm h |>.symm
    exact ⟨⟨j, hjD⟩, hj⟩
  -- nonnegativity
  have hnn : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T) → ∀ t ∈ Icc 0 T, 0 ≤ X t ω := by
    obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
    have := hD.to_subtype
    obtain ⟨mX, mY, e⟩ := map_path_eq hlaw (J := D) (fun j => j.1)
    set G : Set (D → ℝ) := {g | ∀ j, 0 ≤ g j} with hG
    have mG : MeasurableSet G := by
      have e' : G = ⋂ j : D, {g : D → ℝ | 0 ≤ g j} := by
        ext g; simp only [hG, mem_ofPred_eq, mem_iInter]
      rw [e']
      exact .iInter fun j => measurableSet_le measurable_const (measurable_pi_apply _)
    have h2 := (ae_map_iff mY mG).2 (ae_of_all P' fun ω j => norm_nonneg _)
    rw [← e] at h2
    filter_upwards [(ae_map_iff mX mG).1 h2] with ω hω hc t ht
    have cX : Continuous fun s : Icc (0 : ℝ) T => X s.1 ω := hc.domRestrict
    have hcl : IsClosed {s : Icc (0 : ℝ) T | 0 ≤ X s.1 ω} := isClosed_le continuous_const cX
    have hDs : D ⊆ {s : Icc (0 : ℝ) T | 0 ≤ X s.1 ω} := fun s hs => hω ⟨s, hs⟩
    have := hcl.closure_subset_iff.2 hDs
    rw [hDd.closure_eq] at this
    exact this (mem_univ (⟨t, ht⟩ : Icc (0 : ℝ) T))
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ContinuousOn (fun t => X t ω) (Icc 0 T) →
      ∀ t ∈ Icc (T / (n + 3)) (T - T / (n + 3)), X t ω ≠ 0 := by
    refine ae_all_iff.2 fun n => ?_
    have h3 : (0 : ℝ) < n + 3 := by positivity
    have hp : 0 < T / (n + 3) := div_pos hT h3
    have h2 : 2 * (T / (n + 3)) < T := by
      rw [← mul_div_assoc, div_lt_iff₀ h3]
      nlinarith [mul_nonneg hT.le (Nat.cast_nonneg (α := ℝ) n)]
    exact hin _ _ hp (by linarith) (by linarith)
  filter_upwards [h0, h1, hall, hnn, hX.continuousOn] with ω e0 e1 ha hn hc
  refine ⟨e0, e1, fun t ht => lt_of_le_of_ne (hn hc t (Ioo_subset_Icc_self ht)) (Ne.symm ?_)⟩
  have hm : 0 < min t (T - t) := lt_min ht.1 (sub_pos.2 ht.2)
  obtain ⟨n, hn'⟩ := exists_nat_gt (T / min t (T - t))
  have h3 : (0 : ℝ) < n + 3 := by positivity
  have hle : T / (n + 3) ≤ min t (T - t) := by
    rw [div_le_iff₀ h3]
    have := (div_lt_iff₀ hm).1 hn'
    nlinarith
  refine ha n hc t ⟨hle.trans (min_le_left _ _), ?_⟩
  have := hle.trans (min_le_right _ _)
  linarith

end MoT.Pf.S01_E1
