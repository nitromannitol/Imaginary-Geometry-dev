import IGBlueprint.Lib.N34_4PhysDefs
import IGBlueprint.Lib.N27_4StoppedAc

/-! Node 34.4: the chart of a Borel reader, read from a stopped history, is a measurable function
of the history (piece of `null44`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6Receiving IGBlueprint.Lib.N4_6ReceivingCode
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6HistoryForward IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6BoundaryFamily
open IGBlueprint.Lib.N2_3KK
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12
open QuantumZipper (H Hbar)

theorem exists_policy_history44 {Ω : Type} [MeasurableSpace Ω] {F : Policy44} (hf : Borel44 F)
    (i : ℕ) {η : Ω → ℝ≥0 → ℂ} (hηc : ∀ x, Continuous (η x))
    (hηm : ∀ t, Measurable fun x => η x t) {T : Ω → ℝ≥0} (hT : Measurable T)
    {M P A V : Set ℂ} (hM : IsCompact M) (hP : IsCompact P) (hV : IsOpen V)
    {φ g : ℂ → ℂ} (hφ : ContinuousOn φ M) (hφm : Measurable φ) (hg : ContinuousOn g V)
    (hgm : Measurable g) :
    ∃ H : Ω → ℂ → ℂ, Measurable (fun q : Ω × ℂ => H q.1 q.2) ∧
      ∀ x, IsClosed (M ∩ (A ∪ g '' (V ∩ η x '' Icc 0 (T x)))) →
        ∀ z, H x z =
          F i (φ '' (M ∩ (A ∪ g '' (V ∩ η x '' Icc 0 (T x)))) ∩ P) (φ (g (η x (T x)))) z := by
  set S : Ω → Set ℂ := fun x => φ '' (M ∩ (A ∪ g '' (V ∩ η x '' Icc 0 (T x)))) with hS
  have hMφ : IsCompact (φ '' M) := hM.image_of_continuousOn hφ
  have hsub : ∀ x, closure (S x) ⊆ φ '' M := fun x =>
    closure_minimal (image_mono inter_subset_left) hMφ.isClosed
  have hScl : ∀ x, IsCompact (closure (S x)) := fun x =>
    hMφ.of_isClosed_subset isClosed_closure (hsub x)
  have hKc : ∀ x, IsCompact (closure (S x) ∩ P) := fun x => (hScl x).inter_right hP.isClosed
  have hKm : ∀ L : Set ℂ, IsCompact L →
      MeasurableSet {x | ((closure (S x) ∩ P) ∩ L).Nonempty} := by
    intro L hL
    have hE : IsCompact (P ∩ L) := hP.inter_right hL.isClosed
    have heq : {x | ((closure (S x) ∩ P) ∩ L).Nonempty} =
        ⋂ r : ℕ, {x | (cthickening (1 / ((r : ℝ) + 1)) (P ∩ L) ∩ S x).Nonempty} := by
      ext x
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · rintro ⟨y, ⟨hy, hyP⟩, hyL⟩ r
        have hr : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
        obtain ⟨w, hw, hwS⟩ := mem_closure_iff_nhds.1 hy _ (ball_mem_nhds y hr)
        exact ⟨w, mem_cthickening_of_dist_le w y _ _ ⟨hyP, hyL⟩ (mem_ball.1 hw).le, hwS⟩
      · intro h
        let D : ℕ → Set ℂ := fun r => cthickening (1 / ((r : ℝ) + 1)) (P ∩ L) ∩ closure (S x)
        have hD : (⋂ r, D r).Nonempty := by
          refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
            (fun r => ?_) (fun r => (h r).mono (inter_subset_inter_right _ subset_closure))
            (hE.cthickening.inter_right isClosed_closure)
            (fun r => isClosed_cthickening.inter isClosed_closure)
          refine inter_subset_inter_left _ (cthickening_mono ?_ _)
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        obtain ⟨y, hy⟩ := hD
        rw [mem_iInter] at hy
        have hyE : y ∈ P ∩ L := by
          rw [← hE.isClosed.closure_eq,
            closure_eq_iInter_cthickening' (P ∩ L) (range fun r : ℕ => 1 / ((r : ℝ) + 1))
              (fun ε hε => ?_)]
          · simp only [mem_iInter]
            rintro _ ⟨r, rfl⟩
            exact (hy r).1
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
            exact ⟨_, ⟨n, rfl⟩, by positivity, hn.le⟩
        exact ⟨y, ⟨(hy 0).2, hyE.1⟩, hyE.2⟩
    rw [heq]
    exact MeasurableSet.iInter fun r =>
      measurableSet_prefix_hits_open hηc hηm hT hM hV hφ hg hE.cthickening
  obtain ⟨K, hK⟩ : ∃ K : Ω → Set ℂ, K = fun x => closure (S x) ∩ P := ⟨_, rfl⟩
  have hKc' : ∀ x, IsCompact (K x) := by subst hK; exact hKc
  have hKm' : ∀ L : Set ℂ, IsCompact L → MeasurableSet {x | (K x ∩ L).Nonempty} := by
    subst hK; exact hKm
  have hFm := hf K hKc' hKm' i
  have hηu : Measurable (Function.uncurry fun (t : ℝ≥0) (x : Ω) => η x t) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (x : Ω) => η x t) hηc hηm
  have htip : Measurable fun x => φ (g (η x (T x))) :=
    hφm.comp (hgm.comp (hηu.comp (hT.prodMk measurable_id)))
  refine ⟨fun x z => F i (K x) (φ (g (η x (T x)))) z, ?_, fun x hx z => ?_⟩
  · have h1 : Measurable fun q : Ω × ℂ => ((q.1, φ (g (η q.1 (T q.1))), q.2) : Ω × ℂ × ℂ) :=
      measurable_fst.prodMk ((htip.comp measurable_fst).prodMk measurable_snd)
    exact Measurable.comp (g := fun p : Ω × ℂ × ℂ => F i (K p.1) p.2.1 p.2.2) hFm h1
  · have hc : IsCompact (M ∩ (A ∪ g '' (V ∩ η x '' Icc 0 (T x)))) :=
      hM.of_isClosed_subset hx inter_subset_left
    have hSc : IsClosed (S x) := (hc.image_of_continuousOn (hφ.mono inter_subset_left)).isClosed
    have hKx : K x = S x ∩ P := by rw [hK]; show closure (S x) ∩ P = _; rw [hSc.closure_eq]
    show F i (K x) _ z = F i (S x ∩ P) _ z
    rw [hKx]

/-- The chart and the angle of a launch whose coordinate is read through a Borel reader from a
stopped history are jointly Borel functions of the history. -/
theorem exists_hist_policy_F_arg (nL nR : ℕ) {F : Policy44} (hf : Borel44 F) (i : ℕ)
    {M P A : Set ℂ} (hM : IsCompact M) (hP : IsCompact P) (hA : IsCompact A)
    {φ : ℂ → ℂ} (hφm : Measurable φ) (hφc : ContinuousOn φ M) (hφi : InjOn φ M)
    {Φ_q f₀ g : ℂ → ℂ} (hΦq_m : Measurable Φ_q) (hf₀_m : Measurable f₀) (hg_m : Measurable g)
    {V : Set ℂ} (hV : IsOpen V) (hg_c : ContinuousOn g V) :
    ∃ (F_hist : DrivingHist nL nR → ℂ → ℂ) (arg_hist : DrivingHist nL nR → ℂ → ℝ),
      Measurable (fun q : DrivingHist nL nR × ℂ => F_hist q.1 q.2) ∧
      Measurable (fun q : DrivingHist nL nR × ℂ => arg_hist q.1 q.2) ∧
      ∀ (K : DrivingHist nL nR) (f : ℂ → ℂ) (L_tr : Launch),
        MapsTo f (halfDisk 4) M →
        IsClosed (M ∩ (A ∪ g '' (V ∩ (histStage K).η '' Icc 0 (histTime K)))) →
        EqOn (φ ∘ f)
          (F i (φ '' (M ∩ (A ∪ g '' (V ∩ (histStage K).η '' Icc 0 (histTime K)))) ∩ P)
            (φ (g ((histStage K).η (histTime K))))) (halfDisk 4) →
        L_tr.valid (N6_3Nest.semiNest 1) →
        DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) →
        (∀ z ∈ halfDisk 4, Φ_q (f₀ (f z)) ∈ (histChart K).dom ∧
          localCoord L_tr.embed z = (histChart K).1 (Φ_q (f₀ (f z)))) →
        (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) →
        EqOn (F_hist K) (localCoord L_tr.embed) (points (N6_3Nest.semiNest 1).middle.inside) ∧
        EqOn (arg_hist K) L_tr.arg (points (N6_3Nest.semiNest 1).middle.inside) ∧
        (∀ z ∈ closure (onSphere (N6_3Nest.semiNest 1).outer.inside), value z ∈ Hbar ∧
          Tendsto (fun u => pt (F_hist K u)) (𝓝[H] (value z)) (𝓝 (L_tr.embed z))) := by
  haveI : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have hemb : MeasurableEmbedding fun x : M => φ x :=
    (hφc.restrict).measurableEmbedding fun x y h => Subtype.ext (hφi x.2 y.2 h)
  set ψ : ℂ → ℂ := Function.extend (fun x : M => φ x) (fun x : M => (x : ℂ)) (fun _ => 0) with hψ
  have hψm : Measurable ψ := hemb.measurable_extend measurable_subtype_coe measurable_const
  have hψφ : ∀ x ∈ M, ψ (φ x) = x := fun x hx =>
    hemb.injective.extend_apply (fun x : M => (x : ℂ)) (fun _ => 0) ⟨x, hx⟩
  obtain ⟨H', hH'm, hH'eq⟩ := exists_policy_history44 (Ω := DrivingHist nL nR) hf i
    (η := fun K => (histStage K).η) (fun K => continuous_histStage_eta K)
    (measurable_histStage_eta nL nR) measurable_histTime (A := A) hM hP hV hφc hφm hg_c hg_m
  obtain ⟨G_fwd, hGfwd_m, hGfwd_eq, -⟩ := exists_history_forward nL nR
  obtain ⟨F_hist, arg_hist, h1, h2, h3⟩ := exists_grid_chart (Ω := DrivingHist nL nR)
    (F₀ := fun K z => G_fwd K (Φ_q (f₀ (ψ (H' K z))))) fun z =>
      hGfwd_m.comp (measurable_id.prodMk (hΦq_m.comp (hf₀_m.comp
        (hψm.comp (hH'm.comp (measurable_id.prodMk measurable_const))))))
  refine ⟨F_hist, arg_hist, h1, h2, fun K f L_tr hfM hcl heq hLval hL4 hLF hLarg => ?_⟩
  refine h3 K L_tr hLval hL4 (fun z hz => ?_) hLarg
  have h4 : ψ (H' K z) = f z := by
    rw [hH'eq K hcl z, ← heq hz]
    exact hψφ _ (hfM hz)
  show G_fwd K (Φ_q (f₀ (ψ (H' K z)))) = localCoord L_tr.embed z
  rw [h4]
  exact (hGfwd_eq K _ (hLF z hz).1).trans (hLF z hz).2.symm

end IGBlueprint.Lib.N34_4
