import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N51_1FinTreBdy
import IGBlueprint.Lib.N51_1FinTreRea
import IGBlueprint.Lib.N51_1FinLaw
import IGBlueprint.Lib.N58_1FinClr
import IGBlueprint.Lib.N8_1FinMart

/-!
# Node 61.2: the assembly

`statement_of`: 61.2 from 35.3 and the steps of `N61_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N35_2Fin (Cls Good ae_good exists_cls)

variable {K : ℝ} {w : Word} {u : ℂ}

/-! ### Disintegrations -/

section Fib
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {κ : X → Measure Ω}

/-- What holds almost surely holds almost surely under almost every conditional law. -/
theorem ae_fib (h : Given P F id κ) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, p y := by
  obtain ⟨L, hL, hKL, hlaw⟩ := N1_1.map_pair_eq_compProd h
  have hE : MeasurableSet (toMeasurable P {ω | ¬ p ω})ᶜ := (measurableSet_toMeasurable _ _).compl
  have h1 : ∀ᵐ ω ∂P, ω ∈ (toMeasurable P {ω | ¬ p ω})ᶜ := measure_eq_zero_iff_ae_notMem.1 (by rw [measure_toMeasurable]; exact ae_iff.1 hp)
  have h2 : ∀ᵐ z ∂P.map (fun ω => (F ω, id ω)), z.2 ∈ (toMeasurable P {ω | ¬ p ω})ᶜ :=
    (ae_map_iff (h.1.prodMk h.2.1) (measurable_snd hE)).2 h1
  rw [hlaw] at h2
  filter_upwards [Measure.ae_ae_of_ae_compProd h2, hKL] with x h3 h4
  rw [← h4]
  filter_upwards [h3] with y hy
  by_contra hn
  exact hy (subset_toMeasurable _ _ hn)

/-- An event is null when it is null under almost every conditional law. -/
theorem null_fib (h : Given P F id κ) {E : Set Ω} (hE : NullMeasurableSet E P) (h0 : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, y ∉ E) :
    ∀ᵐ ω ∂P, ω ∉ E := by
  obtain ⟨E', hs, hm, he⟩ := hE.exists_measurable_subset_ae_eq
  have h1 := N1_1.ae_of_given h (E := Prod.snd ⁻¹' E'ᶜ) (measurable_snd hm.compl)
    (h0.mono fun x hx => hx.mono fun y hy hy' => hy (hs hy'))
  filter_upwards [h1, he] with ω h2 h3 h4
  exact h2 (h3.mpr h4)

end Fib

/-! ### The path -/

theorem cut_v (r : Radial) (a : CircleWord) (t : ℝ≥0) (i : (r.atCut a t).Idx) : (r.atCut a t).v i = r.V i.val t := by
  obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel r a t).surjective i
  rw [N21_1Pair.cutLabel_v, N21_1Pair.cutLabel_val]

/-- What is used of almost every field. -/
theorem good_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∃ ε > 0, ∀ᵐ g ∂w.field K,
    Run (w.circular K u) (radialTarget K w u g) ∧ Fusion.valid (fusedAt K w g u) ∧
      N58_1Fin.Clear (w.circular K u) (radialTarget K w u g) ∧ Good (w.circular K u) ε K 0 (radialTarget K w u g) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, hε, hc⟩ := exists_cls (N35_3.circular35 K w hK.1 hw u hu).1
  obtain ⟨hm, hL⟩ := N51_1Fin.Tre.law_rad h35 hK hw hu
  refine ⟨ε, hε, ?_⟩
  have h1 := ae_of_ae_map hm (hL ▸ N58_1Fin.clearStep N58_1Fin.missStep K w hK hw u hu)
  have h2 := ae_of_ae_map hm (hL ▸ ae_good (μ := 0) hK0 hε hc)
  filter_upwards [N51_1Fin.Tre.cut_ae h35 hK hw hu, h1, h2] with g h3 h4 h5
  exact ⟨h3.1, h3.2.1, h4, h5.1⟩

/-- The last chart at `t`, in terms of angles. -/
def Lst (K : ℝ) (w : Word) (u : ℂ) (g : HField) (t : ℝ≥0) : Prop := let r := radialTarget K w u g
  (∀ i, r.gap (w.circular K u) i t ∈ Ioo 0 fullTurn) ∧ (r.spanAt (w.circular K u) t).Nonempty ∧
    ∃ g', Land (closingSegment (fusedAt K w g u) t) (r.W t) g' (closure (cpt '' r.spanAt (w.circular K u) t))

/-- **The disintegration**, with everything that is used of it. -/
theorem kern (hLa : LandStep) (hMa : MarkovStep) (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) :
    ∃ κ, Given (w.field K) (fun g => (radialTarget K w u g).past t) id κ ∧ ∀ᵐ x ∂(w.field K).map fun g => (radialTarget K w u g).past t,
      (∀ N, circleNull N → ∀ᵐ g ∂κ x, Lst K w u g t → (closingSegment (fusedAt K w g u) t).finish ∉ N) ∧
        ∃ W₀ : Angle, ∀ᵐ g ∂κ x, ∀ s ≤ t, (radialTarget K w u g).W s = W₀ s := by
  obtain ⟨-, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  obtain ⟨ε, hε, hM⟩ := hMa h35 K w u hK hw hu
  obtain ⟨κ, hκ, hx⟩ := hM t
  refine ⟨κ, hκ, hx.mono fun x ⟨hp, b, hb, hcut, ⟨W₀, hW⟩, hlaw⟩ => ⟨fun N hN => ?_, W₀, hW.mono fun g hg => hg.2⟩⟩
  have hoff : ∀ i, b.offset i = 0 := fun i => by
    obtain ⟨j, rfl⟩ := hb.sib.lab.surjective i
    rw [hb.sib.lab_offset, N51_1Fin.circ_off]
  by_cases hgap : ∀ i, b.gap i ∈ Ioo 0 fullTurn
  · have h1 := hLa h35 K ε _ b hK hε hb htot hoff hgap (κ x) (fun g => ((radialTarget K w u g).rest t).W) hp hlaw
      (hW.mono fun g hg => hg.1.comp (continuous_const.add continuous_id)) N hN
    filter_upwards [h1, hcut] with g h2 h3 ⟨_, hne, g', hL⟩
    have hbw : (radialTarget K w u g).W t = b.w := by rw [← h3]; rfl
    rw [hbw] at hL
    refine h2 _ g' _ hL fun i => ?_
    subst h3
    have hv := cut_v (radialTarget K w u g) (w.circular K u) t
    have hm : ∀ i j, i ≤ j → ((radialTarget K w u g).atCut (w.circular K u) t).v i ≤ ((radialTarget K w u g).atCut (w.circular K u) t).v j :=
      fun i j hij => by
        have := hb.ord.1 hij
        simp only [CircleWord.gap, hoff] at this; linarith
    have hlen : ((radialTarget K w u g).atCut (w.circular K u) t).data.length = (w.circular K u).data.length := by simp [Radial.atCut]
    have h0 := i.pos
    have hmem : (radialTarget K w u g).V i.val t ∈ closure ((radialTarget K w u g).spanAt (w.circular K u) t) := by
      rw [Radial.spanAt, closure_Ioo (nonempty_Ioo.1 hne).ne]
      constructor
      · have := hm ⟨0, h0⟩ i (Nat.zero_le _); rwa [hv, hv] at this
      · have := hm i ⟨_, Nat.sub_lt h0 one_pos⟩ (Nat.le_sub_one_of_lt i.2); rw [hv, hv] at this
        rwa [← hlen]
    rw [hv]
    exact image_closure_subset_closure_image continuous_cpt (mem_image_of_mem _ hmem)
  · filter_upwards [hcut] with g h3 ⟨h, _⟩
    refine absurd (fun i => ?_) hgap
    subst h3
    obtain ⟨j, rfl⟩ := hb.sib.lab.surjective i
    rw [N35_2Fin.cut_gap hb.sib]; exact h j

/-- **61.2.** -/
theorem statement_of (hCh : ChartStep) (hLa : LandStep) (hMa : MarkovStep) (hNe : NearStep) (hTe : TendStep) (hNu : NullStep)
    (hAc : AccessStep) (hMe : HitMeas) (h35 : Open35_3) : Statement := by
  intro K w u hK hw hu
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨ε, hε, hgood⟩ := good_ae h35 hK hw hu
  have hlen : (w.circular K u).data ≠ [] := by simp [Word.circular]
  have hoff := N51_1Fin.circ_off w K u
  have hiff : ∀ g t, Run (w.circular K u) (radialTarget K w u g) → (lastChart (fusedAt K w g u) t ↔
      0 < t ∧ t < Fusion.time (fusedAt K w g u) ∧ Lst K w u g t) := fun g t hR => by
    have h1 := hCh (closingSegment (fusedAt K w g u) t) ((radialTarget K w u g).W t)
      (cpt '' (radialTarget K w u g).spanAt (w.circular K u) t) (arc_disc hR.whole hR.gen _ _)
    constructor
    · rintro ⟨⟨h2, h3, h4⟩, h5, h6⟩
      exact ⟨h2, h3, h4, h5.of_image, h1.1 h6⟩
    · rintro ⟨h2, h3, h4, h5, h6⟩
      exact ⟨⟨h2, h3, h4⟩, h5.image _, h1.2 h6⟩
  have hlst : ∀ g (q : ℚ), Run (w.circular K u) (radialTarget K w u g) → N58_1Fin.Clear (w.circular K u) (radialTarget K w u g) →
      Good (w.circular K u) ε K 0 (radialTarget K w u g) → Near (w.circular K u) (radialTarget K w u g) (q : ℝ).toNNReal →
        Lst K w u g (q : ℝ).toNNReal := fun g q hR hC hG hN =>
    ⟨hN.2.2.1, hNe _ _ q hlen hoff (fun t => ((N21_1Pair.ordered_cut_iff _ _ _).1 (hG.cut t).ord).1) hR hC hN⟩
  refine ⟨?_, fun q => ?_⟩
  · -- no landing at a visited boundary point
    have key : ∀ q : ℚ, ∀ᵐ g ∂w.field K, ¬ (Near (w.circular K u) (radialTarget K w u g) (q : ℝ).toNNReal ∧
        Hit u (radialTarget K w u g) (Fusion.time (fusedAt K w g u)) (q : ℝ).toNNReal) := fun q => by
      obtain ⟨κ, hκ, hx⟩ := kern hLa hMa h35 hK hw hu (q : ℝ).toNNReal
      refine null_fib hκ (hMe h35 K w u hK hw hu _) ?_
      filter_upwards [hx, ae_fib hκ hgood, ae_fib hκ (hNu h35 K w u hK hw hu (q : ℝ).toNNReal),
        ae_fib hκ (hAc h35 K w u hK hw hu)] with x ⟨h1, W₀, h2⟩ h3 h4 hA
      have h5 := h1 (if circleNull (Acc u ⟨W₀, fun _ => W₀, ⊤⟩ (q : ℝ).toNNReal) then Acc u ⟨W₀, fun _ => W₀, ⊤⟩ (q : ℝ).toNNReal else ∅)
        (by split_ifs with h; exacts [h, by simp [circleNull]])
      filter_upwards [h2, h3, h4, h5, hA] with g g2 ⟨hR, hV, hC, hG⟩ g4 g5 gA ⟨hN, hH⟩
      have hL := hlst g q hR hC hG hN
      have e : Acc u (radialTarget K w u g) (q : ℝ).toNNReal = Acc u ⟨W₀, fun _ => W₀, ⊤⟩ (q : ℝ).toNNReal := acc_congr g2
      have h6 := g4 hN.2.1
      rw [e] at h6
      refine g5 hL ?_
      rw [ite_eq_left h6, ← e]
      obtain ⟨-, -, g', hLd⟩ := hL
      obtain ⟨ψ, hψ, -⟩ := hLd.jump
      exact gA.2 _ hN.2.1 (by
        show (closingSegment (fusedAt K w g u) _).finish ∈ unitCircle
        rw [hψ]; exact cpt_mem _) hH
    filter_upwards [hgood, ae_all_iff.2 key, hAc h35 K w u hK hw hu] with g ⟨hR, hV, hC, hG⟩ hk gA
    obtain ⟨s, hs, hs1, hs2⟩ := hTe _ _ hR
    refine ⟨?_, ?_⟩
    · have hfin : (Fusion.past (fusedAt K w g u)).finish = toH u ((radialTarget K w u g).tip (Fusion.time (fusedAt K w g u))) := by
        show (((radialTarget K w u g).arc _).map (diskToHalf u)).finish = _
        rw [show (((radialTarget K w u g).arc (Fusion.time (fusedAt K w g u))).map (diskToHalf u)).finish = diskToHalf u ((radialTarget K w u g).arc _).finish from
          N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf u hu) _, hR.whole.arc_finish]; rfl
      rw [hfin]
      by_contra hn
      have hfr : toH u ((radialTarget K w u g).tip (Fusion.time (fusedAt K w g u))) ∈ frontier half := by
        rw [N17_2Far.isOpen_half.frontier_eq]
        exact ⟨N49_3Fin.toH_mem hu (N49_3Fin.norm_tip hR.gen _), hn⟩
      obtain ⟨s', hs', h1⟩ := gA.1 hfr
      obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ (max_lt hs hs')
      exact hk q ⟨hs1 _ ((le_max_left _ _).trans_lt hq1) hq2 hq3, h1 _ ((le_max_right _ _).trans_lt hq1) hq2⟩
    · obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ hs
      have hN := hs1 _ hq1 hq2 hq3
      exact ⟨q, (hiff g _ hR).2 ⟨hN.1, hN.2.1, hlst g q hR hC hG hN⟩⟩
  · obtain ⟨κ, hκ, hx⟩ := kern hLa hMa h35 hK hw hu (q : ℝ).toNNReal
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [hx, ae_fib hκ hgood] with x h1 h2 N hN
    filter_upwards [h1.1 N hN, h2] with g h3 h4 h5
    exact h3 ((hiff g _ h4.1).1 h5).2.2

end IGBlueprint.Lib.N61_2Fin
