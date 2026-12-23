import IGBlueprint.Lib.N47_3FinMis

/-!
# Node 47.3: the program of a candidate misses the target

`exists_list`: a dense list of seeds without a given point. `cds_miss`: the curves which are read from the field miss this point.
`cand_miss`: almost surely the slit of an available candidate and the run of a plan at its tip miss a given interior point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N43_1Fin (Basis ratW)

theorem exists_list (x : ℂ) : ∃ q : ℕ → ℂ, denseList hWin q ∧ ∀ n, q n ≠ x := by
  set A : Set ℂ := points hWin ∩ {x}ᶜ with hA
  have hne : Nonempty A := by
    by_cases h : x = Complex.I
    · refine ⟨⟨2 * Complex.I, ?_, fun e => ?_⟩⟩
      · show (0 : ℝ) < (2 * Complex.I).im; simp
      · have e' : 2 * Complex.I = Complex.I := (show 2 * Complex.I = x from e).trans h
        have := congrArg Complex.im e'
        norm_num at this
    · exact ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, fun e => h (show Complex.I = x from e).symm⟩⟩
  set q := TopologicalSpace.denseSeq A
  refine ⟨fun n => q n, ⟨?_, ?_⟩, fun n => (q n).2.2⟩
  · rintro _ ⟨n, rfl⟩; exact (q n).2.1
  · have h1 : points hWin ⊆ closure A := (dense_compl_singleton x).open_subset_closure_inter hWin.isOpen
    refine h1.trans (closure_minimal (fun y hy => ?_) isClosed_closure)
    have h2 := TopologicalSpace.denseRange_denseSeq A ⟨y, hy⟩
    have h3 := image_closure_subset_closure_image (continuous_subtype_val (p := (· ∈ A))) (mem_image_of_mem Subtype.val h2)
    rwa [← range_comp] at h3

/-- **The curves of the field miss a given point.** -/
theorem cds_miss {ι : Type} [Countable ι] {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {q : ℕ → ℂ} {x : ℂ} (hx : ∀ n, q n ≠ x)
    {w : ι → Window × Window} (hw : Basis (points hWin) w) (θ : ℝ) :
    ∀ᵐ g ∂b.law, ∀ p : Ix q w, pt x ∉ (cds k θ q w g p).trace := by
  refine ae_all_iff.2 fun p => ?_
  exact N36_2Fin.polar_ae hk N43_1Fin.half_greenian.1 (N25_6Fin.mean_spec hb).1 (hw.pair p.1.2) p.2 (hx _) θ

variable {k : ℝ} {b : Steps} {v V : BoundaryPlan} {x : ℂ}

/-- **A program misses a given point.** -/
theorem base_miss (hk : flowing k) (hb : b.valid) (hu : v.valid) (ha : b.permits k v) (hx : x ∈ H) :
    ∀ᵐ g ∂b.law, ∀ n, pt x ∉ (Outward.atStage k b v g n).state.past.trace := by
  obtain ⟨q, hq, hqx⟩ := exists_list x
  have hw := N43_1Fin.ratW_basis (points hWin)
  have h1 : ∀ᵐ g ∂b.law, ∀ i ∈ v, ∀ p : Ix q (ratW (points hWin)), pt x ∉ (cds k i.θ q (ratW (points hWin)) g p).trace := by
    refine (ae_ball_iff (S := {i | i ∈ v}) (List.finite_toSet v).countable).2 fun i _ => cds_miss hk hb hqx hw i.θ
  have h2 : ∀ᵐ g ∂b.law, ∀ (n : ℕ) (T : ℚ), ∀ i ∈ v, 0 < rt T → Act k v i (rt T) (Outward.atStage k b v g n) →
      Fol half (piece k i (rt T) (Outward.atStage k b v g n)).run (cds k i.θ q (ratW (points hWin)) g) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun T => (ae_ball_iff (S := {i | i ∈ v}) (List.finite_toSet v).countable).2 fun i _ => ?_
    by_cases hT : 0 < rt T
    · exact (act_fol hk (shortHelpers hk) (IGBlueprint.Lib.N47_2Fin.Pie.planeVersion hk) hb hu ha hq hw hT n i).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hT
  filter_upwards [h1, h2, ae_path hk hb hu ha] with g g1 g2 hP n hn
  have hG : Geo (id : SphereMap) (Curve.const (realPt 0)) := by rw [N7_3Fin.realPt_zero]; exact geo_id
  refine miss_run hk hP hG (x := pt x) ⟨x, hx, rfl⟩ (fun h => ?_) (R := fun θ => cds k θ q (ratW (points hWin)) g) g1
    (fun n i T hT hA => ?_) n _ hn rfl
  · exact real_not_half ⟨x, hx, const_eq h⟩
  · rw [const_trace, N1_1.map_id]
    exact g2 n T i (List.mem_of_getElem? hA.2.1) hT hA

variable {P : Measure HField} [IsProbabilityMeasure P] {u : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- **The program at the tip of a slit misses a given point off the slit.** -/
theorem slit_miss (hk : flowing k) (hv : V.valid) (hb : b.valid) (hI : Inv b.law k b u c n d Φ γ) [IsProbabilityMeasure b.law]
    (hG : ∀ᵐ ω ∂b.law, (c ω).state.done = false → ((c ω).stepMean k).permits k V)
    (hL : ∀ᵐ ω ∂b.law, Lifted k (c ω) ω) (hx : x ∈ H) :
    ∀ᵐ ω ∂b.law, (c ω).state.done = false → pt x ∉ (c ω).state.past.trace → ∀ m,
      ∀ p ∈ (runOf k (after V (c ω).log) (c ω) m).state.past.trace, (c ω).state.chart p ≠ pt x := by
  obtain ⟨q, hq, hqx⟩ := exists_list x
  have hw := N43_1Fin.ratW_basis (points hWin)
  have h1 : ∀ᵐ g ∂b.law, ∀ i ∈ V, ∀ p : Ix q (ratW (points hWin)), pt x ∉ (cds k i.θ q (ratW (points hWin)) g p).trace :=
    (ae_ball_iff (S := {i | i ∈ V}) (List.finite_toSet V).countable).2 fun i _ => cds_miss hk hb hqx hw i.θ
  have h2 : ∀ᵐ ω ∂b.law, ∀ (m : ℕ) (T : ℚ), ∀ i ∈ V, 0 < rt T → (c ω).state.done = false → Act k V i (rt T) (runL k V (c ω) m) →
      Fol (half \ (c ω).state.past.trace) (far k V i (rt T) m (c ω)).run (cds k i.θ q (ratW (points hWin)) ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun T => (ae_ball_iff (S := {i | i ∈ V}) (List.finite_toSet V).countable).2 fun i _ => ?_
    by_cases hT : 0 < rt T
    · exact (slit_fol hk (shortHelpers hk) (IGBlueprint.Lib.N47_2Fin.Pie.planeVersion hk) hv hI hG hL hT hq hw n).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hT
  filter_upwards [h1, h2, inv_pathL hk hv hI hG, hI.same, hI.sst] with ω g1 g2 hP g3 g4 hd hx' m p hp
  have hgeo : Geo (c ω).state.chart (c ω).state.past := by
    rw [g3.f, g3.q]; exact (g4.conf (g3.done.symm.trans hd)).1.geo
  refine miss_run hk (hP hd) hgeo (x := pt x) ⟨x, hx, rfl⟩ hx' (R := fun θ => cds k θ q (ratW (points hWin)) ω) (fun i hi => ?_)
    (fun n i T hT hA => ?_) m p hp
  · obtain ⟨j, hj, rfl⟩ := mem_after hi; exact g1 j hj
  · have hidx := hA.2.1
    rw [after_get] at hidx
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hidx
    exact g2 n T j (List.mem_of_getElem? hj) hT hd ⟨hA.1, hj, hA.2.2⟩

/-- **The slit of an available candidate and the run of a plan at its tip miss a given interior point.** -/
theorem cand_miss {K : ℝ} {w : Word} {d : Candidate} (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid)
    (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) (hx : x ∈ H) :
    ∀ᵐ g ∂w.field K, d.available K w g → pt x ∉ (d.slit K w g).state.past.trace ∧ ∀ m,
      ∀ p ∈ (runOf (dual K) (after V (d.slit K w g).log) (d.slit K w g) m).state.past.trace, (d.slit K w g).state.chart p ≠ pt x := by
  have hk := dual_flowing hK
  have hb := cb_valid d K w
  have := prob_law hk hb
  have ha := profile_permits hK hw hd (plan_angles hd)
  have hu := hd.2.2.1.1
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hP := ae_path hk hb hu ha
  have h1 := base_miss hk hb hu ha hx
  have h2 := slit_miss hk hV hb hI (slit_permitsV hK hw hd hV hVa) (by
    filter_upwards [hP] with g hg
    have e := result_eq hk hu.2.2 hg
    exact e.symm ▸ lifted_path hg _) hx
  filter_upwards [slit_ae hK hw hd h1, slit_ae hK hw hd h2, slit_ae hK hw hd (slit_state hK hw hd)] with g a1 a2 a3 ha
  have hl := live_of_available (K := K) (w := w) a3 ha
  have h3 : pt x ∉ (d.slit K w g).state.past.trace := a1 _
  exact ⟨h3, a2 hl h3⟩

end IGBlueprint.Lib.N47_3Fin
