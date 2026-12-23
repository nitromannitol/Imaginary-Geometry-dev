import IGBlueprint.Lib.N80_5FinLchFrc
import IGBlueprint.Lib.N80_5FinApf

/-!
# Node 80.5, `LiftChoice`: the listed cuts are grown from each other

`pair_ae`: a null measurable relation which holds almost surely under the law `K (F ω)` holds almost surely between `F` and `G` (`Given P F G K`).
`listed_grown`: almost surely each listed cut is grown in one step from each listed cut with a larger index (79.1 and `Given … growthLaw`).
`times_low`: the times of the listed cuts go to `-∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinLch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
open IGBlueprint.Lib.N80_5FinStb (Fib grows79 meas_cut)

section
variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}

/-- **A relation between a variable and the variable with the given conditional law.** -/
theorem pair_ae [IsFiniteMeasure P] (hF : Measurable F) (hG : Measurable G) (hK : Given P F G K) {R : X → Y → Prop}
    (hR : NullMeasurableSet {z : X × Y | R z.1 z.2} (P.map fun ω => (F ω, G ω))) (h : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, R x y) : ∀ᵐ ω ∂P, R (F ω) (G ω) := by
  obtain ⟨-, -, hKm, hKp, joint⟩ := hK
  set κ : Kernel X Y := ⟨hKm.mk K, hKm.measurable_mk⟩ with hκ
  have hκe : ∀ᵐ x ∂P.map F, K x = κ x := hKm.ae_eq_mk
  set S : Set X := {x | IsProbabilityMeasure (κ x)} with hS
  have hSm : MeasurableSet S := by
    have : S = {x | κ x univ = 1} := by ext x; exact isProbabilityMeasure_iff
    rw [this]; exact measurableSet_eq_fun (κ.measurable_coe MeasurableSet.univ) measurable_const
  by_cases hY : Nonempty Y
  swap
  · have : IsEmpty Y := not_nonempty_iff.1 hY
    exact Eventually.of_forall fun ω => (this.false (G ω)).elim
  obtain ⟨y0⟩ := hY
  set κ' : Kernel X Y := Kernel.piecewise hSm κ (Kernel.const X (Measure.dirac y0)) with hκ'
  have hp' : IsMarkovKernel κ' := ⟨fun x => by
    rw [hκ', Kernel.piecewise_apply]
    split_ifs with hx
    · exact hx
    · rw [Kernel.const_apply]; infer_instance⟩
  have he : ∀ᵐ x ∂P.map F, K x = κ' x := by
    filter_upwards [hκe, hKp] with x h1 h2
    have : x ∈ S := by show IsProbabilityMeasure (κ x); rw [← h1]; exact h2
    rw [hκ', Kernel.piecewise_apply, ite_eq_left this, h1]
  have hfin : IsFiniteMeasure (P.map F) := Measure.isFiniteMeasure_map _ _
  have hlaw : P.map (fun ω => (F ω, G ω)) = P.map F ⊗ₘ κ' := by
    refine (Measure.ext_prod (fun {A B} hA hB => ?_))
    rw [Measure.map_apply (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    show P {ω | F ω ∈ A ∧ G ω ∈ B} = _
    rw [joint A B hA hB, Measure.restrict_map hF hA, lintegral_map (κ'.measurable_coe hB) hF]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_of_ae_map hF.aemeasurable he)] with ω h1
    rw [h1]
  have h2 : ∀ᵐ z ∂P.map (fun ω => (F ω, G ω)), R z.1 z.2 := by
    obtain ⟨B, hBsub, hBm, hB⟩ := hR.compl.exists_measurable_subset_ae_eq
    rw [ae_iff]
    refine (measure_congr hB).symm.trans ?_
    rw [hlaw, Measure.compProd_apply hBm, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hBm)]
    filter_upwards [h, he] with x h1 h2
    rw [← h2]
    exact measure_mono_null (fun y hy => hBsub hy) (ae_iff.1 h1)
  exact ae_of_ae_map (hF.prodMk hG).aemeasurable h2

end

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {P : Measure (markedHistory M)}

theorem grown_of {I J : AnnularCut} (h : Piece.Grown I J) : Grown I J := by
  obtain ⟨A, ⟨h1, h2, -, h3⟩, h4⟩ := h
  exact ⟨A, _, h1, h2, h3, h4⟩

/-- **Each listed cut is grown from each listed cut with a larger index.** -/
theorem listed_grown (F : Fib p M s P) (hp : p.good) (h79 : N79_1)
    (hG : ∀ i n, i < n → Given P (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i))) :
    ∀ᵐ x ∂P, ∀ i n, i < n → Grown (x.1 n) (x.1 i) := by
  have := F.prob
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => eventually_imp_distrib_left.2 fun hin => ?_
  have h1 : ∀ᵐ x ∂P, Piece.Grown (x.1 n) (x.1 i) := by
    refine pair_ae (R := Piece.Grown) (meas_cut n) (meas_cut i) (hG i n hin)
      (N80_5FinApf.null_joint _ inferInstance M (N80_5FinApf.ae_pair (meas_cut n) (meas_cut i) (R := fun J => J.marked ∧ J.outer = M)
        ((F.law n).mono fun J hJ => ⟨hJ.1.1, hJ.2.1⟩))) ?_
    have hs : 0 < s i := by
      obtain ⟨x, hx⟩ := F.good.exists
      exact (hx i).2.2.1 ▸ (hx i).1.1.2.2.2.1
    filter_upwards [F.law n] with J hJ
    have hg := grows79 hp h79 hJ.1 (s i) (hJ.2.2.1 ▸ ⟨hs, F.mono hin⟩)
    have : StandardBorelSpace AnnularCut := IGBlueprint.Root80_5.cut_standard
    have := N80_5FinStb.gaussian_prob p hJ.1.1
    refine N79_1Image.ae_map_of_standard hg.1 (hg.2.1.mono fun h hh => ?_)
    obtain ⟨A, hA, hc⟩ := hh
    refine ⟨A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, ?_⟩
    rw [hc.2.2.1]; exact hc
  exact h1.mono fun x h => grown_of h

/-- **The times of the listed cuts go to `-∞`.** -/
theorem times_low {x : markedHistory M} (h0 : ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M) (hp : ∀ n, 0 < n → (x.1 n).stub.Prefix (x.1 0).stub)
    (hU : (⋃ n, (x.1 n).region) = M.region \ {pt 0}) (t : ℝ) : ∃ n, (x.1 n).time ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, hs⟩ := N80_5FinStb.marked_ray (h0 0).1
  have hst : ∀ n, (x.1 n).stub = e.prefixTo (x.1 n).time := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hs
    · exact (N80_5FinStb.stub_on (h0 n).1 he (hs ▸ hp n hn)).2
  obtain ⟨u, hu, hne⟩ := N80_5FinClk.exists_ne he (show t - 1 < t by linarith)
  have hf : ∀ n, pt (e.η u) ∈ (x.1 n).fill := fun n h => by
    refine connectedComponentIn_subset _ _ h ?_
    rw [hst n, N27_1.PrefixState.trace_prefixTo he]
    exact ⟨e.η u, Or.inr ⟨u, hu.2.le.trans (hcon n).le, rfl⟩, rfl⟩
  have h1 : pt (e.η u) ∈ M.region \ {pt 0} :=
    ⟨by rw [← (h0 0).2]; exact (h0 0).1.2.1 (hf 0), fun h => hne (OnePoint.coe_injective h)⟩
  rw [← hU] at h1
  obtain ⟨n, hn⟩ := mem_iUnion.1 h1
  exact hn.2 (hf n)

end IGBlueprint.Lib.N80_5FinLch
