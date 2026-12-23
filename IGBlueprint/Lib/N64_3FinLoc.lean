import IGBlueprint.Lib.N64_3FinRay

/-!
# Node 64.3, the step `LocalStep`

The codes of the root ray in the windows of the chart go to the codes of the parent ray. So the parent ray up to its exit `T n` from a
growing list of windows is the image of a late piece of the root ray. The image of the landing point is in the half-plane; so the times `T n`
stay away from the end of the parent ray, and at a limit time the parent ray is the image of the closed root ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_4Fin (Phys trk_live trk_compact ae_reads)
open IGBlueprint.Lib.N25_6Fin (Alive tendsto_of_lands)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {X : ℝ → ℂ} {v : ℂ} {L : Set ℝ} {q : Sph}

/-- **The curve up to a time is continuous in the time.** -/
theorem crv_cont (t : Tr X v L q) {T : ℝ} (hT : T ∈ L) (x : Trk X v T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S ∈ L, |S - T| < δ → ∀ y : Trk X v S, dist y.crv x.crv < ε := by
  have h1 : ContinuousAt (fun s => pt (X s)) T :=
    OnePoint.continuous_coe.continuousAt.comp ((t.path.cont T hT).continuousAt (t.path.op.mem_nhds hT))
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 (ε / (2 * π)) (by positivity)
  have h3 : ∀ {A B : ℝ}, |A - T| < δ → |B - T| < δ → ∀ a : Trk X v A, ∀ b : Trk X v B, A ≤ B → dist a.crv b.crv < ε :=
    fun {A B} hA hB a b hAB => by
      have h4 := dist_crv b hAB (ε := ε / π) (by positivity) fun s hs => by
        have hs' : |s - T| < δ := abs_lt.2 ⟨by linarith [(abs_lt.1 hA).1, hs.1], by linarith [(abs_lt.1 hB).2, hs.2]⟩
        have a1 := h2 (show dist s T < δ from hs')
        have a2 := h2 (show dist A T < δ from hA)
        refine (dist_triangle_right _ _ (pt (X T))).trans ((add_le_add a1.le a2.le).trans (le_of_eq ?_))
        field_simp; ring
      refine lt_of_le_of_lt h4 ?_
      rw [show π / 2 * (ε / π) = ε / 2 by field_simp]
      linarith
  refine ⟨δ, hδ, fun S hS hST y => ?_⟩
  have h0 : |T - T| < δ := by rwa [sub_self, abs_zero]
  rcases le_total S T with h | h
  · exact h3 hST h0 y x h
  · rw [dist_comm]; exact h3 h0 hST x y h

/-- **Curves up to times which stay in a compact set of live times** have only such limits. -/
theorem crv_limit_mem (t : Tr X v L q) {a c : ℝ} (ha : a ∈ L) {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, T n ∈ Icc c a) (x : ∀ n, Trk X v (T n))
    {Q : Curve} (hQ : Tendsto (fun n => (x n).crv) atTop (𝓝 Q)) : ∃ S ∈ L, ∃ y : Trk X v S, Q = y.crv := by
  obtain ⟨S, hS, φ, hφ, h1⟩ := isCompact_Icc.tendsto_subseq' hT.frequently
  have hSL : S ∈ L := t.down a ha S hS.2
  refine ⟨S, hSL, t.trk S hSL, tendsto_nhds_unique (hQ.comp hφ.tendsto_atTop) ?_⟩
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h2⟩ := crv_cont t hSL (t.trk S hSL) hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 δ hδ
  obtain ⟨M, hM⟩ := eventually_atTop.1 hT
  refine ⟨max N M, fun n hn => h2 _ (t.down a ha _ (hM _ ?_).2) (hN n ((le_max_left _ _).trans hn.le)) (x _)⟩
  exact ((le_max_right N M).trans hn.le).trans (hφ.id_le n)

/-- **A ray up to a live time is a strict start of a coded stage.** -/
theorem strict_stage {k θ : ℝ} {b : Steps} {h : HField} (hv : v ∈ H) (hG : Good k θ b v h) {S : ℝ} (hS : S ∈ Lv k θ b v h)
    (y : Trk (Xr k θ b v h) v S) : ∃ i, y.crv.StrictPrefix (Ray.geometry hWin v (halfRay k θ b v h) i) := by
  obtain ⟨q, t⟩ := hG.tr hv
  have hf := hG.1.1
  obtain ⟨c1, -, c3⟩ := t.run hS
  -- the ray leaves the compact piece
  have hC : IsClosed (pt '' insert v (Xr k θ b v h '' Iic S)) := (c1.image OnePoint.continuous_coe).isClosed
  have hqC : q ∉ pt '' insert v (Xr k θ b v h '' Iic S) := fun hq => by
    have h1 := t.fr
    rw [show frontier (half : Set Sph) = closure half \ half from
      IsOpen.frontier_eq (OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H)] at h1
    exact h1.2 (image_mono c3 hq)
  obtain ⟨a, ha, h2⟩ := (mem_late t.path.ne).1 (t.lim (hC.isOpen_compl.mem_nhds hqC))
  obtain ⟨n, hn⟩ := ha
  have hmono : StrictMono (Ray.endTime (around hWin v) (halfRay k θ b v h)) := strictMono_nat_of_lt_succ hf.walks.strict
  obtain ⟨m, hm⟩ := hS
  set i := max m (n + 1)
  have hSi : S ≤ Ray.endTime (around hWin v) (halfRay k θ b v h) i := hm.trans (hmono.monotone (le_max_left _ _))
  have hai : a < Ray.endTime (around hWin v) (halfRay k θ b v h) i :=
    (le_trans hn (hmono.monotone n.le_succ)).lt_of_ne (fun e => absurd (hmono (Nat.lt_succ_self n)) (by
      have : a ≤ _ := hn
      rw [e] at this; exact not_lt.2 this)) |>.trans_le (hmono.monotone (le_max_right _ _))
  obtain ⟨z, hz⟩ := trk_fine hf i
  refine ⟨i, ?_, fun e => ?_⟩
  · rw [hz]; exact z.pre hSi
  · have h3 := h2 ⟨⟨i, le_rfl⟩, hai⟩
    refine h3 ?_
    have h4 : pt (Xr k θ b v h (Ray.endTime (around hWin v) (halfRay k θ b v h) i)) = z.crv.finish := (crv_finish z).symm
    show pt _ ∈ _
    rw [h4, ← hz, ← e, ← Trk.trace_crv y]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

end IGBlueprint.Lib.N64_3Fin
