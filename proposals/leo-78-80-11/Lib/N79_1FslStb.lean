import IGBlueprint.Lib.N79_1FslBnd
import IGBlueprint.Lib.N79_1FslMon
import IGBlueprint.Lib.N79_1FcvAsm
import IGBlueprint.Lib.N79_1FbiArc
import IGBlueprint.Lib.N29_6FinBank

/-!
# Node 79.1, second line: `StubStep`

A prime end of the free arc flows back to a point of the circle at the time 0, in a strictly increasing way (`free_zero`). The circle of the disc is the boundary of the stub, and on
each of the two banks of the stub the first line is one-to-one (29.6, `face_inj`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fbi
open IGBlueprint.Lib.N29_6Fin (face off exists_bank Long cis_w)
open IGBlueprint.Lib.N28_1Fin (GoodPlane cis_add_turn)

/-- On an open bank the line is one-to-one. -/
theorem face_inj {e : PlaneRay} (h : GoodPlane e) {t : ℝ} {s : Side} (hs : Long e t s) :
    ∀ x ∈ Ioo (0 : ℝ) 1, (∃ z ∈ e.trace t, face e t s x = pt z) ∧ ∀ y ∈ Ioo (0 : ℝ) 1, face e t s x = face e t s y → x = y := by
  obtain ⟨T, hB⟩ := exists_bank h hs
  have key : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, x < y → face e t s x ≠ face e t s y := fun x hx y hy hxy he => by
    rw [hB.val x hx, hB.val y hy] at he
    exact hB.last x hx _ (hB.mono hx hy hxy) (hB.le y hy) (OnePoint.coe_injective he).symm
  refine fun x hx => ⟨⟨_, mem_insert_of_mem _ ⟨T x, hB.le x hx, rfl⟩, hB.val x hx⟩, fun y hy he => ?_⟩
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd he (key x hx y hy h1)
  · exact h1
  · exact absurd he.symm (key y hy x hx h1)

/-- The points of the circle, counted from the last closing point, on the banks. -/
theorem face_of {e : PlaneRay} {s : Side} {x q : ℝ} (n : ℤ) (h : off e 1 s x = q - e.X 1 + 2 * π * n) : face e 1 s x = e.inv 1 (cpt (e.v 1 + q)) := by
  unfold face cpt
  congr 2
  rw [h, show q - e.X 1 + 2 * π * n - e.U 1 = -e.U 1 + (q - e.X 1) + 2 * π * n by ring, cis_add_turn, N29_6Fin.cis_add, ← cis_w, ← N29_6Fin.cis_add]
  congr 1
  unfold PlaneRay.v; ring

/-- **The free arc at the time 0.** -/
theorem free_zero {r : Radial} {w v α β : ℝ} (h : Marked r (forceWord w v α β)) (hg : ∀ t, diskGenerated r.W t) (t : ℝ≥0) :
    ∃ Q : ℝ → ℝ, StrictMonoOn Q (Ioo (r.V 0 t) (r.V 2 t + 2 * π)) ∧ ∀ θ ∈ Ioo (r.V 0 t) (r.V 2 t + 2 * π), Q θ ∈ Ioo 0 (2 * π) ∧
      r.inv t (cis θ) = cis (v + Q θ) ∧ (θ < r.V 1 t → Q θ < w - v) ∧ (r.V 1 t < θ → w - v < Q θ) := by
  have hW : Continuous r.W := h.1.1
  have hw : r.W 0 = v := h.2.2.1
  have h0 : ∀ θ : ℝ, ∃ Θ : ℝ → ℝ, θ ∈ Ioo (r.V 0 t) (r.V 2 t + 2 * π) → Back r.W 0 t Θ ∧ Θ t = θ := fun θ => by
    by_cases hθ : θ ∈ Ioo (r.V 0 t) (r.V 2 t + 2 * π)
    · obtain ⟨Θ, h1⟩ := arc_back h hθ
      exact ⟨Θ, fun _ => h1⟩
    · exact ⟨fun _ => 0, fun h => absurd h hθ⟩
  choose Θ hΘ using h0
  obtain ⟨hF1, v1⟩ := force1 h
  have hm : (0 : ℝ≥0) ∈ Icc 0 t := ⟨le_rfl, zero_le⟩
  refine ⟨fun θ => Θ θ 0 - v, fun x hx y hy hxy => ?_, fun θ hθ => ?_⟩
  · obtain ⟨a1, a2⟩ := hΘ x hx
    obtain ⟨b1, b2⟩ := hΘ y hy
    have h1 := apart a1 b1 (by rw [a2, b2]; exact hxy) 0 ⟨by simp, t.coe_nonneg⟩
    rw [a2, b2] at h1
    show Θ x 0 - v < Θ y 0 - v
    linarith
  · obtain ⟨a1, a2⟩ := hΘ θ hθ
    have g := gap_at a1
    rw [hw, NNReal.coe_zero] at g
    refine ⟨g, ?_, fun hl => ?_, fun hl => ?_⟩
    · have l1 := lim_start a1 (hW.comp continuous_real_toNNReal).continuousOn
      rw [a2] at l1
      have l2 : Tendsto (radialInv r.W t) (𝓝[D] cis θ) (𝓝 (radialInv r.W t (cis θ))) :=
        ((hg t).1 _ (RadSew.mem_closure_D_cis θ)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
      have : (𝓝[D] cis θ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (RadSew.mem_closure_D_cis θ)
      show radialInv r.W t (cis θ) = _
      rw [tendsto_nhds_unique l2 l1, add_sub_cancel]
    · have k := keep_lt hW hF1 a1 (by rw [a2]; linarith) 0 hm
      rw [a2, v1, NNReal.coe_zero] at k
      show Θ θ 0 - v < _
      linarith
    · have k := keep_gt hW hF1 a1 (by rw [a2]; linarith) 0 hm
      rw [a2, v1, NNReal.coe_zero] at k
      show _ < Θ θ 0 - v
      linarith

variable {p : PairParameters} {v : ℝ} {k : Smp p}

theorem chart_circle (q : ℝ) : chart p v k (cis (v + q)) = value ((one p k).inv 1 (cpt ((one p k).v 1 + q))) := by
  show value ((one p k).inv 1 (pt (cis (rot p v k) * cis (v + q)))) = _
  rw [← N29_6Fin.cis_add, show rot p v k + (v + q) = (one p k).v 1 + q by unfold rot; ring]; rfl

/-- **The first line on the free arc.** -/
theorem stub_arc (h1 : GoodPlane (one p k)) {r : Radial} (hC : Carries p v k r) (t : ℝ≥0) {θ : ℝ} (hθ : θ ∈ Ioo (r.V 0 t) (r.V 2 t + 2 * π))
    (hne : θ ≠ r.V 1 t) : ∃ R > 0, (∀ y ∈ Ioo (-R) R, chart p v k (r.inv t (cis (θ + y))) ∈ (one p k).trace 1) ∧
      InjOn (fun y : ℝ => chart p v k (r.inv t (cis (θ + y)))) (Ioo (-R) R) := by
  obtain ⟨Q, hQ, hQ'⟩ := free_zero hC.marked hC.gen t
  have hX : (one p k).X 1 ∈ Ioo 0 (2 * π) := hC.mem
  have hX2 : 0 < 2 * π - (one p k).X 1 := by linarith [hX.2]
  simp only [add_sub_cancel_left] at hQ'
  -- on one side of the middle mark
  have key : ∀ (s : Side) (x : ℝ → ℝ) (n : ℤ) (R : ℝ), 0 < R → (∀ y ∈ Ioo (-R) R, θ + y ∈ Ioo (r.V 0 t) (r.V 2 t + 2 * π)) →
      Function.Injective x → (∀ y ∈ Ioo (-R) R, x (Q (θ + y)) ∈ Ioo (0 : ℝ) 1) → (∀ q, off (one p k) 1 s (x q) = q - (one p k).X 1 + 2 * π * n) →
      (∀ y ∈ Ioo (-R) R, chart p v k (r.inv t (cis (θ + y))) ∈ (one p k).trace 1) ∧
        InjOn (fun y : ℝ => chart p v k (r.inv t (cis (θ + y)))) (Ioo (-R) R) := fun s x n R hR hm hx hx1 ho => by
    have hF := face_inj h1 (N29_6Fin.long_of_mem hX s)
    have hv : ∀ y ∈ Ioo (-R) R, chart p v k (r.inv t (cis (θ + y))) = value (face (one p k) 1 s (x (Q (θ + y)))) := fun y hy => by
      rw [(hQ' _ (hm y hy)).2.1, chart_circle, face_of n (ho _)]
    refine ⟨fun y hy => ?_, fun y hy z hz he => ?_⟩
    · obtain ⟨⟨w, hw, hw'⟩, -⟩ := hF _ (hx1 y hy)
      rw [hv y hy, hw']; exact hw
    · simp only [hv y hy, hv z hz] at he
      obtain ⟨⟨a, -, ha⟩, hi⟩ := hF _ (hx1 y hy)
      obtain ⟨⟨b, -, hb⟩, -⟩ := hF _ (hx1 z hz)
      have h3 := hi _ (hx1 z hz) (by rw [ha, hb] at he ⊢; exact congrArg pt he)
      have h4 := hQ.injOn (hm y hy) (hm z hz) (hx h3)
      linarith
  have d1 : 0 < θ - r.V 0 t := by linarith [hθ.1]
  have d2 : 0 < r.V 2 t + 2 * π - θ := by linarith [hθ.2]
  have hsub : ∀ R, R ≤ θ - r.V 0 t → R ≤ r.V 2 t + 2 * π - θ → ∀ y ∈ Ioo (-R) R, θ + y ∈ Ioo (r.V 0 t) (r.V 2 t + 2 * π) := fun R a b y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rcases lt_or_gt_of_ne hne with hl | hl
  · have d3 : 0 < r.V 1 t - θ := by linarith
    set R := min (r.V 1 t - θ) (min (θ - r.V 0 t) (r.V 2 t + 2 * π - θ))
    have m0 := hsub R ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨R, lt_min d3 (lt_min d1 d2), key .left (fun q => q / (one p k).X 1) 1 R (lt_min d3 (lt_min d1 d2)) m0 (fun a b hab => ?_) (fun y hy => ?_) fun q => ?_⟩
    · exact (div_left_inj' hX.1.ne').1 hab
    · obtain ⟨a1, -, a2, -⟩ := hQ' _ (m0 y hy)
      have a2 : Q (θ + y) < (one p k).X 1 := a2 (by linarith [hy.2, min_le_left (r.V 1 t - θ) (min (θ - r.V 0 t) (r.V 2 t + 2 * π - θ))])
      exact ⟨div_pos a1.1 hX.1, (div_lt_one hX.1).2 a2⟩
    · simp only [off, Side.select, ite_true, sub_zero]
      rw [div_mul_cancel₀ _ hX.1.ne']; push_cast; ring
  · have d3 : 0 < θ - r.V 1 t := by linarith
    set R := min (θ - r.V 1 t) (min (θ - r.V 0 t) (r.V 2 t + 2 * π - θ))
    have m0 := hsub R ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨R, lt_min d3 (lt_min d1 d2), key .right (fun q => (2 * π - q) / (2 * π - (one p k).X 1)) 0 R (lt_min d3 (lt_min d1 d2)) m0 (fun a b hab => ?_) (fun y hy => ?_)
      fun q => ?_⟩
    · have := (div_left_inj' hX2.ne').1 hab
      linarith
    · obtain ⟨a1, -, -, a2⟩ := hQ' _ (m0 y hy)
      have a2 : (one p k).X 1 < Q (θ + y) := a2 (by linarith [hy.1, min_le_left (θ - r.V 1 t) (min (θ - r.V 0 t) (r.V 2 t + 2 * π - θ))])
      exact ⟨div_pos (by linarith [a1.2]) hX2, (div_lt_one hX2).2 (by linarith)⟩
    · simp only [off, Side.select, reduceCtorEq, ite_false]
      rw [show (2 * π - q) / (2 * π - (one p k).X 1) * ((one p k).X 1 - 2 * π) = -((2 * π - q) / (2 * π - (one p k).X 1) * (2 * π - (one p k).X 1)) by ring,
        div_mul_cancel₀ _ hX2.ne']
      push_cast; ring

/-- The chart carries the domain of the path into what is left of the plane. -/
theorem hull_maps {Y : Smp p → Radial} {t : ℝ≥0} (h : Hull p v Y k t) : MapsTo (chart p v k) ((Y k).dom t \ {0}) (rest p v Y t k) := fun z hz hn => by
  have h1 : chart p v k z ∈ pt ⁻¹' unboundedComp ((one p k).trace 1 ∪ (two p k).trace (clk p v Y k t)) := h ▸ mem_image_of_mem _ hz
  exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem pt hn)

/-- **`StubStep`, in its exact words.** -/
theorem stubStep : StubStep := by
  intro p hp v Y _ hY hH
  filter_upwards [hY, hH, N79_1Fcv.ae_sheet hp] with k hk hh hf t ht N i c _ hB θ hθ hne
  obtain ⟨R, hR, h1, h2⟩ := stub_arc hf.1.good hk t hθ hne
  exact same_of_bank hf.1.gen hk.marked.1.1 (hk.gen t) (hull_maps (hh t ht)) hB (fun z hz hn => hn (Or.inl hz)) hR h1 h2

end IGBlueprint.Lib.N79_1Fsl
