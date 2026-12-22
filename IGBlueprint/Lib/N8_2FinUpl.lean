import IGBlueprint.Lib.N8_2FinUp

/-!
# Node 8.2: the first pass, conclusion

`up_low`: the values of the double pass from a state whose left total is `-2 - w₀` are at most the lower
limit of the values from the same state with one more remote mark of weight `2 w₀`, with one more piece in
each pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts pushed loc)
open IGBlueprint.Lib.N6_3Fin (Miss)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k w₀ : ℝ}

/-- A path of a piece that dies stays in a ball. -/
theorem miss_far {a : Stage} (hg : a.generated) (hl : a.life ≠ ⊤) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᶠ j in atTop, a.path ∈ Miss (outB (R j)) := by
  obtain ⟨N, hN⟩ := N8_4Fin.bounded_stage hg hl
  filter_upwards [hR.eventually_gt_atTop N] with j hj
  refine Set.disjoint_left.2 fun p hp hpU => ?_
  rw [N9_2Path.trace_path hg] at hp
  obtain ⟨s, -, rfl⟩ := hp
  have key : ∀ r, pt (a.η r) ∉ outB (R j) := fun r hr => by
    rcases hr with h1 | h1
    · exact OnePoint.coe_ne_infty _ h1
    · have h2 : value (pt (a.η r)) = a.η r := rfl
      rw [h2] at h1
      linarith [hN r]
  unfold Stage.fromTime Stage.endPoint at hpU
  split_ifs at hpU with h1
  · exact key _ hpU
  · exact key _ hpU

/-- **The first pass.** -/
theorem up_low (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ u : Wall, u.valid → Dbl k .right u)
    (hw : 0 < w₀) {g : Curve → ℝ≥0∞} (hg : Continuous g) (hU : UC g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, g c ≤ M) (m : ℕ) {u : Wall} (n : ℕ) : ∀ (us : ℕ → Wall) (X : ℕ → St) (x : St) (Y : ℕ → ℝ),
      Rm k (2 * w₀) x X Y → (∀ j, Inv k .left (us j) (X j)) → Inv k .left u x →
      x.2.1.total .left = -2 - w₀ →
      (∀ j, gd k .left (Ψ k .left g (m + 1) (us j)) (GG k .left g (m + 1) (us j)) (fun _ => True) (n + 1)
        (X j)) → gd k .left (Ψ k .left g m u) (GG k .left g m u) (fun _ => True) n x →
      val k .left (Ψ k .left g m u) n x ≤
        liminf (fun j => val k .left (Ψ k .left g (m + 1) (us j)) (n + 1) (X j)) atTop := by
  have hF := aeFit hk .left
  have hc : 2 * w₀ ≠ 0 := by positivity
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  induction n with
  | zero => intros; exact zero_le
  | succ n ih =>
    intro us X x Y hR hX hx ht hgX hgx
    -- the mark is beyond the others
    have hfin : (x.2.1.sites .left).Finite :=
      (List.finite_toSet ((x.2.1.atSide .left).map Prod.fst)).subset fun q ⟨b, hb⟩ =>
        List.mem_map.2 ⟨_, hb, rfl⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hR.far.eventually_lt_atBot 0).and
      (hfin.eventually_all.2 fun q _ => hR.far.eventually_lt_atBot q))
    have hNt : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
    rw [← liminf_nat_add _ N]
    suffices key : ∀ (us : ℕ → Wall) (X : ℕ → St) (Y : ℕ → ℝ), Rm k (2 * w₀) x X Y →
        (∀ j, Inv k .left (us j) (X j)) → (∀ j, gd k .left (Ψ k .left g (m + 1) (us j))
          (GG k .left g (m + 1) (us j)) (fun _ => True) (n + 1 + 1) (X j)) → (∀ j, Y j < 0) →
        (∀ j, ∀ q ∈ x.2.1.sites .left, Y j < q) → val k .left (Ψ k .left g m u) (n + 1) x ≤
          liminf (fun j => val k .left (Ψ k .left g (m + 1) (us j)) (n + 1 + 1) (X j)) atTop from
      key (fun j => us (j + N)) _ _ (hR.sub hNt) (fun j => hX _) (fun j => hgX _)
        (fun j => (hN _ (Nat.le_add_left _ _)).1) fun j => (hN _ (Nat.le_add_left _ _)).2
    clear hR hX hgX hN hNt N us X Y
    intro us X Y hR hX hgX hY0 hY
    have hr0 : ∀ j, (X j).2.1.ready ↔ x.2.1.ready := fun j => hR.ready hx.ord (hY0 j)
    by_cases hr : x.2.1.ready
    · -- an active piece
      have hrj : ∀ j, (X j).2.1.ready := fun j => (hr0 j).2 hr
      have hre : ∀ j, (ext x.2.1 (Y j) (2 * w₀)).ready := fun j => (hR.word j).ready_iff.1 (hrj j)
      obtain ⟨R, J, hRt, hJ, hJ0⟩ := far_coupling hk hr hR.far (2 * w₀) hre
      have hch : ∀ j, chordal k (X j).2.1 = chordal k (ext x.2.1 (Y j) (2 * w₀)) := fun j =>
        N14_1.chordal_eq_of_cum hk.1 (hR.word j).ord (hR.word j).ord' (hR.word j).cum
      have : IsProbabilityMeasure (chordal k x.2.1) := StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
      have e1 : ∀ j, val k .left (Ψ k .left g (m + 1) (us j)) (n + 1 + 1) (X j) =
          ∫⁻ c, outS (Ψ k .left g (m + 1) (us j)) (val k .left (Ψ k .left g (m + 1) (us j)) (n + 1)) (X j)
            (rdr k (X j).2.1 c) ∂chordal k (X j).2.1 := fun j => by
        rw [val, ite_eq_left (hrj j)]
      have e2 : val k .left (Ψ k .left g m u) (n + 1) x =
          ∫⁻ c, outS (Ψ k .left g m u) (val k .left (Ψ k .left g m u) n) x (rdr k x.2.1 c)
            ∂chordal k x.2.1 := by
        rw [val, ite_eq_left hr]
      simp only [e1, e2]
      have hgj := fun j => (hgX j).2.1 (hrj j)
      have hgx' := hgx.2.1 hr
      have hdie := die_left hk hr (by rw [ht]; linarith) (by
        obtain ⟨r, h1, h2⟩ := ((N8_4Fin.cum_total x.2.1 .right).and (eventually_ge_atTop 0)).exists
        rw [← h1]
        exact hav.trans_le (hx.hgt.cum_opp hk hx.ord h2))
      refine N8_4Fin.coupled_low (μ := chordal k x.2.1) (ν := fun j => chordal k (X j).2.1) (J := J)
        (fun j => by rw [hch j]; exact hJ j)
        (B := fun _ j => {p | p.1.through (outB (R j)) ≠ p.2.through (outB (R j))}) (fun _ => hJ0)
        (fun j => (hgj j).1) (fun j => (ae_fit hF hk (hX j) (hrj j)).and (hgj j).2) ?_
      filter_upwards [ae_fit hF hk hx hr, hgx'.2, hdie] with c hc hc2 hc3 ns hns c' hgs hBs
      obtain ⟨hcp, hcF, hcf⟩ := hc
      have hl : (rdr k x.2.1 c).life ≠ ⊤ := fun h => hc3 (by
        rw [← hcp]; exact StrongMarkov.path_finish' hcf.gen h)
      -- eventually the same path
      have hsame : ∀ᶠ i in atTop, c' i = c := by
        filter_upwards [hBs 0, miss_far hcF.gen hl (hRt.comp hns)] with i h1 h2
        rw [hcp] at h2
        exact eq_of_through h2 (not_not.1 h1)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hsame
      have hNt : Tendsto (fun i => i + N) atTop atTop := tendsto_add_atTop_nat N
      rw [← liminf_nat_add _ N]
      set b : ℕ → Stage := fun i => rdr k (X (ns (i + N))).2.1 (c' (i + N)) with hbd
      have hbp : ∀ i, (b i).path = (rdr k x.2.1 c).path := fun i => by
        rw [hcp, show (b i).path = c' (i + N) from (hgs (i + N)).1.1, hN _ (Nat.le_add_left _ _)]
      have hbf : ∀ i, Fit .left (X (ns (i + N))).2.1 (b i) := fun i => (hgs (i + N)).1.2.2
      obtain ⟨hbl, Y', hR'⟩ := (hR.sub (hns.comp hNt)).act hk hx hcf hcF hl hbf
        (fun i => (hgs (i + N)).1.2.1) hbp
      have h8 := ih (fun i => us (ns (i + N))) _ _ Y' hR' (fun i => inv_act (hX _) (hbf i) (hbl i))
        (inv_act hx hcf hl) (by
          obtain ⟨y, -, wa, -⟩ := hcf.stop_at (lt_top_iff_ne_top.2 hl)
          show ((rdr k x.2.1 c).reword x.2.1 (rdr k x.2.1 c).life.toNNReal).total .left = _
          rw [wa, total_pushed, ht]) (fun i => (hgs (i + N)).2.2 (hbl i)) (hc2.2 hl)
      have e4 : outS (Ψ k .left g m u) (val k .left (Ψ k .left g m u) n) x (rdr k x.2.1 c) =
          val k .left (Ψ k .left g m u) n (actS x (rdr k x.2.1 c)) := by
        unfold outS
        rw [ite_eq_right hl]
      rw [e4]
      refine h8.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun i => ?_)))
      show _ = outS _ _ _ (b i)
      unfold outS
      rw [ite_eq_right (hbl i)]
      rfl
    · have hrj : ∀ j, ¬ (X j).2.1.ready := fun j => (hr0 j).not.2 hr
      by_cases hE : sit .left x.2.1 = ∅
      · -- the end of the pass
        have e2 : val k .left (Ψ k .left g m u) (n + 1) x = Ψ k .left g m u (arcOf x (alongRay .left)) := by
          rw [val, ite_eq_right hr, ite_eq_left hE]
        rw [e2]
        exact far_end hk h81 HD hw hg hU hM hb m n hx hr hE ht (((hgx.2.2 hr).1 hE).1) hX hY0 hR.far hR.chart
          hR.word hrj hgX
      · -- a connector
        obtain ⟨hEj, hR'⟩ := hR.con hk hc hx hr hrj hE hY hY0
        have e2 : val k .left (Ψ k .left g m u) (n + 1) x = val k .left (Ψ k .left g m u) n (conS k .left x) := by
          rw [val, ite_eq_right hr, ite_eq_right hE]
        have e1 : ∀ j, val k .left (Ψ k .left g (m + 1) (us j)) (n + 1 + 1) (X j) =
            val k .left (Ψ k .left g (m + 1) (us j)) (n + 1) (conS k .left (X j)) := fun j => by
          rw [val, ite_eq_right (hrj _), ite_eq_right (hEj j)]
        simp only [e1, e2]
        exact ih us _ _ _ hR' (fun j => (inv_con hk (hX _) (hrj _) (hEj j)).2) (inv_con hk hx hr hE).2
          (by
            show (x.2.1.atNewRoot k (nxt .left x.2.1)).total .left = _
            rw [total_root hk.1 hx.ord, ht])
          (fun j => ((hgX _).2.2 (hrj _)).2 (hEj j)) ((hgx.2.2 hr).2 hE)

end IGBlueprint.Lib.N8_2Fin
