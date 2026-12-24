import IGBlueprint.Lib.N12_2FinBalEnd
import IGBlueprint.Lib.N8_2FinUpl

/-!
# Node 12.2: symmetric reference law, the end of the first pass in the mean

`far_end2`: `N8_2Fin.far_end` for tests of both arcs of the double pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.BalP

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N8_2Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts pushed loc)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k w₀ : ℝ} {g : Curve × Curve → ℝ≥0∞}

theorem far_end2 (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ u : Wall, u.valid → Dbl k .right u)
    (hw : 0 < w₀) (hg : Continuous g) (hU : UC2 g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, g c ≤ M) (m n : ℕ) {u : Wall} {x : St} (hI : Inv k .left u x) (hr : ¬ x.2.1.ready)
    (hE : sit .left x.2.1 = ∅) (ht : x.2.1.total .left = -2 - w₀)
    (hA : ∃ h, (upPass k .left u h).arc = arcOf x (alongRay .left)) {us : ℕ → Wall} {X : ℕ → St}
    (hX : ∀ j, Inv k .left (us j) (X j)) {Y : ℕ → ℝ} (hY : ∀ j, Y j < 0) (hYt : Tendsto Y atTop atBot)
    (hX1 : ∀ j, (X j).1 = x.1) (hX2 : ∀ j, (X j).2.2 = x.2.2) (hXw : ∀ j, Rel k .left (X j).2.1 (ext x.2.1 (Y j) (2 * w₀)))
    (hXr : ∀ j, ¬ (X j).2.1.ready)
    (hgd : ∀ j, gd k .left (Ψ2 k .left g (m + 1) (us j)) (GG2 k .left g (m + 1) (us j)) (fun _ => True) (n + 2)
      (X j)) :
    Ψ2 k .left g m u (arcOf x (alongRay .left)) ≤
      liminf (fun j => val k .left (Ψ2 k .left g (m + 1) (us j)) (n + 2) (X j)) atTop := by
  have hF := aeFit hk .left
  -- the connector to the remote mark
  have hs : ∀ j, sit .left (X j).2.1 = {Y j} := fun j => by
    rw [(hXw j).sit_eq hk (hXr j), sit_ext (hY j), hE, insert_empty_eq]
  have hne : ∀ j, sit .left (X j).2.1 ≠ ∅ := fun j => by
    rw [hs j]; exact (singleton_nonempty _).ne_empty
  have hn : ∀ j, nxt .left (X j).2.1 = Y j := fun j => nxt_eq (by rw [hs j]; rfl) fun q hq => by
    rw [hs j] at hq
    rw [show q = Y j from hq]
  have hSI : ∀ j, Inv k .left (us j) (conS k .left (X j)) := fun j => (inv_con hk (hX j) (hXr j) (hne j)).2
  have hSw : ∀ j, (conS k .left (X j)).2.1 = (ext x.2.1 (Y j) (2 * w₀)).atNewRoot k (Y j) := fun j => by
    show (X j).2.1.atNewRoot k (nxt .left (X j).2.1) = _
    rw [hn j]
    exact atNewRoot_congr hk.1 (hXw j).ord (hXw j).ord' (hXw j).cum _
  have hSp : ∀ j, (conS k .left (X j)).1 = arcOf x (linePiece 0 (Y j)) := fun j => by
    show arcOf (X j) (linePiece 0 (nxt .left (X j).2.1)) = _
    unfold arcOf
    rw [hn j, hX1 j, hX2 j]
  have hSc : ∀ j, EqOn (ch (conS k .left (X j))) (ch x ∘ translate (Y j : ℂ)) (closure half) := fun j p hp => by
    have h1 := ch_bk (g := ch (X j) ∘ translate (nxt .left (X j).2.1 : ℂ))
      ((hX j).trav.emb.cont.comp (N8_2Fin.emb_translate _).cont (N8_2Fin.emb_translate _).maps)
      (arcOf (X j) (linePiece 0 (nxt .left (X j).2.1))) ((X j).2.1.atNewRoot k (nxt .left (X j).2.1)) hp
    refine (show ch (conS k .left (X j)) p = _ from h1).trans ?_
    rw [Function.comp_apply, Function.comp_apply, hn j]
    unfold ch
    rw [hX2 j]
  have hcL : ∀ j r, 0 ≤ r → (conS k .left (X j)).2.1.cum .left r = -2 + w₀ := fun j r hr' => by
    rw [hSw j, far_cum hk (hY j) (hXw j).ord' (fun r hr' => cum_const hI.ord hE hr') hr', ht]
    ring
  have hcR : ∀ j r, 0 ≤ r → avoid k ≤ (conS k .left (X j)).2.1.cum .right r := fun j r hr' =>
    (hSI j).hgt.cum_opp hk (hSI j).ord hr'
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hleg : ∀ j, (conS k .left (X j)).2.1.legal := fun j => ⟨(hSI j).ord, fun s r hr' => by
    cases s
    · rw [hcL j r hr']; linarith
    · exact hav.trans_le (hcR j r hr')⟩
  have hSr : ∀ j, (conS k .left (X j)).2.1.ready := fun j => N5_2.ready_of_legal (hleg j)
  have e1 : ∀ j, val k .left (Ψ2 k .left g (m + 1) (us j)) (n + 2) (X j) =
      ∫⁻ c, outS (Ψ2 k .left g (m + 1) (us j)) (val k .left (Ψ2 k .left g (m + 1) (us j)) n)
        (conS k .left (X j)) (rdr k (conS k .left (X j)).2.1 c) ∂chordal k (conS k .left (X j)).2.1 := fun j => by
    rw [val, ite_eq_right (hXr j), ite_eq_right (hne j), val, ite_eq_left (hSr j)]
  simp only [e1]
  have hgS := fun j => ((hgd j).2.2 (hXr j)).2 (hne j)
  have hgS' := fun j => (hgS j).2.1 (hSr j)
  have hP : ∀ j, IsProbabilityMeasure (chordal k (conS k .left (X j)).2.1) := fun j =>
    StageLaw.isProbabilityMeasure_chordal hk.1 (hSr j).1
  have hlife : ∀ j, ∀ᵐ c ∂chordal k (conS k .left (X j)).2.1, (rdr k (conS k .left (X j)).2.1 c).life = ⊤ :=
    fun j => by
      obtain ⟨g1, g2, -, -⟩ := rdr_spec hk (hSr j)
      have h1 := N7_2Fin.ae_facts hk (hSr j)
      rw [← g2] at h1
      filter_upwards [ae_of_ae_map g1.aemeasurable h1] with c hc using hc.2.2.2.2.2 (hleg j)
  -- a coupling with a constant
  set c₀ : Curve := .const (pt 0) with hc₀
  have hYn : Tendsto (fun j => -Y j) atTop atTop := tendsto_neg_atBot_atTop.comp hYt
  have hcap := fun l : ℕ => cap_zero hk hSr (B := -2 + w₀) (fun j z hz => (hcL j z hz).le) hcR hYn (l + 1 : ℝ)
  set B : ℕ → ℕ → Set (Curve × Curve) := fun l j =>
    {p | ∃ z ∈ p.2.finiteTrace, ‖z - ((-Y j : ℝ) : ℂ)‖ ≤ l + 1} with hB
  have hlow := N8_4Fin.coupled_low (μ := Measure.dirac c₀) (ν := fun j => chordal k (conS k .left (X j)).2.1)
    (J := fun j => (Measure.dirac c₀).prod (chordal k (conS k .left (X j)).2.1))
    (fun j => ⟨by simp, by simp⟩) (B := B) (fun l => ?_)
    (φ := fun j c => outS (Ψ2 k .left g (m + 1) (us j)) (val k .left (Ψ2 k .left g (m + 1) (us j)) n)
        (conS k .left (X j)) (rdr k (conS k .left (X j)).2.1 c))
    (ψ := fun _ => Ψ2 k .left g m u (arcOf x (alongRay .left))) (fun j => (hgS' j).1)
    (g := fun j c => ((rdr k (conS k .left (X j)).2.1 c).path = c ∧ Fit .left (conS k .left (X j)).2.1
      (rdr k (conS k .left (X j)).2.1 c)) ∧ (rdr k (conS k .left (X j)).2.1 c).life = ⊤ ∧
      ∃ h, (upPass k .left (us j) h).arc = arcOf (conS k .left (X j)) (rdr k (conS k .left (X j)).2.1 c).path)
    (fun j => ?_) ?_
  · rwa [lintegral_const, measure_univ, mul_one] at hlow
  · -- the last piece rarely comes back
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcap l) (fun j => zero_le) fun j => ?_
    have h1 := Measure.le_map_apply (μ := (Measure.dirac c₀).prod (chordal k (conS k .left (X j)).2.1))
      measurable_snd.aemeasurable {c | ∃ z ∈ c.finiteTrace, ‖z - ((-Y j : ℝ) : ℂ)‖ ≤ (l + 1 : ℝ)}
    have h2 : ((Measure.dirac c₀).prod (chordal k (conS k .left (X j)).2.1)).map Prod.snd =
        chordal k (conS k .left (X j)).2.1 := by simp
    rw [h2] at h1
    exact h1
  · filter_upwards [ae_fit hF hk (hSI j) (hSr j), hlife j, (hgS' j).2] with c h1 h2 h3
    exact ⟨⟨h1.1, h1.2.2⟩, h2, (h3.1 h2).1⟩
  · refine .of_forall fun _ ns hns c' hgc hBc => ?_
    have e2 : ∀ i, outS (Ψ2 k .left g (m + 1) (us (ns i))) (val k .left (Ψ2 k .left g (m + 1) (us (ns i))) n)
        (conS k .left (X (ns i))) (rdr k (conS k .left (X (ns i))).2.1 (c' i)) =
        Ψ2 k .left g (m + 1) (us (ns i)) (arcOf (conS k .left (X (ns i)))
          (rdr k (conS k .left (X (ns i))).2.1 (c' i)).path) := fun i => by
      unfold outS
      rw [ite_eq_left (hgc i).2.1]
    simp only [e2]
    -- the distance to the origin of the remote coordinates
    set ρ : ℕ → ℝ := fun i => Metric.infDist ((-Y (ns i) : ℝ) : ℂ) (c' i).finiteTrace with hρ
    have hρt : Tendsto ρ atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨l, hl⟩ := exists_nat_ge b
      filter_upwards [hBc l] with i hi
      have hnem : (c' i).finiteTrace.Nonempty := ⟨0, by
        show pt 0 ∈ (c' i).trace
        have h1 := (hgc i).1.2.walk.start
        rw [(hgc i).1.1] at h1
        rw [← h1]
        exact N7_3Fin.start_mem _⟩
      refine (Metric.le_infDist hnem).2 fun z hz => ?_
      by_contra hlt
      refine hi ⟨z, hz, ?_⟩
      rw [not_le, dist_comm, dist_eq_norm] at hlt
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hρt.eventually_gt_atTop 0)
    have hNt : Tendsto (fun i => i + N) atTop atTop := tendsto_add_atTop_nat N
    rw [← liminf_nat_add _ N]
    refine far_det2 hk h81 HD hw hg hU hM hb m hI hr hE ht hA (us := fun i => us (ns (i + N)))
      (X := fun i => conS k .left (X (ns (i + N)))) (fun i => hSI _) (Y := fun i => Y (ns (i + N)))
      (fun i => hY _) (hYt.comp (hns.comp hNt)) (fun i => (hXw _).ord')
      (fun i => hSp _) (fun i => hSw _) (fun i => hSc _)
      (a := fun i => rdr k (conS k .left (X (ns (i + N)))).2.1 (c' (i + N))) (fun i => (hgc _).1.2)
      (fun i => (hgc _).2.1) (fun i => (hgc _).2.2) (R := fun i => ρ (i + N))
      (fun i => hN _ (Nat.le_add_left _ _)) (hρt.comp hNt) fun i z hz => ?_
    rw [(hgc (i + N)).1.1] at hz
    have h1 := Metric.infDist_le_dist_of_mem (x := ((-Y (ns (i + N)) : ℝ) : ℂ)) hz
    rw [dist_comm, dist_eq_norm] at h1
    refine h1.trans (le_of_eq ?_)
    push_cast
    rw [sub_neg_eq_add]

end IGBlueprint.Lib.N12_2Fin.BalP
