import IGBlueprint.Lib.N31_2FinDefs
import IGBlueprint.Lib.N29_12FinCov
import IGBlueprint.Lib.N31_3FinDiscs
import IGBlueprint.S27Arrival
import IGBlueprint.S27Common
import IGBlueprint.S28Returns

/-!
# Node 31.2, step 2: merging with dyadic rays in every time interval

`recruitStep`. Every time interval of an ordinary ray contains a fresh interval (`Fine.exists_fresh`). The short helpers of 27.3,
for the dyadic points in place of a general dense sequence, give a dyadic ray which has stayed near and shares an arc with the
ray (`ae_short_dy`). By the contact rule in the plane (27.5 and 28.2) the common arc continues for ever (`mat_of_rule`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- An enumeration of the dyadic points. -/
theorem exists_enum : ∃ q : ℕ → ℂ, range q = dy := by
  have h : dy.Countable := by
    have : dy ⊆ range fun p : ℕ × ℤ × ℤ => ((p.2.1 : ℂ) + p.2.2 * Complex.I) / 2 ^ p.1 := by
      rintro z ⟨-, j, a, b, h⟩; exact ⟨(j, a, b), h.symm⟩
    exact (countable_range _).mono this
  obtain ⟨q, hq⟩ := h.exists_eq_range ⟨0, trivial, 0, 0, 0, by simp⟩
  exact ⟨q, hq.symm⟩

/-- **Short dyadic helpers on fresh intervals**: 27.3 for the rays of one plane field. -/
theorem ae_short_dy (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ r u v, r < u → u < v → (∀ s ∈ Icc r v, Fr (ln F θ z h) s) →
      ∀ O ∈ 𝓝 (ln F θ z h r), ∃ w ∈ dy, ∃ s ∈ Ioo r u, ∃ t, (∀ q ≤ t, ln F θ w h q ∈ O) ∧
        Co (ln F θ z h) (ln F θ w h) s t := by
  have hprob := isProb_plaw (good hk)
  obtain ⟨q, hq⟩ := exists_enum
  let ζ : ℕ → ℂ := fun i => Nat.casesOn i z q
  choose S hSm hS hS' using fun i => exists_ray_sample hk hF θ (ζ i)
  have hγ : Measurable fun (h : PlaneField) i => S i h := measurable_pi_iff.2 hSm
  have hfam : OrdinaryFamily (.plane (sd k).r) k (plaw (sd k)) ζ (fun _ => θ) id (fun h i => S i h) :=
    ⟨hk, fits_plane hk, hprob, ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i, indep_graph measurable_id hγ⟩
  have hd : denseList (⊤ : Window) (fun i => ζ (i + 1)) := ⟨subset_univ _, by
    have : range (fun i => ζ (i + 1)) = dyadicSeeds ⊤ := hq
    rw [this]; exact N31_3Fin.dyadic_dense ⊤⟩
  have h1 := (IGBlueprint.n27_3 k hk).1 _ _ ζ θ id _ hfam hd
  filter_upwards [h1, ae_all_iff.2 hS', ae_all_iff.2 fun i => ae_ray hk hF θ (ζ i)]
    with h h2 h3 h4 r u v hru huv hfr O hO
  have key : ∀ i, (Passage.ray ⊤ (ζ i) (S i h) k θ).I = univ ∧
      (Passage.ray ⊤ (ζ i) (S i h) k θ).pos = ln F θ (ζ i) h ∧
      ∀ s, (Passage.ray ⊤ (ζ i) (S i h) k θ).fresh s ↔ Fr (ln F θ (ζ i) h) s := by
    intro i
    obtain ⟨j, hj⟩ := h3 i
    show (Passage.fromRay ⊤ (ζ i) (S i h) (sd k) θ 0).I = univ ∧
      (Passage.fromRay ⊤ (ζ i) (S i h) (sd k) θ 0).pos = ln F θ (ζ i) h ∧
      ∀ s, (Passage.fromRay ⊤ (ζ i) (S i h) (sd k) θ 0).fresh s ↔ Fr (ln F θ (ζ i) h) s
    rw [hj]
    exact ⟨(h4 i).dom, funext (h4 i).pos_eq, fun s => (h4 i).fresh_iff⟩
  have h5 : (Passage.ray ⊤ (ζ 0) (S 0 h) k θ).freshInterval r v :=
    ⟨hru.trans huv, by rw [(key 0).1]; exact subset_univ _, fun s hs => ((key 0).2.2 s).2 (hfr s hs)⟩
  obtain ⟨i, hi, s, hs, t, -, w, -, htw, hO', hag, -, -⟩ := h2 r u v hru huv h5 O (by
    show O ∈ 𝓝 ((Passage.ray ⊤ (ζ 0) (S 0 h) k θ).pos r)
    rw [(key 0).2.1]; exact hO)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hsv : s < v := hs.2.trans huv
  have hp := hag.1
  change (Passage.ray ⊤ (ζ 0) (S 0 h) k θ).piece s v =
    (Passage.ray ⊤ (ζ (i + 1)) (S (i + 1) h) k θ).piece t w at hp
  rw [piece_arc, piece_arc, (key 0).2.1, (key (i + 1)).2.1] at hp
  obtain ⟨ς, e1, -, e3⟩ := fol_of_piece hsv htw (fun q _ => ((h4 0).ridge z).arc q)
    (fun p _ => ((h4 (i + 1)).ridge (q i)).arc p) hp
  refine ⟨q i, hq ▸ mem_range_self i, s, hs, t, fun p hpt => ?_, v, hsv, ς, e1, e3⟩
  change (Passage.ray ⊤ (ζ (i + 1)) (S (i + 1) h) k θ).earlier t ⊆ O at hO'
  unfold Passage.earlier at hO'
  rw [(key (i + 1)).1, (key (i + 1)).2.1, univ_inter] at hO'
  exact hO' (subset_closure ⟨p, hpt, rfl⟩)

/-- Every time interval contains a fresh interval. -/
theorem exists_fr {e : PlaneRay} (h : Nice e) (z : ℂ) {a b : ℝ} (hab : a < b) :
    ∃ r v, a < r ∧ r < v ∧ v < b ∧ ∀ s ∈ Icc r v, Fr (pos e z) s := by
  have halive : b ∈ N25_6Fin.Alive (around ⊤ z) (e.addIndex 0).sequence := by rw [h.alive]; trivial
  obtain ⟨r, v, h1, h2, h3, hf⟩ := (h.fine 0 z).exists_fresh (p := sd 1) (θ := 0) (j := 0) halive hab
  exact ⟨r, v, h1, h2, h3, fun s hs => h.fresh_iff.1 (hf.2.2 s hs)⟩

/-- **Step 2 of node 31.2.** -/
theorem recruitStep : RecruitStep := by
  intro k hk F hF
  have hG : PlaneGraph (sd k) := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
  have hdy : dy.Countable := by
    obtain ⟨q, hq⟩ := exists_enum
    rw [← hq]; exact countable_range _
  have h1 : ∀ᵐ g ∂plaw (sd k), ∀ w ∈ dy, Nice (ray F 0 w g) ∧ ∀ s t, ln F 0 0 g s = ln F 0 w g t →
      CR (ln F 0 0 g) (ln F 0 w g) s t := (ae_ball_iff hdy).2 fun w _ => by
    filter_upwards [ae_ray hk hF 0 w, ae_contact IGBlueprint.n27_5 IGBlueprint.n28_2 hk hG hF 0 0 w] with g a1 a2
    exact ⟨a1, fun s t hst => (a2 s t hst).1⟩
  filter_upwards [h1, ae_ray hk hF 0 0, ae_short_dy hk hF 0 0] with g h1 h2 h3 a b hab ε hε
  have hc : Continuous (ln F 0 0 g) := (h2.ridge 0).cont
  obtain ⟨δ, hδ, h4⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := a)) ε hε
  obtain ⟨r, v, e1, e2, e3, hf⟩ := exists_fr h2 0 (show a < min b (a + δ) from lt_min hab (by linarith))
  have hr : ln F 0 0 g r ∈ ball (ln F 0 0 g a) ε := h4 (by
    have := min_le_right b (a + δ)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨w, hw, s, hs, t, h5, h6⟩ := h3 r ((r + v) / 2) v (by linarith) (by linarith) hf _
    (isOpen_ball.mem_nhds hr)
  have := min_le_left b (a + δ)
  exact ⟨w, hw, s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, t,
    mat_of_rule (h2.ridge 0) ((h1 w hw).1.ridge w) (h1 w hw).2 h6, h5⟩

end IGBlueprint.Lib.N31_2Fin
