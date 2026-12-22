import IGBlueprint.Lib.Stm27_3
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N28_4FinHist
import IGBlueprint.Lib.N28_2FinCast
import IGBlueprint.S27ArrivalData

/-!
# Node 29.12: short rational helpers at every visit of a plane ordinary ray

`ae_cover`: from the frozen 27.3 (short helpers), 27.5 and 28.2 (representatives at returns): near
every visit, a ray of the same angle from a rational seed shares a two-sided arc, and the whole past
of this ray is small.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The frozen statement of 27.3. -/
abbrev Frozen27_3 : Prop := IGBlueprint.Lib.Stm.n27_3

/-- Freshness is an open condition on the time. -/
theorem fr_near {x : ℝ → ℂ} {u : ℝ} (hc : Continuous x) (hl : LocArc x u) (h : Fr x u) :
    ∃ d > 0, ∀ r ∈ Icc (u - d) (u + d), Fr x r := by
  obtain ⟨d, hd, -, hi⟩ := hl
  have h1 := h (Ioi (u - d / 2)) (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ r in 𝓝 u, x r ∉ closure (x '' (Iic u \ Ioi (u - d / 2))) :=
    hc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds h1)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨min (d / 2) (ε / 2), lt_min (by linarith) (by linarith), fun r hr => ?_⟩
  have m1 := min_le_left (d / 2) (ε / 2)
  have m2 := min_le_right (d / 2) (ε / 2)
  have h4 := h3 (show dist r u < ε by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  intro N hN hcl
  have hsub : x '' (Iic r \ N) ⊆ closure (x '' (Iic u \ Ioi (u - d / 2))) ∪
      x '' (Icc (u - d / 2) r \ interior N) := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rcases le_total q (u - d / 2) with h5 | h5
    · exact Or.inl (subset_closure ⟨q, ⟨mem_Iic.2 (by linarith), not_lt.2 h5⟩, rfl⟩)
    · exact Or.inr ⟨q, ⟨⟨h5, hq1⟩, fun h6 => hq2 (interior_subset h6)⟩, rfl⟩
  have hK : IsClosed (x '' (Icc (u - d / 2) r \ interior N)) :=
    ((isCompact_Icc.diff isOpen_interior).image hc).isClosed
  rcases closure_minimal hsub (isClosed_closure.union hK) hcl with h5 | ⟨q, ⟨hq1, hq2⟩, he⟩
  · exact h4 h5
  · have h6 : q = r := hi ⟨by linarith [hq1.1], by linarith [hq1.2, hr.2]⟩
      ⟨by linarith [hr.1], by linarith [hr.2]⟩ he
    exact hq2 (h6 ▸ mem_interior_iff_mem_nhds.2 hN)

/-- A list of the rational points. -/
def rs (n : ℕ) : ℂ := ratC ((exists_surjective_nat (ℚ × ℚ)).choose n)

theorem rs_range (q : ℚ × ℚ) : ∃ n, rs n = ratC q := by
  obtain ⟨n, hn⟩ := (exists_surjective_nat (ℚ × ℚ)).choose_spec q
  exact ⟨n, congrArg ratC hn⟩

theorem rs_dense : DenseRange rs := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  obtain ⟨q, ρ, hρ, hB, -, hx⟩ := exists_ratball (O := Metric.ball x r) Metric.isOpen_ball
    (Metric.mem_ball_self hr) (show x ≠ x + 1 from fun h => by simp at h)
  obtain ⟨n, hn⟩ := rs_range q
  exact ⟨rs n, hB (hn ▸ Metric.mem_ball_self hρ), n, rfl⟩

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The first half of the frozen 27.3 for the rays of one plane field. -/
theorem ae_short (h273 : Frozen27_3) (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ r u v, r < u → u < v → (∀ s ∈ Icc r v, Fr (ln F θ z h) s) →
      ∀ O ∈ 𝓝 (ln F θ z h r), ∃ i, ∃ s ∈ Ioo r u, ∃ t w, t < w ∧
        ln F θ (rs i) h '' Iic t ⊆ O ∧ (∀ q ∈ Icc t w, Fr (ln F θ (rs i) h) q) ∧
        ∃ ς : ℝ → ℝ, ς s = t ∧ ς v = w ∧ Fol (ln F θ z h) (ln F θ (rs i) h) s v ς := by
  have hprob := isProb_plaw (good hk)
  let ζ : ℕ → ℂ := fun i => Nat.casesOn i z rs
  choose S hSm hS hS' using fun i => exists_ray_sample hk hF θ (ζ i)
  have hγ : Measurable fun (h : PlaneField) i => S i h := measurable_pi_iff.2 hSm
  have hfam : OrdinaryFamily (.plane (sd k).r) k (plaw (sd k)) ζ (fun _ => θ) id
      (fun h i => S i h) :=
    ⟨hk, fits_plane hk, hprob, ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i,
      indep_graph measurable_id hγ⟩
  have hd : denseList (⊤ : Window) (fun i => ζ (i + 1)) := ⟨subset_univ _, by
    have : range (fun i => ζ (i + 1)) = range rs := rfl
    rw [this, rs_dense.closure_range]; exact subset_univ _⟩
  have h1 := (h273 k hk).1 _ _ ζ θ id _ hfam hd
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
    ⟨hru.trans huv, by rw [(key 0).1]; exact subset_univ _, fun s hs =>
      ((key 0).2.2 s).2 (hfr s hs)⟩
  obtain ⟨i, hi, s, hs, t, -, w, -, htw, hO', hag, hfi, -⟩ := h2 r u v hru huv h5 O (by
    show O ∈ 𝓝 ((Passage.ray ⊤ (ζ 0) (S 0 h) k θ).pos r)
    rw [(key 0).2.1]; exact hO)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hsv : s < v := hs.2.trans huv
  have hp := hag.1
  change (Passage.ray ⊤ (ζ 0) (S 0 h) k θ).piece s v =
    (Passage.ray ⊤ (ζ (i + 1)) (S (i + 1) h) k θ).piece t w at hp
  rw [piece_arc, piece_arc, (key 0).2.1, (key (i + 1)).2.1] at hp
  obtain ⟨ς, e1, e2, e3⟩ := fol_of_piece hsv htw (fun q _ => ((h4 0).ridge z).arc q)
    (fun q _ => ((h4 (i + 1)).ridge (rs i)).arc q) hp
  refine ⟨i, s, hs, t, w, htw, ?_, fun q hq => ((key (i + 1)).2.2 q).1 (hfi.2.2 q hq), ς, e1, e2, e3⟩
  change (Passage.ray ⊤ (ζ (i + 1)) (S (i + 1) h) k θ).earlier t ⊆ O at hO'
  unfold Passage.earlier at hO'
  rw [(key (i + 1)).1, (key (i + 1)).2.1, univ_inter] at hO'
  exact subset_closure.trans hO'

theorem Fol.img {x y : ℝ → ℂ} {s v : ℝ} {ς : ℝ → ℝ} (h : Fol x y s v ς) (hsv : s ≤ v) {q : ℝ}
    (hq : q ∈ Icc (ς s) (ς v)) : ∃ r ∈ Icc s v, ς r = q ∧ y q = x r := by
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hsv h.cont hq
  exact ⟨r, hr, rfl, h.pos r hr⟩

/-- **Short rational helpers at every visit.** -/
theorem ae_cover (h273 : Frozen27_3) (h28 : Frozen28_2) (hk : flowing k)
    (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s, ∀ ε > 0, ∃ i u u', u < u' ∧
      Fr (ln F θ (rs i) h) u ∧ Germ (ln F θ z h) (ln F θ (rs i) h) s u ∧
      ln F θ (rs i) h '' Iic u' ⊆ Metric.ball (ln F θ z h s) ε := by
  -- fresh visits
  have fresh : ∀ z : ℂ, ∀ᵐ h ∂plaw (sd k), ∀ s, Fr (ln F θ z h) s → ∀ ε > 0, ∃ i u u', u < u' ∧
      Fr (ln F θ (rs i) h) u ∧ Germ (ln F θ z h) (ln F θ (rs i) h) s u ∧
      ln F θ (rs i) h '' Iic u' ⊆ Metric.ball (ln F θ z h s) ε := by
    intro z
    filter_upwards [ae_short h273 hk hF θ z, ae_ray hk hF θ z] with h h1 h2 s hs ε hε
    have hc : Continuous (ln F θ z h) := (h2.ridge z).cont
    obtain ⟨d, hd, hfr⟩ := fr_near hc ((h2.ridge z).arc s) hs
    obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := s)) ε hε
    set e := min d (δ / 2) with he
    have he0 : 0 < e := lt_min hd (by linarith)
    have hball : ∀ q ∈ Icc (s - e) (s + e), ln F θ z h q ∈ Metric.ball (ln F θ z h s) ε :=
      fun q hq => h3 (by
        have := min_le_right d (δ / 2)
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
    obtain ⟨i, s₁, hs₁, t, w, htw, hO, hfi, ς, e1, e2, hς⟩ := h1 (s - e) s (s + e) (by linarith)
      (by linarith) (fun q hq => hfr q ⟨by linarith [hq.1, min_le_left d (δ / 2)],
        by linarith [hq.2, min_le_left d (δ / 2)]⟩) (Metric.ball (ln F θ z h s) ε)
      (Metric.isOpen_ball.mem_nhds (hball _ ⟨le_rfl, by linarith⟩))
    have hsI : s ∈ Ioo s₁ (s + e) := ⟨hs₁.2, by linarith⟩
    have hw : ς s < w := by
      rw [← e2]
      exact hς.mono ⟨hs₁.2.le, by linarith⟩ ⟨by linarith [hs₁.2], le_rfl⟩ (by linarith)
    have ht : t < ς s := by
      rw [← e1]
      exact hς.mono ⟨le_rfl, by linarith [hs₁.2]⟩ ⟨hs₁.2.le, by linarith⟩ hs₁.2
    refine ⟨i, ς s, w, hw, hfi _ ⟨ht.le, hw.le⟩, germ_of_fol hς hsI, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      rcases le_total q t with h5 | h5
      · exact hO ⟨q, h5, rfl⟩
      · obtain ⟨r, hr, -, h6⟩ := Fol.img hς (by linarith [hs₁.2]) (q := q)
          ⟨by rw [e1]; exact h5, by rw [e2]; exact hq⟩
        rw [h6]
        exact hball r ⟨by linarith [hr.1, hs₁.1], hr.2⟩
  rcases le_or_gt k (8/3) with hk' | hk'
  · filter_upwards [fresh z, ae_injective hk hk' hF θ z, ae_ray hk hF θ z] with h h1 h2 h3 s
    exact h1 s (fr_of_ridge (h3.ridge z) (h3.ne_seed s) fun r hr => fun he => hr.ne (h2 he))
  · have hc : (sd k).ρ < avoid (sd k).q := by
      rw [rho_flow]
      show 2 - k < k / 2 - 2
      linarith
    have hrep := (h28 (sd k) (good hk) hk.2 hc).1
    filter_upwards [ae_twin hk hG hF hrep θ rs_dense z,
      ae_all_iff.2 fun j => fresh (rs j + z)] with h h1 h2 s ε hε
    obtain ⟨j, u, hu, g⟩ := h1 s
    obtain ⟨i, v, v', hv, hfi, g', h3⟩ := h2 j u hu ε hε
    refine ⟨i, v, v', hv, hfi, g.trans g', ?_⟩
    rwa [g.pos] at h3

end IGBlueprint.Lib.N29_12Fin
