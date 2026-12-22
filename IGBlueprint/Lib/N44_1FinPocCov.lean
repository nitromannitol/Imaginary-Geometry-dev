import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N31_7FinDefs

/-!
# Node 44.1: the rays of a dense list cover a plane ray by short pieces

`ae_near`: near each time `s` the ray from `z` is a part of a ray from the list whose whole past is near the point at the time `s`.
This is the first clause of 27.3 for the rays of one plane field, for a general dense list, as in `N29_12Fin.ae_cover`; for
`k ≤ 8/3` each time is fresh. `cover_trace`: finitely many rays from the list, each up to a time before which it stays in `V`, cover
the part of the ray from `z` in a bounded set `O` with closure in `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N31_7Fin (tr)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- Short helpers of 27.3 from a dense list. -/
theorem ae_short_list (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) {d : ℕ → ℂ} (hd : DenseRange d) :
    ∀ᵐ h ∂plaw (sd k), ∀ r u v, r < u → u < v → (∀ s ∈ Icc r v, Fr (ln F θ z h) s) →
      ∀ O ∈ 𝓝 (ln F θ z h r), ∃ i, ∃ s ∈ Ioo r u, ∃ t w, t < w ∧ ln F θ (d i) h '' Iic t ⊆ O ∧
        ∃ ς : ℝ → ℝ, ς s = t ∧ ς v = w ∧ Fol (ln F θ z h) (ln F θ (d i) h) s v ς := by
  have hprob := isProb_plaw (good hk)
  let ζ : ℕ → ℂ := fun i => Nat.casesOn i z d
  choose S hSm hS hS' using fun i => exists_ray_sample hk hF θ (ζ i)
  have hγ : Measurable fun (h : PlaneField) i => S i h := measurable_pi_iff.2 hSm
  have hfam : OrdinaryFamily (.plane (sd k).r) k (plaw (sd k)) ζ (fun _ => θ) id (fun h i => S i h) :=
    ⟨hk, fits_plane hk, hprob, ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i, indep_graph measurable_id hγ⟩
  have hd : denseList (⊤ : Window) (fun i => ζ (i + 1)) := ⟨subset_univ _, by
    have : range (fun i => ζ (i + 1)) = range d := rfl
    rw [this, hd.closure_range]; exact subset_univ _⟩
  have h1 := (N29_12Fin.frozen27_3 k hk).1 _ _ ζ θ id _ hfam hd
  filter_upwards [h1, ae_all_iff.2 hS', ae_all_iff.2 fun i => ae_ray hk hF θ (ζ i)] with h h2 h3 h4 r u v hru huv hfr O hO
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
  change (Passage.ray ⊤ (ζ 0) (S 0 h) k θ).piece s v = (Passage.ray ⊤ (ζ (i + 1)) (S (i + 1) h) k θ).piece t w at hp
  rw [piece_arc, piece_arc, (key 0).2.1, (key (i + 1)).2.1] at hp
  obtain ⟨ς, e1, e2, e3⟩ := fol_of_piece hsv htw (fun q _ => ((h4 0).ridge z).arc q)
    (fun q _ => ((h4 (i + 1)).ridge (d i)).arc q) hp
  refine ⟨i, s, hs, t, w, htw, ?_, ς, e1, e2, e3⟩
  change (Passage.ray ⊤ (ζ (i + 1)) (S (i + 1) h) k θ).earlier t ⊆ O at hO'
  unfold Passage.earlier at hO'
  rw [(key (i + 1)).1, (key (i + 1)).2.1, univ_inter] at hO'
  exact subset_closure.trans hO'

/-- Near the time `s` the path `x` is in the past of the path `y` before `t`, and this past is in `O`. -/
def Near (x y : ℝ → ℂ) (s : ℝ) (O : Set ℂ) : Prop :=
  ∃ N ∈ 𝓝 s, ∃ t, (∀ q ≤ t, y q ∈ O) ∧ ∀ r ∈ N, ∃ q ≤ t, y q = x r

/-- **Short pieces of rays from the list at every time.** -/
theorem ae_near (hk : flowing k) (hk' : k ≤ 8 / 3) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) {d : ℕ → ℂ}
    (hd : DenseRange d) : ∀ᵐ h ∂plaw (sd k), ∀ s, ∀ O ∈ 𝓝 (ln F θ z h s), ∃ i, Near (ln F θ z h) (ln F θ (d i) h) s O := by
  filter_upwards [ae_short_list hk hF θ z hd, ae_ray hk hF θ z, ae_injective hk hk' hF θ z] with h h1 h2 h3 s O hO
  have hc : Continuous (ln F θ z h) := (h2.ridge z).cont
  have hfr : ∀ s, Fr (ln F θ z h) s := fun s =>
    fr_of_ridge (h2.ridge z) (h2.ne_seed s) fun r hr => fun he => hr.ne (h3 he)
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hO))
  have hball : ∀ q ∈ Icc (s - δ / 2) (s + δ / 2), ln F θ z h q ∈ interior O := fun q hq => h4 (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
  obtain ⟨i, s₁, hs₁, t, w, htw, hO', ς, e1, e2, hς⟩ := h1 (s - δ / 2) s (s + δ / 2) (by linarith) (by linarith)
    (fun q _ => hfr q) (interior O) (isOpen_interior.mem_nhds (hball _ ⟨le_rfl, by linarith⟩))
  refine ⟨i, Icc s₁ (s + δ / 2), Icc_mem_nhds hs₁.2 (by linarith), w, fun q hq => ?_, fun r hr => ⟨ς r, ?_, hς.pos r hr⟩⟩
  · rcases le_total q t with h5 | h5
    · exact interior_subset (hO' ⟨q, h5, rfl⟩)
    · obtain ⟨r, hr, -, h6⟩ := Fol.img hς (by linarith [hs₁.2]) (q := q) ⟨by rw [e1]; exact h5, by rw [e2]; exact hq⟩
      rw [h6]
      exact interior_subset (hball r ⟨by linarith [hr.1, hs₁.1], hr.2⟩)
  · rw [← e2]
    exact hς.mono.monotoneOn hr ⟨by linarith [hs₁.2], le_rfl⟩ hr.2

/-- **Finitely many rays from the list cover the ray in a bounded set.** -/
theorem cover_trace {x : ℝ → ℂ} {i₀ : ℕ} {d : ℕ → ℂ} {y : ℕ → ℝ → ℂ} (hx : Ridge x (d i₀)) (hxy : y i₀ = x)
    (hy : ∀ i, Ridge (y i) (d i)) (hn : ∀ s, ∀ O ∈ 𝓝 (x s), ∃ i, Near x (y i) s O) {O V : Set ℂ} (hO : Bornology.IsBounded O)
    (hV : IsOpen V) (hOV : closure O ⊆ V) (h0 : d i₀ ∈ V) : ∃ M : Finset ℕ, (∀ i ∈ M, d i ∈ V) ∧
      ∀ p ∈ tr x (d i₀) ∩ closure O, ∃ i ∈ M, p = d i ∨ ∃ t, (∀ q ≤ t, y i q ∈ V) ∧ p = y i t := by
  classical
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hx.bot.eventually (hV.mem_nhds h0))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hx.top.eventually (show (closure O)ᶜ ∈ Bornology.cobounded ℂ from
    Bornology.isBounded_def.1 hO.closure))
  have hC : IsCompact (Icc a b ∩ x ⁻¹' closure O) := isCompact_Icc.inter_right (isClosed_closure.preimage hx.cont)
  have key : ∀ s ∈ Icc a b ∩ x ⁻¹' closure O, ∃ i, d i ∈ V ∧ Near x (y i) s V := fun s hs => by
    obtain ⟨W, hW, hWc, hWV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds (hOV hs.2))
    obtain ⟨i, N, hN, t, h1, h2⟩ := hn s W hW
    refine ⟨i, hWV (hWc.mem_of_tendsto (hy i).bot ?_), N, hN, t, fun q hq => hWV (h1 q hq), h2⟩
    filter_upwards [Iic_mem_atBot t] with q hq using h1 q hq
  choose! i hi N hN t h1 h2 using key
  obtain ⟨J, hJ, hcov⟩ := hC.elim_nhds_subcover N hN
  refine ⟨insert i₀ (J.image i), fun j hj => ?_, fun p hp => ?_⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h0
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
      exact hi s (hJ s hs)
  · rcases hp.1 with h3 | ⟨s, rfl⟩
    · exact ⟨i₀, Finset.mem_insert_self _ _, Or.inl h3⟩
    · rcases le_or_gt s a with h3 | h3
      · refine ⟨i₀, Finset.mem_insert_self _ _, Or.inr ⟨s, fun q hq => ?_, by rw [hxy]⟩⟩
        rw [hxy]; exact ha q (hq.trans h3)
      · have h4 : s ≤ b := le_of_not_gt fun h5 => hb s h5.le hp.2
        obtain ⟨r, hr, h5⟩ := mem_iUnion₂.1 (hcov ⟨⟨h3.le, h4⟩, hp.2⟩)
        obtain ⟨q, hq, h6⟩ := h2 r (hJ r hr) s h5
        exact ⟨i r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem i hr), Or.inr
          ⟨q, fun q' hq' => h1 r (hJ r hr) q' (hq'.trans hq), h6.symm⟩⟩

end IGBlueprint.Lib.N44_1Fin
