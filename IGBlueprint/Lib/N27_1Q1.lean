import IGBlueprint.Lib.N27_1Q1Hist
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.S22
import IGBlueprint.S23

/-!
# Node 27.1, piece Q1: shrinking trials at constant times give shrinking trials at all stops

`of_fixed`: a stop `T` is approximated from the right by live rational times `q`. On `{T ≤ q}` the visit and the
choice of indices are recovered from the history at `q` (`recovered_at`), the visit is still isolated
(`isolated_later`), and a trial at `q` inside a small set is a trial at `T` (`trial_back`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N28_2Fin (Fine)

/-- `ShrinkingTrials` at constant times. -/
def FixedTrials (k : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (q : ℝ) (s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Recovers P (fun x => Ray.history V (γ x 0) q) (fun x => (s x, i x)) →
      ∀ᵐ x ∂P, Ray.live V (γ x 0) q → s x < q → (a x 0).isolatedIn ((a x 0).I ∩ Iic q) (s x) →
        (a x 0).pos (s x) ≠ z 0 → Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
        (a x 0).approaching (s x) e (z ∘ i x) →
        ∀ O ∈ 𝓝 ((a x 0).pos (s x)), ∃ᶠ n in atTop, (a x 0).trial (a x (i x n)) k e q O

/-! ### Two passages -/

/-- A visit isolated up to `T` is isolated up to a slightly later time. -/
theorem isolated_later {a : Passage} {s T q : ℝ} (hTq : T ≤ q) (h : a.isolatedIn (a.I ∩ Iic T) s)
    {A B : Set ℂ} (hB : IsOpen B) (hAB : Disjoint A B) (hs : a.pos s ∈ B)
    (hA : ∀ t ∈ Icc T q, a.pos t ∈ A) : a.isolatedIn (a.I ∩ Iic q) s := by
  refine ⟨h.1, ⟨h.2.1.1, h.2.1.2.trans hTq⟩, fun N hN hc => ?_⟩
  have h1 : a.pos '' ((a.I ∩ Iic q) \ N) ⊆ a.pos '' ((a.I ∩ Iic T) \ N) ∪ A := by
    rintro _ ⟨t, ⟨⟨h2, h3⟩, h4⟩, rfl⟩
    rcases le_total t T with h5 | h5
    · exact .inl ⟨t, ⟨⟨h2, h5⟩, h4⟩, rfl⟩
    · exact .inr (hA t ⟨h5, h3⟩)
  have h2 := closure_mono h1 hc
  rw [closure_union] at h2
  rcases h2 with h2 | h2
  · exact h.2.2 N hN h2
  · exact disjoint_left.1 (hAB.closure_left hB) h2 hs

/-- **A trial at a later time inside a small set is a trial at the stop.** -/
theorem trial_back {a b : Passage} {k q T : ℝ} {e : Side} {O O' : Set ℂ} (hT : T ∈ a.I) (hTq : T ≤ q)
    (hO : O' ⊆ O) (hsep : ∀ t ∈ Icc T q, a.pos t ∉ O') (h : a.trial b k e q O') : a.trial b k e T O := by
  obtain ⟨s, t, ⟨-, -, hiso, hfr, hpos, hdis⟩, hear, hsig, hoff⟩ := h
  have hmem : a.pos s ∈ O' := by
    rw [hpos]
    exact hear (subset_closure ⟨t, hfr.2.1, rfl⟩)
  have hsT : s < T := by
    by_contra h1
    exact hsep s ⟨not_lt.1 h1, hiso.2.1.2⟩ hmem
  have hsub : a.I ∩ Iic T ⊆ a.I ∩ Iic q := inter_subset_inter_right _ (Iic_subset_Iic.2 hTq)
  refine ⟨s, t, ⟨hT, hsT, ⟨hiso.1, ⟨hiso.2.1.1, hsT.le⟩, fun N hN hc => ?_⟩, hfr, hpos,
    hdis.mono_right (image_mono hsub)⟩, hear.trans hO, hsig, hoff.mono fun u hu hc => ?_⟩
  · exact hiso.2.2 N hN (closure_mono (image_mono (sdiff_subset_sdiff_left hsub)) hc)
  · exact hu (closure_mono (image_mono hsub) hc)

/-! ### Regular samples -/

theorem ae_frz {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {p : Seed} (hp : p.good)
    (hb : b.fits p) {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, Frz (around b.U z) (γ x) := by
  have key : ∀ᵐ x ∂P, Rg p (around b.U z) (γ x) := by
    obtain ⟨hz, -, hs⟩ := hs
    rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
    · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact N25_1Fin.rg_proper (N25_1Fin.exitLaws_of IGBlueprint.n22_1 hp
        (N30_2Around.properData_around _ h1 hU h3 h2 hz)) hs'
    · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
      have hfull := (N25_1Fin.entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp).full
      rw [← he.2] at hfull
      filter_upwards [hal, ae_of_ae_map he.1 hfull] with x ⟨j, _, hj⟩ hx
      rw [hj, N25_1Fin.around_top hU]
      exact N25_1Fin.rg_plane hx j
  exact key.mono fun x hx => ⟨fun i => (hx.adm i).good, (hx.adm 0).fixed⟩

theorem good_flow {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  show -2 < 2 - k + fullTurn * 0 / lam k
  have := hk.2; have h2 := hk.1
  simp; linarith

/-- **Piece Q1.** -/
theorem of_fixed {k : ℝ} (hk : flowing k) (h : FixedTrials k) : ShrinkingTrials k := by
  intro Ω _ b P z θ f γ hf T s i e V X a hT hR
  have hp : (Seed.flow k 0 0).good := good_flow hk
  have hs := hf.2.2.2.2.1 0
  have hfine : ∀ᵐ x ∂P, Fine V (γ x 0) := N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hf.2.1 hs
  have hfrz : ∀ᵐ x ∂P, Frz V (X x) := ae_frz hp hf.2.1 hs
  obtain ⟨-, r, hr, hre⟩ := hR
  have hq : ∀ q : ℚ, ∃ g : Ω → ℝ × (ℕ → ℕ), Recovers P (fun x => Ray.history V (X x) q) g ∧
      ∀ᵐ x ∂P, T x ≤ q → g x = (s x, i x) := fun q => by
    obtain ⟨g, h1, h2⟩ := recovered_at hs.2.1 hfrz hT.1 hr (q : ℝ) (0, fun _ => 0)
    refine ⟨g, h1, ?_⟩
    filter_upwards [h2, hre] with x a b hx
    rw [a hx, b]
  choose g hg hgs using hq
  have hall : ∀ᵐ x ∂P, ∀ q : ℚ, Ray.live V (γ x 0) q → (g q x).1 < q →
      (a x 0).isolatedIn ((a x 0).I ∩ Iic (q : ℝ)) (g q x).1 → (a x 0).pos (g q x).1 ≠ z 0 →
      Function.Injective (z ∘ (g q x).2) → (∀ n, (g q x).2 n ≠ 0) →
      (a x 0).approaching (g q x).1 e (z ∘ (g q x).2) →
      ∀ O ∈ 𝓝 ((a x 0).pos (g q x).1), ∃ᶠ n in atTop, (a x 0).trial (a x ((g q x).2 n)) k e q O :=
    ae_all_iff.2 fun q => h b P z θ f γ hf q (fun x => (g q x).1) (fun x => (g q x).2) e (hg q)
  filter_upwards [hfine, hT.2, hall, ae_all_iff.2 hgs] with x hx hlive hx1 hx2 hsT hiso hz0 hinj hne happ O hO
  have hTI : T x ∈ (a x 0).I := hlive
  have hopen : IsOpen (a x 0).I := N28_2Fin.isOpen_alive hx.walks
  have hpath : N28_2Fin.IsPath (a x 0) := hx.isPath
  have hne' : (a x 0).pos (T x) ≠ (a x 0).pos (s x) := fun he => by
    refine hiso.2.2 (Iio (T x)) (Iio_mem_nhds hsT) ?_
    rw [← he]
    exact subset_closure ⟨T x, ⟨⟨hTI, mem_Iic.2 le_rfl⟩, fun h => lt_irrefl _ (mem_Iio.1 h)⟩, rfl⟩
  obtain ⟨A, B, hA, hB, hTA, hsB, hAB⟩ := t2_separation hne'
  have hev : ∀ᶠ t in 𝓝 (T x), t ∈ (a x 0).I ∧ (a x 0).pos t ∈ A :=
    Filter.Eventually.and (hopen.mem_nhds hTI) ((hpath.cont.continuousAt (hopen.mem_nhds hTI)).eventually (hA.mem_nhds hTA))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show T x < T x + ε by linarith)
  have hnear : ∀ t ∈ Icc (T x) (q : ℝ), t ∈ (a x 0).I ∧ (a x 0).pos t ∈ A := fun t ht => by
    refine hball t ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgq := hx2 q hq1.le
  have h1 := hx1 q
  rw [hgq] at h1
  have h2 := h1 (hnear q ⟨hq1.le, le_rfl⟩).1 (hsT.trans hq1)
    (isolated_later hq1.le hiso hB hAB hsB fun t ht => (hnear t ht).2) hz0 hinj hne happ (O ∩ B)
    (inter_mem hO (hB.mem_nhds hsB))
  exact h2.mono fun n hn => trial_back hTI hq1.le inter_subset_left
    (fun t ht hc => disjoint_left.1 hAB (hnear t ht).2 hc.2) hn

end IGBlueprint.Lib.N27_1Q1
