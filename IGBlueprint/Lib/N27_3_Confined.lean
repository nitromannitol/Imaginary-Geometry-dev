import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_3_Continuation
import IGBlueprint.Lib.N27_3_Cover
import IGBlueprint.Lib.N27_3_Helpers

/-! Node 27.3, piece `confined`: the short helpers. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- The arc of a sampled ray with its stages in order. -/
theorem arc_ray {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ}
    (hr : N27_1.regularLog (around U z) γ)
    (hc : Ray.consistent (exhauster (around U z)) γ)
    (he : Exhausts (around U z) (exhauster (around U z)))
    (hreg : ∀ n, γ n ∈ N20_0.planeCont ∧ Tendsto (γ n).η atBot (𝓝 0)) :
    Arc (points U) (Passage.ray U z γ k θ) := by
  obtain ⟨hl, hpos⟩ := N27_1.ArcSample hr k θ
  obtain ⟨-, -, hdown, hcont, htail, hloc⟩ := hl
  have ho := N27_1.StageOrder he hc hreg
  have hmono : StrictMono (Ray.endTime (around U z) γ) :=
    strictMono_nat_of_lt_succ fun m => (ho m).1
  have hstage : ∀ n t, t ≤ Ray.endTime (around U z) γ n →
      Ray.atPoint U z γ t = (γ n).η t + z := by
    intro n t ht
    unfold Ray.atPoint
    rw [(N27_1.ReadLogStage ho ht).2]
    show (γ n).η (min t t) + z = (γ n).η t + z
    rw [min_self]
  have hI : ∀ t, t ∈ (Passage.ray U z γ k θ).I ↔ ∃ n, t ≤ Ray.endTime (around U z) γ n :=
    fun t => Iff.rfl
  have hopen : ∀ n, IsOpen (points (exhauster (around U z) n)) := fun n =>
    (exhauster (around U z) n).2
  have hsubU : ∀ n, points (exhauster (around U z) n) ⊆ points (around U z) := fun n w hw => by
    rw [← he.2]; exact mem_iUnion.2 ⟨n, hw⟩
  have hmem : ∀ t ∈ (Passage.ray U z γ k θ).I, (Passage.ray U z γ k θ).pos t ∈ points U := by
    intro t ht
    obtain ⟨n, hn⟩ := (hI t).1 ht
    have hlt : t < Ray.endTime (around U z) γ (n+1) := hn.trans_lt (ho n).1
    rw [hpos t ht, hstage (n+1) t hlt.le]
    exact N30_1SelectedCut.mem_around_iff.1 (hsubU (n+1) ((hc (n+1)).1.2.1 t hlt))
  refine ⟨hdown, hcont, fun t ht => (hloc t ht).2, hmem,
    ⟨z, htail, fun t ht => (hloc t ht).1⟩, Ray.endTime (around U z) γ 0, ?_⟩
  intro K hK hKU
  have hK' : IsCompact ((fun w => w - z) '' K) :=
    hK.image (continuous_id.sub continuous_const)
  have hcover : (fun w => w - z) '' K ⊆ ⋃ n, points (exhauster (around U z) n) := by
    rw [he.2]
    rintro _ ⟨w, hw, rfl⟩
    exact N30_1SelectedCut.mem_around_iff.2 (by rw [sub_add_cancel]; exact hKU hw)
  have hinc : Monotone fun n => points (exhauster (around U z) n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (he.1 n).2.2
  obtain ⟨N, hN⟩ := hK'.elim_directed_cover _ hopen hcover hinc.directed_le
  refine ⟨Ray.endTime (around U z) γ N, fun T hT => ?_⟩
  have hTN : T ≤ Ray.endTime (around U z) γ N := by
    by_contra h
    have h1 := hT _ ⟨hmono.monotone (Nat.zero_le N), not_le.1 h⟩
    refine (hc N).1.1 (hN ⟨_, h1.2, ?_⟩)
    show (Passage.ray U z γ k θ).pos (Ray.endTime (around U z) γ N) - z = _
    rw [hpos _ h1.1, hstage N _ le_rfl, add_sub_cancel_right]
    rfl
  exact ⟨hTN, (hI T).2 ⟨N, hTN⟩⟩

theorem confined {k : ℝ} (hk : flowing k) (hs : ShrinkingTrials k)
    (hf : First k) (hc : ContinueAt k) : ShortHelpers k := by
  intro Ω _ b P z θ h γ ho hd
  have pair : ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t := by
    intro Ω _ b P z θ h γ ho
    filter_upwards [hf b P z θ h γ ho, hc b P z θ h γ ho] with x h1 h2
    exact ⟨h1, h2⟩
  have harcs : ∀ᵐ x ∂P, ∀ m, Arc (points b.U) (Passage.ray b.U (z m) (γ x m) k θ) := by
    have h1 : ∀ᵐ x ∂P, ∀ m, (∀ n, γ x m n ∈ N20_0.planeCont ∧
        Tendsto (γ x m n).η atBot (𝓝 0)) ∧
        Ray.consistent (exhauster (around b.U (z m))) (γ x m) := by
      rw [ae_all_iff]
      intro m
      obtain ⟨a1, a2, -⟩ := N27_1.LabelRegular ho m
      exact a1.and a2
    filter_upwards [h1, N27_1.FamilyLog ho] with x hx hr m
    exact arc_ray (hr m) (hx m).2 (N27_1.LabelRegular ho m).2.2 (hx m).1
  have he : ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
      ∀ m : ℕ, m ≠ 0 → ∀ s t v,
        (s < v ∧ Icc s v ⊆ (a 0).I ∧ ∀ y ∈ Icc s v, (a 0).fresh y) → t ∈ (a m).I →
        (a m).fresh t → (a 0).pos s = (a m).pos t →
        Disjoint ((a m).pos '' ((a m).I ∩ Iio t)) ((a 0).earlier v) →
        (a 0).matchedOut (a m) k s t →
        (∀ u w, (a 0).freshAt (a m) u w → (a 0).matchedIn (a m) k u w →
          (a 0).matchedOut (a m) k u w) →
        ∃ w ∈ (a m).I, t < w ∧ (a 0).agreesOn (a m) k s v t w ∧
          (t < w ∧ Icc t w ⊆ (a m).I ∧ ∀ y ∈ Icc t w, (a m).fresh y) := by
    filter_upwards [harcs] with x hx
    intro a m _ s t v hfr htI hbt hpos hdis h0 hpers
    obtain ⟨w, hwI, htw, hag, hsub, hfb⟩ := extend (hx 0) (hx m) hfr.1 hfr.2.1 hfr.2.2
      htI hbt hpos hdis h0 hpers
    exact ⟨w, hwI, htw, hag, htw, hsub, hfb⟩
  exact helpers hs pair b P z θ h γ ho hd (cover ho) he

end IGBlueprint.Lib.N27_3
