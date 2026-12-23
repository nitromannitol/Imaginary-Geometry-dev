import IGBlueprint.Lib.N72_11FinRead
import IGBlueprint.Lib.N72_2FinFpA
import IGBlueprint.Lib.N57_1FinBra
import IGBlueprint.Lib.N61_3FinPln
import IGBlueprint.Lib.N47_4FinRng
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 72.11: the three claims from the chord (deterministic)

`old_mem`: a point of the radial path which is not a limit of the free domain is on the prefix. `core`: the three claims for an interval which is
read from the pole `e₁` (`Reread`), if the prefix is a part of the image of a curve `X` with `Tail` and `Late`.
-/

set_option autoImplicit false
noncomputable section

open Filter Set Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_11Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_2Fin IGBlueprint.Lib.N72_2Fin.Fo

variable {r : Radial} {t : ℝ≥0}

/-- **A point of the path off the closure of the free domain is on the prefix.** -/
theorem old_mem (hr : Whole r) {z : Sph} (hz : z ∈ r.path.trace) (hn : z ∉ closure (pt '' r.dom t)) : z ∈ (r.arc t).trace := by
  obtain ⟨ζ, h1, rfl⟩ := N61_3Fin.path_mem hr (S := r.trace t ∪ closure (r.dom t)) ((w_compact hr t).isClosed.union isClosed_closure) (fun s => by
    rcases le_total s t with h | h
    · exact Or.inl ⟨s, ⟨zero_le, h⟩, rfl⟩
    · refine Or.inr ?_
      rw [w_dom hr]
      exact N57_1Fin.later hr h) hz
  rw [hr.arc_trace]
  rcases h1 with h1 | h1
  · exact ⟨ζ, h1, rfl⟩
  · exact absurd (image_closure_subset_closure_image OnePoint.continuous_coe ⟨ζ, h1, rfl⟩) hn

/-- Near a free point of the circle the disc is in the free domain. -/
theorem free_ball (hr : Whole r) {e : ℝ} (he : cis e ∈ closure (r.dom t) \ r.trace t) : ∃ δ > 0, ball (cis e) δ ∩ D ⊆ r.dom t := by
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 (w_compact hr t).isClosed.isOpen_compl (cis e) he.2
  obtain ⟨u, hu, hua⟩ := Metric.mem_closure_iff.1 he.1 δ hδ
  refine ⟨δ, hδ, ?_⟩
  rw [w_dom hr] at hu ⊢
  rw [connectedComponentIn_eq hu]
  exact IsPreconnected.subset_connectedComponentIn ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    ⟨by rwa [mem_ball, dist_comm], (connectedComponentIn_subset _ _ hu).1⟩ fun v hv => ⟨hv.2, hd hv.1⟩

/-- A connected set of the disc off the prefix which comes near a free point of the circle is in the free domain. -/
theorem conn_free (hr : Whole r) {e : ℝ} (he : cis e ∈ closure (r.dom t) \ r.trace t) {G : Set Sph} (hG : IsPreconnected G)
    (hd : G ⊆ disc \ pt '' r.trace t) (hc : cpt e ∈ closure G) : G ⊆ pt '' r.dom t := by
  obtain ⟨δ, hδ, hb⟩ := free_ball hr he
  have hsub : pt '' (pt ⁻¹' G) = G := image_preimage_eq_of_subset fun x hx => by
    obtain ⟨v, -, h⟩ := (hd hx).1; exact ⟨v, h⟩
  have hoff : pt ⁻¹' G ⊆ D \ r.trace t := fun v hv => by
    obtain ⟨⟨u, hu, h⟩, h2⟩ := hd hv
    rw [OnePoint.coe_injective h] at hu
    exact ⟨hu, fun h3 => h2 ⟨v, h3, rfl⟩⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hvG⟩ := mem_closure_iff.1 hc (pt '' ball (cis e) δ) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    ⟨_, mem_ball_self hδ, rfl⟩
  have hvd : v ∈ r.dom t := hb ⟨hv, (hoff hvG).1⟩
  have hpre : IsPreconnected (pt ⁻¹' G) := by
    rw [← hsub] at hG
    exact OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 hG
  rw [w_dom hr] at hvd ⊢
  rw [connectedComponentIn_eq hvd, ← hsub]
  exact image_mono (hpre.subset_connectedComponentIn hvG hoff)

variable {f g : SphereMap} {X : Curve} {w : Word} {s : Side} {K a b c e₁ τ : ℝ}

/-- **The three claims from the chord.** -/
theorem core (hr : Whole r) (hg : ChordChart g disc (pt 1) (cpt e₁)) (hgi : InjOn g (closure half)) (he : cis e₁ ∈ closure (r.dom t) \ r.trace t)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hX : r.arc t = (X.part 0 τ).map g) (hT : Tail K w X) (hL : Late X) (hR : Reread f g w s a b c) :
    let S := f '' (realPt '' Ioo a b)
    let swallowed := ∀ y ∈ S, y ∉ closure (pt '' r.dom t)
    (swallowed → c ≤ crit K → S ⊆ r.path.trace) ∧
    (swallowed → crit K < c → ∀ u v, a ≤ u → u < v → v ≤ b → ¬ f '' (realPt '' Ioo u v) ⊆ r.path.trace) ∧
    (avoid K ≤ c → Disjoint S (r.arc t).trace ∧ (swallowed → Disjoint S r.path.trace)) := by
  intro S swallowed
  obtain ⟨hXh, hlate⟩ := hL
  obtain ⟨q, hq, hcum, hpt, hint⟩ := hR
  obtain ⟨hfill, hgap, hmiss⟩ := hT s q c hq hcum
  have hcont : ContinuousOn g (closure half) := hg.1.2
  have hrun : ∀ σ ∈ Icc (0 : ℝ) 1, X.run σ ∈ X.trace := fun σ hσ => ⟨σ, hσ, rfl⟩
  have harc : (r.arc t).trace = g '' (X.run '' Icc 0 τ) := by
    have h1 : (X.part 0 τ).trace = X.run '' Icc 0 τ := N15_1.trace_part X le_rfl hτ.1 hτ.2
    rw [hX, N61_3Fin.map_trace, h1]
    rw [h1]
    refine hcont.mono ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact hXh (hrun σ ⟨hσ.1, hσ.2.trans hτ.2⟩)
  have hline : ∀ y : ℝ, realPt y ∈ closure half := fun y => N7_4Fin.pt_mem_closed (z := (y : ℂ)) (by simp)
  have hback : ∀ y : ℝ, g (realPt y) ∈ (r.arc t).trace → realPt y ∈ X.trace := fun y hy => by
    rw [harc] at hy
    obtain ⟨_, ⟨σ, hσ, rfl⟩, h⟩ := hy
    have h1 := hrun σ ⟨hσ.1, hσ.2.trans hτ.2⟩
    rwa [hgi (hXh h1) (hline y) h] at h1
  have hold : swallowed → ∀ y ∈ Ioo a b, f (realPt y) ∈ r.path.trace → f (realPt y) ∈ (r.arc t).trace := fun hs y hy h =>
    old_mem hr h (hs _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
  refine ⟨fun hs hc => ?_, fun hs hc u v hu huv hv hsub => ?_, fun hc => ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨y', h1, h2, h3⟩ := hpt y hy
    obtain ⟨σ, hσ, h4⟩ := hfill hc y' h1 h2
    refine N47_4Fin.arc_sub hr t ?_
    by_contra hn
    have hτσ : τ < σ := by
      by_contra h
      refine hn ?_
      rw [h3, harc, ← h4]
      exact ⟨_, ⟨σ, ⟨hσ.1, not_lt.1 h⟩, rfl⟩, rfl⟩
    obtain ⟨C, hC, hCh, hC1, hC2⟩ := hlate τ ⟨hτ.1, hτσ.trans_le hσ.2⟩ σ ⟨hτσ.le, hσ.2⟩
    have hCc : C ⊆ closure half := fun x hx => subset_closure (hCh hx).1
    have hcl : ∀ x ∈ closure half, x ∈ closure C → g x ∈ closure (g '' C) := fun x hx h =>
      ((hcont x hx).mono hCc).mem_closure_image h
    have hG : g '' C ⊆ pt '' r.dom t := by
      refine conn_free hr he (hC.image _ (hcont.mono hCc)) ?_ (hg.2.2 ▸ hcl pole N17_2Chart.pole_mem hC2)
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hg.1.1.2.2.1.mapsTo (hCh hx).1, ?_⟩
      rw [← hr.arc_trace, harc]
      rintro ⟨_, ⟨ρ, hρ, rfl⟩, h⟩
      refine (hCh hx).2 ⟨ρ, hρ, hgi (hXh (hrun ρ ⟨hρ.1, hρ.2.trans hτ.2⟩)) (hCc hx) h⟩
    refine hs _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ?_
    rw [h3, ← h4]
    exact closure_mono hG (hcl _ (hXh (hrun σ hσ)) hC1)
  · obtain ⟨u', v', h1, h2⟩ := hint u v hu huv hv
    obtain ⟨y', h3, h4⟩ := hgap hc u' v' h1 fun y hy => (h2 y hy).1
    obtain ⟨-, y, h5, h6⟩ := h2 y' h3
    refine h4 (hback y' ?_)
    rw [← h6]
    exact hold hs y ⟨hu.trans_lt h5.1, h5.2.trans_le hv⟩ (hsub ⟨_, ⟨y, h5, rfl⟩, rfl⟩)
  · have h0 : Disjoint S (r.arc t).trace := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ h
      obtain ⟨y', h1, h2, h3⟩ := hpt y hy
      rw [h3] at h
      exact hmiss hc y' h1 h2 (hback y' h)
    refine ⟨h0, fun hs => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ h
    exact Set.disjoint_left.1 h0 ⟨_, ⟨y, hy, rfl⟩, rfl⟩ (hold hs y hy h)

end IGBlueprint.Lib.N72_11Fin
