import IGBlueprint.Lib.N52_1FinDefs
import IGBlueprint.Lib.N36_1FinOrd

/-!
# Node 52.1: small gate pairs at fresh contacts

`Box` is transported along a track (`box_track`). `box_of_pairs`, `fresh_boxes`: small gate pairs at the fresh contacts of two
rays, by the construction of nodes 27.5 and 36.1, whose leads are kept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N36_1Fin

variable {k : ℝ} {T : GatePair → Set HField} {O : Window} {h : Fld O} {B : Set ℂ} {c c' : ℕ → Passage}
  {a b a' b' : Passage} {s t : ℝ} {e : Side}

/-- Small gate pairs at a contact on one side. -/
def BoxRule (k : ℝ) (T : GatePair → Set HField) (a b : Passage) (s t : ℝ) : Prop :=
  ¬ a.sameIn b s t → ∀ e, a.onSide b s t e → a.noCommonNear b s t → ∀ δ > 0, Box k T a b s t e δ

theorem lead_rail {C : GateChart} {v : Passage} {τ : ℝ → ℝ} {s₀ s₁ : ℝ} {n : ℤ} (h : Lead k C a v τ s₀ s₁ n) :
    Rail C a v τ s₀ s₁ := ⟨h.lt, h.cont, h.mono, h.zero, h.gate, h.cap, h.pos⟩

theorem rail_track {C : GateChart} {v : Passage} {τ σ : ℝ → ℝ} {r u s₀ s₁ : ℝ} (ht : Track a a' k r u σ) (h0 : r ≤ s₀)
    (h01 : s₀ < s₁) (h1 : s₁ ≤ u) (h : Rail C a' v τ (σ s₀) (σ s₁)) : Rail C a v (τ ∘ σ) s₀ s₁ := by
  have hsub : Icc s₀ s₁ ⊆ Icc r u := Icc_subset_Icc h0 h1
  have hm : ∀ y ∈ Icc s₀ s₁, σ y ∈ Icc (σ s₀) (σ s₁) := fun y hy =>
    ⟨ht.mono.monotoneOn (hsub ⟨le_rfl, h01.le⟩) (hsub hy) hy.1, ht.mono.monotoneOn (hsub hy) (hsub ⟨h01.le, le_rfl⟩) hy.2⟩
  have hm' : ∀ y ∈ Ioc s₀ s₁, σ y ∈ Ioc (σ s₀) (σ s₁) := fun y hy =>
    ⟨ht.mono (hsub ⟨le_rfl, h01.le⟩) (hsub ⟨hy.1.le, hy.2⟩) hy.1, (hm y ⟨hy.1.le, hy.2⟩).2⟩
  exact ⟨h01, h.cont.comp (ht.cont.mono hsub) hm, h.mono.comp (ht.mono.mono hsub) hm, h.zero, h.gate,
    fun y hy => h.cap _ (hm' y hy), fun y hy => (h.pos _ (hm' y hy)).trans (ht.pos y (hsub ⟨hy.1.le, hy.2⟩))⟩

theorem Box.mono {T' : GatePair → Set HField} (hT : ∀ g, T g ⊆ T' g) {δ : ℝ} (H : Box k T a b s t e δ) :
    Box k T' a b s t e δ := by
  obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, h1, h2, h3⟩ := H
  exact ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, h1, hT g h2, h3⟩

/-- A small box around `σ s` comes from a small box around `s`. -/
theorem track_small {σ : ℝ → ℝ} {r u : ℝ} (ht : Track a a' k r u σ) (hs : s ∈ Ioo r u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ x y, σ s - ε < x → x < σ s → σ s < y → y < σ s + ε → ∃ s₀ s₁, σ s₀ = x ∧ σ s₁ = y ∧ r ≤ s₀ ∧ s₁ ≤ u ∧
      s - δ < s₀ ∧ s₀ < s ∧ s < s₁ ∧ s₁ < s + δ := by
  have hsm : s ∈ Icc r u := Ioo_subset_Icc_self hs
  set l := max r (s - δ / 2) with hl
  set w := min u (s + δ / 2) with hw
  have l1 : l < s := max_lt hs.1 (by linarith)
  have w1 : s < w := lt_min hs.2 (by linarith)
  have l2 : l ∈ Icc r u := ⟨le_max_left _ _, l1.le.trans hs.2.le⟩
  have w2 : w ∈ Icc r u := ⟨hs.1.le.trans w1.le, min_le_left _ _⟩
  have l3 : s - δ < l := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have w3 : w < s + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have m1 := ht.mono l2 hsm l1
  have m2 := ht.mono hsm w2 w1
  refine ⟨min (σ s - σ l) (σ w - σ s), lt_min (by linarith) (by linarith), fun x y h1 h2 h3 h4 => ?_⟩
  have e1 := min_le_left (σ s - σ l) (σ w - σ s)
  have e2 := min_le_right (σ s - σ l) (σ w - σ s)
  obtain ⟨s₀, i1, i2⟩ := intermediate_value_Icc l1.le (ht.cont.mono (Icc_subset_Icc l2.1 hs.2.le))
    (show x ∈ Icc (σ l) (σ s) from ⟨by linarith, h2.le⟩)
  obtain ⟨s₁, i3, i4⟩ := intermediate_value_Icc w1.le (ht.cont.mono (Icc_subset_Icc hs.1.le w2.2))
    (show y ∈ Icc (σ s) (σ w) from ⟨h3.le, by linarith⟩)
  refine ⟨s₀, s₁, i2, i4, l2.1.trans i1.1, i3.2.trans w2.2, l3.trans_le i1.1, lt_of_le_of_ne i1.2 ?_,
    lt_of_le_of_ne i3.1 ?_, i3.2.trans_lt w3⟩
  · rintro rfl; exact h2.ne i2.symm
  · rintro rfl; exact h3.ne i4

/-- **Boxes are transported along tracks.** -/
theorem box_track {σ τ : ℝ → ℝ} {r u r' u' : ℝ} (ha : Track a a' k r u σ) (hb : Track b b' k r' u' τ) (hs : s ∈ Ioo r u)
    (ht : t ∈ Ioo r' u') (wa : N28_2Fin.Twin a a' s (σ s)) (wb : N28_2Fin.Twin b b' t (τ t))
    (H : BoxRule k T a' b' (σ s) (τ t)) : BoxRule k T a b s t := by
  intro hnot e hon hno δ hδ
  obtain ⟨ε₁, hε₁, H₁⟩ := track_small ha hs hδ
  obtain ⟨ε₂, hε₂, H₂⟩ := track_small hb ht hδ
  obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, ρ, ρ', h1, h2, h3, h4, x1, x2, x3, x4, y1, y2, y3, y4, R, R', hsg⟩ :=
    H (fun hh => hnot (sameIn_tr wa.symm wb.symm hh)) e (onSide_tr wa wb hon) (noCommon_tr wa wb hno) (min ε₁ ε₂)
      (lt_min hε₁ hε₂)
  have m1 := min_le_left ε₁ ε₂
  have m2 := min_le_right ε₁ ε₂
  obtain ⟨p, S, rfl, rfl, i1, i2, i3, i4, i5, i6⟩ := H₁ s₀ s₁ (by linarith) x2 x3 (by linarith)
  obtain ⟨q, V, rfl, rfl, j1, j2, j3, j4, j5, j6⟩ := H₂ t₀ t₁ (by linarith) y2 y3 (by linarith)
  exact ⟨g, H', C, O, p, S, q, V, ρ ∘ σ, ρ' ∘ τ, h1, h2, h3, h4, i3, i4, i5, i6, j3, j4, j5, j6,
    rail_track ha i1 (i4.trans i5) i2 R, rail_track hb j1 (j4.trans j5) j2 R', signed_tr wa.symm wb.symm hsg⟩

/-- **Small gate pairs from two families of helpers.** -/
theorem box_of_pairs (W : Pairs k T h B c c') (hk : 0 < chi k)
    (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {α β α' β' : ℝ} (ha : Help a c k α β) (hb : Help b c' k α' β') (hα : α < s) (hβ : s < β) (hα' : α' < t)
    (hβ' : t < β') (pa : IsPath a) (pb : IsPath b) (hst : a.freshAt b s t) (hsB : a.pos s ∈ B)
    (hnot : ¬ a.sameIn b s t) (hon : a.onSide b s t e) (hno : a.noCommonNear b s t)
    {δ : ℝ} (hδ : 0 < δ) : Box k T a b s t e δ := by
  obtain ⟨hs, ht, he⟩ := hst
  have hnr := no_reversal W hT hB hBb ha hb hα hβ hα' hβ' pa pb hs ht hsB
  obtain ⟨N₀, hN₀, M₀, hM₀, near⟩ := onSide_near hon
  obtain ⟨x, x', x1, x2, x3, x4, x5₀⟩ := exists_box (inter_mem hN₀ (Ioo_mem_nhds (sub_lt_self s (half_pos hδ))
    (lt_add_of_pos_right s (half_pos hδ)))) hα hβ
  obtain ⟨y, y', y1, y2, y3, y4, y5₀⟩ := exists_box (inter_mem hM₀ (Ioo_mem_nhds (sub_lt_self t (half_pos hδ))
    (lt_add_of_pos_right t (half_pos hδ)))) hα' hβ'
  have x5 : Ioo x x' ⊆ N₀ := fun r hr => (x5₀ hr).1
  have y5 : Ioo y y' ⊆ M₀ := fun r hr => (y5₀ hr).1
  obtain ⟨i, j, N, N', p₀, p, S, q₀, q, V, σ, τ, w1, w2, w3, w4, C⟩ := cut_of_not_sameIn W hB hBb (ha.mono x1 x4)
    (hb.mono y1 y4) pa pb hs ht he hsB hnot x2 y2 x3 y3
  set a' := c i
  set b' := c' j
  have pa' : IsPath a' := W.path i
  have pb' : IsPath b' := W.path' j
  have hA := C.tail
  have hB := C.tail'
  have i1 : ∀ {y}, y ∈ Ioo p S → y ∈ Ioo p₀ S := fun hy => ⟨hA.lt₀.trans hy.1, hy.2⟩
  have i2 : ∀ {y}, y ∈ Ioo q V → y ∈ Ioo q₀ V := fun hy => ⟨hB.lt₀.trans hy.1, hy.2⟩
  have j1 : ∀ {y}, y ∈ Ioo p S → σ y ∈ Ioo (σ p) (σ S) := fun hy =>
    ⟨hA.track.mono hA.mp (Ioo_subset_Icc_self (i1 hy)) hy.1,
      hA.track.mono (Ioo_subset_Icc_self (i1 hy)) hA.mS hy.2⟩
  have j2 : ∀ {y}, y ∈ Ioo q V → τ y ∈ Ioo (τ q) (τ V) := fun hy =>
    ⟨hB.track.mono hB.mp (Ioo_subset_Icc_self (i2 hy)) hy.1,
      hB.track.mono (Ioo_subset_Icc_self (i2 hy)) hB.mS hy.2⟩
  have tA : ∀ {y}, y ∈ Ioo p S → N28_2Fin.Twin a a' y (σ y) := fun hy => hA.twin hk.ne' pa pa' (i1 hy)
  have tB : ∀ {y}, y ∈ Ioo q V → N28_2Fin.Twin b b' y (τ y) := fun hy => hB.twin hk.ne' pb pb' (i2 hy)
  have lift1 : ∀ {z}, z ∈ Ioo (σ p) (σ S) → ∃ y ∈ Ioo p S, σ y = z := fun {z} hz => by
    obtain ⟨y, hy, rfl⟩ := hA.lift (Ioo_subset_Icc_self hz)
    exact ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; exact lt_irrefl _ hz.1),
      lt_of_le_of_ne hy.2 (by rintro rfl; exact lt_irrefl _ hz.2)⟩, rfl⟩
  have lift2 : ∀ {z}, z ∈ Ioo (τ q) (τ V) → ∃ y ∈ Ioo q V, τ y = z := fun {z} hz => by
    obtain ⟨y, hy, rfl⟩ := hB.lift (Ioo_subset_Icc_self hz)
    exact ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; exact lt_irrefl _ hz.1),
      lt_of_le_of_ne hy.2 (by rintro rfl; exact lt_irrefl _ hz.2)⟩, rfl⟩
  have sub1 : Icc (σ p) (σ S) ⊆ Icc (σ p₀) (σ S) := Icc_subset_Icc (hA.track.maps hA.mp).1 le_rfl
  have sub2 : Icc (τ q) (τ V) ⊆ Icc (τ q₀) (τ V) := Icc_subset_Icc (hB.track.maps hB.mp).1 le_rfl
  have mI1 := sub1.trans hA.fr'.2.1
  have mI2 := sub2.trans hB.fr'.2.1
  have ne1 : σ p ≤ σ S := (hA.track.mono hA.mp hA.mS hA.lt).le
  have ne2 : τ q ≤ τ V := (hB.track.mono hB.mp hB.mS hB.lt).le
  have twA := tA C.hs
  have twB := tB C.ht
  obtain ⟨g, H', G, r, w, m, n, h1, h2, h3, h4, la, lb, h5⟩ := gate_at hT pa' pb' C.cut
    (pa'.contIcc (mI1 ⟨le_rfl, ne1⟩) (mI1 ⟨ne1, le_rfl⟩))
    (pb'.contIcc (mI2 ⟨le_rfl, ne2⟩) (mI2 ⟨ne2, le_rfl⟩)) ((injOn_fresh hA.fr').mono sub1)
    ((injOn_fresh hB.fr').mono sub2) C.sep C.sep' C.first (j1 C.hs) (j2 C.ht)
    (by rw [twA.pos, twB.pos, he]) (fun hh => hnot (sameIn_tr twA.symm twB.symm hh))
    (fun hh => hnr ((twA.co.trans hh).trans twB.symm.co_neg))
    (fun s' hs' t' ht' e' hx => by
      obtain ⟨y, hy, rfl⟩ := lift1 hs'
      obtain ⟨z, hz, rfl⟩ := lift2 ht'
      have h6 := crosses_tr (tA hy).symm (tB hz).symm hx
      exact not_cross (near y (x5 ⟨(w1.trans hA.lt₀).trans hy.1, hy.2.trans w2⟩) z
        (y5 ⟨(w3.trans hB.lt₀).trans hz.1, hz.2.trans w4⟩) h6.1) h6)
    (onSide_tr twA twB hon) (noCommon_tr twA twB hno)
  have hF := hT g H' h2
  have back : a.signed b k s t e (g.height k) :=
    signed_tr (tA C.hs).symm (tB C.ht).symm
      (h5 _ (j1 C.hs) _ (j2 C.ht) (by rw [(tA C.hs).pos, (tB C.ht).pos, he]))
  have l1 := (x5₀ ⟨w1.trans hA.lt₀, hA.lt.trans w2⟩).2
  have l2 := (x5₀ ⟨w1.trans (hA.lt₀.trans hA.lt), w2⟩).2
  have l3 := (y5₀ ⟨w3.trans hB.lt₀, hB.lt.trans w4⟩).2
  have l4 := (y5₀ ⟨w3.trans (hB.lt₀.trans hB.lt), w4⟩).2
  exact ⟨g, H', G, O, p, S, q, V, r ∘ σ, w ∘ τ, h1, h2, hF, h3, by linarith [l1.1], C.hs.1, C.hs.2, by linarith [l2.2],
    by linarith [l3.1], C.ht.1, C.ht.2, by linarith [l4.2], rail_track hA.track hA.lt₀.le hA.lt le_rfl (lead_rail la),
    rail_track hB.track hB.lt₀.le hB.lt le_rfl (lead_rail lb), back⟩

/-- **Small gate pairs at fresh contacts.** -/
theorem fresh_boxes {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (O : Window) (b c : Background)
    (p q : Seed) (l j : Sheet) (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray) (hP : IsProbabilityMeasure P)
    (ha : OnSheet P k b p θ h γ O l) (hb : OnSheet P k c q φ g δ O j) (T : GatePair → Set HField) (hT : Typical k T) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) → ∀ (m n : ℤ) (s t : ℝ),
      let A := Passage.fromRay b.U l.z (γ x) p θ m
      let B := Passage.fromRay c.U j.z (δ x) q φ n
      A.freshAt B s t → A.pos s ∈ points O → l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
        BoxRule k T A B s t := by
  have hS : ∀ k, flowing k → ShrinkingTrials k := fun _ hk => N27_5Closed.shrinkingTrials hk
  have h273 : Frozen27_3 := N27_3Final.n27_3_of hS
  have hcut : ∀ k, flowing k → ∀ T : GatePair → Set HField, Typical k T → PairCuts k T :=
    fun k hk T hT => N27_3K13.pairCuts_of_cuts hk (N27_3Fin.bddCuts hk hT)
  have hcon : ∀ k, flowing k → ConicHelp k := fun k hk =>
    conicHelp_of (N27_5FinHR.heightRead hk) (conicPath_of (N27_5Closed.conicPathG hk))
  have hchi : 0 < chi k := chi_pos hk
  set T' : GatePair → Set HField := fun g => T g ∩ {h | GateFacts k g h} with hT'd
  have hT' : Typical k T' := typical_facts hk hT
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  have hk4 : p.q < 4 := a2 ▸ hk.2
  have hk4' : q.q < 4 := b2 ▸ hk.2
  have fa := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 a1 hk4 a3 a5
  have fb := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 b1 hk4' b3 b5
  have key : ∀ᵐ x ∂P, ∀ (m n : ℤ) (c₀ : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) → ball (ratC c₀) ρ ⊆ points O →
      l.field O p (h x) = j.field O q (g x) → ∀ s t : ℝ,
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ ball (ratC c₀) (ρ / 2) →
        l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
          BoxRule k T A B s t := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 fun c₀ => ae_all_iff.2 fun ρ => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ ball (ratC c₀) ρ ⊆ points O
    swap
    · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hc
    obtain ⟨hρ, hball⟩ := hc
    set V := ballWin (ratC c₀) ρ with hVd
    set O₁ := ballWin (ratC c₀) (ρ / 2) with hOd
    obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC c₀) hρ
    have hVO : V ≤ O := by show points V ⊆ points O; rw [hVd, points_ball]; exact hball
    have hOV : insideCompactly O₁ V := inside_disc (by linarith)
    have hOV' : O₁ ≤ V := fun w hw => hOV.2 (subset_closure hw)
    have hOne : (points O₁).Nonempty := (disc_facts (q := ratC c₀) (half_pos hρ)).1.1
    obtain ⟨zz, hzz⟩ := exists_dense_seeds V g1.1
    set z : ℕ → ℂ := fun i => zz (i / 2) with hz
    set φA := (θ * p.σ + m * p.r) / chi k with hφA
    set φB := (φ * q.σ + n * q.r) / chi k with hφB
    set ψ : ℕ → ℝ := fun i => if i % 2 = 0 then φA else φB with hψ
    have e0 : ∀ i, ψ (2 * i) = φA := fun i => by simp [hψ]
    have e1 : ∀ i, ψ (2 * i + 1) = φB := fun i => by simp [hψ, Nat.add_mod]
    have d0 : denseList V (z ∘ fun i => 2 * i) := by
      have : (z ∘ fun i => 2 * i) = zz := funext fun i => by simp [hz]
      rw [this]; exact hzz
    have d1 : denseList V (z ∘ fun i => 2 * i + 1) := by
      have : (z ∘ fun i => 2 * i + 1) = zz := funext fun i => by
        show zz ((2 * i + 1) / 2) = zz i
        congr 1; omega
      rw [this]; exact hzz
    have hSA : OnSheet P k b p θ h γ V l := ⟨a1, a2, a3, a4, a5, hVO.trans a6, over_mono hVO a7⟩
    have hSB : OnSheet P k c q φ g δ V j := ⟨b1, b2, b3, b4, b5, hVO.trans b6, over_mono hVO b7⟩
    have hFA : AEMeasurable (fun x => l.field O₁ p (h x)) P :=
      ((N25_2.measurable_add_fld _).comp
        (N25_2.measurable_restrictField (hOV'.trans (hVO.trans a6)))).comp_aemeasurable a4.1
    have hFB : AEMeasurable (fun x => j.field O₁ q (g x)) P :=
      ((N25_2.measurable_add_fld _).comp
        (N25_2.measurable_restrictField (hOV'.trans (hVO.trans b6)))).comp_aemeasurable b4.1
    have acA := field_ac a1 a3 a4 g1 (hVO.trans a6) hOne hOV.1 hOV.2 (over_mono hVO a7)
    have acB := field_ac b1 b3 b4 g1 (hVO.trans b6) hOne hOV.1 hOV.2 (over_mono hVO b7)
    obtain ⟨Λ, J, hΛ, hJ, j1, j2, j3, -, κ, hκ, F', hF', k1, k2, k3⟩ :=
      exists_cast hk g1 g2 g3 hOV' (z := z) (fun i => hzz.1 (mem_range_self _)) ψ hFA acA
    have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
    have hlawF : Λ.map Prod.fst = gffLaw V 0 := hΛ.2.2.2.1.2.trans (ite_eq_right g2)
    have hR : Measurable fun e : Std V => restrictField O₁ e.1 :=
      (N25_2.measurable_restrictField hOV').comp measurable_fst
    have eR : Λ.map (fun e : Std V => restrictField O₁ e.1) = (gffLaw V 0).map (restrictField O₁) := by
      rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hOV') measurable_fst]; rfl
    have hread : ∀ᵐ x ∂P, ∀ᵐ e ∂κ (l.field O₁ p (h x)), restrictField O₁ e.1 = l.field O₁ p (h x) := by
      have h1 : ∀ᵐ e ∂P ⊗ₘ κ.comap F' hF', restrictField O₁ e.2.1 = l.field O₁ p (h e.1) := by
        rw [← k3]; exact j3
      filter_upwards [Measure.ae_ae_of_ae_compProd h1, k2] with x hx hx'
      rw [Kernel.comap_apply, ← hx'] at hx
      exact hx
    have hall := ((ae_fine_all hΛ).and ((ae_help h273 hΛ _ even_inj e0 d0).and
      ((ae_help h273 hΛ _ odd_inj e1 d1).and ((regions_cuts (hcut k hk T' hT') hρ hΛ).and
        (ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun i' : ℕ =>
          ae_pair h273 hΛ (i := 2 * i) (j := 2 * i' + 1) (by omega))))))
    have hallA := ae_fiber hFA hR (by rw [eR]; exact acA) k1 hall
    have cA := hcon k hk P b p θ h γ l (ratC c₀) ρ Λ z ψ κ hP hρ hSA hΛ hκ k1 (fun i => 2 * i) φA m
      even_inj e0 d0 (by rw [hφA]; exact angle_eq hchi.ne' _ _ _)
    have cB := hcon k hk P c q φ g δ j (ratC c₀) ρ Λ z ψ κ hP hρ hSB hΛ hκ k1 (fun i => 2 * i + 1) φB n
      odd_inj e1 d1 (by rw [hφB]; exact angle_eq hchi.ne' _ _ _)
    filter_upwards [hread, hallA, cA, cB, fa, fb] with x x1 x2 x3 x4 x5 x6
    intro _ _ hE s t A B hst hsq hms hmt hnot e₀ hon hno ε hε
    have hEO : l.field O₁ p (h x) = j.field O₁ q (g x) := by
      have h1 := congrArg (restrictField O₁) hE
      rwa [restrict_field (hOV'.trans hVO) a6 a7, restrict_field (hOV'.trans hVO) b6 b7] at h1
    rw [← hEO] at x4
    obtain ⟨e, y1, ⟨y2, y3, y4, y5, y6⟩, y7, y8⟩ := (x1.and (x2.and (x3.and x4))).exists
    have pA : IsPath A := x5.isPath
    have pB : IsPath B := x6.isPath
    have hsq' : B.pos t ∈ ball (ratC c₀) (ρ / 2) := hst.2.2 ▸ hsq
    obtain ⟨α, β, hα, hβ, i1, i2⟩ := exists_stay hst.1 isOpen_ball hsq
    obtain ⟨α', β', hα', hβ', i1', i2'⟩ := exists_stay hst.2.1 isOpen_ball hsq'
    have hmA : ∀ s' ∈ Icc α β, l.marked b.U (γ x) s' m := fun s' hs' =>
      x5.marked_persist (p := p) (θ := θ) (over_mono (hOV'.trans hVO) a7) isPreconnected_Icc i1
        (fun r hr => by rw [hOd, points_ball]; exact i2 ⟨r, hr, rfl⟩) ⟨hα.le, hβ.le⟩ hs' hms
    have hmB : ∀ s' ∈ Icc α' β', j.marked c.U (δ x) s' n := fun s' hs' =>
      x6.marked_persist (p := q) (θ := φ) (over_mono (hOV'.trans hVO) b7) isPreconnected_Icc i1'
        (fun r hr => by rw [hOd, points_ball]; exact i2' ⟨r, hr, rfl⟩) ⟨hα'.le, hβ'.le⟩ hs' hmt
    have HA := y7 α β (hα.trans hβ) i1 i2 hmA
    have HB := y8 α' β' (hα'.trans hβ') i1' i2' hmB
    have W : Pairs k T' (restrictField O₁ e.1) (ball (ratC c₀) (ρ / 2))
        (fun i => psg V z ψ k (raysOf e) (2 * i)) (fun i => psg V z ψ k (raysOf e) (2 * i + 1)) :=
      ⟨fun i => (y2 _).isPath, fun i => (y2 _).isPath, fun i α β => y4 i α β, fun i i' => (y6 i i').1,
        fun i i' => (y6 i i').2, fun i i' D hD hDB => y5 _ _ (by omega) D hD hDB⟩
    exact Box.mono (fun g => inter_subset_left) (box_of_pairs W hchi (fun g H' hH' => hH'.2) isOpen_ball isBounded_ball
      HA HB hα hβ hα' hβ' pA pB hst hsq hnot hon hno hε)
  filter_upwards [key] with x hx hE m n s t A B hst hsO hms hmt
  obtain ⟨c₀, ρ, h1, h2, h3⟩ := exists_ratball2 O.isOpen hsO
  exact hx m n c₀ ρ h1 h2 hE s t hst h3 hms hmt

end IGBlueprint.Lib.N52_1Fin
