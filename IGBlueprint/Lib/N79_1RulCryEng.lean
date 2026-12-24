import IGBlueprint.Lib.N79_1RulCryCmp

/-!
# `CarryStep`: the energies for one component

`rv_piece`: a test in one of two disjoint open sets has the same Riesz vector in the union and in the piece. `good_piece`: if two windows have
the same component `V` in a disk, and small circles about its frontier leave both windows, then one member of the countable family, chosen
from `V` alone, leaves in both windows a variance of at most a constant times `θ^K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N79_1Rul.Cry

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_4Fin IGBlueprint.Lib.N34_4
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3 N25_1Fin N25_3Fin N22_1Fin N2_3

theorem cut_near {V V' : Opens ℂ} (hd : Disjoint (V : Set ℂ) V') {f : ℂ → ℝ} (hs : tsupport f ⊆ (V : Set ℂ) ∪ V') {x : ℂ} (hx : x ∉ V) :
    (V : Set ℂ).indicator f =ᶠ[𝓝 x] 0 := by
  by_cases h : x ∈ V'
  · filter_upwards [V'.isOpen.mem_nhds h] with y hy
    exact indicator_of_notMem (fun h' => disjoint_left.1 hd h' hy) _
  · have h1 : x ∉ tsupport f := fun h' => (hs h').elim hx h
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h1] with y hy
    rw [indicator_apply]; split_ifs
    · exact image_eq_zero_of_notMem_tsupport hy
    · rfl

/-- The part of a test function on one of two disjoint open sets. -/
theorem cut_mem {V V' : Opens ℂ} (hd : Disjoint (V : Set ℂ) V') {f : ℂ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f) (h2 : HasCompactSupport f)
    (hs : tsupport f ⊆ (V : Set ℂ) ∪ V') :
    ContDiff ℝ (⊤ : ℕ∞) ((V : Set ℂ).indicator f) ∧ HasCompactSupport ((V : Set ℂ).indicator f) ∧ tsupport ((V : Set ℂ).indicator f) ⊆ V := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, h2.mono (by rw [support_indicator]; exact inter_subset_right), fun x hx => ?_⟩
  · by_cases hx : x ∈ V
    · refine h1.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [V.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy _
    · exact contDiffAt_const.congr_of_eventuallyEq (cut_near hd hs hx)
  · by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.2 (cut_near hd hs hn)) hx

/-- **A test in one piece.** -/
theorem rv_piece {V V' W : Opens ℂ} (hd : Disjoint (V : Set ℂ) V') (hW : (W : Set ℂ) = (V : Set ℂ) ∪ (V' : Set ℂ)) (ha : ZBAdmissible W) (φ : TestC)
    (hφ : ∀ x, φ x ≠ 0 → x ∈ V) : rv W φ = rv V φ := by
  have hV : V ≤ W := fun x hx => by show x ∈ (W : Set ℂ); rw [hW]; exact Or.inl hx
  have hV' : V' ≤ W := fun x hx => by show x ∈ (W : Set ℂ); rw [hW]; exact Or.inr hx
  have haV := InteractingSLE.GFF.zbAdmissible_mono hV ha
  -- the two pieces are orthogonal
  have orth : ∀ (g : zsSub (V : Set ℂ)) (k : zsSub (V' : Set ℂ)), ⟪gd (up g), gd (up k)⟫ = 0 := fun g k => by
    have h1 := rv_lap ha ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.trans hV⟩
    have h2 := inner_rv_gd ha (cmTest (zsTest g.2)) ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.trans hV'⟩
    have h1' : rv W (cmTest (zsTest g.2)) = gd (up g) := h1
    rw [h1'] at h2
    refine h2.trans (integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_))
    by_cases hx : x ∈ V
    · have : k.1 x = 0 := zero_off k fun h => disjoint_left.1 hd hx h
      show _ * k.1 x = 0
      rw [this, mul_zero]
    · have : (cmTest (zsTest g.2) : ℂ → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (g.2.2.2 (tsupport_cmTest_subset g.2 h))
      show cmTest (zsTest g.2) x * _ = 0
      rw [this, zero_mul]
  have orth' : ∀ (k : zsSub (V' : Set ℂ)), ⟪rv V φ, gd (up k)⟫ = 0 := fun k => by
    obtain ⟨g, hg⟩ := exists_seq_rg (rv_mem V φ)
    exact tendsto_nhds_unique (hg.inner tendsto_const_nhds) (by simp only [orth]; exact tendsto_const_nhds)
  refine eq_of_inner_gd (rv_mem _ _) (rg_mono hV (rv_mem _ _)) fun f => ?_
  have hs : tsupport f.1 ⊆ (V : Set ℂ) ∪ V' := by rw [← hW]; exact f.2.2.2
  have c1 := cut_mem hd f.2.1 f.2.2.1 hs
  have c2 := cut_mem hd.symm f.2.1 f.2.2.1 (by rw [union_comm]; exact hs)
  have e : up f = up (⟨_, c1⟩ : zsSub (V : Set ℂ)) + up (⟨_, c2⟩ : zsSub (V' : Set ℂ)) := by
    refine Subtype.ext (funext fun x => ?_)
    show f.1 x = (V : Set ℂ).indicator f.1 x + (V' : Set ℂ).indicator f.1 x
    by_cases h1 : x ∈ V
    · rw [indicator_of_mem h1, indicator_of_notMem (fun h => disjoint_left.1 hd h1 h), add_zero]
    · by_cases h2 : x ∈ V'
      · rw [indicator_of_mem h2, indicator_of_notMem h1, zero_add]
      · rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
        exact image_eq_zero_of_notMem_tsupport fun h => (hs h).elim h1 h2
  rw [inner_rv_gd ha, e, map_add, inner_add_right, orth', add_zero, inner_rv_gd haV]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show φ x * f.1 x = φ x * (V : Set ℂ).indicator f.1 x
  by_cases h1 : x ∈ V
  · rw [indicator_of_mem h1]
  · have : φ x = 0 := by by_contra h; exact h1 (hφ x h)
    rw [this, zero_mul, zero_mul]

variable {q q₀ : ℂ} {r r' ρ : ℝ} {W W' : Window}

theorem rv_cmp (ha : ZBAdmissible W) (φ : TestC) (hφ : ∀ x, φ x ≠ 0 → x ∈ points (cmp q r q₀ W)) :
    rv (W ⊓ bW q r) φ = rv (cmp q r q₀ W) φ := by
  refine rv_piece (V' := restAt q₀ (W ⊓ bW q r)) ?_ ?_ (InteractingSLE.GFF.zbAdmissible_mono inf_le_left ha) φ hφ
  · show Disjoint (points (compAt q₀ _)) (points (restAt q₀ _))
    rw [points_compAt, points_restAt]; exact disjoint_sdiff_right
  · show points _ = points (compAt q₀ _) ∪ points (restAt q₀ _)
    rw [points_compAt, points_restAt, union_sdiff_cancel (connectedComponentIn_subset _ _)]

/-- **Decay for one window and one component.** -/
theorem decay_piece : ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ ∀ (W : Window) (q q₀ : ℂ) (r r' ρ : ℝ) (y : ℂ) (t : ℝ) (ht : 0 < t) (K : ℕ),
    ZBAdmissible W → W ∈ Cir q r r' q₀ ρ → t / 2 ≤ infDist y (points (cmp q r q₀ W))ᶜ → infDist y (points (cmp q r q₀ W))ᶜ ≤ 3 * t →
      2 ^ K * (4 * t) ≤ ρ → ball y (3 * t + 2 ^ K * (4 * t)) ⊆ ball q r → closedBall y (3 * t) ⊆ ball q r' →
        ‖rv W (nb y ht) - rv (cmp q r q₀ W) (nb y ht)‖ ^ 2 ≤ C * C₀ ^ 2 * θ ^ K := by
  obtain ⟨C, θ, hC, hθ, hθ1, hdec⟩ := decay
  refine ⟨C, θ, hC, hθ, hθ1, fun W q q₀ r r' ρ y t ht K hW hcir hd1 hd2 hK hball hball' => ?_⟩
  set V := cmp q r q₀ W with hV
  have hne : (points V)ᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, infDist_empty] at hd1; linarith
  have hball0 : ∀ x, dist y x < infDist y (points V)ᶜ → x ∈ points V := fun x hx => by
    by_contra h; exact absurd (infDist_le_dist_of_mem (x := y) h) (not_le.2 hx)
  obtain ⟨a, haV, had⟩ : ∃ a ∈ (points V)ᶜ, infDist y (points V)ᶜ = dist y a := V.isOpen.isClosed_compl.exists_infDist_eq_dist hne y
  rw [had] at hball0
  rw [had] at hd1 hd2
  have hac : a ∈ closure (points V) := by
    have h1 : a ∈ closure (ball y (dist y a)) := by
      rw [closure_ball _ (by linarith : dist y a ≠ 0), mem_closedBall, dist_comm]
    exact closure_mono (fun x hx => hball0 x (by rwa [mem_ball, dist_comm] at hx)) h1
  have ha' : a ∈ ball q r' := hball' (by rw [mem_closedBall, dist_comm]; exact hd2)
  have hsupp' : ∀ x, nb y ht x ≠ 0 → x ∈ points V := fun x hx => hball0 x (by
    have h1 := nb_supp y ht hx; rw [dist_comm]; linarith)
  rw [← rv_cmp hW _ hsupp']
  rw [dist_eq_norm] at hd1 hd2
  refine hdec W (W ⊓ bW q r) a t C₀ K (nb y ht) hW inf_le_left ht C₀_nonneg (nb_bound y ht) (fun x hx => ?_)
    (fun s hs => circle_out hcir ha' hac haV ⟨hs.1, hs.2.trans_le hK⟩) fun z hz hza => ⟨hz, hball ?_⟩
  · have h1 := nb_supp y ht hx
    rw [dist_eq_norm] at h1
    have h2 := norm_add_le (x - y) (y - a)
    have h3 := norm_sub_le (x - a) (x - y)
    rw [sub_add_sub_cancel] at h2
    rw [sub_sub_sub_cancel_left] at h3
    constructor <;> linarith
  · rw [mem_ball, dist_eq_norm]
    have h2 := norm_sub_le (z - a) (y - a)
    rw [sub_sub_sub_cancel_right] at h2
    linarith

/-- **One selection for both windows, read from the common component.** -/
theorem good_piece : ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (W W' : Window) (q q₀ : ℂ) (r r' ρ : ℝ) (y : ℂ) (t : ℝ) (ht : 0 < t) (K : ℕ), ZBAdmissible W → ZBAdmissible W' →
      cmp q r q₀ W = cmp q r q₀ W' → W ∈ Cir q r r' q₀ ρ → W' ∈ Cir q r r' q₀ ρ →
      t / 2 ≤ infDist y (points (cmp q r q₀ W))ᶜ → infDist y (points (cmp q r q₀ W))ᶜ ≤ 3 * t →
      2 ^ K * (4 * t) ≤ ρ → ball y (3 * t + 2 ^ K * (4 * t)) ⊆ ball q r → closedBall y (3 * t) ⊆ ball q r' →
      ∃ n, cmp q r q₀ W ∈ disjointed (Rs (nb y ht) ⊤ (C * θ ^ K)) n ∧ kSet (ix n).1 ⊆ points (cmp q r q₀ W) ∧
        greenCov (points W) (rem (nb y ht) n) (rem (nb y ht) n) ≤ 4 * (C * θ ^ K) ∧
        greenCov (points W') (rem (nb y ht) n) (rem (nb y ht) n) ≤ 4 * (C * θ ^ K) := by
  obtain ⟨C, θ, hC, hθ, hθ1, hdec⟩ := decay_piece
  refine ⟨C * C₀ ^ 2 + 1, θ, by positivity, hθ, hθ1, ?_⟩
  intro W W' q q₀ r r' ρ y t ht K hW hW' hV hc hc' hd1 hd2 hK hball hball'
  have h1 := hdec W q q₀ r r' ρ y t ht K hW hc hd1 hd2 hK hball hball'
  have h2 := hdec W' q q₀ r r' ρ y t ht K hW' hc' (hV ▸ hd1) (hV ▸ hd2) hK hball hball'
  rw [← hV] at h2
  have hle : points (cmp q r q₀ W) ⊆ points W' := by rw [hV]; exact cmp_le
  set V := cmp q r q₀ W
  set η := (C * C₀ ^ 2 + 1) * θ ^ K with hη
  have hη0 : 0 < η := by positivity
  have hVa : ZBAdmissible V := InteractingSLE.GFF.zbAdmissible_mono cmp_le hW
  classical
  have hex := exists_Rs (nb y ht) ⊤ hη0 (V := V) (by rw [inf_top_eq]; exact hVa)
  set n := Nat.find hex with hn
  have hnW : V ∈ Rs (nb y ht) ⊤ η n := Nat.find_spec hex
  have hnl : ∀ j < n, V ∉ Rs (nb y ht) ⊤ η j := fun j hj => Nat.find_min hex hj
  have hnW' := hnW
  unfold Rs at hnW'
  rw [mem_ofPred_eq, inf_top_eq] at hnW'
  obtain ⟨hsub, h3⟩ := hnW'
  rw [gc_rem hVa _ hsub] at h3
  have hle' : C * C₀ ^ 2 * θ ^ K ≤ η := by
    rw [hη]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have key : ∀ X : Window, ZBAdmissible X → kSet (ix n).1 ⊆ points X → ‖rv X (nb y ht) - rv V (nb y ht)‖ ^ 2 ≤ C * C₀ ^ 2 * θ ^ K →
      greenCov (points X) (rem (nb y ht) n) (rem (nb y ht) n) ≤ 4 * η := fun X hX hs hd => by
    rw [gc_rem hX _ hs]
    have h4 := norm_add_le (rv X (nb y ht) - rv V (nb y ht)) (rv V (nb y ht) - gd (up (fam n)))
    rw [sub_add_sub_cancel] at h4
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [sq_nonneg (‖rv X (nb y ht) - rv V (nb y ht)‖ - ‖rv V (nb y ht) - gd (up (fam n))‖)]
  exact ⟨n, (mem_disjointed_iff _ _ _).2 ⟨hnW, hnl⟩, hsub, key W hW (hsub.trans cmp_le) h1, key W' hW' (hsub.trans hle) h2⟩

end IGBlueprint.Lib.N79_1Rul.Cry
