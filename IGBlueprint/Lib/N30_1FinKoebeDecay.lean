import IGBlueprint.Lib.N30_1FinKoebeDecayLevels
import IGBlueprint.Lib.N30_1FinKoebeResidue

/-!
# Node 30.1, Koebe's circle domain theorem: decay of the iteration

`goalDecay`: from `GoalReflect` and `GoalLength` (and the proved `goalResidue`), one full cycle changes the
composed map after `i` steps by at most a constant times `n / i`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

variable {n : ℕ} [NeZero n] {c : ℕ → ℂ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
  {K : ℕ → Fin n → Set ℂ} {q R : ℝ} {ψ : Fin n → ℂ → ℂ}

theorem tw_image (m : ℕ) (S : Set ℂ) : tw m '' S = tw m ⁻¹' S :=
  congrFun (image_eq_preimage_of_inverse (tw_tw m) (tw_tw m)) S

theorem volume_tw (m : ℕ) (S : Set ℂ) : volume.real (tw m '' S) = volume.real S := by
  rcases tw_cases m with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, image_id]
  · rw [tw_image, h]
    have h1 := (conjLIE.measurePreserving).measure_preimage_emb
      conjLIE.toHomeomorph.measurableEmbedding S
    exact congrArg ENNReal.toReal h1

/-- The ring with label `p` after `i` steps. -/
def rg (q : ℝ) (ψ : Fin n → ℂ → ℂ) (c : ℕ → ℂ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) (i : ℕ)
    (p : List (Fin n) × Fin n) : Set ℂ := (cp c r h i p.1 ∘ ψ p.2) '' Ann 1 q

theorem hc_image (i : ℕ) (p : List (Fin n) × Fin n) :
    (hc c r h i p.1 ∘ ψ p.2) '' Ann 1 q = tw p.1.length '' rg q ψ c r h i p := by
  rw [rg, ← image_comp]; rfl

theorem hcψ_diff (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) (j : Fin n) :
    DifferentiableOn ℂ (hc c r h i w ∘ ψ j) (Ann 1 q) :=
  (hc_diff hs hw).comp ((rings_zero hs).ring j).diff (ring_dom hs j)

theorem hcψ_inj (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) (j : Fin n) :
    InjOn (hc c r h i w ∘ ψ j) (Ann 1 q) :=
  ((tw_inj _).comp_injOn (cp_inj hs hw)).comp ((rings_zero hs).ring j).inj (ring_dom hs j)

theorem hcψ_bound (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) (j : Fin n) :
    ∀ ζ ∈ Ann 1 q, ‖(hc c r h i w ∘ ψ j) ζ‖ < R := by
  intro ζ hζ
  by_cases h0 : w = []
  · subst h0
    have h1 := hs.far i j (Or.inr ⟨ζ, hζ, rfl⟩)
    rw [mem_ball_zero_iff] at h1
    simpa only [hc, Function.comp_apply, norm_tw, cp_nil] using h1
  · exact hc_bound hs hw h0 _ (ring_dom hs j hζ)

theorem rg_sub (hs : Setup K q R ψ c r h) {i : ℕ} {p : List (Fin n) × Fin n} (hw : Val i p.1) :
    rg q ψ c r h i p ⊆ ball 0 R := by
  rintro _ ⟨ζ, hζ, rfl⟩
  have h1 := hcψ_bound hs hw p.2 ζ hζ
  rw [mem_ball_zero_iff]
  simpa only [hc, Function.comp_apply, norm_tw] using h1

theorem rg_open (hs : Setup K q R ψ c r h) {i : ℕ} {p : List (Fin n) × Fin n} (hw : Val i p.1) :
    IsOpen (rg q ψ c r h i p) := by
  have h1 : IsOpen ((hc c r h i p.1 ∘ ψ p.2) '' Ann 1 q) :=
    QuantumZipper.CA.isOpen_image_of_injOn (ann_isOpen 1 q) (hcψ_diff hs hw p.2) (hcψ_inj hs hw p.2)
      (ann_isOpen 1 q) Subset.rfl
  rw [hc_image, tw_image] at h1
  have h2 := h1.preimage (continuous_tw p.1.length)
  rwa [← preimage_comp, show tw p.1.length ∘ tw p.1.length = id from funext (tw_tw _),
    preimage_id] at h2

theorem rg_disj (hs : Setup K q R ψ c r h) {i : ℕ} {p p' : List (Fin n) × Fin n} (hw : Val i p.1)
    (hw' : Val i p'.1) (hne : p ≠ p') : Disjoint (rg q ψ c r h i p) (rg q ψ c r h i p') := by
  rw [Set.disjoint_left]
  rintro _ ⟨ζ, hζ, rfl⟩ ⟨η, hη, he⟩
  obtain ⟨w, j⟩ := p
  obtain ⟨w', j'⟩ := p'
  simp only [Function.comp_apply] at he hw hw'
  have h1 := ring_dom hs j hζ
  have h2 := ring_dom hs j' hη
  by_cases hww : w = w'
  · subst hww
    have hj : j ≠ j' := fun e => hne (by rw [e])
    have h3 := cp_inj hs hw h2 h1 he
    exact ((rings_zero hs).disj j j' hj).le_bot
      ⟨mem_image_of_mem _ hζ, by rw [← h3]; exact mem_image_of_mem _ hη⟩
  · exact cp_disj hs i w w' hw hw' hww _ h1 _ h2 he.symm

/-- The rings of the levels `0, …, M` are disjoint in `ball 0 R`. -/
theorem sum_area_le (hs : Setup K q R ψ c r h) {i M : ℕ} (hi : M * n ≤ i) :
    ∑ m ∈ Finset.range (M + 1), ∑ p ∈ lev n m, volume.real (rg q ψ c r h i p) ≤
      volume.real (ball (0 : ℂ) R) := by
  have hv : ∀ m ∈ Finset.range (M + 1), ∀ p ∈ lev n m, Val i p.1 := fun m hm p hp => by
    obtain ⟨h1, h2⟩ := lev_spec m p hp
    refine val_of_reduced _ (List.isChain_append.1 h2).1 i ?_
    rw [h1]
    exact (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).trans hi
  rw [Finset.sum_sigma']
  have h1 := measureReal_biUnion_finset (μ := volume)
    (s := (Finset.range (M + 1)).sigma fun m => lev n m) (f := fun x => rg q ψ c r h i x.2) ?_ ?_ ?_
  · rw [← h1]
    refine measureReal_mono (iUnion₂_subset fun x hx => ?_) measure_ball_lt_top.ne
    rw [Finset.mem_sigma] at hx
    exact rg_sub hs (hv _ hx.1 _ hx.2)
  · rintro ⟨m, p⟩ hx ⟨m', p'⟩ hx' hne
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hx hx'
    refine rg_disj hs (hv _ hx.1 _ hx.2) (hv _ hx'.1 _ hx'.2) fun e => hne ?_
    simp only at e
    subst e
    have : m = m' := (lev_spec m p hx.2).1.symm.trans (lev_spec m' p hx'.2).1
    subst this
    rfl
  · intro x hx
    rw [Finset.mem_sigma] at hx
    exact (rg_open hs (hv _ hx.1 _ hx.2)).measurableSet
  · intro x hx
    rw [Finset.mem_sigma] at hx
    exact (measure_mono (rg_sub hs (hv _ hx.1 _ hx.2))).trans_lt measure_ball_lt_top |>.ne

theorem JW_area (hL : GoalLength) (hs : Setup K q R ψ c r h) {i i' : ℕ} {p : List (Fin n) × Fin n}
    (hw : Val i p.1) (hw' : Val i' p.1) {z : ℂ} (hz : R + 1 ≤ ‖z‖) {s : ℝ} (hs1 : 1 < s)
    (hs2 : s < q) :
    ‖JW c r h ψ i i' z s p‖ ≤ 4 * π / Real.log q *
      (volume.real (rg q ψ c r h i p) + volume.real (rg q ψ c r h i' p)) := by
  have h1 : R + 1 ≤ ‖tw p.1.length z‖ := by rw [norm_tw]; exact hz
  have h2 := JJ_area hL (hcψ_diff hs hw p.2) (hcψ_diff hs hw' p.2) (hcψ_inj hs hw p.2)
    (hcψ_inj hs hw' p.2) (hcψ_bound hs hw p.2) (hcψ_bound hs hw' p.2) h1 hs1 hs2
  rw [hc_image, hc_image, volume_tw, volume_tw] at h2
  exact h2

/-- **The rate**: after `i ≥ M n` steps a cycle changes the map by at most `C / (M + 1)`. -/
theorem decay_rate (hG : GoalResidue) (hRe : GoalReflect) (hL : GoalLength)
    (hs : Setup K q R ψ c r h) {i i' M : ℕ} (hi : M * n ≤ i) (hi' : M * n ≤ i') {x : ℂ}
    (hx : 2 * R + 1 ≤ ‖x‖) :
    (M + 1) * (2 * π * ‖it h i' x - it h i x‖) ≤
      4 * π / Real.log q * (volume.real (ball (0 : ℂ) R) + volume.real (ball (0 : ℂ) R)) := by
  have hq : 1 < q := (rings_zero hs).one_lt
  have hR1 := hs.one_le
  have hs1 : 1 < (1 + q) / 2 := by linarith
  have hs2 : (1 + q) / 2 < q := by linarith
  have hxR : R ≤ ‖x‖ := by linarith
  have hz : R + 1 ≤ ‖it h i x‖ := by
    have h1 := hs.bd i x (far_dom hs hxR)
    have h2 := norm_sub_norm_le x (it h i x)
    rw [norm_sub_rev] at h2
    linarith
  have hv : ∀ i, M * n ≤ i → ∀ m ∈ Finset.range (M + 1), ∀ p ∈ lev n m, Val i p.1 :=
    fun i hi m hm p hp => by
      obtain ⟨h1, h2⟩ := lev_spec m p hp
      refine val_of_reduced _ (List.isChain_append.1 h2).1 i ?_
      rw [h1]
      exact (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).trans hi
  have hC : 0 ≤ 4 * π / Real.log q := div_nonneg (by positivity) (Real.log_pos hq).le
  calc ((M : ℝ) + 1) * (2 * π * ‖it h i' x - it h i x‖)
      = ∑ m ∈ Finset.range (M + 1), ‖levSum c r h ψ i i' (it h i x) ((1 + q) / 2) m‖ := by
        rw [Finset.sum_congr rfl fun m hm => (norm_levSum hG hRe hs hz hs1 hs2 m
          ((Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).trans hi)
          ((Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).trans hi')),
          levSum_zero hG hs i i' hxR hs1 hs2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ∑ m ∈ Finset.range (M + 1), ∑ p ∈ lev n m, 4 * π / Real.log q *
          (volume.real (rg q ψ c r h i p) + volume.real (rg q ψ c r h i' p)) :=
        Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
          JW_area hL hs (hv i hi m hm p hp) (hv i' hi' m hm p hp) hz hs1 hs2)
    _ = 4 * π / Real.log q * ((∑ m ∈ Finset.range (M + 1), ∑ p ∈ lev n m,
          volume.real (rg q ψ c r h i p)) + ∑ m ∈ Finset.range (M + 1), ∑ p ∈ lev n m,
          volume.real (rg q ψ c r h i' p)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (sum_area_le hs hi) (sum_area_le hs hi')) hC

/-- **Decay of the cycles**, from the residue theorem, reflection and the length-area estimate. -/
theorem goalDecay_of (hG : GoalResidue) (hRe : GoalReflect) (hL : GoalLength) : GoalDecay := by
  intro n _ K q R ψ c r h hs ε hε
  set C : ℝ := 4 * π / Real.log q * (volume.real (ball (0 : ℂ) R) + volume.real (ball (0 : ℂ) R))
    with hCdef
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (2 * π * ε))
  refine ⟨M * n, fun i hi x hx => ?_⟩
  have h1 := decay_rate hG hRe hL hs hi (hi.trans (Nat.le_add_right i n)) hx
  rw [← hCdef] at h1
  by_contra hcon
  rw [not_le] at hcon
  rw [div_lt_iff₀ (by positivity)] at hM
  have h2 : ((M : ℝ) + 1) * (2 * π * ε) < (M + 1) * (2 * π * ‖it h (i + n) x - it h i x‖) := by
    gcongr
  have h3 : 0 < 2 * π * ε := by positivity
  linarith

/-- **Decay of the cycles** (`goalResidue` is proved). -/
theorem goalDecay (hRe : GoalReflect) (hL : GoalLength) : GoalDecay :=
  goalDecay_of goalResidue hRe hL

end IGBlueprint.Lib.N30_1FinKoebe
