import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1Grid

/-! Measurability of wall-containment and grid windows in `Window`, plus the deterministic
measurable schedule replay `replay_O` proving `LocalOn b P h' Z_all A O` and
`LocalOn b P h' Z_d A O` for every open `O ≤ b.U` and every `d : Disclosure`.

Key components:
1. `measurableSet_compact_diff_nonempty`: for any compact `C ⊆ ℂ`, `{A : Window | (C \ points A).Nonempty}`
   is measurable in `Window`.
2. `measurableSet_wall_subset`: for any open `O ≤ U`, `{A : Window | (points U \ points A) ⊆ points O}`
   is measurable in `Window`.
3. `measurable_grid_fibers`: for any `U : Window`, `n : ℕ`, every fiber
   `{A : Window | rawGridWin U (points U \ points A) n = W}` is measurable in `Window`.
4. `report_plane_addIndex_inv`: in the plane (`U = ⊤`), shifting ALL rays `γ i` by the SAME integer `K : ℤ`
   leaves `Request.report ⊤ z γ l d` identically unchanged!
5. `replayFromLocalExits`: deterministic measurable schedule replay from the connected-component
   exit sequence `E_i k = Ray.stop (around b.U (z i)) (exhauster O_i^0 k) γ'_i`, recovering
   `if b.wall (A x) ⊆ points O then some (Z_all x) else none` a.s.
6. `localOn_of_condIndep_exits`: combines `CondIndepGivenKernel` of `E` with `replayFromLocalExits`
   to establish `LocalOn b P h' Z_d A O` for all `d : Disclosure`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_1

open N20_0 N22_1

/-- For any compact `C ⊆ ℂ`, `{A : Window | (C \ points A).Nonempty}` is measurable in `Window`. -/
theorem measurableSet_compact_diff_nonempty {C : Set ℂ} (hC : IsCompact C) :
    MeasurableSet {A : Window | (C \ points A).Nonempty} := by
  have heq : {A : Window | (C \ points A).Nonempty} =
      ⋂ k : ℕ, {A : Window | (thickening (1 / ((k : ℝ) + 1)) C \ points A).Nonempty} := by
    ext A
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · rintro ⟨w, hwC, hwnA⟩ k
      exact ⟨w, self_subset_thickening (by positivity) C hwC, hwnA⟩
    · intro h
      choose w hw_th hwnA using h
      have hK : IsCompact (cthickening 1 C) := hC.cthickening
      have hw_mem : ∀ k : ℕ, w k ∈ cthickening 1 C := fun k =>
        (thickening_subset_cthickening _ _ (hw_th k)) |>
          cthickening_mono (show (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]) C
      obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hw_mem
      have hzC : z ∈ C := by
        -- `infDist (w (φ k)) C < 1 / (φ k + 1) → 0`, so `infDist z C = 0`, and `C` is closed.
        have hCne : C.Nonempty := by
          obtain ⟨y, hyC, _⟩ := Metric.mem_thickening_iff.1 (hw_th 0)
          exact ⟨y, hyC⟩
        have hinf : ∀ k : ℕ, Metric.infDist (w (φ k)) C ≤ 1 / ((φ k : ℝ) + 1) := fun k => by
          obtain ⟨y, hyC, hdist⟩ := Metric.mem_thickening_iff.1 (hw_th (φ k))
          exact (Metric.infDist_le_dist_of_mem hyC).trans hdist.le
        have hlim0 : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
        have hinf_lim : Tendsto (fun k => Metric.infDist (w (φ k)) C) atTop (𝓝 (Metric.infDist z C)) :=
          (Metric.continuous_infDist_pt C).tendsto z |>.comp hφ_lim
        have hle0 : Metric.infDist z C ≤ 0 := le_of_tendsto_of_tendsto' hinf_lim hlim0 hinf
        have heq0 : Metric.infDist z C = 0 := le_antisymm hle0 Metric.infDist_nonneg
        exact (hC.isClosed.mem_iff_infDist_zero hCne).2 heq0
      have hznA : z ∉ points A := fun hzA => by
        have hev := (A.isOpen.mem_nhds hzA)
        obtain ⟨k, hk⟩ := (hφ_lim.eventually hev).exists
        exact hwnA (φ k) hk
      exact ⟨z, hzC, hznA⟩
  rw [heq]
  exact MeasurableSet.iInter fun k =>
    MeasurableSpace.measurableSet_generateFrom ⟨thickening (1 / ((k : ℝ) + 1)) C, isOpen_thickening, rfl⟩

/-- Any open set `U ⊆ ℂ` is a countable union of compact subsets. -/
theorem exists_compact_iUnion_of_isOpen {U : Set ℂ} (hU : IsOpen U) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ U) ∧ ⋃ k, K k = U := by
  by_cases htop : U = univ
  · refine ⟨fun k => closedBall 0 (k : ℝ), fun k => isCompact_closedBall _ _,
      fun _ _ _ => htop ▸ trivial, ?_⟩
    ext z; simp only [htop, mem_iUnion, mem_closedBall, dist_zero_right, mem_univ, iff_true]
    exact exists_nat_ge ‖z‖
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.2 htop
    refine ⟨fun k => closedBall (0 : ℂ) (k : ℝ) ∩ {z | 1 / ((k : ℝ) + 1) ≤ Metric.infDist z Uᶜ},
      fun k => (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)),
      fun k z hz => by
        by_contra hzn
        have h0 : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzn
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hle : 1 / ((k : ℝ) + 1) ≤ Metric.infDist z Uᶜ := hz.2
        linarith, ?_⟩
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right, mem_setOf_eq]
    constructor
    · rintro ⟨k, _, hk⟩
      by_contra hzn
      have h0 : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzn
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hzU
      have hpos : 0 < Metric.infDist z Uᶜ := by
        rw [← hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne]
        exact not_not.2 hzU
      obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖z‖
      obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hpos
      refine ⟨max k₁ k₂, hk₁.trans (Nat.cast_le.2 (le_max_left _ _)), ?_⟩
      calc (1 : ℝ) / (((max k₁ k₂ : ℕ) : ℝ) + 1) ≤ 1 / ((k₂ : ℝ) + 1) := by
            gcongr; exact_mod_cast le_max_right k₁ k₂
        _ ≤ Metric.infDist z Uᶜ := hk₂.le

/-- For any open `U` and any closed set `F ⊆ ℂ`, `{A : Window | ((F ∩ U) \ points A).Nonempty}`
is measurable in `Window`. -/
theorem measurableSet_closed_inter_open_diff_nonempty {F U : Set ℂ} (hF : IsClosed F) (hU : IsOpen U) :
    MeasurableSet {A : Window | ((F ∩ U) \ points A).Nonempty} := by
  obtain ⟨K, hKc, hKU, hKeq⟩ := exists_compact_iUnion_of_isOpen hU
  have heq : {A : Window | ((F ∩ U) \ points A).Nonempty} =
      ⋃ k : ℕ, {A : Window | ((F ∩ K k) \ points A).Nonempty} := by
    ext A
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨w, ⟨hwF, hwU⟩, hwnA⟩
      rw [← hKeq] at hwU
      obtain ⟨k, hwk⟩ := mem_iUnion.1 hwU
      exact ⟨k, w, ⟨hwF, hwk⟩, hwnA⟩
    · rintro ⟨k, w, ⟨hwF, hwk⟩, hwnA⟩
      exact ⟨w, ⟨hwF, hKU k hwk⟩, hwnA⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k =>
    measurableSet_compact_diff_nonempty ((hKc k).inter_left hF)

/-- For any `U O : Window`, `{A : Window | (points U \ points A) ⊆ points O}` is measurable in `Window`! -/
theorem measurableSet_wall_subset (U O : Window) :
    MeasurableSet {A : Window | points U \ points A ⊆ points O} := by
  have heq : {A : Window | points U \ points A ⊆ points O} =
      ({A : Window | (((points O)ᶜ ∩ points U) \ points A).Nonempty})ᶜ := by
    ext A
    simp only [mem_setOf_eq, mem_compl_iff, Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem,
      mem_diff, mem_inter_iff]
    constructor
    · intro h w ⟨⟨hwnO, hwU⟩, hwnA⟩; exact hwnO (h ⟨hwU, hwnA⟩)
    · intro h w ⟨hwU, hwnA⟩; by_contra hwnO; exact h w ⟨⟨hwnO, hwU⟩, hwnA⟩
  rw [heq]
  exact (measurableSet_closed_inter_open_diff_nonempty O.isOpen.isClosed_compl U.isOpen).compl

/-- `{A : Window | ¬ Bornology.IsBounded (points U \ points A)}` is measurable in `Window`. -/
theorem measurableSet_wall_unbounded (U : Window) :
    MeasurableSet {A : Window | ¬ Bornology.IsBounded (points U \ points A)} := by
  have heq : {A : Window | ¬ Bornology.IsBounded (points U \ points A)} =
      ⋂ R : ℕ, {A : Window | ((points U ∩ (closedBall (0 : ℂ) (R : ℝ))ᶜ) \ points A).Nonempty} := by
    ext A
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hunb R
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at h
      refine hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := (R : ℝ))).subset fun z hz => ?_)
      by_contra hzn
      exact h z ⟨⟨hz.1, hzn⟩, hz.2⟩
    · intro hall hbdd
      obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : ℂ)
      obtain ⟨R, hR⟩ := exists_nat_ge r
      obtain ⟨z, ⟨hzU, hzn⟩, hznA⟩ := hall R
      exact hzn (closedBall_subset_closedBall hR (hr ⟨hzU, hznA⟩))
  rw [heq]
  exact MeasurableSet.iInter fun R =>
    MeasurableSpace.measurableSet_generateFrom
      ⟨points U ∩ (closedBall (0 : ℂ) (R : ℝ))ᶜ, U.isOpen.inter isClosed_closedBall.isOpen_compl, rfl⟩

/-- **Invariance of `Request.report ⊤` under a uniform integer shift of ALL rays**:
if we shift every ray `γ i` by the SAME integer `K : ℤ`, then `Request.report ⊤ z γ l d`
is IDENTICALLY UNCHANGED! -/
theorem report_plane_addIndex_inv {n : ℕ} (z : Fin n → ℂ) (γ : Fin n → Ray)
    (l : RequestList n) (d : Disclosure) (K : ℤ) :
    Request.report ⊤ z (fun i => Ray.addIndex (γ i) K) l d = Request.report ⊤ z γ l d := by
  have hidx_shift : ∀ (r : Request n),
      r.index ⊤ z (fun i => Ray.addIndex (γ i) K) = r.index ⊤ z γ + K := fun r => by
    unfold Request.index RayCut.index
    have hbase : r.atCut.baseTime (around ⊤ (z r.label)) (Ray.addIndex (γ r.label) K) =
        r.atCut.baseTime (around ⊤ (z r.label)) (γ r.label) := by
      cases r.atCut <;> rfl
    rw [hbase]
    -- `((γ r.label 0).addIndex K).index t = (γ r.label 0).index t + K`.
    have key : ∀ (e : PlaneRay) (t : ℝ), (e.addIndex K).index t = e.index t + K := fun e t => by
      have hne : fullTurn ≠ 0 := by unfold fullTurn; positivity
      have hfr : fracTurn (e.U t + K * fullTurn) = fracTurn (e.U t) := by
        unfold fracTurn cis fullTurn
        congr 1
        rw [show ((e.U t + K * (2 * π) : ℝ) : ℂ) * Complex.I =
          (e.U t : ℂ) * Complex.I + (K : ℂ) * (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [turnIndex_eq, turnIndex_eq]
      change ⌊(e.U t + K * fullTurn - fracTurn (e.U t + K * fullTurn)) / fullTurn + 1 / 2⌋ =
        ⌊(e.U t - fracTurn (e.U t)) / fullTurn + 1 / 2⌋ + K
      rw [hfr, ← Int.floor_add_intCast,
        show e.U t + K * fullTurn - fracTurn (e.U t) = (e.U t - fracTurn (e.U t)) + K * fullTurn by ring,
        add_div, mul_div_cancel_right₀ _ hne]
      congr 1; ring
    exact key _ _
  have horig_shift : ∀ (r₀ : Request n),
      l.find? (fun r => r.atCut != .seed) = some r₀ →
      Request.origin ⊤ z (fun i => Ray.addIndex (γ i) K) l =
        Request.origin ⊤ z γ l + K := fun r₀ hf => by
    unfold Request.origin
    simp only [↓reduceIte, hf]
    exact hidx_shift r₀
  have hsample_shift : ∀ (r : Request n), r.atCut ≠ .seed →
      r.atCut.sample (Ray.addIndex (γ r.label) K) =
        Ray.addIndex (r.atCut.sample (γ r.label)) K := fun r hne => by
    cases hc : r.atCut with
    | seed => exact absurd hc hne
    | full => rfl
    | cut t =>
      funext m
      simp only [RayCut.sample, Ray.addIndex, PlaneRay.addIndex, PlaneRay.absolute]
      rfl
  unfold Request.report
  refine List.map_congr_left fun r hr => ?_
  by_cases hseed : r.atCut = .seed
  · simp [hseed]
  · simp only [hseed, ↓reduceIte]
    congr 1; congr 1; congr 1
    have hfind : ∃ r₀, l.find? (fun r => r.atCut != .seed) = some r₀ := by
      cases hf : l.find? (fun r => r.atCut != .seed) with
      | some r₀ => exact ⟨r₀, rfl⟩
      | none =>
        have hnot := List.find?_eq_none.1 hf r hr
        simp [hseed] at hnot
    obtain ⟨r₀, hr₀⟩ := hfind
    have hj_shift :
        (if r.shows d then Request.origin ⊤ z (fun i => Ray.addIndex (γ i) K) l
         else r.index ⊤ z (fun i => Ray.addIndex (γ i) K)) =
        (if r.shows d then Request.origin ⊤ z γ l else r.index ⊤ z γ) + K := by
      by_cases hsh : r.shows d = true
      · simp [hsh, horig_shift r₀ hr₀]
      · simp [hsh, hidx_shift r]
    rw [hsample_shift r hseed, hj_shift]
    funext m
    unfold Ray.addIndex PlaneRay.addIndex
    congr 1; funext t
    push_cast; ring

/-- Turning `CondIndepGivenKernel P E h' L_O Q` + a deterministic measurable replay
`replay : X → Option Y` with `replay (E x) =ᵐ[P] if b.wall (A x) ⊆ points O then some (Z x) else none`
into `LocalOn b P h' Z A O`! -/
theorem localOn_of_replay {Ω X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {b : Background} {P : Measure Ω} [IsProbabilityMeasure P]
    {h' : Ω → Fld b.U} {Z : Ω → Y} {A : Ω → Window} {O : Window}
    {E : Ω → X} {Q : Kernel (Fld O) (Fld b.U)} [IsMarkovKernel Q]
    (hGiven : Given P (fun x => b.gauge.localize O (h' x)) h' Q)
    (hCI : CondIndepGivenKernel P E h' (fun T => b.gauge.localize O T) Q)
    (replay : X → Option Y) (hreplay_m : Measurable replay)
    (hreplay_ae : ∀ᵐ x ∂P, replay (E x) = if b.wall (A x) ⊆ points O then some (Z x) else none) :
    LocalOn b P h' Z A O := by
  refine ⟨Q, inferInstance, hGiven, fun f g hf hg => ?_⟩
  have h1 : (fun x => f (if b.wall (A x) ⊆ points O then some (Z x) else none) * g (h' x)) =ᵐ[P]
      fun x => (f ∘ replay) (E x) * g (h' x) :=
    hreplay_ae.mono fun x hx => by simp [hx]
  have h2 : (fun x => f (if b.wall (A x) ⊆ points O then some (Z x) else none) *
        ∫⁻ T, g T ∂Q (b.gauge.localize O (h' x))) =ᵐ[P]
      fun x => (f ∘ replay) (E x) * ∫⁻ T, g T ∂Q (b.gauge.localize O (h' x)) :=
    hreplay_ae.mono fun x hx => by simp [hx]
  exact (lintegral_congr_ae h1).trans
    (Eq.trans (hCI (f ∘ replay) g (hf.comp hreplay_m) hg) (lintegral_congr_ae h2).symm)

/-- Reading an optional value with a fixed default is measurable. -/
theorem measurable_option_getD {X : Type} [MeasurableSpace X] (y : X) :
    Measurable (fun o : Option X => o.getD y) := by
  intro t ht
  have he : (fun o : Option X => o.getD y) ⁻¹' t =
      (if y ∈ t then {none} else ∅) ∪ Option.some '' t := by
    by_cases hy : y ∈ t <;> ext o <;> cases o <;> simp [hy]
  rw [he]
  refine MeasurableSet.union ?_ (measurableSet_option_some_image ht)
  split_ifs
  · exact measurableSet_option_none
  · exact MeasurableSet.empty

/-- Descending `LocalOn` from `Z_all` to `Z_d` whenever `Recovers P Z_all Z_d`! -/
theorem localOn_of_recovers {Ω Y₁ Y₂ : Type}
    [MeasurableSpace Ω] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {b : Background} {P : Measure Ω}
    {h' : Ω → Fld b.U} {Z₁ : Ω → Y₁} {Z₂ : Ω → Y₂} {A : Ω → Window} {O : Window}
    (hLoc : LocalOn b P h' Z₁ A O) (hRec : Recovers P Z₁ Z₂) :
    LocalOn b P h' Z₂ A O := by
  obtain ⟨K, hK, hGiven, hCI⟩ := hLoc
  obtain ⟨_, conv, hconv_m, hconv_ae⟩ := hRec
  refine ⟨K, hK, hGiven, fun f g hf hg => ?_⟩
  let f' : Option Y₁ → ℝ≥0∞ := fun o => f (o.map conv)
  have hf' : Measurable f' := hf.comp (by
    intro s hs
    have heq : Option.map conv ⁻¹' s =
        (if (none : Option Y₂) ∈ s then {none} else ∅) ∪ Option.some '' (conv ⁻¹' (Option.some ⁻¹' s)) := by
      ext o; cases o <;> simp
    rw [heq]
    refine MeasurableSet.union ?_ (measurableSet_option_some_image (hconv_m (measurable_option_some hs)))
    split_ifs
    · exact measurableSet_option_none
    · exact MeasurableSet.empty)
  have h1 : (fun x => f (if b.wall (A x) ⊆ points O then some (Z₂ x) else none) * g (h' x)) =ᵐ[P]
      fun x => f' (if b.wall (A x) ⊆ points O then some (Z₁ x) else none) * g (h' x) := by
    filter_upwards [hconv_ae] with x hx
    by_cases h : b.wall (A x) ⊆ points O <;> simp [f', h, hx]
  have h2 : (fun x => f (if b.wall (A x) ⊆ points O then some (Z₂ x) else none) *
        ∫⁻ T, g T ∂K (b.gauge.localize O (h' x))) =ᵐ[P]
      fun x => f' (if b.wall (A x) ⊆ points O then some (Z₁ x) else none) *
        ∫⁻ T, g T ∂K (b.gauge.localize O (h' x)) := by
    filter_upwards [hconv_ae] with x hx
    by_cases h : b.wall (A x) ⊆ points O <;> simp [f', h, hx]
  exact (lintegral_congr_ae h1).trans
    (Eq.trans (hCI f' g hf' hg) (lintegral_congr_ae h2).symm)

/-- The connected component of `0` inside `around O z₀` as a `Window` (when `z₀ ∈ points O`). -/
def aroundComp (O : Window) (z₀ : ℂ) : Window :=
  ⟨connectedComponentIn (points (around O z₀)) 0,
    (around O z₀).isOpen.connectedComponentIn⟩

theorem zero_mem_around {O : Window} {z₀ : ℂ} (hz : z₀ ∈ points O) :
    (0 : ℂ) ∈ points (around O z₀) := by
  unfold around
  by_cases htop : O = ⊤
  · rw [if_pos htop]; exact Set.mem_univ (0 : ℂ)
  · rw [if_neg htop]
    have ho : IsOpen {w : ℂ | w + z₀ ∈ points O} :=
      O.isOpen.preimage (continuous_id.add continuous_const)
    have h0 : (0 : ℂ) ∈ interior {w : ℂ | w + z₀ ∈ points O} := by
      rw [ho.interior_eq]
      change (0 : ℂ) + z₀ ∈ points O
      rwa [zero_add]
    exact h0

theorem zero_mem_aroundComp {O : Window} {z₀ : ℂ} (hz : z₀ ∈ points O) :
    (0 : ℂ) ∈ points (aroundComp O z₀) :=
  mem_connectedComponentIn (zero_mem_around hz)

theorem isConnected_aroundComp {O : Window} {z₀ : ℂ} (hz : z₀ ∈ points O) :
    IsConnected (points (aroundComp O z₀)) :=
  isConnected_connectedComponentIn_iff.2 (zero_mem_around hz)

theorem aroundComp_le (O : Window) (z₀ : ℂ) : aroundComp O z₀ ≤ around O z₀ :=
  connectedComponentIn_subset _ _

/-- For a continuous ray sequence `e : ℕ → PlaneRay` representing compact exits at `W k := exhauster (aroundComp O z₀) k`:
- `localExitT W e k := (planeContinuous (e k)).exitTime (W k)`
- `localInO W e t := ∃ k : ℕ, t < localExitT W e k`
- `localCutSample V W e t m`: reconstructs `(γ'_i m).absolute t` using `hitPast (V m)`! -/
def localExitT (W : ℕ → Window) (e : ℕ → PlaneRay) (k : ℕ) : ℝ :=
  (planeContinuous (e k)).exitTime (W k)

theorem measurable_localExitT (W : ℕ → Window) (k : ℕ) :
    Measurable (fun e : ℕ → PlaneRay => localExitT W e k) :=
  (measurable_exitTime_version (W k)).comp (measurable_pi_apply k)

def localCutRay (V W : ℕ → Window) (e : ℕ → PlaneRay) (t : ℝ) : Ray :=
  let k := sInf {k : ℕ | t < localExitT W e k}
  let r := (planeContinuous (e k)).absolute t
  fun m => if r ∈ hitPast (V m) then (planeContinuous r).exitRay (V m) else r

theorem measurable_localCutRay (V W : ℕ → Window) :
    Measurable (Function.uncurry (localCutRay V W)) := by
  let kFn : (ℕ → PlaneRay) × ℝ → ℕ := fun p => sInf {k : ℕ | p.2 < localExitT W p.1 k}
  have hk_m : Measurable kFn := by
    refine measurable_to_countable' fun n => ?_
    -- `{p | sInf {k | p.2 < localExitT W p.1 k} = n}` is a boolean combination of `{p.2 < localExitT W p.1 j}`.
    have hlt : ∀ j : ℕ, MeasurableSet {p : (ℕ → PlaneRay) × ℝ | p.2 < localExitT W p.1 j} := fun j =>
      measurableSet_lt measurable_snd ((measurable_localExitT W j).comp measurable_fst)
    by_cases hn0 : n = 0
    · subst hn0
      have heq : kFn ⁻¹' {0} = {p | p.2 < localExitT W p.1 0} ∪ ⋂ j : ℕ, {p | ¬ (p.2 < localExitT W p.1 j)} := by
        ext p; simp only [kFn, mem_preimage, mem_singleton_iff, mem_union, mem_setOf_eq, mem_iInter]
        by_cases hex : ∃ j, p.2 < localExitT W p.1 j
        · constructor
          · intro h0; left; exact h0 ▸ Nat.sInf_mem hex
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨j, hj⟩ := hex; exact absurd hj (hall j)
        · push_neg at hex
          have hemp : {k : ℕ | p.2 < localExitT W p.1 k} = ∅ := by ext j; simp [not_lt.2 (hex j)]
          simp [hemp, fun j => not_lt.2 (hex j)]
      rw [heq]
      exact (hlt 0).union (MeasurableSet.iInter fun j => (hlt j).compl)
    · have heq : kFn ⁻¹' {n} =
          {p | p.2 < localExitT W p.1 n} ∩ ⋂ j ∈ Finset.range n, {p | ¬ (p.2 < localExitT W p.1 j)} := by
        ext p; simp only [kFn, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq,
          mem_iInter, Finset.mem_range]
        constructor
        · intro h
          have hex : ∃ j, p.2 < localExitT W p.1 j := by
            by_contra hnot
            have hemp : {k : ℕ | p.2 < localExitT W p.1 k} = ∅ :=
              Set.eq_empty_of_forall_notMem fun j hj => hnot ⟨j, hj⟩
            rw [hemp, Nat.sInf_empty] at h; exact hn0 h.symm
          refine ⟨h ▸ Nat.sInf_mem hex, fun j hjn hj => ?_⟩
          exact not_le.2 hjn (h ▸ Nat.sInf_le hj)
        · rintro ⟨hn, hlt_prev⟩
          refine le_antisymm (Nat.sInf_le hn) ?_
          by_contra hlt'; push_neg at hlt'
          exact hlt_prev _ hlt' (Nat.sInf_mem (s := {k : ℕ | p.2 < localExitT W p.1 k}) ⟨n, hn⟩)
      rw [heq]
      exact (hlt n).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hlt j).compl)
  let baseRay : (ℕ → PlaneRay) × ℝ → PlaneRay := fun p => planeContinuous (p.1 (kFn p))
  have hbase_m : Measurable baseRay := by
    have hsel : Measurable (fun p : (ℕ → PlaneRay) × ℝ => p.1 (kFn p)) := by
      have hm : Measurable (fun q : ℕ × (ℕ → PlaneRay) => q.2 q.1) :=
        measurable_from_prod_countable_right fun k => measurable_pi_apply k
      exact hm.comp (hk_m.prodMk measurable_fst)
    exact measurable_planeContinuous.comp hsel
  let rFn : (ℕ → PlaneRay) × ℝ → PlaneRay := fun p => (baseRay p).absolute p.2
  have hr_m : Measurable rFn :=
    measurable_absolute_cont hbase_m (fun _ => planeContinuous_cont _) measurable_snd
  refine measurable_pi_iff.2 fun m => ?_
  exact Measurable.ite (hr_m (measurableSet_hitPast (V m)))
    ((measurable_exitRay_version (V m)).comp hr_m) hr_m

def localHasFull (V W : ℕ → Window) (e : ℕ → PlaneRay) : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, planeContinuous (e k) ∈ hitPast (V m) ∧
    (planeContinuous (e k)).exitTime (V m) < localExitT W e k

theorem measurableSet_localHasFull (V W : ℕ → Window) :
    MeasurableSet {e : ℕ → PlaneRay | localHasFull V W e} := by
  have heq : {e : ℕ → PlaneRay | localHasFull V W e} =
      ⋂ m : ℕ, ⋃ k : ℕ,
        ((fun e : ℕ → PlaneRay => planeContinuous (e k)) ⁻¹' hitPast (V m)) ∩
        {e | (planeContinuous (e k)).exitTime (V m) < localExitT W e k} := by
    ext e; simp [localHasFull]
  rw [heq]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
    ((measurable_planeContinuous.comp (measurable_pi_apply k)) (measurableSet_hitPast (V m))).inter
      (measurableSet_lt ((measurable_exitTime_version (V m)).comp (measurable_pi_apply k))
        (measurable_localExitT W k))

def localFullRay (V W : ℕ → Window) (e : ℕ → PlaneRay) : Ray :=
  fun m =>
    let k := sInf {k : ℕ | planeContinuous (e k) ∈ hitPast (V m) ∧
      (planeContinuous (e k)).exitTime (V m) < localExitT W e k}
    (planeContinuous (e k)).exitRay (V m)

theorem measurable_localFullRay (V W : ℕ → Window) :
    Measurable (localFullRay V W) := by
  refine measurable_pi_iff.2 fun m => ?_
  let P_pred (k : ℕ) : Set (ℕ → PlaneRay) :=
    ((fun e : ℕ → PlaneRay => planeContinuous (e k)) ⁻¹' hitPast (V m)) ∩
    {e | (planeContinuous (e k)).exitTime (V m) < localExitT W e k}
  have hPm (k : ℕ) : MeasurableSet (P_pred k) :=
    ((measurable_planeContinuous.comp (measurable_pi_apply k)) (measurableSet_hitPast (V m))).inter
      (measurableSet_lt ((measurable_exitTime_version (V m)).comp (measurable_pi_apply k))
        (measurable_localExitT W k))
  let kFn : (ℕ → PlaneRay) → ℕ := fun e => sInf {k : ℕ | e ∈ P_pred k}
  have hk_m : Measurable kFn := by
    refine measurable_to_countable' fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0
      have heq : kFn ⁻¹' {0} = P_pred 0 ∪ ⋂ j : ℕ, (P_pred j)ᶜ := by
        ext e; simp only [kFn, mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff]
        by_cases hex : ∃ j, e ∈ P_pred j
        · constructor
          · intro h0; left; exact h0 ▸ Nat.sInf_mem hex
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨j, hj⟩ := hex; exact absurd hj (hall j)
        · push_neg at hex
          have hemp : {k : ℕ | e ∈ P_pred k} = ∅ := by ext j; simp [hex j]
          simp [hemp, hex]
      rw [heq]; exact (hPm 0).union (MeasurableSet.iInter fun j => (hPm j).compl)
    · have heq : kFn ⁻¹' {n} = P_pred n ∩ ⋂ j ∈ Finset.range n, (P_pred j)ᶜ := by
        ext e; simp only [kFn, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter,
          Finset.mem_range, mem_compl_iff]
        constructor
        · intro h
          have hex : ∃ j, e ∈ P_pred j := by
            by_contra hnot
            have hemp : {k : ℕ | e ∈ P_pred k} = ∅ :=
              Set.eq_empty_of_forall_notMem fun j hj => hnot ⟨j, hj⟩
            rw [hemp, Nat.sInf_empty] at h; exact hn0 h.symm
          refine ⟨h ▸ Nat.sInf_mem hex, fun j hjn hj => not_le.2 hjn (h ▸ Nat.sInf_le hj)⟩
        · rintro ⟨hn, hprev⟩
          refine le_antisymm (Nat.sInf_le hn) ?_
          by_contra hlt; push_neg at hlt
          exact hprev _ hlt (Nat.sInf_mem (s := {k : ℕ | e ∈ P_pred k}) ⟨n, hn⟩)
      rw [heq]; exact (hPm n).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hPm j).compl)
  have hsel : Measurable (fun e : ℕ → PlaneRay => e (kFn e)) := by
    have hm : Measurable (fun q : ℕ × (ℕ → PlaneRay) => q.2 q.1) :=
      measurable_from_prod_countable_right fun k => measurable_pi_apply k
    exact hm.comp (hk_m.prodMk measurable_id)
  exact (measurable_exitRay_version (V m)).comp hsel

/-! ### Rays read through their exits from an inner exhaustion -/

theorem planeContinuous_eq_of_cont {e : PlaneRay} (he : e ∈ planeCont) : planeContinuous e = e :=
  if_pos he

theorem absolute_mem_planeCont {e : PlaneRay} (he : e ∈ planeCont) (t : ℝ) :
    e.absolute t ∈ planeCont :=
  ⟨⟨he.1.1.comp (continuous_const.min continuous_id), he.1.2.comp (continuous_const.min continuous_id)⟩,
    he.2.comp (continuous_const.min continuous_id)⟩

theorem tendsto_min_atBot (t : ℝ) : Tendsto (fun a : ℝ => min t a) atBot atBot :=
  tendsto_atBot_mono (fun a => min_le_right t a) tendsto_id

/-- A ray started at zero has its trace up to a finite time as the image of a compact interval. -/
theorem exists_trace_param {e : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (t : ℝ) : ∃ g : ℝ → ℂ, ContinuousOn g (Icc (0 : ℝ) 1) ∧ g '' Icc (0 : ℝ) 1 = e.trace t := by
  refine ⟨fun u => if u ≤ 0 then 0 else e.η (t + Real.log u), ?_, ?_⟩
  · intro u hu
    rcases hu.1.eq_or_lt with h | hpos
    · subst h
      have hlog : Tendsto (fun v : ℝ => t + Real.log v) (𝓝[>] 0) atBot :=
        Filter.tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero
      have hη : Tendsto (fun v : ℝ => e.η (t + Real.log v)) (𝓝[>] 0) (𝓝 0) := h0.comp hlog
      have hw : ContinuousWithinAt
          (fun v : ℝ => if v ≤ 0 then (0 : ℂ) else e.η (t + Real.log v)) (Ioi 0) 0 := by
        have hz : (if (0 : ℝ) ≤ 0 then (0 : ℂ) else e.η (t + Real.log 0)) = 0 := if_pos le_rfl
        change Tendsto (fun v : ℝ => if v ≤ 0 then (0 : ℂ) else e.η (t + Real.log v)) (𝓝[>] 0)
          (𝓝 (if (0 : ℝ) ≤ 0 then (0 : ℂ) else e.η (t + Real.log 0)))
        rw [hz]
        refine hη.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact (if_neg (not_le.2 (mem_Ioi.1 hv))).symm
      refine (continuousWithinAt_insert_self.2 hw).mono fun v hv => ?_
      rcases hv.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · have hloc : (fun v : ℝ => e.η (t + Real.log v)) =ᶠ[𝓝 u]
          (fun v : ℝ => if v ≤ 0 then (0 : ℂ) else e.η (t + Real.log v)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with v hv
        exact (if_neg (not_le.2 (mem_Ioi.1 hv))).symm
      have hat : ContinuousAt (fun v : ℝ => e.η (t + Real.log v)) u :=
        (hc.continuousAt).comp (continuousAt_const.add (Real.continuousAt_log hpos.ne'))
      exact (hat.congr hloc).continuousWithinAt
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases h : u ≤ 0
      · exact Or.inl (if_pos h)
      · have hlog := Real.log_nonpos hu.1 hu.2
        exact Or.inr ⟨t + Real.log u, mem_Iic.2 (by linarith), (if_neg h).symm⟩
    · rintro (hw | ⟨s, hs, hw⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (if_pos (le_refl (0 : ℝ))).trans hw.symm⟩
      · have hst : s ≤ t := hs
        refine ⟨Real.exp (s - t), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
        refine (if_neg (not_le.2 (Real.exp_pos (s - t)))).trans ?_
        rw [Real.log_exp, show t + (s - t) = s by ring]
        exact hw

theorem isCompact_trace_of_cont {e : PlaneRay} (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (t : ℝ) : IsCompact (e.trace t) := by
  obtain ⟨g, hg, h⟩ := exists_trace_param hc h0 t
  rw [← h]
  exact isCompact_Icc.image_of_continuousOn hg

theorem isConnected_trace_of_cont {e : PlaneRay} (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (t : ℝ) : IsConnected (e.trace t) := by
  obtain ⟨g, hg, h⟩ := exists_trace_param hc h0 t
  rw [← h]
  exact (isConnected_Icc zero_le_one).image g hg

/-- The first exit of a continuous ray which does leave the window. -/
theorem exitTime_spec_of_hit {e : PlaneRay} {V : Window} (hV : 0 ∈ points V) (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (hHit : ∃ t, e.η t ∉ points V) :
    e.η (e.exitTime V) ∉ points V ∧ (∀ t < e.exitTime V, e.η t ∈ points V) ∧
      ∀ t, e.η t ∉ points V → e.exitTime V ≤ t := by
  have hn : {t | e.η t ∉ points V}.Nonempty := hHit
  have hb : BddBelow {t | e.η t ∉ points V} := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually (V.isOpen.mem_nhds hV))
    exact ⟨a, fun t ht => le_of_not_ge fun h => ht (ha t h)⟩
  have hclosed : IsClosed {t | e.η t ∉ points V} := V.isOpen.isClosed_compl.preimage hc
  have hle : ∀ t, e.η t ∉ points V → e.exitTime V ≤ t := fun t ht => csInf_le hb ht
  have hhit : e.η (e.exitTime V) ∉ points V := hclosed.csInf_mem hn hb
  exact ⟨hhit, fun t ht => by_contra fun hn' => ht.not_ge (hle t hn'), hle⟩

theorem points_mono_of_exhausts {U' : Window} {V : ℕ → Window} (hV : Exhausts U' V) :
    Monotone (fun m : ℕ => points (V m)) :=
  monotone_nat_of_le_succ fun m => subset_closure.trans (hV.1 m).2.2

theorem exists_inside_of_exhausts {U' O' : Window} {V W : ℕ → Window} (hV : Exhausts U' V)
    (hW : Exhausts O' W) (hO : points O' ⊆ points U') (k : ℕ) :
    ∃ m, insideCompactly (W k) (V m) := by
  have hWk := (hW.1 k).1.2.2
  have hsub : closure (points (W k)) ⊆ ⋃ m : ℕ, points (V m) := by
    rw [hV.2]
    exact hWk.2.trans hO
  have hdir : Directed (· ⊆ ·) (fun m : ℕ => points (V m)) := (points_mono_of_exhausts hV).directed_le
  obtain ⟨m, hm⟩ := hWk.1.elim_directed_cover _ (fun m => (V m).isOpen) hsub hdir
  exact ⟨m, hWk.1, hm⟩

theorem consistent_addIndex {V : ℕ → Window} {g : Ray} (hc : Ray.consistent V g) (K : ℤ) :
    Ray.consistent V (Ray.addIndex g K) := by
  have hadd : ∀ (e : PlaneRay) (W : Window),
      (e.addIndex K).exitRay W = (e.exitRay W).addIndex K := fun e _ => by cases e; rfl
  intro m
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hc m
  refine ⟨⟨h1, h2, ?_⟩, ?_⟩
  · change ((g m).addIndex K).exitRay (V m) = (g m).addIndex K
    rw [hadd, h3]
  · change ((g (m + 1)).addIndex K).exitRay (V m) = (g m).addIndex K
    rw [hadd, h4]

theorem eta_eq_of_consistent {V : ℕ → Window} {g : Ray} (hc : Ray.consistent V g) {a b : ℕ}
    (hab : a ≤ b) {t : ℝ} (ht : t ≤ (g a).exitTime (V a)) : (g a).η t = (g b).η t := by
  have h := (consistent_endTime_le_and_eta hc hab).2 t
  rwa [min_eq_left ht] at h

theorem trace_eq_of_consistent {V : ℕ → Window} {g : Ray} (hc : Ray.consistent V g) {a b : ℕ}
    (hab : a ≤ b) {t : ℝ} (ht : t ≤ (g a).exitTime (V a)) : (g a).trace t = (g b).trace t := by
  have himg : (g a).η '' Iic t = (g b).η '' Iic t :=
    image_congr fun u hu => eta_eq_of_consistent hc hab ((mem_Iic.1 hu).trans ht)
  unfold PlaneRay.trace
  rw [himg]

theorem eq_exitRay_of_consistent {U' : Window} {V : ℕ → Window} (hV : Exhausts U' V) {g : Ray}
    (hcons : Ray.consistent V g) (hc : ∀ m, Continuous (g m).η)
    (h0 : ∀ m, Tendsto (g m).η atBot (𝓝 0)) {a b : ℕ} (hab : a ≤ b) :
    g a = (g b).exitRay (V a) := by
  induction b, hab using Nat.le_induction with
  | base => exact (hcons a).1.2.2.symm
  | succ b hab ih =>
    refine ih.trans ?_
    have h := exitRay_nested (hV.1 a).1.1 (hV.1 b).1.1 (points_mono_of_exhausts hV hab)
      (points_mono_of_exhausts hV b.le_succ) (hcons (b + 1)).1 (hc (b + 1)) (h0 (b + 1))
    rwa [(hcons b).2] at h

/-- The trace of a compact exit stays in the exhausted window. -/
theorem trace_subset_of_exhausts {U' : Window} {V : ℕ → Window} (hV : Exhausts U' V) {g : Ray}
    (hcons : Ray.consistent V g) (hc : ∀ m, Continuous (g m).η) {m : ℕ} {t : ℝ}
    (ht : t ≤ (g m).exitTime (V m)) : (g m).trace t ⊆ points U' := by
  have hcl : closure (points (V m)) ⊆ points U' := (hV.1 m).1.2.2.2
  have hsub : Iio ((g m).exitTime (V m)) ⊆ (g m).η ⁻¹' points (V m) :=
    fun u hu => (hcons m).1.2.1 u hu
  rintro w (hw | ⟨s, hs, hw⟩)
  · rw [hw]
    exact hcl (subset_closure (hV.1 m).1.1)
  · have hsT : s ∈ closure (Iio ((g m).exitTime (V m))) := by
      rw [closure_Iio]
      exact (mem_Iic.1 hs).trans ht
    rw [← hw]
    exact hcl ((hc m).closure_preimage_subset _ (closure_mono hsub hsT))

theorem add_mem_of_mem_around {U : Window} {z₀ w : ℂ} (hw : w ∈ points (around U z₀)) :
    w + z₀ ∈ points U := by
  unfold around at hw
  by_cases htop : U = ⊤
  · rw [htop]
    exact Set.mem_univ (w + z₀)
  · rw [if_neg htop] at hw
    have h : w ∈ interior {v : ℂ | v + z₀ ∈ points U} := hw
    have h' : w ∈ {v : ℂ | v + z₀ ∈ points U} := interior_subset h
    exact h'

theorem mem_around_of_add {O : Window} {z₀ w : ℂ} (hw : w + z₀ ∈ points O) :
    w ∈ points (around O z₀) := by
  unfold around
  by_cases htop : O = ⊤
  · rw [if_pos htop]
    exact Set.mem_univ w
  · rw [if_neg htop]
    have ho : IsOpen {v : ℂ | v + z₀ ∈ points O} :=
      O.isOpen.preimage (continuous_id.add continuous_const)
    have h : w ∈ interior {v : ℂ | v + z₀ ∈ points O} := by
      rw [ho.interior_eq]
      exact hw
    exact h

theorem around_subset {O U : Window} (hOU : O ≤ U) (z₀ : ℂ) :
    points (around O z₀) ⊆ points (around U z₀) :=
  fun _ hw => mem_around_of_add (hOU (add_mem_of_mem_around hw))

theorem finiteTrace_map_eq {a : PlaneRay} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0))
    (z₀ : ℂ) (s : ℝ) :
    ((a.prefixTo s).map (translate z₀)).finiteTrace = (fun w => w + z₀) '' a.trace s := by
  rw [finiteTrace_prefixTo_map_of_cont hc h0 z₀]
  ext w
  constructor
  · rintro (hw | ⟨t, ht, hw⟩)
    · exact ⟨0, mem_insert 0 _, (zero_add z₀).trans hw.symm⟩
    · exact ⟨a.η t, Or.inr ⟨t, ht, rfl⟩, hw⟩
  · rintro ⟨u, (rfl | ⟨t, ht, rfl⟩), rfl⟩
    · exact Or.inl (zero_add z₀)
    · exact Or.inr ⟨t, ht, rfl⟩

theorem pointsSeen_cut_eq {U : Window} {z₀ : ℂ} {g : Ray} (hc : ∀ m, Continuous (g m).η)
    (h0 : ∀ m, Tendsto (g m).η atBot (𝓝 0)) (hcons : Ray.consistent (exhauster (around U z₀)) g)
    {m : ℕ} {t : ℝ} (hm : t ≤ (g m).exitTime (exhauster (around U z₀) m)) :
    RayCut.pointsSeen U z₀ g (.cut t) = (fun w => w + z₀) '' (g m).trace t := by
  have hlive : t ≤ (g (sInf {r : ℕ | t ≤ Ray.endTime (around U z₀) g r})).exitTime
      (exhauster (around U z₀) (sInf {r : ℕ | t ≤ Ray.endTime (around U z₀) g r})) :=
    Nat.sInf_mem (s := {r : ℕ | t ≤ Ray.endTime (around U z₀) g r}) ⟨m, hm⟩
  have hle : sInf {r : ℕ | t ≤ Ray.endTime (around U z₀) g r} ≤ m :=
    Nat.sInf_le (s := {r : ℕ | t ≤ Ray.endTime (around U z₀) g r}) hm
  change ((((g (sInf {r : ℕ | t ≤ Ray.endTime (around U z₀) g r})).absolute t).prefixTo t).map
    (translate z₀)).finiteTrace = _
  generalize sInf {r : ℕ | t ≤ Ray.endTime (around U z₀) g r} = q at hlive hle ⊢
  rw [finiteTrace_map_eq (a := (g q).absolute t) ((hc q).comp (continuous_const.min continuous_id))
    ((h0 q).comp (tendsto_min_atBot t)) z₀ t, trace_absolute, min_self,
    trace_eq_of_consistent hcons hle hlive]

theorem pointsSeen_full_eq {U : Window} {z₀ : ℂ} {g : Ray} (hc : ∀ m, Continuous (g m).η)
    (h0 : ∀ m, Tendsto (g m).η atBot (𝓝 0)) :
    RayCut.pointsSeen U z₀ g .full =
      ⋃ m, (fun w => w + z₀) '' (g m).trace ((g m).exitTime (exhauster (around U z₀) m)) := by
  change (⋃ m, (((g m).prefixTo ((g m).exitTime (exhauster (around U z₀) m))).map
    (translate z₀)).finiteTrace) = _
  exact iUnion_congr fun m => finiteTrace_map_eq (hc m) (h0 m) z₀ _

/-- A valid cut sees its seed and stays in the background window. -/
theorem pointsSeen_subset {U : Window} {z₀ : ℂ} {g : Ray}
    (hEx : Exhausts (around U z₀) (exhauster (around U z₀))) (hc : ∀ m, Continuous (g m).η)
    (h0 : ∀ m, Tendsto (g m).η atBot (𝓝 0)) (hcons : Ray.consistent (exhauster (around U z₀)) g)
    (c : RayCut) (hv : c.valid (around U z₀) g) : RayCut.pointsSeen U z₀ g c ⊆ points U := by
  have hz : z₀ ∈ points U := by
    have h := add_mem_of_mem_around ((hEx.1 0).1.2.2.2 (subset_closure (hEx.1 0).1.1))
    rwa [zero_add] at h
  cases c with
  | seed =>
    intro w hw
    have hw' : w = z₀ := hw
    rw [hw']
    exact hz
  | cut t =>
    obtain ⟨m, hm⟩ := hv
    rw [pointsSeen_cut_eq hc h0 hcons hm]
    rintro _ ⟨w, hw, rfl⟩
    exact add_mem_of_mem_around (trace_subset_of_exhausts hEx hcons hc hm hw)
  | full =>
    rw [pointsSeen_full_eq hc h0]
    intro w hw
    obtain ⟨m, u, hu, rfl⟩ := mem_iUnion.1 hw
    exact add_mem_of_mem_around (trace_subset_of_exhausts hEx hcons hc le_rfl hu)

theorem seed_mem_pointsSeen {U : Window} {z₀ : ℂ} {g : Ray} (hc : ∀ m, Continuous (g m).η)
    (h0 : ∀ m, Tendsto (g m).η atBot (𝓝 0)) (hcons : Ray.consistent (exhauster (around U z₀)) g)
    (c : RayCut) (hv : c.valid (around U z₀) g) : z₀ ∈ RayCut.pointsSeen U z₀ g c := by
  cases c with
  | seed => exact Set.mem_singleton z₀
  | cut t =>
    obtain ⟨m, hm⟩ := hv
    rw [pointsSeen_cut_eq hc h0 hcons hm]
    exact ⟨0, mem_insert 0 _, zero_add z₀⟩
  | full =>
    rw [pointsSeen_full_eq hc h0]
    exact mem_iUnion.2 ⟨0, 0, mem_insert 0 _, zero_add z₀⟩

/-- A consistent ray `g` in the window `U'`, read through its exits `e` from an exhaustion of `O'`. -/
structure LocalExitData (U' O' : Window) (V W : ℕ → Window) (g : Ray) (e : ℕ → PlaneRay) : Prop where
  exU : Exhausts U' V
  exO : Exhausts O' W
  sub : points O' ⊆ points U'
  cons : Ray.consistent V g
  cont : ∀ m, g m ∈ planeCont
  lim : ∀ m, Tendsto (g m).η atBot (𝓝 0)
  loc : ∀ k, ∃ m, insideCompactly (W k) (V m) ∧ e k = (g m).exitRay (W k)

namespace LocalExitData
variable {U' O' : Window} {V W : ℕ → Window} {g : Ray} {e : ℕ → PlaneRay}

theorem eta_cont (D : LocalExitData U' O' V W g e) (m : ℕ) : Continuous (g m).η := (D.cont m).1.2

theorem exists_inside_ge (D : LocalExitData U' O' V W g e) (k m : ℕ) :
    ∃ M, m ≤ M ∧ insideCompactly (W k) (V M) := by
  obtain ⟨M, hM⟩ := exists_inside_of_exhausts D.exU D.exO D.sub k
  exact ⟨max m M, le_max_left m M,
    hM.1, hM.2.trans (points_mono_of_exhausts D.exU (le_max_right m M))⟩

theorem exitRay_eq (D : LocalExitData U' O' V W g e) {k a b : ℕ}
    (ha : insideCompactly (W k) (V a)) (hab : a ≤ b) :
    (g a).exitRay (W k) = (g b).exitRay (W k) := by
  have h := exitRay_nested (D.exO.1 k).1.1 (D.exU.1 a).1.1 (subset_closure.trans ha.2)
    (points_mono_of_exhausts D.exU hab) (D.cons b).1 (D.eta_cont b) (D.lim b)
  rwa [← eq_exitRay_of_consistent D.exU D.cons D.eta_cont D.lim hab] at h

theorem hit (D : LocalExitData U' O' V W g e) {B : Window} {m : ℕ} (hB : points B ⊆ points (V m)) :
    ∃ t, (g m).η t ∉ points B :=
  ⟨(g m).exitTime (V m), fun h => (D.cons m).1.1 (hB h)⟩

/-- Every sufficiently late member of the family has the same exit from `W k`. -/
theorem data (D : LocalExitData U' O' V W g e) {k m : ℕ} (hm : insideCompactly (W k) (V m)) :
    e k ∈ planeCont ∧ e k = (g m).absolute ((g m).exitTime (W k)) ∧
      localExitT W e k = (g m).exitTime (W k) ∧ (g m).exitTime (W k) ≤ (g m).exitTime (V m) := by
  obtain ⟨a, ha, hek⟩ := D.loc k
  have heq : e k = (g m).exitRay (W k) := by
    rcases le_total a m with hle | hle
    · exact hek.trans (D.exitRay_eq ha hle)
    · exact hek.trans (D.exitRay_eq hm hle).symm
  have hhit : ∃ t, (g m).η t ∉ points (W k) := D.hit (subset_closure.trans hm.2)
  have hcm : e k ∈ planeCont := by
    rw [heq]
    exact absolute_mem_planeCont (D.cont m) ((g m).exitTime (W k))
  have hsp := exitTime_spec_of_hit (D.exO.1 k).1.1 (D.eta_cont m) (D.lim m) hhit
  refine ⟨hcm, heq, ?_, hsp.2.2 _ fun h => (D.cons m).1.1 (hm.2 (subset_closure h))⟩
  unfold localExitT
  rw [planeContinuous_eq_of_cont hcm, heq]
  exact (exitRay_stopped_of_hit (D.exO.1 k).1.1 (D.eta_cont m) (D.lim m) hhit).1

theorem exitTime_eq (D : LocalExitData U' O' V W g e) {m M : ℕ} (hmM : m ≤ M) :
    (g m).exitTime (V m) = (g M).exitTime (V m) := by
  have h := (exitRay_stopped_of_hit (D.exU.1 m).1.1 (D.eta_cont M) (D.lim M)
    (D.hit (points_mono_of_exhausts D.exU hmM))).1
  rwa [← eq_exitRay_of_consistent D.exU D.cons D.eta_cont D.lim hmM] at h

theorem cut_eq (D : LocalExitData U' O' V W g e) {t : ℝ} (ht : ∃ k, t < localExitT W e k) :
    (∃ m, t ≤ (g m).exitTime (V m)) ∧ localCutRay V W e t = fun m => (g m).absolute t := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := ht
    obtain ⟨M, -, hM⟩ := D.exists_inside_ge k 0
    obtain ⟨-, -, hT, hle⟩ := D.data hM
    rw [hT] at hk
    exact ⟨M, hk.le.trans hle⟩
  have key : ∀ k, t < localExitT W e k →
      (fun m => if (planeContinuous (e k)).absolute t ∈ hitPast (V m) then
        (planeContinuous ((planeContinuous (e k)).absolute t)).exitRay (V m)
        else (planeContinuous (e k)).absolute t) = fun m => (g m).absolute t := by
    intro k hk
    funext m
    obtain ⟨M, hmM, hM⟩ := D.exists_inside_ge k m
    obtain ⟨hcont, heq, hT, hle⟩ := D.data hM
    rw [hT] at hk
    have hr : (planeContinuous (e k)).absolute t = (g M).absolute t := by
      rw [planeContinuous_eq_of_cont hcont, heq, absolute_absolute, min_eq_right hk.le]
    have hrc : (g M).absolute t ∈ planeCont := absolute_mem_planeCont (D.cont M) t
    have hgm : g m = (g M).exitRay (V m) :=
      eq_exitRay_of_consistent D.exU D.cons D.eta_cont D.lim hmM
    obtain ⟨hat, hbefore, -⟩ := exitTime_spec_of_hit (D.exU.1 m).1.1 (D.eta_cont M) (D.lim M)
      (D.hit (points_mono_of_exhausts D.exU hmM))
    have hiff : (g M).absolute t ∈ hitPast (V m) ↔ (g M).exitTime (V m) ≤ t :=
      hitPast_absolute_iff (D.cont M) hat hbefore
    have hgt : (g m).absolute t = (g M).absolute (min ((g M).exitTime (V m)) t) := by
      have h1 : (g m).absolute t = ((g M).exitRay (V m)).absolute t :=
        congrArg (fun r : PlaneRay => r.absolute t) hgm
      exact h1.trans (absolute_absolute (g M) ((g M).exitTime (V m)) t)
    change (if (planeContinuous (e k)).absolute t ∈ hitPast (V m) then
      (planeContinuous ((planeContinuous (e k)).absolute t)).exitRay (V m)
      else (planeContinuous (e k)).absolute t) = (g m).absolute t
    rw [hr, hgt]
    by_cases h : (g M).exitTime (V m) ≤ t
    · have hT' : ((g M).absolute t).exitTime (V m) = (g M).exitTime (V m) :=
        exitTime_absolute_of_first h hat hbefore
      rw [if_pos (hiff.2 h), planeContinuous_eq_of_cont hrc]
      unfold PlaneRay.exitRay
      rw [hT', absolute_absolute, min_comm]
    · rw [if_neg fun hh => h (hiff.1 hh), min_eq_right (not_le.1 h).le]
  exact key _ (Nat.sInf_mem (s := {k : ℕ | t < localExitT W e k}) ht)

theorem full_eq (D : LocalExitData U' O' V W g e) (hfull : localHasFull V W e) :
    (∀ m, ∃ k, (g m).exitTime (V m) < localExitT W e k) ∧ localFullRay V W e = g := by
  have key : ∀ m k, planeContinuous (e k) ∈ hitPast (V m) ∧
      (planeContinuous (e k)).exitTime (V m) < localExitT W e k →
      (g m).exitTime (V m) < localExitT W e k ∧ (planeContinuous (e k)).exitRay (V m) = g m := by
    rintro m k ⟨hhit, hlt⟩
    obtain ⟨M, hmM, hM⟩ := D.exists_inside_ge k m
    obtain ⟨hcont, heq, hT, hle⟩ := D.data hM
    obtain ⟨hat, hbefore, -⟩ := exitTime_spec_of_hit (D.exU.1 m).1.1 (D.eta_cont M) (D.lim M)
      (D.hit (points_mono_of_exhausts D.exU hmM))
    rw [planeContinuous_eq_of_cont hcont, heq] at hhit hlt
    have hτ : (g M).exitTime (V m) ≤ (g M).exitTime (W k) :=
      (hitPast_absolute_iff (D.cont M) hat hbefore).1 hhit
    have hT' : ((g M).absolute ((g M).exitTime (W k))).exitTime (V m) = (g M).exitTime (V m) :=
      exitTime_absolute_of_first hτ hat hbefore
    rw [hT'] at hlt
    refine ⟨(D.exitTime_eq hmM).trans_lt hlt, ?_⟩
    rw [planeContinuous_eq_of_cont hcont, heq,
      eq_exitRay_of_consistent D.exU D.cons D.eta_cont D.lim hmM]
    unfold PlaneRay.exitRay
    rw [hT', absolute_absolute, min_eq_right hτ]
  refine ⟨fun m => ?_, funext fun m => ?_⟩
  · obtain ⟨k, hk⟩ := hfull m
    exact ⟨k, (key m k hk).1⟩
  · have hk := Nat.sInf_mem (s := {k : ℕ | planeContinuous (e k) ∈ hitPast (V m) ∧
      (planeContinuous (e k)).exitTime (V m) < localExitT W e k}) (hfull m)
    exact (key m _ hk).2

/-- A piece of trace inside the component of the seed is seen strictly before some local exit. -/
theorem exists_lt (D : LocalExitData U' O' V W g e) {A : Set ℂ}
    (hO' : points O' = connectedComponentIn A 0) {m : ℕ} {t : ℝ}
    (ht : t ≤ (g m).exitTime (V m)) (htr : (g m).trace t ⊆ A) : ∃ k, t < localExitT W e k := by
  have h1 : (g m).trace t ⊆ ⋃ k, points (W k) := by
    rw [D.exO.2, hO']
    exact (isConnected_trace_of_cont (D.eta_cont m) (D.lim m) t).isPreconnected.subset_connectedComponentIn
      (mem_insert 0 _) htr
  obtain ⟨k, hk⟩ := (isCompact_trace_of_cont (D.eta_cont m) (D.lim m) t).elim_directed_cover _
    (fun k => (W k).isOpen) h1 (points_mono_of_exhausts D.exO).directed_le
  obtain ⟨M, hmM, hM⟩ := D.exists_inside_ge k m
  obtain ⟨-, -, hT, -⟩ := D.data hM
  have hsame : ∀ s ≤ t, (g M).η s ∈ points (W k) := fun s hs => by
    rw [← eta_eq_of_consistent D.cons hmM (hs.trans ht)]
    exact hk (Or.inr ⟨s, hs, rfl⟩)
  have hsp := exitTime_spec_of_hit (D.exO.1 k).1.1 (D.eta_cont M) (D.lim M)
    (D.hit (subset_closure.trans hM.2))
  refine ⟨k, ?_⟩
  rw [hT]
  by_contra hlt
  exact hsp.1 (hsame _ (not_lt.1 hlt))

theorem hasFull (D : LocalExitData U' O' V W g e) {A : Set ℂ}
    (hO' : points O' = connectedComponentIn A 0)
    (htr : ∀ m, (g m).trace ((g m).exitTime (V m)) ⊆ A) : localHasFull V W e := by
  intro m
  obtain ⟨k, hlt⟩ := D.exists_lt hO' le_rfl (htr m)
  obtain ⟨M, hmM, hM⟩ := D.exists_inside_ge k m
  obtain ⟨hcont, heq, hT, hle⟩ := D.data hM
  obtain ⟨hat, hbefore, -⟩ := exitTime_spec_of_hit (D.exU.1 m).1.1 (D.eta_cont M) (D.lim M)
    (D.hit (points_mono_of_exhausts D.exU hmM))
  rw [D.exitTime_eq hmM] at hlt
  have hτ : (g M).exitTime (V m) < (g M).exitTime (W k) := by rwa [hT] at hlt
  refine ⟨k, ?_⟩
  rw [planeContinuous_eq_of_cont hcont, heq, exitTime_absolute_of_first hτ.le hat hbefore]
  exact ⟨(hitPast_absolute_iff (D.cont M) hat hbefore).2 hτ.le, hlt⟩

end LocalExitData

/-! ### The absolute index of a request list -/

theorem origin_append_congr {n : ℕ} (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray)
    (p : RequestList n) {r r' : Request n} (hl : r.label = r'.label) (hc : r.atCut = r'.atCut) :
    Request.origin U z γ (p ++ [r]) = Request.origin U z γ (p ++ [r']) := by
  have hidx : r.index U z γ = r'.index U z γ := by
    unfold Request.index
    rw [hl, hc]
  unfold Request.origin
  by_cases htop : U = ⊤
  · rw [if_pos htop, if_pos htop, List.find?_append, List.find?_append]
    cases p.find? (fun r => r.atCut != .seed) with
    | some r₁ => rfl
    | none =>
      by_cases hs : r'.atCut = .seed
      · simp [hc, hs]
      · simp [hc, hs, hidx]
  · rw [if_neg htop, if_neg htop]

theorem origin_append_of_any {n : ℕ} (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray)
    (r : Request n) {p : RequestList n} (h : p.any (fun r => r.atCut != .seed) = true) :
    Request.origin U z γ (p ++ [r]) = Request.origin U z γ p := by
  unfold Request.origin
  by_cases htop : U = ⊤
  · rw [if_pos htop, if_pos htop, List.find?_append]
    obtain ⟨r₀, hr₀, hne⟩ := List.any_eq_true.1 h
    cases hf : p.find? (fun r => r.atCut != .seed) with
    | some r₁ => rfl
    | none => exact absurd hne (List.find?_eq_none.1 hf r₀ hr₀)
  · rw [if_neg htop, if_neg htop]

/-- Measurability of dyadic grid window fibers in `Window`:
for any `U : Window`, `m : ℕ`, and `W : Window`,
`{A : Window | win (points U ∩ rawGrid (points U \ points A) m) = W}` is measurable in `Window`! -/
theorem measurableSet_rawGrid_fiber (U : Window) (m : ℕ) (W : Window) :
    MeasurableSet {A : Window |
      win (points U ∩ {w | ∃ i j : ℤ, w ∈ {z : ℂ | z.re * (2 : ℝ) ^ m ∈ Icc (i : ℝ) (i + 1) ∧
          z.im * (2 : ℝ) ^ m ∈ Icc (j : ℝ) (j + 1)} ∧
        ((∃ v ∈ {z : ℂ | z.re * (2 : ℝ) ^ m ∈ Icc (i : ℝ) (i + 1) ∧
            z.im * (2 : ℝ) ^ m ∈ Icc (j : ℝ) (j + 1)}, ∃ u ∈ points U \ points A,
          max |v.re - u.re| |v.im - u.im| ≤ 2 / (2 : ℝ) ^ m) ∨
        (¬ Bornology.IsBounded (points U \ points A) ∧
          ∀ v ∈ {z : ℂ | z.re * (2 : ℝ) ^ m ∈ Icc (i : ℝ) (i + 1) ∧
            z.im * (2 : ℝ) ^ m ∈ Icc (j : ℝ) (j + 1)}, (2 : ℝ) ^ m ≤ max |v.re| |v.im|))}) = W} := by
  let d : ℝ := (2 : ℝ) ^ m
  have hd : 0 < d := by dsimp [d]; positivity
  let sq_m (i j : ℤ) : Set ℂ :=
    {z : ℂ | z.re * d ∈ Icc (i : ℝ) (i + 1) ∧ z.im * d ∈ Icc (j : ℝ) (j + 1)}
  let sel_A (A : Window) (i j : ℤ) : Prop :=
    (∃ v ∈ sq_m i j, ∃ u ∈ points U \ points A, max |v.re - u.re| |v.im - u.im| ≤ 2 / d) ∨
    (¬ Bornology.IsBounded (points U \ points A) ∧ ∀ v ∈ sq_m i j, d ≤ max |v.re| |v.im|)
  -- Step 1: For every `(i, j) : ℤ × ℤ`, `{A : Window | sel_A A i j}` is measurable in `Window`.
  have hsel_m : ∀ i j : ℤ, MeasurableSet {A : Window | sel_A A i j} := fun i j => by
    let F_ij : Set ℂ :=
      {u : ℂ | u.re ∈ Icc (((i : ℝ) - 2) / d) (((i : ℝ) + 3) / d) ∧
               u.im ∈ Icc (((j : ℝ) - 2) / d) (((j : ℝ) + 3) / d)}
    have hF_closed : IsClosed F_ij :=
      (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
    have hdisj1 : {A : Window | ∃ v ∈ sq_m i j, ∃ u ∈ points U \ points A, max |v.re - u.re| |v.im - u.im| ≤ 2 / d} =
        {A : Window | ((F_ij ∩ points U) \ points A).Nonempty} := by
      ext A
      simp only [mem_setOf_eq, Set.Nonempty, mem_diff, mem_inter_iff]
      constructor
      · rintro ⟨v, ⟨⟨hvr1, hvr2⟩, ⟨hvi1, hvi2⟩⟩, u, ⟨huU, hunA⟩, hmax⟩
        refine ⟨u, ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, huU⟩, hunA⟩
        · have h1 : |v.re - u.re| ≤ 2 / d := (le_max_left _ _).trans hmax
          rw [abs_le] at h1; rw [div_le_iff₀ hd]
          have h2 := (mul_le_mul_of_nonneg_right h1.2 hd.le)
          rw [div_mul_cancel₀ _ hd.ne'] at h2; linarith
        · have h1 : |v.re - u.re| ≤ 2 / d := (le_max_left _ _).trans hmax
          rw [abs_le] at h1; rw [le_div_iff₀ hd]
          have h2 := (mul_le_mul_of_nonneg_right h1.1 hd.le)
          rw [neg_mul, div_mul_cancel₀ _ hd.ne'] at h2; linarith
        · have h1 : |v.im - u.im| ≤ 2 / d := (le_max_right _ _).trans hmax
          rw [abs_le] at h1; rw [div_le_iff₀ hd]
          have h2 := (mul_le_mul_of_nonneg_right h1.2 hd.le)
          rw [div_mul_cancel₀ _ hd.ne'] at h2; linarith
        · have h1 : |v.im - u.im| ≤ 2 / d := (le_max_right _ _).trans hmax
          rw [abs_le] at h1; rw [le_div_iff₀ hd]
          have h2 := (mul_le_mul_of_nonneg_right h1.1 hd.le)
          rw [neg_mul, div_mul_cancel₀ _ hd.ne'] at h2; linarith
      · rintro ⟨u, ⟨⟨⟨hur1, hur2⟩, ⟨hui1, hui2⟩⟩, huU⟩, hunA⟩
        -- Clamp `u` to the square `sq_m i j`.
        let vr : ℝ := max ((i : ℝ) / d) (min (((i : ℝ) + 1) / d) u.re)
        let vi : ℝ := max ((j : ℝ) / d) (min (((j : ℝ) + 1) / d) u.im)
        let v : ℂ := ⟨vr, vi⟩
        refine ⟨v, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, u, ⟨huU, hunA⟩, max_le ?_ ?_⟩
        · have h1 : (i : ℝ) / d ≤ vr := le_max_left _ _
          exact (div_le_iff₀ hd).1 h1
        · have h1 : vr ≤ ((i : ℝ) + 1) / d := max_le (div_le_div_of_nonneg_right (by linarith) hd.le) (min_le_left _ _)
          exact (le_div_iff₀ hd).1 h1
        · have h1 : (j : ℝ) / d ≤ vi := le_max_left _ _
          exact (div_le_iff₀ hd).1 h1
        · have h1 : vi ≤ ((j : ℝ) + 1) / d := max_le (div_le_div_of_nonneg_right (by linarith) hd.le) (min_le_left _ _)
          exact (le_div_iff₀ hd).1 h1
        · rw [abs_le]
          have hlo : ((i : ℝ) - 2) / d ≤ u.re := hur1
          have hhi : u.re ≤ ((i : ℝ) + 3) / d := hur2
          constructor
          · -- `-(2/d) ≤ vr - u.re`
            by_cases h1 : u.re ≤ ((i : ℝ) + 1) / d
            · have : u.re ≤ vr := le_trans (le_min h1 le_rfl) (le_max_right _ _)
              linarith [show (0 : ℝ) < 2 / d by positivity]
            · push_neg at h1
              have : vr = ((i : ℝ) + 1) / d := by
                dsimp only [vr]; rw [min_eq_left h1.le, max_eq_right (div_le_div_of_nonneg_right (by linarith) hd.le)]
              have he : ((i : ℝ) + 3) / d = ((i : ℝ) + 1) / d + 2 / d := by rw [← add_div]; congr 1; ring
              change -(2 / d) ≤ vr - u.re
              rw [this]; linarith
          · -- `vr - u.re ≤ 2/d`
            by_cases h1 : (i : ℝ) / d ≤ u.re
            · have : vr ≤ u.re := max_le h1 (min_le_right _ _)
              linarith [show (0 : ℝ) < 2 / d by positivity]
            · push_neg at h1
              have : vr = (i : ℝ) / d := by
                dsimp only [vr]
                rw [min_eq_right (h1.le.trans (div_le_div_of_nonneg_right (by linarith) hd.le)), max_eq_left h1.le]
              have he : ((i : ℝ) - 2) / d = (i : ℝ) / d - 2 / d := sub_div _ _ _
              change vr - u.re ≤ 2 / d
              rw [this]; linarith
        · rw [abs_le]
          have hlo : ((j : ℝ) - 2) / d ≤ u.im := hui1
          have hhi : u.im ≤ ((j : ℝ) + 3) / d := hui2
          constructor
          · by_cases h1 : u.im ≤ ((j : ℝ) + 1) / d
            · have : u.im ≤ vi := le_trans (le_min h1 le_rfl) (le_max_right _ _)
              linarith [show (0 : ℝ) < 2 / d by positivity]
            · push_neg at h1
              have : vi = ((j : ℝ) + 1) / d := by
                dsimp only [vi]; rw [min_eq_left h1.le, max_eq_right (div_le_div_of_nonneg_right (by linarith) hd.le)]
              have he : ((j : ℝ) + 3) / d = ((j : ℝ) + 1) / d + 2 / d := by rw [← add_div]; congr 1; ring
              change -(2 / d) ≤ vi - u.im
              rw [this]; linarith
          · by_cases h1 : (j : ℝ) / d ≤ u.im
            · have : vi ≤ u.im := max_le h1 (min_le_right _ _)
              linarith [show (0 : ℝ) < 2 / d by positivity]
            · push_neg at h1
              have : vi = (j : ℝ) / d := by
                dsimp only [vi]
                rw [min_eq_right (h1.le.trans (div_le_div_of_nonneg_right (by linarith) hd.le)), max_eq_left h1.le]
              have he : ((j : ℝ) - 2) / d = (j : ℝ) / d - 2 / d := sub_div _ _ _
              change vi - u.im ≤ 2 / d
              rw [this]; linarith
    have h1m : MeasurableSet {A : Window | ∃ v ∈ sq_m i j, ∃ u ∈ points U \ points A, max |v.re - u.re| |v.im - u.im| ≤ 2 / d} := by
      rw [hdisj1]; exact measurableSet_closed_inter_open_diff_nonempty hF_closed U.isOpen
    have h2m : MeasurableSet {A : Window | ¬ Bornology.IsBounded (points U \ points A) ∧ ∀ v ∈ sq_m i j, d ≤ max |v.re| |v.im|} := by
      by_cases hall : ∀ v ∈ sq_m i j, d ≤ max |v.re| |v.im|
      · have he : {A : Window | ¬ Bornology.IsBounded (points U \ points A) ∧ ∀ v ∈ sq_m i j, d ≤ max |v.re| |v.im|} =
            {A : Window | ¬ Bornology.IsBounded (points U \ points A)} := by
          ext A; exact and_iff_left hall
        rw [he]; exact measurableSet_wall_unbounded U
      · have he : {A : Window | ¬ Bornology.IsBounded (points U \ points A) ∧ ∀ v ∈ sq_m i j, d ≤ max |v.re| |v.im|} = ∅ :=
          Set.eq_empty_of_forall_notMem fun A h => hall h.2
        rw [he]; exact MeasurableSet.empty
    exact h1m.union h2m
  -- Step 2: Every `A : Window` has its selection predicate `fun (i, j) => sel_A A i j` represented by
  -- a code `p : Bool × Finset (ℤ × ℤ)` (just as in `countable_range_rawGrid`), so the fiber is a
  -- countable union over `p : Bool × Finset (ℤ × ℤ)` of countable intersections of `{sel_A A i j}`.
  let decodeSet (p : Bool × Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
    if p.1 then (p.2 : Set (ℤ × ℤ)) else ((p.2 : Set (ℤ × ℤ))ᶜ)
  let winOf (p : Bool × Finset (ℤ × ℤ)) : Window :=
    win (points U ∩ {w : ℂ | ∃ i j : ℤ, w ∈ sq_m i j ∧ (i, j) ∈ decodeSet p})
  have hcode : ∀ A : Window, ∃ p : Bool × Finset (ℤ × ℤ),
      ∀ i j : ℤ, sel_A A i j ↔ (i, j) ∈ decodeSet p := fun A => by
    by_cases hKb : Bornology.IsBounded (points U \ points A)
    · obtain ⟨R, hR⟩ := hKb.subset_closedBall (0 : ℂ)
      let M : ℤ := ⌈(max R 0 + 4) * d⌉
      let F : Finset (ℤ × ℤ) := (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).filter (fun ij => sel_A A ij.1 ij.2)
      refine ⟨(true, F), fun i j => ?_⟩
      simp only [decodeSet, ↓reduceIte, Finset.mem_coe, F, Finset.mem_filter]
      refine ⟨fun hsel => ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, hsel⟩, fun h => h.2⟩
      · rcases hsel with ⟨v, hv, u, hu, hvu⟩ | ⟨hunb, _⟩
        · have huR : ‖u‖ ≤ max R 0 := (by simpa [mem_closedBall, dist_zero_right] using hR hu : ‖u‖ ≤ R).trans (le_max_left _ _)
          have h1 : 2 / d ≤ 2 := by
            rw [div_le_iff₀ hd]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
          have hvre : |v.re| ≤ max R 0 + 2 := by
            have hure : |u.re| ≤ max R 0 := (Complex.abs_re_le_norm u).trans huR
            have : v.re = u.re + (v.re - u.re) := by ring
            rw [this]; linarith [abs_add_le u.re (v.re - u.re), le_max_left |v.re - u.re| |v.im - u.im|]
          have hM := Int.le_ceil ((max R 0 + 4) * d)
          have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
          have habs : |v.re * d| = |v.re| * d := by rw [abs_mul, abs_of_pos hd]
          have hlo : -(|v.re| * d) ≤ v.re * d := by rw [← habs]; exact neg_abs_le _
          have hhi : v.re * d ≤ |v.re| * d := by rw [← habs]; exact le_abs_self _
          have hi1 : (-M : ℝ) ≤ (i : ℝ) := by nlinarith [hv.1.1, hv.1.2]
          have hi2 : (i : ℝ) ≤ (M : ℝ) := by nlinarith [hv.1.1, hv.1.2]
          exact ⟨by exact_mod_cast hi1, by exact_mod_cast hi2⟩
        · exact (hunb hKb).elim
      · rcases hsel with ⟨v, hv, u, hu, hvu⟩ | ⟨hunb, _⟩
        · have huR : ‖u‖ ≤ max R 0 := (by simpa [mem_closedBall, dist_zero_right] using hR hu : ‖u‖ ≤ R).trans (le_max_left _ _)
          have h1 : 2 / d ≤ 2 := by
            rw [div_le_iff₀ hd]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
          have hvim : |v.im| ≤ max R 0 + 2 := by
            have huim : |u.im| ≤ max R 0 := (Complex.abs_im_le_norm u).trans huR
            have : v.im = u.im + (v.im - u.im) := by ring
            rw [this]; linarith [abs_add_le u.im (v.im - u.im), le_max_right |v.re - u.re| |v.im - u.im|]
          have hM := Int.le_ceil ((max R 0 + 4) * d)
          have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
          have habs : |v.im * d| = |v.im| * d := by rw [abs_mul, abs_of_pos hd]
          have hlo : -(|v.im| * d) ≤ v.im * d := by rw [← habs]; exact neg_abs_le _
          have hhi : v.im * d ≤ |v.im| * d := by rw [← habs]; exact le_abs_self _
          have hj1 : (-M : ℝ) ≤ (j : ℝ) := by nlinarith [hv.2.1, hv.2.2]
          have hj2 : (j : ℝ) ≤ (M : ℝ) := by nlinarith [hv.2.1, hv.2.2]
          exact ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩
        · exact (hunb hKb).elim
    · let M : ℤ := ⌈(d + 2) * d⌉
      let F : Finset (ℤ × ℤ) := (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).filter (fun ij => ¬ sel_A A ij.1 ij.2)
      refine ⟨(false, F), fun i j => ?_⟩
      simp only [decodeSet, Bool.false_eq_true, ↓reduceIte, mem_compl_iff, Finset.mem_coe, F, Finset.mem_filter]
      refine ⟨fun hsel h => h.2 hsel, fun hnot => ?_⟩
      by_contra hnsel
      apply hnot
      refine ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, hnsel⟩
      · have hnotext : ¬ (∀ v ∈ sq_m i j, d ≤ max |v.re| |v.im|) := fun h => hnsel (Or.inr ⟨hKb, h⟩)
        push_neg at hnotext
        obtain ⟨v, hv, hvm⟩ := hnotext
        have hvre : |v.re| < d := (le_max_left _ _).trans_lt hvm
        have hM := Int.le_ceil ((d + 2) * d)
        have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
        have habs : |v.re * d| = |v.re| * d := by rw [abs_mul, abs_of_pos hd]
        have hlo : -(|v.re| * d) ≤ v.re * d := by rw [← habs]; exact neg_abs_le _
        have hhi : v.re * d ≤ |v.re| * d := by rw [← habs]; exact le_abs_self _
        have hi1 : (-M : ℝ) ≤ (i : ℝ) := by nlinarith [hv.1.1, hv.1.2]
        have hi2 : (i : ℝ) ≤ (M : ℝ) := by nlinarith [hv.1.1, hv.1.2]
        exact ⟨by exact_mod_cast hi1, by exact_mod_cast hi2⟩
      · have hnotext : ¬ (∀ v ∈ sq_m i j, d ≤ max |v.re| |v.im|) := fun h => hnsel (Or.inr ⟨hKb, h⟩)
        push_neg at hnotext
        obtain ⟨v, hv, hvm⟩ := hnotext
        have hvim : |v.im| < d := (le_max_right _ _).trans_lt hvm
        have hM := Int.le_ceil ((d + 2) * d)
        have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
        have habs : |v.im * d| = |v.im| * d := by rw [abs_mul, abs_of_pos hd]
        have hlo : -(|v.im| * d) ≤ v.im * d := by rw [← habs]; exact neg_abs_le _
        have hhi : v.im * d ≤ |v.im| * d := by rw [← habs]; exact le_abs_self _
        have hj1 : (-M : ℝ) ≤ (j : ℝ) := by nlinarith [hv.2.1, hv.2.2]
        have hj2 : (j : ℝ) ≤ (M : ℝ) := by nlinarith [hv.2.1, hv.2.2]
        exact ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩
  have heq : {A : Window | win (points U ∩ {w | ∃ i j : ℤ, w ∈ sq_m i j ∧ sel_A A i j}) = W} =
      ⋃ p ∈ {p : Bool × Finset (ℤ × ℤ) | winOf p = W},
        ⋂ i : ℤ, ⋂ j : ℤ, if (i, j) ∈ decodeSet p then {A | sel_A A i j} else {A | sel_A A i j}ᶜ := by
    ext A
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hW
      obtain ⟨p, hp⟩ := hcode A
      have hwin_eq : winOf p = W := by
        rw [← hW]; dsimp only [winOf]; congr 2; ext w; simp [hp]
      refine ⟨p, hwin_eq, fun i j => ?_⟩
      by_cases hmem : (i, j) ∈ decodeSet p
      · simp [hmem, (hp i j).2 hmem]
      · have hn : ¬ sel_A A i j := fun h => hmem ((hp i j).1 h)
        simpa [hmem] using hn
    · rintro ⟨p, hwin_eq, hall⟩
      rw [← hwin_eq]; dsimp only [winOf]; congr 2; ext w
      refine exists_congr fun i => exists_congr fun j => and_congr_right fun _ => ?_
      have hij := hall i j
      by_cases hmem : (i, j) ∈ decodeSet p
      · simp [hmem] at hij ⊢; exact hij
      · simp [hmem] at hij ⊢; exact hij
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun p _ =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => by
      split_ifs
      · exact hsel_m i j
      · exact (hsel_m i j).compl

set_option maxHeartbeats 4000000 in
/-- **Deterministic measurable schedule replay from local exits**:
given `ha : Schedule.adapted U z P γ s .all`, an open `O ≤ U`, and the local compact-exit array
`E : Ω → Fin n → ℕ → PlaneRay` defined by `E x i k = Ray.stop (around U (z i)) (exhauster (aroundComp O (z i)) k) (γ' x i)`
(for `z i ∈ points O`, where `γ' x i = Ray.addIndex (γ x i) (K x)` for a uniform shift `K : Ω → ℤ` in the plane and `K = 0` in proper domains),
there exists a **measurable** function `replay : (Fin n → ℕ → PlaneRay) → Option (Reports n)` such that
`replay (E x) = if points U \ points (Schedule.outside U z (γ x) (s x)) ⊆ points O then some (Schedule.record U z (γ x) (s x) .all) else none`
for `P`-a.e. `x`! -/
theorem exists_measurable_replay_from_local_exits {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {U O : Window} (hOU : O ≤ U) {z : Fin n → ℂ} {P : Measure Ω}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
    (ha : Schedule.adapted U z P γ s .all)
    (hcont : ∀ᵐ x ∂P, ∀ i : Fin n, ∀ m : ℕ, γ x i m ∈ N20_0.planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0))
    (hcons : ∀ᵐ x ∂P, ∀ i : Fin n, Ray.consistent (exhauster (around U (z i))) (γ x i))
    (hExhU : ∀ i : Fin n, Exhausts (around U (z i)) (exhauster (around U (z i))))
    (hExhO : ∀ i : Fin n, z i ∈ points O → Exhausts (aroundComp O (z i)) (exhauster (aroundComp O (z i))))
    (K : Ω → ℤ) (hK_prop : U ≠ ⊤ → ∀ x, K x = 0) :
    let γ' : Ω → Fin n → Ray := fun x i => Ray.addIndex (γ x i) (K x)
    let E : Ω → Fin n → ℕ → PlaneRay := fun x i k =>
      if z i ∈ points O then Ray.stop (around U (z i)) (exhauster (aroundComp O (z i)) k) (γ' x i)
      else default
    ∃ replay : (Fin n → ℕ → PlaneRay) → Option (Reports n), Measurable replay ∧
      ∀ᵐ x ∂P, replay (E x) =
        if points U \ points (Schedule.outside U z (γ x) (s x)) ⊆ points O then
          some (Schedule.record U z (γ x) (s x) .all)
        else none := by
  intro γ' E
  -- Step 1: Extract measurable deterministic decision rules from `ha : Schedule.adapted U z P γ s .all`.
  have hdecNext_ex : ∀ j : Fin l, ∃ f : Reports n → Fin n × Bool, Measurable f ∧
      ∀ᵐ x ∂P, f (Request.report U z (γ x) ((List.ofFn (s x)).take j.1) .all) =
        ((s x j).label, decide ((s x j).atCut = .seed)) := fun j => by
    obtain ⟨_, f, hfm, hfae⟩ := (ha.2 j).2.1
    exact ⟨f, hfm, hfae⟩
  choose decNext hdecNext_m hdecNext_ae using hdecNext_ex
  have hdecByTime_ex : ∀ (j : Fin l) (q : ℚ), ∃ S : Set (Reports n), MeasurableSet S ∧
      ∀ᵐ x ∂P, (Request.report U z (γ x) ((List.ofFn (s x)).take j.1 ++ [⟨(s x j).label, .cut (q : ℝ), true⟩]) .all ∈ S) ↔
        (s x j).atCut.byTime (around U (z (s x j).label)) (γ x (s x j).label) (q : ℝ) := fun j q => by
    obtain ⟨A, ⟨S, hSm, rfl⟩, hAae⟩ := (ha.2 j).2.2.2 (q : ℝ)
    refine ⟨S, hSm, ?_⟩
    filter_upwards [hAae] with x hx
    exact hx.symm
  choose decByTime hdecByTime_m hdecByTime_ae using hdecByTime_ex
  -- Shorthands for exhausters `V i` and `W i`.
  let V (i : Fin n) : ℕ → Window := exhauster (around U (z i))
  let W (i : Fin n) : ℕ → Window := exhauster (aroundComp O (z i))
  -- Step 2: Measurable helper functions for one step of the replay.
  let rayIndexAt (i : Fin n) (r : Ray) (t : ℝ) : ℤ :=
    turnIndex ((planeContinuous (r 0)).U t)
  have hrayIndexAt_m (i : Fin n) : Measurable (fun p : Ray × ℝ => rayIndexAt i p.1 p.2) := by
    let r0 : Ray → PlaneRay := fun r => planeContinuous (r 0)
    have hr0_m : Measurable r0 := measurable_planeContinuous.comp (measurable_pi_apply 0)
    have hU_m : Measurable (fun p : Ray × ℝ => (r0 p.1).U p.2) :=
      (N20_0.measurable_planeEval (hr0_m.comp measurable_fst) (fun p => planeContinuous_cont _) measurable_snd).1
    exact measurable_turnIndex.comp hU_m
  let rayIndexFull (i : Fin n) (r : Ray) : ℤ :=
    turnIndex ((planeContinuous (r 0)).U ((planeContinuous (r 0)).exitTime (V i 0)))
  have hrayIndexFull_m (i : Fin n) : Measurable (rayIndexFull i) := by
    let r0 : Ray → PlaneRay := fun r => planeContinuous (r 0)
    have hr0_m : Measurable r0 := measurable_planeContinuous.comp (measurable_pi_apply 0)
    have ht_m : Measurable (fun r : Ray => (r0 r).exitTime (V i 0)) :=
      (measurable_exitTime_version (V i 0)).comp (measurable_pi_apply 0)
    have hU_m : Measurable (fun r : Ray => (r0 r).U ((r0 r).exitTime (V i 0))) :=
      (N20_0.measurable_planeEval hr0_m (fun r => planeContinuous_cont _) ht_m).1
    exact measurable_turnIndex.comp hU_m
  -- Note `Ray.addIndex` on `localCutRay` / `localFullRay` is measurable because every coordinate is continuous.
  let shiftRay (r : Ray) (k : ℤ) : Ray := fun m => (planeContinuous (r m)).addIndex k
  have hshiftRay_m : Measurable (Function.uncurry shiftRay) := by
    refine measurable_pi_iff.2 fun m => ?_
    have heq : (fun p : Ray × ℤ => shiftRay p.1 p.2 m) = fun p => liftRay (planeContinuous (p.1 m)) p.2 :=
      funext fun p => by dsimp only [shiftRay, PlaneRay.addIndex, liftRay]
    change Measurable (fun p : Ray × ℤ => shiftRay p.1 p.2 m)
    rw [heq]
    exact measurable_liftRay (measurable_planeContinuous.comp ((measurable_pi_apply m).comp measurable_fst))
      (fun _ => planeContinuous_cont _) measurable_snd
  -- Define `inO_i (i : Fin n) (e : Fin n → ℕ → PlaneRay) (t : ℝ) : Prop`.
  let inO (i : Fin n) (e : Fin n → ℕ → PlaneRay) (t : ℝ) : Prop :=
    ∃ k : ℕ, t < localExitT (W i) (e i) k
  have hinO_m (i : Fin n) : MeasurableSet {p : (Fin n → ℕ → PlaneRay) × ℝ | inO i p.1 p.2} := by
    have heq : {p : (Fin n → ℕ → PlaneRay) × ℝ | inO i p.1 p.2} =
        ⋃ k : ℕ, {p | p.2 < localExitT (W i) (p.1 i) k} := by ext p; simp [inO]
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_lt measurable_snd ((measurable_localExitT (W i) k).comp ((measurable_pi_apply i).comp measurable_fst))
  -- Build one-step measurable transition `stepFn (j : Fin l) : (Fin n → ℕ → PlaneRay) × Option (Reports n × Option ℤ) → Option (Reports n × Option ℤ)`.
  let stepOne (j : Fin l) (e : Fin n → ℕ → PlaneRay) (st : Reports n × Option ℤ) : Option (Reports n × Option ℤ) :=
    let old := st.1
    let ref_opt := st.2
    let nxt := decNext j old
    let i := nxt.1
    if z i ∉ points O then none
    else if nxt.2 then
      some (old ++ [(i, .seed, true, default)], ref_opt)
    else
      let cutR (t : ℝ) : Ray := localCutRay (V i) (W i) (e i) t
      let idxC (t : ℝ) : ℤ := rayIndexAt i (cutR t) t
      let refC (t : ℝ) : ℤ := if U = ⊤ then ref_opt.getD (idxC t) else 0
      let nowC (t : ℝ) : Reports n := old ++ [(i, .cut t, true, shiftRay (cutR t) (-(refC t)))]
      let P_rat (q : ℚ) : Prop := inO i e (q : ℝ) ∧ nowC (q : ℝ) ∈ decByTime j q
      if ∃ q : ℚ, P_rat q then
        let s₀ : ℝ := (⨅ q : ℚ, if P_rat q then ((q : ℝ) : EReal) else ⊤).toReal
        if inO i e s₀ then
          some (nowC s₀, some (refC s₀))
        else none
      else if localHasFull (V i) (W i) (e i) then
        let fullR : Ray := localFullRay (V i) (W i) (e i)
        let idxF : ℤ := rayIndexFull i fullR
        let refF : ℤ := if U = ⊤ then ref_opt.getD idxF else 0
        some (old ++ [(i, .full, true, shiftRay fullR (-refF))], some refF)
      else none
  -- Measurability of `stepOne j` on `(Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)`.
  have hstepOne_m (j : Fin l) : Measurable (Function.uncurry (stepOne j)) := by
    -- Split by the finite label `i : Fin n` and `Bool` (`nxt.2`).
    have hlab_m : Measurable (fun p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) => (decNext j p.2.1).1) :=
      measurable_fst.comp (hdecNext_m j |>.comp (measurable_fst.comp measurable_snd))
    have hseed_m : Measurable (fun p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) => (decNext j p.2.1).2) :=
      measurable_snd.comp (hdecNext_m j |>.comp (measurable_fst.comp measurable_snd))
    -- It suffices to prove measurability for each fixed `i : Fin n`.
    let branch_i (i : Fin n) (p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) : Option (Reports n × Option ℤ) :=
      let e := p.1; let old := p.2.1; let ref_opt := p.2.2
      if z i ∉ points O then none
      else if (decNext j old).2 then
        some (old ++ [(i, .seed, true, default)], ref_opt)
      else
        let cutR (t : ℝ) : Ray := localCutRay (V i) (W i) (e i) t
        let idxC (t : ℝ) : ℤ := rayIndexAt i (cutR t) t
        let refC (t : ℝ) : ℤ := if U = ⊤ then ref_opt.getD (idxC t) else 0
        let nowC (t : ℝ) : Reports n := old ++ [(i, .cut t, true, shiftRay (cutR t) (-(refC t)))]
        let P_rat (q : ℚ) : Prop := inO i e (q : ℝ) ∧ nowC (q : ℝ) ∈ decByTime j q
        if ∃ q : ℚ, P_rat q then
          let s₀ : ℝ := (⨅ q : ℚ, if P_rat q then ((q : ℝ) : EReal) else ⊤).toReal
          if inO i e s₀ then
            some (nowC s₀, some (refC s₀))
          else none
        else if localHasFull (V i) (W i) (e i) then
          let fullR : Ray := localFullRay (V i) (W i) (e i)
          let idxF : ℤ := rayIndexFull i fullR
          let refF : ℤ := if U = ⊤ then ref_opt.getD idxF else 0
          some (old ++ [(i, .full, true, shiftRay fullR (-refF))], some refF)
        else none
    have hbranch_m (i : Fin n) : Measurable (branch_i i) := by
      have happend_m : ∀ {α : Type} [MeasurableSpace α],
          Measurable (fun p : List α × α => p.1 ++ [p.2]) := fun {α} _ => by
        refine measurable_comap_iff.2 (measurable_pi_iff.2 fun k => ?_)
        have hlen_m : Measurable (fun l : List α => l.length) := by
          refine measurable_to_countable' fun m => ?_
          cases m with
          | zero =>
            have heq : (fun l : List α => l.length) ⁻¹' {0} = {l | l[0]? = none} := by
              ext l; simp [List.getElem?_eq_none_iff]
            rw [heq]; exact (measurable_list_getElem? 0) measurableSet_option_none
          | succ m =>
            have heq : (fun l : List α => l.length) ⁻¹' {m + 1} =
                {l | l[m]? ≠ none} ∩ {l | l[m + 1]? = none} := by
              ext l; simp [List.getElem?_eq_none_iff]; omega
            rw [heq]
            exact ((measurable_list_getElem? m) measurableSet_option_none).compl.inter
              ((measurable_list_getElem? (m + 1)) measurableSet_option_none)
        have heq_k : (fun p : List α × α => (p.1 ++ [p.2])[k]?) =
            fun p => if p.1.length = k then some p.2 else p.1[k]? := by
          funext ⟨l, a⟩
          by_cases hl : l.length = k
          · simp [hl]
          · simp only [hl, ↓reduceIte]
            by_cases hlt : k < l.length
            · exact List.getElem?_append_left hlt
            · have hgt : l.length + 1 ≤ k := by omega
              rw [List.getElem?_eq_none (by simpa using hgt), List.getElem?_eq_none (by omega)]
        dsimp only [Function.comp_apply]; rw [heq_k]
        exact Measurable.ite ((hlen_m.comp measurable_fst) (measurableSet_singleton k))
          (measurable_option_some.comp measurable_snd)
          ((measurable_list_getElem? k).comp measurable_fst)
      by_cases hzO : z i ∉ points O
      · simp only [branch_i, hzO, ↓reduceIte]; exact measurable_const
      · simp only [branch_i, hzO, ↓reduceIte]
        -- Helper: measurability of `getD : Option ℤ × ℤ → ℤ`
        have hgetD_m : Measurable (fun q : Option ℤ × ℤ => q.1.getD q.2) := by
          exact measurable_from_prod_countable_left fun y => measurable_option_getD y
        -- Helper: measurability of `(p, t) ↦ nowC p t` and `(p, t) ↦ refC p t`
        let cutR_fn (p : ((Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) × ℝ) : Ray :=
          localCutRay (V i) (W i) (p.1.1 i) p.2
        have hcutR_m : Measurable cutR_fn := by
          have h1 : Measurable (fun p : ((Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) × ℝ => p.1.1 i) :=
            (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
          exact (measurable_localCutRay (V i) (W i)).comp (h1.prodMk measurable_snd)
        let idxC_fn (p : ((Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) × ℝ) : ℤ :=
          rayIndexAt i (cutR_fn p) p.2
        have hidxC_m : Measurable idxC_fn := (hrayIndexAt_m i).comp (hcutR_m.prodMk measurable_snd)
        let refC_fn (p : ((Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) × ℝ) : ℤ :=
          if U = ⊤ then p.1.2.2.getD (idxC_fn p) else 0
        have hrefC_m : Measurable refC_fn := by
          by_cases htop : U = ⊤
          · simp only [refC_fn, htop, ↓reduceIte]
            exact hgetD_m.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk hidxC_m)
          · simp only [refC_fn, htop, ↓reduceIte]; exact measurable_const
        have cut_m : Measurable (RayCut.cut) := by
          refine measurable_iff_comap_le.2 ?_
          change MeasurableSpace.comap RayCut.cut (MeasurableSpace.comap RayCut.encode inferInstance) ≤ _
          rw [MeasurableSpace.comap_comp]
          exact Measurable.comap_le (measurable_option_some.comp measurable_option_some)
        let nowC_fn (p : ((Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) × ℝ) : Reports n :=
          p.1.2.1 ++ [(i, .cut p.2, true, shiftRay (cutR_fn p) (-(refC_fn p)))]
        have hnowC_m : Measurable nowC_fn := by
          have hentry_m : Measurable (fun p : ((Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) × ℝ =>
              (i, RayCut.cut p.2, true, shiftRay (cutR_fn p) (-(refC_fn p)))) :=
            measurable_const.prodMk ((cut_m.comp measurable_snd).prodMk
              (measurable_const.prodMk (hshiftRay_m.comp (hcutR_m.prodMk hrefC_m.neg))))
          exact happend_m.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk hentry_m)
        have hPrat_m (q : ℚ) : MeasurableSet {p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) |
            inO i p.1 (q : ℝ) ∧ nowC_fn (p, (q : ℝ)) ∈ decByTime j q} :=
          ((hinO_m i).preimage (measurable_fst.prodMk measurable_const)).inter
            ((hnowC_m.comp (measurable_id.prodMk measurable_const)) (hdecByTime_m j q))
        have hex_m : MeasurableSet {p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) |
            ∃ q : ℚ, inO i p.1 (q : ℝ) ∧ nowC_fn (p, (q : ℝ)) ∈ decByTime j q} := by
          have heq : {p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) |
              ∃ q : ℚ, inO i p.1 (q : ℝ) ∧ nowC_fn (p, (q : ℝ)) ∈ decByTime j q} =
              ⋃ q : ℚ, {p | inO i p.1 (q : ℝ) ∧ nowC_fn (p, (q : ℝ)) ∈ decByTime j q} := by ext p; simp
          rw [heq]; exact MeasurableSet.iUnion hPrat_m
        let s0_fn (p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) : ℝ :=
          (⨅ q : ℚ, if inO i p.1 (q : ℝ) ∧ nowC_fn (p, (q : ℝ)) ∈ decByTime j q then ((q : ℝ) : EReal) else ⊤).toReal
        have hs0_m : Measurable s0_fn :=
          measurable_ereal_toReal.comp (Measurable.iInf fun q => Measurable.ite (hPrat_m q) measurable_const measurable_const)
        have hinO_s0_m : MeasurableSet {p | inO i p.1 (s0_fn p)} :=
          (hinO_m i).preimage (measurable_fst.prodMk hs0_m)
        have hcase1_m : Measurable (fun p => if inO i p.1 (s0_fn p) then
            some (nowC_fn (p, s0_fn p), some (refC_fn (p, s0_fn p))) else none) :=
          Measurable.ite hinO_s0_m
            (measurable_option_some.comp ((hnowC_m.comp (measurable_id.prodMk hs0_m)).prodMk
              (measurable_option_some.comp (hrefC_m.comp (measurable_id.prodMk hs0_m)))))
            measurable_const
        have hfull_m : MeasurableSet {p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) | localHasFull (V i) (W i) (p.1 i)} :=
          (measurableSet_localHasFull (V i) (W i)).preimage ((measurable_pi_apply i).comp measurable_fst)
        let fullR_fn (p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) : Ray := localFullRay (V i) (W i) (p.1 i)
        have hfullR_m : Measurable fullR_fn := (measurable_localFullRay (V i) (W i)).comp ((measurable_pi_apply i).comp measurable_fst)
        let idxF_fn (p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) : ℤ := rayIndexFull i (fullR_fn p)
        have hidxF_m : Measurable idxF_fn := (hrayIndexFull_m i).comp hfullR_m
        let refF_fn (p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) : ℤ :=
          if U = ⊤ then p.2.2.getD (idxF_fn p) else 0
        have hrefF_m : Measurable refF_fn := by
          by_cases htop : U = ⊤
          · simp only [refF_fn, htop, ↓reduceIte]
            exact hgetD_m.comp ((measurable_snd.comp measurable_snd).prodMk hidxF_m)
          · simp only [refF_fn, htop, ↓reduceIte]; exact measurable_const
        have hcase2_m : Measurable (fun p => if localHasFull (V i) (W i) (p.1 i) then
            some (p.2.1 ++ [(i, .full, true, shiftRay (fullR_fn p) (-(refF_fn p)))], some (refF_fn p)) else none) :=
          Measurable.ite hfull_m
            (measurable_option_some.comp ((happend_m.comp ((measurable_fst.comp measurable_snd).prodMk
              (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
                (hshiftRay_m.comp (hfullR_m.prodMk hrefF_m.neg))))))).prodMk (measurable_option_some.comp hrefF_m)))
            measurable_const
        have hseed_branch_m : Measurable (fun p : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) =>
            some (p.2.1 ++ [(i, .seed, true, default)], p.2.2)) :=
          measurable_option_some.comp ((happend_m.comp ((measurable_fst.comp measurable_snd).prodMk measurable_const)).prodMk
            (measurable_snd.comp measurable_snd))
        exact Measurable.ite (hseed_m (measurableSet_singleton true)) hseed_branch_m
          (Measurable.ite hex_m hcase1_m hcase2_m)
    have hfull_eq : Function.uncurry (stepOne j) = fun p => branch_i (decNext j p.2.1).1 p := rfl
    rw [hfull_eq]
    have hsw : Measurable (fun q : Fin n × ((Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ)) => branch_i q.1 q.2) :=
      measurable_from_prod_countable_right fun i => hbranch_m i
    exact hsw.comp (hlab_m.prodMk measurable_id)
  -- Iterate `stepOne` for `k = 0, 1, ..., l`.
  let replayLoop : ∀ k : ℕ, k ≤ l → (Fin n → ℕ → PlaneRay) → Option (Reports n × Option ℤ) :=
    Nat.rec (fun _ _ => some ([], none)) fun k ih hkl e =>
      match ih (Nat.le_of_succ_le hkl) e with
      | none => none
      | some st => stepOne ⟨k, hkl⟩ e st
  have hloop_m : ∀ (k : ℕ) (hkl : k ≤ l), Measurable (replayLoop k hkl) := by
    intro k
    induction k with
    | zero => intro _; exact measurable_const
    | succ k ih =>
      intro hkl
      have hbind_m : Measurable (fun p : (Fin n → ℕ → PlaneRay) × Option (Reports n × Option ℤ) =>
          match p.2 with | none => none | some st => stepOne ⟨k, hkl⟩ p.1 st) := by
        intro s hs
        have heq : (fun p : (Fin n → ℕ → PlaneRay) × Option (Reports n × Option ℤ) =>
            match p.2 with | none => none | some st => stepOne ⟨k, hkl⟩ p.1 st) ⁻¹' s =
            (if (none : Option (Reports n × Option ℤ)) ∈ s then (univ : Set (Fin n → ℕ → PlaneRay)) ×ˢ {none} else ∅) ∪
            (fun q : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) => (q.1, some q.2)) ''
              (Function.uncurry (stepOne ⟨k, hkl⟩) ⁻¹' s) := by
          ext ⟨e, o⟩
          cases o with
          | none => simp
          | some st => simp
        rw [heq]
        refine MeasurableSet.union (by split_ifs; exact MeasurableSet.univ.prod measurableSet_option_none; exact MeasurableSet.empty) ?_
        -- `(e, st) ↦ (e, some st)` is a measurable embedding onto `univ ×ˢ range some`.
        have hpre : (fun q : (Fin n → ℕ → PlaneRay) × (Reports n × Option ℤ) => (q.1, some q.2)) ''
            (Function.uncurry (stepOne ⟨k, hkl⟩) ⁻¹' s) =
            (univ ×ˢ (Set.range Option.some)) ∩
              (fun p : (Fin n → ℕ → PlaneRay) × Option (Reports n × Option ℤ) =>
                (p.1, p.2.getD ([], none))) ⁻¹' (Function.uncurry (stepOne ⟨k, hkl⟩) ⁻¹' s) := by
          ext ⟨e, o⟩
          cases o with
          | none => simp
          | some st => simp
        rw [hpre]
        have hr : MeasurableSet (Set.range (Option.some : Reports n × Option ℤ → Option (Reports n × Option ℤ))) := by
          rw [← Set.image_univ]; exact measurableSet_option_some_image MeasurableSet.univ
        have hg : Measurable (fun p : (Fin n → ℕ → PlaneRay) × Option (Reports n × Option ℤ) =>
            (p.1, p.2.getD ([], none))) :=
          measurable_fst.prodMk ((measurable_option_getD ([], none)).comp measurable_snd)
        exact (MeasurableSet.univ.prod hr).inter (hg (hstepOne_m ⟨k, hkl⟩ hs))
      exact hbind_m.comp (measurable_id.prodMk (ih (Nat.le_of_succ_le hkl)))
  -- Final replay function: run `replayLoop l le_rfl`, then verify wall containment `points U \ points (outsideFromReports U z rep) ⊆ points O`.
  let wallOK (rep : Reports n) : Prop :=
    points U \ points (outsideFromReports U z rep) ⊆ points O
  have hwallOK_m : MeasurableSet {rep : Reports n | wallOK rep} :=
    (measurableSet_wall_subset U O).preimage (measurable_outsideFromReports U z)
  let replay (e : Fin n → ℕ → PlaneRay) : Option (Reports n) :=
    match replayLoop l le_rfl e with
    | none => none
    | some st => if wallOK st.1 then some st.1 else none
  have hreplay_m : Measurable replay := by
    let post (o : Option (Reports n × Option ℤ)) : Option (Reports n) :=
      match o with
      | none => none
      | some st => if wallOK st.1 then some st.1 else none
    have hpost_m : Measurable post := by
      intro s hs
      have heq : post ⁻¹' s =
          (if (none : Option (Reports n)) ∈ s then ({none} ∪ Option.some '' {st : Reports n × Option ℤ | ¬ wallOK st.1}) else ∅) ∪
          Option.some '' ({st : Reports n × Option ℤ | wallOK st.1} ∩ (fun st => some st.1) ⁻¹' s) := by
        ext o
        cases o with
        | none => simp [post]
        | some st => by_cases hw : wallOK st.1 <;> simp [post, hw]
      rw [heq]
      refine MeasurableSet.union ?_ (measurableSet_option_some_image ((hwallOK_m.preimage measurable_fst).inter
        ((measurable_option_some.comp measurable_fst) hs)))
      split_ifs
      · exact measurableSet_option_none.union (measurableSet_option_some_image (hwallOK_m.preimage measurable_fst).compl)
      · exact MeasurableSet.empty
    exact hpost_m.comp (hloop_m l le_rfl)
  refine ⟨replay, hreplay_m, ?_⟩
  -- Step 3: Prove a.s. exactness `replay (E x) = if points U \ points (A x) ⊆ points O then some (Z_all x) else none`.
  have hval_all : ∀ᵐ x ∂P, ∀ j : Fin l, (s x j).atCut.valid (around U (z (s x j).label)) (γ x (s x j).label) :=
    ae_all_iff.2 fun j => (ha.2 j).1
  have hnext_all : ∀ᵐ x ∂P, ∀ j : Fin l,
      decNext j (Request.report U z (γ x) ((List.ofFn (s x)).take j.1) .all) =
        ((s x j).label, decide ((s x j).atCut = .seed)) := ae_all_iff.2 hdecNext_ae
  have hbyTime_all : ∀ᵐ x ∂P, ∀ (j : Fin l) (q : ℚ),
      (Request.report U z (γ x) ((List.ofFn (s x)).take j.1 ++ [⟨(s x j).label, .cut (q : ℝ), true⟩]) .all ∈ decByTime j q) ↔
        (s x j).atCut.byTime (around U (z (s x j).label)) (γ x (s x j).label) (q : ℝ) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun q => hdecByTime_ae j q
  have houtside_ae : ∀ᵐ x ∂P,
      outsideFromReports U z (Schedule.record U z (γ x) (s x) .all) = Schedule.outside U z (γ x) (s x) := by
    filter_upwards [hcont, hcons, hval_all] with x h1 h2 h3
    exact outsideFromReports_eq_schedule_outside U z .all h1 h2 h3
  filter_upwards [hcont, hcons, hval_all, hnext_all, hbyTime_all, houtside_ae] with x hcx hconsx hvalx hnextx hbyx houtx
  -- Helper: report invariance under uniform shift `K x`: `Request.report U z (γ' x) rlist .all = Request.report U z (γ x) rlist .all`.
  have hrep_shift : ∀ rlist : RequestList n,
      Request.report U z (γ' x) rlist .all = Request.report U z (γ x) rlist .all := fun rlist => by
    by_cases htop : U = ⊤
    · subst htop; exact report_plane_addIndex_inv z (γ x) rlist .all (K x)
    · have hK0 : K x = 0 := hK_prop htop x
      have hγ'eq : γ' x = γ x := funext fun i => funext fun m => by
        change (γ x i m).addIndex (K x) = γ x i m
        rw [hK0]; cases γ x i m; simp [PlaneRay.addIndex]
      rw [hγ'eq]
  have hγ'c : ∀ i m, γ' x i m ∈ N20_0.planeCont := fun i m => liftRay_cont (hcx i m).1 (K x)
  have hγ'0 : ∀ i m, Tendsto (γ' x i m).η atBot (𝓝 0) := fun i m => (hcx i m).2
  have hcons' : ∀ i, Ray.consistent (V i) (γ' x i) := fun i => consistent_addIndex (hconsx i) (K x)
  have hηx : ∀ i m, Continuous (γ x i m).η := fun i m => (hcx i m).1.1.2
  have h0x : ∀ i m, Tendsto (γ x i m).η atBot (𝓝 0) := fun i m => (hcx i m).2
  -- What the local exits `E x i` read when `z i ∈ points O`.
  have hE_props : ∀ (i : Fin n) (_ : z i ∈ points O),
      (∀ t : ℝ, inO i (E x) t →
        Ray.live (around U (z i)) (γ x i) t ∧
        localCutRay (V i) (W i) (E x i) t = RayCut.sample (γ' x i) (.cut t)) ∧
      (localHasFull (V i) (W i) (E x i) →
        (∀ m : ℕ, ∃ k : ℕ, (γ' x i m).exitTime (V i m) < localExitT (W i) (E x i) k) ∧
        localFullRay (V i) (W i) (E x i) = γ' x i) ∧
      (∀ t : ℝ, Ray.live (around U (z i)) (γ x i) t →
        RayCut.pointsSeen U (z i) (γ x i) (.cut t) ⊆ points O → inO i (E x) t) ∧
      (RayCut.pointsSeen U (z i) (γ x i) .full ⊆ points O →
        localHasFull (V i) (W i) (E x i)) := by
    intro i hzi
    have hsubO : points (aroundComp O (z i)) ⊆ points (around U (z i)) :=
      fun w hw => around_subset hOU (z i) (aroundComp_le O (z i) hw)
    have hloc : ∀ k, ∃ m, insideCompactly (W i k) (V i m) ∧ E x i k = (γ' x i m).exitRay (W i k) := by
      intro k
      refine ⟨sInf {m : ℕ | insideCompactly (W i k) (V i m)},
        Nat.sInf_mem (s := {m : ℕ | insideCompactly (W i k) (V i m)})
          (exists_inside_of_exhausts (hExhU i) (hExhO i hzi) hsubO k), ?_⟩
      exact if_pos hzi
    have D : LocalExitData (around U (z i)) (aroundComp O (z i)) (V i) (W i) (γ' x i) (E x i) :=
      ⟨hExhU i, hExhO i hzi, hsubO, hcons' i, hγ'c i, hγ'0 i, hloc⟩
    have hcomp : points (aroundComp O (z i)) = connectedComponentIn (points (around O (z i))) 0 := rfl
    refine ⟨fun t ht => D.cut_eq ht, fun hfull => D.full_eq hfull, fun t hlive hsub => ?_, fun hsub => ?_⟩
    · obtain ⟨m, hm⟩ := hlive
      refine D.exists_lt hcomp (m := m) hm fun w hw => mem_around_of_add (hsub ?_)
      rw [pointsSeen_cut_eq (hηx i) (h0x i) (hconsx i) hm]
      exact ⟨w, hw, rfl⟩
    · refine D.hasFull hcomp fun m w hw => mem_around_of_add (hsub ?_)
      rw [pointsSeen_full_eq (hηx i) (h0x i)]
      exact mem_iUnion.2 ⟨m, w, hw, rfl⟩
  -- Step 4: Induction on `k ≤ l` for `replayLoop k hkl (E x)`.
  -- Define the reference-origin option for a prefix `p`: `none` if all `.seed`, `some (Request.origin U z (γ' x) p)` otherwise.
  let refOfPref (k : ℕ) : Option ℤ :=
    let p := (List.ofFn (s x)).take k
    if p.any (fun r => r.atCut != .seed) then some (Request.origin U z (γ' x) p) else none
  let repOfPref (k : ℕ) : Reports n :=
    Request.report U z (γ' x) ((List.ofFn (s x)).take k) .all
  -- Induction invariant:
  -- (a) Whenever `replayLoop k hkl (E x) = some st`, we MUST have `st = (repOfPref k, refOfPref k)`.
  -- (b) Whenever `points U \ points (Schedule.outside U z (γ x) (s x)) ⊆ points O`, `replayLoop k hkl (E x) = some (repOfPref k, refOfPref k)`.
  have hloop_inv : ∀ (k : ℕ) (hkl : k ≤ l),
      (∀ st, replayLoop k hkl (E x) = some st → st = (repOfPref k, refOfPref k)) ∧
      (points U \ points (Schedule.outside U z (γ x) (s x)) ⊆ points O →
        replayLoop k hkl (E x) = some (repOfPref k, refOfPref k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun st hst => ?_, fun _ => ?_⟩
      · cases hst; simp [repOfPref, refOfPref, Request.report]
      · simp [replayLoop, repOfPref, refOfPref, Request.report]
    | succ k ih =>
      intro hkl
      have hk : k ≤ l := Nat.le_of_succ_le hkl
      obtain ⟨ih_sound, ih_comp⟩ := ih hk
      let jf : Fin l := ⟨k, hkl⟩
      let p_k : RequestList n := (List.ofFn (s x)).take k
      have htake_succ : (List.ofFn (s x)).take (k + 1) = p_k ++ [s x jf] := by
        have hlen : k < (List.ofFn (s x)).length := by simpa using hkl
        rw [List.take_succ_eq_append_getElem hlen]; simp [p_k, jf]
      have hnext_k : decNext jf (repOfPref k) = ((s x jf).label, decide ((s x jf).atCut = .seed)) := by
        dsimp only [repOfPref]; rw [hrep_shift]; exact hnextx jf
      set i := (s x jf).label
      have hv : (s x jf).atCut.valid (around U (z i)) (γ x i) := hvalx jf
      have hseen_O : points U \ points (Schedule.outside U z (γ x) (s x)) ⊆ points O →
          RayCut.pointsSeen U (z i) (γ x i) (s x jf).atCut ⊆ points O := by
        intro hwall w hw
        have hwU : w ∈ points U :=
          pointsSeen_subset (hExhU i) (hηx i) (h0x i) (hconsx i) _ hv hw
        refine hwall ⟨hwU, fun hA => ?_⟩
        have hA' : w ∈ interior (points U \ Schedule.union U z (γ x) (s x)) := hA
        exact (interior_subset hA').2 ⟨hwU, subset_closure (mem_iUnion.2 ⟨jf, hw⟩)⟩
      -- Helper: appending one request `r` to `p_k` updates `Request.report` and `refOfPref` identically.
      have hstep_report : ∀ (c : RayCut),
          let r_new : Request n := ⟨i, c, true⟩
          let r_idx : ℤ := c.index (around U (z i)) (γ' x i)
          let ref_new : ℤ := if U = ⊤ then (refOfPref k).getD r_idx else 0
          let entry_new : Fin n × RayCut × Bool × Ray :=
            (i, c, true, if c = .seed then default else Ray.addIndex (c.sample (γ' x i)) (-ref_new))
          Request.report U z (γ' x) (p_k ++ [r_new]) .all = repOfPref k ++ [entry_new] ∧
          (c ≠ .seed → refOfPref k = none → Request.origin U z (γ' x) (p_k ++ [r_new]) = ref_new) ∧
          (refOfPref k ≠ none → Request.origin U z (γ' x) (p_k ++ [r_new]) = ref_new) := by
        intro c
        dsimp only
        have hall_seed_iff : p_k.any (fun r => r.atCut != .seed) = false ↔ ∀ r ∈ p_k, r.atCut = .seed := by
          simp [List.any_eq_false]
        by_cases hany : p_k.any (fun r => r.atCut != .seed) = true
        · have href_k : refOfPref k = some (Request.origin U z (γ' x) p_k) := if_pos hany
          have horig_same : Request.origin U z (γ' x) (p_k ++ [⟨i, c, true⟩]) = Request.origin U z (γ' x) p_k := by
            unfold Request.origin
            by_cases htop : U = ⊤
            · simp only [htop, ↓reduceIte]
              obtain ⟨r₀, hr₀_mem, hr₀_ne⟩ := List.any_eq_true.1 hany
              have hfind : ∃ r₁, p_k.find? (fun r => r.atCut != .seed) = some r₁ := by
                cases hf : p_k.find? (fun r => r.atCut != .seed) with
                | some r₁ => exact ⟨r₁, rfl⟩
                | none => exact absurd hr₀_ne (List.find?_eq_none.1 hf r₀ hr₀_mem)
              obtain ⟨r₁, hr₁⟩ := hfind
              rw [List.find?_append, hr₁]; rfl
            · simp [htop]
          have href_eq : (if U = ⊤ then (refOfPref k).getD (c.index (around U (z i)) (γ' x i)) else 0) =
              Request.origin U z (γ' x) p_k := by
            rw [href_k]; by_cases htop : U = ⊤
            · simp [htop]
            · simp [htop, Request.origin]
          refine ⟨?_, fun _ hnone => absurd href_k (by simp [hnone]), fun _ => horig_same.trans href_eq.symm⟩
          unfold repOfPref Request.report
          rw [List.map_append, horig_same, href_eq]
          simp [Request.shows, p_k]
        · have hany_f : p_k.any (fun r => r.atCut != .seed) = false := Bool.eq_false_iff.2 hany
          have hall_s : ∀ r ∈ p_k, r.atCut = .seed := hall_seed_iff.1 hany_f
          have href_k : refOfPref k = none := if_neg hany
          have horig_new : Request.origin U z (γ' x) (p_k ++ [⟨i, c, true⟩]) =
              if U = ⊤ then (if c = .seed then 0 else c.index (around U (z i)) (γ' x i)) else 0 := by
            unfold Request.origin
            by_cases htop : U = ⊤
            · simp only [htop, ↓reduceIte]
              have hnone : p_k.find? (fun r => r.atCut != .seed) = none :=
                List.find?_eq_none.2 fun r hr => by simp [hall_s r hr]
              rw [List.find?_append, hnone]
              by_cases hc : c = .seed <;> simp [hc, Request.index]
            · simp [htop]
          refine ⟨?_, fun hne _ => ?_, fun hne => absurd href_k hne⟩
          · unfold repOfPref Request.report
            rw [List.map_append, horig_new]
            congr 1
            · refine List.map_congr_left fun r hr => ?_
              simp [hall_s r hr, Request.shows]
            · simp only [List.map_cons, List.map_nil, Request.shows, ↓reduceIte, href_k, Option.getD_none]
              by_cases hc : c = .seed
              · simp [hc]
              · simp [hc]
          · rw [horig_new, href_k, Option.getD_none, if_neg hne]
      have horig_sh : Request.origin U z (γ' x) (p_k ++ [s x jf]) =
          Request.origin U z (γ' x) (p_k ++ [⟨i, (s x jf).atCut, true⟩]) :=
        origin_append_congr U z (γ' x) p_k rfl rfl
      have href_seed : (s x jf).atCut = .seed → refOfPref (k + 1) = refOfPref k := by
        intro hcs
        change (if ((List.ofFn (s x)).take (k + 1)).any (fun r => r.atCut != .seed) then
            some (Request.origin U z (γ' x) ((List.ofFn (s x)).take (k + 1))) else none) =
          (if p_k.any (fun r => r.atCut != .seed) then some (Request.origin U z (γ' x) p_k) else none)
        have h1 : [s x jf].any (fun r => r.atCut != .seed) = false := by simp [hcs]
        rw [htake_succ, List.any_append, h1, Bool.or_false]
        by_cases hany : p_k.any (fun r => r.atCut != .seed) = true
        · rw [if_pos hany, if_pos hany, origin_append_of_any U z (γ' x) _ hany]
        · rw [if_neg hany, if_neg hany]
      have href_ne : ∀ c : RayCut, c ≠ .seed → (s x jf).atCut = c → refOfPref (k + 1) =
          some (if U = ⊤ then (refOfPref k).getD (c.index (around U (z i)) (γ' x i)) else 0) := by
        intro c hc hcs
        have hne : ((s x jf).atCut != .seed) = true := by
          rw [hcs]
          exact bne_iff_ne.2 hc
        have hany1 : (p_k ++ [s x jf]).any (fun r => r.atCut != .seed) = true :=
          List.any_eq_true.2 ⟨s x jf, List.mem_append_right _ (List.mem_singleton_self _), hne⟩
        change (if ((List.ofFn (s x)).take (k + 1)).any (fun r => r.atCut != .seed) then
          some (Request.origin U z (γ' x) ((List.ofFn (s x)).take (k + 1))) else none) = _
        rw [htake_succ, if_pos hany1, horig_sh, hcs]
        congr 1
        by_cases hnone : refOfPref k = none
        · exact (hstep_report c).2.1 hc hnone
        · exact (hstep_report c).2.2 hnone
      -- Now evaluate `stepOne jf (E x) (repOfPref k, refOfPref k)`.
      have hstep_eval :
          (∀ st, stepOne jf (E x) (repOfPref k, refOfPref k) = some st → st = (repOfPref (k + 1), refOfPref (k + 1))) ∧
          (points U \ points (Schedule.outside U z (γ x) (s x)) ⊆ points O →
            stepOne jf (E x) (repOfPref k, refOfPref k) = some (repOfPref (k + 1), refOfPref (k + 1))) := by
        have hstep_rep_eq : repOfPref (k + 1) = Request.report U z (γ' x) (p_k ++ [⟨i, (s x jf).atCut, true⟩]) .all := by
          dsimp only [repOfPref]; rw [htake_succ]
          unfold Request.report
          rw [List.map_append, List.map_append]
          rw [horig_sh]; congr 1
        by_cases hzi : z i ∈ points O
        · obtain ⟨hE_cut, hE_full, hE_inO_of_cut, hE_full_of_seen⟩ := hE_props i hzi
          -- Helper: `rayIndexAt i (RayCut.sample (γ' x i) (.cut t)) t = RayCut.index (around U (z i)) (γ' x i) (.cut t)`.
          have hidx_cut_eq : ∀ t : ℝ,
              rayIndexAt i (RayCut.sample (γ' x i) (.cut t)) t =
                RayCut.index (around U (z i)) (γ' x i) (.cut t) := fun t => by
            have hc0 : (γ' x i 0).absolute t ∈ N20_0.planeCont := absolute_mem_planeCont (hγ'c i 0) t
            change turnIndex ((planeContinuous ((γ' x i 0).absolute t)).U t) =
              (γ' x i 0).index (min t ((γ' x i 0).exitTime (V i 0)))
            rw [planeContinuous_eq_of_cont hc0, turnIndex_eq]
            have h1 := congrArg (fun r : PlaneRay => r.U t) (hcons' i 0).1.2.2
            change (γ' x i 0).U (min ((γ' x i 0).exitTime (V i 0)) t) = (γ' x i 0).U t at h1
            change turnIndex ((γ' x i 0).U (min t t)) = _
            rw [min_self, min_comm t, h1]
          -- Same for `rayIndexFull`: `((γ' x i 0).U ((γ' x i 0).exitTime (V i 0)))` IS `RayCut.index ... .full`.
          have hidx_full_eq : rayIndexFull i (γ' x i) = RayCut.index (around U (z i)) (γ' x i) .full := by
            change turnIndex ((planeContinuous (γ' x i 0)).U
                ((planeContinuous (γ' x i 0)).exitTime (V i 0))) =
              (γ' x i 0).index ((γ' x i 0).exitTime (V i 0))
            rw [planeContinuous_eq_of_cont (hγ'c i 0), turnIndex_eq]
          have hshift_cut_eq : ∀ (t : ℝ) (j_s : ℤ),
              shiftRay (RayCut.sample (γ' x i) (.cut t)) j_s = Ray.addIndex (RayCut.sample (γ' x i) (.cut t)) j_s := fun t j_s => by
            funext m
            change (planeContinuous ((γ' x i m).absolute t)).addIndex j_s = ((γ' x i m).absolute t).addIndex j_s
            rw [planeContinuous_eq_of_cont (absolute_mem_planeCont (hγ'c i m) t)]
          have hshift_full_eq : ∀ (j_s : ℤ),
              shiftRay (γ' x i) j_s = Ray.addIndex (γ' x i) j_s := fun j_s => by
            funext m
            change (planeContinuous (γ' x i m)).addIndex j_s = (γ' x i m).addIndex j_s
            rw [planeContinuous_eq_of_cont (hγ'c i m)]
          -- Now split on `(s x jf).atCut`.
          cases hcut : (s x jf).atCut with
          | seed =>
            have hstep_s : stepOne jf (E x) (repOfPref k, refOfPref k) =
                some (repOfPref (k + 1), refOfPref (k + 1)) := by
              dsimp only [stepOne]
              rw [hnext_k, if_neg (not_not.2 hzi), hcut]
              simp only [↓reduceIte, decide_true]
              congr 1; apply Prod.ext
              · rw [hstep_rep_eq, hcut]; exact (hstep_report .seed).1.symm
              · exact (href_seed hcut).symm
            exact ⟨fun st hst => by rw [hstep_s] at hst; exact (Option.some.inj hst).symm, fun _ => hstep_s⟩
          | cut s₀ =>
            -- For any `q : ℚ`, `inO i (E x) q → nowC q = Request.report ... (p_k ++ [⟨i, .cut q, true⟩]) .all`,
            -- so `P_rat q ↔ (inO i (E x) q ∧ s₀ ≤ q)`.
            have hPrat_iff : ∀ q : ℚ,
                (inO i (E x) (q : ℝ) ∧
                  (repOfPref k ++ [(i, .cut (q : ℝ), true,
                    shiftRay (localCutRay (V i) (W i) (E x i) (q : ℝ))
                      (-(if U = ⊤ then (refOfPref k).getD (rayIndexAt i (localCutRay (V i) (W i) (E x i) (q : ℝ)) (q : ℝ)) else 0)))]) ∈ decByTime jf q) ↔
                (inO i (E x) (q : ℝ) ∧ s₀ ≤ (q : ℝ)) := fun q => by
              refine and_congr_right fun hqO => ?_
              rw [(hE_cut (q : ℝ) hqO).2, hidx_cut_eq (q : ℝ), hshift_cut_eq (q : ℝ)]
              have h1 := (hstep_report (.cut (q : ℝ))).1
              simp only [reduceCtorEq, ↓reduceIte] at h1
              rw [← h1, hrep_shift, hbyx jf q]
              simp [hcut, RayCut.byTime]
            -- Notice: if `∃ q : ℚ, inO i (E x) q ∧ s₀ ≤ q`, then `inO i (E x) s₀` AND `s_rec = s₀`.
            -- And if `¬ ∃ q : ℚ, inO i (E x) q ∧ s₀ ≤ q`, then `¬ localHasFull (V i) (W i) (E x i)`.
            have hno_full_if_no_q : (¬ ∃ q : ℚ, inO i (E x) (q : ℝ) ∧ s₀ ≤ (q : ℝ)) →
                ¬ localHasFull (V i) (W i) (E x i) := fun hno hfull => by
              have hval_s0 : Ray.live (around U (z i)) (γ x i) s₀ := by
                have := hvalx jf; rwa [hcut] at this
              obtain ⟨m, hm⟩ := hval_s0
              obtain ⟨k_e, hk_e⟩ := (hE_full hfull).1 m
              have hlt : s₀ < localExitT (W i) (E x i) k_e := hm.trans_lt hk_e
              obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
              exact hno ⟨q, ⟨k_e, hq2⟩, hq1.le⟩
            have hstep_if_inO : inO i (E x) s₀ →
                stepOne jf (E x) (repOfPref k, refOfPref k) = some (repOfPref (k + 1), refOfPref (k + 1)) := fun hs0O => by
              obtain ⟨k_e, hk_e⟩ := hs0O
              obtain ⟨q₀, hq₀1, hq₀2⟩ := exists_rat_btwn hk_e
              have hex_q : ∃ q : ℚ, inO i (E x) (q : ℝ) ∧ s₀ ≤ (q : ℝ) := ⟨q₀, ⟨k_e, hq₀2⟩, hq₀1.le⟩
              have hs_inf_eq : (⨅ q : ℚ, if inO i (E x) (q : ℝ) ∧ s₀ ≤ (q : ℝ) then ((q : ℝ) : EReal) else ⊤).toReal = s₀ := by
                have hinf_eq : (⨅ q : ℚ, if inO i (E x) (q : ℝ) ∧ s₀ ≤ (q : ℝ) then ((q : ℝ) : EReal) else ⊤) = (s₀ : EReal) := by
                  refine le_antisymm ?_ (le_iInf fun q => by
                    split_ifs with hq
                    · exact EReal.coe_le_coe_iff.2 hq.2
                    · exact le_top)
                  refine EReal.le_of_forall_lt_iff_le.1 fun r hr => ?_
                  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (EReal.coe_lt_coe_iff.1 hr) hk_e)
                  have hq_ok : inO i (E x) (q : ℝ) ∧ s₀ ≤ (q : ℝ) := ⟨⟨k_e, (lt_min_iff.1 hq2).2⟩, hq1.le⟩
                  calc (⨅ q' : ℚ, if inO i (E x) (q' : ℝ) ∧ s₀ ≤ (q' : ℝ) then ((q' : ℝ) : EReal) else ⊤)
                      ≤ if inO i (E x) (q : ℝ) ∧ s₀ ≤ (q : ℝ) then ((q : ℝ) : EReal) else ⊤ := iInf_le _ q
                    _ = ((q : ℝ) : EReal) := if_pos hq_ok
                    _ ≤ ((r : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (lt_min_iff.1 hq2).1.le
                rw [hinf_eq, EReal.toReal_coe]
              dsimp only [stepOne]
              rw [hnext_k, if_neg (not_not.2 hzi), hcut]
              simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
              simp_rw [hPrat_iff]
              rw [if_pos hex_q, hs_inf_eq, if_pos ⟨k_e, hk_e⟩,
                (hE_cut s₀ ⟨k_e, hk_e⟩).2, hidx_cut_eq s₀, hshift_cut_eq s₀]
              congr 1; apply Prod.ext
              · rw [hstep_rep_eq, hcut]
                have h1 := (hstep_report (.cut s₀)).1
                simp only [reduceCtorEq, ↓reduceIte] at h1
                exact h1.symm
              · exact (href_ne _ (by simp) hcut).symm
            refine ⟨fun st hst => ?_, fun hwall => ?_⟩
            · by_cases hs0O : inO i (E x) s₀
              · rw [hstep_if_inO hs0O] at hst; exact (Option.some.inj hst).symm
              · exfalso
                have hno_q : ¬ ∃ q : ℚ, inO i (E x) (q : ℝ) ∧ s₀ ≤ (q : ℝ) := by
                  rintro ⟨q, ⟨k_e, hqk⟩, hs0q⟩
                  exact hs0O ⟨k_e, hs0q.trans_lt hqk⟩
                dsimp only [stepOne] at hst
                rw [hnext_k, if_neg (not_not.2 hzi), hcut] at hst
                simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte] at hst
                simp_rw [hPrat_iff] at hst
                rw [if_neg hno_q, if_neg (hno_full_if_no_q hno_q)] at hst
                exact absurd hst (Option.some_ne_none st).symm
            · have hlive : Ray.live (around U (z i)) (γ x i) s₀ := by have := hv; rwa [hcut] at this
              have hsee := hseen_O hwall
              rw [hcut] at hsee
              exact hstep_if_inO (hE_inO_of_cut s₀ hlive hsee)
          | full =>
            -- For `.full`, for EVERY `q : ℚ` with `inO i (E x) q`, `Ray.live ... q` holds, so `byTime ... q` is FALSE.
            have hno_q : ¬ ∃ q : ℚ, inO i (E x) (q : ℝ) ∧
                (repOfPref k ++ [(i, .cut (q : ℝ), true,
                  shiftRay (localCutRay (V i) (W i) (E x i) (q : ℝ))
                    (-(if U = ⊤ then (refOfPref k).getD (rayIndexAt i (localCutRay (V i) (W i) (E x i) (q : ℝ)) (q : ℝ)) else 0)))]) ∈ decByTime jf q := by
              rintro ⟨q, hqO, hqdec⟩
              rw [(hE_cut (q : ℝ) hqO).2, hidx_cut_eq (q : ℝ), hshift_cut_eq (q : ℝ)] at hqdec
              have h1 := (hstep_report (.cut (q : ℝ))).1
              simp only [reduceCtorEq, ↓reduceIte] at h1
              rw [← h1, hrep_shift, hbyx jf q] at hqdec
              simp only [hcut, RayCut.byTime] at hqdec
              exact hqdec (hE_cut (q : ℝ) hqO).1
            have hstep_if_full : localHasFull (V i) (W i) (E x i) →
                stepOne jf (E x) (repOfPref k, refOfPref k) = some (repOfPref (k + 1), refOfPref (k + 1)) := fun hfull => by
              dsimp only [stepOne]
              rw [hnext_k, if_neg (not_not.2 hzi), hcut]
              simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [if_neg hno_q, if_pos hfull, (hE_full hfull).2, hidx_full_eq, hshift_full_eq]
              congr 1; apply Prod.ext
              · rw [hstep_rep_eq, hcut]
                have h1 := (hstep_report .full).1
                simp only [reduceCtorEq, ↓reduceIte] at h1
                exact h1.symm
              · exact (href_ne _ (by simp) hcut).symm
            refine ⟨fun st hst => ?_, fun hwall => ?_⟩
            · by_cases hfull : localHasFull (V i) (W i) (E x i)
              · rw [hstep_if_full hfull] at hst; exact (Option.some.inj hst).symm
              · exfalso
                dsimp only [stepOne] at hst
                rw [hnext_k, if_neg (not_not.2 hzi), hcut] at hst
                simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte] at hst
                rw [if_neg hno_q, if_neg hfull] at hst
                exact absurd hst (Option.some_ne_none st).symm
            · have hsee := hseen_O hwall
              rw [hcut] at hsee
              exact hstep_if_full (hE_full_of_seen hsee)
        · -- `z i ∉ points O`: `stepOne` returns `none`, and `b.wall (A x) ⊄ points O`!
          refine ⟨fun st hst => ?_, fun hwall => ?_⟩
          · dsimp only [stepOne] at hst; rw [hnext_k, if_pos hzi] at hst; exact absurd hst (Option.some_ne_none st).symm
          · exact absurd (hseen_O hwall (seed_mem_pointsSeen (hηx i) (h0x i) (hconsx i) _ hv)) hzi
      have hsucc : replayLoop (k + 1) hkl (E x) =
          (match replayLoop k hk (E x) with
            | none => none
            | some st => stepOne jf (E x) st) := rfl
      refine ⟨fun st hst => ?_, fun hwall => ?_⟩
      · cases hprev : replayLoop k hk (E x) with
        | none =>
          rw [hsucc, hprev] at hst
          exact absurd hst (Option.some_ne_none st).symm
        | some st₀ =>
          rw [hsucc, hprev, ih_sound st₀ hprev] at hst
          exact hstep_eval.1 st hst
      · rw [hsucc, ih_comp hwall]
        exact hstep_eval.2 hwall
  -- Step 5: Conclude at `k = l`.
  have hrep_l : repOfPref l = Schedule.record U z (γ x) (s x) .all := by
    dsimp only [repOfPref]
    rw [show (List.ofFn (s x)).take l = List.ofFn (s x) from List.take_of_length_le (by simp)]
    exact hrep_shift _
  dsimp only [replay]
  by_cases hwall : points U \ points (Schedule.outside U z (γ x) (s x)) ⊆ points O
  · rw [if_pos hwall, (hloop_inv l le_rfl).2 hwall, hrep_l]
    have hok : wallOK (Schedule.record U z (γ x) (s x) .all) := by
      dsimp only [wallOK]; rwa [houtx]
    change (if wallOK (Schedule.record U z (γ x) (s x) .all) then
      some (Schedule.record U z (γ x) (s x) .all) else none) = _
    rw [if_pos hok]
  · rw [if_neg hwall]
    cases hres : replayLoop l le_rfl (E x) with
    | none => rfl
    | some st =>
      have hst := (hloop_inv l le_rfl).1 st hres
      rw [hst, hrep_l]
      have hnotok : ¬ wallOK (Schedule.record U z (γ x) (s x) .all) := by
        dsimp only [wallOK]; rwa [houtx]
      change (if wallOK (Schedule.record U z (γ x) (s x) .all) then
        some (Schedule.record U z (γ x) (s x) .all) else none) = _
      rw [if_neg hnotok]

end IGBlueprint.Lib.N25_1
