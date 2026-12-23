import IGBlueprint.Lib.N48_1FinCell

/-!
# Node 48.1: arbitrarily small cells at a limit of contacts

`small_cell`: if contacts of two proper lines accumulate at the point `P`, then every neighborhood of `P` contains a closed cell.
`offs`: a point between the lines which is on none of the two next walls is on no other sheet of the lines.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_8Geo
open InteractingSLE.WangWu (jordanIn jordanOut)

theorem jordanIn_ball {J : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hJ : J ⊆ closedBall c r) : jordanIn J ⊆ closedBall c r := by
  intro w hw
  by_contra hn
  have hrw : r < ‖w - c‖ := by simpa [dist_eq_norm] using hn
  have hw0 : 0 < ‖w - c‖ := hr.trans_lt hrw
  set S : Set ℂ := (fun t : ℝ => c + (t : ℂ) * (w - c)) '' Ici 1 with hS
  have hSc : IsPreconnected S := isPreconnected_Ici.image _ (by fun_prop)
  have hnorm : ∀ t : ℝ, 1 ≤ t → ‖(c + (t : ℂ) * (w - c)) - c‖ = t * ‖w - c‖ := fun t ht => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hSu : ¬ IsBounded S := by
    intro hb
    obtain ⟨C, hC⟩ := (hb.subset_closedBall c)
    have h1 := hC ⟨max 1 ((|C| + 1) / ‖w - c‖), mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [hnorm _ (le_max_left _ _)] at h1
    have h2 : (|C| + 1) / ‖w - c‖ ≤ max 1 ((|C| + 1) / ‖w - c‖) := le_max_right _ _
    rw [div_le_iff₀ hw0] at h2
    linarith [le_abs_self C]
  have hSJ : Disjoint S J := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hJt
    have h1 := hJ hJt
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [hnorm t ht] at h1
    have : (1 : ℝ) ≤ t := ht
    nlinarith
  have h1 := InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected hSc hSu hSJ
    (⟨1, mem_Ici.2 le_rfl, by simp⟩ : w ∈ S)
  exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hw h1

variable {f g : ℝ → ℂ}

theorem pk_open {O : Set ℂ} (hO : IsOpen O) : IsOpen (pk '' O) := by
  have hD : IsOpen Diam := isOpen_lt (by fun_prop) continuous_const
  have h1 : pk '' O = Diam ∩ unpk ⁻¹' O := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨pk_mem z, by rw [mem_preimage, unpk_pk]; exact hz⟩
    · rintro ⟨h1, h2⟩; exact ⟨unpk w, h2, pk_unpk h1⟩
  rw [h1]
  exact continuousOn_unpk.isOpen_inter_preimage hD hO

theorem con_il (s : ℝ) (h : f s ∈ range g) : il s ∈ Con f g := by
  obtain ⟨t, ht⟩ := h
  refine ⟨Ioo_subset_Icc_self (il_mem s), il t, Ioo_subset_Icc_self (il_mem t), ?_⟩
  rw [lineArc_mid (il_mem t), lineArc_mid (il_mem s), lt_il, lt_il, ht]

theorem con_lt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : x ∈ Con f g) : ∃ y ∈ Ioo (0 : ℝ) 1, lineArc f x = lineArc g y ∧
    g (lt y) = f (lt x) := by
  obtain ⟨-, y, hy, he⟩ := h
  have h1 := mem_Ioo_of_Diam hy (he ▸ lineArc_mem hx)
  refine ⟨y, h1, he.symm, pk_injective ?_⟩
  rw [← lineArc_mid h1, ← lineArc_mid hx, he]

theorem near_line (hg : ProperLine g) {t η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ t', dist (g t') (g t) < ρ → |t' - t| < η := by
  have h1 := (N29_9Fin.line_embedding hg).isInducing.nhds_eq_comap t
  have h2 : ball t η ∈ comap g (𝓝 (g t)) := h1 ▸ ball_mem_nhds t hη
  obtain ⟨V, hV, hs⟩ := h2
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨ρ, hρ, fun t' ht' => by have := hs (hb ht' : g t' ∈ V); rwa [mem_ball, Real.dist_eq] at this⟩

theorem near_time (hf : Continuous f) {s : ℝ} {O : Set ℂ} (hO : O ∈ 𝓝 (f s)) : ∃ δ > 0, ∀ s', |s' - s| < δ → f s' ∈ O := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt hO)
  exact ⟨δ, hδ, fun s' h => hb (by rwa [mem_ball, Real.dist_eq])⟩

theorem lt_between {x y u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc x y) :
    u ∈ Ioo (0 : ℝ) 1 ∧ lt u ∈ Icc (lt x) (lt y) := by
  have h : u ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩
  exact ⟨h, lt_strictMono.monotoneOn hx h hu.1, lt_strictMono.monotoneOn h hy hu.2⟩

/-- **Small cells.** -/
theorem small_cell (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s t : ℝ} (hst : g t = f s)
    (hacc : ∀ ε > 0, ∃ s₁ s₂, s - ε < s₁ ∧ s₁ < s₂ ∧ s₂ < s + ε ∧ f s₁ ∈ range g ∧ f s₂ ∈ range g)
    (hna : ∀ s₁ s₂, s₁ < s₂ → ∃ r ∈ Ioo s₁ s₂, f r ∉ range g) {O : Set ℂ} (hO : IsOpen O) (hP : f s ∈ O) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) ⊆ pk '' O := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((pk_open hO).mem_nhds ⟨_, hP, rfl⟩)
  have hB : ∀ u, u = f s → pk ⁻¹' closedBall (pk (f s)) r ∈ 𝓝 u := by
    rintro _ rfl
    exact continuous_pk.continuousAt (closedBall_mem_nhds _ hr)
  obtain ⟨δa, hδa, ha⟩ := near_time hf.cont (hB _ rfl)
  obtain ⟨δb, hδb, hb⟩ := near_time hg.cont (hB _ hst)
  obtain ⟨ρ, hρ, hρb⟩ := near_line hg (t := t) hδb
  obtain ⟨δc, hδc, hc⟩ := near_time hf.cont (ball_mem_nhds (f s) hρ)
  obtain ⟨s₁, s₂, h1, h12, h2, c1, c2⟩ := hacc (min δa δc) (lt_min hδa hδc)
  obtain ⟨m, hm, hmo⟩ := hna s₁ s₂ h12
  have hoff : il m ∉ Con f g := fun h => by
    obtain ⟨y, -, -, h3⟩ := con_lt (il_mem m) h
    rw [lt_il] at h3; exact hmo ⟨_, h3⟩
  obtain ⟨x₀, x₁, y₀, y₁, C, hx0, hx0', hx1', hx1⟩ := cell_at hf hg hfg (con_il s₁ c1) (con_il s₂ c2) (il_mono hm.1)
    (il_mono hm.2) hoff
  have near : ∀ {u}, u ∈ Icc (il s₁) (il s₂) → u ∈ Ioo (0 : ℝ) 1 ∧ |lt u - s| < min δa δc := fun {u} hu => by
    obtain ⟨h3, h4⟩ := lt_between (il_mem s₁) (il_mem s₂) hu
    rw [lt_il, lt_il] at h4
    exact ⟨h3, abs_lt.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩
  have hbt : ∀ {x y}, x ∈ Icc (il s₁) (il s₂) → y ∈ Icc (0 : ℝ) 1 → lineArc f x = lineArc g y → y ∈ Ioo (0 : ℝ) 1 ∧ |lt y - t| < δb := by
    intro x y hx hy he
    obtain ⟨h3, h4⟩ := near hx
    have h5 := mem_Ioo_of_Diam hy (he ▸ lineArc_mem h3)
    refine ⟨h5, hρb _ ?_⟩
    have h6 : g (lt y) = f (lt x) := pk_injective (by rw [← lineArc_mid h5, ← lineArc_mid h3, he])
    rw [h6, hst]
    exact hc _ (h4.trans_le (min_le_right _ _))
  have hx0I : x₀ ∈ Icc (il s₁) (il s₂) := ⟨hx0, (hx0'.trans (il_mono hm.2)).le⟩
  have hx1I : x₁ ∈ Icc (il s₁) (il s₂) := ⟨((il_mono hm.1).trans hx1').le, hx1⟩
  obtain ⟨hy0, hy0'⟩ := hbt hx0I C.t0I C.opening
  obtain ⟨hy1, hy1'⟩ := hbt hx1I C.t1I C.closing
  have hloop : loop f g x₀ x₁ y₀ y₁ ⊆ closedBall (pk (f s)) r := by
    rintro w (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · obtain ⟨h3, h4⟩ := near ⟨hx0I.1.trans hu.1, hu.2.trans hx1I.2⟩
      rw [lineArc_mid h3]
      exact ha _ (h4.trans_le (min_le_left _ _))
    · obtain ⟨h3, h4⟩ := lt_between hy0 hy1 hu
      rw [lineArc_mid h3]
      rw [abs_lt] at hy0' hy1'
      exact hb _ (abs_lt.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩)
  exact ⟨x₀, x₁, y₀, y₁, C, (closure_minimal (jordanIn_ball hr.le hloop) isClosed_closedBall).trans hrO⟩

/-- **The other sheets are off.** -/
theorem offs (hf : ProperLine f) (hg : ProperLine g) (h1 : Below f g) (h2 : Below g (deck 1 ∘ f)) {Q : ℂ}
    (hu : Q ∉ upSet (deck 1 ∘ f)) (hd : Q ∉ downSet (deck (-1) ∘ g)) (ha : Q ∉ range (deck 1 ∘ f))
    (hb : Q ∉ range (deck (-1) ∘ g)) {k : ℤ} (hk : k ≠ 0) : Q ∉ range (deck k ∘ f) ∧ Q ∉ range (deck k ∘ g) := by
  have hff : Below f (deck 1 ∘ f) := h1.trans h2
  have hgg : Below g (deck 1 ∘ g) := by
    have := N29_9Fin.below_shift hf hg h1 1
    exact h2.trans this
  have hfk : ∀ n : ℤ, Below (deck n ∘ f) (deck n ∘ g) := fun n => N29_9Fin.below_shift hf hg h1 n
  have hgk : ∀ n : ℤ, Below (deck n ∘ g) (deck (n + 1) ∘ f) := fun n => by
    have := N29_9Fin.below_shift hg (N29_2.properLine_deck hf 1) h2 n
    rwa [N29_9Fin.deck_comp, add_comm] at this
  have up : ∀ {h : ℝ → ℂ}, ProperLine h → Below (deck 1 ∘ f) h → Q ∉ range h := by
    rintro h hh hB ⟨t, rfl⟩
    exact ha (mem_range_of_notMem (N29_2.properLine_deck hf 1) hu (hB.up hh t))
  have dn : ∀ {h : ℝ → ℂ}, ProperLine h → Below h (deck (-1) ∘ g) → Q ∉ range h := by
    rintro h hh hB ⟨t, rfl⟩
    exact hb (mem_range_of_notMem (N29_2.properLine_deck hg (-1)) (hB.down hh t) hd)
  have pf := fun n => N29_2.properLine_deck hf n
  have pg := fun n => N29_2.properLine_deck hg n
  rcases lt_or_gt_of_ne hk with h | h
  · have h3 : Below (deck k ∘ g) (deck (-1) ∘ g) := below_deck hg hgg (by omega)
    exact ⟨dn (pf k) ((hfk k).trans h3), dn (pg k) h3⟩
  · have h3 : Below (deck 1 ∘ f) (deck k ∘ f) := below_deck hf hff (by omega)
    exact ⟨up (pf k) h3, up (pg k) (h3.trans (hfk k))⟩

end IGBlueprint.Lib.N48_1Fin
