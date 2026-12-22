import IGBlueprint.Lib.N54_1FinBank

/-!
# Node 54.1: the shore behind a first contact

`scene_shore`: in the scene of the first contact, the chart of the pocket of the future of the second line is a chart of the
outer side of this line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin
open QuantumZipper (Hbar)

variable {e : Side} {Γ Δ : ℝ≥0 → ℂ} {xb : ℝ} {W : ℂ → ℂ} {α : ℂ → ℝ} {s₀ t₀ : ℝ≥0} {w : Word} {a : Stage} {ρ : ℝ≥0 → ℝ≥0}

theorem scene_strand (hS : Scene e Γ Δ xb W α s₀ t₀ w a ρ) (z : ℂ) : z ∈ a.path.finiteTrace ↔ ∃ s, a.η s = z := by
  constructor
  · intro hz
    have h1 : pt z ∈ a.path.trace := hz
    rw [N9_2Path.trace_path hS.reg.gen] at h1
    obtain ⟨u, -, h2⟩ := h1
    unfold Stage.fromTime at h2
    split_ifs at h2 with h3
    · exact ⟨_, OnePoint.coe_injective h2⟩
    · rw [Stage.endPoint, ite_eq_left hS.life] at h2
      exact absurd h2 (OnePoint.infty_ne_coe _)
  · rintro ⟨s, rfl⟩
    exact N42_1Fin.mem_path hS.reg.gen s

theorem rim_right {u : ℝ} (hm : Γ s₀ = Δ t₀) (h0 : 0 ≤ u) (h1 : u ≤ t₀) : rim e Γ Δ s₀ t₀ xb u = Δ (t₀ - u).toNNReal := by
  rw [rim_pos hm h0, back_le h1]

/-- The bank of the pocket of the future of the second line is this line. -/
theorem scene_bank (hS : Scene e Γ Δ xb W α s₀ t₀ w a ρ) (hΔf : Tendsto (fun t => ‖Δ t‖) atTop atTop)
    (hP : PocketMap e (markCoord e a.path) (markArg e a.path) a.path.finiteTrace) :
    Banked (W ∘ markCoord e a.path) (rim e Δ Δ t₀ t₀ xb) ∧
      ∃ V : ℝ ≃o ℝ, V 0 = 0 ∧ ∀ u : ℝ, W (markCoord e a.path ((e.sign * u : ℝ) : ℂ)) = rim e Δ Δ t₀ t₀ xb (V u) := by
  obtain ⟨V, hV0, hV⟩ := hS.wedge.clock
  have hVp : ∀ {t : ℝ}, 0 < t → 0 < V t := fun ht => by rw [← hV0]; exact V.strictMono ht
  have same : ∀ {u : ℝ}, 0 ≤ u → rim e Γ Δ s₀ t₀ xb u = rim e Δ Δ t₀ t₀ xb u := fun hu => by
    rw [rim_pos hS.meet hu, rim_pos rfl hu]
  have hW0 : W 0 = rim e Δ Δ t₀ t₀ xb 0 := by
    have := hV 0
    rwa [mul_zero, Complex.ofReal_zero, hV0, same le_rfl] at this
  have hbase : ∀ t > 0, ∃ u > 0, W (markCoord e a.path ((e.sign * t : ℝ) : ℂ)) = rim e Δ Δ t₀ t₀ xb u := fun t ht => by
    obtain ⟨y, hy, h1⟩ := hP.base t ht
    exact ⟨V y, hVp hy, by rw [h1, hV, same (hVp hy).le]⟩
  have hB : Banked (W ∘ markCoord e a.path) (rim e Δ Δ t₀ t₀ xb) := by
    refine banked_comp hS.wedge.plate hS.wedge.bank hP.plate
      (rim_line hS.Δc hS.Δi hΔf (fun s hs => hS.Δu s (hS.t0.trans_le hs)) hS.Δ0 hS.Δc.continuousOn hS.Δi.injOn
        (fun t ht => hS.Δu t ht.1) rfl fun s hs t ht h => ?_) hP.off (fun u => ?_) fun x => ?_
    · have h1 := hS.Δi h
      subst h1
      exact ⟨le_antisymm ht hs, le_antisymm ht hs⟩
    · rcases le_or_gt u 0 with hu | hu
      · obtain ⟨r, hr⟩ := hS.onto ((t₀ : ℝ) + -u).toNNReal (le_ahead (neg_nonneg.2 hu))
        exact ⟨a.η r, reg_bar hS.reg hS.life r, Or.inr ((scene_strand hS _).2 ⟨r, rfl⟩), by rw [hS.read, hr, rim_le hu]⟩
      · refine ⟨((e.sign * V.symm u : ℝ) : ℂ), real_mem_Hbar _, Or.inl (Complex.ofReal_im _), ?_⟩
        rw [hV, OrderIso.apply_symm_apply, same hu.le]
    · rcases neg_or_pos e x with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact ⟨0, by rw [Complex.ofReal_zero, hP.zero, hW0]⟩
      · obtain ⟨u, -, hu⟩ := hbase t ht
        exact ⟨u, hu.symm⟩
      · obtain ⟨r, hr⟩ := (scene_strand hS _).1 (hP.bank t ht)
        refine ⟨-(ρ r - t₀), ?_⟩
        rw [rim_neg (ρ r) (by rw [← hS.start]; exact hS.mono.monotone bot_le), ← hS.read, hr]
  refine ⟨hB, Banked.clock hB ?_ ?_⟩
  · show W (markCoord e a.path 0) = _
    rw [hP.zero, hW0]
  · obtain ⟨u, hu, h1⟩ := hbase 1 one_pos
    exact ⟨1, one_pos, u, hu, h1⟩

theorem real_im0 (x : ℝ) : ((x : ℝ) : ℂ) ∉ QuantumZipper.H := fun h => by
  have h1 : 0 < ((x : ℝ) : ℂ).im := h
  rw [Complex.ofReal_im] at h1
  exact lt_irrefl _ h1

/-- Near a free point of the side the pocket is everything. -/
theorem free_half {P : ℂ → ℂ} {β : ℂ → ℝ} {T : Set ℂ} (hP : PocketMap e P β T) (hT : IsClosed T) (h0 : (0 : ℂ) ∈ T)
    {x y : ℝ} (hyT : ((e.sign * y : ℝ) : ℂ) ∉ T) (hxy : P ((e.sign * x : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ)) :
    ∃ r > 0, QuantumZipper.H ∩ ball ((e.sign * y : ℝ) : ℂ) r ⊆ P '' QuantumZipper.H := by
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hT.isOpen_compl _ hyT
  refine ⟨r, hr, split_image hP.plate.cont hP.plate.hol hP.plate.inj hP.plate.far
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected (fun u hu => ?_) ?_⟩
  · rcases neg_or_pos e u with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [Complex.ofReal_zero, hP.zero] at hu
      exact h1 hu.2 h0
    · obtain ⟨v, -, h2⟩ := hP.base t ht
      rw [h2] at hu
      exact real_im0 _ hu.1
    · exact h1 hu.2 (hP.bank t ht)
  · -- points of the half-plane near `x`
    have h2 : Tendsto P (𝓝[QuantumZipper.H] ((e.sign * x : ℝ) : ℂ)) (𝓝 ((e.sign * y : ℝ) : ℂ)) := by
      rw [← hxy]
      exact (hP.plate.cont _ (real_mem_Hbar _)).mono_left (nhdsWithin_mono _ fun z hz => (show (0 : ℝ) < z.im from hz).le)
    have h3 : (𝓝[QuantumZipper.H] ((e.sign * x : ℝ) : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_upper]; exact real_mem_Hbar _
    obtain ⟨z, h4, h5⟩ := ((h2.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).and self_mem_nhdsWithin).exists
    exact ⟨P z, ⟨hP.plate.up h5, h4⟩, z, h5, rfl⟩

/-- **The trap.** -/
theorem scene_trap (hS : Scene e Γ Δ xb W α s₀ t₀ w a ρ) (hΔf : Tendsto (fun t => ‖Δ t‖) atTop atTop)
    (hP : PocketMap e (markCoord e a.path) (markArg e a.path) a.path.finiteTrace) {r₀ : ℝ} (hr₀ : 0 < r₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ M ⊆ ball (Δ t₀) ε, IsPreconnected M → (∀ u : ℝ, |u - s₀| < δ → Γ u.toNNReal ∉ M) →
      (∀ u : ℝ, |u - t₀| < δ → Δ u.toNNReal ∉ M) → (∀ᶠ u : ℝ in 𝓝 (t₀ : ℝ), Δ u.toNNReal ∈ closure M) →
        M ⊆ (W ∘ markCoord e a.path) '' halfDisk r₀ := by
  obtain ⟨hB, V', hV0', hV'⟩ := scene_bank hS hΔf hP
  obtain ⟨V, hV0, hV⟩ := hS.wedge.clock
  set P := markCoord e a.path with hPdef
  have ht₀ : (0 : ℝ) < t₀ := hS.t0
  have hm0 : 0 < min δ t₀ := lt_min hδ ht₀
  have z1 : rim e Γ Δ s₀ t₀ xb 0 = Δ t₀ := by rw [rim_right hS.meet le_rfl ht₀.le, sub_zero, Real.toNNReal_coe]
  have z2 : rim e Δ Δ t₀ t₀ xb 0 = Δ t₀ := by rw [rim_right rfl le_rfl ht₀.le, sub_zero, Real.toNNReal_coe]
  have hW0 : (W ∘ P) 0 = Δ t₀ := by
    have := hV' 0
    rw [hV0', z2, mul_zero, Complex.ofReal_zero] at this
    exact this
  obtain ⟨ε₁, hε₁, n1⟩ := rim_near hS.wedge.bank 0 (ball_mem_nhds (0 : ℝ) hm0)
  obtain ⟨ε₂, hε₂, n2⟩ := rim_near hB 0 (ball_mem_nhds (0 : ℝ) hm0)
  obtain ⟨ε₃, hε₃, n3⟩ := bank_near hB (z₀ := 0) (show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl) hr₀
  rw [z1] at n1
  rw [z2] at n2
  rw [hW0] at n3
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun M hM hMc hMa hMb hcl => ?_⟩
  have m1 : M ⊆ ball (Δ t₀) ε₁ := hM.trans (ball_subset_ball (min_le_left _ _))
  have m2 : M ⊆ ball (Δ t₀) ε₂ := hM.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have m3 : M ⊆ ball (Δ t₀) ε₃ := hM.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
  have small : ∀ {v : ℝ}, v ∈ ball (0 : ℝ) (min δ t₀) → |v| < δ ∧ |v| < t₀ := fun hv => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hv
    exact ⟨hv.trans_le (min_le_left _ _), hv.trans_le (min_le_right _ _)⟩
  have h1 : ∀ x : ℝ, W x ∉ M := fun x hx => by
    obtain ⟨v, hv, h2⟩ := n1 ⟨hS.wedge.bank.bd x, m1 hx⟩
    obtain ⟨v1, v2⟩ := small hv
    rcases le_or_gt v 0 with h3 | h3
    · rw [rim_le h3] at h2
      refine hMa (s₀ + -v) (by rwa [add_sub_cancel_left, abs_neg]) (by rw [h2]; exact hx)
    · rw [rim_right hS.meet h3.le ((le_abs_self v).trans v2.le)] at h2
      refine hMb (t₀ - v) (by rwa [show (t₀ : ℝ) - v - t₀ = -v by ring, abs_neg]) (by rw [h2]; exact hx)
  have h1' : ∀ x : ℝ, (W ∘ P) x ∉ M := fun x hx => by
    obtain ⟨v, hv, h2⟩ := n2 ⟨hB.bd x, m2 hx⟩
    obtain ⟨v1, v2⟩ := small hv
    rcases le_or_gt v 0 with h3 | h3
    · rw [rim_le h3] at h2
      refine hMb (t₀ + -v) (by rwa [add_sub_cancel_left, abs_neg]) (by rw [h2]; exact hx)
    · rw [rim_right rfl h3.le ((le_abs_self v).trans v2.le)] at h2
      refine hMb (t₀ - v) (by rwa [show (t₀ : ℝ) - v - t₀ = -v by ring, abs_neg]) (by rw [h2]; exact hx)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 hcl
  have hbar : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  have hW := hS.wedge.plate
  -- first the wedge of the contact
  have h3 : M ⊆ W '' QuantumZipper.H := by
    refine split_image hW.cont hW.hol hW.inj hW.far hMc h1 ?_
    obtain ⟨s₁, hs₁⟩ := hS.onto (t₀ + ⟨η, hη.le⟩) le_self_add
    have hs1 : 0 < s₁ := by
      rw [← hS.mono.lt_iff_lt, hs₁, hS.start]
      exact lt_add_of_pos_right _ (show (0 : ℝ) < η from hη)
    obtain ⟨s, h4, h5, h6⟩ := off_early hS.reg.cont (fun s t h => hS.reg.inj (show (s : ℝ≥0∞) ≤ a.life by rw [hS.life]; exact le_top)
      (show (t : ℝ≥0∞) ≤ a.life by rw [hS.life]; exact le_top) h) (fun s => reg_bar hS.reg hS.life s) hS.thin hs1
    have h7 : Δ (ρ s) ∈ closure M := by
      have h8 : (t₀ : ℝ) ≤ ρ s := by rw [← hS.start]; exact hS.mono.monotone bot_le
      have h9 : (ρ s : ℝ) < t₀ + η := by
        have : ρ s < t₀ + ⟨η, hη.le⟩ := by rw [← hs₁]; exact hS.mono h5
        exact this
      have := h2 (y := (ρ s : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.toNNReal_coe] at this
    rw [← hS.read] at h7
    obtain ⟨q, h8, h9⟩ := mem_closure_iff.1 h7 _ (N3_2.open_upper_image hW.hol hW.inj) ⟨_, h6, rfl⟩
    exact ⟨q, h9, h8⟩
  -- then the pocket
  have h4 : M ⊆ (W ∘ P) '' QuantumZipper.H := by
    refine split_image hB.cont hB.hol hB.inj hB.far hMc h1' ?_
    set v : ℝ := min (η / 2) t₀ with hv
    have v0 : 0 < v := lt_min (half_pos hη) ht₀
    have v1 : v ≤ t₀ := min_le_right _ _
    have v2 : v < η := (min_le_left _ _).trans_lt (half_lt_self hη)
    have h5 : Δ (t₀ - v).toNNReal ∈ closure M := h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hy : 0 < V.symm v := by rw [← V.lt_iff_lt, hV0, V.apply_symm_apply]; exact v0
    have e1 : W ((e.sign * V.symm v : ℝ) : ℂ) = Δ (t₀ - v).toNNReal := by rw [hV, V.apply_symm_apply, rim_right hS.meet v0.le v1]
    have e2 : P ((e.sign * V'.symm v : ℝ) : ℂ) = ((e.sign * V.symm v : ℝ) : ℂ) := by
      refine bank_inj hS.wedge.bank (hP.plate.maps (real_mem_Hbar _)) (real_mem_Hbar _) ?_
      rw [e1, hV', V'.apply_symm_apply, rim_right rfl v0.le v1]
    obtain ⟨r, hr, h6⟩ := free_half hP (N4_5K.isClosed_finiteTrace _) ((scene_strand hS _).2 ⟨0, hS.reg.gen.1.1⟩)
      (fun h7 => by
        obtain ⟨s, hs⟩ := (scene_strand hS _).1 h7
        refine hS.miss s _ ?_ hs
        show 0 < e.sign * (e.sign * _)
        rw [← mul_assoc, side_sq, one_mul]; exact hy) e2
    obtain ⟨ε', hε', h7⟩ := bank_near hS.wedge.bank (real_mem_Hbar (e.sign * V.symm v)) hr
    rw [e1] at h7
    obtain ⟨q, h8, h9⟩ := mem_closure_iff.1 h5 _ isOpen_ball (mem_ball_self hε')
    obtain ⟨z, hz, rfl⟩ := h3 h9
    obtain ⟨z', hz', rfl⟩ := h6 ⟨hz, h7 z (hbar hz) h8⟩
    exact ⟨_, h9, z', hz', rfl⟩
  intro q hq
  obtain ⟨z, hz, rfl⟩ := h4 hq
  exact ⟨z, ⟨hz, n3 z (hbar hz) (m3 hq)⟩, rfl⟩

theorem halfDisk_bar {R : ℝ} : closure (halfDisk R) ⊆ Hbar :=
  closure_minimal (fun z hz => (show (0 : ℝ) < z.im from hz.1).le) isClosed_Hbar

/-- An order isomorphism of the line which fixes the origin is small near it. -/
theorem iso_small {V : ℝ ≃o ℝ} (hV : V 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, V x ∈ Ioo 0 δ ∧ -V (-x) ∈ Ioo 0 δ := by
  have h1 : Tendsto V (𝓝 0) (𝓝 0) := by have := V.continuous.tendsto 0; rwa [hV] at this
  have h2 : Tendsto (fun x => V (-x)) (𝓝 0) (𝓝 0) := by
    have h3 : Continuous fun x : ℝ => V (-x) := V.continuous.comp continuous_neg
    have := h3.tendsto 0
    rwa [neg_zero, hV] at this
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.eventually (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)),
    mem_nhdsWithin_of_mem_nhds (h2.eventually (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)), self_mem_nhdsWithin] with x h3 h4 h5
  have h5 : 0 < x := h5
  refine ⟨⟨by rw [← hV]; exact V.strictMono h5, h3.2⟩, ?_, by linarith [h4.1]⟩
  have : V (-x) < V 0 := V.strictMono (neg_lt_zero.2 h5)
  rw [hV] at this
  linarith

/-- **The shore behind a first contact.** -/
theorem scene_shore {k b : ℝ} (hS : Scene e Γ Δ xb W α s₀ t₀ w a ρ) (hΔf : Tendsto (fun t => ‖Δ t‖) atTop atTop)
    (hc : a.path ∈ Clear e) (hm : ∀ x ∈ e.ray, realPt x ∉ a.path.trace) (hd : Dense0 k b e (seen e a.path)) :
    HasShore k b e (fun u => Γ u.toNNReal) (fun u => Δ u.toNNReal) s₀ t₀ := by
  have hP := pocket_map hc hm
  obtain ⟨hB, V', hV0', hV'⟩ := scene_bank hS hΔf hP
  obtain ⟨V, hV0, hV⟩ := hS.wedge.clock
  have trap := fun r₀ (hr₀ : 0 < r₀) δ (hδ : 0 < δ) => scene_trap hS hΔf hP hr₀ hδ
  set P := markCoord e a.path with hPdef
  have ht₀ : (0 : ℝ) < t₀ := hS.t0
  have hopp : ∀ x : ℝ, e.opp.sign * x = e.sign * -x := fun x => by rw [side_opp_sign]; ring
  refine ⟨W ∘ P, 1, one_pos, hB.cont.mono halfDisk_bar, (bank_inj hB).mono halfDisk_bar, hB.hol.mono inter_subset_left, ?_, ?_, ?_,
    fun δ hδ => ?_, fun δ hδ => ?_, fun r₀ hr₀ δ hδ => ?_, fun δ hδ => ?_⟩
  · have := hV' 0
    rw [hV0', rim_right rfl le_rfl ht₀.le, sub_zero, mul_zero, Complex.ofReal_zero] at this
    exact this
  · show Γ (s₀ : ℝ).toNNReal = Δ (t₀ : ℝ).toNNReal
    rw [Real.toNNReal_coe, Real.toNNReal_coe, hS.meet]
  · refine ⟨t₀, ht₀, fun z hz => ⟨fun u _ h => hS.wedge.avoid (P z) (hP.plate.up hz.1) _ h.symm, fun u _ h => hB.off z hz.1 ?_⟩⟩
    rw [← h]
    rcases le_total (t₀ : ℝ) u with h1 | h1
    · exact ⟨-(u - t₀), by rw [rim_le (by linarith)]; congr 2; ring⟩
    · rcases le_total 0 u with h2 | h2
      · exact ⟨t₀ - u, by rw [rim_right rfl (by linarith) (by linarith)]; congr 2; ring⟩
      · refine ⟨t₀, ?_⟩
        rw [rim_right rfl ht₀.le le_rfl, sub_self]
        show _ = Δ u.toNNReal
        rw [Real.toNNReal_of_nonpos h2, Real.toNNReal_zero]
  · filter_upwards [iso_small hV0' hδ] with x hx
    replace hx := hx.2
    refine ⟨t₀ + -V' (-x), ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    show Δ _ = W (P _)
    rw [hopp, hV', rim_le (by linarith [hx.1])]
  · filter_upwards [iso_small hV0' (lt_min hδ ht₀)] with x hx
    replace hx := hx.1
    have h1 := hx.2.trans_le (min_le_left _ _)
    have h2 := hx.2.trans_le (min_le_right _ _)
    refine ⟨t₀ - V' x, ⟨by linarith, by linarith [hx.1]⟩, ?_⟩
    show Δ _ = W (P _)
    rw [hV', rim_right rfl hx.1.le h2.le]
  · show ∃ ε > 0, ∀ M ⊆ ball (Δ (t₀ : ℝ).toNNReal) ε, _
    rw [Real.toNNReal_coe]
    exact trap r₀ hr₀ δ hδ
  · -- the contacts of the added chord
    obtain ⟨η₁, hη₁, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (iso_small hV0 hδ)
    have h2 : Tendsto (fun x : ℝ => P ((x : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun x : ℝ => P ((x : ℝ) : ℂ) :=
        hP.plate.cont.comp_continuous Complex.continuous_ofReal real_mem_Hbar
      have := h3.tendsto 0
      rwa [Complex.ofReal_zero, hP.zero] at this
    obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually (ball_mem_nhds 0 hη₁))
    refine hd.near hη fun x ⟨hx, y, hy, hxy⟩ hxη => ⟨hx, ?_⟩
    have h4 := h3 (y := x) (by rwa [Real.dist_eq, sub_zero])
    rw [← hPdef] at hxy
    rw [hxy, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h4
    have h5 : 0 < e.opp.sign * y := hy
    have h6 : y = e.sign * -(e.opp.sign * y) := by rw [side_opp_sign, neg_mul, neg_neg, ← mul_assoc, side_sq, one_mul]
    obtain ⟨-, h7⟩ := h1 (show e.opp.sign * y ∈ Ioo 0 η₁ from ⟨h5, by rw [← abs_of_pos h5, side_abs]; exact h4⟩)
    refine ⟨s₀ + -V (-(e.opp.sign * y)), ⟨by linarith [h7.1], by linarith [h7.2]⟩, ?_⟩
    show Γ _ = W (P x)
    rw [hxy, h6, hV, ← h6, rim_le (by linarith [h7.1])]

end IGBlueprint.Lib.N54_1Fin
