import IGBlueprint.Lib.N29_9FinDet
import IGBlueprint.Lib.N37_4FinVal

/-!
# Node 37.4, `LocalStep`: two second lines which cross the same lenses

`e` is the first ray of the plane, `E`, `E'` are two second rays. `c` is a contact of the line of `e` with its next sheet. If `E` and `E'`
have the same crossing of each lens, except one lens which is closed before the contact `c`, then the lines of `E` and `E'` agree after
the contact, up to an increasing change of clock (`glue`). Before the contact the ray `E` does not visit the exterior of `e` at this time
(`late`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo
  IGBlueprint.Lib.N29_9Fin IGBlueprint.Lib.N28_1Fin

/-! ### The change of clock -/

section Clock
variable {k k' : ℝ → ℂ} {u u' : ℝ}

theorem re_bdd (h : ProperLine k') (B : ℝ) : ∃ M, ∀ s ≤ B, (k' s).re ≤ M := by
  obtain ⟨m, hm⟩ := eventually_atBot.1 (h.lo.eventually (Iic_mem_atBot (0 : ℝ)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := m) (b := B)).bddAbove_image (Complex.continuous_re.comp h.cont).continuousOn
  refine ⟨max 0 M, fun s hs => ?_⟩
  rcases le_total s m with h1 | h1
  · exact (hm s h1).trans (le_max_left _ _)
  · exact (hM ⟨s, ⟨h1, hs⟩, rfl⟩).trans (le_max_right _ _)

/-- If the late part of the line `k` is on the line `k'`, then it is the late part of `k'`, up to an increasing change of clock. -/
theorem clock_from (hk : ProperLine k) (hk' : ProperLine k') (h0 : k' u' = k u) (h : ∀ t, u ≤ t → k t ∈ range k') :
    ∃ Φ : ℝ → ℝ, StrictMonoOn Φ (Ici u) ∧ Φ '' Ici u = Ici u' ∧ ∀ t, u ≤ t → k' (Φ t) = k t := by
  have h1 : ∀ t, ∃ s, u ≤ t → k' s = k t := fun t => by
    by_cases ht : u ≤ t
    · obtain ⟨s, hs⟩ := h t ht; exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Φ hΦ using h1
  have hu : Φ u = u' := hk'.inj ((hΦ u le_rfl).trans h0.symm)
  have hc : ContinuousOn Φ (Ici u) := by
    rw [(line_embedding hk').isInducing.continuousOn_iff]
    exact hk.cont.continuousOn.congr fun t ht => hΦ t ht
  have hi : InjOn Φ (Ici u) := fun s hs t ht hst => hk.inj (by rw [← hΦ s hs, ← hΦ t ht, hst])
  have far : ∀ M b : ℝ, u ≤ b → ∃ t, b ≤ t ∧ M < Φ t := fun M b hb => by
    by_contra! hcon
    obtain ⟨N, hN⟩ := re_bdd hk' M
    obtain ⟨t, ht1, ht2⟩ := ((hk.hi.eventually (Ioi_mem_atTop N)).and (Ici_mem_atTop b)).exists
    have h2 := hN _ (hcon t ht2)
    rw [hΦ t (hb.trans ht2)] at h2
    exact absurd h2 (not_le.2 ht1)
  have mono : ∀ b, u < b → StrictMonoOn Φ (Icc u b) := fun b hb => by
    have sub : ∀ c, Icc u c ⊆ Ici u := fun c x hx => hx.1
    obtain ⟨t, ht, ht'⟩ := far (Φ u) b hb.le
    have h2 : StrictMonoOn Φ (Icc u t) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc (hb.le.trans ht) ht'.le (hc.mono (sub t)) (hi.mono (sub t))
    exact h2.mono (Icc_subset_Icc_right ht)
  have hm : StrictMonoOn Φ (Ici u) := fun s hs t ht hst => mono t (lt_of_le_of_lt hs hst) ⟨hs, hst.le⟩ ⟨ht, le_rfl⟩ hst
  refine ⟨Φ, hm, Subset.antisymm ?_ fun v hv => ?_, hΦ⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hu ▸ hm.monotoneOn (show u ∈ Ici u from le_refl u) ht ht
  · obtain ⟨t, ht, ht'⟩ := far v u le_rfl
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc ht (hc.mono fun x (hx : x ∈ Icc u t) => hx.1) ⟨hu.le.trans hv, ht'.le⟩
    exact ⟨s, hs.1, hsv⟩

end Clock

/-! ### Contacts in real time -/

section Contact
variable {f g k : ℝ → ℂ}

theorem arc_il (f : ℝ → ℂ) (t : ℝ) : lineArc f (il t) = pk (f t) := by rw [lineArc_mid (il_mem t), lt_il]

theorem il_I (t : ℝ) : il t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (il_mem t)

/-- The middle line passes through a contact of the outer lines. -/
theorem middle_time (hf : ProperLine f) (hk : ProperLine k) (hg : ProperLine g) (h1 : Below f k) (h2 : Below k g) {s t : ℝ}
    (h : f s = g t) : ∃ u, k u = f s :=
  mem_range_of_notMem hk (h1.down hf s) (by rw [h]; exact h2.up hg t)

variable {s₀ s₁ t₀ t₁ : ℝ} (c : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hk : ProperLine k) (hg : ProperLine g)
  (h1 : Below f k) (h2 : Below k g) {s t u τ : ℝ} (he : f s = g t) (hu : k u = f s)
  (hτ : pk (k τ) ∈ jordanIn (loop f g s₀ s₁ t₀ t₁))
include c hf hk hg h1 h2 he hu hτ

/-- A cell which the middle line visits before a contact is closed before this contact. -/
theorem closed_before (hlt : τ < u) : s₁ ≤ il s ∧ t₁ ≤ il t := by
  have hfg := h1.trans h2
  obtain ⟨σ₀, σ₁, hσ₀, hσ₁, hσ, e0, e1⟩ := c.exists_times hf hk hg h1 h2
  have hJ : lineArc k (il τ) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := by rw [arc_il]; exact subset_closure hτ
  have h3 := c.mem_times hf hk hg h1 h2 hσ₀ hσ₁ hσ e0 e1 (il_I τ) hJ
  have e2 : lineArc f (il s) = lineArc k (il u) := by rw [arc_il, arc_il, hu]
  have e3 : lineArc f (il s) = lineArc g (il t) := by rw [arc_il, arc_il, he]
  have h4 : s₁ ≤ il s := by
    by_contra hn
    have h5 : s₀ < il s := (contact_lt_iff hf hk h1 c.s0I hσ₀ (il_I s) (il_I u) e0.symm e2).2 (h3.1.trans_lt (il_mono hlt))
    exact c.free _ ⟨h5, not_le.1 hn⟩ _ (il_I t) e3
  exact ⟨h4, (contact_le_iff hf hg hfg c.s1I c.t1I (il_I s) (il_I t) c.closing e3).1 h4⟩

omit he in
/-- A cell which is closed before a contact is not visited after this contact. -/
theorem visited_before (hs : s₁ ≤ il s) : τ ≤ u := by
  obtain ⟨σ₀, σ₁, hσ₀, hσ₁, hσ, e0, e1⟩ := c.exists_times hf hk hg h1 h2
  have hJ : lineArc k (il τ) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := by rw [arc_il]; exact subset_closure hτ
  have h3 := c.mem_times hf hk hg h1 h2 hσ₀ hσ₁ hσ e0 e1 (il_I τ) hJ
  have e2 : lineArc f (il s) = lineArc k (il u) := by rw [arc_il, arc_il, hu]
  exact il_mono.le_iff_le.1 (h3.2.trans ((contact_le_iff hf hk h1 c.s1I hσ₁ (il_I s) (il_I u) e1.symm e2).1 hs))

end Contact

/-! ### The second ray of the plane -/

variable {p : Seed} {θ φ : ℝ} {e E E' : PlaneRay} {s t u T s₀ s₁ t₀ t₁ : ℝ}

theorem ln_of_pair (hP : Pair p θ φ e E) : Ln e := ⟨hP.old, hP.below.1.trans hP.below.2⟩

/-- **Before the contact the second ray does not visit the exterior.** -/
theorem late (hP : Pair p θ φ e E) (he : e.tipLog s = deck 1 (e.tipLog t)) (hs : s ≤ T) (ht : t ≤ T) (hu : E.tipLog u = e.tipLog s)
    {τ : ℝ} (hτ : Complex.exp (E.tipLog τ) ∈ e.exterior T) : u ≤ τ := by
  by_contra! hlt
  have L := ln_of_pair hP
  have hO : IsOpen (e.exterior T) := by
    have h1 : IsOpen (e.domain T) := ((isClosed_pt_trace L.fine.gen T).isOpen_compl).connectedComponentIn
    exact h1.preimage OnePoint.continuous_coe
  have hU : IsOpen ((fun τ => Complex.exp (E.tipLog τ)) ⁻¹' e.exterior T ∩ Iio u) :=
    (hO.preimage (Complex.continuous_exp.comp hP.new.line.cont)).inter isOpen_Iio
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU τ ⟨hτ, hlt⟩
  obtain ⟨r, hr, hg⟩ := dense_gap hP (show τ < τ + ε by linarith)
  obtain ⟨hr1, hr2⟩ := hball (show r ∈ Metric.ball τ ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  obtain ⟨s₀, s₁, t₀, t₁, c, hin, -⟩ := exists_cell L.fine.line L.line' L.below hg
  obtain ⟨h1, h2⟩ := closed_before c L.fine.line hP.new.line L.line' hP.below.1 hP.below.2 (s := s) (t := t) he hu hin hr2
  have hs1 : s₁ < 1 := h1.trans_lt (il_mem s).2
  have ht1 : t₁ < 1 := h2.trans_lt (il_mem t).2
  have le : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → x ≤ il y → lt x ≤ y := fun {x y} hx h => by
    have := lt_strictMono.monotoneOn hx (il_mem y) h; rwa [lt_il] at this
  have P : Pck e T s₀ s₁ t₀ t₁ := ⟨c, hs1, ht1, (le ⟨c.s0.trans_lt c.slt, hs1⟩ h1).trans hs, (le ⟨c.t0.trans_lt c.tlt, ht1⟩ h2).trans ht⟩
  exact P.not_ext L ⟨_, hin, rfl⟩ hr1

/-- A point of the first line in a lens with the same crossings is on the second line. -/
theorem mem_of_transit (hP : Pair p θ φ e E) (hP' : Pair p θ φ e E') {l : Lens} (hl : l.based p θ e.sequence) {r : ℝ}
    (hz : E.tipLog r ∈ points l.dom) (hT : l.transit p φ E.sequence = l.transit p φ E'.sequence) : E.tipLog r ∈ range E'.tipLog := by
  have hL := (exists_cellmap hP.old p θ hl.1).1
  obtain ⟨w, hw, hwz⟩ := hL.surj hz
  have hrt : r ∈ timesIn l E := ⟨w, ⟨subset_closure hw, fun h0 => by
    rw [mem_singleton_iff.1 h0] at hw; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)⟩, hwz⟩
  obtain ⟨t₀, t₁, χ, tr⟩ := hP.trip hl.1
  obtain ⟨t₀', t₁', χ', tr'⟩ := hP'.trip hl.1
  obtain ⟨u, hu, hur⟩ := tr.ex_time hrt
  have h1 := (Trip.pos_spec hrt).2
  have h2 := (Trip.pos_spec (tr'.time_mem hu)).2
  rw [← hur, tr.pos_eq hu] at h1
  rw [tr'.pos_eq hu] at h2
  refine ⟨N29_5Fin.lt (χ' u), ?_⟩
  rw [← h2, ← hur, ← h1]
  show l.liftMap (value ((l.transit p φ E'.sequence).run u)) = l.liftMap (value ((l.transit p φ E.sequence).run u))
  rw [hT]

/-- **The glue.** After a contact the two second lines agree up to a change of clock, if they have the same crossings of all lenses
which do not meet `K`, and each point of `K` is in a pocket closed before the contact. -/
theorem glue (hP : Pair p θ φ e E) (hP' : Pair p θ φ e E') (he : e.tipLog s = deck 1 (e.tipLog t)) {K : Set ℂ}
    (hK : ∀ z ∈ K, ∃ s₀ s₁ t₀ t₁, Pck e T s₀ s₁ t₀ t₁ ∧ lt s₁ ≤ s ∧ z ∈ reg e s₀ s₁ t₀ t₁)
    (h : ∀ l : Lens, l.based p θ e.sequence → l.scaled → Disjoint l.physical K →
      l.transit p φ E.sequence = l.transit p φ E'.sequence) :
    ∃ u u' Φ, E.tipLog u = e.tipLog s ∧ E'.tipLog u' = e.tipLog s ∧ StrictMonoOn Φ (Ici u) ∧ Φ '' Ici u = Ici u' ∧
      ∀ τ, u ≤ τ → E'.tipLog (Φ τ) = E.tipLog τ := by
  have L := ln_of_pair hP
  obtain ⟨u, hu⟩ := middle_time L.fine.line hP.new.line L.line' hP.below.1 hP.below.2 he
  obtain ⟨u', hu'⟩ := middle_time L.fine.line hP'.new.line L.line' hP'.below.1 hP'.below.2 he
  have key : ∀ r, u < r → E.tipLog r ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) → E.tipLog r ∈ range E'.tipLog := fun r hr hg => by
    obtain ⟨l, hl, hsc, hz⟩ := exists_lens_at hP hg
    refine mem_of_transit hP hP' hl hz (h l hl hsc (disjoint_left.2 ?_))
    rintro _ ⟨w, hw, rfl⟩ hwK
    obtain ⟨s₀, s₁, t₀, t₁, P, hs, w', hw', hww⟩ := hK _ hwK
    have hs1 : s₁ ≤ il s := by
      have h1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
      rwa [← lt_strictMono.le_iff_le h1 (il_mem s), lt_il]
    obtain ⟨x, -, hx⟩ := hl.1.2.1
    rw [gap_sheets hP.old p θ] at hx
    have hwG : w ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := connectedComponentIn_subset _ _ (hx ▸ hw)
    obtain ⟨y, hy, hyw⟩ := P.cell.inside_gap L.fine.line L.line' L.below hw'
    rw [pk_injective hyw] at hy
    have e1 : w' = w := (bijOn_gap L.fine.line L.below).injOn hy hwG hww
    subst e1
    have h3 := P.cell.comp_eq L.fine.line L.line' L.below hw'
    have h4 : points l.dom = pk ⁻¹' jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) := by
      rw [← h3, hx]; exact connectedComponentIn_eq (hx ▸ hw)
    rw [h4] at hz
    exact absurd (visited_before P.cell L.fine.line hP.new.line L.line' hP.below.1 hP.below.2 hu hz hs1) (not_le.2 hr)
  have hcl : IsClosed {r | E.tipLog r ∈ range E'.tipLog} := (line_embedding hP'.new.line).isClosed_range.preimage hP.new.line.cont
  have hall : ∀ r, u ≤ r → E.tipLog r ∈ range E'.tipLog := fun r hr => by
    have h1 : r ∈ closure {r | E.tipLog r ∈ range E'.tipLog} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨x, hx, hg⟩ := dense_gap hP (show r < r + ε by linarith)
      exact ⟨x, key x (hr.trans_lt hx.1) hg, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]⟩
    exact hcl.closure_subset h1
  obtain ⟨Φ, h1, h2, h3⟩ := clock_from hP.new.line hP'.new.line (hu'.trans hu.symm) hall
  exact ⟨u, u', Φ, hu, hu', h1, h2, h3⟩

end IGBlueprint.Lib.N37_4Fin
