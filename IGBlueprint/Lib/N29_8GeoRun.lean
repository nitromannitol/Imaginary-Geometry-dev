import IGBlueprint.Lib.N29_8GeoDef

/-!
# Node 29.8, part A: the stretch of a line inside a lens is a run

`Trip`: the stretch of the line of a ray between the entrance and the exit of a lens. `Trip.run`: its
position in the chart of the lens is a `Run`. `Trip.exists_clock`: the change of clock to the traversal.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Fin

/-- The inverse of the change of time `lt`. -/
def il (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

theorem il_mem (t : ℝ) : il t ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos t
  exact ⟨by unfold il; positivity, by unfold il; rw [div_lt_one (by positivity)]; linarith⟩

theorem lt_il (t : ℝ) : lt (il t) = t := by
  have h := Real.exp_pos t
  have e : il t / (1 - il t) = Real.exp t := by unfold il; field_simp; ring
  rw [lt, e, Real.log_exp]

theorem il_lt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : il (lt x) = x :=
  lt_strictMono.injOn (il_mem _) hx (lt_il _)

theorem il_mono : StrictMono il := fun s t hst =>
  (lt_strictMono.lt_iff_lt (il_mem s) (il_mem t)).1 (by rwa [lt_il, lt_il])

theorem il_cont : Continuous il :=
  Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun t => by positivity

/-- The stretch of a line between the entrance and the exit of a lens, with its traversal. -/
structure Trip (e : PlaneRay) (l : Lens) (b : Passage) (t₀ t₁ : ℝ) (χ : ℝ → ℝ) (ρ : ℝ → ℂ) : Prop where
  line : ProperLine b.pos
  pos : b.pos = e.tipLog
  ok : LiftOK l
  val : l.valid
  t0 : 0 ≤ t₀
  t1 : t₁ ≤ 1
  en : l.entry = pt (lineArc b.pos t₀)
  ex : l.exit = pt (lineArc b.pos t₁)
  back : ∀ t ∈ (Icc (0 : ℝ) 1), pt (lineArc b.pos t) ∈ closure l.room → t ∈ Icc t₀ t₁
  trav : Trav l b t₀ t₁ χ ρ

variable {e : PlaneRay} {l : Lens} {b : Passage} {t₀ t₁ : ℝ} {χ : ℝ → ℝ} {ρ : ℝ → ℂ}

theorem m0 : (0 : ℝ) ∈ (Icc (0 : ℝ) 1) := ⟨le_rfl, zero_le_one⟩
theorem m1 : (1 : ℝ) ∈ (Icc (0 : ℝ) 1) := ⟨zero_le_one, le_rfl⟩

namespace Trip
variable (h : Trip e l b t₀ t₁ χ ρ)
include h

theorem chi_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : χ u ∈ Ioo t₀ t₁ :=
  ⟨h.trav.zero ▸ h.trav.mono m0 (Ioo_subset_Icc_self hu) hu.1,
    h.trav.one ▸ h.trav.mono (Ioo_subset_Icc_self hu) m1 hu.2⟩

theorem sub {x : ℝ} (hx : x ∈ Ioo t₀ t₁) : x ∈ Ioo (0 : ℝ) 1 := ⟨h.t0.trans_lt hx.1, hx.2.trans_le h.t1⟩

theorem chi_surj {x : ℝ} (hx : x ∈ Ioo t₀ t₁) : ∃ u ∈ Ioo (0 : ℝ) 1, χ u = x := by
  have h1 := intermediate_value_Ioo zero_le_one h.trav.cont
  rw [h.trav.zero, h.trav.one] at h1
  exact h1 hx

theorem ne_en {z : ℂ} (hz : z ∈ closure H \ {0}) : l.chart (pt z) ≠ l.entry ∧ l.chart (pt z) ≠ l.exit := by
  have hz' : pt z ∈ closure half := N4_5.pt_mem_closure_half (mem_clH.1 hz.1)
  have hi := h.val.2.2.2.1.injOn
  exact ⟨fun h1 => hz.2 (OnePoint.coe_injective (hi hz' (N4_5.pt_mem_closure_half (by simp)) h1)),
    fun h1 => OnePoint.coe_ne_infty z (hi hz' N4_5.pole_mem_closure_half h1)⟩

/-- **The times inside the lens.** -/
theorem mem_iff {t : ℝ} : t ∈ timesIn l e ↔ il t ∈ Ioo t₀ t₁ := by
  constructor
  · rintro ⟨z, hz, he⟩
    have h1 := h.ok.chart z hz
    have h2 : pt (lineArc b.pos (il t)) = l.chart (pt z) := by
      rw [h1, lineArc_mid (il_mem t), lt_il, h.pos, he]
    have h3 : pt (lineArc b.pos (il t)) ∈ closure l.room := by
      rw [h2]; exact h.val.2.2.2.1.mapsTo (N4_5.pt_mem_closure_half (mem_clH.1 hz.1))
    have h4 := h.back _ (Ioo_subset_Icc_self (il_mem t)) h3
    refine ⟨lt_of_le_of_ne h4.1 fun h5 => ?_, lt_of_le_of_ne h4.2 fun h5 => ?_⟩
    · exact (h.ne_en hz).1 (by rw [h.en, h5, h2])
    · exact (h.ne_en hz).2 (by rw [h.ex, ← h5, h2])
  · intro ht
    obtain ⟨u, hu, hut⟩ := h.chi_surj ht
    refine ⟨ρ u, h.trav.mem u hu, ?_⟩
    rw [h.trav.lift u hu, hut, lt_il, h.pos]

theorem ex_time {t : ℝ} (ht : t ∈ timesIn l e) : ∃ u ∈ Ioo (0 : ℝ) 1, lt (χ u) = t := by
  obtain ⟨u, hu, hut⟩ := h.chi_surj (h.mem_iff.1 ht)
  exact ⟨u, hu, by rw [hut, lt_il]⟩

theorem time_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : lt (χ u) ∈ timesIn l e := by
  rw [h.mem_iff, il_lt (h.sub (h.chi_mem hu))]; exact h.chi_mem hu

theorem time_lt {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) : lt (χ u) < lt (χ v) ↔ u < v := by
  rw [lt_strictMono.lt_iff_lt (h.sub (h.chi_mem hu)) (h.sub (h.chi_mem hv)),
    h.trav.mono.lt_iff_lt (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)]

theorem time_le {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) : lt (χ u) ≤ lt (χ v) ↔ u ≤ v := by
  rw [← not_lt, ← not_lt, h.time_lt hv hu]

omit h in
theorem pos_spec {t : ℝ} (ht : t ∈ timesIn l e) : posIn l e t ∈ closure H \ {0} ∧ l.liftMap (posIn l e t) = e.tipLog t :=
  ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht⟩

theorem pos_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : posIn l e (lt (χ u)) = ρ u := by
  obtain ⟨h1, h2⟩ := pos_spec (h.time_mem hu)
  exact h.ok.inj h1 (h.trav.mem u hu) (by rw [h2, h.trav.lift u hu, h.pos])

/-- The position is continuous. -/
theorem pos_cont : ContinuousOn (posIn l e) (timesIn l e) := by
  have hinv := N14_1.continuousOn_inverseOn isClosed_closure.isCompact h.val.2.2.1 h.val.2.2.2.1.injOn
  have e1 : ∀ t ∈ timesIn l e, InverseOn l.chart (closure half) (pt (pk (e.tipLog t))) = pt (posIn l e t) := by
    intro t ht
    obtain ⟨h1, h2⟩ := pos_spec ht
    have h3 : pt (posIn l e t) ∈ closure half := N4_5.pt_mem_closure_half (mem_clH.1 h1.1)
    have h4 : pt (pk (e.tipLog t)) = l.chart (pt (posIn l e t)) := by rw [h.ok.chart _ h1, h2]
    obtain ⟨h5, h6⟩ := N14_1.inverseOn_spec (f := l.chart) (K := closure half) (y := pt (pk (e.tipLog t)))
      ⟨_, h3, h4.symm⟩
    exact h.val.2.2.2.1.injOn h5 h3 (h6.trans h4)
  have hc : ContinuousOn (fun t => InverseOn l.chart (closure half) (pt (pk (e.tipLog t)))) (timesIn l e) := by
    refine hinv.comp ?_ fun t ht => ?_
    · exact (OnePoint.continuous_coe.comp (continuous_pk.comp (h.pos ▸ h.line.cont))).continuousOn
    · obtain ⟨h1, h2⟩ := pos_spec ht
      exact ⟨pt (posIn l e t), N4_5.pt_mem_closure_half (mem_clH.1 h1.1), by rw [h.ok.chart _ h1, h2]⟩
  intro t ht
  have h1 := hc t ht
  have h2 : ContinuousAt value (InverseOn l.chart (closure half) (pt (pk (e.tipLog t)))) := by
    rw [e1 t ht]; exact N1_1.continuousAt_value _
  refine (ContinuousAt.comp_continuousWithinAt (g := value)
    (f := fun t => InverseOn l.chart (closure half) (pt (pk (e.tipLog t)))) h2 h1).congr (fun s hs => ?_) ?_
  · rw [Function.comp_apply, e1 s hs]; rfl
  · rw [Function.comp_apply, e1 t ht]; rfl

/-- **The stretch is a run**, if no arc of it lies on the walls. -/
theorem run (hd : ∀ s t : ℝ, s < t → Icc s t ⊆ timesIn l e → ∃ r ∈ Ioo s t, posIn l e r ∈ H) :
    Run (timesIn l e) (posIn l e) := by
  have he : timesIn l e = il ⁻¹' Ioo t₀ t₁ := by ext t; exact h.mem_iff
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ⟨_, h.time_mem hhalf⟩, ?_, h.pos_cont, ?_, fun ε hε => ?_, fun R => ?_,
    fun t ht => (pos_spec ht).1, hd⟩
  · rw [he]; exact isOpen_Ioo.preimage il_cont
  · rw [he]; exact ordConnected_Ioo.preimage_mono il_mono.monotone
  · intro s hs t ht hst
    have h1 : e.tipLog s = e.tipLog t := by rw [← (pos_spec hs).2, ← (pos_spec ht).2, hst]
    rw [← h.pos] at h1
    exact h.line.inj h1
  · have h1 := h.trav.path 0 ⟨le_rfl, one_pos⟩
    rw [Metric.continuousWithinAt_iff] at h1
    obtain ⟨δ, hδ, h2⟩ := h1 ε hε
    set u := min (δ / 2) (1 / 2) with hu
    have hu0 : 0 < u := lt_min (by linarith) (by norm_num)
    have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, (min_le_right _ _).trans_lt (by norm_num)⟩
    refine ⟨_, h.time_mem hu1, fun t ht htu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := h.ex_time ht
    have h3 := (h.time_le hv hu1).1 htu
    have h4 := h2 (x := v) ⟨hv.1.le, hv.2⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]; linarith [min_le_left (δ / 2) (1 / 2 : ℝ)])
    rw [h.pos_eq hv]
    rwa [h.trav.start, dist_zero_right] at h4
  · have h1 := h.trav.far.eventually (eventually_gt_atTop R)
    obtain ⟨c, hc, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one (α := ℝ))).1 h1
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt (show c < 1 from hc) (zero_lt_one (α := ℝ)))
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right _ _).trans_lt hu1, hu2⟩
    refine ⟨_, h.time_mem hu, fun t ht htu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := h.ex_time ht
    rw [h.pos_eq hv]
    exact h2 ⟨((le_max_left _ _).trans_lt hu1).trans_le ((h.time_le hu hv).1 htu), hv.2⟩

end Trip

end IGBlueprint.Lib.N29_8Geo
