import IGBlueprint.Lib.N36_2FinTarTop
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N16_1FinThr

/-!
# Node 36.2, targets: the projection in the time of the curve

`Prj a b x τ Q`: the clauses of `Curve.projectsTo` in the time of `a`, up to its first visit `τ` of `x`. `projects_iff`: this is the same.
`Prj.past_sub`: the past of the projection is a part of the past of the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- The points visited up to the time `t`. -/
def Past (a : Curve) (t : ℝ) : Set Sph := a.run '' Icc 0 t

theorem isClosed_past (a : Curve) (t : ℝ) : IsClosed (Past a t) := (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed

theorem past_mono (a : Curve) {s t : ℝ} (h : s ≤ t) : Past a s ⊆ Past a t := image_mono (Icc_subset_Icc_right h)

theorem mem_past (a : Curve) {s t : ℝ} (h : 0 ≤ s) (h' : s ≤ t) : a.run s ∈ Past a t := ⟨s, ⟨h, h'⟩, rfl⟩

theorem past_part (a : Curve) {τ s : ℝ} (hτ : τ ∈ I) (hs : s ∈ I) : ((a.part 0 τ).part 0 s).trace = Past a (τ * s) := by
  rw [N1_1.part_part a hτ hs, N15_1.trace_part a le_rfl (mul_nonneg hτ.1 hs.1) (unitInterval.mul_mem hτ hs).2]; rfl

/-- The projection of `a` to the target `x`, in the time of `a`. -/
structure Prj (a b : Curve) (x : Sph) (τ : ℝ) (Q : ℝ → ℝ) : Prop where
  pos : 0 < τ
  le : τ ≤ 1
  at_ : a.run τ = x
  before : ∀ t, 0 ≤ t → t < τ → a.run t ≠ x
  fin : b.run 1 = x
  mono : MonotoneOn Q (Icc 0 τ)
  contQ : ContinuousOn Q (Icc 0 τ)
  img : Q '' Icc 0 τ = I
  sv : ∀ t ∈ Icc 0 τ, Sv (Past a t) x = Sv (Past b (Q t)) x
  run : ∀ t ∈ Icc 0 τ, (∀ s ∈ Icc 0 τ, ∀ u ∈ Icc 0 τ, s < t → t < u → Q s ≠ Q u) → a.run t = b.run (Q t)
  inj : ∀ t ∈ Icc 0 τ, ∀ u ∈ Icc 0 τ, Q t = Q u ↔ Sv (Past a t) x = Sv (Past a u) x

variable {a b : Curve} {x : Sph} {τ : ℝ} {Q : ℝ → ℝ}

theorem Prj.not_mem (h : Prj a b x τ Q) {t : ℝ} (ht : t < τ) : x ∉ Past a t := by
  rintro ⟨s, hs, e⟩
  exact h.before s hs.1 (hs.2.trans_lt ht) e

theorem Prj.mapsQ (h : Prj a b x τ Q) {t : ℝ} (ht : t ∈ Icc 0 τ) : Q t ∈ I := h.img ▸ mem_image_of_mem Q ht

theorem first_facts (hx : x ∈ a.trace) (h0 : x ≠ a.start) : 0 < a.firstTime {x} ∧ a.firstTime {x} ∈ I ∧
    a.run (a.firstTime {x}) = x ∧ ∀ t, 0 ≤ t → t < a.firstTime {x} → a.run t ≠ x := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hx
  refine ⟨lt_of_le_of_ne h1.1 fun e => h0 ?_, h1, h2, fun t ht hlt e => ?_⟩
  · rw [← h2, ← e]; rfl
  · exact absurd (N16_1Fin.firstTime_le ⟨ht, hlt.le.trans h1.2⟩ e) (not_le.2 hlt)

/-- **The projection in the time of the curve.** -/
theorem projects_iff (hx : x ∈ a.trace) (h0 : x ≠ a.start) :
    a.projectsTo half x b ↔ ∃ Q, Prj a b x (a.firstTime {x}) Q := by
  obtain ⟨p1, p2, p3, p4⟩ := first_facts hx h0
  set τ := a.firstTime {x} with hτ
  have hI : ∀ {s : ℝ}, s ∈ I → τ * s ∈ Icc 0 τ := fun hs =>
    ⟨mul_nonneg p1.le hs.1, mul_le_of_le_one_right p1.le hs.2⟩
  have hD : ∀ {t : ℝ}, t ∈ Icc 0 τ → t / τ ∈ I := fun ht => ⟨div_nonneg ht.1 p1.le, div_le_one_of_le₀ ht.2 p1.le⟩
  have hc : ∀ t : ℝ, τ * (t / τ) = t := fun t => by field_simp
  have hc' : ∀ t : ℝ, τ * t / τ = t := fun t => by field_simp
  have hS : ∀ s ∈ I, (a.through {x}).survivor half x s = Sv (Past a (τ * s)) x := fun s hs => by
    show activeRegion half x (((a.part 0 τ).part 0 s).trace) = _
    rw [past_part a p2 hs]
  have hT : ∀ s ∈ I, b.survivor half x s = Sv (Past b s) x := fun s hs => by
    show activeRegion half x ((b.part 0 s).trace) = _
    rw [N15_1.trace_part b le_rfl hs.1 hs.2]; rfl
  have hR : ∀ s ∈ I, (a.through {x}).run s = a.run (τ * s) := fun s hs => N1_1.part_run a p2 hs
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have e0 : a.projectsTo half x b ↔ ∃ T, (a.through {x}).collapse half x b T := by
    unfold Curve.projectsTo
    rw [ite_eq_right h0]
    exact and_iff_right hx
  rw [e0]
  constructor
  · rintro ⟨T, ⟨t1, t2, t3⟩, f1, f2, H⟩
    have hTm : ∀ s ∈ I, T s ∈ I := fun s hs => t3 ▸ mem_image_of_mem T hs
    refine ⟨fun t => T (t / τ), p1, p2.2, p3, p4, f2, fun s hs t ht hst => t2 (hD hs) (hD ht) (by gcongr), ?_, ?_, fun t ht => ?_,
      fun t ht hn => ?_, fun t ht u hu => ?_⟩
    · exact t1.comp (by fun_prop) fun t ht => hD ht
    · rw [← t3]
      ext r
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, hD ht, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨τ * s, hI hs, by simp only [hc']⟩
    · have := (H _ (hD ht)).1
      rwa [hS _ (hD ht), hT _ (hTm _ (hD ht)), hc] at this
    · have := (H _ (hD ht)).2.1 (by
        rintro ⟨s, hs, u, hu, h1, h2, h3⟩
        refine hn _ (hI hs) _ (hI hu) ?_ ?_ (by simp only [hc']; exact h3)
        · rwa [lt_div_iff₀ p1, mul_comm] at h1
        · rwa [div_lt_iff₀ p1, mul_comm] at h2)
      rwa [hR _ (hD ht), hc] at this
    · have := (H _ (hD ht)).2.2 _ (hD hu)
      rwa [hS _ (hD ht), hS _ (hD hu), hc, hc] at this
  · rintro ⟨Q, h⟩
    refine ⟨fun s => Q (τ * s), ⟨?_, fun s hs t ht hst => h.mono (hI hs) (hI ht) (by gcongr), ?_⟩, ?_, h.fin, fun s hs => ⟨?_, fun hn => ?_, fun t ht => ?_⟩⟩
    · exact h.contQ.comp (by fun_prop) fun s hs => hI hs
    · refine Subset.antisymm ?_ fun r hr => ?_
      · rintro _ ⟨s, hs, rfl⟩; exact h.mapsQ (hI hs)
      · have hr' : r ∈ Q '' Icc 0 τ := h.img.symm ▸ hr
        obtain ⟨t, ht, rfl⟩ := hr'
        exact ⟨t / τ, hD ht, by simp only [hc]⟩
    · show (a.through {x}).run 1 = x
      rw [hR 1 h1I, mul_one]; exact p3
    · rw [hS _ hs, hT _ (h.mapsQ (hI hs))]; exact h.sv _ (hI hs)
    · rw [hR s hs]
      refine h.run _ (hI hs) fun s' hs' u hu h1 h2 h3 => hn ⟨s' / τ, hD hs', u / τ, hD hu, ?_, ?_, by simp only [hc]; exact h3⟩
      · rwa [div_lt_iff₀ p1, mul_comm]
      · rwa [lt_div_iff₀ p1, mul_comm]
    · rw [hS _ hs, hS _ ht]; exact h.inj _ (hI hs) _ (hI ht)

/-- **The past of the projection** is a part of the past of the curve. -/
theorem Prj.past_sub (h : Prj a b x τ Q) {t : ℝ} (ht : t ∈ Icc 0 τ) : Past b (Q t) ⊆ Past a t := by
  rintro _ ⟨r, hr, rfl⟩
  have hrI : r ∈ I := ⟨hr.1, hr.2.trans (h.mapsQ ht).2⟩
  set S : Set ℝ := Icc 0 τ ∩ Q ⁻¹' {r} with hS
  have hSc : IsCompact S := by
    have : IsClosed S := h.contQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact isCompact_Icc.of_isClosed_subset this inter_subset_left
  have hSn : S.Nonempty := by
    rw [← h.img] at hrI
    obtain ⟨s, hs, e⟩ := hrI
    exact ⟨s, hs, e⟩
  obtain ⟨m, hm, hmin⟩ := hSc.exists_isLeast hSn
  have hm2 : Q m = r := hm.2
  have h1 : a.run m = b.run (Q m) := h.run m hm.1 fun s hs u hu h1 h2 h3 => by
    have h4 : Q s = Q m := le_antisymm (h.mono hs hm.1 h1.le) (h3 ▸ h.mono hm.1 hu h2.le)
    exact absurd (hmin ⟨hs, h4.trans hm2⟩) (not_le.2 h1)
  rw [hm2] at h1
  rw [← h1]
  refine mem_past a hm.1.1 ?_
  by_contra hn
  have h5 : Q t = Q m := le_antisymm (h.mono ht hm.1 (not_le.1 hn).le) (hm2 ▸ hr.2)
  exact hn (hmin ⟨ht, h5.trans hm2⟩)

end IGBlueprint.Lib.N36_2Fin
