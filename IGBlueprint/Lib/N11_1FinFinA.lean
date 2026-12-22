import IGBlueprint.Lib.N5_2FinI

/-!
# Node 11.1, `Finish`, part A: cut paths on their own clock

A path `ofFun F`: its prefixes are the paths `F (s ·)`, the path cut at a closed set is `F (τ ·)` with
`τ` the first time of `F`, and an image of the path is the path of the image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_1FinFin

open IGBlueprint

local notation "I" => unitInterval

/-- The path `F` up to the time `s`, on the clock `[0, 1]`. -/
def upTo (F : ℝ → Sph) (s : ℝ) : Curve := Curve.ofFun fun x => F (s * x)

theorem scale_mem {s x : ℝ} (hs : s ∈ I) (hx : x ∈ I) : s * x ∈ I :=
  ⟨mul_nonneg hs.1 hx.1, (mul_le_of_le_one_right hs.1 hx.2).trans hs.2⟩

theorem scale_mem' {s x : ℝ} (hs : 0 ≤ s) (hx : x ∈ I) : s * x ∈ Icc 0 s :=
  ⟨mul_nonneg hs hx.1, mul_le_of_le_one_right hs hx.2⟩

theorem upTo_cont {F : ℝ → Sph} {s : ℝ} (hs : 0 ≤ s) (hF : ContinuousOn F (Icc 0 s)) :
    ContinuousOn (fun x => F (s * x)) I :=
  hF.comp (by fun_prop) fun _ hx => scale_mem' hs hx

theorem upTo_congr {F G : ℝ → Sph} {s : ℝ} (hs : 0 ≤ s) (h : EqOn F G (Icc 0 s)) : upTo F s = upTo G s :=
  N5_2.ofFun_congr fun _ hx => h (scale_mem' hs hx)

theorem upTo_one (F : ℝ → Sph) : upTo F 1 = Curve.ofFun F := by simp [upTo]

theorem image_scale {F : ℝ → Sph} {s : ℝ} (hs : 0 ≤ s) :
    (fun x => F (s * x)) '' I = F '' Icc 0 s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, scale_mem' hs hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hs.eq_or_lt with rfl | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm hx.2 hx.1]⟩
    · exact ⟨x / s, ⟨div_nonneg hx.1 h.le, (div_le_one h).2 hx.2⟩, by simp only [mul_div_cancel₀ x h.ne']⟩

theorem trace_upTo {F : ℝ → Sph} {s : ℝ} (hs : 0 ≤ s) (hF : ContinuousOn F (Icc 0 s)) :
    (upTo F s).trace = F '' Icc 0 s := by
  rw [upTo, N5_2.trace_ofFun (upTo_cont hs hF), image_scale hs]

/-- **A change of clock.** -/
theorem upTo_clock {F G : ℝ → Sph} {s t : ℝ} {φ : ℝ → ℝ} (hs : 0 ≤ s) (hφ0 : φ 0 = 0) (hφ1 : φ s = t)
    (hm : MonotoneOn φ (Icc 0 s)) (hc : ContinuousOn φ (Icc 0 s)) (hG : ContinuousOn G (Icc 0 t))
    (h : ∀ x ∈ Icc 0 s, F x = G (φ x)) : upTo F s = upTo G t := by
  have h0s : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have hss : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  have ht : 0 ≤ t := by rw [← hφ0, ← hφ1]; exact hm h0s hss hs
  have hr : ∀ x ∈ I, φ (s * x) ∈ Icc 0 t := fun x hx => by
    have hx' := scale_mem' hs hx
    exact ⟨hφ0 ▸ hm h0s hx' hx'.1, hφ1 ▸ hm hx' hss hx'.2⟩
  rcases ht.eq_or_lt with rfl | ht'
  · refine N5_2.ofFun_congr fun x hx => ?_
    rw [h _ (scale_mem' hs hx), le_antisymm (hr x hx).2 (hr x hx).1, zero_mul]
  · have e : upTo F s = Curve.ofFun ((fun x => G (t * x)) ∘ fun x => φ (s * x) / t) := by
      refine N5_2.ofFun_congr fun x hx => ?_
      show F (s * x) = G (t * (φ (s * x) / t))
      rw [mul_div_cancel₀ _ ht'.ne', h _ (scale_mem' hs hx)]
    rw [e]
    refine N5_2.ofFun_comp (upTo_cont ht hG)
      (fun x hx => ⟨div_nonneg (hr x hx).1 ht, (div_le_one ht').2 (hr x hx).2⟩) ?_ ?_ ?_ ?_
    · exact (hc.comp (by fun_prop) fun _ hx => scale_mem' hs hx).div_const _
    · intro x hx y hy hxy
      exact div_le_div_of_nonneg_right
        (hm (scale_mem' hs hx) (scale_mem' hs hy) (mul_le_mul_of_nonneg_left hxy hs)) ht
    · simp [hφ0]
    · simp only [mul_one, hφ1]
      exact div_self ht'.ne'

section Path

variable {F : ℝ → Sph} (hF : ContinuousOn F I)
include hF

/-- The clock of the path as a real function. -/
theorem clock_exists : ∃ φ : ℝ → ℝ, MonotoneOn φ I ∧ ContinuousOn φ I ∧ MapsTo φ I I ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    (∀ t ∈ I, ∃ s ∈ I, φ s = t) ∧ ∀ s ∈ I, (Curve.ofFun F).run (φ s) = F s := by
  obtain ⟨ψ, h1, h2, h3⟩ := N5_2Fin.exists_clock hF
  have hψ : Continuous ψ := h1.continuous_of_surjective h2
  have e : ∀ s (hs : s ∈ I), ((ψ (projIcc 0 1 zero_le_one s) : I) : ℝ) = ψ ⟨s, hs⟩ := fun s hs => by
    rw [projIcc_of_mem _ hs]
  have p0 : ψ 0 = 0 := by
    obtain ⟨u, hu⟩ := h2 0
    exact le_antisymm ((h1 (show (0 : I) ≤ u from u.2.1)).trans_eq hu) (ψ 0).2.1
  have p1 : ψ 1 = 1 := by
    obtain ⟨u, hu⟩ := h2 1
    exact le_antisymm (ψ 1).2.2 (hu.symm.trans_le (h1 (show u ≤ (1 : I) from u.2.2)))
  refine ⟨fun s => ψ (projIcc 0 1 zero_le_one s), ?_, ?_, fun s _ => (ψ _).2, ?_, ?_, ?_, ?_⟩
  · exact fun s _ t _ hst => h1 (monotone_projIcc _ hst)
  · exact (continuous_subtype_val.comp (hψ.comp continuous_projIcc)).continuousOn
  · exact (e 0 ⟨le_rfl, zero_le_one⟩).trans (congrArg Subtype.val p0)
  · exact (e 1 ⟨zero_le_one, le_rfl⟩).trans (congrArg Subtype.val p1)
  · intro t ht
    obtain ⟨u, hu⟩ := h2 ⟨t, ht⟩
    exact ⟨u, u.2, by beta_reduce; rw [e u u.2]; exact congrArg Subtype.val hu⟩
  · intro s hs
    beta_reduce
    rw [e s hs]
    exact h3 ⟨s, hs⟩

omit hF in
theorem part_clock {φ : ℝ → ℝ} (h1 : MonotoneOn φ I) (h2 : ContinuousOn φ I) (h3 : MapsTo φ I I)
    (h4 : φ 0 = 0) (h6 : ∀ s ∈ I, (Curve.ofFun F).run (φ s) = F s) {s : ℝ} (hs : s ∈ I) :
    (Curve.ofFun F).part 0 (φ s) = upTo F s := by
  have hI : Icc 0 s ⊆ I := Icc_subset_Icc_right hs.2
  have e : (Curve.ofFun F).part 0 (φ s) = upTo (Curve.ofFun F).run (φ s) :=
    N5_2.ofFun_congr fun x _ => by simp
  rw [e]
  refine (upTo_clock hs.1 h4 rfl (h1.mono hI) (h2.mono hI) ?_ fun x hx => (h6 x (hI hx)).symm).symm
  exact (N5_2Fin.continuousOn_run _).mono (Icc_subset_Icc_right (h3 hs).2)

/-- **The prefixes of a path.** -/
theorem prefix_iff {p : Curve} : p.Prefix (Curve.ofFun F) ↔ ∃ s ∈ I, p = upTo F s := by
  obtain ⟨φ, h1, h2, h3, h4, -, h5, h6⟩ := clock_exists hF
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := h5 t ht
    exact ⟨s, hs, part_clock h1 h2 h3 h4 h6 hs⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨φ s, h3 hs, part_clock h1 h2 h3 h4 h6 hs⟩

/-- **The path cut at a closed set.** -/
theorem through_spec {A : Set Sph} (hA : IsClosed A) : ∃ τ ∈ I, (∀ s ∈ I, s < τ → F s ∉ A) ∧
    (τ < 1 → F τ ∈ A) ∧ (Curve.ofFun F).through A = upTo F τ := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := clock_exists hF
  have key : ∀ τ ∈ I, (Curve.ofFun F).firstTime A = φ τ → (Curve.ofFun F).through A = upTo F τ :=
    fun τ hτ e => by
      unfold Curve.through
      rw [e]
      exact part_clock h1 h2 h3 h4 h6 hτ
  by_cases hne : (I ∩ F ⁻¹' A).Nonempty
  · have hc : IsCompact (I ∩ F ⁻¹' A) :=
      isCompact_Icc.of_isClosed_subset (hF.preimage_isClosed_of_isClosed isClosed_Icc hA) inter_subset_left
    obtain ⟨τ, hτ, hl⟩ := hc.exists_isLeast hne
    refine ⟨τ, hτ.1, fun s hs hst h => (hl ⟨hs, h⟩).not_gt hst, fun _ => hτ.2, key τ hτ.1 ?_⟩
    refine IsLeast.csInf_eq ⟨Or.inr ⟨h3 hτ.1, ?_⟩, ?_⟩
    · rw [h6 τ hτ.1]; exact hτ.2
    · rintro t (rfl | ⟨ht, h⟩)
      · exact (h3 hτ.1).2
      · obtain ⟨s, hs, rfl⟩ := h5 t ht
        rw [h6 s hs] at h
        exact h1 hτ.1 hs (hl ⟨hs, h⟩)
  · have h : ∀ s ∈ I, F s ∉ A := fun s hs hh => hne ⟨s, hs, hh⟩
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun s hs _ => h s hs, fun h => absurd h (lt_irrefl _),
      key 1 ⟨zero_le_one, le_rfl⟩ ?_⟩
    have e : {t ∈ I | (Curve.ofFun F).run t ∈ A} = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨s, hs, rfl⟩ := h5 t ht.1
      exact h s hs (h6 s hs ▸ ht.2)
    unfold Curve.firstTime
    rw [e, h4']
    simp

/-- **The image of a path.** -/
theorem map_path {g : Sph → Sph} (hg : ContinuousOn g (F '' I)) :
    (Curve.ofFun F).map g = Curve.ofFun (g ∘ F) := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := clock_exists hF
  have e : Curve.ofFun (g ∘ F) = Curve.ofFun ((g ∘ (Curve.ofFun F).run) ∘ φ) :=
    N5_2.ofFun_congr fun s hs => congrArg g (h6 s hs).symm
  rw [e]
  refine (N5_2.ofFun_comp (hg.comp (N5_2Fin.continuousOn_run _) ?_) h3 h2 h1 h4 h4').symm
  intro t ht
  obtain ⟨s, hs, rfl⟩ := h5 t ht
  exact ⟨s, hs, (h6 s hs).symm⟩

end Path

theorem map_upTo {F : ℝ → Sph} {s : ℝ} (hs : 0 ≤ s) (hF : ContinuousOn F (Icc 0 s)) {g : Sph → Sph}
    (hg : ContinuousOn g (F '' Icc 0 s)) : (upTo F s).map g = upTo (g ∘ F) s :=
  map_path (upTo_cont hs hF) (by rw [image_scale hs]; exact hg)

/-- A piece of a piece. -/
theorem prefix_upTo {F : ℝ → Sph} {s : ℝ} (hs : 0 ≤ s) (hF : ContinuousOn F (Icc 0 s)) {p : Curve} :
    p.Prefix (upTo F s) ↔ ∃ u ∈ Icc 0 s, p = upTo F u := by
  rw [upTo, prefix_iff (upTo_cont hs hF)]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨s * x, scale_mem' hs hx, N5_2.ofFun_congr fun y _ => by simp only [mul_assoc]⟩
  · rintro ⟨u, hu, rfl⟩
    rcases hs.eq_or_lt with rfl | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, N5_2.ofFun_congr fun y _ => by simp [le_antisymm hu.2 hu.1]⟩
    · exact ⟨u / s, ⟨div_nonneg hu.1 h.le, (div_le_one h).2 hu.2⟩, N5_2.ofFun_congr fun y _ => by
        beta_reduce
        rw [← mul_assoc, mul_div_cancel₀ u h.ne']⟩

end IGBlueprint.Lib.N11_1FinFin
