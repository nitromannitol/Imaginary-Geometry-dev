import IGBlueprint.Lib.N40_4FinTil

/-!
# Node 40.4: the tail of a crossing is a crossing in the chart of its past

`Cut.exists_tail`: the path `Z'` on `I ∩ Ioi τ`. `Tl`: the relation of the hydrodynamic charts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open InteractingSLE.Sec7 (shiftNN)
open QuantumZipper (logDerivFwd)

variable {I : Set ℝ} {Z Z' : ℝ → ℂ} {W : ℝ≥0 → ℝ} {τ s s' : ℝ} {a : Stage} {t T T' : ℝ≥0}

/-- The charts of the path `X` at `s` and of its tail `X'` at `s'`: `F` is the chart of the past of the tail, `B` the
derivative argument of the mapping-out function of this past, and `d` the shift. -/
structure Tl (X : HalfPath) (s : ℝ≥0) (X' : HalfPath) (s' : ℝ≥0) (F : ℂ → ℂ) (B : ℂ → ℝ) (d : ℝ) : Prop where
  fi : ∀ y ∈ H, Fi X s (y + d) = F (Fi X' s' y)
  al : ∀ y ∈ H, al X s (y + d) = al X' s' y + B (Fi X' s' y)

theorem run_track (R : Run I Z) (hs : s ∈ I) :
    (runPath I Z).η '' Icc 0 (ck I Z s).toNNReal = insert 0 (Z '' (I ∩ Iic s)) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases eq_or_lt_of_le (zero_le (a := q)) with h | h
    · rw [← h, run_zero]; exact Or.inl rfl
    · refine Or.inr ⟨kp I Z q, ⟨kp_mem R h, (kp_le R h hs).2 ?_⟩, (run_eq h).symm⟩
      have := NNReal.coe_le_coe.2 hq.2
      rwa [Real.coe_toNNReal _ (ck_pos R hs).le] at this
  · rintro (rfl | ⟨r, ⟨hr, hrs⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le⟩, run_zero⟩
    · exact ⟨_, ⟨zero_le, ckn_le R hr hs hrs⟩, run_ck R hr⟩

/-- The tail of the path in the chart of its past. -/
structure Tail (I : Set ℝ) (Z : ℝ → ℂ) (W : ℝ≥0 → ℝ) (τ : ℝ) (a : Stage) (t : ℝ≥0) (Z' : ℝ → ℂ) : Prop where
  im : ∀ s ∈ I ∩ Ioi τ, 0 ≤ (Z' s).im
  zip : ∀ s ∈ I ∩ Ioi τ, a.zipChart t (pt (Z' s)) = pt (Z s)
  loc : ∀ s₁ ∈ I ∩ Ioi τ, ∀ c e : Stage, Pc I Z W t (ck I Z s₁).toNNReal c e → ∀ s ∈ I ∩ Ioi τ, s ≤ s₁ → Z' s = e.η (cc I Z s - t)

section
variable (h : Cut I Z W τ a t)
include h

theorem Cut.tail : ∃ Z', Tail I Z W τ a t Z' := by
  choose c e hp using h.pc
  have hs := fun s (hs : s ∈ I ∩ Ioi τ) => ckn_le h.run h.mem hs.1 (le_of_lt hs.2)
  refine ⟨fun s => (e (ck I Z s).toNNReal).η (cc I Z s - t), fun s hs' => ?_, fun s hs' => h.zip (hp _) hs'.1 hs'.2 le_rfl,
    fun s₁ hs₁ c' e' h' s hs' hss => ?_⟩
  · exact (hp _).ge.1.2.1 _ (by rw [(hp _).ge.2.1]; exact le_top)
  · have hle : t ≤ cc I Z s := h.eq ▸ (cc_lt h.run h.mem hs'.1 hs'.2).le
    exact h.cons (hp _) h' (hs s hs') (ckn_le h.run hs'.1 hs₁.1 hss) _ (by rw [add_tsub_cancel_of_le hle]; rfl)

variable (H' : Tail I Z W τ a t Z')
include H'

theorem Tail.cl (hs : s ∈ I ∩ Ioi τ) : pt (Z' s) ∈ closure half := StrongMarkov.pt_mem_closure_half' (H'.im s hs)

theorem Tail.ne (hs : s ∈ I ∩ Ioi τ) : Z' s ≠ 0 := by
  intro h0
  have h1 := H'.zip s hs
  obtain ⟨c, e, hp⟩ := h.pc (ck I Z s).toNNReal
  have h2 := (h.base (ckn_le h.run h.mem hs.1 (le_of_lt hs.2)) hp.rd).2.2
  have h3 := hp.η 0
  rw [good_zero hp.ge, add_zero] at h3
  have h4 := trace_of_driver (t := t) h.good hp.rd.good (fun r hr => by
    have := (h.base (ckn_le h.run h.mem hs.1 (le_of_lt hs.2)) hp.rd).2.1 (x := r) ⟨r.2, by exact_mod_cast hr.le⟩
    simpa [Drive.realDriver] using this) t le_rfl
  rw [h0, h2 (StrongMarkov.pt_mem_closure_half' (by simp)), ← h3, ← h4, h.tip] at h1
  exact hs.2.ne (h.run.inj h.mem hs.1 (OnePoint.coe_injective h1))

theorem Tail.up (hs : s ∈ I ∩ Ioi τ) (hZ : Z s ∈ H) : Z' s ∈ H := by
  refine lt_of_le_of_ne (H'.im s hs) fun h0 => ?_
  have hv := run_valid h.run
  have e1 : Z' s = ((Z' s).re : ℂ) := Complex.ext rfl (by simpa using h0.symm)
  have h1 := H'.zip s hs
  rw [e1, h.zip_fi] at h1
  have h2 := OnePoint.coe_injective h1
  rcases (Fi_bdry hv (t := (ck I Z τ).toNNReal) ((Z' s).re + W (ck I Z τ).toNNReal)).2.2 with h3 | h3
  · have h4 : (Z s).im = 0 := by
      rw [← h2]; push_cast at h3 ⊢; exact h3
    exact absurd h4 (ne_of_gt hZ)
  · obtain ⟨q, hq, h4⟩ := h3
    push_cast at h4
    rw [h2, ← run_ck h.run hs.1] at h4
    exact absurd (run_inj h.run h4 ▸ hq.2) (not_le.2 (ckn_lt h.run h.mem hs.1 hs.2))

omit H' in
/-- The chart of the past is bounded on bounded sets. -/
theorem Cut.bdd (R : ℝ) : ∃ R', ∀ z w : ℂ, 0 ≤ z.im → ‖z‖ ≤ R → a.zipChart t (pt z) = pt w → ‖w‖ ≤ R' := by
  set K : Set ℂ := closedBall 0 R ∩ {z | 0 ≤ z.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have h1 : IsCompact ((fun z : ℂ => a.zipChart t (pt z)) '' K) :=
    hKc.image_of_continuousOn ((N8_2Fin.zip_facts h.good h.pos).1.comp OnePoint.continuous_coe.continuousOn fun z hz =>
      StrongMarkov.pt_mem_closure_half' hz.2)
  have h2 : IsCompact ((OnePoint.some : ℂ → Sph) ⁻¹' ((fun z : ℂ => a.zipChart t (pt z)) '' K)) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff ?_).2 h1
    rintro _ ⟨z, hz, rfl⟩
    rcases eq_or_lt_of_le (show 0 ≤ z.im from hz.2) with h0 | h0
    · have e1 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0.symm)
      beta_reduce
      rw [e1, h.zip_fi]; exact ⟨_, rfl⟩
    · exact ⟨_, ((Classical.epsilon_spec (N6_3.ext_unzip h.good.2.2.1.1 h.good.2.2.2 h.good.1 h.good.2.1 h.pos)).2 z h0).symm⟩
  obtain ⟨R', hR'⟩ := h2.isBounded.exists_norm_le
  exact ⟨R', fun z w hz hzR he => hR' w ⟨z, ⟨by simpa using hzR, hz⟩, he⟩⟩

theorem Tail.run : Run (I ∩ Ioi τ) Z' := by
  have hτ : t = cc I Z τ := h.eq
  have hle : ∀ s ∈ I ∩ Ioi τ, t < cc I Z s := fun s hs => hτ ▸ cc_lt h.run h.mem hs.1 hs.2
  obtain ⟨s₂, hs₂⟩ : ∃ s, s ∈ I ∩ Ioi τ := by
    obtain ⟨u, hu, h2⟩ := exists_Ico_subset_of_mem_nhds (h.run.op.mem_nhds h.mem) ⟨τ + 1, lt_add_one τ⟩
    exact ⟨(τ + u) / 2, h2 ⟨by linarith, by linarith⟩, show τ < (τ + u) / 2 by linarith⟩
  refine ⟨h.run.op.inter isOpen_Ioi, ⟨s₂, hs₂⟩, h.run.conn.inter ordConnected_Ioi, fun s hs => ?_, fun s hs s' hs' e => ?_, fun ε hε => ?_,
    fun R => ?_, fun s hs => ⟨N29_7Fin.H_mem_closure (H'.im s hs), Tail.ne h H' hs⟩, fun s s' hss hI => ?_⟩
  · obtain ⟨u, hu, h2⟩ := exists_Ico_subset_of_mem_nhds (h.run.op.mem_nhds hs.1) ⟨s + 1, lt_add_one s⟩
    set s₁ := (s + u) / 2 with h1
    have hs₁ : s₁ ∈ I ∩ Ioi τ := ⟨h2 ⟨by linarith, by linarith⟩, show τ < s₁ from (show τ < s from hs.2).trans (by linarith)⟩
    obtain ⟨c, e, hp⟩ := h.pc (ck I Z s₁).toNNReal
    have hc : ContinuousWithinAt (fun r => e.η (cc I Z r - t)) (I ∩ Ioi τ) s :=
      (good_cont hp.ge).continuousAt.comp_continuousWithinAt
        (((cc_cont h.run) s hs.1).mono inter_subset_left |>.sub continuousWithinAt_const)
    refine hc.congr_of_eventuallyEq ?_ (H'.loc s₁ hs₁ c e hp s hs (by linarith))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s < s₁ by linarith))] with r hr hr'
    exact H'.loc s₁ hs₁ c e hp r hr (le_of_lt hr')
  · have h1 := H'.zip s hs
    rw [e, H'.zip s' hs'] at h1
    exact (h.run.inj hs'.1 hs.1 (OnePoint.coe_injective h1)).symm
  · obtain ⟨c, e, hp⟩ := h.pc (ck I Z s₂).toNNReal
    have h1 : ContinuousWithinAt (fun r => ‖e.η (cc I Z r - t)‖) I τ :=
      ((good_cont hp.ge).continuousAt.comp_continuousWithinAt (((cc_cont h.run) τ h.mem).sub continuousWithinAt_const)).norm
    have h2 : ‖e.η (cc I Z τ - t)‖ < ε := by rw [← hτ, tsub_self, good_zero hp.ge, norm_zero]; exact hε
    have h3 := h1.tendsto.eventually_lt_const h2
    rw [h.run.op.nhdsWithin_eq h.mem] at h3
    obtain ⟨u, hu, h4⟩ := exists_Ico_subset_of_mem_nhds h3 ⟨τ + 1, lt_add_one τ⟩
    set s₁ := min ((τ + u) / 2) s₂ with hs₁
    have h5 : τ < s₁ := lt_min (by linarith) hs₂.2
    refine ⟨s₁, ⟨h.run.conn.out h.mem hs₂.1 ⟨h5.le, min_le_right _ _⟩, h5⟩, fun r hr hrs => ?_⟩
    rw [H'.loc s₂ hs₂ c e hp r hr (hrs.trans (min_le_right _ _))]
    exact h4 ⟨le_of_lt hr.2, (hrs.trans (min_le_left _ _)).trans_lt (by linarith)⟩
  · obtain ⟨R', hR'⟩ := h.bdd R
    obtain ⟨s, hs, h1⟩ := h.run.far R'
    refine ⟨max s s₂, ?_, fun r hr hrs => ?_⟩
    · rcases max_choice s s₂ with h2 | h2 <;> rw [h2]
      · exact ⟨hs, lt_of_lt_of_le hs₂.2 (h2 ▸ le_max_right s s₂)⟩
      · exact hs₂
    · by_contra h3
      exact absurd (hR' (Z' r) (Z r) (H'.im r hr) (not_lt.1 h3) (H'.zip r hr)) (not_le.2 (h1 r hr.1 ((le_max_left _ _).trans hrs)))
  · obtain ⟨r, hr, h1⟩ := h.run.dense s s' hss fun x hx => (hI hx).1
    exact ⟨r, hr, Tail.up h H' (hI ⟨hr.1.le, hr.2.le⟩) h1⟩

end

end IGBlueprint.Lib.N40_4Fin
