import IGBlueprint.Lib.PrintedP4OffNoRetraceStmt
import IGBlueprint.Lib.PrintedP5Carry

/-!
Theorem 1.9 of Imaginary Geometry IV, the line started off the singularity: the reduction of the statement that
it retraces no stretch of its own past.

A retraced stretch gives, by Baire, a common arc of the line with its past. The contact rule excludes that the arc
runs backwards, and a common arc which runs forwards is followed for ever. So either the line retraces no stretch,
or from some time on it stays on one compact stretch of itself.

The full statement `OffGraphNoRetraceStmt` is not proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N30_1Fin IGBlueprint.PrintedP5

namespace IGBlueprint.PrintedIV

/-- The inverse of an injective continuous map on a compact set is continuous on the image. -/
theorem continuousOn_invFunOn_compact {y : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K) (hc : ContinuousOn y K)
    (hi : InjOn y K) : ContinuousOn (invFunOn y K) (y '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨y '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at h1
    exact ⟨⟨x, ⟨hx, h1⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, -⟩
    refine ⟨?_, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx]
    exact hxC

/-- A locally injective path which on `[α, β]` takes only values it has taken before `α` runs along its past:
either forwards from an earlier time, or backwards. -/
theorem common_arc_of_covered {y : ℝ → ℂ} (hy : Continuous y) (hloc : ∀ s, LocArc y s) {α β : ℝ} (hab : α < β)
    (hcov : ∀ t ∈ Icc α β, ∃ w < α, y w = y t) :
    (∃ s r u : ℝ, s < r ∧ r ≤ β ∧ s < u ∧ u ≤ α ∧ ∃ τ : ℝ → ℝ, τ s = r ∧ Fol y y s u τ ∧ ∀ x ∈ Icc s u, τ x ≤ β) ∨
      ∃ s r : ℝ, Co y (neg y) s (-r) := by
  choose d hd hdc hdi using hloc
  set K : ℝ → Set ℝ := fun w => Icc (w - d w) (w + d w) ∩ Iic α with hKdef
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun w : ℝ => Ioo (w - d w) (w + d w))
    (fun _ => isOpen_Ioo)
  have hKc : ∀ w, IsCompact (K w) := fun w => isCompact_Icc.inter_right isClosed_Iic
  have hKy : ∀ w, ContinuousOn y (K w) := fun w => hy.continuousOn
  have hKi : ∀ w, InjOn y (K w) := fun w => (hdi w).mono inter_subset_left
  -- Baire: one compact piece of the past covers a stretch
  have : Countable T := hT.to_subtype
  set F : T → Set ℝ := fun w => Icc α β ∩ y ⁻¹' (y '' K w) with hF
  have hFc : ∀ w, IsClosed (F w) := fun w =>
    isClosed_Icc.inter (((hKc w).image_of_continuousOn (hKy w)).isClosed.preimage hy)
  have hsub : Ioo α β ⊆ ⋃ w, F w := fun t ht => by
    obtain ⟨w, hw, he⟩ := hcov t (Ioo_subset_Icc_self ht)
    have : w ∈ ⋃ i, Ioo (i - d i) (i + d i) :=
      mem_iUnion.2 ⟨w, by constructor <;> linarith [hd w]⟩
    rw [← hTU] at this
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 this
    exact mem_iUnion.2 ⟨⟨i, hi⟩, Ioo_subset_Icc_self ht, w, ⟨Ioo_subset_Icc_self hwi, hw.le⟩, he⟩
  obtain ⟨x, hxU, hxI⟩ := (dense_iUnion_interior_of_closed
    (f := fun o : Option T => o.elim (Ioo α β)ᶜ F) (fun o => by
      cases o with
      | none => exact isOpen_Ioo.isClosed_compl
      | some w => exact hFc w) (by
      refine eq_univ_of_forall fun t => ?_
      by_cases ht : t ∈ Ioo α β
      · obtain ⟨w, hw⟩ := mem_iUnion.1 (hsub ht)
        exact mem_iUnion.2 ⟨some w, hw⟩
      · exact mem_iUnion.2 ⟨none, ht⟩)).inter_open_nonempty (Ioo α β) isOpen_Ioo (nonempty_Ioo.2 hab)
  obtain ⟨o, ho⟩ := mem_iUnion.1 hxI
  cases o with
  | none => exact absurd hxU (interior_subset ho)
  | some w =>
    obtain ⟨e, he, heF⟩ := Metric.isOpen_iff.1 isOpen_interior x ho
    set δ := min e (d x) / 2 with hδ
    have hδ0 : 0 < δ := by have := lt_min he (hd x); linarith
    set c := x - δ with hc'
    set c' := x + δ with hc''
    have hcc : c < c' := by linarith
    have hIF : ∀ t ∈ Icc c c', t ∈ F w := fun t ht => by
      refine interior_subset (heF ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left e (d x)
      constructor <;> linarith [ht.1, ht.2]
    have hinj : InjOn y (Icc c c') := (hdi x).mono fun t ht => by
      have := min_le_right e (d x)
      constructor <;> linarith [ht.1, ht.2, hd x]
    set σ : ℝ → ℝ := fun t => invFunOn y (K w) (y t) with hσ
    have hσK : ∀ t ∈ Icc c c', σ t ∈ K w ∧ y (σ t) = y t := fun t ht =>
      ⟨invFunOn_mem (hIF t ht).2, invFunOn_eq (hIF t ht).2⟩
    have hσc : ContinuousOn σ (Icc c c') :=
      (continuousOn_invFunOn_compact (hKc w) (hKy w) (hKi w)).comp hy.continuousOn fun t ht => (hIF t ht).2
    have hσi : InjOn σ (Icc c c') := fun a ha b hb h =>
      hinj ha hb (by rw [← (hσK a ha).2, ← (hσK b hb).2, h])
    have hmc : c ∈ Icc c c' := left_mem_Icc.2 hcc.le
    have hmc' : c' ∈ Icc c c' := right_mem_Icc.2 hcc.le
    have hcI : α ≤ c ∧ c' ≤ β := ⟨(hIF c hmc).1.1, (hIF c' hmc').1.2⟩
    have hca : σ c < c := by
      have h1 : σ c ≤ α := (hσK c hmc).1.2
      refine lt_of_le_of_ne (h1.trans hcI.1) fun h => ?_
      have hce : c = α := le_antisymm (h ▸ h1) hcI.1
      obtain ⟨v, hv, hve⟩ := hcov c ⟨hcI.1, hcc.le.trans hcI.2⟩
      -- the left end can be moved off `α`
      exact absurd hxU.1 (not_lt.2 (by
        have h2 := (hIF c hmc).1.1
        have h3 : x - min e (d x) / 2 = α := by rw [← hδ, ← hc', hce]
        have h4 := heF (show x - 3 * δ / 2 ∈ Metric.ball x e by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have := min_le_left e (d x)
          constructor <;> linarith)
        have h5 := (interior_subset h4 : x - 3 * δ / 2 ∈ F w).1.1
        linarith))
    rcases hσc.strictMonoOn_of_injOn_Icc' hcc.le hσi with hm | hm
    · -- forwards
      refine Or.inl ⟨σ c, c, σ c', hca, hcc.le.trans hcI.2, hm hmc hmc' hcc, (hσK c' hmc').1.2, ?_⟩
      have himg : Icc (σ c) (σ c') ⊆ σ '' Icc c c' := intermediate_value_Icc hcc.le hσc
      set τ : ℝ → ℝ := fun z => invFunOn y (Icc c c') (y z) with hτ
      have hτσ : ∀ t ∈ Icc c c', τ (σ t) = t := fun t ht => by
        show invFunOn y (Icc c c') (y (σ t)) = t
        rw [(hσK t ht).2]
        exact hinj.leftInvOn_invFunOn ht
      have hτc : ContinuousOn τ (Icc (σ c) (σ c')) := by
        refine (continuousOn_invFunOn_compact isCompact_Icc hy.continuousOn hinj).comp hy.continuousOn
          fun z hz => ?_
        obtain ⟨t, ht, rfl⟩ := himg hz
        exact ⟨t, ht, ((hσK t ht).2).symm⟩
      refine ⟨τ, hτσ c hmc, ⟨hτc, fun a ha b hb hab' => ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
      · obtain ⟨s, hs, rfl⟩ := himg ha
        obtain ⟨t, ht, rfl⟩ := himg hb
        rw [hτσ s hs, hτσ t ht]
        exact (hm.lt_iff_lt hs ht).1 hab'
      · obtain ⟨t, ht, rfl⟩ := himg hz
        rw [hτσ t ht, (hσK t ht).2]
      · obtain ⟨t, ht, rfl⟩ := himg hz
        rw [hτσ t ht]
        exact ht.2.trans hcI.2
    · -- backwards
      refine Or.inr ⟨c, σ c, c', hcc, fun t => -σ t, rfl, hσc.neg, fun a ha b hb h => neg_lt_neg (hm ha hb h),
        fun t ht => ?_⟩
      show y (- -σ t) = y t
      rw [neg_neg]
      exact (hσK t ht).2

/-- **The reduction.** The line started off the singularity retraces no stretch of its past, unless from some time
on it stays on one compact stretch of itself. -/
theorem ae_noRetrace_or_stays (b : Background) (p : Seed) (u : ℂ) (v : ℝ) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, NoRetrace (offGraph b p u v h).passage ∨ ∃ a c : ℝ, 0 < a ∧ a < c ∧
      ∀ t ≥ c, (offGraph b p u v h).passage.pos t ∈ (offGraph b p u v h).passage.pos '' Icc a c := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 h28 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hf.2
  filter_upwards [ae_line (Or.inl hb) hp hf hG hF (div_mul_cancel₀ v hσ) hu] with h hh
  obtain ⟨-, -, hz⟩ := hh
  set L := offGraph b p u v h with hL
  by_cases hn : NoRetrace L.passage
  · exact Or.inl hn
  right
  simp only [NoRetrace, not_forall, not_not] at hn
  obtain ⟨s₁, s₂, h12, hI, hcov⟩ := hn
  have hs1 : 0 < s₁ := hI (left_mem_Icc.2 h12.le)
  have hs2 : 0 < s₂ := hs1.trans h12
  have hpos : ∀ t, L.passage.pos t = Complex.exp (L.u t) := fun _ => rfl
  obtain ⟨z, hr, -, hzu⟩ := hz s₂ hs2
  have hex : ∀ s, Real.exp s ≤ s₂ → ex z s = L.passage.pos (Real.exp s) := fun s hs => by
    rw [hpos, ← hzu s hs]
    rfl
  have hab : Real.log s₁ < Real.log s₂ := Real.log_lt_log hs1 h12
  have hcov' : ∀ t ∈ Icc (Real.log s₁) (Real.log s₂), ∃ w < Real.log s₁, ex z w = ex z t := by
    intro t ht
    have ht1 : s₁ ≤ Real.exp t := by
      calc s₁ = Real.exp (Real.log s₁) := (Real.exp_log hs1).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 ht.1
    have ht2 : Real.exp t ≤ s₂ := by
      calc Real.exp t ≤ Real.exp (Real.log s₂) := Real.exp_le_exp.2 ht.2
        _ = s₂ := Real.exp_log hs2
    obtain ⟨w, ⟨hwI, hw⟩, he⟩ := hcov ⟨Real.exp t, ⟨ht1, ht2⟩, rfl⟩
    have hw0 : 0 < w := hwI
    have hww : Real.exp (Real.log w) = w := Real.exp_log hw0
    refine ⟨Real.log w, Real.log_lt_log hw0 hw, ?_⟩
    rw [hex _ (by rw [hww]; exact (mem_Iio.1 hw).le.trans h12.le), hex t ht2, hww]
    exact he
  rcases common_arc_of_covered hr.cont_ex hr.arc hab hcov' with
    ⟨s, r, U, hsr, hrb, hsU, hUa, τ, hτs, hτ, hτb⟩ | ⟨s, r, hco⟩
  swap
  · exact absurd hco (hr.norev s r)
  refine ⟨Real.exp s, Real.exp r, Real.exp_pos _, Real.exp_lt_exp.2 hsr, fun t ht => ?_⟩
  have ht0 : 0 < t := (Real.exp_pos r).trans_le ht
  have hle : ∀ x, x ≤ Real.log s₂ → Real.exp x ≤ s₂ := fun x hx =>
    (Real.exp_le_exp.2 hx).trans_eq (Real.exp_log hs2)
  obtain ⟨z', hr', -, hzu'⟩ := hz (max t s₂) (hs2.trans_le (le_max_right _ _))
  have hex' : ∀ x, Real.exp x ≤ max t s₂ → ex z' x = L.passage.pos (Real.exp x) := fun x hx => by
    rw [hpos, ← hzu' x hx]
    rfl
  have hsame : ∀ x, x ≤ Real.log s₂ → ex z' x = ex z x := fun x hx => by
    rw [hex' x ((hle x hx).trans (le_max_right _ _)), hex x (hle x hx)]
  have hco : Co (ex z') (ex z') s r := by
    refine ⟨U, hsU, τ, hτs, hτ.cont, hτ.mono, fun x hx => ?_⟩
    have hx1 : x ≤ Real.log s₂ := hx.2.trans (hUa.trans hab.le)
    rw [hsame x hx1, hsame (τ x) (hτb x hx)]
    exact hτ.pos x hx
  have hrp : r ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 ht
  obtain ⟨q, hq, hqe⟩ := hr'.back hsr hco hrp
  refine ⟨Real.exp q, ⟨Real.exp_le_exp.2 hq.1, (Real.exp_lt_exp.2 hq.2).le⟩, ?_⟩
  have hq2 : q ≤ Real.log s₂ := hq.2.le.trans hrb
  rw [← hex' q ((hle q hq2).trans (le_max_right _ _)), hqe,
    hex' _ (by rw [Real.exp_log ht0]; exact le_max_left _ _), Real.exp_log ht0]

end IGBlueprint.PrintedIV
