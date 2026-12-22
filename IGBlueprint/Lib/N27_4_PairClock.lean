import IGBlueprint.Lib.N27_4_ArcClock
import IGBlueprint.Lib.N27_4_SubPassage
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4_NestSpec
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 27.4: two gate lines and their visible initial parts

Caps, coverage, side, height and order found on the visible initial parts hold for the gate lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- `a'` and `b'` are the visible initial parts of `a` and `b`, with clocks `φ₁` and `φ₂`. -/
structure PairClock {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col)
    (a' b' a b : Passage) (φ₁ φ₂ : ℝ → ℝ) : Prop where
  first : ∃ ψ T, MonoSubPassage a' a φ₁ ψ T ∧ ∀ s < (1 : ℝ),
    (∀ u ∈ Ioc (0 : ℝ) s, a.pos u - (g.x : ℂ) ∈ points p.nx.toNest.inner.inside) → s < T
  second : ∃ ψ T, MonoSubPassage b' b φ₂ ψ T ∧ ∀ s < (1 : ℝ),
    (∀ u ∈ Ioc (0 : ℝ) s, b.pos u - (g.y : ℂ) ∈ points p.ny.toNest.inner.inside) → s < T
  contA : ContinuousOn a.pos (Ico 0 1)
  contB : ContinuousOn b.pos (Ico 0 1)
  injB : InjOn b.pos (Ico 0 1)
  noSub : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
    ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1

/-- The order clauses of 27.4 at the contacts captured by the corridor `p`. -/
def CapturedOrder {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col) (a b : Passage)
    (k : ℝ) (e : Side) (d : ℝ) (K : ℕ → Set ℂ) : Prop :=
  (∀ q ∈ a.gateContacts b, p.captures a b q →
    a.onSide b q.1 q.2 e ∧ a.signed b k q.1 q.2 e d ∧ a.noCommonNear b q.1 q.2 ∧
    (∀ n, ¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n))) ∧
  (∀ q₁ ∈ a.gateContacts b, ∀ q₂ ∈ a.gateContacts b,
    p.captures a b q₁ → p.captures a b q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))

theorem MonoSubPassage.exists_time {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : 0 < s) (hsT : s < T) :
    ∃ s' ∈ Ioo (0 : ℝ) 1, φ s' = s := by
  have hsm : s ∈ Icc 0 T := ⟨hs.le, hsT.le⟩
  have h0 : ψ 0 = 0 := by
    have h1 := h.hψφ 0 ⟨le_rfl, zero_le_one⟩
    rwa [h.hφ0] at h1
  have h1 : ψ T = 1 := by
    have h2 := h.hψφ 1 ⟨zero_le_one, le_rfl⟩
    rwa [h.hφ1] at h2
  exact ⟨ψ s, ⟨h0.ge.trans_lt (h.hψ_mono ⟨le_rfl, h.hT.1.le⟩ hsm hs),
    (h.hψ_mono hsm ⟨h.hT.1.le, le_rfl⟩ hsT).trans_le h1.le⟩, h.hφψ s hsm⟩

variable {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col} {a' b' a b : Passage}
  {φ₁ φ₂ : ℝ → ℝ} {e : Side}

/-- A captured contact of the full lines is a captured contact of the visible parts. -/
theorem PairClock.pull (C : PairClock p a' b' a b φ₁ φ₂) {q : ℝ × ℝ}
    (hq : q ∈ a.gateContacts b) (hcap : p.captures a b q) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, q = (φ₁ s, φ₂ t) ∧
      (s, t) ∈ a'.gateContacts b' ∧ p.captures a' b' (s, t) := by
  obtain ⟨ψ₁, T₁, M₁, E₁⟩ := C.first
  obtain ⟨ψ₂, T₂, M₂, E₂⟩ := C.second
  obtain ⟨s₀, t₀⟩ := q
  have hq1 : a.gateArc s₀ := hq.1
  have hq2 : b.gateArc t₀ := hq.2.1
  have hq3 : a.pos s₀ = b.pos t₀ := hq.2.2
  have hc1 : ∀ u ∈ Ioc (0 : ℝ) s₀, a.pos u - (g.x : ℂ) ∈ points p.nx.toNest.inner.inside := hcap.1
  have hc2 : ∀ u ∈ Ioc (0 : ℝ) t₀, b.pos u - (g.y : ℂ) ∈ points p.ny.toNest.inner.inside := hcap.2
  obtain ⟨s, hs, rfl⟩ := M₁.exists_time hq1.1 (E₁ _ hq1.2.1 hc1)
  obtain ⟨t, ht, rfl⟩ := M₂.exists_time hq2.1 (E₂ _ hq2.2.1 hc2)
  have h0m : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hsm : s ∈ unitInterval := ⟨hs.1.le, hs.2.le⟩
  have htm : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  refine ⟨s, hs, t, ht, rfl, ⟨(M₁.gateArc_iff hs.1.le hs.2).2 hq1,
    (M₂.gateArc_iff ht.1.le ht.2).2 hq2, ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
  · change a'.pos s = b'.pos t
    rw [M₁.hpos s hsm, M₂.hpos t htm]
    exact hq3
  · have hus : u ≤ s := hu.2
    have hum : u ∈ unitInterval := ⟨hu.1.le, hus.trans hs.2.le⟩
    have h1 := M₁.hφ_mono h0m hum hu.1
    rw [M₁.hφ0] at h1
    rw [M₁.hpos u hum]
    exact hc1 _ ⟨h1, M₁.hφ_mono.monotoneOn hum hsm hus⟩
  · have hus : u ≤ t := hu.2
    have hum : u ∈ unitInterval := ⟨hu.1.le, hus.trans ht.2.le⟩
    have h1 := M₂.hφ_mono h0m hum hu.1
    rw [M₂.hφ0] at h1
    rw [M₂.hpos u hum]
    exact hc2 _ ⟨h1, M₂.hφ_mono.monotoneOn hum htm hus⟩

theorem PairClock.valid (C : PairClock p a' b' a b φ₁ φ₂) {R : RecordCap}
    (h : R.valid e a' b') : (R.reparamTimes φ₁ φ₂).valid e a b := by
  obtain ⟨ψ₁, T₁, M₁, -⟩ := C.first
  obtain ⟨ψ₂, T₂, M₂, -⟩ := C.second
  exact M₁.recordCap_valid_reparam M₂ R h

theorem PairClock.covers (C : PairClock p a' b' a b φ₁ φ₂) {κ : Type} {B : κ → Prop}
    {R : κ → RecordCap} (hv : ∀ j, B j → (R j).valid e a' b')
    (hc : ∀ q ∈ a'.gateContacts b', p.captures a' b' q → ∃ j, B j ∧ (R j).covers a' b' q.1 q.2) :
    ∀ q ∈ a.gateContacts b, p.captures a b q →
      ∃ j, B j ∧ ((R j).reparamTimes φ₁ φ₂).covers a b q.1 q.2 := by
  intro q hq hcap
  obtain ⟨s, hs, t, ht, rfl, hq', hcap'⟩ := C.pull hq hcap
  obtain ⟨j, hj, hR⟩ := hc _ hq' hcap'
  obtain ⟨ψ₁, T₁, M₁, -⟩ := C.first
  obtain ⟨ψ₂, T₂, M₂, -⟩ := C.second
  obtain ⟨-, -, ho, hf, hi, -⟩ := hv j hj
  exact ⟨j, hj, M₁.recordCap_covers_reparam M₂ (R j) ⟨ho.1.le, ho.2.1.le⟩ hi.1.le
    ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ ⟨hf.1.le, hf.2.1.le⟩ hR⟩

theorem PairClock.order (C : PairClock p a' b' a b φ₁ φ₂) {k d : ℝ} {K : ℕ → Set ℂ}
    (h : CapturedOrder p a' b' k e d K) : CapturedOrder p a b k e d K := by
  obtain ⟨ψ₁, T₁, M₁, -⟩ := id C.first
  obtain ⟨ψ₂, T₂, M₂, -⟩ := id C.second
  obtain ⟨hA, hB⟩ := h
  refine ⟨fun q hq hcap => ?_, fun q₁ hq₁ q₂ hq₂ hc₁ hc₂ => ?_⟩
  · obtain ⟨s, hs, t, ht, rfl, hq', hcap'⟩ := C.pull hq hcap
    obtain ⟨h1, h2, -, h4⟩ := hA _ hq' hcap'
    exact ⟨(M₁.onSide_iff M₂ hs ht).1 h1, (M₁.signed_iff M₂ hs ht).1 h2,
      M₁.noCommonNear_of_noCommonSubarc M₂ (C.contA.mono Ioo_subset_Ico_self) C.contB C.injB hs ht
        C.noSub, fun n => ⟨fun hr => (h4 n).1 ((M₁.returning_iff hs).2 hr),
          fun hr => (h4 n).2 ((M₂.returning_iff ht).2 hr)⟩⟩
  · obtain ⟨s₁, hs₁, t₁, ht₁, rfl, hq₁', hc₁'⟩ := C.pull hq₁ hc₁
    obtain ⟨s₂, hs₂, t₂, ht₂, rfl, hq₂', hc₂'⟩ := C.pull hq₂ hc₂
    have h3 : s₁ ≤ s₂ ↔ t₁ ≤ t₂ := hB _ hq₁' _ hq₂' hc₁' hc₂'
    have h1 : φ₁ s₁ ≤ φ₁ s₂ ↔ s₁ ≤ s₂ :=
      M₁.hφ_mono.le_iff_le ⟨hs₁.1.le, hs₁.2.le⟩ ⟨hs₂.1.le, hs₂.2.le⟩
    have h2 : φ₂ t₁ ≤ φ₂ t₂ ↔ t₁ ≤ t₂ :=
      M₂.hφ_mono.le_iff_le ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩
    exact h1.trans (h3.trans h2.symm)

theorem PairClock.segment_eq (C : PairClock p a' b' a b φ₁ φ₂) {R : RecordCap}
    (hv : R.valid e a' b') : (R.reparamTimes φ₁ φ₂).segment b = R.segment b' := by
  obtain ⟨ψ₂, T₂, M₂, -⟩ := id C.second
  have h := continuousOn_segment (C.valid hv) C.contB
  obtain ⟨-, -, -, hf, hi, -⟩ := hv
  exact M₂.recordCap_segment_reparam R hi.1.le hf.2.1.le hi.2 h

/-- A pullback into `V` reads only the restriction of the field to `V`. -/
theorem coordField_restrict {U V W : Window} (hVU : V ≤ U) {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W))
    (hm : MapsTo f (points W) (points V)) (ha : ContinuousOn α (points W)) (σ c : ℝ) (h : Fld U) :
    coordField W f α σ (shift (restrictField V h) c) = coordField W f α σ (shift h c) := by
  have h1 : shift (restrictField V h) c = pullAdd V id (fun _ => 0) (shift h c) := by
    rw [N21_2.pullAdd_shift_window differentiableOn_id (injOn_id _) hVU continuousOn_const,
      N21_2.pullAdd_id_restrict hVU]
  have hβ : ContinuousOn (fun z => -σ * α z) (points W) := continuousOn_const.mul ha
  unfold coordField
  rw [h1, N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hVU continuousOn_const
    hd hi hm hβ]
  simp only [Function.id_comp, zero_add]

theorem recordCap_field_restrict {V : Window} (hV : V ≤ hWin) {R : RecordCap}
    (hv : R.valid e a b) (hm : MapsTo R.chart.f (points (hCap 2)) (points V)) (k θ : ℝ)
    (h : HField) :
    coordField (hCap 2) R.chart.f R.arg (chi k) (shift (restrictField V h) (θ * chi k)) =
      R.field k θ h := by
  obtain ⟨hr, hl, -, -, -, ⟨x, y, hreal, -⟩, -⟩ := hv
  obtain ⟨-, -, hi, hd, -⟩ := hreal
  have hP : points (hCap 2) ⊆ halfDisk R.chart.r := fun z hz => by
    rw [hr]
    exact mem_points_hCap.1 hz
  exact coordField_restrict hV (hd.mono hP) (hi.mono (hP.trans subset_closure)) hm (hl.1.1.mono hP)
    (chi k) (θ * chi k) h

/-- The visible parts of two gate lines without a common piece. -/
theorem exists_pairClock {k : ℝ} (p : CorridorNestSpec g δ_col) {c₁ c₂ A B : Curve}
    (h₁ : c₁.Simple ∧ c₁.start = realPt g.x ∧ c₁.trace ⊆ closure half ∧
      ∀ t ∈ Ico (0 : ℝ) 1, c₁.run t ≠ pole)
    (h₂ : c₂.Simple ∧ c₂.start = realPt g.y ∧ c₂.trace ⊆ closure half ∧
      ∀ t ∈ Ico (0 : ℝ) 1, c₂.run t ≠ pole)
    (hA : A = ((c₁.map (translate (-g.x))).through p.nx.toNest.inner.edge.trace).map
      (translate g.x))
    (hB : B = ((c₂.map (translate (-g.y))).through p.ny.toNest.inner.edge.trace).map
      (translate g.y))
    (hno : ∀ q₁ q₂ : ℚ, 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
      ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧ A.run q ∉ B.trace) :
    ∃ φ₁ φ₂ : ℝ → ℝ, PairClock p (boundaryPassage k g.α A) (boundaryPassage k g.β B)
      (boundaryPassage k g.α c₁) (boundaryPassage k g.β c₂) φ₁ φ₂ := by
  obtain ⟨φ₁, ψ₁, T₁, M₁, R₁, E₁⟩ := exists_exit_passage (k := k) (θ := g.α)
    p.nx.toNest_valid.1 h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2 hA
  obtain ⟨φ₂, ψ₂, T₂, M₂, R₂, E₂⟩ := exists_exit_passage (k := k) (θ := g.β)
    p.ny.toNest_valid.1 h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2 hB
  have hIa := injOn_boundaryPassage_pos (k := k) (θ := g.α) h₁.1 h₁.2.2.2
  refine ⟨φ₁, φ₂, ⟨ψ₁, T₁, M₁, E₁⟩, ⟨ψ₂, T₂, M₂, E₂⟩,
    continuousOn_boundaryPassage_pos h₁.2.2.2, continuousOn_boundaryPassage_pos h₂.2.2.2,
    injOn_boundaryPassage_pos h₂.1 h₂.2.2.2, ?_⟩
  have hm : ∀ u ∈ Ioo (0 : ℝ) 1, φ₁ u ∈ Ico (0 : ℝ) 1 := fun u hu =>
    ⟨(M₁.φ_mem_Ioo hu).1.le, (M₁.φ_mem_Ioo hu).2.trans_le M₁.hT.2⟩
  have hkey : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ → ∃ u ∈ Ioo u₁ u₂,
      (value (A.run u) = 0 ∨ value (A.run u) ∉ (fun v => value (B.run v)) '' Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ h12
    obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn (show u₁ < (u₁ + u₂) / 2 by linarith)
    obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn (show (u₁ + u₂) / 2 < u₂ by linarith)
    obtain ⟨q, h5, h6, h7⟩ := hno q₁ q₂ (hu₁.1.trans h1) (h2.trans h3) (h4.trans hu₂.2)
    have hqI : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.1.trans (h1.trans h5), (h6.trans h4).trans hu₂.2⟩
    refine ⟨q, ⟨h1.trans h5, h6.trans h4⟩, ?_⟩
    by_contra hcon
    obtain ⟨hne, hmem⟩ := not_or.1 hcon
    obtain ⟨v, hv, hvq⟩ := not_not.1 hmem
    have hvq' : value (B.run v) = value (A.run q) := hvq
    have hfA : A.run q ≠ pole := by
      rw [R₁ q ⟨hqI.1.le, hqI.2.le⟩]
      exact h₁.2.2.2 _ (hm _ hqI)
    have hfB : B.run v ≠ pole := fun h => hne (hvq'.symm.trans (by rw [h]; rfl))
    exact h7 ⟨v, hv, (N74_1Full.pt_value hfB).symm.trans
      ((congrArg pt hvq').trans (N74_1Full.pt_value hfA))⟩
  intro u₁ hu₁ u₂ hu₂ h12
  have hmid : (u₁ + u₂) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hu₁.1, hu₂.1], by linarith [hu₁.2, hu₂.2]⟩
  obtain ⟨u, hu, h⟩ := hkey u₁ hu₁ _ hmid (by linarith)
  rcases h with h | h
  · obtain ⟨w, hw, h'⟩ := hkey _ hmid u₂ hu₂ (by linarith)
    rcases h' with h' | h'
    · exfalso
      have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.1.trans hu.1, hu.2.trans hmid.2⟩
      have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨hmid.1.trans hw.1, hw.2.trans hu₂.2⟩
      have h1 : (boundaryPassage k g.α c₁).pos (φ₁ u) = (boundaryPassage k g.α c₁).pos (φ₁ w) := by
        rw [← M₁.hpos u ⟨huI.1.le, huI.2.le⟩, ← M₁.hpos w ⟨hwI.1.le, hwI.2.le⟩]
        exact h.trans h'.symm
      exact (M₁.hφ_mono ⟨huI.1.le, huI.2.le⟩ ⟨hwI.1.le, hwI.2.le⟩ (hu.2.trans hw.1)).ne
        (hIa (hm u huI) (hm w hwI) h1)
    · exact ⟨w, ⟨by linarith [hw.1], hw.2⟩, h'⟩
  · exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, h⟩

end IGBlueprint.Lib.N27_4
