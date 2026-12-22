import IGBlueprint.Lib.N40_1FinSnoc

/-!
# Node 40.1: the state after a later cut of the same strand

After a prefix, cut the strand of angle `θ` at an own test `T'`, later than the own test `T`. On the
event that both cuts are at interior tips the state at `T'`, turned to the next angle, has the law of its
word: whether the cut at `T` is at an interior tip is read from the record at `T'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

/-! ### An earlier test read from the record -/

/-- The stage read from the record, with unknown lifetime. -/
def op (b : Stage) : Stage := unread (b, false)

theorem readAt_op {a : Stage} {t s : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hs : s ≤ t) :
    a.readAt s = (op (RootData.stopped a t)).readAt s := by
  have h1 : ∀ v : ℝ≥0, min t (min s v) = min s v := fun v => min_eq_right ((min_le_left _ _).trans hs)
  have h2 : ¬ a.life ≤ (s : ℝ≥0∞) := not_le.2 (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) ht)
  unfold Stage.readAt
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext v
    show a.W (min s v) = a.W _
    rw [h1 v]
  · funext e j v
    show a.V e j (min s v) = a.V e j _
    rw [h1 v]
  · funext v
    show a.η (min s v) = a.η _
    rw [h1 v]
  · show (if a.life ≤ (s : ℝ≥0∞) then a.life else ⊤) = if (⊤ : ℝ≥0∞) ≤ (s : ℝ≥0∞) then ⊤ else ⊤
    rw [ite_eq_right h2, ite_self]

/-- An earlier own test is read from the record. -/
theorem read_back {T : OwnTest} (hT : T.valid) (r : SwitchRecord) {a : Stage} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hle : T r a ≤ t) : T r (op (RootData.stopped a t)) = T r a := by
  have h1 : ∀ s : ℝ≥0, s ≤ t → (T r a ≤ s ↔ T r (op (RootData.stopped a t)) ≤ s) := fun s hs =>
    hT.2 r _ _ s (readAt_op ht hs)
  have h2 : T r a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have h3 : ((T r a).toNNReal : ℝ≥0∞) = T r a := ENNReal.coe_toNNReal h2
  have h4 : (T r a).toNNReal ≤ t := by rw [← ENNReal.coe_le_coe, h3]; exact hle
  have h5 : T r (op (RootData.stopped a t)) ≤ T r a := by
    rw [← h3]; exact (h1 _ h4).1 (by rw [h3])
  refine le_antisymm h5 ?_
  have h6 : T r (op (RootData.stopped a t)) ≠ ⊤ := ne_top_of_le_ne_top h2 h5
  have h7 : ((T r (op (RootData.stopped a t))).toNNReal : ℝ≥0∞) = T r (op (RootData.stopped a t)) :=
    ENNReal.coe_toNNReal h6
  rw [← h7]
  refine (h1 _ ?_).2 (by rw [h7])
  rw [← ENNReal.coe_le_coe, h7]
  exact h5.trans hle

/-- The records from which the cut at `T` is seen to be at an interior tip. -/
def Eb (T : OwnTest) : Set (Obs × (Stage × Bool)) :=
  {p | 0 < T p.1.2 (op p.2.1) ∧ 0 < (StageLaw.creg p.2.1.η (T p.1.2 (op p.2.1)).toNNReal).im}

theorem measurable_op : Measurable op := measurable_unread.comp (measurable_id.prodMk measurable_const)

theorem measurable_lastT {T : OwnTest} (hT : T.valid) :
    Measurable fun p : Obs × (Stage × Bool) => T p.1.2 (op p.2.1) := by
  have h1 : Measurable fun p : Obs × (Stage × Bool) => op p.2.1 :=
    measurable_op.comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun p : Obs × (Stage × Bool) => (p.1.2, op p.2.1) :=
    (measurable_snd.comp measurable_fst).prodMk h1
  exact hT.1.comp h2

theorem measurable_at {α : Type} [MeasurableSpace α] {X : ℝ≥0 → α → ℂ}
    (hc : ∀ p, Continuous fun t => X t p) (hX : ∀ t, Measurable (X t)) {t : α → ℝ≥0} (ht : Measurable t) :
    Measurable fun p => X (t p) p :=
  (measurable_uncurry_of_continuous_of_measurable (u := X) hc hX).comp (ht.prodMk measurable_id)

theorem measurable_creg_t {α : Type} [MeasurableSpace α] {f : α → Stage} (hf : Measurable f) (t : ℝ≥0) :
    Measurable fun p => StageLaw.creg (f p).η t := by
  have h3 : ∀ u, Measurable fun p : α => (f p).η u := fun u => (measurable_η u).comp hf
  have h4 := StageLaw.measurable_creg h3
  exact measurable_pi_iff.1 h4 t

theorem measurable_creg_at {α : Type} [MeasurableSpace α] {f : α → Stage} (hf : Measurable f)
    {t : α → ℝ≥0} (ht : Measurable t) : Measurable fun p => StageLaw.creg (f p).η (t p) :=
  measurable_at (X := fun t p => StageLaw.creg (f p).η t) (fun _ => StageLaw.continuous_creg _)
    (measurable_creg_t hf) ht

theorem measurableSet_Eb {T : OwnTest} (hT : T.valid) : MeasurableSet (Eb T) := by
  have h2 := measurable_lastT hT
  have h3 := measurable_creg_at (f := fun p : Obs × (Stage × Bool) => p.2.1)
    (measurable_fst.comp measurable_snd) (ENNReal.measurable_toNNReal.comp h2)
  have h4 := Complex.measurable_im.comp h3
  exact (h2 measurableSet_Ioi).inter (h4 measurableSet_Ioi)

theorem stopped_eta (a : Stage) (t s : ℝ≥0) (h : s ≤ t) : (RootData.stopped a t).η s = a.η s := by
  show a.η _ = a.η s
  rw [min_eq_right h]

theorem mem_Eb {w : Word} {a : Stage} (h : Reg w a) (hl : 0 < a.life) {T : OwnTest} (hT : T.valid)
    (r : Obs) (f : Bool) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hle : T r.2 a ≤ t) :
    (r, (RootData.stopped a t, f)) ∈ Eb T ↔ 0 < T r.2 a ∧ 0 < (a.η (T r.2 a).toNNReal).im := by
  have hc : Cont (RootData.stopped a t) := by
    have h1 := (cont_of_reg h hl).cutStage (t : ℝ≥0∞)
    unfold cutStage at h1
    rwa [ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe] at h1
  show (0 < T r.2 (op (RootData.stopped a t)) ∧
    0 < (StageLaw.creg (RootData.stopped a t).η (T r.2 (op (RootData.stopped a t))).toNNReal).im) ↔ _
  rw [read_back hT r.2 ht hle, StageLaw.creg_eq hc.2, stopped_eta a t]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)]
  exact hle

/-! ### The state -/

variable {k : ℝ} {b : Steps} {x₀ : ℝ} {u : List Switch} {ρ : Side → List ℝ} {ℓ : ℝ}

/-- The event that both cuts are at interior tips. -/
def Bo (k : ℝ) (b : Steps) (x₀ : ℝ) (u : List Switch) (θ : ℝ) (T T' : OwnTest) : Set HField :=
  AV k b x₀ (u ++ [(θ, T')]) ∩ AV k b x₀ (u ++ [(θ, T)])

/-- The state after the cut at `T'`, turned to the angle `θ'`. -/
def fs (k : ℝ) (b : Steps) (x₀ : ℝ) (u : List Switch) (G : HField → ℂ → ℂ) (A : HField → ℂ → ℝ) (θ : ℝ)
    (T : OwnTest) (θ' : ℝ) (T' : OwnTest) : RS HField where
  κ := (Bo k b x₀ u θ T T').indicator fun _ => 1
  x := (Bo k b x₀ u θ T T').indicator fun ω => cx k (ct k b x₀ u ω) (θ, T')
  G ω := cG k (ct k b x₀ u ω) (θ, T') (G ω)
  A ω := cA k (ct k b x₀ u ω) (θ, T') (A ω)
  g := (Bo k b x₀ u θ T T').indicator fun ω => shift (cut (ct k b x₀ u ω) k (θ, T')).h (θ' * chi k)

variable {R : HField → Obs} {G : HField → ℂ → ℂ} {A : HField → ℂ → ℝ} {θ θ' : ℝ} {T T' : OwnTest}

theorem fs_pos {ω : HField} : 0 < (fs k b x₀ u G A θ T θ' T').κ ω ↔ ω ∈ Bo k b x₀ u θ T T' := by
  show 0 < (Bo k b x₀ u θ T T').indicator (fun _ => (1 : ℝ)) ω ↔ _
  by_cases h : ω ∈ Bo k b x₀ u θ T T' <;> simp [h]

theorem fs_κ {ω : HField} (h : ω ∈ Bo k b x₀ u θ T T') : (fs k b x₀ u G A θ T θ' T').κ ω = 1 :=
  indicator_of_mem (s := Bo k b x₀ u θ T T') h fun _ => (1 : ℝ)

theorem fs_x {ω : HField} (h : ω ∈ Bo k b x₀ u θ T T') :
    (fs k b x₀ u G A θ T θ' T').x ω = cx k (ct k b x₀ u ω) (θ, T') :=
  indicator_of_mem (s := Bo k b x₀ u θ T T') h fun ω => cx k (ct k b x₀ u ω) (θ, T')

theorem fs_g {ω : HField} (h : ω ∈ Bo k b x₀ u θ T T') : (fs k b x₀ u G A θ T θ' T').g ω =
    shift (cut (ct k b x₀ u ω) k (θ, T')).h (θ' * chi k) :=
  indicator_of_mem (s := Bo k b x₀ u θ T T') h
    fun ω => shift (cut (ct k b x₀ u ω) k (θ, T')).h (θ' * chi k)

/-- **The law of the state.** -/
theorem Pre.fs_ok (h : Pre k b x₀ u ρ ℓ R G A) (hk : flowing k) (hb : b.valid) (hT : T.valid)
    (hT' : T'.valid) (hle : ∀ r a, T r a ≤ T' r a) (θ θ' : ℝ) :
    (fs k b x₀ u G A θ T θ' T').ok b.law id k (dn k θ θ') (sh (dn k ℓ θ) ρ) θ' := by
  have := prob_b hk.1 hb
  set i : Switch := (θ, T') with hi
  obtain ⟨hms, f⟩ := h.cutFresh hk hb (i := i) hT'
  have key := h.key hk hb i
  set c := ct k b x₀ u with hc
  set Q1 := R1 k b x₀ u (dn k ℓ θ) ρ R i with hQ1
  set B := Bo k b x₀ u θ T T' with hB
  have hE := measurableSet_Eb hT
  have hset : (Q1 ⁻¹' Eb T ∩ AV k b x₀ (u ++ [i]) : Set HField) =ᵐ[b.law] B := by
    filter_upwards [key] with ω h1
    refine propext (Iff.trans ?_ and_comm)
    show (Q1 ω ∈ Eb T ∧ ω ∈ AV k b x₀ (u ++ [i])) ↔ (ω ∈ AV k b x₀ (u ++ [(θ, T)]) ∧ ω ∈ AV k b x₀ (u ++ [i]))
    refine and_congr_left fun h2 => ?_
    obtain ⟨h3, h4⟩ := mem_snoc.1 h2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := (h1 h3).2 h4
    have hle' : T (R ω).2 ((c ω).strand k θ) ≤ tm (c ω) k i := by
      rw [tm_coe h4, ← a7]; exact hle _ _
    have e1 : Q1 ω = (R ω, (RootData.stopped ((c ω).strand k θ) (tm (c ω) k i), (Q1 ω).2.2)) :=
      Prod.ext rfl (Prod.ext a3 rfl)
    rw [e1, mem_Eb a1 a2 hT (R ω) _ (tm_lt h4) hle', mem_snoc, ← a7]
    have hle2 : T (c ω).record ((c ω).strand k θ) < ((c ω).strand k θ).life := by
      rw [a7]; exact hle'.trans_lt (tm_lt h4)
    refine ⟨fun h5 => ⟨h3, h4.1, h5.1, hle2, h5.2⟩, fun h5 => ⟨h5.2.2.1, h5.2.2.2.2⟩⟩
  have hQm : AEMeasurable Q1 (b.law.restrict (AV k b x₀ (u ++ [i]))) := f.mR
  have hn : NullMeasurableSet (Q1 ⁻¹' Eb T) (b.law.restrict (AV k b x₀ (u ++ [i]))) := hQm.nullMeasurable hE
  have hBm : NullMeasurableSet B b.law := ((nullMeasurableSet_restrict hms).1 hn).congr hset
  have hsub : B ⊆ AV k b x₀ (u ++ [i]) := inter_subset_left
  have hpos : {ω | 0 < (fs k b x₀ u G A θ T θ' T').κ ω} = B := by
    ext ω; exact fs_pos
  have hfact : ∀ᵐ ω ∂b.law, ω ∈ B → Rep k (sh (dn k ℓ θ) ρ) ω (cut (c ω) k i) (cx k (c ω) i)
      (cG k (c ω) i (G ω)) (cA k (c ω) i (A ω)) ∧
      cx k (c ω) i = ps (nwd (nv (dn k ℓ θ) ρ) (Q1 ω)) ∧
      (∀ δ', (wd δ' (sh (dn k ℓ θ) ρ) (cx k (c ω) i)).ordered) ∧
          ∀ s, ∀ j : Fin (sh (dn k ℓ θ) ρ s).length, cx k (c ω) i s j ≠ 0 := by
    filter_upwards [key] with ω h1 hω
    obtain ⟨h3, h4⟩ := mem_snoc.1 (hsub hω)
    obtain ⟨-, -, -, -, -, a6, -, a8, a9⟩ := (h1 h3).2 h4
    exact ⟨a6, a8, a9⟩
  have hv : Measurable (nv (dn k ℓ θ) ρ) := by
    have h1 : Measurable fun r : Obs => wd (dn k ℓ θ) ρ r.1 := (measurable_wd _ _).comp measurable_fst
    exact h1
  have hxm : AEMeasurable (fun ω => cx k (c ω) i) (b.law.restrict B) := by
    refine ((measurable_ps.comp (measurable_nwd hv)).comp_aemeasurable (hQm.mono_set hsub)).congr ?_
    refine (ae_restrict_iff'₀ hBm).2 ?_
    filter_upwards [hfact] with ω h1 hω
    exact (h1 hω).2.1.symm
  have f1 := (f.restrict hE)
  rw [Measure.restrict_restrict₀ hn] at f1
  have f2 := f1.congr_set hset
  let ψ : Obs × (Stage × Bool) → ℝ × Mks := fun p => (1, ps (nwd (nv (dn k ℓ θ) ρ) p))
  have hψ : Measurable ψ := measurable_const.prodMk (measurable_ps.comp (measurable_nwd hv))
  have f3 := (f2.comp hψ (v' := fun r => wo (sh (dn k ℓ θ) ρ) r.2) ((measurable_wo _).comp measurable_snd)
    (ae_of_all _ fun ω => wo_reword _ _ _ _ _)).turn hk (θ' - θ)
  have hgm : AEMeasurable (fun ω => shift (cut (c ω) k i).h (θ' * chi k)) (b.law.restrict B) := by
    refine f3.mg.congr (ae_of_all _ fun ω => ?_)
    show shift (shift (cut (c ω) k i).h (θ * chi k)) ((θ' - θ) * chi k) = _
    rw [shift_shift, ← add_mul, add_sub_cancel]
  refine ⟨⟨(aemeasurable_indicator_iff₀ hBm).2 aemeasurable_const, (aemeasurable_indicator_iff₀ hBm).2 hxm,
    (aemeasurable_indicator_iff₀ hBm).2 hgm, fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω,
    fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω, ?_, ?_⟩, ?_⟩
  · rw [hpos]
    refine (f3.congrR ?_).congr ?_
    · refine (ae_restrict_iff'₀ hBm).2 ?_
      filter_upwards [hfact] with ω h1 hω
      refine Prod.ext ?_ ?_
      · exact (fs_κ (G := G) (A := A) (θ' := θ') hω).symm
      · exact (h1 hω).2.1.symm.trans (fs_x (G := G) (A := A) (θ' := θ') hω).symm
    · refine (ae_restrict_iff'₀ hBm).2 (ae_of_all _ fun ω hω => ?_)
      refine Eq.trans ?_ (fs_g (G := G) (A := A) (θ' := θ') hω).symm
      show shift (shift (cut (c ω) k i).h (θ * chi k)) ((θ' - θ) * chi k) = _
      rw [shift_shift, ← add_mul, add_sub_cancel]
  · filter_upwards [hfact] with ω h1 hω
    have h2 := fs_pos.1 hω
    have e : (fs k b x₀ u G A θ T θ' T').x ω = cx k (c ω) i := fs_x h2
    rw [e]
    exact ⟨(h1 h2).2.2.1 _, (h1 h2).2.2.2⟩
  · filter_upwards [hfact] with ω h1 hω
    have h2 := fs_pos.1 hω
    refine ⟨(h1 h2).1.conf, (h1 h2).1.cont, ?_⟩
    refine (fs_g h2).trans ?_
    rw [(h1 h2).1.h]
    rfl

end IGBlueprint.Lib.N40_1Fin
