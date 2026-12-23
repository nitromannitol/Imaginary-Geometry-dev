import IGBlueprint.Lib.N69_3FinRoI
import IGBlueprint.Lib.N69_3FinPth
import IGBlueprint.Lib.N47_3FinRet

/-!
# Node 69.3: the programs of a copy lie on its chord

`strict_chord`: the strict programs, from `root_in` (input 42.2). `extreme_way`: the two extreme programs are the extreme walks of the copy; they lie on
the chord by `ownStep` of 69.2. **`copy_chord`**: the clause `chord` of `CopyGood`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (TriAt tipPlan)
open IGBlueprint.Lib.N47_3Fin (crd after after_strict robT_empty)
open IGBlueprint.Lib.N47_2Fin (Open42_2)
open IGBlueprint.Lib.N69_2Fin (stp ofV stp_valid stp_permits gap_ne low_window cpyN Reg ownStep)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {a : Arrival} {i : ℕ} {q : HitProgram} {D : HitBook}

/-- The inner word depends on the values off finitely many points. -/
theorem inner_congr {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {S : Set ℝ} (hS : S.Finite) (h : ∀ y ∉ S, b.value y = b'.value y) (K : ℝ) :
    b.innerWord K = b'.innerWord K := by
  rw [N47_2Fin.Wal.inner_eq, N47_2Fin.Wal.inner_eq]
  refine N63_6Fin.word_congr_ae (N19_1Cor.retS_valid hb) (N19_1Cor.retS_valid hb')
    (S := (fun y : ℝ => -y⁻¹) ⁻¹' S) (hS.preimage fun a _ b _ e => inv_injective (neg_injective e)) (fun y hy => ?_) K
  have h1 : b.value (-y⁻¹) = b'.value (-y⁻¹) := h _ hy
  show InteractingSLE.Sec7.StripSysField.returnData _ _ b.value y = InteractingSLE.Sec7.StripSysField.returnData _ _ b'.value y
  unfold InteractingSLE.Sec7.StripSysField.returnData
  rw [h1]

theorem dat_inner (hK : 4 < K) (hb : (stp a i).valid) : (dat K a i).innerWord K = wrdV a i K := by
  obtain ⟨S, hS, h⟩ := dat_value hK hb
  exact inner_congr (dat_valid K a i) hb hS h K

/-- The chord of the data is the chord of the copy. -/
theorem dat_chord (hK : 4 < K) (hk : a.k = dual K) (hb : (stp a i).valid) : crd K (dat K a i) (fldO K a i) = chdV a i K := by
  have h1 : signedIn (dual K) (fldO K a i) = fldV a i := by
    rw [fldO_eq hk, N69_2Fin.fldV_of, hk]
  show N47_2Fin.jointGraph ((K, (dat K a i).innerWord K), signedIn (dual K) (fldO K a i)) = N47_2Fin.jointGraph ((K, wrdV a i K), fldV a i)
  rw [dat_inner hK hb, h1]

theorem planR_strict {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {F : Y → SphereMap} (hF : Charts F) (hq : q.strict) :
    (planR q D F).strict := by
  refine ⟨planR_valid hF (Or.inl hq), fun j hj => ?_⟩
  obtain ⟨n, hn, rfl⟩ := mem_planR hj
  have hm : q.letters[n]?.getD 0 ∈ q.letters := by rw [List.getElem?_eq_getElem hn]; exact List.getElem_mem hn
  have h1 := hq.2 _ hm
  unfold strictAngles at h1
  show q.letters[n]?.getD 0 - π ∈ Ioo (-(π / 2)) (π / 2)
  constructor <;> linarith [h1.1, h1.2]

/-- **The strict programs lie on the chord.** -/
theorem strict_chord (h42 : Open42_2) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (D : HitBook) (hq : q.strict) :
    ∀ᵐ g ∂w.field K, (low K w u g).regularHit → ∀ i ≤ (low K w u g).index.natAbs,
      exchange '' (way D K u (low K w u g) i q).trace ⊆ (chdV (low K w u g) i K).trace := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK4 : 4 < K := hK.1
  have hk := N56_9Fin.flowing_dual hK4
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have key : ∀ i, ∀ᵐ g ∂w.field K, g ∈ Reg K w u → exchange '' (way D K u (low K w u g) (cpyN (low K w u g) i) q).trace ⊆
      (chdV (low K w u g) (cpyN (low K w u g) i) K).trace := fun i => by
    obtain ⟨h1, h2, κ, h⟩ := low_rdmL (w := w) hK hu i
    obtain ⟨F, hF, hFe⟩ := exists_charts hu i
    refine (ae_restrict_iff'₀ h1).1 ?_
    have hP : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), PerA (dual K) (dat K (low K w u g) (cpyN (low K w u g) i)) :=
      h2.mono fun g e U hU => by
        have hg := gap_ne (i := cpyN (low K w u g) i) e.slit.mid
        exact dat_permits hK4 (stp_valid e.slit hb hg)
          (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) e.slit (min_le_right _ _) hg (low_window hK hw g)) hU
    have hS := planR_strict (D := D) hF hq
    have hG := hP.mono fun g e => e _ (N47_3Fin.strict_abs hS)
    have hpath := h.path hk hS.1 hG
    have hsub : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (Outward.result (dual K) (dat K (low K w u g) (cpyN (low K w u g) i))
        (after (planR q D F) [enc (code (low K w u g))]) (fldO K (low K w u g) (cpyN (low K w u g) i))).state.past.trace ⊆ closure half := by
      filter_upwards [hpath] with g e1
      rw [N42_1Fin.result_eq hk (after_strict hS _).1.2.2 e1]
      exact (e1.st _).tame.sub
    have hN : NullMeasurableSet {g | exchange '' (Outward.result (dual K) (dat K (low K w u g) (cpyN (low K w u g) i))
        (after (planR q D F) [enc (code (low K w u g))]) (fldO K (low K w u g) (cpyN (low K w u g) i))).state.past.trace ⊆
          (crd K (dat K (low K w u g) (cpyN (low K w u g) i)) (fldO K (low K w u g) (cpyN (low K w u g) i))).trace}
        ((w.field K).restrict (Reg K w u)) := by
      have m1 := N42_1Fin.aemeasurable_mapCurve (F := fun _ => exchange) (ae_of_all _ fun _ => hex) (fun p _ => aemeasurable_const)
        (h.walk hk hS.1 hG) hsub
      have m2 := (m1.prodMk (h.toRdm.chord hK4)).nullMeasurableSet_preimage N47_2Fin.Wal.measurableSet_sub
      refine m2.congr ?_
      filter_upwards [hsub] with g e1
      refine propext ?_
      show (Curve.map _ exchange).trace ⊆ _ ↔ _
      rw [(N7_3Fin.map_facts e1 hex).2.2]; rfl
    have h3 := h.transfer (G := fun _ b => PerA (dual K) b) (q := fun l b g =>
      exchange '' (Outward.result (dual K) b (after (planR q D F) l) g).state.past.trace ⊆ (crd K b g).trace) hP (fun l b hb hp => by
        filter_upwards [root_in h42 hK4 hb hp (after_strict hS l)] with g e1
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, h4⟩ := e1 _ hx
        rw [← h4, N3_2.exchange_exchange]; exact hy) hN
    filter_upwards [h3, h2] with g e1 e2
    rw [after_planR, dat_chord hK4 rfl (stp_valid e2.slit hb (gap_ne e2.slit.mid))] at e1
    have e3 : N47_3Fin.planOf q D (F (code (low K w u g))) = pln D u (low K w u g) (cpyN (low K w u g) i) q := by
      unfold pln N47_3Fin.planOf N47_3Fin.hitTurn
      have e : N47_3Fin.logG (F (code (low K w u g))) = N47_3Fin.logG (toD u (low K w u g) (cpyN (low K w u g) i)) := by
        funext l z; exact hFe _ e2.slit ⟨_, (N47_3Fin.mv l z).2, rfl⟩
      rw [e]
    rwa [e3] at e1
  filter_upwards [ae_all_iff.2 key] with g h hg i hi
  have := h i hg
  rwa [show cpyN (low K w u g) i = i from min_eq_left hi] at this

theorem pln_extreme (D : HitBook) (u : ℂ) (a : Arrival) (i : ℕ) (s : Side) : pln D u a i (.extreme s) = [foreverTurn s.θ s] := by
  show [N47_3Fin.hitTurn (toD u a i) ((HitProgram.extreme s).aim D 0) (s.θ + π - π)] = _
  have h1 : (HitProgram.extreme s).aim D 0 = ∅ := rfl
  rw [h1, add_sub_cancel_right]
  unfold N47_3Fin.hitTurn foreverTurn
  have h2 : (if s.θ ≤ 0 then Side.right else Side.left) = s := by
    cases s <;> simp only [Side.θ, Side.sign]
    · exact ite_eq_right (not_le.2 (by have := Real.pi_pos; linarith))
    · exact ite_eq_left (by have := Real.pi_pos; linarith)
  simp only [robT_empty, h2]

/-- **The extreme programs of a copy are its extreme walks.** -/
theorem extreme_way (hK : 4 < K) (hk : a.k = dual K) (hb : (stp a i).valid) (s : Side) :
    way D K u a i (.extreme s) = N47_2Fin.Wal.wk (dual K) (stp a i) s (ofV a i) := by
  unfold way rn N47_2Fin.Wal.wk
  rw [pln_extreme, fldO_eq hk, N47_3Fin.result_word (dat_word hK hb (dual K))]

/-- **The programs of a copy lie on its chord.** -/
theorem copy_chord (h42 : Open42_2) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (D : HitBook) (hq : Able q) :
    ∀ᵐ g ∂w.field K, (low K w u g).regularHit → N62_7Fin.Slit (low K w u g).stem (low K w u g).z (low K w u g).x (low K w u g).port (low K w u g).seam →
      ∀ i ≤ (low K w u g).index.natAbs, exchange '' (way D K u (low K w u g) i q).trace ⊆ (chdV (low K w u g) i K).trace := by
  rcases hq with hq | ⟨s, rfl⟩
  · filter_upwards [strict_chord h42 hK hw hu D hq] with g h h1 _ using h h1
  · filter_upwards [ownStep hK hw hu] with g h h1 h2 i hi
    have hb := stp_valid (i := i) h2 (N47_2Fin.outerSteps_valid K w) (gap_ne h2.mid)
    rw [extreme_way hK.1 rfl hb]
    have hT := h h1 i hi
    obtain ⟨as, h5, h6⟩ := hT.nice
    have hhalf := h5.halfChord
    rw [h6] at hhalf
    have hord := hT.order
    have h3 : (N47_2Fin.Wal.wk (dual K) (stp (low K w u g) i) s (ofV (low K w u g) i)).trace ⊆ ((chdV (low K w u g) i K).map exchange).trace := by
      cases s
      · exact hord.2.2.2.2.2.2.2.2.1.1
      · exact hord.2.2.2.2.2.2.2.2.2.1.1
    have hm : ((chdV (low K w u g) i K).map exchange).trace = exchange '' (chdV (low K w u g) i K).trace :=
      (N7_3Fin.map_facts hhalf.2.2 N17_2Rev.continuous_exchange.continuousOn).2.2
    rw [hm] at h3
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h4⟩ := h3 hx
    rw [← h4, N3_2.exchange_exchange]; exact hy

end IGBlueprint.Lib.N69_3Fin
