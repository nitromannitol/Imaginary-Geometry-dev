import IGBlueprint.Lib.N69_3FinCha

/-!
# Node 69.3: every program runs well in every copy

`low_rdmL`: the copies are random boundary data with a log which carries the code of the landing. **`copy_path`**: almost surely, at a genuine landing, the run of a
program in each copy is good.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (cpyN low_rdm low_window stp ofV Rdm stp_valid stp_permits gap_ne Reg)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The code of the landing is measurable. -/
theorem code_meas {k θ : ℝ} {b : Steps} {z : ℂ} {P : Measure HField} {h : HField → HField} (hb : b.valid)
    (hrec : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).record) P)
    (hS : ∀ᵐ g ∂P, let a : Arrival := ⟨k,θ,b,z,h g⟩
      N62_7Fin.Slit a.stem a.z a.x a.port a.seam) : AEMeasurable (fun g => code ⟨k,θ,b,z,h g⟩) P := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  let A : HField → Arrival := fun g => ⟨k,θ,b,z,h g⟩
  obtain ⟨G, hG, hGm, hGs⟩ := (hS.and hrec.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  have hS' : ∀ g ∈ G, N62_7Fin.Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).stem = (hrec.mk _ g).1 ∧
      (A g).index = (hrec.mk _ g).2.1 ∧ (A g).seam = (hrec.mk _ g).2.2 := fun g hg => by
    obtain ⟨h1, h2⟩ := hGs g hg
    have h2 : (A g).record = hrec.mk _ g := h2
    exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  have hp := (measurable_snd.comp measurable_snd).comp hrcm
  have hn := (measurable_fst.comp measurable_snd).comp hrcm
  have hc := measurable_fst.comp hrcm
  obtain ⟨l, r, hl, hr, hlr, -⟩ := N62_7Fin.rnd_slit (h := h) hb hGm hc hp hS'
  refine ⟨fun g => ((hrec.mk _ g).1, (hrec.mk _ g).2.1, l g, r g, (hrec.mk _ g).2.2), hc.prodMk (hn.prodMk (hl.prodMk (hr.prodMk hp))), ?_⟩
  filter_upwards [hG] with g hg
  obtain ⟨-, a1, a2, a3⟩ := hS' g hg
  obtain ⟨a4, a5⟩ := hlr g hg
  show ((A g).stem, (A g).index, (A g).port .left, (A g).port .right, (A g).seam) = _
  rw [a1, a2, a3, a4, a5]

theorem code_same {a a' : Arrival} (h : SameRecord.sameSetting a a') : code a = code a' := by
  unfold code
  rw [SameRecord.port_eq h, SameRecord.port_eq h, SameRecord.seam_eq h, SameRecord.index_eq h]
  rw [show a.stem = a'.stem from SameRecord.stem_eq h]

/-- **The copies as random data with a random log.** -/
theorem low_rdmL (hK : narrow K) (hu : u ∈ H) (i : ℕ) :
    NullMeasurableSet (Reg K w u) (w.field K) ∧ (∀ᵐ g ∂(w.field K).restrict (Reg K w u), N62_5Fin.Known (low K w u g)) ∧
    ∃ κ, RdmL ((w.field K).restrict (Reg K w u)) (dual K) (Arrival.record ∘ low K w u) κ
      (fun g => dat K (low K w u g) (cpyN (low K w u g) i)) (fun g => fldO K (low K w u g) (cpyN (low K w u g) i))
      (fun g => [enc (code (low K w u g))]) := by
  obtain ⟨h1, h2, κ, h⟩ := low_rdm (w := w) hK hu i
  have hK4 : 4 < K := hK.1
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hcon := N62_5Fin.const_ae h.given
  have hs : ∀ g g', (Arrival.record ∘ low K w u) g' = (Arrival.record ∘ low K w u) g → SameRecord.sameSetting (low K w u g') (low K w u g) :=
    fun g g' h => ⟨rfl, rfl, rfl, h⟩
  have hf : ∀ g, fldO K (low K w u g) (cpyN (low K w u g) i) = ofV (low K w u g) (cpyN (low K w u g) i) := fun g => fldO_eq rfl
  refine ⟨h1, h2, κ, { given := h.given, valid := ae_of_all _ fun g => dat_valid _ _ _, word := ?_, fld := ?_, same := ?_, law := ?_, log := ?_, slog := ?_ }⟩
  · exact h.word.congr (h.valid.mono fun g e => (dat_word hK4 e _).symm)
  · simp only [hf]; exact h.fld
  · filter_upwards [h.same] with g e1
    filter_upwards [e1] with g' e2
    show dat K _ _ = dat K _ _
    unfold dat wrdV
    rw [e2]
  · filter_upwards [h.law, h.valid] with g e1 e2
    simp only [hf]
    exact ⟨e1.1, e1.2.trans (dat_law hK4 e2).symm⟩
  · have h3 : AEMeasurable (fun g => code (low K w u g)) ((w.field K).restrict (Reg K w u)) := code_meas hb h.given.1 (h2.mono fun g e => e.slit)
    exact (N42_1Fin.measurable_cons (measurable_enc (Y := Cod)) N42_1Fin.measurable_nil).comp_aemeasurable h3
  · filter_upwards [hcon] with g e1
    filter_upwards [e1] with g' e2
    show [enc (code (low K w u g'))] = [enc (code (low K w u g))]
    rw [code_same (hs g g' e2)]

/-- **Every program runs well in every copy.** -/
theorem copy_path (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (D : HitBook) {q : HitProgram} (hq : Able q) :
    ∀ᵐ g ∂w.field K, (low K w u g).regularHit → ∀ i ≤ (low K w u g).index.natAbs,
      N42_1Fin.Path (dual K) (dat K (low K w u g) i) (pln D u (low K w u g) i q) (fldO K (low K w u g) i) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK4 : 4 < K := hK.1
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have key : ∀ i, ∀ᵐ g ∂w.field K, g ∈ Reg K w u → N42_1Fin.Path (dual K) (dat K (low K w u g) (cpyN (low K w u g) i))
      (pln D u (low K w u g) (cpyN (low K w u g) i) q) (fldO K (low K w u g) (cpyN (low K w u g) i)) := fun i => by
    obtain ⟨h1, h2, κ, h⟩ := low_rdmL (w := w) hK hu i
    obtain ⟨F, hF, hFe⟩ := exists_charts hu i
    refine (ae_restrict_iff'₀ h1).1 ?_
    have hG : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (dat K (low K w u g) (cpyN (low K w u g) i)).permits (dual K) (planR q D F) :=
      h2.mono fun g e => by
        have hg := gap_ne (i := cpyN (low K w u g) i) e.slit.mid
        exact dat_permits hK4 (stp_valid e.slit hb hg)
          (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) e.slit (min_le_right _ _) hg (low_window hK hw g)) (planR_angles hq)
    filter_upwards [h.path (N56_9Fin.flowing_dual hK4) (planR_valid hF hq) hG, h2] with g e1 e2
    rw [after_planR] at e1
    have e3 : N47_3Fin.planOf q D (F (code (low K w u g))) = pln D u (low K w u g) (cpyN (low K w u g) i) q := by
      unfold pln N47_3Fin.planOf N47_3Fin.hitTurn
      have e : N47_3Fin.logG (F (code (low K w u g))) = N47_3Fin.logG (toD u (low K w u g) (cpyN (low K w u g) i)) := by
        funext l z; exact hFe _ e2.slit ⟨_, (N47_3Fin.mv l z).2, rfl⟩
      rw [e]
    rwa [e3] at e1
  filter_upwards [ae_all_iff.2 key] with g h hg i hi
  have := h i hg
  rwa [show cpyN (low K w u g) i = i from min_eq_left hi] at this

end IGBlueprint.Lib.N69_3Fin
