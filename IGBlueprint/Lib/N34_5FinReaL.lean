import IGBlueprint.Lib.N34_5FinReaJ
import IGBlueprint.Lib.N34_5FinAsmO
import IGBlueprint.Lib.N34_5FinPinDk
import IGBlueprint.Lib.N32_3FinKeRec
import IGBlueprint.Lib.N29_7FinKer

/-!
# Node 34.5, step `ReadStep`, first part: the walls, the chart and the chain up to the mark are read from the past
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin.Rea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N34_5FinPrj
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N34_5Fin.Edg (lev_aem)
open IGBlueprint.Lib.N28_2Fin (encR decR measurable_encR measurable_decR)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

theorem fin_at (S : Setup k u q L R e g) (j : ℕ) : IsFiniteMeasure (lawAt k u q j) := by
  have := prob S.toBase
  unfold lawAt; infer_instance

theorem pst_aem (S : Setup k u q L R e g) (j : ℕ) : AEMeasurable (pst k q j) (lawAt k u q j) := (S.past j).1.mono_ac (law_ac j)

theorem meas_recip (ρ : ℝ) : Measurable fun x : ℝ × ℝ => CircleWord.reciprocal x.1 x.2 ρ := by
  have hl : Measurable fun x : ℝ × ℝ => ([(x.2, ρ, (1 : ℤ))] : List (ℝ × ℝ × ℤ)) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
    rcases i with _ | i
    · exact meas_some.comp (measurable_snd.prodMk measurable_const)
    · simp only [Function.comp_apply, List.getElem?_cons_succ, List.getElem?_nil]
      exact measurable_const
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (measurable_fst.prodMk hl)

/-- **The walls are read from the past.** -/
theorem read_wal (hs : SameStep) (S : Setup k u q L R e g) (j : ℕ) : Recovers (lawAt k u q j) (pst k q j) (wal L R j) := by
  have := fin_at S j
  have h1 : Measurable fun w : Walls => (encR w.1, encR w.2) :=
    (measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)
  have h2 : Measurable fun s : N28_2Fin.RayStd × N28_2Fin.RayStd => ((decR s.1, decR s.2) : Walls) :=
    (measurable_decR.comp measurable_fst).prodMk (measurable_decR.comp measurable_snd)
  have h0 := pst_aem S j
  obtain ⟨f, hf, hfe⟩ := N26_1Fin.inj_factor (std_at j) h0 (((S.walls j).1 .right).1.mono_ac (law_ac j)) h1 h2
    ((good_ae S j).mono fun h H => by
      obtain ⟨E, E', a, n, nE, nE', -, -, -, hw⟩ := Pin.rays_of_geo H.geo j
      show (decR (encR (wls (L j h) (R j h)).1), decR (encR (wls (L j h) (R j h)).2)) = wls (L j h) (R j h)
      rw [hw, N28_2Fin.decR_encR fun i => N29_7Fin.good_seq nE i, N28_2Fin.decR_encR fun i => N32_3Fin.good_seq nE' n i])
    (good_ae S j) (by
      intro h H h' H' he
      obtain ⟨a, m, T⟩ := same_at hs S H H' he
      exact (T.marks j le_rfl).2.1.symm)
  exact ⟨h0, f, hf, hfe.mono fun _ h => h.symm⟩

/-- **The chart is read from the walls.** -/
theorem read_chart (S : Setup k u q L R e g) (j : ℕ) :
    Recovers (lawAt k u q j) (wal L R j) (fun h => (len k u q L R j h).chartCode) := by
  have h1 := (S.cells j u).1
  rw [lawAt_eq S.toBase j]
  exact h1

/-- A path of the chain, stopped at the mark, is read from the past. -/
theorem read_path (hs : SameStep) (S : Setup k u q L R e g) (j : ℕ) {Y S₀ : Type} [MeasurableSpace Y] [MeasurableSpace S₀] [StandardBorelSpace S₀]
    [Nonempty Y] {a : Y → S₀} {b : S₀ → Y} (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y)
    {f : PlaneField → ℝ → Y} (hf : Measurable fun p : PlaneField × ℝ => f p.1 p.2)
    (h : ∀ h h' a m, Good k u q L R e g j h → Good k u q L R e g j h' → Twin k u q L R e g j h h' a m → ∀ s ≤ lev k q e j h, f h s = f h' s) :
    Recovers (lawAt k u q j) (pst k q j) (fun h => f h ∘ min (lev k q e j h)) := by
  have := fin_at S j
  have hl := (lev_aem S j).mono_ac (law_ac (k := k) (u := u) (q := q) j)
  refine recovers_fun (G' := fun p : PlaneField × ℝ => f p.1 (min (hl.mk _ p.1) p.2)) ha hb hba (std_at j) (pst_aem S j)
    (hf.comp (measurable_fst.prodMk ((hl.measurable_mk.comp measurable_fst).min measurable_snd))) ?_ (good_ae S j) ?_
  · filter_upwards [hl.ae_eq_mk] with h h1 t
    show f h (min _ t) = f h (min _ t)
    rw [h1]
  · intro x hx y hy hxy t
    obtain ⟨a, m, T⟩ := same_at hs S hx hy hxy
    show f x (min _ t) = f y (min _ t)
    rw [T.lev]
    exact h x y a m hx hy T _ (min_le_left _ _)

theorem read_lev (hs : SameStep) (S : Setup k u q L R e g) (j : ℕ) : Recovers (lawAt k u q j) (pst k q j) (lev k q e j) := by
  have := fin_at S j
  refine N32_3Fin.recovers_std (std_at j) (pst_aem S j) ((lev_aem S j).mono_ac (law_ac j)) (good_ae S j) ?_
  intro h H h' H' he
  obtain ⟨a, m, T⟩ := same_at hs S H H' he
  exact T.lev.symm

/-- **The first part.** -/
theorem read_one (hs : SameStep) (S : Setup k u q L R e g) (j : ℕ) (m : ℤ) : Recovers (lawAt k u q j) (pst k q j)
    (fun h => (wal L R j h, (len k u q L R j h).chartCode, (e h).levels (ordinaryInversion k) (lev k q e j h) (g j h + m))) := by
  have h1 := read_wal hs S j
  have h2 := Recovers.trans h1 (read_chart S j)
  have h3 := read_path hs S j N2_3.measurable_wcode N2_3.measurable_wdec N2_3.wdec_wcode (f := fun h => (e h).U) S.mble.U
    fun h h' a m _ _ T s hs => ((T.chain s hs).1).symm
  have hg : Measurable fun p : PlaneField × ℝ => ((g j p.1 + m : ℤ) : ℝ) * fullTurn :=
    ((measurable_from_top (f := fun n : ℤ => ((n + m : ℤ) : ℝ))).comp ((S.turns j).comp measurable_fst)).mul_const _
  have h4 := read_path hs S j (Y := ℝ × ℝ) (a := id) (b := id) measurable_id measurable_id (fun _ => rfl)
    (f := fun h s => ((e h).w s + ((g j h + m : ℤ) : ℝ) * fullTurn, (e h).v s + ((g j h + m : ℤ) : ℝ) * fullTurn))
    ((S.mble.w.add hg).prodMk (S.mble.v.add hg)) (by
      intro h h' a n _ _ T s hs
      obtain ⟨-, i1, i2⟩ := T.chain s hs
      have i3 := (T.marks j le_rfl).2.2.2
      refine Prod.ext ?_ ?_
      · show _ = (e h').w s + _
        rw [i1, i3]; push_cast; ring
      · show _ = (e h').v s + _
        rw [i2, i3]; push_cast; ring)
  have h5 := rec_comp h4 (f := fun (y : ℝ → ℝ × ℝ) t => CircleWord.reciprocal (y t).1 (y t).2 (ordinaryInversion k).ρ)
    (measurable_pi_iff.2 fun t => (meas_recip _).comp (measurable_pi_apply t))
  exact Recovers.pair h1 (Recovers.pair h2 (Recovers.pair (read_lev hs S j) (Recovers.pair h3 h5)))

end IGBlueprint.Lib.N34_5Fin.Rea
