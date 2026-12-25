import IGBlueprint.Lib.N79_1Standard
import MoT.S13T2B
import MoT.S13T2C
import MoT.Sk13Def

/-!
# 13.V1, part E: the code of a chain of beads

`bead_code`: ordered chains of decorated beads have a Borel code from which every regular chain is read back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13T2

open MoT.Anc MoT.Sk13

variable {γ : ℝ} {n : ℕ}

/-- A Borel function of the decorated field which does not see dilations, as a function of the bead. -/
def lift {β : Type} (f : Dec hWin n → β) (hf : ∀ p (t : ℝ), 0 < t → f (mulDec γ (t : ℂ) p) = f p) : DBead γ n → β :=
  Quot.lift f fun p q ⟨t, ht, e⟩ => by rw [e, hf p t ht]

theorem measurable_lift {β : Type} [MeasurableSpace β] {f : Dec hWin n → β} (h : Measurable f) (hf : ∀ p (t : ℝ), 0 < t → f (mulDec γ (t : ℂ) p) = f p) :
    Measurable (lift f hf) := fun _ hB => h hB

theorem standard_dec (n : ℕ) : StandardBorelSpace (Dec hWin n) := by
  have : StandardBorelSpace (Fld hWin) := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  infer_instance

/-- Decorated fields as positive numbers. -/
theorem exists_number (n : ℕ) : ∃ (J : Dec hWin n → ℝ≥0∞) (I : ℝ≥0∞ → Dec hWin n), Measurable J ∧ Measurable I ∧ ∀ p, J p ≠ 0 ∧ I (J p) = p := by
  have := standard_dec n
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (Dec hWin n)
  obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend (g := id) measurable_id fun _ => ⟨(0, fun _ => default)⟩
  refine ⟨fun p => ENNReal.ofReal (Real.exp (e p)), fun x => g (Real.log x.toReal), (Real.measurable_exp.comp he.measurable).ennreal_ofReal,
    hg.comp (Real.measurable_log.comp ENNReal.measurable_toReal), fun p => ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ?_⟩⟩
  show g (Real.log (ENNReal.ofReal (Real.exp (e p))).toReal) = p
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact congrFun hge p

theorem map_isSome {X Y : Type} (f : X → Y) (r : RawChain X) (i : ℕ) : (r.map f i).isSome = (r i).isSome := by simp [RawChain.map]

theorem map_lab {X Y : Type} (f : X → Y) (r : RawChain X) (i : ℕ) : lab (r.map f) i = lab r i := by
  show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
  cases r i <;> rfl

theorem map_at0 {X Y : Type} (f : X → Y) (w : Y → ℝ≥0∞) (r : RawChain X) (i : ℕ) : at0 w (r.map f) i = at0 (fun x => w (f x)) r i := by
  show ((r i).map _).elim 0 _ = (r i).elim 0 _
  cases r i <;> rfl

/-- The entries of a regular chain are good beads. -/
theorem reg_radius {h : HField} (H : AreaReadings γ h ∧ ∀ x, qArea γ h (Metric.ball 0 x) < ⊤) :
    0 < Tot γ h ∧ 0 < (sc γ h).toReal := by
  have h1 : 0 < qArea γ h univ := (H.1.diffuse.2 (points hWin) Subset.rfl hWin.isOpen
    ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩).trans_le (measure_mono (subset_univ _))
  exact ⟨by rw [tot_eq H.1]; exact h1, radius_pos H.1 H.2 h1⟩

/-- **The code of a chain of beads**: a Borel map `K` to sequences of numbers and a Borel map `D` back, with `D (K C) = C` on a measurable set
of ordered chains which contains every regular chain. -/
theorem bead_code (γ : ℝ) (n : ℕ) :
    ∃ (K : Chain (DBead γ n) → ℕ → ℝ≥0∞ × ℝ≥0∞) (D : (ℕ → ℝ≥0∞ × ℝ≥0∞) → Chain (DBead γ n)) (G : Set (Chain (DBead γ n))),
      Measurable K ∧ Measurable D ∧ MeasurableSet G ∧ (∀ C ∈ G, D (K C) = C) ∧ ∀ r : RawChain (Dec hWin n), RegChain γ (forget r) → beads γ r ∈ G := by
  obtain ⟨J, I, mJ, mI, hJ⟩ := exists_number n
  have i1 : ∀ (p : Dec hWin n) (t : ℝ), 0 < t → Tot γ (mulDec γ (t : ℂ) p).1 = Tot γ p.1 := fun p t ht => tot_dl p.1 ht
  have i2 : ∀ (p : Dec hWin n) (t : ℝ), 0 < t → J (Nrm γ (mulDec γ (t : ℂ) p)) = J (Nrm γ p) := fun p t ht => by rw [nrm_mulDec p ht]
  have i3 : ∀ (p : Dec hWin n) (t : ℝ), 0 < t → (0 < (sc γ (mulDec γ (t : ℂ) p).1).toReal) = (0 < (sc γ p.1).toReal) := fun p t ht => by
    show (0 < (sc γ (dl γ t p.1)).toReal) = _
    rw [sc_dl _ ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 ht).le]
    exact propext (mul_pos_iff_of_pos_left (inv_pos.2 ht))
  have hS : MeasurableSet {b : DBead γ n | lift (γ := γ) (fun p : Dec hWin n => 0 < (sc γ p.1).toReal) i3 b} :=
    show MeasurableSet {p : Dec hWin n | 0 < (sc γ p.1).toReal} from measurableSet_lt measurable_const (measurable_radius γ)
  obtain ⟨K, D, G, h1, h2, h3, h4, h5⟩ := chain_code (w := lift (γ := γ) (fun p : Dec hWin n => Tot γ p.1) i1) (φ := lift (γ := γ) (fun p : Dec hWin n => J (Nrm γ p)) i2) (dec := fun x => DBead.mk γ (I x))
    (measurable_lift ((measurable_tot γ).comp measurable_fst) i1) (measurable_lift (mJ.comp (measurable_Nrm γ)) i2)
    ((DBead.measurable_mk γ n).comp mI) hS (by
      intro b
      induction b using Quot.inductionOn with
      | h p =>
        intro hp
        refine ⟨(hJ (Nrm γ p)).1, ?_⟩
        show DBead.mk γ (I (J (Nrm γ p))) = _
        rw [(hJ _).2]; exact mk_nrm hp)
  refine ⟨K, D, G, h1, h2, h3, h4, fun r hr => h5 _ ?_⟩
  have hs : ∀ i, (forget r i).isSome = (r i).isSome := map_isSome _ r
  have hl : ∀ i, lab (forget r) i = lab r i := map_lab _ r
  have hr1 : ∀ i l h c, r i = some (l, h, c) → AreaReadings γ h ∧ ∀ x, qArea γ h (Metric.ball 0 x) < ⊤ := fun i l h c e =>
    hr.area i l h (by show (r i).map _ = _; rw [e]; rfl)
  have ha : ∀ i, (r i).isSome → at0 (lift (γ := γ) (fun p : Dec hWin n => Tot γ p.1) i1) (r.map (DBead.mk γ)) i = qArea γ (fieldAt (forget r) i) univ ∧
      0 < at0 (lift (γ := γ) (fun p : Dec hWin n => Tot γ p.1) i1) (r.map (DBead.mk γ)) i := fun i hi => by
    rw [map_at0]
    obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
    have e1 : at0 (fun x => lift (γ := γ) (fun p : Dec hWin n => Tot γ p.1) i1 (DBead.mk γ x)) r i = Tot γ h := by unfold at0; rw [e]; rfl
    have e2 : fieldAt (forget r) i = h := by show (((r i).map _).map _).getD 0 = h; rw [e]; rfl
    rw [e1, e2]
    exact ⟨tot_eq (hr1 i l h c e).1, (reg_radius (hr1 i l h c e)).1⟩
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_, fun i hi => ?_, fun i p hp => ?_⟩
  · rw [map_isSome] at hi hj; rw [map_lab, map_lab] at hij
    exact hr.labels i j (by rwa [hs]) (by rwa [hs]) (by rwa [hl, hl])
  · rw [map_isSome] at hi; exact (ha i hi).2
  · rw [map_isSome] at hi
    refine lt_of_eq_of_lt (tsum_congr fun j => ?_) (hr.prefix_area i (by rwa [hs]))
    rw [map_isSome, map_lab, map_lab, hs, hl, hl]
    by_cases h : (r j).isSome ∧ lab r j < lab r i
    · rw [ite_eq_left h, ite_eq_left h, (ha j h.1).1]
    · rw [ite_eq_right h, ite_eq_right h]
  · obtain ⟨⟨l, h, c⟩, e, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact (reg_radius (hr1 i l h c e)).2

/-- The same for chains without curves. -/
theorem plain_code (γ : ℝ) : ∃ (K : Chain (Bead γ) → ℕ → ℝ≥0∞ × ℝ≥0∞) (D : (ℕ → ℝ≥0∞ × ℝ≥0∞) → Chain (Bead γ)) (G : Set (Chain (Bead γ))),
    Measurable K ∧ Measurable D ∧ MeasurableSet G ∧ (∀ C ∈ G, D (K C) = C) ∧ ∀ r, RegChain γ r → plainBeads γ r ∈ G := by
  obtain ⟨K, D, G, h1, h2, h3, h4, h5⟩ := bead_code γ 0
  refine ⟨K, D, G, h1, h2, h3, h4, fun r hr => ?_⟩
  have e1 : forget (r.map fun h => ((h, Fin.elim0) : Dec hWin 0)) = r := by
    funext i; show ((r i).map _).map _ = r i; cases r i <;> rfl
  have e2 : beads γ (r.map fun h => ((h, Fin.elim0) : Dec hWin 0)) = plainBeads γ r := by
    unfold beads plainBeads; congr 1; funext i; show ((r i).map _).map _ = (r i).map _; cases r i <;> rfl
  rw [← e2]; exact h5 _ (by rwa [e1])

end MoT.S13T2
