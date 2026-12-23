import IGBlueprint.Lib.N42_3FinFlo
import IGBlueprint.Lib.N47_2FinTipFib
import IGBlueprint.Lib.N47_2FinTipNxt

/-!
# Node 42.3: the observation at the first cut

The first strand is cut at the time `s`. `ob` is its record, `fd` the field after the cut, defined for every sample and
measurable. `ob_key`: on the event that the cut is available these are the record, the field and the word of the state after the
cut. `ob_law`: given the record, the field after the cut has the data of the word after the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N42_1Fin (turnW Reg)
open IGBlueprint.Lib.N40_1Fin (Fresh cut nxt nwd rcd Ev)
open IGBlueprint.Lib.N47_2FinTip

variable {k : ℝ} {b : Steps} {φ : ℝ} {s : ℝ≥0}

/-- A field with the law of a word, with the height of an angle. -/
theorem hasData_of_map (hk : 0 < k) {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → HField}
    (hX : Measurable X) {v : Word} {ℓ : ℝ} (h : Q.map (fun ω => shift (X ω) (ℓ * chi k)) = v.field k) :
    HasData Q X (dat k v ℓ) := by
  have hb := N47_2FinTip.dat_valid k v ℓ
  have hG := N27_4Fin.gff_law hb
  have := N40_1Fin.prob_b hk hb
  have h1 : (dat k v ℓ).law.map (fun ω => shift ω (ℓ * chi k)) = v.field k := dat_map hk hG
  have h2 : ∀ {Ω' : Type} [MeasurableSpace Ω'] {Q' : Measure Ω'} {Y : Ω' → HField}, Measurable Y →
      Q'.map (fun ω => shift (Y ω) (ℓ * chi k)) = v.field k →
      Q'.map Y = (v.field k).map fun g => shift g (-(ℓ * chi k)) := fun {Ω'} _ {Q'} {Y} hY h3 => by
    rw [← h3, Measure.map_map (g := fun g : HField => shift g (-(ℓ * chi k))) (f := fun ω => shift (Y ω) (ℓ * chi k))
      (N42_1Fin.measurable_shift _) ((N42_1Fin.measurable_shift _).comp hY)]
    congr 1
    funext ω
    show Y ω = shift (shift (Y ω) _) _
    rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have h3 : Q.map X = (dat k v ℓ).law := by
    have h4 := h2 (Y := id) measurable_id h1
    rw [Measure.map_id] at h4
    rw [h2 hX h, h4]
  refine ⟨hX, fun u hu => ?_⟩
  have h4 := hG.2 u hu
  rw [← h3] at h4
  exact Restart.isZBGFFProcess_comp hX h4

/-- The first state. -/
abbrev c0 (k : ℝ) (b : Steps) (ω : HField) : SwitchState := root (wd0 k b) 0 ω

/-- The record of the first strand up to the time `s`. -/
def ob (k : ℝ) (b : Steps) (φ : ℝ) (s : ℝ≥0) : HField → Unit × (Stage × Bool) :=
  nR k (fun _ => ()) (fun _ => wd0 k b) (c0 k b) 0 φ s

/-- The field after the cut. -/
def fd (k : ℝ) (b : Steps) (φ : ℝ) (s : ℝ≥0) (ω : HField) : HField :=
  shift (nxt k (N47_2FinTip.tv k (fun _ : Unit => wd0 k b) 0 φ) (fun _ _ => (s : ℝ≥0∞)) ((), shift ω (φ * chi k))) (-(φ * chi k))

/-- The word after the cut. -/
def wd1 (k : ℝ) (b : Steps) (φ : ℝ) : Unit × (Stage × Bool) → Word := nwd (N47_2FinTip.tv k (fun _ : Unit => wd0 k b) 0 φ)

/-- The records of a cut at an interior tip. -/
def EvB (k : ℝ) (b : Steps) (φ : ℝ) : Set (Unit × (Stage × Bool)) :=
  {p | (N47_2FinTip.tv k (fun _ : Unit => wd0 k b) 0 φ ()).ready ∧ p.2 ∈ Ev}

theorem measurable_tv : Measurable (N47_2FinTip.tv k (fun _ : Unit => wd0 k b) 0 φ) := measurable_const

theorem measurable_ob : Measurable (ob k b φ s) :=
  (N40_1Fin.measurable_rcd (T := fun (_ : Unit) (_ : Stage) => (s : ℝ≥0∞)) (measurable_tv (k := k) (b := b) (φ := φ)) measurable_const).comp
    (measurable_const.prodMk (N42_1Fin.measurable_shift _))

theorem measurable_fd : Measurable (fd k b φ s) :=
  (N42_1Fin.measurable_shift _).comp
    ((N40_1Fin.measurable_nxt (T := fun (_ : Unit) (_ : Stage) => (s : ℝ≥0∞)) (measurable_tv (k := k) (b := b) (φ := φ)) measurable_const).comp
      (measurable_const.prodMk (N42_1Fin.measurable_shift _)))

theorem measurable_wd1 : Measurable (wd1 k b φ) := N40_1Fin.measurable_nwd measurable_tv

theorem measurableSet_EvB : MeasurableSet (EvB k b φ) :=
  (MeasurableSet.const _).inter (measurable_snd N40_1Fin.measurableSet_Ev)

/-- The first state is observed. -/
theorem fresh0 (hk : flowing k) (hb : b.valid) :
    Fresh (b.law.restrict univ) k (fun _ => ()) (fun _ : Unit => wd0 k b) fun ω => shift (c0 k b ω).h (0 * chi k) := by
  rw [Measure.restrict_univ]
  exact (strt0 hk hb).fr

theorem ob_key (hk : flowing k) (hb : b.valid) (φ : ℝ) (s : ℝ≥0) :
    ∀ᵐ ω ∂b.law, (ob k b φ s ω ∈ EvB k b φ ↔ (c0 k b ω).available k (sw φ s)) ∧
      ((c0 k b ω).available k (sw φ s) → (ob k b φ s ω).2.1 = RootData.stopped ((c0 k b ω).strand k φ) s ∧
        fd k b φ s ω = (cut (c0 k b ω) k (sw φ s)).h ∧ (cut (c0 k b ω) k (sw φ s)).w = wd1 k b φ (ob k b φ s ω) ∧
        (wd1 k b φ (ob k b φ s ω)).ordered) := by
  have := N40_1Fin.prob_b hk.1 hb
  filter_upwards [next_key hk MeasurableSet.univ (fresh0 hk hb) (ae_of_all _ fun ω _ => (strt0 hk hb).ob ω) φ s] with ω a1
  obtain ⟨a2, a3⟩ := a1 trivial
  refine ⟨a2, fun ha => ?_⟩
  obtain ⟨b1, -, b3, b4⟩ := a3 ha
  refine ⟨b1, ?_, b4.w, b4.ord⟩
  show shift (nxt k _ _ ((), shift ω (φ * chi k))) _ = _
  rw [show nxt k (N47_2FinTip.tv k (fun _ : Unit => wd0 k b) 0 φ) (fun _ _ => (s : ℝ≥0∞)) ((), shift ω (φ * chi k)) = _ from b3,
    N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]

/-- **The law of the field after the cut, given the record.** -/
theorem ob_law [StandardBorelSpace HField] [IsProbabilityMeasure b.law] (hk : flowing k) (hb : b.valid) (φ : ℝ) (s : ℝ≥0) :
    ∀ᵐ ω₀ ∂b.law, ob k b φ s ω₀ ∈ EvB k b φ →
      HasData (condExpKernel b.law (observed (ob k b φ s)) ω₀) (fd k b φ s) (dat k (wd1 k b φ (ob k b φ s ω₀)) φ) := by
  have hBm : MeasurableSet (ob k b φ s ⁻¹' EvB k b φ) := measurable_ob measurableSet_EvB
  have h1 := fresh_next (q := s) (B := ob k b φ s ⁻¹' EvB k b φ) hk MeasurableSet.univ hBm (fresh0 hk hb)
    (ae_of_all _ fun ω _ => (strt0 hk hb).ob ω) (by
      filter_upwards [ob_key hk hb φ s] with ω a1
      exact a1.1.trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
  have h2 : Fresh (b.law.restrict (ob k b φ s ⁻¹' EvB k b φ)) k (ob k b φ s) (wd1 k b φ)
      fun ω => shift (fd k b φ s ω) (φ * chi k) := by
    refine h1.congr ((ae_restrict_iff' hBm).2 ?_)
    filter_upwards [ob_key hk hb φ s] with ω a1 a2
    show shift (cut _ k (sw φ s)).h _ = _
    rw [(a1.2 (a1.1.1 a2)).2.1]
  filter_upwards [fibre_of_fresh measurable_ob measurableSet_EvB rfl ((N42_1Fin.measurable_shift _).comp measurable_fd) h2]
    with ω₀ a1 a2
  exact hasData_of_map hk.1 measurable_fd (a1 a2)

end IGBlueprint.Lib.N42_3Fin
