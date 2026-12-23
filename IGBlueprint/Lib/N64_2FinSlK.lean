import IGBlueprint.Lib.N64_2FinSlJ
import IGBlueprint.Lib.N47_2FinLawDis

/-!
# Node 64.2: `CellStep`

The chart of the cell, chosen measurably: `dz`. `fibre`: given the walks, the field in the cell has the law of its word. `draw_ae`: the piece
of the branch is the chord of the field. **`cellStep : CellStep`** is in `Lib/N64_2FinSlL.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open InteractingSLE.Sec7.Lemma725RefFull (dilField dilField_inv_dilField)

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField} {u τ : ℂ}

/-- The step data of the cell of a code. -/
def bz (K : ℝ) (v : Word) (y : Pk) : Steps := if h : ∃ b, BOK K v y b then h.choose else ⟨fun _ => 0, ∅⟩

/-- A chart where there is no cell. -/
def jk : RoundCell := ⟨roundOut Complex.I, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩

/-- **The chart of the cell.** -/
def dz (K : ℝ) (w : Word) (e : Sph) (V : HField → Curve × Curve) (G : Curve × Curve → Pk) (A : Set (Curve × Curve)) (g : HField) : RoundCell :=
  if V g ∈ A then cel (G (V g)) (bz K (wordAt K w e) (G (V g))) else jk

/-- The word of the cell. -/
def wz (K : ℝ) (y : Pk) : Word := (scaled K (rho y) y.2.1.v).innerWord K

theorem meas_rho : Measurable rho := by
  unfold rho
  exact Measurable.ite ((measurableSet_singleton (0 : ℂ)).preimage measurable_snd.snd.fst) measurable_const measurable_snd.snd.fst.norm

theorem meas_wz (hK : 4 < K) : Measurable (wz K) := measurable_scaled hK meas_rho rho_pos measurable_snd.fst.snd.snd.fst

theorem Cel.word {y : Pk} {b : Steps} (h : Cel K w e u τ g y b) : b.innerWord K = wz K y := scaled_word (rho_pos y) h.bok.2.1 h.bok.1

namespace Sel

variable [StandardBorelSpace HField] [IsProbabilityMeasure (w.field K)] {V : HField → Curve × Curve} {G : Curve × Curve → Pk}
  {A : Set (Curve × Curve)} (S : Sel K w e u τ V G A)
include S

/-- **The cell of a typical field.** -/
theorem cel_ae : ∀ᵐ g ∂w.field K, V g ∈ A → Cel K w e u τ g (G (V g)) (bz K (wordAt K w e) (G (V g))) := by
  filter_upwards [S.ae] with g ⟨a1, a2, a3, a4, a5, a6⟩ hA
  have b1 := S.hit _ hA
  have b2 := a5 hA
  obtain ⟨y, hy⟩ : ∃ y, y = G (V g) := ⟨_, rfl⟩
  rw [← hy] at b1 b2 ⊢
  rw [← a2] at b1 b2
  have b3 := a1.gap_of b2 b1.rel
  have b4 : ∃ b, BOK K (wordAt K w e) y b := by
    obtain ⟨b, c1, c2, c3, c4⟩ := (a1.stq S.nf).cell_inherits b1.rel S.hK.1 (rho_pos y) (base_inh S.hK.1)
    exact ⟨b, c1, c2, c3, c4 _⟩
  refine ⟨S.hK.1, S.he, S.h0, S.ov, a1, S.nf, b1, b3, ?_⟩
  unfold bz; rw [dite_eq_left b4]; exact b4.choose_spec

/-- **Given the walks, the field in the cell has the law of its word.** -/
theorem fibre : ∀ᵐ g₀ ∂w.field K, V g₀ ∈ A → (wz K (G (V g₀))).filling K ∧
    HasLawOn (condDistrib id V (w.field K) (V g₀)) (fun g => actR K (G (V g₀)).2.1 (rho (G (V g₀))) (outF K e g)) ((wz K (G (V g₀))).field K) ∧
    ∀ᵐ g ∂condDistrib id V (w.field K) (V g₀), Draw K (base K (wordAt K w e)) (wz K (G (V g₀))) (G (V g₀)).2.1 (rho (G (V g₀))) (outF K e g) := by
  have hK0 : 0 < K := by linarith [S.hK.1]
  have mO := (out_law (e := e) hK0 S.hw.1.1 S.he S.h0).1
  filter_upwards [S.ae, S.cel_ae, fix_ae S.mV S.cel_ae] with g₀ ⟨_, a2, a3, _, a5, _⟩ a6 a7 hA
  have b1 := a6 hA
  have b2 := (S.hit _ hA).rel
  have b3 := a3.law _ (a5 hA) _ b2
  set y := G (V g₀) with hy
  set κ := condDistrib id V (w.field K) (V g₀) with hκ
  set b := bz K (wordAt K w e) y with hb
  have hρ := rho_pos y
  have c1 : HasLawOn κ (fun g => y.2.1.act K (outF K e g)) (y.2.1.v.field K) := ⟨(b2.meas_act.comp mO).aemeasurable, by
    rw [← b3.1.2, Measure.map_map b2.meas_act mO]; rfl⟩
  have c2 : ∀ᵐ g ∂κ, y.2.1.act K (outF K e g) = dilField (inv_pos.2 hρ) (actR K y.2.1 (rho y) (outF K e g)) := by
    filter_upwards [a7] with g ⟨d1, d2⟩
    rw [d2] at d1
    have d3 := d1 hA
    rw [← d3.fldR, d3.fld, dilField_inv_dilField]
  obtain ⟨c3, -, c4⟩ := graph_dil S.hK.1 b1.bok.2.1 b2.leg.1 b1.bok.2.2.2.2.1 hρ (fun x _ _ _ => (b1.bok.1 x).symm) c1 c2
  rw [b1.word] at c3 c4
  refine ⟨b1.word ▸ b1.fill, c3, ?_⟩
  have c5 := ae_of_ae_map mO.aemeasurable ((b2.drm_iff hK0 b3.1).and b3.2)
  filter_upwards [c4, c5] with g ⟨d1, d2⟩ ⟨d3, d4⟩
  exact ⟨d3.2 d4, d1, by rw [mapOn_eq d1]; exact d2⟩

/-- The event of a cell with a condition on the code and the field. -/
theorem meas_ev' {Q : Set ({g // V g ∈ A} × HField)} (hQ : MeasurableSet Q) :
    MeasurableSet {g | ∀ h : V g ∈ A, ((⟨g, h⟩ : {g // V g ∈ A}), outF K e g) ∈ Q} := by
  have hK0 : 0 < K := by linarith [S.hK.1]
  have mO := (out_law (e := e) hK0 S.hw.1.1 S.he S.h0).1
  have hA : MeasurableSet {g | V g ∈ A} := S.mA.preimage S.mV
  have h1 : MeasurableSet {ω : {g // V g ∈ A} | (ω, outF K e ω.1) ∈ Q} := hQ.preimage (measurable_id.prodMk (mO.comp measurable_subtype_coe))
  have h2 := hA.compl.union (hA.subtype_image h1)
  convert h2 using 1
  ext g
  constructor
  · intro h
    by_cases h3 : V g ∈ A
    · exact Or.inr ⟨⟨g, h3⟩, h h3, rfl⟩
    · exact Or.inl h3
  · rintro (h | ⟨⟨g', h3⟩, h4, rfl⟩) h5
    exacts [absurd h5 h, h4]

/-- The codes on the event. -/
theorem fam : Measurable (fun ω : {g // V g ∈ A} => G (V ω.1)) := S.mG.comp (S.mV.comp measurable_subtype_coe)

theorem draw_ae : ∀ᵐ g ∂w.field K, V g ∈ A →
    Draw K (base K (wordAt K w e)) (wz K (G (V g))) (G (V g)).2.1 (rho (G (V g))) (outF K e g) := by
  have h1 := meas_draw (p := base K (wordAt K w e)) (Ω := {g // V g ∈ A}) S.hK.1 ((meas_wz S.hK.1).comp S.fam) (S.fam.snd.fst) (meas_rho.comp S.fam)
    (fun ω => rho_pos _) fun ω => (S.hit _ ω.2).rel
  refine through_law S.mV (S.meas_ev' h1).nullMeasurableSet ?_
  filter_upwards [S.fibre, fix_ae S.mV (ae_of_all _ fun _ => trivial)] with g₀ a1 a2
  by_cases hA : V g₀ ∈ A
  · obtain ⟨-, -, a3⟩ := a1 hA
    filter_upwards [a2, a3] with g ⟨_, b1⟩ b2 h
    show Draw K _ (wz K (G (V g))) (G (V g)).2.1 (rho (G (V g))) (outF K e g)
    rw [b1]; exact b2
  · filter_upwards [a2] with g ⟨_, b1⟩ h
    exact absurd (b1 ▸ h) hA

end Sel

end IGBlueprint.Lib.N64_2Fin
