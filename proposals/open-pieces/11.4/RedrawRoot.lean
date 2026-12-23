import IGBlueprint.Lib.N11_4Glue
import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.N11_4Models

/-! 11.4, `RedrawStmt` of `RootCheck.lean (us, 23 Dec). Paper: `RedrawStmt-paper.md.

`redraw : RedrawDensity → RedrawStmt`, proved. `RedrawDensity` is the content of the redraw half of
lem:stripfactor as a reference kernel `B`, an exterior kernel `E` and a bounded log factor `g`.
It is NOT proved: it splits into the departure, middle and arrival frames of the paper note. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Root11_4R
open IGBlueprint IGBlueprint.Lib.N11_4

/-- As in RootCheck. -/
def Admissible (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  (∀ e, (A e).valid p e L) ∧ ∀ e, Modelled (A e) p e L

/-- As in RootCheck. -/
def RedrawStmt : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Data), 0 < M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          RedrawFactor C p k L D M (G C D)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ (z t : Output) (b : WalkEnds),
            ((z.1, b), z.2) ∈ (G C D).T2 → ((t.1, b), t.2) ∈ (G C D).T2 →
            C.matchEnds p L D R z t →
            tv ((G C D).L2 ((z.1, b), z.2)) ((G C D).L2 ((t.1, b), t.2)) < ε

/-- The chord that is redrawn between the shields `S`, as chord data: the start of the gate steps. -/
def trueData (p : Profile) (k : ℝ) (S : Shields) : ChordData :=
  ⟨Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right), betweenChart S.1 S.2⟩

theorem redraw_eq (p : Profile) (k : ℝ) (S : Shields) : p.redraw k S = (trueData p k S).law k := rfl

abbrev Key := (Walks × WalkEnds) × Curve
abbrev Miss := Ends × OutsideAux

/-- Reference law of the record, exterior kernel with the auxiliary pieces, log factor, good set. -/
structure Ref where
  B : Kernel Walks Curve
  E : Kernel Key Miss
  g : Key → Miss → ℝ
  T : Set Key
  finB : IsFiniteKernel B
  finE : IsFiniteKernel E
  g_meas : Measurable (Function.uncurry g)
  g_bdd : ∃ K : ℝ, ∀ t c, |g t c| ≤ K
  T_meas : MeasurableSet T

attribute [instance] Ref.finB Ref.finE

def Ref.dens (Q : Ref) (t : Key) (c : Miss) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Q.g t c))

lemma Ref.dens_meas (Q : Ref) : Measurable (Function.uncurry Q.dens) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp Q.g_meas)

/-- The density kernel of the missing ends: the factor integrated over the auxiliary pieces. -/
def Ref.L (Q : Ref) : Kernel Key Ends := (Q.E.withDensity Q.dens).map Prod.fst

structure Ref.Holds (Q : Ref) {A : Scheme} (C : Copy A) (p : Profile) (k L D M : ℝ) : Prop where
  bdd : ∀ t c, |Q.g t c| ≤ M
  mass : ∀ t, (Q.E t).real univ ≤ M
  low : ∀ t ∈ Q.T, 1/M ≤ (Q.E t).real univ
  law : ∀ w ∈ C.wTest p L D,
    AEMeasurable (midEnds C L D) ((p.redraw k (shields w)).restrict (C.mTest L D true false)) ∧
    ((p.redraw k (shields w)).restrict (C.mTest L D true false)).map (midEnds C L D) =
      Q.B (recEnds C p L D w).1 ⊗ₘ Q.L.comap (fun Y => (recEnds C p L D w, Y)) (by fun_prop) ∧
    ∀ᵐ Y ∂Q.B (recEnds C p L D w).1, (recEnds C p L D w, Y) ∈ Q.T

def RedrawDensity : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ (M D₀ : ℝ) (Q : Copy A → ℝ → Ref), 0 < M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          (Q C D).Holds C p k L D M) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ (z t : Output) (b : WalkEnds),
            ((z.1, b), z.2) ∈ (Q C D).T → ((t.1, b), t.2) ∈ (Q C D).T →
            C.matchEnds p L D R z t →
            (Q C D).E ((z.1, b), z.2) = (Q C D).E ((t.1, b), t.2) ∧
            ∀ᵐ c ∂(Q C D).E ((z.1, b), z.2),
              |(Q C D).g ((z.1, b), z.2) c - (Q C D).g ((t.1, b), t.2) c| < ε

/-! ### From a bounded factor to the mass and variation bounds -/

lemma Ref.L_apply (Q : Ref) (t : Key) {S : Set Ends} (hS : MeasurableSet S) :
    (Q.L t).real S = ∫ c in Prod.fst ⁻¹' S, Real.exp (Q.g t c) ∂Q.E t := by
  have hm : Measurable fun c => Real.exp (Q.g t c) :=
    Real.measurable_exp.comp (Q.g_meas.comp measurable_prodMk_left)
  have h1 : (Q.L t) S = ∫⁻ c in Prod.fst ⁻¹' S, ENNReal.ofReal (Real.exp (Q.g t c)) ∂Q.E t := by
    obtain ⟨K, hK⟩ := Q.g_bdd
    haveI : IsFiniteKernel (Q.E.withDensity Q.dens) := by
      refine Kernel.isFiniteKernel_withDensity_of_bounded Q.E
        (B := ENNReal.ofReal (Real.exp K)) ENNReal.ofReal_ne_top fun a c => ?_
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hK a c)))
    unfold Ref.L
    rw [Kernel.map_apply' _ measurable_fst _ hS,
      Kernel.withDensity_apply' _ Q.dens_meas]
    rfl
  rw [measureReal_def, h1, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hm.aestronglyMeasurable]

lemma Ref.finL (Q : Ref) : IsFiniteKernel Q.L := by
  obtain ⟨K, hK⟩ := Q.g_bdd
  haveI : IsFiniteKernel (Q.E.withDensity Q.dens) := by
    refine Kernel.isFiniteKernel_withDensity_of_bounded Q.E
      (B := ENNReal.ofReal (Real.exp K)) ENNReal.ofReal_ne_top fun a c => ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hK a c)))
  unfold Ref.L
  exact Kernel.IsFiniteKernel.map _ _

lemma Ref.integrable (Q : Ref) (t s : Key) :
    Integrable (fun c => Real.exp (Q.g s c)) (Q.E t) := by
  obtain ⟨K, hK⟩ := Q.g_bdd
  refine Integrable.of_bound
    (Real.measurable_exp.comp (Q.g_meas.comp measurable_prodMk_left)).aestronglyMeasurable
    (Real.exp K) (Eventually.of_forall fun c => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hK s c))

lemma abs_exp_sub {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have key : ∀ x y : ℝ, x ≤ M → y ≤ x → |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
    intro x y hx hy
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hy)), abs_of_nonneg (sub_nonneg.2 hy)]
    have h1 : Real.exp x * ((y - x) + 1) ≤ Real.exp y := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
      rwa [← Real.exp_add, add_sub_cancel] at h
    have h2 : Real.exp x * (x - y) ≤ Real.exp M * (x - y) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (sub_nonneg.2 hy)
    nlinarith
  rcases le_total b a with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a]; exact key b a hb h

theorem redraw (h : RedrawDensity) : RedrawStmt := by
  intro h1 h3 k hk p hp hw
  filter_upwards [h h1 h3 k hk p hp hw] with L hL
  intro A hA
  obtain ⟨M, D₀, Q, hM, hD, hQ, hloc⟩ := hL A hA
  let G : Copy A → ℝ → Data := fun C D =>
    { B1 := 0, B2 := (Q C D).B, L1 := 0, L2 := (Q C D).L, T1 := fun _ _ => ∅, T2 := (Q C D).T,
      finB1 := inferInstance, finB2 := (Q C D).finB, finL1 := inferInstance,
      finL2 := (Q C D).finL }
  have hMe : 0 < M * Real.exp M := mul_pos hM (Real.exp_pos _)
  refine ⟨M * Real.exp M, D₀, G, hMe, hD, fun C hC D hD' hc => ?_, fun ε hε => ?_⟩
  · have H := hQ C hC D hD' hc
    refine ⟨H.law, (Q C D).T_meas, fun t ht => ?_⟩
    change ((Q C D).L t).real univ ≤ _ ∧ _ ≤ ((Q C D).L t).real univ
    rw [(Q C D).L_apply t MeasurableSet.univ, preimage_univ, setIntegral_univ]
    have up : ∫ c, Real.exp ((Q C D).g t c) ∂(Q C D).E t ≤
        ∫ _, Real.exp M ∂(Q C D).E t :=
      integral_mono ((Q C D).integrable t t) (integrable_const _) fun c =>
        Real.exp_le_exp.2 ((le_abs_self _).trans (H.bdd t c))
    have lo : ∫ _, Real.exp (-M) ∂(Q C D).E t ≤
        ∫ c, Real.exp ((Q C D).g t c) ∂(Q C D).E t :=
      integral_mono (integrable_const _) ((Q C D).integrable t t) fun c =>
        Real.exp_le_exp.2 (neg_le_of_abs_le (H.bdd t c))
    rw [integral_const, smul_eq_mul] at up lo
    constructor
    · exact up.trans (mul_le_mul_of_nonneg_right (H.mass t) (Real.exp_pos _).le)
    · refine le_trans ?_ lo
      have e : 1 / (M * Real.exp M) = 1 / M * Real.exp (-M) := by
        rw [Real.exp_neg]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (H.low t ht) (Real.exp_pos _).le
  · set δ := ε / (2 * (M * Real.exp M)) with hδ
    have hδ0 : 0 < δ := div_pos hε (mul_pos two_pos hMe)
    filter_upwards [hloc δ hδ0, eventually_ge_atTop (20*L)] with R hR hR20
    intro C hC D hD' hc z t b hz ht hm
    -- the variation bound uses the estimates of `Holds`, at the clearance `D - 40 L`
    have hc' : p.clearEnds (D - 40*L) :=
      ⟨lt_of_lt_of_le hc.1 (by linarith), fun s i => (hc.2 s i).trans_le (by linarith)⟩
    have H := hQ C hC D hD' hc'
    obtain ⟨hE, hg⟩ := hR C hC D hD' hc z t b hz ht hm
    set t1 : Key := ((z.1, b), z.2)
    set t2 : Key := ((t.1, b), t.2)
    have bound : tv ((Q C D).L t1) ((Q C D).L t2) ≤ Real.exp M * δ * M := by
      refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
      rintro r ⟨S, hS, rfl⟩
      change |((Q C D).L t1).real S - ((Q C D).L t2).real S| ≤ _
      rw [(Q C D).L_apply t1 hS, (Q C D).L_apply t2 hS, ← hE,
        ← integral_sub ((Q C D).integrable t1 t1).integrableOn
          ((Q C D).integrable t1 t2).integrableOn, ← Real.norm_eq_abs]
      have hb : ∀ᵐ c ∂((Q C D).E t1).restrict (Prod.fst ⁻¹' S),
          ‖Real.exp ((Q C D).g t1 c) - Real.exp ((Q C D).g t2 c)‖ ≤ Real.exp M * δ := by
        refine ae_restrict_of_ae (hg.mono fun c hc => ?_)
        rw [Real.norm_eq_abs]
        refine (abs_exp_sub ((le_abs_self _).trans (H.bdd t1 c))
          ((le_abs_self _).trans (H.bdd t2 c))).trans ?_
        exact mul_le_mul_of_nonneg_left hc.le (Real.exp_pos _).le
      refine (norm_integral_le_of_norm_le_const hb).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le hδ0.le)
      rw [measureReal_restrict_apply_univ]
      exact (measureReal_mono (subset_univ _)).trans (H.mass t1)
    refine bound.trans_lt ?_
    have e : Real.exp M * δ * M = ε / 2 := by
      rw [hδ]; field_simp
    rw [e]; linarith

end IGBlueprint.Root11_4R

end

#print axioms IGBlueprint.Root11_4R.redraw
