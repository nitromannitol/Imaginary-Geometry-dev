import IGBlueprint.Lib.N78_XoneFinAsm
import IGBlueprint.Lib.N78_XoneCut
import IGBlueprint.Lib.N78_XoneDet
import IGBlueprint.Lib.N78_XoneMea
import IGBlueprint.Lib.N78_SexOpnTrf
import IGBlueprint.Lib.N78_SexOpnSel
import IGBlueprint.Lib.N78_SexOpnIso

/-!
# 78.1, `OpenPointStep` without 77.1: a known point in one lens

The second curve `B` is fixed, `A` is the first one. `fixed_of` is `N78_XoneFin.fixed` (same proof) for any datum `R A` which is determined by the
traversals of the other lenses and the traversal of `l` up to a ball. `known_missed`: this holds for a point which is a function of the capacity path of
`A` stopped at `t`, with the flag that the tip at `t` comes before the ball. The capacity `t` is any fixed number (`aem_rd`), not only almost every one.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_SexOpg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_XoneFin IGBlueprint.Lib.N78_SexOpn
open IGBlueprint.Lib.N77_5RayMeas (rayη measurable_rayη)

variable {p : PairParameters} {B : Curve} {M : Measure Curve} {C : Set Lens} {l : Lens}

/-- **`N78_XoneFin.fixed`** for any datum determined by the past. -/
theorem fixed_of (hp : p.good) [IsProbabilityMeasure M] (h : pairComponents' p B M) (hC : Cover B C) (hc : C.Countable)
    (hl : l ∈ C) (d : ℚ × ℚ × ℚ) (k : ℤ) {R : Curve → ℝ × ℂ} (hs : AEMeasurable R M)
    (hdet : ∀ A A', Good B A → Good B A' → (∀ j ∈ C, j ≠ l → trv B j A = trv B j A') →
      (trv B l A).through (bal d) = (trv B l A').through (bal d) → R A = R A') :
    ∀ᵐ A ∂M, ¬ Hit (bal d) ((R A).1, co l k (R A).2) (trv B l A) := by
  have : Countable C := hc.to_subtype
  have := N56_3Fin.borel_curve
  set S : Set C := {j | j ≠ ⟨l, hl⟩} with hS
  have hX : ∀ j : C, AEMeasurable (trv B j.1) M := fun j => aem_trv h (hC.1 j.2)
  have hY := hX ⟨l, hl⟩
  set X : Curve → S → Curve := fun A j => trv B j.1.1 A with hXd
  have hXm : AEMeasurable X M := aemeasurable_pi_iff.2 fun j => hX j.1
  have hind : IndepFun X (trv B l) M := (N77_5FinPrd.Flw.indep_rest (indep_trv h hC) hX (i₀ := ⟨l, hl⟩) (S := S) (by simp [hS])).symm
  have hth := N37_3.measurable_through (isClosed_bal d)
  have hT : AEMeasurable (fun A => (X A, (trv B l A).through (bal d))) M := hXm.prodMk (hth.comp_aemeasurable hY)
  obtain ⟨g, hg, hge⟩ := N81_3Fin.factor_of (P := M) hT.measurable_mk hs
    (G := {A | Good B A ∧ (X A, (trv B l A).through (bal d)) = hT.mk _ A}) (by filter_upwards [ae_good h, hT.ae_eq_mk] with A h1 h2 using ⟨h1, h2⟩) (by
      rintro A ⟨a1, a2⟩ A' ⟨b1, b2⟩ e
      rw [← a2, ← b2] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact hdet A A' a1 b1 (fun j hj hne => congrFun e1 ⟨⟨j, hj⟩, fun e => hne (congrArg Subtype.val e)⟩) e2)
  have hv : l.valid := (hC.1 hl).1.1
  have hco := meas_co hv k
  set Q : ((S → Curve) × Curve) → Prop := fun z => ¬ Hit (bal d) ((g (z.1, z.2.through (bal d))).1, co l k (g (z.1, z.2.through (bal d))).2) z.2 with hQ
  have hgm : Measurable fun z : (S → Curve) × Curve => g (z.1, z.2.through (bal d)) := hg.comp (measurable_fst.prodMk (hth.comp measurable_snd))
  have hQm : MeasurableSet {z | Q z} :=
    ((((measurable_fst.comp hgm).prodMk (hco.comp (measurable_snd.comp hgm))).prodMk measurable_snd) (meas_hit d)).compl
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hXm hY).1 hind
  have hP1 : IsProbabilityMeasure (M.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have hP2 : IsProbabilityMeasure (M.map (trv B l)) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have hch : M.map (trv B l) = chordal p.q p.word := (h.2.1 l (hC.1 hl)).2
  have h1 : ∀ᵐ z ∂M.map (fun A => (X A, trv B l A)), Q z := by
    rw [hlaw, Measure.ae_prod_iff_ae_ae hQm]
    refine .of_forall fun x => ?_
    rw [hch]
    filter_upwards [N78_XoneCut.cutStep p hp d (fun y => co l k (g (x, y)).2)
      (hco.comp (measurable_snd.comp (hg.comp measurable_prodMk_left)))] with y hy
    exact fun hh => hh.2.2 (hy hh.2.1)
  filter_upwards [ae_of_ae_map (hXm.prodMk hY) h1, hge, hT.ae_eq_mk] with A a1 a2 a3
  rw [← a3] at a2
  simp only [hQ] at a1
  rwa [a2] at a1

/-- The tip with its flag is measurable at every fixed capacity. -/
theorem aem_rd (hp : p.good) [IsProbabilityMeasure M] (h : pairComponents' p B M) (hl : l ∈ Lns B) (d : ℚ × ℚ × ℚ) (s : ℝ) :
    AEMeasurable (fun A => rd B l d A s) M := by
  have hG := ae_good h
  obtain ⟨A₀, hA₀⟩ := hG.exists
  let f : N77_1Fin.Ln := ⟨(heldLift' B).pos, (core_of_ordered hA₀.1).lf.cont⟩
  have hm : Measurable fun A : Curve => (A, s) := measurable_id.prodMk measurable_const
  have h1 : AEMeasurable (fun A => N78_XoneMea.run f (A, s)) M := (N78_XoneMea.aem_run f (M.map fun A => (A, s))).comp_measurable hm
  refine (N78_XoneMea.meas_read.comp_aemeasurable (h1.prodMk (N78_XoneMea.aem_fin hp h hl d))).congr ?_
  filter_upwards [hG] with A hA
  obtain ⟨w, hw, h2, h3⟩ := N78_XoneMea.exists_rd hA s
  show N78_XoneMea.read (N78_XoneMea.run f (A, s), _) = _
  rw [N78_XoneMea.run_eq (f := f) hw]
  unfold N78_XoneMea.read rd
  rw [← h2]
  exact if_congr (h3 l d).symm rfl rfl

/-- The capacity path of a good curve. -/
theorem rayη_good {A : Curve} (h : Good B A) : ⇑(rayη A) = (coordinateRay A).η := by
  obtain ⟨-, -, -, -, hg, ht, hp, -⟩ := ray_of_lined ⟨_, (cuts_of_ordered h.1).2, h.1.2.1⟩
  have := rayη_path hg ht
  rwa [hp] at this

theorem rayη_clk {A : Curve} (h : Good B A) (t : ℝ) : rayη A t = Complex.exp ((bl B A).pos (clk B A t)) := by
  rw [rayη_good h]; exact clk_spec h t

/-- The logarithm of the known point, with the flag that the tip at `t` comes before the ball. -/
def kn (B : Curve) (l : Lens) (d : ℚ × ℚ × ℚ) (Φ : C(ℝ, ℂ) → ℂ) (t : ℝ) (A : Curve) : ℝ × ℂ :=
  if Bef B l d A t then (1, Complex.log (Φ (rayη A))) else (0, 0)

/-- **A known point is missed in a lens after the ball.** -/
theorem known_missed (hp : p.good) [IsProbabilityMeasure M] (h : pairComponents' p B M) (hC : Cover B C) (hc : C.Countable) (t : ℝ)
    {Φ : C(ℝ, ℂ) → ℂ} (hΦ : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → AEMeasurable Φ μ) (hst : ∀ f, Φ (stop t f) = Φ f) :
    ∀ᵐ A ∂M, ∀ l ∈ C, ∀ (d : ℚ × ℚ × ℚ) (k : ℤ), ¬ Hit (bal d) ((kn B l d Φ t A).1, co l k (kn B l d Φ t A).2) (trv B l A) := by
  refine (ae_ball_iff hc).2 fun l hl => ae_all_iff.2 fun d => ae_all_iff.2 fun k => fixed_of hp h hC hc hl d k ?_ ?_
  · have h1 := aem_rd hp h (hC.1 hl) d t
    have h2 : AEMeasurable (fun A => Complex.log (Φ (rayη A))) M :=
      Complex.measurable_log.comp_aemeasurable ((hΦ (M.map rayη) inferInstance).comp_measurable measurable_rayη)
    have h3 : Measurable fun z : (ℝ × ℂ) × ℂ => if z.1.1 = 1 then ((1 : ℝ), z.2) else (0, 0) :=
      Measurable.ite ((measurable_fst.comp measurable_fst) (measurableSet_singleton 1)) (measurable_const.prodMk measurable_snd) measurable_const
    refine (h3.comp_aemeasurable (h1.prodMk h2)).congr (.of_forall fun A => ?_)
    show (if (rd B l d A t).1 = 1 then _ else _) = _
    unfold kn rd
    by_cases hb : Bef B l d A t
    · simp [hb]
    · simp [hb]
  · intro A A' hA hA' e1 e2
    have k1 := N78_XoneFin.detStep B C hC l hl d A A' hA hA' e1 e2
    have k2 := N78_XoneFin.detStep B C hC l hl d A' A hA' hA (fun j hj hne => (e1 j hj hne).symm) e2.symm
    unfold kn
    by_cases hb : Bef B l d A t
    · rw [ite_eq_left hb, ite_eq_left (k1 t hb).1]
      have e3 : stop t (rayη A) = stop t (rayη A') := by
        ext r
        have hr : Bef B l d A (min r t) := by
          obtain ⟨u, hu, hu'⟩ := hb
          exact ⟨u, ((clk B A).monotone (min_le_right _ _)).trans hu, hu'⟩
        show rayη A (min r t) = rayη A' (min r t)
        rw [rayη_clk hA, rayη_clk hA']
        exact congrArg Complex.exp (k1 _ hr).2.symm
      rw [← hst (rayη A), e3, hst]
    · rw [ite_eq_right hb, ite_eq_right fun hb' => hb (k2 t hb').1]

end IGBlueprint.Lib.N78_SexOpg
