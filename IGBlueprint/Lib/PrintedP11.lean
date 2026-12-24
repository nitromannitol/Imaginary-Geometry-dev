import IGBlueprint.S23
import IGBlueprint.S26Inverse
import IGBlueprint.S27Common
import IGBlueprint.S28Graph
import IGBlueprint.S29Three
import IGBlueprint.S29Off
import IGBlueprint.S30Observation
import IGBlueprint.S31Inverse
import IGBlueprint.S56Circle
import IGBlueprint.Lib.PrintedIV1_10Punct
import IGBlueprint.Lib.P6bTheorem
import IGBlueprint.Lib.PrintedIV1_1Domain
import IGBlueprint.Lib.PrintedP7Outer
import IGBlueprint.Lib.N28_2FinJoint
import IGBlueprint.Lib.N11_3FinStp

/-!
# Theorems 1.6 (proper domain), 1.7, 1.8, 1.9 and 1.10 of Imaginary Geometry IV

Summary statements, assembled from the nodes. All starts are interior points of the window.
Where a theorem says less than the print, the comment above it says so. The bound for two lines
which both start at the singularity is in a file of its own.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_6Fin

/-! ## 1.6 in a proper domain -/

/-- The change of sign of the field. -/
def flipIn (U : Window) (x : Ray × Fld U) : Ray × Fld U := (x.1, -x.2)

/-- A coupling of the field `h` of `U` and the counterflow line from `z`: the seed reads `-h`,
whose boundary values are `-m`. -/
def CounterDomainAt (p : Seed) (U : Window) (m : ℂ → ℝ) (z : ℂ)
    (J : Measure (Ray × Fld U)) : Prop :=
  AEMeasurable (flipIn U) J ∧ DomainAt p U (fun w => -m w) z (J.map (flipIn U))

private theorem measurable_neg_field (U : Window) : Measurable fun f : Fld U => -f := by
  rw [IGBlueprint.Lib.N25_2.measurable_fld_iff]
  intro φ
  exact (IGBlueprint.Lib.N25_2.measurable_eval φ).neg

private def negField (U : Window) : Fld U ≃ᵐ Fld U where
  toFun f := -f
  invFun f := -f
  left_inv f := neg_neg f
  right_inv f := neg_neg f
  measurable_toFun := measurable_neg_field U
  measurable_invFun := measurable_neg_field U

private theorem gff_neg {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fld U} {m : ℂ → ℝ} (hG : GFF P h (fun w => -m w)) : GFF P (fun ω => -h ω) m := by
  obtain ⟨hP, hh, hZ⟩ := hG
  have e : (fun (φ : Test U) ω => (-h ω) φ - ∫ w, m w * φ w) =
      fun φ ω => -(h ω φ - ∫ w, -m w * φ w) := by
    funext φ ω
    have e1 : (-h ω) φ = -(h ω φ) := rfl
    have e2 : ∫ w, -m w * φ w = -∫ w, m w * φ w := by
      simp only [neg_mul, integral_neg]
    rw [e1, e2]; ring
  refine ⟨hP, (measurable_neg_field U).comp hh, ?_⟩
  rw [e]
  refine ⟨fun φ => (hZ.measurable φ).neg, ?_, fun φ => ?_, fun φ ψ => ?_⟩
  · have h1 := hZ.gaussian.smul (fun _ => (-1 : ℝ))
    simpa only [neg_smul, one_smul] using h1
  · rw [integral_neg, hZ.centered, neg_zero]
  · rw [ProbabilityTheory.covariance_fun_neg_left, ProbabilityTheory.covariance_fun_neg_right,
      neg_neg]
    exact hZ.covariance_eq φ ψ

private theorem counter_good {K α β : ℝ} (hK : 4 < K) (ha : α < chi K) :
    (Seed.counter K α β).good := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (by linarith)
  have h1 : chi K * Real.sqrt K = 2 - K / 2 := by
    change (2 / Real.sqrt K - Real.sqrt K / 2) * Real.sqrt K = _
    rw [sub_mul, div_mul_cancel₀ _ hs.ne', div_mul_eq_mul_div, hsq]
  have h2 : α * Real.sqrt K < 2 - K / 2 := h1 ▸ mul_lt_mul_of_pos_right ha hs
  have h3 : fullTurn * α / lam K = 2 * (α * Real.sqrt K) := by
    change 2 * Real.pi * α / (Real.pi / Real.sqrt K) = _
    field_simp
  refine ⟨show 0 < K by linarith, show -2 < 2 - K - fullTurn * α / lam K from ?_⟩
  rw [h3]
  linarith

/-- Theorem 1.6 in a proper domain. Uniqueness is narrowed as for Theorem 1.1. The conditional law
of the field given the path is in `ExitPrescription`, for the field of the other sign: on every
window it holds for the stopped coupling and fixes it. -/
theorem counter_domain (K α β : ℝ) (hK : 4 < K) (ha : α < chi K)
    (U : Window) (m : ℂ → ℝ) (z : ℂ) (hG : Greenian U) (hU : U ≠ ⊤) (hc : IsConnected (points U))
    (hm : Harmonic (points U) m) (hz : z ∈ points U) :
    let p := Seed.counter K α β
    let D := around U z
    let m' := fun w => -m (w+z)
    p.good ∧ ∃ J : Measure (Ray × Fld U), CounterDomainAt p U m z J ∧ GFF J Prod.snd m ∧
      Exhausts D (exhauster D) ∧
      (∀ V, exitWindow V D → ExitPrescription p m' V (exitJoint p m' V D) ∧
        ∀ J'' : Measure (ExitPair D), ExitPrescription p m' V J'' → J'' = exitJoint p m' V D) ∧
      (∀ J', CounterDomainAt p U m z J' → J' = J) ∧
      (α ≤ -3*chi (dual K)/2 → Recovers J Prod.snd (fun x => Ray.code D x.1)) := by
  intro p D m'
  have hp : p.good := counter_good hK ha
  have hmn : Harmonic (points U) (fun w => -m w) := fun w hw => (hm w hw).neg
  have hD : properData D m' := by
    have h := IGBlueprint.Lib.N30_2Around.properData_around (m := fun w => -m w) (z := z) 0
      hG hU hc hmn hz
    simpa only [add_zero] using h
  obtain ⟨hloc, hexh, hmax, -⟩ := n22_1 p D m' hp hD
  have hE : Exhausts D (exhauster D) := Classical.epsilon_spec hexh
  obtain ⟨J0, hJ0, huniq⟩ := hmax _ hE
  have hmaxeq : maximal p D m' = J0 := huniq _ (Classical.epsilon_spec (hmax _ hE).exists)
  have hprob : IsProbabilityMeasure J0 := hJ0.1
  have hex : ∀ V, exitWindow V D → ExitPrescription p m' V (exitJoint p m' V D) := fun V hV =>
    Classical.epsilon_spec (hloc V hV).1.exists
  -- the coupling for the field of the other sign, and its flip
  set I := J0.map (pairFrom U z) with hI
  have hIprob : IsProbabilityMeasure I :=
    (Measure.isProbabilityMeasure_map_iff (pairFrom U z).measurable.aemeasurable).2 hprob
  have hseen : I.map (seenFromIn U z) = J0 := by
    rw [← coe_pairFrom_symm]
    exact (pairFrom U z).map_symm_map
  set F : (Ray × Fld U) ≃ᵐ (Ray × Fld U) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ray) (negField U) with hF
  have hFflip : ⇑F = flipIn U := rfl
  have hFF : ∀ Q : Measure (Ray × Fld U), (Q.map F).map F = Q := fun Q => by
    rw [Measure.map_map F.measurable F.measurable,
      show ⇑F ∘ ⇑F = id from funext fun x => Prod.ext rfl (neg_neg x.2), Measure.map_id]
  set J := I.map F with hJ
  have hback : J.map (flipIn U) = I := by rw [← hFflip]; exact hFF I
  have hJprob : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff F.measurable.aemeasurable).2 hIprob
  have hmc : ContinuousOn m (points U) := fun w hw =>
    (hm w hw).1.continuousAt.continuousWithinAt
  have hml : LocallyIntegrableOn m (points U) := hmc.locallyIntegrableOn U.isOpen.measurableSet
  -- the field of the unflipped coupling
  have hGI : GFF I Prod.snd (fun w => -m w) := by
    have hm'l : LocallyIntegrableOn m' (points D) :=
      IGBlueprint.Lib.N22_1Fin.locallyIntegrableOn_of_proper hD
    have hV := (hex _ (hE.1 0).1).1
    have hpm : Measurable fun x : MaxPair D => (x.1 0, x.2) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
    have hsnd : (exitJoint p m' (exhauster D 0) D).map Prod.snd = J0.map Prod.snd := by
      rw [← (hJ0.2.2 0).2, Measure.map_map measurable_snd hpm]
      rfl
    have h0 : J0.map Prod.snd = gffLaw D m' := by
      rw [← hsnd]
      exact IGBlueprint.Lib.N27_4.link_gff_law hD.1.2 hm'l hV
    have h1 : (gffLaw U (fun w => -m w)).map (moveField D z 0) = gffLaw D m' := by
      have h := IGBlueprint.Lib.N28_2Fin.moveField_law (z := z) (c := 0) (m := fun w => -m w)
        hG hmc.neg
      simpa only [add_zero] using h
    have h2 : I.map Prod.snd = gffLaw U (fun w => -m w) := by
      have e : I.map Prod.snd = (J0.map Prod.snd).map (fieldFrom U z) := by
        rw [hI, Measure.map_map measurable_snd (pairFrom U z).measurable,
          Measure.map_map (fieldFrom U z).measurable measurable_snd]
        rfl
      rw [e, h0, ← h1]
      exact (fieldFrom U z).map_map_symm
    refine IGBlueprint.Lib.N22_1Fin.gff_map hml.neg
      (IGBlueprint.Lib.N25_2.gff_gffLaw hG.2 hml.neg) hIprob measurable_snd ?_
    rw [h2, Measure.map_id]
  have hGJ : GFF J Prod.snd m := by
    refine IGBlueprint.Lib.N22_1Fin.gff_map hml (gff_neg hGI) hJprob measurable_snd ?_
    rw [hJ, Measure.map_map measurable_snd F.measurable]
    rfl
  refine ⟨hp, J, ⟨?_, ?_⟩, hGJ, hE, fun V hV => ⟨hex V hV, fun Q hQ =>
    (hloc V hV).1.unique hQ (hex V hV)⟩, fun J' hJ' => ?_, fun hα => ?_⟩
  · rw [← hFflip]; exact F.measurable.aemeasurable
  · rw [hback]
    refine ⟨?_, by rw [hseen]; exact hJ0⟩
    rw [← coe_pairFrom_symm]
    exact (pairFrom U z).symm.measurable.aemeasurable
  · have h1 : (J'.map (flipIn U)).map (seenFromIn U z) = J0 := huniq _ hJ'.2.2
    rw [← coe_pairFrom_symm] at h1
    have h2 : J'.map (flipIn U) = I := by
      rw [hI, ← h1]
      exact ((pairFrom U z).map_map_symm).symm
    rw [← hFflip] at h2
    rw [hJ, ← h2, hFF]
  · obtain ⟨-, -, -, -, -, -, hg, -⟩ := n56_5 K α β hK hα
    have h := (hg D m' hD).1
    unfold ProperGraph at h
    rw [hmaxeq] at h
    obtain ⟨-, f, hf, hfJ⟩ := h
    have hred : Measurable fun g : Fld U => moveField D z 0 (-g) :=
      (IGBlueprint.Lib.N28_2Fin.measurable_moveField (c := 0)
        IGBlueprint.Lib.N28_2Fin.around_maps).comp (measurable_neg_field U)
    refine ⟨measurable_snd.aemeasurable, fun g => f (reduceField p.r (moveField D z 0 (-g))),
      hf.comp ((measurable_reduceField D p.r).comp hred), ?_⟩
    have hJE : J = J0.map ((pairFrom U z).trans F) := by
      rw [hJ, hI, Measure.map_map F.measurable (pairFrom U z).measurable]
      rfl
    rw [hJE]
    refine ((pairFrom U z).trans F).measurableEmbedding.ae_map_iff.2 ?_
    filter_upwards [hfJ] with x hx
    have h1 := congrArg Prod.snd (seen_pairFrom U z x)
    have h2 : - -(pairFrom U z x).2 = (pairFrom U z x).2 := neg_neg _
    change f (reduceField p.r (moveField D z 0 (- -(pairFrom U z x).2))) = Ray.code D x.1
    rw [h2, show moveField D z 0 (pairFrom U z x).2 = x.2 from h1]
    exact hx

/-! ## 1.7: two flow lines meet -/

variable {Ω : Type} [MeasurableSpace Ω]

private theorem add_mem_of_around {U : Window} {z w : ℂ} (h : w ∈ points (around U z)) :
    w + z ∈ points U := by
  unfold around at h
  split_ifs at h with hU
  · subst hU; trivial
  · have ho : IsOpen {v : ℂ | v + z ∈ points U} :=
      U.isOpen.preimage (continuous_id.add continuous_const)
    have e : points (win {v : ℂ | v + z ∈ points U}) = {v : ℂ | v + z ∈ points U} :=
      interior_eq_iff_isOpen.2 ho
    rw [e] at h
    exact h

/-- Two pieces of passages which are the same curve start at the same point. -/
private theorem piece_start_eq {a b : Passage} {u s v t : ℝ} (ha : ContinuousOn a.pos (Icc u s))
    (hb : ContinuousOn b.pos (Icc v t)) (hus : u ≤ s) (hvt : v ≤ t)
    (h : a.piece u s = b.piece v t) : a.pos u = b.pos v := by
  have key : ∀ (c : Passage) (p q : ℝ), ContinuousOn c.pos (Icc p q) → p ≤ q →
      (c.piece p q).start = pt (c.pos p) := by
    intro c p q hc hpq
    have h1 : ContinuousOn (fun x : ℝ => pt (c.pos (p + (q - p) * x))) unitInterval := by
      refine OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) fun x hx => ?_)
      have h0 : 0 ≤ (q - p) * x := mul_nonneg (by linarith) hx.1
      have h2 : (q - p) * x ≤ q - p := mul_le_of_le_one_right (by linarith) hx.2
      exact ⟨by linarith, by linarith⟩
    have h3 := (IGBlueprint.Lib.N11_3Fin.ends_ofFun h1).1
    simp only [mul_zero, add_zero] at h3
    exact h3
  have h4 := congrArg Curve.start h
  rw [key a u s ha hus, key b v t hb hvt] at h4
  exact OnePoint.coe_injective h4

/-- Theorem 1.7 for two flow lines from interior points. The line from `z 0` is the one which is
there (the print's second path), the line from `z 1` is the one which arrives. `rule` says: the
height gap `Δ` at the contact lies in `(-π χ, 2 λ - π χ)`, the side of the contact giving its sign;
`Δ < 0` if and only if the lines cross there, `Δ = 0` if and only if they leave together,
`Δ > 0` if and only if the arriving line stays on one side.

The rule is given twice: at a first hit of a line which is there up to a time `T` (`firstAt`), and
at every contact which both lines visit freshly (`freshAt`), so also at a fresh hit after any
stopping time. At a fresh contact either the two lines arrive together, and then they agree before
and after it, or they do not, and the rule holds.

**Two places where this says less than the print.**
1. The print takes any stopping time at which the arriving line hits the other. A hit whose visits
are neither fresh nor the first hit after `T` is not covered: a double point of the line which is
there (`κ > 8/3`) and a hit at its tip `s = T` need an argument which no node has.
2. The print says that merged lines do not separate afterwards. Here: if the two lines agree just
before a point which both visit for the first time, they agree just after it. That they then agree
at all later times is not typed.

The field given the paths is `commutation_interior` with two lines. The sentences of the print
about the boundary segment, about starts on the boundary, about the flow lines of `h_{αβ}` and about
a conic point are not covered. -/
theorem interaction_interior (b : Background) (k : ℝ) (P : Measure Ω) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hg : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i)
      (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
      (∀ s t, (a 0).freshAt (a 1) s t →
        ((a 0).sameIn (a 1) s t → (a 0).matchedIn (a 1) k s t ∧ (a 0).matchedOut (a 1) k s t) ∧
        (¬ (a 0).sameIn (a 1) s t → (a 0).rule (a 1) k s t)) ∧
      ((a 0).crossPairs (a 1)).encard ≤ 1 ∧
      ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
        (a 0).matchedOut (a 1) k s t := by
  have hcross := n29_11 b k P z θ h γ hg
  obtain ⟨hk, hfits, hprob, hh, hs⟩ := hg
  have := hprob
  set p : Seed := Seed.flow k 0 0 with hpdef
  have hp : p.good :=
    (n28_3 k 0 0 hk (by have := IGBlueprint.Lib.N28_4.chi_pos28 hk; linarith)).1
  have hfine : ∀ i, ∀ᵐ x ∂P, Fine (around b.U (z i)) (γ x i) := fun i =>
    ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits (hs i)
  -- node 27.5 on all small discs and branches
  have key : ∀ (m n : ℕ) (N M : ℤ), ∀ᵐ x ∂P,
      let q := TopologicalSpace.denseSeq ℂ m
      let O := ballWin q (1 / ((n : ℝ) + 1))
      O ≤ b.U → z 0 ∉ Metric.ball q (1 / ((n : ℝ) + 1)) →
      z 1 ∉ Metric.ball q (1 / ((n : ℝ) + 1)) →
      ∀ s t : ℝ,
        let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
        let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
        A.freshAt B s t → A.pos s ∈ points O →
        (discSheet (z 0) q N).marked b.U (γ x 0) s 0 →
        (discSheet (z 1) q M).marked b.U (γ x 1) t 0 →
          LocalRule k (fun _ => univ) (restrictField O (h x)) A B s t := by
    intro m n N M
    set q := TopologicalSpace.denseSeq ℂ m
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hc : ballWin q (1 / ((n : ℝ) + 1)) ≤ b.U ∧
        z 0 ∉ Metric.ball q (1 / ((n : ℝ) + 1)) ∧ z 1 ∉ Metric.ball q (1 / ((n : ℝ) + 1))
    · obtain ⟨hO, h0, h1⟩ := hc
      have ha : OnSheet P k b p (θ 0) h (fun x => γ x 0) (ballWin q (1 / ((n : ℝ) + 1)))
          (discSheet (z 0) q N) := ⟨hp, rfl, hfits, hh, hs 0, hO, discSheet_over hρ h0 N⟩
      have hb : OnSheet P k b p (θ 1) h (fun x => γ x 1) (ballWin q (1 / ((n : ℝ) + 1)))
          (discSheet (z 1) q M) := ⟨hp, rfl, hfits, hh, hs 1, hO, discSheet_over hρ h1 M⟩
      have h27 := IGBlueprint.n27_5 P k (ballWin q (1 / ((n : ℝ) + 1))) b b p p
        (discSheet (z 0) q N) (discSheet (z 1) q M) (θ 0) (θ 1) h h (fun x => γ x 0)
        (fun x => γ x 1) hk hprob ha hb (fun _ => univ) (fun _ _ => ae_of_all _ fun _ => trivial)
      filter_upwards [h27] with x hx
      intro q' O _ _ _ s t A B h2 h3 h4 h5
      have e1 : ∀ l : Sheet, l.field (ballWin q (1 / ((n : ℝ) + 1))) p (h x) =
          restrictField (ballWin q (1 / ((n : ℝ) + 1))) (h x) := fun l => flow_field hk.1 l _ (h x)
      have h6 := hx ((e1 _).trans (e1 _).symm) 0 0 s t h2 h3 h4 h5
      exact (congrArg (fun H => LocalRule k (fun _ => univ) H A B s t) (e1 _)).mp h6
    · refine ae_of_all _ fun x => ?_
      intro q' O h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ hc
  simp only [← ae_all_iff] at key
  filter_upwards [key, hcross, hfine 0, hfine 1] with x h1 h2 hx hy
  intro a
  -- the rule at a fresh contact
  have fresh_rule : ∀ s t, (a 0).freshAt (a 1) s t →
      ((a 0).sameIn (a 1) s t → (a 0).matchedIn (a 1) k s t ∧ (a 0).matchedOut (a 1) k s t) ∧
      (¬ (a 0).sameIn (a 1) s t → (a 0).rule (a 1) k s t) := by
    intro s t hfr
    have hsA : s ∈ Alive (around b.U (z 0)) (γ x 0) := hfr.1.2.1.1
    have htB : t ∈ Alive (around b.U (z 1)) (γ x 1) := hfr.2.1.2.1.1
    have e0 : (a 0).pos s = posAt (around b.U (z 0)) (γ x 0) s + z 0 := hx.pos_eq hsA
    have e1 : (a 1).pos t = posAt (around b.U (z 1)) (γ x 1) t + z 1 := hy.pos_eq htB
    set v := (a 0).pos s with hv
    have hvU : v ∈ points b.U := by
      rw [e0]; exact add_mem_of_around (hx.walks.pos_mem hsA)
    have hv0 : v ≠ z 0 := fun c => hx.ne_zero hsA (by
      rw [e0] at c; simpa using c)
    have hv1 : v ≠ z 1 := fun c => hy.ne_zero htB (by
      rw [show v = (a 1).pos t from hfr.2.2, e1] at c; simpa using c)
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 b.U.isOpen v hvU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (show 0 < min (min (dist v (z 0)) (dist v (z 1))) r / 2 by
        have := dist_pos.2 hv0; have := dist_pos.2 hv1
        have h3 : 0 < min (min (dist v (z 0)) (dist v (z 1))) r := lt_min (lt_min ‹_› ‹_›) hr
        positivity)
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨q, hq, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
    have hvq : v ∈ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
      rw [Metric.mem_ball, dist_comm]; exact hq
    have hfar : ∀ u : ℂ, 1 / ((n : ℝ) + 1) < dist v u / 2 →
        u ∉ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := fun u h3 h4 => by
      rw [Metric.mem_ball] at h4 hvq
      have := dist_triangle_right v u (TopologicalSpace.denseSeq ℂ m)
      linarith
    have m1 := min_le_left (min (dist v (z 0)) (dist v (z 1))) r
    have m2 := min_le_right (min (dist v (z 0)) (dist v (z 1))) r
    have m3 := min_le_left (dist v (z 0)) (dist v (z 1))
    have m4 := min_le_right (dist v (z 0)) (dist v (z 1))
    have h0b := hfar (z 0) (hn.trans_le (by linarith))
    have h1b := hfar (z 1) (hn.trans_le (by linarith))
    have hpts : points (ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1))) =
        Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
      rw [ballWin, IGBlueprint.Lib.N25_2.points_ballWin]
    have hOU : ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) ≤ b.U := by
      intro w hw
      have hw' : w ∈ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
        rw [← hpts]; exact hw
      apply hrU
      rw [Metric.mem_ball] at hw' hvq ⊢
      have := dist_triangle_right w v (TopologicalSpace.denseSeq ℂ m)
      have : 1 / ((n : ℝ) + 1) < r / 2 := hn.trans_le (by linarith)
      linarith
    have hmem : v ∈ points (ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1))) := by
      rw [hpts]; exact hvq
    obtain ⟨N, hN⟩ := exists_marked (U := b.U) (γ := γ x 0) hρ h0b hx hsA
      (by rw [show Ray.atPoint b.U (z 0) (γ x 0) s = v from e0.symm]; exact hmem) 0
    obtain ⟨M, hM⟩ := exists_marked (U := b.U) (γ := γ x 1) hρ h1b hy htB
      (by rw [show Ray.atPoint b.U (z 1) (γ x 1) t = v from e1.symm.trans hfr.2.2.symm]
          exact hmem) 0
    have hL := h1 m n N M hOU h0b h1b s t hfr hmem hN hM
    exact ⟨hL.1, fun hns => (hL.2.1 hns).2⟩
  refine ⟨fun T s t hf => ?_, fresh_rule, h2, fun s t hfr hm => ?_⟩
  · obtain ⟨hT, hsT, hiso, hft, hpos, hdis⟩ := hf
    have hsub : (a 0).I ∩ Iic s ⊆ (a 0).I ∩ Iic T := fun _ hw => ⟨hw.1, hw.2.trans hsT.le⟩
    have hfs : (a 0).fresh s :=
      ⟨hiso.1, ⟨hiso.2.1.1, mem_Iic.2 le_rfl⟩, fun N hN hc =>
        hiso.2.2 N hN (closure_mono (image_mono (sdiff_subset_sdiff_left hsub)) hc)⟩
    refine (fresh_rule s t ⟨hfs, hft, hpos⟩).2 fun ⟨u, hu, v, hv, hus, hvt, he⟩ => ?_
    have hsA : s ∈ Alive (around b.U (z 0)) (γ x 0) := hfs.2.1.1
    have htB : t ∈ Alive (around b.U (z 1)) (γ x 1) := hft.2.1.1
    have ca : ContinuousOn (a 0).pos (Icc u s) := by
      intro w hw
      have hwA : w ∈ Alive (around b.U (z 0)) (γ x 0) := low_alive hsA hw.2
      have hc : ContinuousAt (fun w => posAt (around b.U (z 0)) (γ x 0) w + z 0) w :=
        (hx.walks.continuousAt_pos hwA).add continuousAt_const
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_alive hx.walks).mem_nhds hwA] with w' hw'
      exact (hx.pos_eq hw').symm
    have cb : ContinuousOn (a 1).pos (Icc v t) := by
      intro w hw
      have hwA : w ∈ Alive (around b.U (z 1)) (γ x 1) := low_alive htB hw.2
      have hc : ContinuousAt (fun w => posAt (around b.U (z 1)) (γ x 1) w + z 1) w :=
        (hy.walks.continuousAt_pos hwA).add continuousAt_const
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_alive hy.walks).mem_nhds hwA] with w' hw'
      exact (hy.pos_eq hw').symm
    have hst := piece_start_eq ca cb hus.le hvt.le he
    exact Set.disjoint_left.1 hdis ⟨v, ⟨hv, hvt⟩, rfl⟩ ⟨u, ⟨hu, (hus.trans hsT).le⟩, hst⟩
  · obtain ⟨u, hu, v, hv, hus, hvt, hag⟩ := hm
    exact ((fresh_rule s t hfr).1 ⟨u, hu, v, hv, hus, hvt, hag.1⟩).2


/-! ## 1.8: commutation -/

/-- Theorem 1.8 for finitely many lines from interior points, stopped one after another (a
`SurveyRun`). The field given the explored pieces: a mean which is marked, has the flow line values
on the pieces and the given values on the boundary, and gives the mixture. A line which was stopped
goes on as the flow line of the conditional field, for ordinary lines, also when other lines are
followed to their ends. In a proper window the values on the boundary are kept away from the closure
of the explored set, also when a line is followed to the boundary.

`escapes`: in a proper window every line which is followed to its end leaves every compact set. It
holds for compact stops and in the plane. The print has no such hypothesis. -/
theorem commutation_interior {n m : ℕ} {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) :
    (r.escapes P → ∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧
        (d.b.U ≠ ⊤ → ∀ᵐ x ∂P.restrict r.positive, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
          Disjoint (tsupport χ) (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x))) →
          dirichletMember (r.complement x) (fun z => χ z * (hvalue (M x) z - d.b.m z)))) ∧
      (r.escapes P → d.ordinary → r.resumes P) := by
  refine ⟨fun he => ?_, fun he ho => ((n30_5 P r hr he).2 ho).1⟩
  by_cases hU : d.b.U = ⊤
  · obtain ⟨M, h1, h2, h3⟩ := complete_lines P r hr he
    exact ⟨M, h1, h2, h3, fun h => absurd hU h⟩
  · obtain ⟨M, h1, h2, h3, h4⟩ := complete_lines_outer P r hr he hU
    exact ⟨M, h1, h2, h3, fun _ => h4⟩

/-! ## 1.9: crossings -/

/-- Theorem 1.9 without the conic point, in any window: two flow lines cross at most once; in the
plane, two flow lines of one angle from different points merge and do not cross (`coalesce` says
both). -/
theorem crossing_interior (b : Background) (k : ℝ) (P : Measure Ω) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hg : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      ((Passage.ray b.U (z 0) (γ x 0) k (θ 0)).crossPairs
          (Passage.ray b.U (z 1) (γ x 1) k (θ 1))).encard ≤ 1 ∧
      (b.U = ⊤ → θ 0 = θ 1 → z 0 ≠ z 1 →
        coalesce k (θ 0) (z 0) (z 1) (γ x 0) (γ x 1)) := by
  have h1 := n29_11 b k P z θ h γ hg
  by_cases hc : b.U = ⊤ ∧ θ 0 = θ 1
  · obtain ⟨hU, h01⟩ := hc
    have hθ : (fun _ : Fin 2 => θ 0) = θ := by
      funext i
      fin_cases i
      · rfl
      · exact h01
    have hg' : SameField b k P z (fun _ => θ 0) h γ := by rw [hθ]; exact hg
    have h2 := ((n28_4 k (θ 0) b P z h γ hg').2 hU).1
    filter_upwards [h1, h2] with x hx hy
    exact ⟨hx, fun _ _ hz => hy 0 1 hz⟩
  · filter_upwards [h1] with x hx
    exact ⟨hx, fun hU h01 => absurd ⟨hU, h01⟩ hc⟩

/-- The constant `C(α)` of Theorem 1.9: it depends on `κ` and `α` only. -/
def crossConst (k α : ℝ) : ℕ :=
  max (2 + ⌈period k/(fullTurn*(chi k+α))⌉₊) (crossingBound k α)

/-- Theorem 1.9 with the conic point at `0`. The first line starts at `0` and does not cross
itself. The second starts at `exp u`; it is `offGraph`, and `OffGraph` says that it is the only
continuation from there which the field allows. `v` is the height added at its start, which
carries its angle. Two lines which both start at `0` are a separate theorem. Starts of the second
line on the boundary of the window are not covered. -/
theorem crossing_cone (k α : ℝ) (hk : flowing k) (ha : -chi k < α)
    (β : ℝ) (b : Background) (u : ℂ) (v : ℝ) :
    let p := Seed.flow k α β
    b.fits p → 0 ∈ points b.U → Complex.exp u ∈ points b.U →
      OffGraph b p u v (offGraph b p u v) ∧
      (∀ᵐ h ∂b.law,
        (offGraph b p u v h).passage.selfCrossings.encard ≤ (crossConst k α : ℕ∞)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U)
        (θ : ℝ) (γ : Ω → Ray), IsProbabilityMeasure P → HasLawOn P h b.law →
        RaySample b p P 0 θ h γ →
          ∀ᵐ x ∂P, let a := Passage.fromRay b.U 0 (γ x) p θ
            a.selfCrossings = ∅ ∧
            (a.crossPairs (offGraph b p u v (h x)).passage).encard ≤ (crossConst k α : ℕ∞) := by
  intro p hb h0 hu
  obtain ⟨hp, hr, -⟩ := n28_3 k α β hk ha
  have hq : p.q < 4 := hk.2
  obtain ⟨hO, -, hS⟩ := n29_12 b p u v hp hq hb h0 hu
  have hconst : (2 + ⌈period p.q / p.r⌉₊ : ℕ) ≤ crossConst k α := by
    rw [hr]; exact le_max_left _ _
  refine ⟨hO, ?_, fun P h θ γ hP hh hs => ?_⟩
  · filter_upwards [n29_13 k α hk ha β b u v hb h0 hu] with g hg
    exact hg.trans (by exact_mod_cast le_max_right _ _)
  · filter_upwards [hS P h θ γ hP hh hs] with x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hconst)⟩

/-! ## 1.10: the field and the tree of flow lines -/

/-- Theorem 1.10 in the plane: the lines from a dense sequence of points merge pairwise without
crossing, and lines and field determine each other. -/
theorem tree_determines_plane (b : Background) (hb : b.U = ⊤) (k θ : ℝ) (P : Measure Ω)
    (z : ℕ → ℂ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray) (hd : denseList b.U z)
    (hs : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    (∀ᵐ x ∂P, ∀ i j, z i ≠ z j → coalesce k θ (z i) (z j) (γ x i) (γ x j)) ∧
      Recovers P h Z ∧ Recovers P Z h := by
  intro Z
  have h1 := n28_4 k θ b P z h γ hs
  exact ⟨(h1.2 hb).1, h1.1, (h1.2 hb).2 hd⟩

/-- Theorem 1.10 in a proper domain: the field and the geometric lines determine each other. The
family of lines is a premise (`denseRays`). For `κ ≠ 2` this holds in every domain and for every
harmonic mean. For `κ = 2` the field determines the lines in the same generality, and the lines
determine the field in three cases: no component of the complement of the domain in the sphere is a
single point (any harmonic mean); the component of `∞` has more than one point and the mean is
bounded; the complement is compact in the plane, none of its components is a single point, and the
mean is bounded near `∞`. Not proved: every other case at `κ = 2`; for a bounded mean these are the
domains whose component of `∞` is the single point `∞` and whose complement either has a component
which is a single point of the plane or is not compact in the plane. The mean of the print is the
harmonic extension of the boundary data, so boundary data gives no mean with a logarithmic or polar
singularity at an isolated puncture, or at `∞` when the complement is compact. -/
theorem tree_determines_domain (P : Measure Ω) (U : Window) (m : ℂ → ℝ) (k θ : ℝ)
    (z : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) (hd : denseRays P m k θ z h γ)
    (h2 : k = 2 → thickBoundary U ∨
      ((∀ A, IsComp (onSphere U)ᶜ A → pole ∈ A → A.Nontrivial) ∧
        ∃ C, ∀ v ∈ points U, |m v| ≤ C) ∨
      ((∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U) ∧
        (∀ A, IsComp (onSphere U)ᶜ A → pole ∉ A → A.Nontrivial) ∧
        ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U → |m v| ≤ C)) :
    let Z := fun x => geometries U z (γ x)
    Recovers P h Z ∧ Recovers P Z h := by
  intro Z
  refine ⟨(n28_4 k θ (Background.proper U m) P z h γ hd.2.2).1, ?_⟩
  by_cases hk : k = 2
  · subst hk
    rcases h2 rfl with hb | ⟨hi, hm⟩ | ⟨hK, hc, hm⟩
    · have h26 := n26_3 (Background.proper U m) 2 P z θ h γ hd.2.1 hd.2.2
      exact h26.1 (Or.inr ((h26.2 hd.1.2.1).2 hb))
    · exact (p6a P U m θ h hi hd.1 hm).2 z γ hd
    · exact IGBlueprint.Lib.P6b.p6b P U m θ h hd.1 hK hc hm z γ hd
  · exact n31_9 P m k θ z h γ hd hk

end IGBlueprint.PrintedIV
