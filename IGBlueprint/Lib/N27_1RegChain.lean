import IGBlueprint.Lib.N27_1RayStepOn
import IGBlueprint.Lib.N27_1ExitChainAE
import IGBlueprint.Lib.N27_1CodedAE
import IGBlueprint.Lib.N27_1RadCap
import IGBlueprint.Lib.N27_1RayMarginal

/-! Node 27.1 (board draft, igc-c2): **the cap step with chart conditions asked at regular stop
data only.**

The chart conditions of the cap step (the plane chart through the opening maps the caps into the
exit window) can only be tested measurably through the chart read, which is the actual chart at
regular stop data (`RadCap.Reg`: a generated continuous ray frozen at the stop). Those data carry
the whole stop-data marginal (`ae_reg`, through `CodedAE.ae_stopData_fst`), and the conditional law
is only used on almost every conditioning value (`conditional_and`). Hence:

* `ray_cap_step_on_reg`: `ray_cap_step_on` with the opening conditions asked at regular data;
* `ae_exit_chain_step_on_reg`: `ExitChainAE.ae_exit_chain_step` with the opening and cap geometry
  asked at regular data, and the reading asked only a.e. on the cap event (`readOn`), which is the
  form `CapHPhi.hφ_capSeq` and `CapSelect.hφ_cover` give. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RegChain

/-- A conditional law holding a.s. together with an a.s. property of the conditioning value. -/
theorem conditional_and {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop}
    (hC : Conditional P F G R) {Q : X → Prop} (hQ : ∀ᵐ x ∂P.map F, Q x) :
    Conditional P F G (fun x ν => R x ν ∧ Q x) := by
  obtain ⟨K, hG, hR⟩ := hC
  exact ⟨K, hG, hR.and hQ⟩

/-- The stop data of the exit ray of a generated continuous ray, stopped before the exit, are
regular. -/
theorem reg_stopData_of {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X) {V : Window}
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V)) {U : Window}
    {τ : PlaneRay → ℝ} {y : ExitPair U} (hye : y.1 = e.exitRay V)
    (hle : τ y.1 ≤ y.1.exitTime V) : RadCap.Reg (stopData τ y) := by
  rcases y with ⟨a, f⟩
  dsimp only at hye hle
  subst hye
  have hsT : τ (e.exitRay V) ≤ e.exitTime V := by
    rw [← ExitChainAE.exitTime_exitRay hg hV0 hb]
    exact hle
  refine ⟨e, hg, RadStop.good_cont (RadCap.good_of_generated hg hX), ?_⟩
  show (e.exitRay V).absolute (τ (e.exitRay V)) = e.absolute (τ (e.exitRay V))
  exact Galmarino.absolute_absolute_of_le hsT

/-- **Regular stop data carry the stop-data marginal** of a stop before the exit. -/
theorem ae_reg {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (hrep : ExitPassive.CandidateRep p m V U) (hV0 : 0 ∈ points V)
    (hb : Bornology.IsBounded (points V)) {τ : PlaneRay → ℝ}
    (hτm : Measurable fun e : N24_5.Good => τ e.1)
    (hle : ∀ᵐ y ∂exitJoint p m V U, τ y.1 ≤ y.1.exitTime V) :
    ∀ᵐ x ∂(exitJoint p m V U).map (stopData τ), RadCap.Reg x := by
  refine CodedAE.ae_stopData_fst hrep hτm ?_
  have hgen := ae_of_ae_map measurable_fst.aemeasurable (RayMarginal.ae_marginal_generated hp hrep)
  filter_upwards [hgen, hle] with y hy hl
  obtain ⟨e, hg, hX, hye⟩ := hy
  exact reg_stopData_of hg hX hV0 hb hye hl

/-- **Ray-side cap step, opening conditions at regular data.** -/
theorem ray_cap_step_on_reg (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) {τ : PlaneRay → ℝ} (hτ : exitStop V (exitJoint p m V U) τ)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {o : ℝ × PlaneRay → Opening}
    (ho : ∀ x ∈ A, RadCap.Reg x → (o x).a = x.2.lifted p.ρ x.1 ∧ (o x).usable N ∧
      (o x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.outer.inside)) (points V) ∧
      (o x).word.ready)
    {D : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hD : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => D z.1 z.2)
    (hDmod : ∀ x ∈ A, ∀ᵐ c ∂paired k (o x).word,
      D x ((N4_6.idLaunch (o x).word).localField N k c.2) =
        (N4_6.idLaunch (o x).word).segment N c.1)
    (c0 : Curve × Fld N.middle.inside)
    (hφ : AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U => readOn A o N p c0 z.1 z.2)
      ((exitJoint p m V U).map fun y => (stopData τ y, id y)))
    (hReg : ∀ᵐ x ∂(exitJoint p m V U).map (stopData τ), RadCap.Reg x) :
    ∀ᵐ y ∂exitJoint p m V U, stopData τ y ∈ A →
      D (stopData τ y) ((o (stopData τ y)).fromExit N p (τ y.1) y).2 =
        ((o (stopData τ y)).fromExit N p (τ y.1) y).1 := by
  haveI : IsProbabilityMeasure (exitJoint p m V U) := (exitJoint_spec h22 hp hU hV).1.1
  have hC := hIT.2 U V m hU hV p hp hpk τ hτ
  have h := ae_decoder_of_conditional_ae (F := stopData τ) (G := id)
    (φ := readOn A o N p c0) (D := D) (conditional_and hC hReg) hA hφ hD fun x ν hR hx => by
      have hfun : readOn (U := U) A o N p c0 x = fun y : ExitPair U => (o x).fromExit N p x.1 y :=
        funext fun y : ExitPair U => if_pos hx
      rw [hfun]
      exact decoder_eq_of_tested hk hN (ho x hx hR.2).2.2.2.2
        (hR.1 (o x) N (ho x hx hR.2).1 (ho x hx hR.2).2.1 (ho x hx hR.2).2.2.1
          (ho x hx hR.2).2.2.2.1)
        (hD.comp (measurable_const.prodMk measurable_id)) (hDmod x hx)
  filter_upwards [h] with y hy hyA
  have h1 := hy hyA
  rw [show readOn A o N p c0 (stopData τ y) (id y) =
    (o (stopData τ y)).fromExit N p (stopData τ y).1 y from if_pos hyA] at h1
  exact h1

/-- **The exit-law cap-chain step, cap conditions at regular data and an a.e. reading.** -/
theorem ae_exit_chain_step_on_reg (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {τs : PlaneRay → ℕ → ℝ} (hmono : ∀ a j, τs a j ≤ τs a (j + 1)) (n : ℕ)
    (hτ : exitStop V (exitJoint p m V U) fun a => τs a n)
    (hτm : Measurable fun e : N24_5.Good => τs e.1 n)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {o : ℝ × PlaneRay → Opening}
    (ho : ∀ x ∈ A, RadCap.Reg x → (o x).a = x.2.lifted p.ρ x.1 ∧ (o x).usable N ∧
      (o x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.outer.inside)) (points V) ∧
      (o x).word.ready)
    {Dc : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hDc : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => Dc z.1 z.2)
    (hDmod : ∀ x ∈ A, ∀ᵐ c ∂paired k (o x).word,
      Dc x ((N4_6.idLaunch (o x).word).localField N k c.2) =
        (N4_6.idLaunch (o x).word).segment N c.1)
    (c0 : Curve × Fld N.middle.inside)
    (hφ : AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U => readOn A o N p c0 z.1 z.2)
      ((exitJoint p m V U).map fun y => (stopData (fun a => τs a n) y, id y)))
    {Gc : Curve × ℂ → Sph}
    (hGc : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z))
    {R : ℝ × PlaneRay → ℝ}
    {F : (x : ℝ × PlaneRay) → Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R x}, Sph)}
    (hgeom : ∀ x ∈ A, RadCap.Reg x → 0 < (o x).z.im ∧
      (∀ w ∈ closure (points N.inner.inside), ‖w‖ ≤ R x) ∧
      (o x).z ∉ closure (points N.inner.inside) ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.inner.inside)) (points V) ∧
      ∀ z ∈ points N.middle.inside, 0 < z.im ∧ z ≠ (o x).z)
    (hFe : ∀ x ∈ A, ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
          ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R x},
            F x c w = e.inv s (pt ((o x).f (value (w : Sph))))) :
    ∀ᵐ y ∂exitJoint p m V U, stopData (fun a => τs a n) y ∈ A →
      τs y.1 (n + 1) = τs y.1 n +
        ((o (stopData (fun a => τs a n) y)).exitClock N (y.1.inward (τs y.1 n)) : ℝ) →
      CapStepState.chainState y.1 (τs y.1) (n + 1) =
        capStepDecoder (U := U) (CapRead.capChart Gc (o (stopData (fun a => τs a n) y)))
          (CapRead.capTerm Gc (o (stopData (fun a => τs a n) y)) N p)
          (Dc (stopData (fun a => τs a n) y)) (F (stopData (fun a => τs a n) y))
          (y.2, CapStepState.chainState y.1 (τs y.1) n) := by
  have hReg := ae_reg (τ := fun a => τs a n) hp hrep hV0 hb hτm hτ.2
  have hstep := ray_cap_step_on_reg h22 hk hIT hU hV hp hpk hτ hN hA ho hDc hDmod c0 hφ hReg
  have hgen := ae_of_ae_map measurable_fst.aemeasurable (RayMarginal.ae_marginal_generated hp hrep)
  filter_upwards [hstep, hτ.2, hgen] with y hy hle hgen hyA hnext
  obtain ⟨e, hg, hX, hye⟩ := hgen
  have hreg := reg_stopData_of (τ := fun a => τs a n) hg hX hV0 hb hye hle
  have hdec := hy hyA
  obtain ⟨hoa, -, -, -, -⟩ := ho _ hyA hreg
  obtain ⟨hz, hR, hzN, hmapsI, hW⟩ := hgeom _ hyA hreg
  clear hreg
  have hFx := hFe _ hyA
  rcases y with ⟨a, f⟩
  dsimp only at hye hle hdec hnext hoa hmapsI ⊢
  subst hye
  have hsT : τs (e.exitRay V) n ≤ e.exitTime V := by
    rw [← ExitChainAE.exitTime_exitRay hg hV0 hb]
    exact hle
  have ho' : (o (stopData (fun a => τs a n) ((e.exitRay V, f) : ExitPair U))).a =
      (e.exitRay V).lifted p.ρ (τs (e.exitRay V) n) := by
    rw [hoa]
    exact ExitChainStep.lifted_absolute (e := e.exitRay V) (T := τs (e.exitRay V) n) le_rfl
  have hinvx : (stopData (fun a => τs a n) ((e.exitRay V, f) : ExitPair U)).2.inv
      (stopData (fun a => τs a n) ((e.exitRay V, f) : ExitPair U)).1 =
      (e.exitRay V).inv (τs (e.exitRay V) n) :=
    StopAgree.inv_absolute (e := e.exitRay V) (T := τs (e.exitRay V) n) le_rfl
  rw [hinvx] at hmapsI
  exact ExitChainAE.exitRay_chain_step_read hGc p _ hz N hN.1 _ hR hzN hFx hW hg hV0 hb (hmono _) n
    p.ρ ho' hmapsI hsT hnext f hdec

end RegChain

end IGBlueprint.Lib.N27_1
