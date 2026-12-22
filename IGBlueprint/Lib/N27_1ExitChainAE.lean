import IGBlueprint.Lib.N27_1RayStep
import IGBlueprint.Lib.N27_1CapRead
import IGBlueprint.Lib.N27_1CandidateAE
import IGBlueprint.Lib.N27_1ExitChainStep

/-! Node 27.1 (board draft, igc-c2): **the cap-chain step holds almost surely under the exit law.**

The step `X (n+1) = Φ n (field, X n)` of the conditional route (`Route.positive_of_corridor_coupled_state`,
input `h1s`), for the chain state `CapStepState.chainState y.1 (τs y.1)` of the exit coordinate:

* `ae_exitRay_generated`: under `CandidateRep`, the exit coordinate is a.s. `e.exitRay V` for a
  generated ray `e` (`CandidateAE`);
* `exitRay_chain_step_read`: the deterministic step for `e.exitRay V`. The decode identity is in the
  `fromExit` form that `RayStep.ray_cap_step` gives, and the field is read through the prefix chart
  read `Gc` (`CapRead.capRead_eq_fromExit`);
* `ae_exit_chain_step`: at the `n`-th cap stop (an `exitStop`), on the cap set `A` and on the event
  that the next stop is the cap exit, the next chain state is the cap-step decoder applied to
  (field, current state), a.s. under the exit law.

Inputs that stay explicit: the 22.1 existence (`H22`), clause 2 of 25.6 (`InteriorTests`), the law
form `CandidateRep` (W1's 22.1 existence step), the cap geometry on `A` (`hgeom`, `hFe`: facts of the
cap cover), and the joint measurability `hφ` of the cap read. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace ExitChainAE

/-- Under the candidate form, the exit coordinate is a.s. the exit ray of a generated ray. -/
theorem ae_exitRay_generated {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (h : ExitPassive.CandidateRep p m V U) :
    ∀ᵐ y ∂exitJoint p m V U, ∃ e : PlaneRay, e.generated ∧ y.1 = e.exitRay V :=
  CandidateAE.ae_exitJoint_of_rayLaw h (by
    filter_upwards [CandidateAE.ae_lift_canonical hp] with g hg n f
    exact ⟨N22_1.liftRay g n, fun T => (hg n T).1, rfl⟩)

theorem continuous_eta {e : PlaneRay} (hg : e.generated) : Continuous e.η :=
  continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.2.1 u (by simp)).continuousAt (Iic_mem_nhds (by linarith))

/-- The exit ray of a generated ray has the same exit time. -/
theorem exitTime_exitRay {e : PlaneRay} (hg : e.generated) {V : Window} (hV0 : 0 ∈ points V)
    (hb : Bornology.IsBounded (points V)) : (e.exitRay V).exitTime V = e.exitTime V :=
  (N22_1.exitRay_stopped_of_hit hV0 (continuous_eta hg) (hg 0).1
    (N22_1.generated_has_exit hg hV0 hb)).1

/-- **The deterministic cap-chain step for the exit ray, in the `fromExit` read.** -/
theorem exitRay_chain_step_read {U : Window} {Gc : Curve × ℂ → Sph}
    (hGc : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z))
    (p : Seed) (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    (Dc : Fld N.middle.inside → Curve) {R : ℝ}
    {F : Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}, Sph)}
    (hR : ∀ x ∈ closure (points N.inner.inside), ‖x‖ ≤ R)
    (hzN : o.z ∉ closure (points N.inner.inside))
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R},
          F c x = e.inv s (pt (o.f (value (x : Sph)))))
    (hW : ∀ z ∈ points N.middle.inside, 0 < z.im ∧ z ≠ o.z)
    {e : PlaneRay} (hg : e.generated) {V : Window} (hV0 : 0 ∈ points V)
    (hb : Bornology.IsBounded (points V)) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) (n : ℕ) (ρ : ℝ)
    (ho : o.a = (e.exitRay V).lifted ρ (τ n))
    (hmaps : MapsTo (localCoord ((e.exitRay V).inv (τ n)) ∘ o.f) (closure (points N.inner.inside))
      (points V))
    (hsT : τ n ≤ e.exitTime V)
    (hnext : τ (n + 1) = τ n + (o.exitClock N ((e.exitRay V).inward (τ n)) : ℝ)) (h : Fld U)
    (hdec : Dc (o.fromExit N p (τ n) ((e.exitRay V, h) : ExitPair U)).2 =
      (o.fromExit N p (τ n) ((e.exitRay V, h) : ExitPair U)).1) :
    CapStepState.chainState (e.exitRay V) τ (n + 1) =
      capStepDecoder (U := U) (CapRead.capChart Gc o) (CapRead.capTerm Gc o N p) Dc F
        (h, CapStepState.chainState (e.exitRay V) τ n) := by
  have hf : reciprocalDisk ((e.exitRay V).trace (τ n)) (τ n) ((e.exitRay V).inv (τ n)) := by
    have h1 := ((hg (τ n)).2.2.2 (τ n) le_rfl).2.1.1
    rw [← StopAgree.trace_absolute (e := e) (T := e.exitTime V) hsT,
      ← StopAgree.inv_absolute (e := e) (T := e.exitTime V) hsT] at h1
    exact h1
  have hGc' : ∀ z ∈ closure D, Gc (CapStepState.chainState (e.exitRay V) τ n, z) =
      (e.exitRay V).inv (τ n) (pt z) := by
    intro z hz'
    have hc : CapStepState.chainState (e.exitRay V) τ n = CapStepState.chainState e τ n :=
      StopAgree.chainState_absolute (e := e) (T := e.exitTime V) hτ hsT
    have hinv := CapStepState.inv_chainState hg hτ n
    have hi : (e.exitRay V).inv (τ n) = e.inv (τ n) :=
      StopAgree.inv_absolute (e := e) (T := e.exitTime V) hsT
    rw [hc, hi]
    exact hGc e hg (τ n) _ hinv.1 hinv.2.1 z hz'
  refine ExitChainStep.exitRay_chain_step (U := U) (CapRead.capChart Gc o)
    (CapRead.capTerm Gc o N p) Dc o hz N hN hR hzN hFe hg hV0 hb hτ n ρ ho hmaps hsT hnext h ?_
  rw [CapRead.capRead_eq_fromExit hf hGc' p o hz N hW h]
  exact hdec

/-- **The cap-chain step a.s. under the exit law.** At the `n`-th stop `a ↦ τs a n` (an exit stop),
on the cap set `A` and when the next stop is the cap exit, the next chain state of the exit
coordinate is the cap-step decoder applied to the field and the current state. -/
theorem ae_exit_chain_step (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {τs : PlaneRay → ℕ → ℝ} (hmono : ∀ a j, τs a j ≤ τs a (j + 1)) (n : ℕ)
    (hτ : exitStop V (exitJoint p m V U) fun a => τs a n)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {o : ℝ × PlaneRay → Opening}
    (ho : ∀ x ∈ A, (o x).a = x.2.lifted p.ρ x.1 ∧ (o x).usable N ∧ (o x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.outer.inside)) (points V) ∧
      (o x).word.ready)
    {Dc : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hDc : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => Dc z.1 z.2)
    (hDmod : ∀ x ∈ A, ∀ᵐ c ∂paired k (o x).word,
      Dc x ((N4_6.idLaunch (o x).word).localField N k c.2) =
        (N4_6.idLaunch (o x).word).segment N c.1)
    (hφ : Measurable fun z : (ℝ × PlaneRay) × ExitPair U => (o z.1).fromExit N p z.1.1 z.2)
    {Gc : Curve × ℂ → Sph}
    (hGc : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z))
    {R : ℝ × PlaneRay → ℝ}
    {F : (x : ℝ × PlaneRay) → Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R x}, Sph)}
    (hgeom : ∀ x ∈ A, 0 < (o x).z.im ∧ (∀ w ∈ closure (points N.inner.inside), ‖w‖ ≤ R x) ∧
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
  have hstep := ray_cap_step h22 hk hIT hU hV hp hpk hτ hN hA ho hDc hDmod hφ
  filter_upwards [hstep, hτ.2, ae_exitRay_generated hp hrep] with y hy hle hgen hyA hnext
  obtain ⟨e, hg, hye⟩ := hgen
  have hdec := hy hyA
  obtain ⟨hoa, -, -, -, -⟩ := ho _ hyA
  obtain ⟨hz, hR, hzN, hmapsI, hW⟩ := hgeom _ hyA
  have hFx := hFe _ hyA
  rcases y with ⟨a, f⟩
  dsimp only at hye hle hdec hnext hoa hmapsI ⊢
  subst hye
  have hsT : τs (e.exitRay V) n ≤ e.exitTime V := by
    rw [← exitTime_exitRay hg hV0 hb]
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
  exact exitRay_chain_step_read hGc p _ hz N hN.1 _ hR hzN hFx hW hg hV0 hb (hmono _) n p.ρ ho'
    hmapsI hsT hnext f hdec

end ExitChainAE

end IGBlueprint.Lib.N27_1
