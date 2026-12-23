import IGBlueprint.Lib.N11_4RdjMeas
import IGBlueprint.Lib.N11_4Rdd2Defs
import IGBlueprint.Lib.S2_N11_4MiddleTest

/-!
# Node 11.4, `JoinPart`: the law of the three pieces of the redrawn chord

`after_dep`: the laws after almost every departure. `law_pieces`: the path up to the first `w` of the bottom box, the arc and
the arrival, as a product of three kernels: two domain Markov steps (`first_markov`, `far_step`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w.Redrawn IGBlueprint.Lib.N11_4Rdd2

/-- The path up to the first `w` of the bottom box, and what follows it. -/
def piA (J₀ : Junction) (D₀ : ℝ) (x : Curve) : Curve := (box₀ J₀).box.toW (zoomEnd J₀.e (h₀ J₀ D₀) x)
def piB (J₀ : Junction) (D₀ : ℝ) (x : Curve) : Curve :=
  zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.fromW (zoomEnd J₀.e (h₀ J₀ D₀) x))

/-- What follows the arc, in the coordinates of the top box. -/
def tail₁ (J₁ : Junction) (D₁ : ℝ) (c : Curve) : Curve :=
  (zoomEnd J₁.e (h₁ J₁ D₁) c).after ((zoomEnd J₁.e (h₁ J₁ D₁) c).through (box₁ J₁).box.v)

variable {J₀ J₁ : Junction} {D₀ D₁ : ℝ}

theorem box_ok {J : Junction} (h : J.OK) : N11_4R.boxValid (box₀ J) J.N J.H := (h.models.midBox J.i).valid

theorem meas_piA (h : J₀.OK) : Measurable (piA J₀ D₀) := (meas_toW (box_ok h).1).comp (meas_zoom _ _)
theorem meas_piB (h : J₀.OK) : Measurable (piB J₀ D₀) :=
  (meas_zoom _ _).comp ((meas_fromW (box_ok h).1).comp (meas_zoom _ _))
theorem meas_arm (h : J₁.OK) : Measurable (arm J₁ D₁) :=
  (meas_zoom _ _).comp ((N37_3.measurable_through (v_closed (box_ok h).1)).comp (meas_zoom _ _))
theorem meas_tail₁ (h : J₁.OK) : Measurable (tail₁ J₁ D₁) := meas_rest (meas_zoom _ _) (v_closed (box_ok h).1)

/-- What is read up to the first `v` is an initial part. -/
theorem arm_prefix (J₁ : Junction) (D₁ : ℝ) (c : Curve) : (arm J₁ D₁ c).Prefix c := by
  have h : ((zoomEnd J₁.e (h₁ J₁ D₁) c).through (box₁ J₁).box.v).Prefix (zoomEnd J₁.e (h₁ J₁ D₁) c) :=
    ⟨_, N4_1.firstTime_mem _ _, rfl⟩
  have := prefix_zoom J₁.e (-(h₁ J₁ D₁)) h
  rwa [zoom_cancel_neg] at this

/-- A chord which begins with an arc is read as that arc. -/
theorem arm_of_arc (h : J₁.OK) {x : MidChord} (hx : x.D₁ = D₁) {m c : Curve} (hm : x.Arc J₀ J₁ .redraw m) (hp : m.Prefix c) :
    arm J₁ D₁ c = m := by
  have a1 := hm.finish
  have a2 := hm.first
  have e : x.height₁ J₁ .redraw = h₁ J₁ D₁ := by
    show x.D₁ + _ = D₁ + _
    rw [hx]; rfl
  rw [e] at a1 a2
  unfold arm
  rw [through_eq_of_first (prefix_zoom J₁.e (h₁ J₁ D₁) hp) (simple_zoom _ _ hm.simple) (v_closed (box_ok h).1) a1 a2]
  exact zoom_cancel_neg _ _ _

/-- The condition of the arcs, as a condition on the path so far and on what follows. -/
structure Tested (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) (K : Set (Curve × Curve))
    (u : Curve) : Prop where
  stop : ∀ m y, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .redraw m → m.Prefix y → (u, y) ∈ K
  ae : ∀ᵐ y ∂(sd k J₀ d₀ D₀ u).law k, (u, y) ∈ K → (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .redraw (arm J₁ D₁ y)

theorem exists_tested {k : ℝ} (hk : ordinary k) (E : MidChord.Ends J₀ J₁) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) :
    ∃ K : Set (Curve × Curve), MeasurableSet K ∧ ∀ (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) (u : Curve),
      (xm k J₀ d₀ c D₀ D₁ u).OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → Tested k J₀ J₁ d₀ c D₀ D₁ K u := by
  obtain ⟨rd, ph, Kp, -, -, mKp, h⟩ := midRead_clauses E.ok₀ E.ok₁ (κ := .redraw) trivial trivial hk
  set zc : Curve → (ℝ × ℝ) × Key := fun cr => ((D₀, D₁), c, cr) with hzc
  have mzc : Measurable zc := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have mcr := meas_crossing (box_ok E.ok₀).1
  have xrec : ∀ u, (xm k J₀ d₀ c D₀ D₁ u).record J₀ .redraw = zc ((box₀ J₀).box.crossing u) := by
    intro u
    show ((D₀, D₁), c, (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u))) = _
    rw [zoom_neg_cancel]
  refine ⟨{q | (zc ((box₀ J₀).box.crossing q.1), q.2) ∈ Kp},
    mKp.preimage ((mzc.comp (mcr.comp measurable_fst)).prodMk measurable_snd), fun r₀ r₁ ρ N₀ B₀ u ok => ⟨?_, ?_⟩⟩
  · intro m y hm hp
    have := ((h r₀ r₁ ρ N₀ B₀ _ ok).2.2.2 m y hm hp).1
    rw [xrec] at this
    exact this
  · obtain ⟨-, h2, h3, -⟩ := h r₀ r₁ ρ N₀ B₀ _ ok
    rw [xrec] at h2 h3
    refine Eventually.mono h3 fun y hy hyK => ?_
    have a := hy hyK
    rw [arm_of_arc (D₁ := D₁) E.ok₁ rfl a (h2 y hyK)]
    exact a

/-- What holds after almost every departure: the continuation is the chord of the slit data. -/
theorem after_dep {k : ℝ} (hk : ordinary k) (ok₀ : J₀.OK) (hbot : J₀.e = .bottom) {d₀ : ChordData} (hd₀ : d₀.good)
    (hl₀ : d₀.w.legal) (hla : d₀.launch = pt 0) (hgo : d₀.goal = pole) :
    ∃ L : Kernel Curve Curve, IsFiniteKernel L ∧
      (((d₀.law k).restrict {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent}).map fun x => (piA J₀ D₀ x, piB J₀ D₀ x)) =
        ((d₀.law k).restrict {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent}).map (piA J₀ D₀) ⊗ₘ L ∧
      ((d₀.law k).restrict {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent}).map (piA J₀ D₀) = fr k J₀ d₀ D₀ ∧
      ∀ᵐ u ∂fr k J₀ d₀ D₀, L u = (sd k J₀ d₀ D₀ u).law k ∧ (sd k J₀ d₀ D₀ u).w.legal ∧ (box₀ J₀).front u := by
  set F := box₀ J₀ with hF
  have hv := box_ok ok₀
  have hE : F.box.valid := hv.1
  have hArcs := front_arcsR hv
  set d := dz J₀ d₀ D₀ with hd
  have dgood : d.good := good_zoom_up hd₀ _ _
  have : IsProbabilityMeasure (d.law k) := law_prob hk dgood
  have : IsProbabilityMeasure (d₀.law k) := law_prob hk hd₀
  have dlaw : d.law k = (d₀.law k).map (zoomEnd J₀.e (h₀ J₀ D₀)) := zoom_law' hk hd₀ _ _
  have mF : MeasurableSet {c : Curve | F.front c} := hArcs.meas
  have mW : Measurable F.box.toW := meas_toW hE
  have mFr : Measurable F.box.fromW := meas_fromW hE
  have mstart : MeasurableSet F.startEvent := mF.preimage mW
  have mz : Measurable fun x : Curve => zoomEnd J₀.e (h₀ J₀ D₀) x := meas_zoom _ _
  set ι : Curve → Curve := zoomEnd J₀.e (-(h₀ J₀ D₀)) with hι
  have mι : Measurable ι := meas_zoom _ _
  have h0 : d.launch ∉ F.box.w := by
    have e : d.launch = pt 0 := by
      change dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.launch = pt 0
      rw [hla]
      change pt ((Real.exp (-(J₀.e.sign * h₀ J₀ D₀)) : ℂ) * 0) = pt 0
      rw [mul_zero]
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hE.2.2 ⟨z, hz, h⟩)
  have hg : d.goal ∉ F.box.w := by
    have e : d.goal = pole := by
      change dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.goal = pole
      rw [hgo]
      rfl
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pole_notMem_half (hE.2.2 ⟨z, hz, h⟩)
  have : IsFiniteMeasure (splitW F d k) := by unfold splitW; infer_instance
  have : IsFiniteMeasure (fr k J₀ d₀ D₀) := by
    show IsFiniteMeasure (((d.law k).restrict F.startEvent).map F.box.toW)
    infer_instance
  have : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  set L₀ := (splitW F d k).condKernel with hL₀
  have hsplit₀ : splitW F d k = fr k J₀ d₀ D₀ ⊗ₘ L₀ := by
    rw [show fr k J₀ d₀ D₀ = (splitW F d k).fst from (Measure.fst_map_prodMk mW mFr).symm]
    exact ((splitW F d k).disintegrate L₀).symm
  have res : ∀ {Y : Type} [MeasurableSpace Y] {f : Curve → Y}, Measurable f → ((d.law k).restrict F.startEvent).map f =
      ((d₀.law k).restrict {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ F.startEvent}).map (fun x => f (zoomEnd J₀.e (h₀ J₀ D₀) x)) := by
    intro Y _ f mf
    rw [dlaw, Measure.restrict_map mz mstart, Measure.map_map mf mz]
    rfl
  have e1 : ((d₀.law k).restrict {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ F.startEvent}).map (piA J₀ D₀) = fr k J₀ d₀ D₀ :=
    (res mW).symm
  have mp : Measurable fun w => (F.box.toW w, ι (F.box.fromW w)) := mW.prodMk (mι.comp mFr)
  have mι2 : Measurable fun q : Curve × Curve => (q.1, ι q.2) := measurable_fst.prodMk (mι.comp measurable_snd)
  refine ⟨L₀.map ι, Kernel.IsFiniteKernel.map _ _, ?_, e1, ?_⟩
  · rw [e1, ← split_map (fr k J₀ d₀ D₀) L₀ mι, ← hsplit₀]
    unfold splitW
    rw [Measure.map_map mι2 (mW.prodMk mFr)]
    exact (res mp).symm
  · have h1 := first_markov hk dgood (show d.w.legal from hl₀) (F := F) hE hArcs h0 hg L₀ hsplit₀
    have h2 : ∀ᵐ u ∂fr k J₀ d₀ D₀, F.front u := by
      refine (ae_map_iff mW.aemeasurable mF).2 ?_
      exact ae_restrict_mem mstart
    filter_upwards [h1, h2] with u hu hf
    refine ⟨?_, hu.2.2.1, hf⟩
    rw [Kernel.map_apply _ mι, hu.1]
    exact (zoom_law' hk hu.2.1 J₀.e (-(h₀ J₀ D₀))).symm

end IGBlueprint.Lib.N11_4Rdj

end
