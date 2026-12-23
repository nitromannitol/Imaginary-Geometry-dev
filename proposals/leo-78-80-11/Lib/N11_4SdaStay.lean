import IGBlueprint.Lib.N11_4SdaDefs

/-! # Node 11.4, the walk side: the arrival at an end without a box

There the rest of the walk is a function of what is seen: a fixed path along the wall, or the end of the first walk. So the reference is a Dirac law and the
density is one. `stay_part`: the data of the arrival at such an end, from `StayStep`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sda
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open Strand (Based)

variable {A : Scheme}

/-- The Dirac reference. -/
def rigid (τ : View → Curve) (hτ : Measurable τ) : N11_4Sde.ArrData where
  E := Kernel.deterministic (fun z : View × (Curve × Curve) => τ z.1) (hτ.comp measurable_fst)
  g := fun _ => 0
  T := univ
  fin := inferInstance
  meas := measurable_const
  measT := MeasurableSet.univ

theorem rigid_ker (τ : View → Curve) (hτ : Measurable τ) (v : View) :
    (rigid τ hτ).ker v = Kernel.const _ (Measure.dirac (τ v)) := by
  ext z : 1
  show (Kernel.withDensity _ _) z = _
  rw [Kernel.withDensity_apply _ (by
    show Measurable fun _ : ((Curve × Curve) × Curve) × Curve => ENNReal.ofReal (Real.exp 0)
    exact measurable_const)]
  show (Measure.dirac (τ v)).withDensity (fun _ => ENNReal.ofReal (Real.exp 0)) = _
  rw [Real.exp_zero, ENNReal.ofReal_one]
  exact withDensity_one

theorem rigid_law {Φ : Strand A} {x y : Curve} {t₀ : Curve} (hp : AEMeasurable Φ.pieces (Φ.run x y)) (hm : NullMeasurableSet {c | Φ.Mid y c} (Φ.run x y))
    (h : ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → Φ.Arr y c ∧ Φ.tail c = t₀) :
    Φ.law₂ x y = Φ.law₁ x y ⊗ₘ Kernel.const _ (Measure.dirac t₀) := by
  have e1 : (Φ.run x y).restrict {c | Φ.Arr y c} = (Φ.run x y).restrict {c | Φ.Mid y c} := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [h] with c hc
    exact propext ⟨fun h => h.mid, fun h => (hc h).1⟩
  rw [Measure.compProd_const, Measure.prod_dirac]
  unfold Strand.law₂ Strand.law₁
  rw [e1]
  set μ := (Φ.run x y).restrict {c | Φ.Mid y c}
  have e2 : Φ.pieces =ᵐ[μ] fun c => ((Φ.front c, Φ.arc c), t₀) := by
    filter_upwards [ae_restrict_mem₀ hm, ae_restrict_of_ae h] with c h1 h2
    exact Prod.ext rfl (h2 h1).2
  rw [Measure.map_congr e2]
  have hg : Measurable fun z : (Curve × Curve) × Curve => (z, t₀) := measurable_id.prodMk measurable_const
  rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (show AEMeasurable (fun c => (Φ.front c, Φ.arc c)) μ from hp.restrict.fst)]
  rfl

theorem rigid_holds {Φ : Strand A} {τ : View → Curve} (hτ : Measurable τ)
    (h : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, AEMeasurable Φ.pieces (Φ.run x y) ∧ NullMeasurableSet {c | Φ.Mid y c} (Φ.run x y) ∧
      ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → Φ.Arr y c ∧ Φ.tail c = τ (Φ.view x y)) : ArrHolds (rigid τ hτ) Φ 1 := by
  have e : ∀ z, (rigid τ hτ).E z = Measure.dirac (τ z.1) := fun z => Kernel.deterministic_apply (hτ.comp measurable_fst) z
  refine ⟨fun z => by simp [rigid], fun z => by rw [e]; simp, fun x hx => ?_, fun x _ => Eventually.of_forall fun y => Eventually.of_forall fun z => mem_univ _,
    fun x _ => Eventually.of_forall fun y => Eventually.of_forall fun z => by rw [e]; simp⟩
  filter_upwards [h x hx] with y hy
  rw [rigid_ker]
  exact rigid_law hy.1 hy.2.1 hy.2.2

theorem rigid_near {Φ : Strand A} {τ : View → Curve} (hτ : Measurable τ) (h : ∀ v v' : View, v.2 = v'.2 → τ v = τ v') {R ε : ℝ} (hε : 0 ≤ ε) :
    ArrNear (rigid τ hτ) Φ R ε := by
  intro v v' u m m' _ _ hv _
  have e : ∀ z, (rigid τ hτ).E z = Measure.dirac (τ z.1) := fun z => Kernel.deterministic_apply (hτ.comp measurable_fst) z
  refine ⟨by rw [e, e, h v v' hv], Eventually.of_forall fun t => ?_⟩
  show |(0:ℝ) - 0| ≤ ε
  simpa using hε

/-- The rest of the walk, read from what is seen. -/
def rest (i : Bool) (u : Wall) (s : Side) (h : ℝ) (v : View) : Curve :=
  if Flat i (endB i) u then rayTail (endB i) s h else (v.2.2 (endB i)).rev

theorem meas_rest (i : Bool) (u : Wall) (s : Side) (h : ℝ) : Measurable (rest i u s h) := by
  unfold rest
  by_cases hf : Flat i (endB i) u
  · simp only [hf, ite_true]; exact measurable_const
  · simp only [hf, ite_false]
    exact measurable_curveRev.comp (measurable_pi_iff.1 (measurable_snd.snd : Measurable fun v : View => v.2.2) (endB i))

theorem twin_of {i : Bool} {e : End} {u : Wall} (h : ¬N11_4Sde.Boxed i e u) (hf : ¬Flat i e u) : Twin i e u := by
  cases i
  · simp only [N11_4Sde.Boxed, Flat, Bool.false_eq_true, ite_false] at h hf
    exact ⟨rfl, lt_of_le_of_ne (not_lt.1 h) (Ne.symm hf)⟩
  · simp only [N11_4Sde.Boxed, Flat, ite_true] at h hf
    exact absurd (not_lt.1 h) hf

theorem rest_eq {Φ : Strand A} {x y c : Curve} (hb : ¬N11_4Sde.Boxed Φ.i Φ.b Φ.u) (h : Φ.Arr y c)
    (hr : Flat Φ.i Φ.b Φ.u → Φ.tail c = rayTail Φ.b Φ.s (Φ.h Φ.b)) : Φ.tail c = rest Φ.i Φ.u Φ.s (Φ.h Φ.b) (Φ.view x y) := by
  unfold rest
  by_cases hf : Flat Φ.i Φ.b Φ.u
  · rw [ite_eq_left (show Flat Φ.i (endB Φ.i) Φ.u from hf)]; exact hr hf
  · rw [ite_eq_right (show ¬Flat Φ.i (endB Φ.i) Φ.u from hf)]
    have ht := twin_of hb hf
    have h1 := h.twin ht
    have e1 : (Φ.view x y).2.2 (endB Φ.i) = N14_1.cutToRead Φ.b (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true Φ.b) y := by
      show (Φ.seen y).2 Φ.b = _
      unfold Strand.seen
      rw [ht.1]; rfl
    have e2 : Φ.V Φ.b = Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true Φ.b := by
      have h0 : 0 < Φ.b.wallValue (Φ.p.wall Φ.s) := ht.2
      unfold Strand.V Copy.wCut
      simp [ht.1, End.activePart, h0, h0.ne']
    rw [e1, ← e2, ← h1, N14_1.rev_rev_curve]

/-- **The arrival at an end without a box.** -/
theorem stay_part {i : Bool} {k : ℝ} {p : Profile} {L : ℝ} {J₀ J₁ : Junction} {s : Side} (hb : ¬N11_4Sde.Boxed i (endB i) (p.wall s)) {Dm : ℝ}
    (h : ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, AEMeasurable Φ.pieces (Φ.run x y) ∧ NullMeasurableSet {c | Φ.Mid y c} (Φ.run x y) ∧ ∀ᵐ c ∂Φ.run x y, Φ.Mid y c →
        Φ.Arr y c ∧ (Flat i (endB i) (p.wall s) → Φ.tail c = rayTail (endB i) s (Φ.h (endB i)))) :
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → N11_4Sde.ArrData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ArrHolds (Q C D) Φ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → ArrNear (Q C D) Φ R ε := by
  refine ⟨1, Dm, fun C D => rigid _ (meas_rest i (p.wall s) s (C.shieldHeight L D (endB i))), one_pos, fun C D D₀ D₁ => ?_,
    fun ε hε => Eventually.of_forall fun R C D D₀ D₁ => ?_⟩
  · intro Φ hΦ
    refine rigid_holds _ fun x hx => ?_
    filter_upwards [h C D D₀ D₁ hΦ x hx] with y ⟨h0, h1, h2⟩
    refine ⟨h0, h1, h2.mono fun c hc hm => ?_⟩
    obtain ⟨a, b⟩ := hc hm
    exact ⟨a, rest_eq (Φ := Φ) (x := x) hb a b⟩
  · intro Φ hΦ hc
    refine rigid_near _ (fun v v' hv => ?_) hε.le
    unfold rest
    rw [hv]

end IGBlueprint.Lib.N11_4Sda
