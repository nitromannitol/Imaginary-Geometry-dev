import IGBlueprint.Lib.N76_4Rigid

/-!
# Node 76.5: the clocks of a welded seam

The seam clock at a shore point of a bead, the pinches of the seam, and the fact that no pinch
joins the two sides of a point where the two shores of one bead meet.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint
open IGBlueprint.Lib.N76_4Rigid
open IGBlueprint.Lib.CurveBorel
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- `N76_4Rigid.beadData` with the strip of the bead added. -/
theorem beadData' {A : Curve} (hA : A.start = pt 0) {B : QuantumBead} (hB : B.geometry A) :
    ∃ (F : SphereMap) (a b : Side → ℝ) (u : Side → ℝ → ℝ),
      (∀ s, 0 < a s ∧ a s < b s ∧ b s < 1) ∧ ContinuousOn (N76_4Rigid.disc F) (closure half) ∧ InjOn (N76_4Rigid.disc F) half ∧
      N76_4Rigid.disc F '' half = B.openDisk ∧ B.openDisk ∈ componentsOf A.traceᶜ ∧
      (∀ s, Continuous (u s)) ∧ (∀ s, StrictMono (u s)) ∧ (∀ s, range (u s) = Ioo (a s) (b s)) ∧
      (∀ s y, B.bank s y = u s (sgn s y)) ∧ (∀ s x, N76_4Rigid.disc F (pt (edge s x)) = A.run (u s x)) ∧
      (∀ s, N76_4Rigid.disc F (pt 0) = A.run (a s)) ∧ N76_4Rigid.disc F pole = A.run (b .right) ∧
      DifferentiableOn ℂ (fun w => Complex.exp (value (F (pt w)))) QuantumZipper.H ∧
      ∀ z ∈ closure stripArea, B.strip (pt z) = N76_4Rigid.disc F (pt (Complex.exp z)) := by
  obtain ⟨_, p, a, b, U, F, _, _, hp, hab, hR⟩ := hB
  obtain ⟨hL, hL', _, hchart, hbij, hcomp, hstrip, hwall⟩ := hR
  obtain ⟨⟨⟨⟨_, _, hFbij, _, hFd⟩, hFc⟩, h0, hinf⟩, hFinj⟩ := hchart
  choose u huc hum hur hub huw using hwall
  have hmem : ∀ s x, u s x ∈ Ioo (a s) (b s) := fun s x => (hur s) ▸ mem_range_self x
  have h01 : ∀ s x, u s x ∈ Ioo (0 : ℝ) 1 := fun s x =>
    ⟨(hab s).1.trans (hmem s x).1, (hmem s x).2.trans (hab s).2.2⟩
  have hproj : ∀ w, beadProjection A w = pt (Complex.exp w) := by
    intro w
    unfold beadProjection
    rw [if_neg (by rw [hA]; exact pt_ne_pole 0)]
  have hper : ∀ s t, Complex.exp (beadWall p s t) = Complex.exp (p t) := by
    intro s t
    unfold beadWall
    split
    · rw [Complex.exp_add]
      have : Complex.exp (fullTurn * Complex.I) = 1 := by
        unfold fullTurn
        push_cast
        exact Complex.exp_two_pi_mul_I
      rw [this, mul_one]
    · rfl
  have hwp : ∀ s t, t ∈ Ioo (0 : ℝ) 1 → pt (Complex.exp (beadWall p s t)) = A.run t := by
    intro s t ht
    rw [hper, ← hproj]
    exact hp t ht
  have hedge : ∀ s x, F (pt (edge s x)) = pt (beadWall p s (u s x)) := by
    intro s x
    have h := huw s x
    have e : Complex.exp ((x : ℂ) + (if s = .left then π else 0) * Complex.I) = (edge s x : ℂ) := by
      unfold edge sgn
      rw [Complex.exp_add]
      split
      · rw [Complex.exp_pi_mul_I]
        push_cast
        ring
      · push_cast
        simp
    rwa [e] at h
  have hwall' : ∀ s x, N76_4Rigid.disc F (pt (edge s x)) = A.run (u s x) := by
    intro s x
    unfold N76_4Rigid.disc
    rw [hedge, value_pt]
    exact hwp s _ (h01 s x)
  have ha01 : ∀ s, a s ∈ Ioo (0 : ℝ) 1 := fun s => ⟨(hab s).1, (hab s).2.1.trans (hab s).2.2⟩
  have hfin : ∀ q ∈ closure half, ∃ w : ℂ, F q = pt w := by
    intro q hq
    by_cases hqh : q ∈ half
    · obtain ⟨w, _, hw⟩ := hFbij.mapsTo hqh
      exact ⟨w, hw.symm⟩
    rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
    · exact ⟨_, hinf⟩
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine ⟨_, (?_ : F (pt (x : ℂ)) = pt (beadWall p .left (u .left (Real.log (-x)))))⟩
      have e : edge .left (Real.log (-x)) = x := by
        unfold edge sgn
        rw [if_pos rfl, Real.exp_log (by linarith), neg_neg]
      rw [← hedge, e]
    · subst hx
      exact ⟨_, h0⟩
    · refine ⟨_, (?_ : F (pt (x : ℂ)) = pt (beadWall p .right (u .right (Real.log x))))⟩
      have e : edge .right (Real.log x) = x := by
        unfold edge sgn
        rw [if_neg (by decide), Real.exp_log hx]
      rw [← hedge, e]
  have hdisc_half : ∀ q ∈ half, ∃ w ∈ U, F q = pt w ∧ N76_4Rigid.disc F q = beadProjection A w := by
    intro q hq
    obtain ⟨w, hw, e⟩ := hFbij.mapsTo hq
    refine ⟨w, hw, e.symm, ?_⟩
    unfold N76_4Rigid.disc
    rw [← e, value_pt, hproj]
  refine ⟨F, a, b, u, hab, ?_, ?_, ?_, hcomp, huc, hum, hur, hub, hwall', ?_, ?_, ?_, ?_⟩
  · have hv : ContinuousOn value (range (pt : ℂ → Sph)) := by
      rintro _ ⟨z, rfl⟩
      exact ((OnePoint.continuousAt_coe (f := value) (x := z)).2
        (show ContinuousAt (value ∘ OnePoint.some) z from continuousAt_id)).continuousWithinAt
    have h1 : ContinuousOn (fun q => value (F q)) (closure half) :=
      hv.comp hFc fun q hq => by
        obtain ⟨w, hw⟩ := hfin q hq
        exact ⟨w, hw.symm⟩
    exact pt_continuous.comp_continuousOn (Complex.continuous_exp.comp_continuousOn h1)
  · intro q hq r hr e
    obtain ⟨w, hw, eq, hq'⟩ := hdisc_half q hq
    obtain ⟨w', hw', er, hr'⟩ := hdisc_half r hr
    rw [hq', hr'] at e
    have := hbij.injOn hw hw' e
    subst this
    exact hFinj (subset_closure hq) (subset_closure hr) (eq.trans er.symm)
  · ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, _, e⟩ := hdisc_half q hq
      rw [e]
      exact hbij.mapsTo hw
    · intro hz
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn hz
      obtain ⟨q, hq, e⟩ := hFbij.surjOn (mem_image_of_mem pt hw)
      refine ⟨q, hq, ?_⟩
      unfold N76_4Rigid.disc
      rw [e, value_pt, hproj]
  · intro s
    unfold N76_4Rigid.disc
    rw [h0, value_pt]
    cases s
    · rw [hL]
      exact hwp _ _ (ha01 _)
    · exact hwp _ _ (ha01 _)
  · unfold N76_4Rigid.disc
    rw [hinf, value_pt]
    exact hwp _ _ ⟨(hab _).1.trans (hab _).2.1, (hab _).2.2⟩
  · intro w hw
    have hq : pt w ∈ half := pt_half.2 hw
    obtain ⟨v, _, e⟩ := hFbij.mapsTo hq
    have hd : DifferentiableAt ℂ (localCoord F) w :=
      hFd w hq (by rw [← e]; exact pt_ne_pole v)
    exact (Complex.differentiable_exp.differentiableAt.comp w hd).differentiableWithinAt
  · intro z hz
    rw [hstrip z hz, hproj]
    rfl

/-- A seam with its beads, running from `0`. -/
structure Chain (γ : ℝ) (D : BeadSequence) (A : Curve) : Prop where
  seam : weldedSeam γ D A
  inj : Function.Injective (fun n => (D n).1)
  pos : ∀ n, 0 < (D n).1
  geom : ∀ n, (D n).2.geometry A
  start : A.start = pt 0

/-- The disc map and the shore times of each bead. -/
structure Maps (D : BeadSequence) (A : Curve) where
  F : ℕ → SphereMap
  a : ℕ → Side → ℝ
  b : ℕ → Side → ℝ
  u : ℕ → Side → ℝ → ℝ
  lt : ∀ n s, 0 < a n s ∧ a n s < b n s ∧ b n s < 1
  cont : ∀ n, ContinuousOn (N76_4Rigid.disc (F n)) (closure half)
  inj : ∀ n, InjOn (N76_4Rigid.disc (F n)) half
  image : ∀ n, N76_4Rigid.disc (F n) '' half = (D n).2.openDisk
  comp : ∀ n, (D n).2.openDisk ∈ componentsOf A.traceᶜ
  ucont : ∀ n s, Continuous (u n s)
  umono : ∀ n s, StrictMono (u n s)
  urange : ∀ n s, range (u n s) = Ioo (a n s) (b n s)
  bank : ∀ n s y, (D n).2.bank s y = u n s (sgn s y)
  edge : ∀ n s x, N76_4Rigid.disc (F n) (pt (N76_4Rigid.edge s x)) = A.run (u n s x)
  atZero : ∀ n s, N76_4Rigid.disc (F n) (pt 0) = A.run (a n s)
  atPole : ∀ n, N76_4Rigid.disc (F n) pole = A.run (b n .right)
  holo : ∀ n, DifferentiableOn ℂ (fun w => Complex.exp (value (F n (pt w)))) QuantumZipper.H
  strip : ∀ n, ∀ z ∈ closure stripArea, (D n).2.strip (pt z) = N76_4Rigid.disc (F n) (pt (Complex.exp z))

theorem maps_exist {γ : ℝ} {D : BeadSequence} {A : Curve} (C : Chain γ D A) :
    Nonempty (Maps D A) := by
  classical
  have data := fun n => beadData' C.start (C.geom n)
  choose F a b u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 using data
  exact ⟨⟨F, a, b, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

variable {γ : ℝ} {D : BeadSequence} {A : Curve}

/-- The seam clock. -/
abbrev clk (γ : ℝ) (D : BeadSequence) (t : ℝ) : ℝ := shoreClock γ D .left t

/-- The length of the shore `s` of the bead `n` up to the half line coordinate `x`. -/
def upto (γ : ℝ) (D : BeadSequence) (n : ℕ) (s : Side) (x : ℝ) : ℝ≥0∞ :=
  (D n).2.length γ s {y | sgn s y ≤ x}

/-- The length of the whole shore. -/
def whole (γ : ℝ) (D : BeadSequence) (n : ℕ) (s : Side) : ℝ≥0∞ := (D n).2.length γ s univ

/-- The length of the shores before the bead `n`. -/
def before (γ : ℝ) (D : BeadSequence) (n : ℕ) (s : Side) : ℝ≥0∞ :=
  ∑' k, if (D k).1 < (D n).1 then whole γ D k s else 0

theorem u_mem (M : Maps D A) (n : ℕ) (s : Side) (x : ℝ) : M.u n s x ∈ Ioo (M.a n s) (M.b n s) :=
  M.urange n s ▸ mem_range_self x

theorem u_mem01 (M : Maps D A) (n : ℕ) (s : Side) (x : ℝ) : M.u n s x ∈ Ioo (0 : ℝ) 1 :=
  ⟨(M.lt n s).1.trans (u_mem M n s x).1, (u_mem M n s x).2.trans (M.lt n s).2.2⟩

theorem bank_cont (M : Maps D A) (n : ℕ) (s : Side) : Continuous ((D n).2.bank s) := by
  have : (D n).2.bank s = fun y => M.u n s (sgn s y) := funext (M.bank n s)
  rw [this]
  exact (M.ucont n s).comp (sgn_continuous s)

theorem along_apply (M : Maps D A) (s : Side) {S : Set ℝ} (hS : MeasurableSet S) :
    alongShore γ (fun n => (D n).2) s S =
      ∑' n, (D n).2.length γ s ((D n).2.bank s ⁻¹' S) := by
  rw [alongShore, Measure.sum_apply _ hS]
  exact tsum_congr fun n => Measure.map_apply (bank_cont M n s).measurable hS

theorem whole_lt_top (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) : whole γ D n s < ⊤ := by
  have hb : M.b n s ∈ Ico (0:ℝ) 1 := ⟨((M.lt n s).1.trans (M.lt n s).2.1).le, (M.lt n s).2.2⟩
  have h := (C.seam.1 s).2.2.2.1 _ hb
  rw [along_apply M s measurableSet_Icc] at h
  refine lt_of_le_of_lt (le_trans ?_ (ENNReal.le_tsum n)) h
  refine measure_mono fun y _ => ?_
  rw [mem_preimage, M.bank]
  exact ⟨(u_mem01 M n s _).1.le, (u_mem M n s _).2.le⟩

theorem along_at (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) (x : ℝ) :
    alongShore γ (fun n => (D n).2) s (Icc 0 (M.u n s x)) = before γ D n s + upto γ D n s x := by
  rw [along_apply M s measurableSet_Icc, before, upto]
  have key : ∀ k, (D k).2.length γ s ((D k).2.bank s ⁻¹' Icc 0 (M.u n s x)) =
      (if (D k).1 < (D n).1 then whole γ D k s else 0) +
        (if k = n then (D n).2.length γ s {y | sgn s y ≤ x} else 0) := by
    intro k
    rcases lt_trichotomy (D k).1 (D n).1 with h | h | h
    · have hk : k ≠ n := fun e => by rw [e] at h; exact lt_irrefl _ h
      have e : (D k).2.bank s ⁻¹' Icc 0 (M.u n s x) = univ := by
        refine eq_univ_of_forall fun y => ?_
        have hlt := (C.seam.2.2.1).2 k n (C.pos k) (C.pos n) h s y (sgn s x)
        rw [M.bank n, sgn_sgn] at hlt
        refine ⟨?_, hlt.le⟩
        rw [M.bank]
        exact (u_mem01 M k s _).1.le
      rw [e, if_pos h, if_neg hk, add_zero, whole]
    · have hk : k = n := C.inj h
      subst hk
      rw [if_neg (lt_irrefl _), if_pos rfl, zero_add]
      congr 1
      ext y
      rw [mem_preimage, M.bank, mem_setOf_eq]
      exact ⟨fun hy => (M.umono k s).le_iff_le.1 hy.2,
        fun hy => ⟨(u_mem01 M k s _).1.le, (M.umono k s).monotone hy⟩⟩
    · have hk : k ≠ n := fun e => by rw [e] at h; exact lt_irrefl _ h
      have e : (D k).2.bank s ⁻¹' Icc 0 (M.u n s x) = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have hlt := (C.seam.2.2.1).2 n k (C.pos n) (C.pos k) h s (sgn s x) y
        rw [M.bank n, sgn_sgn] at hlt
        exact absurd hy.2 (not_le.2 hlt)
      rw [e, measure_empty, if_neg (not_lt.2 h.le), if_neg hk, add_zero]
  rw [tsum_congr key, ENNReal.tsum_add, tsum_ite_eq]

theorem before_add_lt_top (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) (x : ℝ) :
    before γ D n s + upto γ D n s x < ⊤ := by
  rw [← along_at C M]
  exact (C.seam.1 s).2.2.2.1 _ ⟨(u_mem01 M n s x).1.le, (u_mem01 M n s x).2⟩

theorem before_ne_top (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) : before γ D n s ≠ ⊤ :=
  (lt_of_le_of_lt le_self_add (before_add_lt_top C M n s 0)).ne

theorem upto_ne_top (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) (x : ℝ) :
    upto γ D n s x ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (subset_univ _)) (whole_lt_top C M n s)).ne

/-- The seam clock at the shore point with half line coordinate `x`. -/
theorem clk_at (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) (x : ℝ) :
    clk γ D (M.u n s x) = (before γ D n s).toReal + (upto γ D n s x).toReal := by
  have h : shoreClock γ D s (M.u n s x) = (before γ D n s + upto γ D n s x).toReal := by
    rw [shoreClock, along_at C M]
  rw [ENNReal.toReal_add (before_ne_top C M n s) (upto_ne_top C M n s x)] at h
  rw [← h]
  exact (C.seam.2.1 ⟨(u_mem01 M n s x).1.le, (u_mem01 M n s x).2⟩ :
    shoreClock γ D .left _ = shoreClock γ D .right _) |> fun e => by
      cases s
      · rfl
      · exact e

theorem clk_mono (C : Chain γ D A) : StrictMonoOn (clk γ D) (Ico 0 1) := (C.seam.1 .left).2.1

theorem clk_cont (C : Chain γ D A) : ContinuousOn (clk γ D) (Ico 0 1) := (C.seam.1 .left).1

theorem upto_strictMono (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) :
    StrictMono fun x => (upto γ D n s x).toReal := by
  intro x y hxy
  have h := clk_mono C ⟨(u_mem01 M n s x).1.le, (u_mem01 M n s x).2⟩
    ⟨(u_mem01 M n s y).1.le, (u_mem01 M n s y).2⟩ (M.umono n s hxy)
  rw [clk_at C M, clk_at C M] at h
  change (upto γ D n s x).toReal < (upto γ D n s y).toReal
  linarith

theorem upto_continuous (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) :
    Continuous fun x => (upto γ D n s x).toReal := by
  have h : (fun x => (upto γ D n s x).toReal) =
      fun x => clk γ D (M.u n s x) - (before γ D n s).toReal := by
    funext x
    rw [clk_at C M]
    ring
  rw [h]
  exact ((clk_cont C).comp_continuous (M.ucont n s) fun x =>
    ⟨(u_mem01 M n s x).1.le, (u_mem01 M n s x).2⟩).sub continuous_const

/-- The shore measures have no atom. -/
theorem length_singleton (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) (y : ℝ) :
    (D n).2.length γ s {y} = 0 := by
  set x := sgn s y with hx
  have hsub : ∀ x' < x, {y} ⊆ {y' | sgn s y' ≤ x} \ {y' | sgn s y' ≤ x'} := by
    intro x' hx' y' hy'
    rw [mem_singleton_iff] at hy'
    subst hy'
    exact ⟨le_of_eq hx.symm, not_le.2 (hx ▸ hx')⟩
  have hm : ∀ x', MeasurableSet {y' : ℝ | sgn s y' ≤ x'} := fun x' =>
    (isClosed_le (sgn_continuous s) continuous_const).measurableSet
  have hle : ∀ x' < x, ((D n).2.length γ s {y}).toReal ≤
      (upto γ D n s x).toReal - (upto γ D n s x').toReal := by
    intro x' hx'
    have h1 : (D n).2.length γ s {y} ≤ upto γ D n s x - upto γ D n s x' := by
      refine (measure_mono (hsub x' hx')).trans_eq ?_
      exact measure_sdiff (μ := (D n).2.length γ s) (s₁ := {y' | sgn s y' ≤ x})
        (s₂ := {y' | sgn s y' ≤ x'}) (fun y' (h : sgn s y' ≤ x') => h.trans hx'.le)
        (hm x').nullMeasurableSet (upto_ne_top C M n s x')
    have h2 := ENNReal.toReal_mono (ENNReal.sub_ne_top (upto_ne_top C M n s x)) h1
    have h3 : upto γ D n s x' ≤ upto γ D n s x :=
      measure_mono fun y' (h : sgn s y' ≤ x') => h.trans hx'.le
    rwa [ENNReal.toReal_sub_of_le h3 (upto_ne_top C M n s x)] at h2
  have h0 : ((D n).2.length γ s {y}).toReal ≤ 0 := by
    have ht : Tendsto (fun x' => (upto γ D n s x).toReal - (upto γ D n s x').toReal) (𝓝[<] x)
        (𝓝 ((upto γ D n s x).toReal - (upto γ D n s x).toReal)) :=
      tendsto_const_nhds.sub ((upto_continuous C M n s).tendsto x |>.mono_left nhdsWithin_le_nhds)
    rw [sub_self] at ht
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun x' hx' => hle x' hx')
  have hfin : (D n).2.length γ s {y} ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) (whole_lt_top C M n s)).ne
  exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg) |>.resolve_right hfin

/-- `x₀` is met by both shores of the bead `n`, at the half line coordinates `xs`. -/
structure Meet (γ : ℝ) (D : BeadSequence) (n : ℕ) (x₀ : ℝ) (xs : Side → ℝ) : Prop where
  eq : ∀ s, x₀ = (before γ D n s).toReal + (upto γ D n s (xs s)).toReal

theorem Meet.before_lt {n : ℕ} {x₀ : ℝ} {xs : Side → ℝ} (h : Meet γ D n x₀ xs)
    (C : Chain γ D A) (M : Maps D A) (s : Side) : (before γ D n s).toReal < x₀ := by
  have h1 := upto_strictMono C M n s (show xs s - 1 < xs s by linarith)
  have h2 := h.eq s
  have h3 : (0:ℝ) ≤ (upto γ D n s (xs s - 1)).toReal := ENNReal.toReal_nonneg
  change (upto γ D n s (xs s - 1)).toReal < (upto γ D n s (xs s)).toReal at h1
  linarith

theorem Meet.lt_after {n : ℕ} {x₀ : ℝ} {xs : Side → ℝ} (h : Meet γ D n x₀ xs)
    (C : Chain γ D A) (M : Maps D A) (s : Side) :
    x₀ < (before γ D n s).toReal + (whole γ D n s).toReal := by
  have h1 := upto_strictMono C M n s (show xs s < xs s + 1 by linarith)
  have h2 := h.eq s
  have h3 : (upto γ D n s (xs s + 1)).toReal ≤ (whole γ D n s).toReal :=
    ENNReal.toReal_mono (whole_lt_top C M n s).ne (measure_mono (subset_univ _))
  change (upto γ D n s (xs s)).toReal < (upto γ D n s (xs s + 1)).toReal at h1
  linarith

theorem sideMass_Ioo (C : Chain γ D A) (n : ℕ) (s : Side) :
    sideMass γ D s (Ioo 0 (D n).1) = before γ D n s := by
  refine tsum_congr fun k => ?_
  by_cases h : (D k).1 < (D n).1
  · rw [if_pos (show (D k).1 ∈ Ioo 0 (D n).1 from ⟨C.pos k, h⟩), if_pos h]
    rfl
  · rw [if_neg (show (D k).1 ∉ Ioo 0 (D n).1 from fun hk => h hk.2), if_neg h]

theorem sideMass_Ioc (C : Chain γ D A) (n : ℕ) (s : Side) :
    sideMass γ D s (Ioc 0 (D n).1) = before γ D n s + whole γ D n s := by
  have key : ∀ k, (if (D k).1 ∈ Ioc 0 (D n).1 then (D k).2.length γ s univ else 0) =
      (if (D k).1 < (D n).1 then whole γ D k s else 0) +
        (if k = n then whole γ D n s else 0) := by
    intro k
    rcases lt_trichotomy (D k).1 (D n).1 with h | h | h
    · have hk : k ≠ n := fun e => by rw [e] at h; exact lt_irrefl _ h
      rw [if_pos (show (D k).1 ∈ Ioc 0 (D n).1 from ⟨C.pos k, h.le⟩), if_pos h, if_neg hk,
        add_zero]
      rfl
    · have hk : k = n := C.inj h
      subst hk
      rw [if_pos (show (D k).1 ∈ Ioc 0 (D k).1 from ⟨C.pos k, le_rfl⟩), if_neg (lt_irrefl _),
        if_pos rfl, zero_add]
      rfl
    · have hk : k ≠ n := fun e => by rw [e] at h; exact lt_irrefl _ h
      rw [if_neg (show (D k).1 ∉ Ioc 0 (D n).1 from fun hk => absurd hk.2 (not_le.2 h)),
        if_neg (not_lt.2 h.le), if_neg hk, add_zero]
  have h2 : sideMass γ D s (Ioc 0 (D n).1) =
      ∑' k, ((if (D k).1 < (D n).1 then whole γ D k s else 0) +
        (if k = n then whole γ D n s else 0)) := by
    unfold sideMass
    exact tsum_congr fun k => by convert key k
  rw [h2, ENNReal.tsum_add, tsum_ite_eq]
  congr 1

/-- The pinch of the seam before and after the bead `k`. -/
def pinches (γ : ℝ) (D : BeadSequence) : Set (ℝ × ℝ) :=
  {z | ∃ n, (D n).1 ∈ Ioi (0:ℝ) ∧
    (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))}

theorem pre_eq (C : Chain γ D A) (k : ℕ) :
    beadTotals γ D (Ioo 0 (D k).1) = ((before γ D k .left).toReal, (before γ D k .right).toReal) := by
  rw [beadTotals, sideMass_Ioo C, sideMass_Ioo C]

theorem post_eq (C : Chain γ D A) (M : Maps D A) (k : ℕ) :
    beadTotals γ D (Ioc 0 (D k).1) =
      ((before γ D k .left).toReal + (whole γ D k .left).toReal,
        (before γ D k .right).toReal + (whole γ D k .right).toReal) := by
  rw [beadTotals, sideMass_Ioc C, sideMass_Ioc C,
    ENNReal.toReal_add (before_ne_top C M k _) (whole_lt_top C M k _).ne,
    ENNReal.toReal_add (before_ne_top C M k _) (whole_lt_top C M k _).ne]

theorem before_mono {k n : ℕ} (h : (D k).1 ≤ (D n).1) (s : Side) :
    before γ D k s ≤ before γ D n s := by
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : (D j).1 < (D k).1
  · rw [if_pos hj, if_pos (hj.trans_le h)]
  · rw [if_neg hj]; exact zero_le

theorem before_add_whole_le (C : Chain γ D A) {k n : ℕ} (h : (D k).1 < (D n).1) (s : Side) :
    before γ D k s + whole γ D k s ≤ before γ D n s := by
  rw [← sideMass_Ioc C, ← sideMass_Ioo C]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : (D j).1 ∈ Ioc 0 (D k).1
  · rw [if_pos hj, if_pos (show (D j).1 ∈ Ioo 0 (D n).1 from ⟨hj.1, hj.2.trans_lt h⟩)]
  · rw [if_neg hj]; exact zero_le

/-- The pinches from the bead `n` on. -/
def latePinches (γ : ℝ) (D : BeadSequence) (n : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ k, ((D n).1 < (D k).1 ∧ z = beadTotals γ D (Ioo 0 (D k).1)) ∨
    ((D n).1 ≤ (D k).1 ∧ z = beadTotals γ D (Ioc 0 (D k).1))}

/-- No pinch joins the two sides of a meeting point. -/
theorem pinch_split (C : Chain γ D A) (M : Maps D A) {n : ℕ} {x₀ : ℝ} {xs : Side → ℝ}
    (h : Meet γ D n x₀ xs) {x y : ℝ} (hxy : seamRelation γ D (Ioi 0) x y) :
    (x < x₀ ∧ y < x₀) ∨ (x₀ < x ∧ x₀ < y ∧ (x, y) ∈ closure (latePinches γ D n)) := by
  set lo := max (before γ D n .left).toReal (before γ D n .right).toReal with hlo
  set hi := min ((before γ D n .left).toReal + (whole γ D n .left).toReal)
    ((before γ D n .right).toReal + (whole γ D n .right).toReal) with hhi
  have h1 : lo < x₀ := max_lt (h.before_lt C M _) (h.before_lt C M _)
  have h2 : x₀ < hi := lt_min (h.lt_after C M _) (h.lt_after C M _)
  have hsub : pinches γ D ⊆ (Iic lo ×ˢ Iic lo) ∪ (latePinches γ D n ∩ (Ici hi ×ˢ Ici hi)) := by
    rintro z ⟨k, _, hz⟩
    have hpre : (D k).1 ≤ (D n).1 → beadTotals γ D (Ioo 0 (D k).1) ∈ Iic lo ×ˢ Iic lo := by
      intro hk
      rw [pre_eq C]
      exact ⟨(ENNReal.toReal_mono (before_ne_top C M n _) (before_mono hk _)).trans (le_max_left _ _),
        (ENNReal.toReal_mono (before_ne_top C M n _) (before_mono hk _)).trans (le_max_right _ _)⟩
    have hpost : (D k).1 < (D n).1 → beadTotals γ D (Ioc 0 (D k).1) ∈ Iic lo ×ˢ Iic lo := by
      intro hk
      have e : ∀ s, (before γ D k s).toReal + (whole γ D k s).toReal ≤ (before γ D n s).toReal := by
        intro s
        rw [← ENNReal.toReal_add (before_ne_top C M k s) (whole_lt_top C M k s).ne]
        exact ENNReal.toReal_mono (before_ne_top C M n s) (before_add_whole_le C hk s)
      rw [post_eq C M]
      exact ⟨(e _).trans (le_max_left _ _), (e _).trans (le_max_right _ _)⟩
    have lpre : (D n).1 < (D k).1 → beadTotals γ D (Ioo 0 (D k).1) ∈ Ici hi ×ˢ Ici hi := by
      intro hk
      have e : ∀ s, (before γ D n s).toReal + (whole γ D n s).toReal ≤ (before γ D k s).toReal := by
        intro s
        rw [← ENNReal.toReal_add (before_ne_top C M n s) (whole_lt_top C M n s).ne]
        exact ENNReal.toReal_mono (before_ne_top C M k s) (before_add_whole_le C hk s)
      rw [pre_eq C]
      exact ⟨(min_le_left _ _).trans (e _), (min_le_right _ _).trans (e _)⟩
    have lpost : (D n).1 ≤ (D k).1 → beadTotals γ D (Ioc 0 (D k).1) ∈ Ici hi ×ˢ Ici hi := by
      intro hk
      rcases hk.lt_or_eq with hk | hk
      · have h3 := lpre hk
        rw [pre_eq C] at h3
        rw [post_eq C M]
        exact ⟨le_trans h3.1 (le_add_of_nonneg_right ENNReal.toReal_nonneg),
          le_trans h3.2 (le_add_of_nonneg_right ENNReal.toReal_nonneg)⟩
      · have : n = k := C.inj hk
        subst this
        rw [post_eq C M]
        refine ⟨mem_Ici.2 ?_, mem_Ici.2 ?_⟩
        · rw [hhi]; exact min_le_left _ _
        · rw [hhi]; exact min_le_right _ _
    rcases hz with rfl | rfl
    · rcases le_or_gt (D k).1 (D n).1 with hk | hk
      · exact Or.inl (hpre hk)
      · exact Or.inr ⟨⟨k, Or.inl ⟨hk, rfl⟩⟩, lpre hk⟩
    · rcases lt_or_ge (D k).1 (D n).1 with hk | hk
      · exact Or.inl (hpost hk)
      · exact Or.inr ⟨⟨k, Or.inr ⟨hk, rfl⟩⟩, lpost hk⟩
  have hmem : (x, y) ∈ closure (pinches γ D) := hxy
  have hmem' := closure_mono hsub hmem
  rw [closure_union] at hmem'
  rcases hmem' with hm | hm
  · rw [(isClosed_Iic.prod isClosed_Iic).closure_eq] at hm
    exact Or.inl ⟨lt_of_le_of_lt hm.1 h1, lt_of_le_of_lt hm.2 h1⟩
  · have hq : (x, y) ∈ Ici hi ×ˢ Ici hi :=
      closure_minimal inter_subset_right (isClosed_Ici.prod isClosed_Ici) hm
    exact Or.inr ⟨lt_of_lt_of_le h2 hq.1, lt_of_lt_of_le h2 hq.2,
      closure_mono inter_subset_left hm⟩

/-- The chains of pinches above a meeting point are carried by the affine change of clocks. -/
theorem eqvGen_transport {D' : BeadSequence} (C : Chain γ D A) (M : Maps D A) {n : ℕ} {x₀ : ℝ}
    {xs : Side → ℝ} (h : Meet γ D n x₀ xs) {g : ℝ → ℝ} (hg : Continuous g)
    (hmap : ∀ z ∈ latePinches γ D n, (g z.1, g z.2) ∈ pinches γ D')
    {x y : ℝ} (hxy : Relation.EqvGen (seamRelation γ D (Ioi 0)) x y) :
    (x < x₀ ↔ y < x₀) ∧ (x₀ < x ↔ x₀ < y) ∧
      (x₀ < x → Relation.EqvGen (seamRelation γ D' (Ioi 0)) (g x) (g y)) := by
  induction hxy with
  | rel x y hr =>
    rcases pinch_split C M h hr with ⟨hx, hy⟩ | ⟨hx, hy, hc⟩
    · exact ⟨iff_of_true hx hy, iff_of_false (not_lt.2 hx.le) (not_lt.2 hy.le),
        fun h' => absurd h' (not_lt.2 hx.le)⟩
    · refine ⟨iff_of_false (not_lt.2 hx.le) (not_lt.2 hy.le), iff_of_true hx hy, fun _ => ?_⟩
      refine Relation.EqvGen.rel _ _ ?_
      have h1 : (g x, g y) ∈ closure ((fun z : ℝ × ℝ => (g z.1, g z.2)) '' latePinches γ D n) :=
        image_closure_subset_closure_image
          ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd)) ⟨(x, y), hc, rfl⟩
      have h2 : (fun z : ℝ × ℝ => (g z.1, g z.2)) '' latePinches γ D n ⊆ pinches γ D' := by
        rintro _ ⟨z, hz, rfl⟩
        exact hmap z hz
      exact closure_mono h2 h1
  | refl x => exact ⟨Iff.rfl, Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, ih.2.1.symm, fun hy => (ih.2.2 (ih.2.1.2 hy)).symm _ _⟩
  | trans x y z _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1,
      fun hx => (ih1.2.2 hx).trans _ _ _ (ih2.2.2 (ih1.2.1.1 hx))⟩

end IGBlueprint.Lib.N76_5Tail
