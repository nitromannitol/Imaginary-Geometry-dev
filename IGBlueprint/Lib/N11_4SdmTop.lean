import IGBlueprint.Lib.N11_4SdmTel
import IGBlueprint.Lib.N11_4SdmChn
import IGBlueprint.Lib.N11_4SdeMid

/-! # Node 11.4, the middle of a walk: the gluing over the stages

`Tele`: the stages of a walk between the two boxes for one copy (`Rule`), the reference strokes, and for each gate `j` the laws `μ j t z` of the
field in the gate, in two worlds `t`, at the state `z` (environment, path so far). The log density of a stroke is the sum over the gates
of `γ j`, and `γ j` compares the density between the two worlds before and after the stroke (`Tilt`). So along the stages the `γ j` telescope:
the log factor of the whole arc in the gate `j` sees only the laws at the FIRST and at the LAST state.

`MidTele Adm i k p`: such data exist, with a lower bound `c` for the affinities of the laws, and the laws at the first and at the last states are
close for matching records. `midPartA_of_tele : MidTele Adm i k p → MidPartA Adm i k p`. The two arcs of a pair may have different numbers of stages. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_1FinAff (af)
open Strand (Based)

/-- The environment of a walk: what is seen of the middle and of the first walk, and the path so far (`front`). -/
abbrev Env := View × (Curve × Curve)

/-- What the reference sees of it: the two records and the crossing. -/
abbrev Ref := (Curve × Curve) × Curve

def see (y : Env) : Ref := (y.1.1, y.2.1)

theorem meas_see : Measurable see := by unfold see; fun_prop

/-- The stages of the walk for one copy. `gam`, `mu`: one for each gate. -/
structure Tele where
  r : Rule Ref
  b : Back r
  A : Kernel (Env × Curve) Curve
  R : Kernel (Ref × Curve) Curve
  finA : IsFiniteKernel A
  finR : IsFiniteKernel R
  n : ℕ
  gam : Fin n → (Env × Curve) × Curve → ℝ
  mgam : ∀ j, Measurable (gam j)
  /-- The good environments. -/
  E : Set Env
  aE : Ana E
  /-- The good live states, and the good strokes. -/
  V : Set (Env × Curve)
  Gs : Set ((Env × Curve) × Curve)
  aV : Ana V
  aG : Ana Gs
  /-- The number of stages, and the test for the last state. -/
  N : ℕ
  F : Set (Ref × Curve)
  mF : MeasurableSet F
  Ω : Type
  mΩ : MeasurableSpace Ω
  mu : Fin n → Bool → Env × Curve → Measure Ω

attribute [instance] Tele.finA Tele.finR Tele.mΩ

namespace Tele
variable (T : Tele)

theorem mF' : MeasurableSet {z : Env × Curve | (see z.1, z.2) ∈ T.F} :=
  ((meas_see.comp measurable_fst).prodMk measurable_snd) T.mF

/-- The state before the first stroke. -/
def first (y : Env) : Env × Curve := (y, T.r.ini (see y))

/-- The law of the path in stages, and its reference. -/
def tru : Kernel Env Curve := (T.r.pull see meas_see).tot T.A T.N T.mF'
def ref : Kernel Ref Curve := T.r.tot T.R T.N T.mF

instance : IsFiniteKernel T.ref := by unfold ref; infer_instance
instance : IsFiniteKernel T.tru := by unfold tru; infer_instance

/-- The good arcs. -/
def good : Set (Env × Curve) := {z | z.1 ∈ T.E} ∩ Good T.r T.b see T.V T.Gs T.N T.F

def sum (z : (Env × Curve) × Curve) : ℝ := ∑ j, T.gam j z

/-- The log factor of an arc. -/
def lf : Env × Curve → ℝ := Gam T.r T.b see T.sum

/-- What the stages do for every environment. -/
structure Works (c : ℝ) : Prop where
  prob : ∀ j t z, IsProbabilityMeasure (T.mu j t z)
  reads : Reads T.r T.b see T.V T.Gs
  /-- An arc which is over before the first stroke. -/
  idle : ∀ y ∈ T.E, (see y, T.r.ini (see y)) ∈ T.F → ∀ j,
    Tilt (T.mu j false (T.first y)) (T.mu j true (T.first y)) (T.mu j false (T.first y)) (T.mu j true (T.first y)) 0
  stroke : ∀ z ∈ T.V, T.A z = weight (T.R (see z.1, z.2)) fun σ => Real.exp (T.sum (z, σ))
  full : ∀ z ∈ T.V, ∀ᵐ σ ∂(T.R (see z.1, z.2)), (z, σ) ∈ T.Gs
  tilt : ∀ y m σ, y ∈ T.E → (∃ n, (y, m) ∈ Gd T.r T.b see T.V T.Gs n) → (y, m) ∈ T.V → (see y, m) ∈ T.r.Lv → ((y, m), σ) ∈ T.Gs → ∀ j,
    Tilt (T.mu j false (y, m)) (T.mu j true (y, m)) (T.mu j false (y, T.r.nx ((see y, m), σ))) (T.mu j true (y, T.r.nx ((see y, m), σ)))
      (T.gam j ((y, m), σ))
  low : ∀ z ∈ T.good, ∀ j, c ≤ af (T.mu j false (T.first z.1)) (T.mu j true z) ∧ c ≤ af (T.mu j true (T.first z.1)) (T.mu j false z)

/-- The stages draw the arc of the walk. -/
structure Draws {A : Scheme} (Φ : Strand A) : Prop where
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.law₁ x y = Φ.law₀ x y ⊗ₘ T.tru.comap (Prod.mk (Φ.view x y)) measurable_prodMk_left
  env : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ u ∂Φ.law₀ x y, (Φ.view x y, u) ∈ T.E
  live : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ u ∂Φ.law₀ x y, ∀ n,
    ∀ᵐ m ∂(T.r.pull see meas_see).run T.A n (Φ.view x y, u), (see (Φ.view x y, u), m) ∈ T.r.Lv → ((Φ.view x y, u), m) ∈ T.V

/-- For two good arcs with the same missing ends and the same way up to the end of the crossing, whose records match to the depth `R`, the laws
in the gates at the first and at the last state are close. -/
def Close {A : Scheme} (Φ : Strand A) (R η : ℝ) : Prop :=
  ∀ (v v' : View) (u : Curve × Curve) (m m' : Curve), ((v, u), m) ∈ T.good → ((v', u), m') ∈ T.good → v.2 = v'.2 →
    Φ.Match R v.1 v'.1 (u.1.join m) (u.1.join m') → ∀ j t,
      1 - η ≤ af (T.mu j t (T.first (v, u))) (T.mu j t (T.first (v', u))) ∧ 1 - η ≤ af (T.mu j t ((v, u), m)) (T.mu j t ((v', u), m'))

variable {T}

/-- **The telescope.** -/
theorem Works.tel {c : ℝ} (h : T.Works c) (j : Fin T.n) : ∀ (n : ℕ) (z : Env × Curve), z.1 ∈ T.E → z ∈ Gd T.r T.b see T.V T.Gs (n + 1) →
    Tilt (T.mu j false (T.first z.1)) (T.mu j true (T.first z.1)) (T.mu j false z) (T.mu j true z) (Sig T.r T.b see (T.gam j) (n + 1) z) := by
  have := h.prob
  have one : ∀ (n : ℕ) (z : Env × Curve), z.1 ∈ T.E → z ∈ Gd T.r T.b see T.V T.Gs (n + 1) →
      Tilt (T.mu j false (lst T.r T.b see z).1) (T.mu j true (lst T.r T.b see z).1) (T.mu j false z) (T.mu j true z)
        (T.gam j (lst T.r T.b see z)) := by
    rintro n ⟨y, m⟩ hE ⟨h1, h2, h3, h4, h5, -⟩
    have := h.tilt y _ _ hE ⟨n, h1⟩ h3 h2 h4 j
    have e : T.r.nx ((see y, (T.b.prv (see y, m)).1), (T.b.prv (see y, m)).2) = m := h5
    change Tilt _ _ (T.mu j false (y, T.r.nx ((see y, (T.b.prv (see y, m)).1), (T.b.prv (see y, m)).2)))
      (T.mu j true (y, T.r.nx ((see y, (T.b.prv (see y, m)).1), (T.b.prv (see y, m)).2))) _ at this
    rwa [e] at this
  intro n
  induction n with
  | zero =>
    intro z hE hz
    have h1 := one 0 z hE hz
    have e : (lst T.r T.b see z).1 = T.first z.1 := Prod.ext rfl hz.1
    show Tilt _ _ _ _ (0 + _)
    rw [zero_add, ← e]
    exact h1
  | succ n ih =>
    intro z hE hz
    exact (ih (lst T.r T.b see z).1 hE hz.1).trans (one _ z hE hz)

theorem sig_sum (n : ℕ) : ∀ z : Env × Curve, Sig T.r T.b see T.sum n z = ∑ j, Sig T.r T.b see (T.gam j) n z := by
  induction n with
  | zero => intro z; simp [Sig]
  | succ n ih => intro z; simp only [Sig, ih, sum, Finset.sum_add_distrib]

/-- The log factor of a good arc is a sum over the gates of telescoped factors. -/
theorem Works.split {c : ℝ} (h : T.Works c) {z : Env × Curve} (hz : z ∈ T.good) : ∃ x : Fin T.n → ℝ, T.lf z = ∑ j, x j ∧ ∀ j,
    Tilt (T.mu j false (T.first z.1)) (T.mu j true (T.first z.1)) (T.mu j false z) (T.mu j true z) (x j) := by
  obtain ⟨hE, ⟨-, h1⟩, h2⟩ := hz
  have h3 := h2 _ rfl
  refine ⟨fun j => Sig T.r T.b see (T.gam j) (T.b.cnt (see z.1, z.2)) z, sig_sum _ z, fun j => ?_⟩
  cases hn : T.b.cnt (see z.1, z.2) with
  | zero =>
    rw [hn] at h3
    have e : z.2 = T.r.ini (see z.1) := h3
    rw [e] at h1
    have e' : z = T.first z.1 := Prod.ext rfl e
    have := h.idle z.1 hE h1 j
    rwa [← e'] at this ⊢
  | succ n =>
    rw [hn] at h3
    exact h.tel j n z hE h3

theorem Works.bdd {c : ℝ} (hc : 0 < c) (h : T.Works c) {z : Env × Curve} (hz : z ∈ T.good) : |T.lf z| ≤ T.n * (4 * (1 / c)) := by
  obtain ⟨x, e, hx⟩ := h.split hz
  have := h.prob
  rw [e]
  calc _ ≤ ∑ j, |x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin T.n, 4 * (1 / c) := Finset.sum_le_sum fun j _ => tilt_bound hc (hx j) (h.low z hz j).1 (h.low z hz j).2
    _ = _ := by simp

theorem Works.close {c η : ℝ} (hc : 0 < c) (h : T.Works c) {A : Scheme} {Φ : Strand A} {R : ℝ} (hn : T.Close Φ R η) {v v' : View} {u : Curve × Curve}
    {m m' : Curve} (h1 : ((v, u), m) ∈ T.good) (h2 : ((v', u), m') ∈ T.good) (hv : v.2 = v'.2)
    (hm : Φ.Match R v.1 v'.1 (u.1.join m) (u.1.join m')) : |T.lf ((v, u), m) - T.lf ((v', u), m')| ≤ T.n * (4 * (2 * √(2 * η) / c)) := by
  obtain ⟨x, e, hx⟩ := h.split h1
  obtain ⟨x', e', hx'⟩ := h.split h2
  have := h.prob
  have H := hn v v' u m m' h1 h2 hv hm
  rw [e, e', ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j, |x j - x' j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin T.n, 4 * (2 * √(2 * η) / c) := Finset.sum_le_sum fun j _ =>
        tilt_close hc (hx j) (hx' j) (h.low _ h1 j).1 (h.low _ h1 j).2 (h.low _ h2 j).1 (h.low _ h2 j).2 (H j false).1 (H j true).1
          (H j false).2 (H j true).2
    _ = _ := by simp

theorem msum : Measurable T.sum := by
  have := T.mgam
  unfold sum
  fun_prop

variable (T) in
/-- The data of the middle. -/
def mid : N11_4Sde.MidDataA where
  R := T.ref
  g := T.lf
  G := T.good
  fin := inferInstance
  meas := meas_Gam meas_see msum
  ana := (T.aE.preimage measurable_fst).inter (ana_Good meas_see T.aV T.aG T.N T.mF)

theorem Works.holds {c : ℝ} (hc : 0 < c) (h : T.Works c) {A : Scheme} {Φ : Strand A} (hd : T.Draws Φ) : MidHoldsA T.mid Φ (T.n * (4 * (1 / c))) := by
  have G : ∀ y : Env, (∀ n, ∀ᵐ m ∂(T.r.pull see meas_see).run T.A n y, (see y, m) ∈ T.r.Lv → (y, m) ∈ T.V) →
      T.tru y = weight (T.ref (see y)) (fun m => Real.exp (T.lf (y, m))) ∧ ∀ᵐ m ∂T.ref (see y), (y, m) ∈ Good T.r T.b see T.V T.Gs T.N T.F := fun y hy =>
    glue meas_see msum T.aV T.aG h.reads h.stroke h.full T.N T.mF T.mF' hy
  refine ⟨fun z hz => h.bdd hc hz, fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [hd.law x hx, hd.live x hx] with y h1 h2
    have mg : Measurable (Function.uncurry fun (u : Curve × Curve) (m : Curve) => ENNReal.ofReal (Real.exp (T.lf ((Φ.view x y, u), m)))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((meas_Gam meas_see (msum (T := T))).comp (by fun_prop)))
    have : IsSFiniteKernel (T.mid.ker (Φ.view x y)) := by
      unfold N11_4Sde.MidDataA.ker
      exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ fun _ _ => ENNReal.ofReal_ne_top
    rw [h1]
    refine Measure.compProd_congr ?_
    filter_upwards [h2] with u hu
    have e : T.mid.ker (Φ.view x y) u = (T.ref (see (Φ.view x y, u))).withDensity fun m => ENNReal.ofReal (Real.exp (T.lf ((Φ.view x y, u), m))) :=
      Kernel.withDensity_apply _ mg u
    rw [e]
    exact (G _ hu).1
  · filter_upwards [hd.live x hx, hd.env x hx] with y h2 h3
    filter_upwards [h2, h3] with u hu hE
    exact (G _ hu).2.mono fun m hm => ⟨hE, hm⟩

end Tele

/-- **The middle in stages which telescope.** -/
def MidTele (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ (c Dm : ℝ) (n : ℕ) (T : Copy A → ℝ → Tele), 0 < c ∧ (∀ C D, (T C D).n = n) ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → (T C D).Works c ∧ (T C D).Draws Φ) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → (T C D).Close Φ R η

/-- **`MidPartA` from the stages.** -/
theorem midPartA_of_tele {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (h : MidTele Adm i k p) :
    N11_4Sde.MidPartA Adm i k p := by
  filter_upwards [h] with L h A hA J₀ J₁ h₀ h₁ s
  obtain ⟨c, Dm, n, T, hc, hn, H, K⟩ := h A hA J₀ J₁ h₀ h₁ s
  have mono : ∀ {Q : N11_4Sde.MidDataA} {Φ : Strand A} {M M' : ℝ}, M ≤ M' → MidHoldsA Q Φ M → MidHoldsA Q Φ M' := fun hM h =>
    ⟨fun z hz => (h.bdd z hz).trans hM, h.law, h.full⟩
  refine ⟨n * (4 * (1 / c)) + 1, Dm, fun C D => (T C D).mid, by positivity, fun C D D₀ D₁ => ?_, fun ε hε => ?_⟩
  · intro Φ hΦ
    obtain ⟨w, d⟩ := H C D D₀ D₁ hΦ
    have := w.holds hc d
    rw [hn] at this
    exact mono (by linarith) this
  · -- the choice of `η`
    have lim : Tendsto (fun η : ℝ => n * (4 * (2 * √(2 * η) / c))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => n * (4 * (2 * √(2 * η) / c)) := by fun_prop
      have h0 := this.tendsto 0
      simp only [mul_zero, Real.sqrt_zero, zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨η, h1, h2⟩ := ((lim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    filter_upwards [K η h2] with R hR C D D₀ D₁ Φ hΦ hcl v v' u m m' g g' hv hm
    have := (H C D D₀ D₁ hΦ).1.close hc (hR C D D₀ D₁ hΦ hcl) g g' hv hm
    rw [hn] at this
    exact this.trans h1.le

end IGBlueprint.Lib.N11_4Sdm
