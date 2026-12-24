import IGBlueprint.Lib.N72_8FinTcsBnk
import IGBlueprint.Lib.N72_8FinRidRes
import IGBlueprint.Lib.N72_8FinTsnDefs

/-!
# Node 72.8, `CutSample`: the rest of the strand beyond the cut

`Cu.field`: the field of the rest in the slit chart. `Cu.clock`: the walk beyond the cut on the clock of the rest. `Cu.rest`: **the record `Rest`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tcs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg)
open IGBlueprint.Lib.N62_8Fin (later)
open IGBlueprint.Lib.N72_8Fin.Rid (rst_clock)
open QuantumZipper (Hbar)

namespace Cu

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {G : HField} {R : Curve} {i : BoundaryTurn} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ} {h : HField} {X : Stage}
  {S : ℝ≥0∞} {f₁ : ℂ → ℂ} {θ₁ : ℂ → ℝ} {s₀ s₁ v : ℝ} {σ : ℝ≥0}
variable (C : Cu k b u G R i f q w l h X S f₁ θ₁ s₀ s₁ v σ)
include C

theorem field : X.active k (shift h (i.θ * chi k)) σ =
    shift (coordField hWin (localCoord (f ∘ X.zipChart σ)) (fun z => θ₁ (zipMap X σ z) + zipArg X σ z) (chi k) G) (i.θ * chi k) := by
  rw [active_shift C.ok.reg C.life.le, C.fld, N27_4Fin.active_pocket C.ok.reg C.life.le C.plate k G]
  congr 1
  refine (N4_6FieldRead.pullAdd_congr_on (V := hWin) _ (fun z hz => ?_) fun z _ => rfl).symm
  have hz' : z ∈ H := hz
  exact C.coord (up_bar hz')

/-- **The walk beyond the cut on the clock of the rest.** -/
theorem clock (Rs : N43_1Fin.Rst X (later X (turnW k w (i.θ - l)) σ) σ) {Y : Stage} (hY : Y.path = X.liftedFuture σ) :
    ∃ κ : ℝ → ℝ, κ v = 0 ∧ ContinuousOn κ (Ico v s₁) ∧ StrictMonoOn κ (Ico v s₁) ∧ MapsTo κ (Ico v s₁) (Ico 0 1) ∧
      ∀ o ∈ Ico v s₁, (f ∘ X.zipChart σ) (Y.path.run (κ o)) = R.run o := by
  set Z := later X (turnW k w (i.θ - l)) σ with hZ
  obtain ⟨τ, D, hτ⟩ := rst_clock C.ok.reg Rs
  have hp : Y.path = Z.path := hY.trans (N4_6Lifted.liftedFuture_eq Rs.ga Rs.gb Rs.Wa Rs.Wb Rs.a0 Rs.b0 Rs.pos Rs.lt Rs.life Rs.shift)
  set g : ℝ → Sph := fun r => (f ∘ X.zipChart σ) (Y.path.run r) with hg
  set J : Set ℝ := {r | r ∈ Ico (0 : ℝ) 1 ∧ ((σ + τ r : ℝ≥0) : ℝ≥0∞) < S} with hJ
  have g1 : ∀ r ∈ Ico (0 : ℝ) 1, g r = f (pt (X.η (σ + τ r))) := fun r hr => by
    show f (X.zipChart σ (Y.path.run r)) = _
    rw [hp, hτ r hr, N4_6PathTip.tip_eq_all Rs.ga Rs.gb Rs.Wa Rs.Wb Rs.a0 Rs.b0 Rs.pos Rs.lt Rs.life Rs.shift]
  have hI : ∀ {o}, o ∈ Ico v s₁ → o ∈ Icc s₀ s₁ := fun ho => ⟨C.hv.1.le.trans ho.1, ho.2.le⟩
  -- the order
  have ord : ∀ r ∈ J, ∀ r' ∈ J, ∀ o ∈ Ico v s₁, ∀ o' ∈ Ico v s₁, g r = R.run o → g r' = R.run o' → (o < o' ↔ r < r') := fun r hr r' hr' o ho o' ho' e e' => by
    rw [C.lt_iff hr.2.le hr'.2.le (hI ho) (hI ho') (e.symm.trans (g1 r hr.1)) (e'.symm.trans (g1 r' hr'.1)), add_lt_add_iff_left, D.mono.lt_iff_lt hr.1 hr'.1]
  have ex : ∀ o ∈ Ico v s₁, ∃ r ∈ J, g r = R.run o := fun o ho => by
    obtain ⟨s, h1, h2⟩ := C.bwd ⟨C.hv.1.le.trans ho.1, ho.2⟩
    have h3 : σ ≤ s := not_lt.1 fun hlt => absurd ((C.lt_iff h1.le C.lt.le (hI ho) C.hvI h2 C.at_).2 hlt) (not_lt.2 ho.1)
    have h4 : ((s - σ : ℝ≥0) : ℝ≥0∞) < Z.life := by
      rw [Rs.life, ENNReal.coe_sub]
      exact ENNReal.sub_lt_of_lt_add (ENNReal.coe_le_coe.2 h3) (by rw [tsub_add_cancel_of_le C.life.le]; exact h1.trans_le C.go.life)
    obtain ⟨r, hr, e⟩ := D.surj _ h4
    have h5 : σ + τ r = s := by rw [e, add_tsub_cancel_of_le h3]
    exact ⟨r, ⟨hr, by rw [h5]; exact h1⟩, by rw [g1 r hr, h5, h2]⟩
  have fw : ∀ r ∈ J, ∃ o ∈ Ico v s₁, g r = R.run o := fun r hr => by
    obtain ⟨o, ho, e⟩ := C.fwd hr.2.le
    have h2 : v ≤ o := not_lt.1 fun hlt => absurd ((C.lt_iff hr.2.le C.lt.le ho C.hvI e C.at_).1 hlt) (not_lt.2 le_self_add)
    refine ⟨o, ⟨h2, lt_of_le_of_ne ho.2 fun hoe => ?_⟩, (g1 r hr.1).trans e.symm⟩
    -- the end of the piece is not before the end of the time
    rcases eq_or_ne S ⊤ with ht | ht
    · have h3 : ((σ + τ r + 1 : ℝ≥0) : ℝ≥0∞) ≤ S := by rw [ht]; exact le_top
      obtain ⟨o', ho', e'⟩ := C.fwd h3
      have := (C.lt_iff hr.2.le h3 ho ho' e e').2 (lt_add_one _)
      exact absurd ho'.2 (not_le.2 (hoe ▸ this))
    · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = S := ⟨_, ENNReal.coe_toNNReal ht⟩
      obtain ⟨o', ho', e'⟩ := C.fwd hT.le
      have := (C.lt_iff hr.2.le hT.le ho ho' e e').2 (ENNReal.coe_lt_coe.1 (hT ▸ hr.2))
      exact absurd ho'.2 (not_le.2 (hoe ▸ this))
  have injJ : InjOn g J := fun r hr r' hr' e => by
    obtain ⟨o, ho, h1⟩ := fw r hr
    have h2 : g r' = R.run o := e ▸ h1
    rcases lt_trichotomy r r' with h3 | h3 | h3
    · exact absurd ((ord r hr r' hr' o ho o ho h1 h2).2 h3) (lt_irrefl _)
    · exact h3
    · exact absurd ((ord r' hr' r hr o ho o ho h2 h1).2 h3) (lt_irrefl _)
  set κ : ℝ → ℝ := fun o => Function.invFunOn g J (R.run o) with hκ
  have k1 : ∀ o ∈ Ico v s₁, κ o ∈ J ∧ g (κ o) = R.run o := fun o ho => by
    have h1 : ∃ r ∈ J, g r = R.run o := ex o ho
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have mono : StrictMonoOn κ (Ico v s₁) := fun o ho o' ho' hlt => (ord _ (k1 o ho).1 _ (k1 o' ho').1 o ho o' ho' (k1 o ho).2 (k1 o' ho').2).1 hlt
  have hvv : v ∈ Ico v s₁ := ⟨le_rfl, C.hv.2⟩
  have h0J : (0 : ℝ) ∈ J := ⟨⟨le_rfl, one_pos⟩, by rw [D.zero, add_zero]; exact C.lt⟩
  have h0 : g 0 = R.run v := by rw [g1 0 h0J.1, D.zero, add_zero, C.at_]
  refine ⟨κ, injJ (k1 v hvv).1 h0J ((k1 v hvv).2.trans h0.symm), fun o ho => ?_, mono, fun o ho => (k1 o ho).1.1, fun o ho => (k1 o ho).2⟩
  obtain ⟨o', h1, h2⟩ := exists_between ho.2
  have ho' : o' ∈ Ico v s₁ := ⟨ho.1.trans h1.le, h2⟩
  have hsub : Icc v o' ⊆ Ico v s₁ := fun x hx => ⟨hx.1, hx.2.trans_lt h2⟩
  have hK : Icc 0 (κ o') ⊆ J := fun r hr => by
    have h3 : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt (k1 o' ho').1.1.2⟩
    refine ⟨h3, lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) (k1 o' ho').1.2⟩
    exact add_le_add_right (D.mono.monotoneOn h3 (k1 o' ho').1.1 hr.2) _
  have hgc : ContinuousOn g (Icc 0 (κ o')) := by
    refine C.fit'.geo.cont.comp (N17_2Window.continuous_run _).continuousOn fun r hr => ?_
    rw [hp, hτ r (hK hr).1]
    exact N4_5.pt_mem_closure_half (Rs.gb.2.1 _ (D.lt r (hK hr).1).le)
  have h4 := N66_1Fin.cont_inv isCompact_Icc hgc (injJ.mono hK)
  have hm : ∀ x ∈ Icc v o', κ x ∈ Icc 0 (κ o') := fun x hx => ⟨(k1 x (hsub hx)).1.1.1, mono.monotoneOn (hsub hx) ho' hx.2⟩
  have h5 : ContinuousOn κ (Icc v o') := by
    refine (h4.comp (N17_2Window.continuous_run R).continuousOn fun x hx => ⟨κ x, hm x hx, (k1 x (hsub hx)).2⟩).congr fun x hx => ?_
    have h6 : ∃ r ∈ Icc 0 (κ o'), g r = R.run x := ⟨κ x, hm x hx, (k1 x (hsub hx)).2⟩
    exact injJ (k1 x (hsub hx)).1 (hK (Function.invFunOn_mem h6)) ((k1 x (hsub hx)).2.trans (Function.invFunOn_eq h6).symm)
  refine (h5 o ⟨ho.1, h1.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with x hx hx'
  exact ⟨hx.1, le_of_lt hx'⟩

/-- **The record `Rest`.** -/
theorem rest (Rs : N43_1Fin.Rst X (later X (turnW k w (i.θ - l)) σ) σ) {Y : Stage} (hY : Y.path = X.liftedFuture σ) (hm : ∀ o ∈ Ioo v s₁, ∀ y ∈ b.changes, R.run o ≠ realPt y) :
    ∃ Z α κ, Tsn.Rest k b G R i.θ s₀ v s₁ Z α (X.reword (turnW k w (i.θ - l)) σ) Y (X.active k (shift h (i.θ * chi k)) σ) κ := by
  obtain ⟨κ, h1, h2, h3, h4, h5⟩ := C.clock Rs hY
  exact ⟨f ∘ X.zipChart σ, _, κ, ⟨C.chord, C.comp, C.zlift, C.field, C.simple, C.opening, h1, h2, h3, h4, h5, C.flank, C.circ, hm⟩⟩

end Cu

end IGBlueprint.Lib.N72_8Fin.Tcs
