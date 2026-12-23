import IGBlueprint.Lib.N11_1FinDefs
import IGBlueprint.Lib.N11_1WidRow

/-!
 # Node 11.1 for wider gates: the remaining statements
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.Wid.N11_1FinDefs

open IGBlueprint.Lib.N11_1FinDefs

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.eq
  Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low
  Lft.mk Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos
  Rail.flip Rail.inj Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec
  Rail.recOn Rail.rf_neg Rail.rinj Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk
  Rails.rec Rails.recOn Rails.top ball_cell' ball_sub ball_wide be_lim be_rail bot_tall box_tall
  box_wide conj_low ct ct_inn deriv_turn duo_E exists_levels inn inn_box inn_convex lft_harm log_E
  lowBox low_tall mn_harm mn_rail neg_E q_box q_low rail_ne rail_ne_q real_box reg_bot reg_top
  rf_diff seg_low sp sp_acc sp_lim sp_lim' sp_mem tall top_path top_tall turn turn_box turn_diff
  turn_im turn_re turn_tall turn_turn turned_lim up_mem v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinAff (Pos af)
open IGBlueprint.Lib.N11_1FinRec (Late tested)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinKer (offCov)
open IGBlueprint.Lib.N4_1Parts (Traced)

/-! ### The observations in the gates -/

/-- The observed part of a gate, on the side of the cap. -/
def slab : Window := ⟨box (Ioo 1 3) 0 Hh, isOpen_box isOpen_Ioo 0 Hh⟩

/-- One field for each gate. -/
abbrev Row (n : ℕ) := Fin n → Fld slab

variable {n : ℕ}

/-- The lift of the argument of the derivative of the gate `i`, zero on its lower side. -/
def lf (P : Partition n) (i : Fin n) : ℂ → ℝ := Classical.epsilon (Lft (gp P i))

/-- The field in the coordinates of the gates. -/
def obs (k : ℝ) (P : Partition n) (h : HField) : Row n := fun i =>
  coordField slab (gp P i) (lf P i) (chi k) h

/-- The law of the observation before the curve. -/
def initial (k : ℝ) (P : Partition n) : Measure (Row n) := (P.d.w.field k).map (obs k P)

/-- The confined records together with the observation. -/
def joint (k : ℝ) (P : Partition n) (S : PrefixStop) : Measure (Curve × Row n) :=
  ((coupled k P.d.w).restrict {p | P.confined S p.1.path}).map
    fun p => (P.read S p.1.path, obs k P p.2)

/-- The transfer of a test through the gate `i`. -/
def pushT (P : Partition n) (i : Fin n) (φ : Test slab) : HTest :=
  Classical.epsilon fun ψ : HTest => tsupport ψ ⊆ gp P i '' points slab ∧
    ∀ z ∈ points slab, ψ (gp P i z) * ‖deriv (gp P i) z‖ ^ 2 = φ z

/-! ### Two launches of one half-plane -/

namespace Twin

end Twin

/-- The two launches of a comparison. The common coordinate is that of the cores after a change `m` of the
half-plane which puts a common target, or a point of the gate before both targets, at infinity. -/
structure Starts (C : Comparison n) (s : Twin) (m : SphereMap) : Prop where
  word : ∀ t, s.w t = (C.A t).d.w
  bij : BijOn m half half
  bij' : BijOn m (closure half) (closure half)
  cont : ContinuousOn m (closure half)
  zero : m (pt 0) = pt 0
  map : ∀ t, ∀ z ∈ IGBlueprint.H, pt (s.f t z) = (C.A t).core (m (pt z))
  wall : ∀ t, ∀ x ∈ s.G, realPt (s.b t x) = (C.A t).core (m (realPt x))
  gen : ∀ t, ∀ p ∈ closure half \ half, (C.A t).core (m p) ∉ (C.A t).wall →
    (∃ x ∈ s.G, p = realPt x) ∨ (p = pole ∧ ∀ t', (C.A t').core (m pole) = pole)

/-- (1) A comparison has its two launches. Deterministic. -/
def Start : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → ∀ C : Comparison n, C.valid N B δ →
  ∃ s m, s.Ok k ∧ Starts C s m

/-- (4) Agreement of the curves gives the same records. -/
def Finish : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → ∀ C : Comparison n, C.valid N B δ →
  ∀ s m, s.Ok k → Starts C s m → ∀ J, s.Joined k J →
    (∀ᵐ p ∂J, s.follows false p.1.1 p.2.1 ∧ s.follows true p.2.1 p.1.1) →
    ∀ᵐ p ∂J, ((C.A false).confined C.S p.1.1.path ↔ (C.A true).confined C.S p.2.1.path) ∧
      ((C.A false).confined C.S p.1.1.path →
        (C.A false).read C.S p.1.1.path = (C.A true).read C.S p.2.1.path)

/-- (5) The initial fields on the common side and in the gates differ by a density of the gates. -/
def CapDensity : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → ∀ C : Comparison n,
  C.valid N B δ → ∀ s m, s.Ok k → Starts C s m → ∃ D : Row n → ℝ≥0∞, Pos D ∧
    ((C.A true).d.w.field k).map (fun h => (s.read k true h, obs k (C.A true) h)) =
      (((C.A false).d.w.field k).map fun h => (s.read k false h, obs k (C.A false) h)).withDensity
        fun p => D p.2

end IGBlueprint.Lib.Wid.N11_1FinDefs
