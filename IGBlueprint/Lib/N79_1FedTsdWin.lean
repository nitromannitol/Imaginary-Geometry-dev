import IGBlueprint.Lib.N79_1FedTsdTrf
import IGBlueprint.Lib.N79_1FedWgtAsm
import IGBlueprint.Lib.N79_1CovHlf

/-!
# `TurnSide` of node 79.1: small windows and the data at the contacts

`Lines`: what one field must have for the lines of the edge with rational data. `small_win`: near a contact a line of the edge runs along a line in a window as
small as we like. `line_data`: so the data at the contact are between the critical heights. `one_side`: two contacts over one point of the annulus with such
data are on the same side of the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1FedTsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed InteractingSLE.Supp9B
open InteractingSLE (closedLeftSide)
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec jumps height_const)
open IGBlueprint.Lib.N79_1Pos (capOut)
open IGBlueprint.Lib.N79_1RulCal (Edged)
open IGBlueprint.Lib.N79_1RulBas (EFits leftHeight_turn)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf ae_lineIn ready_change edgeLine_rot CoverAt cover_half cover_rot markHalf small_disc through_subarc capOut_sub)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {L : CircleWord → Measure DiskPair}

/-- Near its contacts a line runs along lines which start near the contact. -/
def Covered (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c ε y : ℝ) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (I.edgeLine p false c ε y h).run τ = pt (y₀ * Complex.I) → |y₀ - c| < ε ∧
    ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |y' - y₀| < r ∧ |(y':ℝ) - c| < ε ∧ (edgeWord p I false c ε y').ready ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
        ((I.edgeLine p false c ε y h).part a b).subarc ((I.edgeLine p false c ε y' h).through (capOut y' r))

theorem refs_cover (S : Sit p I x L) {c ε y : ℚ} (hO : OkT p I (mid I x) c ε y) : Refs p I x L fun h => Covered p I h c ε y := by
  have h1 : ∀ᵐ w ∂L (refWord p I), ∀ y' : ℚ, |(y':ℝ) - c| < ε → (edgeWord p I false c ε y').ready →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → InHalf c ε y' (lineIn p I false c ε y' (I.edgeField p h c ε)) := by
    simp only [ae_all_iff]
    exact fun y' e1 e2 => edge_transfer_ref S.good S.marked S.sep S.tip S.lvl S.ker hO.pos hO.small hO.lt
      (P := fun k => InHalf c ε y' (lineIn p I false c ε y' k)) (ae_lineIn S.good e1 e2)
  filter_upwards [h1, edge_transfer_ref S.good S.marked S.sep S.tip S.lvl S.ker hO.pos hO.small hO.lt
    (P := fun k => CoverAt c ε (fun y' => (edgeWord p I false c ε y').ready) (fun y' => lineIn p I false c ε y' k) (lineIn p I false c ε y k))
    (cover_half N79_1Cov.coverHalf markHalf S.good hO.near hO.ready)] with w w1 w2 h hh τ hτ y₀ hy₀
  have h3 := w1 y hO.near hO.ready h hh
  have h2 := fun y' e1 e2 => w1 y' e1 e2 h hh
  rw [edgeLine_rot h3] at hy₀ ⊢
  obtain ⟨g1, g2⟩ := cover_rot h3 h2 (w2 h hh) τ hτ y₀ hy₀
  refine ⟨g1, fun r hr => ?_⟩
  obtain ⟨y', k1, k2, k3, k⟩ := g2 r hr
  exact ⟨y', k1, k2, k3, by rw [edgeLine_rot (h2 y' k2 k3)]; exact k⟩

/-- What one field must have. -/
structure Lines (p : PairParameters) (I : AnnularCut) (x : ℝ) (h : Fld I.window) : Prop where
  edged : ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → Edged p I false c ε y (I.edgeField p h c ε)
  cover : ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → Covered p I h c ε y
  change : ∀ c ε c' ε' y : ℚ, OkT p I (mid I x) c ε y → 0 < ε' → |(c':ℝ) - c| + ε' ≤ ε → |(y:ℝ) - c'| < ε' → OkT p I (mid I x) c' ε' y ∧
    I.edgeLine p false c' ε' y h = (I.edgeLine p false c ε y h).through (capOut c' ε')
  pair : ∀ (c ε y c' ε' y' : ℚ) (m : ℤ), OkT p I (mid I x) c ε y → OkT p I (mid I x) c' ε' y' → |(c':ℝ) - (c + fullTurn * m)| + ε' ≤ ε →
    ∀ a ∈ Ico (0:ℝ) 1, (m < 0 → (y:ℝ) ≤ y' - fullTurn * m → ∃ γ γ', EFits (I.edgeLine p false c ε y h) y 0 a γ ∧
        EFits (I.edgeLine p false c' ε' y' h) (y' - fullTurn * m) (fullTurn * m) a γ' ∧ range γ ⊆ closedRightSide γ') ∧
      (0 < m → (y':ℝ) - fullTurn * m ≤ y → ∃ γ γ', EFits (I.edgeLine p false c ε y h) y 0 a γ ∧
        EFits (I.edgeLine p false c' ε' y' h) (y' - fullTurn * m) (fullTurn * m) a γ' ∧ range γ ⊆ closedLeftSide γ')

theorem refs_shrink (S : Sit p I x L) {c ε c' ε' y : ℚ} (hO : OkT p I (mid I x) c ε y) (h0 : 0 < ε') (h : |(c':ℝ) - c| + ε' ≤ ε) (hy : |(y:ℝ) - c'| < ε') :
    OkT p I (mid I x) c' ε' y ∧ Refs p I x L fun h => I.edgeLine p false c' ε' y h = (I.edgeLine p false c ε y h).through (capOut c' ε') := by
  have h0r : (0:ℝ) < ε' := by exact_mod_cast h0
  have hle : (ε':ℝ) ≤ ε := by linarith [abs_nonneg ((c':ℝ) - c)]
  have hW : (edgeWord p I false c' ε' y).ready := (ready_change S.good h0r h hy).1 hO.ready
  refine ⟨⟨h0, by linarith [hO.small], by linarith [hO.lt], hy, hW⟩, ?_⟩
  have h1 := (refs_change S (y := (y:ℝ)) hO.pos hO.small hO.lt 0 h0 (by simpa using h) hy hW).2
  simp only [Int.cast_zero, mul_zero, add_zero] at h1
  filter_upwards [h1] with w hw h hh using (hw h hh).2.2

theorem refs_two (S : Sit p I x L) {c ε y c' ε' y' : ℚ} (m : ℤ) (hO : OkT p I (mid I x) c ε y) (hO' : OkT p I (mid I x) c' ε' y')
    (hn : |(c':ℝ) - (c + fullTurn * m)| + ε' ≤ ε) : Refs p I x L fun h =>
    ∀ a ∈ Ico (0:ℝ) 1, (m < 0 → (y:ℝ) ≤ y' - fullTurn * m → ∃ γ γ', EFits (I.edgeLine p false c ε y h) y 0 a γ ∧
        EFits (I.edgeLine p false c' ε' y' h) (y' - fullTurn * m) (fullTurn * m) a γ' ∧ range γ ⊆ closedRightSide γ') ∧
      (0 < m → (y':ℝ) - fullTurn * m ≤ y → ∃ γ γ', EFits (I.edgeLine p false c ε y h) y 0 a γ ∧
        EFits (I.edgeLine p false c' ε' y' h) (y' - fullTurn * m) (fullTurn * m) a γ' ∧ range γ ⊆ closedLeftSide γ') := by
  obtain ⟨hW, h1⟩ := refs_change S (y := (y':ℝ)) hO.pos hO.small hO.lt m hO'.pos hn hO'.near hO'.ready
  have hy' : |(y':ℝ) - fullTurn * m - c| < ε := by
    have h2 := abs_sub_le (y':ℝ) c' (c + fullTurn * m)
    have h3 := hO'.near
    rw [show (y':ℝ) - fullTurn * m - c = y' - (c + fullTurn * m) by ring]; linarith
  have h2 := refs_pair S (y := (y:ℝ)) (y' := y' - fullTurn * m) hO.pos hO.small hO.lt m hO.near hy' hO.ready (by rwa [sub_add_cancel])
  simp only [sub_add_cancel] at h2
  filter_upwards [h1, h2] with w w1 w2 h hh a ha
  obtain ⟨-, g2, g3⟩ := w1 h hh
  rw [g3] at g2 ⊢
  obtain ⟨k1, k2⟩ := w2 h hh a ha
  constructor
  · intro hm hyy
    obtain ⟨γ, γ', f1, f2, f3⟩ := k1 hm hyy
    exact ⟨γ, γ', f1, f2.through g2 ha, f3⟩
  · intro hm hyy
    obtain ⟨γ, γ', f1, f2, f3⟩ := k2 hm hyy
    exact ⟨γ, γ', f1, f2.through g2 ha, f3⟩

theorem refs_lines (S : Sit p I x L) : Refs p I x L (Lines p I x) := by
  have e : ∀ᵐ w ∂L (refWord p I), ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → Covered p I h c ε y := by
    simp only [ae_all_iff]
    exact fun c ε y hO => refs_cover S hO
  have e2 : ∀ᵐ w ∂L (refWord p I), ∀ c ε c' ε' y : ℚ, OkT p I (mid I x) c ε y → 0 < ε' → |(c':ℝ) - c| + ε' ≤ ε → |(y:ℝ) - c'| < ε' → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
        I.edgeLine p false c' ε' y h = (I.edgeLine p false c ε y h).through (capOut c' ε') := by
    simp only [ae_all_iff]
    exact fun c ε c' ε' y hO h1 h2 h3 => (refs_shrink S hO h1 h2 h3).2
  have e3 : ∀ᵐ w ∂L (refWord p I), ∀ (c ε y c' ε' y' : ℚ) (m : ℤ), OkT p I (mid I x) c ε y → OkT p I (mid I x) c' ε' y' →
      |(c':ℝ) - (c + fullTurn * m)| + ε' ≤ ε → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
      ∀ a ∈ Ico (0:ℝ) 1, (m < 0 → (y:ℝ) ≤ y' - fullTurn * m → ∃ γ γ', EFits (I.edgeLine p false c ε y h) y 0 a γ ∧
        EFits (I.edgeLine p false c' ε' y' h) (y' - fullTurn * m) (fullTurn * m) a γ' ∧ range γ ⊆ closedRightSide γ') ∧
      (0 < m → (y':ℝ) - fullTurn * m ≤ y → ∃ γ γ', EFits (I.edgeLine p false c ε y h) y 0 a γ ∧
        EFits (I.edgeLine p false c' ε' y' h) (y' - fullTurn * m) (fullTurn * m) a γ' ∧ range γ ⊆ closedLeftSide γ') := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    exact fun c ε y c' ε' y' m h1 h2 h3 => refs_two S m h1 h2 h3
  filter_upwards [edged_all S.good S.marked S.sep S.tip S.lvl S.ker, e, e2, e3] with w w1 w2 w3 w4 h hh
  exact ⟨fun c ε y hO => w1 h hh c ε y hO.pos hO.small hO.lt hO.near (.inr ⟨y, rfl⟩) hO.ready, fun c ε y hO => w2 c ε y hO h hh,
    fun c ε c' ε' y hO h1 h2 h3 => ⟨(refs_shrink S hO h1 h2 h3).1, w3 c ε c' ε' y hO h1 h2 h3 h hh⟩, fun c ε y c' ε' y' m h1 h2 h3 => w4 c ε y c' ε' y' m h1 h2 h3 h hh⟩

variable {h : Fld I.window}

/-- **A window as small as we like** at a contact of a line of the edge. -/
theorem small_win (hh : Lines p I x h) {c ε y : ℚ} (hO : OkT p I (mid I x) c ε y) {τ y₀ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hy : (I.edgeLine p false c ε y h).run τ = pt (y₀ * Complex.I)) {r : ℝ} (hr : 0 < r) :
    |y₀ - c| < ε ∧ ∃ c' ε' y' : ℚ, OkT p I (mid I x) c' ε' y' ∧ |y₀ - c'| < ε' ∧ (ε':ℝ) + |(c':ℝ) - y₀| < r ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
      ((I.edgeLine p false c ε y h).part a b).subarc (I.edgeLine p false c' ε' y' h) := by
  obtain ⟨hy0, hsm⟩ := hh.cover c ε y hO τ hτ y₀ hy
  refine ⟨hy0, ?_⟩
  obtain ⟨c', ε', e0, -, e2, e3, e4⟩ := small_disc hy0 hr
  obtain ⟨y', f1, f2, f3, a, b, f4, f5, f6, f7, f8⟩ := hsm (ε' / 4) (by linarith)
  have e6 : |(y':ℝ) - c'| + ε' / 4 ≤ ε' := by
    have := abs_sub_le (y':ℝ) y₀ c'
    linarith
  obtain ⟨g1, g4⟩ := hh.change c ε c' ε' y' ⟨hO.pos, hO.small, hO.lt, f2, f3⟩ (by exact_mod_cast e0) e2 (by linarith)
  refine ⟨c', ε', y', g1, by linarith, e4, a, b, f4, f5, f6, f7, N63_1Fin.subarc_trans f8 ?_⟩
  rw [g4]; exact through_subarc _ (capOut_sub e6)

/-- **The data at a contact of a line of the edge** are between the critical heights. -/
theorem line_data (hp : p.good) (hh : Lines p I x h) {c ε y : ℚ} (hO : OkT p I (mid I x) c ε y) {τ y₀ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hy : (I.edgeLine p false c ε y h).run τ = pt (y₀ * Complex.I)) (hj : y₀ ∉ jumps I) : |I.leftHeight p y₀ + π * chi p.q / 2| < lam p.q := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (height_const p I hj)
  obtain ⟨-, c', ε', y', h1, h2, h3, -⟩ := small_win hh hO hτ hy (r := δ / 2) (by linarith)
  exact N79_1FedWgt.data_of_ready hp (d := δ) (fun z hz => hd (by rw [Real.dist_eq]; exact hz)) (by exact_mod_cast h1.pos) h1.near h2
    (by linarith [abs_nonneg ((c':ℝ) - y₀)]) h1.ready

/-- **Two contacts over one point of the annulus** are on the same side of the start. -/
theorem one_side (hp : p.good) {Y : ℝ} (k : ℤ) (h1 : |I.leftHeight p Y + π * chi p.q / 2| < lam p.q)
    (h2 : |I.leftHeight p (Y + fullTurn * k) + π * chi p.q / 2| < lam p.q) (hY : Y < I.driver) (hY' : I.driver < Y + fullTurn * k) : False := by
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hft : (0:ℝ) < fullTurn := Real.two_pi_pos
  rw [leftHeight_turn] at h2
  set n := ⌊(Y - I.driver) / fullTurn⌋ with hn
  have n1 : n < 0 := Int.floor_lt.2 (by push_cast; exact div_neg_of_neg_of_pos (by linarith) hft)
  have n2 : 0 ≤ n + k := by
    rw [hn, ← Int.floor_add_intCast]
    refine Int.floor_nonneg.2 ?_
    rw [show (Y - I.driver) / fullTurn + k = (Y + fullTurn * k - I.driver) / fullTurn by field_simp; ring]
    exact div_nonneg (by linarith) hft.le
  have n1' : (n:ℝ) ≤ -1 := by have : n ≤ -1 := by omega
                              exact_mod_cast this
  have n2' : (0:ℝ) ≤ n + k := by exact_mod_cast n2
  rw [abs_lt] at h1 h2
  unfold AnnularCut.leftHeight at h1 h2
  simp only [← hn] at h1 h2
  split_ifs at h1 h2
  · nlinarith [h2.1]
  · nlinarith [h1.2]

end IGBlueprint.Lib.N79_1FedTsd
