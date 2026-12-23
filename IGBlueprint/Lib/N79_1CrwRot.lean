import IGBlueprint.Lib.N79_1FedCrtRot
import IGBlueprint.Lib.N79_1CrwFld
import IGBlueprint.Lib.N79_1StyWin
import IGBlueprint.Lib.N79_1TrwMis
import IGBlueprint.Lib.N79_1FedSndFst

/-!
# Second line of node 79.1, `CopyRootAt`: the roots, and the data at the contact

The proofs of `N79_1FedCrtRot` for the line `s₀`. `refs_ChangeS`: the change of the half disc, also at the turns. `exists_root`: at an earlier contact the path runs along a line of
the half-plane field at the height `c`, from a rational root as near as one likes. `line_dataS`, `contact_dataS`: at a contact the data are between the critical heights of the line
`s₀`. `one_sideS`: two contacts over one point of the annulus are on the same side of the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Crw

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Trw IGBlueprint.Lib.N79_1Sty
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec jumps height_const)
open IGBlueprint.Lib.N79_1Pos (capOut time_in)
open IGBlueprint.Lib.N79_1Edge (rot halfD continuous_rot)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn ready_change steps_same halfD_sub halfDisc_le two_readers neg_near edgeField_restrict edgeLine_rot
  rot_through half_ne trim)
open IGBlueprint.Lib.N79_1RulBas (turnDisc shift_law steps_shifted restrict_turn edgeField_turn leftHeight_turn)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1FedCrt (trn trn_cont trn_inj Copies copies_of low_lift subarc_through map_two)

attribute [-instance] curveTopology

variable {s₀ : Bool} {p : PairParameters} {I : AnnularCut} {x : ℝ} {L : CircleWord → Measure DiskPair}

/-- `N79_1FedTsd.refs_change` for the line `s₀`: from the turn of a rational height to a rational height. -/
theorem refs_changeS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hlv : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) {c ε c' ε' : ℚ} {y : ℝ} (h0 : 0 < ε) (hε : 2 * (ε:ℝ) < min π I.modulus) (hx : (ε:ℝ) < mid I x) (m : ℤ)
    (h0' : 0 < ε') (h : |(c':ℝ) - (c + fullTurn * m)| + ε' ≤ ε) (hy : |y - c'| < ε') (hW' : (edgeWord p I s₀ c' ε' y).ready) :
    (edgeWord p I s₀ (c + fullTurn * m) ε y).ready ∧ ∀ᵐ w ∂L (refWordAt p I s₀), ∀ g : Fld I.window, restrictField (collar I (mid I x)) g = toCollar p I (mid I x) w.2 →
      I.edgeLine p s₀ c' ε' y g = (I.edgeLine p s₀ (c + fullTurn * m) ε y g).through (capOut c' ε') := by
  have h0r : (0:ℝ) < ε := by exact_mod_cast h0
  have h0r' : (0:ℝ) < ε' := by exact_mod_cast h0'
  have hW := (ready_change hp h0r' h hy).2 hW'
  have hy2 : |y - (c + fullTurn * m)| < ε := by have := abs_sub_le y c' (c + fullTurn * m); linarith
  have hle : (ε':ℝ) ≤ ε := by linarith [abs_nonneg ((c':ℝ) - (c + fullTurn * m))]
  have hb := (edgeSteps_spec p I (c + fullTurn * m) ε).1
  have hb' := (edgeSteps_spec p I c' ε').1
  obtain ⟨F, -, hF, hF'⟩ := two_readers hp.1 hb hb' (-y) (pathAngle p s₀) c' ε' hW hW' (neg_near hy)
    fun x hx h1 h2 => steps_same h0r' h hx h1 h2
  have a1 := edge_transferS hp hI hs ht hlv hL s₀ h0' (by linarith) (by linarith)
    (P := fun k => lineIn p I s₀ c' ε' y k = F k ∧ InHalf c' ε' y (lineIn p I s₀ c' ε' y k)) (by
      filter_upwards [(lineIn_spec hp hy hW').2, hF', ae_lineIn hp hy hW'] with g g1 g2 g3
      exact ⟨by rw [g1]; exact g2.symm, g3⟩)
  have b2 : ∀ᵐ g ∂(I.edgeSteps p (c + fullTurn * m) ε).law, (fun k : Fld (halfDisc (c + fullTurn * m) ε) =>
      F (restrictField (halfDisc c' ε') k) = (lineIn p I s₀ (c + fullTurn * m) ε y k).through (halfD c' ε')ᶜ ∧
      InHalf (c + fullTurn * m) ε y (lineIn p I s₀ (c + fullTurn * m) ε y k)) (restrictField (halfDisc (c + fullTurn * m) ε) g) := by
    filter_upwards [(lineIn_spec hp hy2 hW).2, hF, ae_lineIn hp hy2 hW] with g g1 g2 g3
    refine ⟨?_, g3⟩
    rw [g1, N77_3Fin.Sup.through_through (compl_subset_compl.2 (halfD_sub h)),
      N43_1Fin.restrict_restrict (N79_1Clo.disc_sub h) (halfDisc_le _ _)]
    exact g2
  have hl := shift_law (edgeSteps_spec p I c ε).1 (edgeSteps_spec p I (c + fullTurn * m) ε).1 (steps_shifted p I c ε m)
  rw [← hl.2] at b2
  have b3 := ae_of_ae_map hl.1 b2
  simp only [restrict_turn] at b3
  have a2 := edge_transferS hp hI hs ht hlv hL s₀ h0 hε hx (P := fun k => F (restrictField (halfDisc c' ε') (turnDisc c ε (fullTurn * m) (-(m * p.r)) k)) =
      (lineIn p I s₀ (c + fullTurn * m) ε y (turnDisc c ε (fullTurn * m) (-(m * p.r)) k)).through (halfD c' ε')ᶜ ∧
      InHalf (c + fullTurn * m) ε y (lineIn p I s₀ (c + fullTurn * m) ε y (turnDisc c ε (fullTurn * m) (-(m * p.r)) k))) b3
  refine ⟨hW, ?_⟩
  filter_upwards [a1, a2] with w w1 w2 g hg
  obtain ⟨b1, b2⟩ := w1 g hg
  obtain ⟨b3, b4⟩ := w2 g hg
  rw [← edgeField_turn hI hε h0r m g] at b3 b4
  rw [edgeLine_rot b2, edgeLine_rot b4, rot_through b4.half (fun x hx => half_ne (b4.near hx)), ← b3, b1, edgeField_restrict hI hε h0r h g]

/-- The change from the turned half disc `c ε` to a smaller one. -/
def Change (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (h : Fld I.window) : Prop := ∀ (c₂ ε₂ y₂ : ℚ) (m : ℤ), 0 < ε₂ →
  |(c₂:ℝ) - (c + fullTurn * m)| + ε₂ ≤ ε → |(y₂:ℝ) - c₂| < ε₂ → (edgeWord p I s₀ c₂ ε₂ y₂).ready → (edgeWord p I s₀ (c + fullTurn * m) ε y₂).ready ∧
    I.edgeLine p s₀ c₂ ε₂ y₂ h = (I.edgeLine p s₀ (c + fullTurn * m) ε y₂ h).through (capOut c₂ ε₂)

theorem refs_ChangeS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hlv : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (c ε : ℚ) : ∀ᵐ w ∂L (refWordAt p I s₀), 0 < ε → 2 * (ε:ℝ) < min π I.modulus → (ε:ℝ) < mid I x →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → Change s₀ p I c ε h := by
  have key : ∀ᵐ w ∂L (refWordAt p I s₀), ∀ (c₂ ε₂ y₂ : ℚ) (m : ℤ), 0 < ε → 2 * (ε:ℝ) < min π I.modulus → (ε:ℝ) < mid I x → 0 < ε₂ →
      |(c₂:ℝ) - (c + fullTurn * m)| + ε₂ ≤ ε → |(y₂:ℝ) - c₂| < ε₂ → (edgeWord p I s₀ c₂ ε₂ y₂).ready → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
        I.edgeLine p s₀ c₂ ε₂ y₂ h = (I.edgeLine p s₀ (c + fullTurn * m) ε y₂ h).through (capOut c₂ ε₂) := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    intro c₂ ε₂ y₂ m h0 hε hx h1 h2 h3 h4
    exact (refs_changeS hp hI hs ht hlv hL h0 hε hx m h1 h2 h3 h4).2
  filter_upwards [key] with w hw h0 hε hx h hh c₂ ε₂ y₂ m h1 h2 h3 h4
  exact ⟨(refs_changeS hp hI hs ht hlv hL h0 hε hx m h1 h2 h3 h4).1, hw c₂ ε₂ y₂ m h0 hε hx h1 h2 h3 h4 h hh⟩

variable {h : Fld I.window}

/-- What is used of the lines of the edge of one field. -/
structure Good (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (x : ℝ) (h : Fld I.window) : Prop where
  lines : LinesAt s₀ p I x h
  simple : ∀ c ε y : ℚ, OkAt s₀ p I (mid I x) c ε y → (I.edgeLine p s₀ c ε y h).Simple

theorem refs_Good (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : ∀ᵐ w ∂L (refWordAt p I s₀), ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → Good s₀ p I x h := by
  filter_upwards [ae_linesAt (s₀ := s₀) hp hI hs ht hx hL, edge_missS hp hI hs ht hx hL s₀] with w w1 w2 h hh
  exact ⟨w1 h hh, fun c ε y hO => (w2 c ε y hO h hh).1⟩

/-- **A rational root at an earlier contact.** -/
theorem exists_root (hI : I.marked) (hh : Good s₀ p I x h) {A : Curve} {R : ℝ} {W : ℂ} (gr : Graph R A W) (hA : A.Simple) {c ε : ℚ} (h0 : 0 < ε)
    (hε : 2 * (ε:ℝ) < min π I.modulus) {g : HField} (hg : Facts s₀ p I c ε g) (hs : bare s₀ p c ε g = I.edgeField p h c ε)
    (hc : Change s₀ p I c ε h) {u q : ℝ} {j : ℤ} (hu : u ∈ Ioo (0:ℝ) 1) (hq : |q - c| < ε) (e : A.run u = pt (((q + fullTurn * j : ℝ) : ℂ) * Complex.I))
    (hE : EdgeAtS s₀ p I h A u (mid I x)) {r : ℝ} (hr : 0 < r) :
    ∃ y : ℚ, |(y:ℝ) - q| < r ∧ Rdy s₀ p I c ε y j ∧ ∃ τ ∈ Ioo (0:ℝ) 1, Copies A (ln s₀ p I c ε y j g) j u τ := by
  obtain ⟨c', ε', y₁, a', b', e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hE
  obtain ⟨ha', hat', y', rfl⟩ : 0 < a' ∧ a' < u ∧ ∃ x : ℚ, y₁ = x := e5.resolve_left fun h => hu.1.ne' h.1
  have hO' : OkAt s₀ p I (mid I x) c' ε' y' := ⟨e1, e2, e3, e4, e6⟩
  obtain ⟨τ', hτ', r1, hback⟩ := time_in hA (hh.simple _ _ _ hO') ha'.le hat' e7 e8.le e9
  obtain ⟨-, c₂, ε₂, y₂, hO₂, -, g2, a₁, b₁, g3, g4, g5, g6, g7⟩ := small_winS hh.lines hO' hτ' (r1.trans e) (r := ε - |q - c|) (by linarith)
  obtain ⟨a₂, b₂, l1, l2, l3, l4, l5⟩ := hback a₁ b₁ g3 g4 g5 g6
  obtain ⟨a₃, b₃, m1, m2, m3, m4, m5⟩ := trim hu l2 l3 (N63_1Fin.subarc_trans l5 g7)
  have hnest : |(c₂:ℝ) - (c + fullTurn * j)| + ε₂ ≤ ε := by
    have h1 := abs_sub_le (c₂:ℝ) (q + fullTurn * j) (c + fullTurn * j)
    rw [add_sub_add_right_eq_sub] at h1
    linarith
  obtain ⟨k1, k2⟩ := hc c₂ ε₂ y₂ j hO₂.pos hnest hO₂.near hO₂.ready
  have hy₂ : |(y₂:ℝ) - fullTurn * j - c| < ε := by
    have h1 := abs_sub_le (y₂:ℝ) c₂ (c + fullTurn * j)
    have h2 := hO₂.near
    rw [show (y₂:ℝ) - fullTurn * j - c = y₂ - (c + fullTurn * j) by ring]
    linarith
  obtain ⟨n1, n2, n3, n4⟩ := hg.turned y₂ j hy₂ k1
  set M := ln s₀ p I c ε (y₂ - fullTurn * j) j g with hM
  rw [hs, ← edgeField_turn hI hε (by exact_mod_cast h0) j h] at n2 n3
  have hsub : (I.edgeLine p s₀ c₂ ε₂ y₂ h).subarc (M.map (trn (fullTurn * j))) := by
    rw [k2]
    refine N63_1Fin.subarc_trans (subarc_through _ _) ?_
    rw [edgeLine_rot n3, n2]
    have h1 := N60_1Fin.subarc_map (subarc_through (M.map (translate ((-(fullTurn * j) : ℝ) : ℂ))) (halfD (c + fullTurn * j) ε)ᶜ) (f := rot) continuous_rot.continuousOn
    rwa [map_two M (N30_2Trace.continuous_translate _) continuous_rot] at h1
  obtain ⟨σ, hσ, hC⟩ := copies_of gr hA n1 m1 m2 m3 m4 (N63_1Fin.subarc_trans m5 hsub)
  have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  have hlow : N79_1FedCrt.low A j u = ((-q : ℝ) : ℂ) := by
    refine (low_lift gr huI).1 ?_
    rw [e]; unfold N79_1FedPsd.lift fullTurn
    refine congrArg pt ?_
    push_cast; ring
  obtain ⟨y, z1, z2, a, b, z3, z4, z5, z6, S, z7⟩ := n4 σ hσ (-q) (by rw [hC.at_time, hlow]; rfl) r hr
  refine ⟨y, by rwa [← abs_neg, show -((y:ℝ) - q) = -(y:ℝ) - -q by ring], z2, ?_⟩
  exact hC.trans n1 (hg.simple y j z2) z3 z4 z5 z6 (N63_1Fin.subarc_trans z7 (subarc_through _ _))

/-- **A line starts only where the data are between the critical heights.** -/
theorem data_of_readyS (hp : p.good) {c ε y s : ℝ} {d : ℝ} (hd : ∀ z, |z - s| < d → I.leftHeight p z = I.leftHeight p s)
    (hε : 0 < ε) (h1 : |y - c| < ε) (h2 : |s - c| < ε) (h3 : 2 * ε < d) (hW : ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s₀)).ready) :
    Between s₀ p I s := by
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  have hy := abs_lt.1 h1
  have hs' := abs_lt.1 h2
  have hN : ∀ᶠ z in 𝓝 (-y), z ∉ (I.edgeSteps p c ε).changes → (I.edgeSteps p c ε).value z = I.leftHeight p s + π * chi p.q / 2 := by
    have hys : |y - s| < d := by rw [abs_lt]; constructor <;> linarith
    have h5 := abs_lt.1 hys
    filter_upwards [Ioo_mem_nhds (show -(c + 2 * ε) < -y by linarith) (show -y < -(c - 2 * ε) by linarith),
      Ioo_mem_nhds (show -(s + d) < -y by linarith) (show -y < -(s - d) by linarith)] with z g1 g2 g3
    rw [hval z g3, min_eq_right (by linarith [g1.1]), max_eq_right (by linarith [g1.2]),
      hd (-z) (by rw [abs_lt]; constructor <;> linarith [g2.1, g2.2])]
  have eL : N5_2Fin.limL (I.edgeSteps p c ε).value (-y) = I.leftHeight p s + π * chi p.q / 2 := by
    obtain ⟨z, ⟨g1, g2⟩, g3⟩ := ((N5_2Fin.eventually_limL hv (-y)).and (hN.filter_mono nhdsWithin_le_nhds)).exists
    rw [← g2, g3 g1]
  have eR : N5_2Fin.limR (I.edgeSteps p c ε).value (-y) = I.leftHeight p s + π * chi p.q / 2 := by
    obtain ⟨z, ⟨g1, g2⟩, g3⟩ := ((N5_2Fin.eventually_limR hv (-y)).and (hN.filter_mono nhdsWithin_le_nhds)).exists
    rw [← g2, g3 g1]
  have h6 := (N79_1Clo.ready_iff_lims hp.1.1 hv (-y) (pathAngle p s₀)).1 hW
  rw [eL, eR] at h6
  exact abs_lt.2 ⟨h6.2, h6.1⟩

/-- **The data at a contact of a line of the edge** are between the critical heights. -/
theorem line_dataS (hp : p.good) (hh : LinesAt s₀ p I x h) {c ε y : ℚ} (hO : OkAt s₀ p I (mid I x) c ε y) {τ y₀ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hy : (I.edgeLine p s₀ c ε y h).run τ = pt (y₀ * Complex.I)) (hj : y₀ ∉ jumps I) : Between s₀ p I y₀ := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (height_const p I hj)
  obtain ⟨-, c', ε', y', h1, h2, h3, -⟩ := small_winS hh hO hτ hy (r := δ / 2) (by linarith)
  exact data_of_readyS hp (d := δ) (fun z hz => hd (by rw [Real.dist_eq]; exact hz)) (by exact_mod_cast h1.pos) h1.near h2
    (by linarith [abs_nonneg ((c':ℝ) - y₀)]) h1.ready

/-- **Two contacts of the second line over one point of the annulus** are on the same side of the start `I.force`. -/
theorem one_side_true (hp : p.good) (hs : I.separated) {Y : ℝ} (k : ℤ) (h1 : Between true p I Y) (h2 : Between true p I (Y + fullTurn * k)) (hY : Y < I.force)
    (hY' : I.force < Y + fullTurn * k) : False := by
  unfold Between at h1 h2
  rw [angle_true hp, abs_lt] at h1 h2
  have hd := hp.2.1
  have hr := hp.2.2
  have hft : (0:ℝ) < fullTurn := Real.two_pi_pos
  have hs' : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  rw [leftHeight_turn] at h2
  set n := ⌊(Y - I.driver) / fullTurn⌋ with hn
  have e1 : (n:ℝ) * fullTurn ≤ Y - I.driver := (le_div_iff₀ hft).1 (Int.floor_le _)
  have e2 : Y - I.driver < (n + 1) * fullTurn := (div_lt_iff₀ hft).1 (Int.lt_floor_add_one _)
  have n1 : n ≤ 0 := by
    have : n < 1 := Int.floor_lt.2 (by push_cast; rw [div_lt_one hft]; linarith [hs'.2])
    omega
  have n1r : (n:ℝ) ≤ 0 := by exact_mod_cast n1
  unfold AnnularCut.leftHeight at h1 h2
  simp only [← hn] at h1 h2
  split_ifs at h1 h2 with hc
  · -- the first arc: the turn is at least one arc above the force
    have hk : 1 ≤ n + k := by
      by_contra hcon
      have h3 : (n:ℝ) + k ≤ 0 := by exact_mod_cast (by omega : n + k ≤ 0)
      nlinarith
    have hk' : (1:ℝ) ≤ n + k := by exact_mod_cast hk
    nlinarith [h2.1]
  · -- the second arc: the data are too high
    have hn0 : n ≤ -1 := by
      rcases n1.eq_or_lt with h0 | h0
      · rw [h0] at hc; simp at hc; linarith
      · omega
    have hn1 : (n:ℝ) ≤ -1 := by exact_mod_cast hn0
    nlinarith [h1.2]

/-- **Two contacts over one point of the annulus** are on the same side of the start. -/
theorem one_sideS (hp : p.good) (hs : I.separated) {Y : ℝ} (k : ℤ) (h1 : Between s₀ p I Y) (h2 : Between s₀ p I (Y + fullTurn * k)) (hY : Y < strt I s₀)
    (hY' : strt I s₀ < Y + fullTurn * k) : False := by
  cases s₀
  · exact N79_1FedTsd.one_side hp k (between_false.1 h1) (between_false.1 h2) hY hY'
  · exact one_side_true hp hs k h1 h2 hY hY'

/-- **The data at the repeated contact.** -/
theorem contact_dataS (g1 : TurnAt s₀) (g2 : MissAt s₀) (g3 : WeightAt s₀) : InRefsAt s₀ fun p I x h A => ∀ (c ε y : ℚ) (a t τ : ℝ), AtRepeatAt s₀ p I x h A c ε y a t τ →
    Between s₀ p I (hgtA A t) := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [refs_Good (s₀ := s₀) hp hI hs ht hx hL, g1 p I hp hI hs ht x hx L hL, g2 p I hp hI hs ht x hx L hL, g3 p I hp hI hs ht x hx L hL] with w w1 w2 w3 w4 A hA h hh c ε y a t τ hR
  have H := w1 h hh
  have ht0 : 0 < t := hR.pos.trans hR.lt
  have hj := (w3 A hA h hh).1 t ⟨ht0, hR.lt1⟩ hR.base
  have hc := N17_2Window.continuous_run A
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((isOpen_disc c ε).preimage hc) t hR.near
  by_cases hst : ∃ a₁ < t, ∀ u ∈ Ico a₁ t, A.run u ∈ I.strip
  · obtain ⟨a₁, h1, h2⟩ := hst
    obtain ⟨a₂, b1, b2⟩ := exists_between (max_lt hR.lt (max_lt h1 (show t - δ < t by linarith)))
    have b3 := (le_max_left _ _).trans_lt b1
    have b4 := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt b1)
    have b5 := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt b1)
    have b6 := hR.pos.trans b3
    exact w4 A hA h hh c ε hR.ok.pos hR.ok.small hR.ok.lt a₂ t b6 b2 hR.lt1 hR.base (fun u hu => h2 u ⟨b4.le.trans hu.1, hu.2⟩)
      (fun u hu => hball (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]))
      (fun u hu => w2 A hA h hh t ⟨ht0, hR.lt1⟩ hR.past u ⟨b6.trans_le hu.1, hu.2⟩ (h2 u ⟨b4.le.trans hu.1, hu.2⟩)) hj
  · push Not at hst
    have hAp : ∀ s ∈ Icc (0:ℝ) 1, A.run s = pt (value (A.run s)) := fun s hs => N79_1FedSnd.line_pt hA hs
    have hcv : ContinuousAt (hgtA A) t := Complex.continuous_im.continuousAt.comp ((value_cont hAp).continuousAt (Icc_mem_nhds ht0 hR.lt1))
    obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.1 (hcv.eventually (height_const p I hj))
    obtain ⟨a₁, b1, b2⟩ := exists_between (max_lt hR.lt (show t - δ₁ < t by linarith))
    have b3 := (le_max_left _ _).trans_lt b1
    have b4 := (le_max_right _ _).trans_lt b1
    obtain ⟨u, hu, hus⟩ := hst a₁ b2
    have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨(hR.pos.trans b3).trans_le hu.1, hu.2.trans hR.lt1⟩
    have hub : A.run u ∈ I.base := (N79_1FedSnd.line_mem hA ⟨hu1.1.le, hu1.2.le⟩).resolve_left hus
    have hhu : I.leftHeight p (hgtA A u) = I.leftHeight p (hgtA A t) := hb1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    obtain ⟨p', q', hp', hpq, hq', -, k, k1, k2, -, km, -, kr, -⟩ := N79_1Nest.piece_change hA.1 (H.simple _ _ _ hR.ok) hR.pos.le hR.lt hR.lt1.le hR.sub
    have ma : a ∈ Icc a t := ⟨le_rfl, hR.lt.le⟩
    have mt : t ∈ Icc a t := ⟨hR.lt.le, le_rfl⟩
    have mu : u ∈ Icc a t := ⟨b3.le.trans hu.1, hu.2.le⟩
    have hk : k u ∈ Ioo (0:ℝ) 1 := ⟨hp'.trans_lt (k1 ▸ km ma mu (b3.trans_le hu.1)), (k2 ▸ km mu mt hu.2).trans_le hq'⟩
    have hB : Between s₀ p I (hgtA A u) → Between s₀ p I (hgtA A t) := by unfold Between; rw [hhu]; exact id
    refine hB (line_dataS hp H.lines hR.ok hk ((kr u mu).trans ?_) ((w3 A hA h hh).1 u hu1 hub))
    obtain ⟨z, hz, e⟩ := hub
    have hz : z.re = 0 := hz
    unfold hgtA
    rw [← e]
    exact congrArg pt (Complex.ext (by simp [hz, value, pt]) (by simp [value, pt]))

end IGBlueprint.Lib.N79_1Crw
