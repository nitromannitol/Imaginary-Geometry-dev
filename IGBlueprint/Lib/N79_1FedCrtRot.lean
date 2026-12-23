import IGBlueprint.Lib.N79_1FedCrtFld
import IGBlueprint.Lib.N79_1FedTsdEnd
import IGBlueprint.Lib.N79_1FedFld
import IGBlueprint.Lib.N79_1FedTaiEnd
import IGBlueprint.Lib.N60_1FinRun

/-!
# `CopyRoot` of node 79.1: the roots, and the data at the contact

`exists_root`: at an earlier contact the path runs along a line of the half-plane field at the height `c`, from a rational root as near as one likes. `contact_data`: at the
repeated contact the data are between the critical heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1FedCrt

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedTsd
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (edgeWord jumps height_const)
open IGBlueprint.Lib.N79_1Pos (capOut time_in)
open IGBlueprint.Lib.N79_1Edge (rot halfD continuous_rot)
open IGBlueprint.Lib.N79_1Clo (trim edgeLine_rot)
open IGBlueprint.Lib.N79_1RulBas (edgeField_turn)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1RulCal (Hold)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {L : CircleWord → Measure DiskPair}

theorem subarc_through (C : Curve) (S : Set Sph) : (C.through S).subarc C :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, C.firstTime S, N37_3.firstTime_mem C S, rfl⟩

theorem map_two (C : Curve) {f f' : SphereMap} (hf : Continuous f) (hf' : Continuous f') : (C.map f).map f' = C.map (f' ∘ f) :=
  N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hf.continuousOn (mapsTo_univ _ _) hf'.continuousOn

/-- The change from the turned half disc `c ε` to a smaller one. -/
def Change (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (h : Fld I.window) : Prop := ∀ (c₂ ε₂ y₂ : ℚ) (m : ℤ), 0 < ε₂ → |(c₂:ℝ) - (c + fullTurn * m)| + ε₂ ≤ ε →
  |(y₂:ℝ) - c₂| < ε₂ → (edgeWord p I false c₂ ε₂ y₂).ready → (edgeWord p I false (c + fullTurn * m) ε y₂).ready ∧
    I.edgeLine p false c₂ ε₂ y₂ h = (I.edgeLine p false (c + fullTurn * m) ε y₂ h).through (capOut c₂ ε₂)

theorem refs_Change (S : Sit p I x L) (c ε : ℚ) : ∀ᵐ w ∂L (refWord p I), 0 < ε → 2 * (ε:ℝ) < min π I.modulus → (ε:ℝ) < mid I x → ∀ h : Fld I.window,
    restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → Change p I c ε h := by
  have key : ∀ᵐ w ∂L (refWord p I), ∀ (c₂ ε₂ y₂ : ℚ) (m : ℤ), 0 < ε → 2 * (ε:ℝ) < min π I.modulus → (ε:ℝ) < mid I x → 0 < ε₂ →
      |(c₂:ℝ) - (c + fullTurn * m)| + ε₂ ≤ ε → |(y₂:ℝ) - c₂| < ε₂ → (edgeWord p I false c₂ ε₂ y₂).ready → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
        I.edgeLine p false c₂ ε₂ y₂ h = (I.edgeLine p false (c + fullTurn * m) ε y₂ h).through (capOut c₂ ε₂) := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    intro c₂ ε₂ y₂ m h0 hε hx h1 h2 h3 h4
    filter_upwards [(refs_change S h0 hε hx m h1 h2 h3 h4).2] with w hw h hh using (hw h hh).2.2
  filter_upwards [key] with w hw h0 hε hx h hh c₂ ε₂ y₂ m h1 h2 h3 h4
  exact ⟨(refs_change S h0 hε hx m h1 h2 h3 h4).1, hw c₂ ε₂ y₂ m h0 hε hx h1 h2 h3 h4 h hh⟩

variable {h : Fld I.window}

theorem simple_of (hh : Lines p I x h) {c ε y : ℚ} (hO : OkT p I (mid I x) c ε y) : (I.edgeLine p false c ε y h).Simple := by
  obtain ⟨-, -, -, -, -, hin⟩ := hh.edged _ _ _ hO
  exact (edge_closed hin).1

/-- **A rational root at an earlier contact.** -/
theorem exists_root (hI : I.marked) (hh : Lines p I x h) {A : Curve} {R : ℝ} {W : ℂ} (gr : Graph R A W) (hA : A.Simple) {c ε : ℚ} (h0 : 0 < ε)
    (hε : 2 * (ε:ℝ) < min π I.modulus) {g : HField} (hg : Facts p I c ε g) (hs : restrictField (AnnularCut.halfDisc c ε) g = I.edgeField p h c ε)
    (hc : Change p I c ε h) {u q : ℝ} {j : ℤ} (hu : u ∈ Ioo (0:ℝ) 1) (hq : |q - c| < ε) (e : A.run u = pt (((q + fullTurn * j : ℝ) : ℂ) * Complex.I))
    (hE : EdgeAt p I h A u (mid I x)) {r : ℝ} (hr : 0 < r) :
    ∃ y : ℚ, |(y:ℝ) - q| < r ∧ Rdy p I c ε y j ∧ ∃ τ ∈ Ioo (0:ℝ) 1, Copies A (ln p I c ε y j g) j u τ := by
  obtain ⟨c', ε', y₁, a', b', e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hE
  obtain ⟨ha', hat', y', rfl⟩ : 0 < a' ∧ a' < u ∧ ∃ x : ℚ, y₁ = x := e5.resolve_left fun h => hu.1.ne' h.1
  have hO' : OkT p I (mid I x) c' ε' y' := ⟨e1, e2, e3, e4, e6⟩
  obtain ⟨τ', hτ', r1, hback⟩ := time_in hA (simple_of hh hO') ha'.le hat' e7 e8.le e9
  obtain ⟨-, c₂, ε₂, y₂, hO₂, -, g2, a₁, b₁, g3, g4, g5, g6, g7⟩ := small_win hh hO' hτ' (r1.trans e) (r := ε - |q - c|) (by linarith)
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
  set M := ln p I c ε (y₂ - fullTurn * j) j g with hM
  rw [hs, ← edgeField_turn hI hε (by exact_mod_cast h0) j h] at n2 n3
  have hsub : (I.edgeLine p false c₂ ε₂ y₂ h).subarc (M.map (trn (fullTurn * j))) := by
    rw [k2]
    refine N63_1Fin.subarc_trans (subarc_through _ _) ?_
    rw [edgeLine_rot n3, n2]
    have h1 := N60_1Fin.subarc_map (subarc_through (M.map (translate ((-(fullTurn * j) : ℝ) : ℂ))) (halfD (c + fullTurn * j) ε)ᶜ) (f := rot) continuous_rot.continuousOn
    rwa [map_two M (N30_2Trace.continuous_translate _) continuous_rot] at h1
  obtain ⟨σ, hσ, hC⟩ := copies_of gr hA n1 m1 m2 m3 m4 (N63_1Fin.subarc_trans m5 hsub)
  have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  have hlow : low A j u = ((-q : ℝ) : ℂ) := by
    refine (low_lift gr huI).1 ?_
    rw [e]; unfold N79_1FedPsd.lift fullTurn
    refine congrArg pt ?_
    push_cast; ring
  obtain ⟨y, z1, z2, a, b, z3, z4, z5, z6, S, z7⟩ := n4 σ hσ (-q) (by rw [hC.at_time, hlow]; rfl) r hr
  refine ⟨y, by rwa [← abs_neg, show -((y:ℝ) - q) = -(y:ℝ) - -q by ring], z2, ?_⟩
  exact hC.trans n1 (hg.simple y j z2) z3 z4 z5 z6 (N63_1Fin.subarc_trans z7 (subarc_through _ _))

/-- **The data at the repeated contact.** -/
theorem contact_data (hD : DiskFollowStep) : InRefs fun p I x h A => ∀ (c ε y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
    |I.leftHeight p (hgtA A t) + π * chi p.q / 2| < lam p.q := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [refs_lines ⟨hp, hI, hs, ht, hx, hL⟩, turnStep_of hD transportStep p I hp hI hs ht x hx L hL, N79_1FedMis.missStep p I hp hI hs ht x hx L hL,
    N79_1FedWgt.weightHold_of (tailStep_of hD) p I hp hI hs ht x hx L hL] with w w1 w2 w3 w4 A hA h hh c ε y a t τ hR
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
    have hAp : ∀ s ∈ Icc (0:ℝ) 1, A.run s = pt (value (A.run s)) := fun s hs => line_pt hA hs
    have hcv : ContinuousAt (hgtA A) t := Complex.continuous_im.continuousAt.comp ((value_cont hAp).continuousAt (Icc_mem_nhds ht0 hR.lt1))
    obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.1 (hcv.eventually (height_const p I hj))
    obtain ⟨a₁, b1, b2⟩ := exists_between (max_lt hR.lt (show t - δ₁ < t by linarith))
    have b3 := (le_max_left _ _).trans_lt b1
    have b4 := (le_max_right _ _).trans_lt b1
    obtain ⟨u, hu, hus⟩ := hst a₁ b2
    have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨(hR.pos.trans b3).trans_le hu.1, hu.2.trans hR.lt1⟩
    have hub : A.run u ∈ I.base := (line_mem hA ⟨hu1.1.le, hu1.2.le⟩).resolve_left hus
    have hhu : I.leftHeight p (hgtA A u) = I.leftHeight p (hgtA A t) := hb1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    obtain ⟨p', q', hp', hpq, hq', -, k, k1, k2, -, km, -, kr, -⟩ := N79_1Nest.piece_change hA.1 (simple_of H hR.ok) hR.pos.le hR.lt hR.lt1.le hR.sub
    have ma : a ∈ Icc a t := ⟨le_rfl, hR.lt.le⟩
    have mt : t ∈ Icc a t := ⟨hR.lt.le, le_rfl⟩
    have mu : u ∈ Icc a t := ⟨b3.le.trans hu.1, hu.2.le⟩
    have hk : k u ∈ Ioo (0:ℝ) 1 := ⟨hp'.trans_lt (k1 ▸ km ma mu (b3.trans_le hu.1)), (k2 ▸ km mu mt hu.2).trans_le hq'⟩
    rw [← hhu]
    refine line_data hp H hR.ok hk ((kr u mu).trans ?_) ((w3 A hA h hh).1 u hu1 hub)
    obtain ⟨z, hz, e⟩ := hub
    have hz : z.re = 0 := hz
    unfold hgtA
    rw [← e]
    exact congrArg pt (Complex.ext (by simp [hz, value, pt]) (by simp [value, pt]))

end IGBlueprint.Lib.N79_1FedCrt
