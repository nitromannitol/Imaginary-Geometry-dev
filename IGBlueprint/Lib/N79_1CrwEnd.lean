import IGBlueprint.Lib.N79_1CrwFin
import IGBlueprint.Lib.N79_1CrwRot
import IGBlueprint.Lib.N79_1FedCrtEnd
import IGBlueprint.Lib.N79_1StySpl
import IGBlueprint.Lib.N79_1TrwFin

/-!
# Second line of node 79.1: `CopyRootAt`

`copyRootAt_of : TurnAt s₀ → MissAt s₀ → WeightAt s₀ → CopyRootAt s₀`, for either line; `copyRootAt_true : DiskRefAt true → CopyRootAt true`. The followed line in a disk is used
for the data at the repeated contact only. The order of the contacts is seen from the start `strt I s₀`, for the second line `I.force`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Crw

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRtd
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Trw IGBlueprint.Lib.N79_1Sty
open IGBlueprint.Lib.N79_1FedTsd (contact_order)
open IGBlueprint.Lib.N79_1FedCrt (low_zero lift_pt Meet)
open IGBlueprint.Lib.N79_1Cross (ext value_pt)
open IGBlueprint.Lib.N79_1PosSta (jumps edgeSteps_spec)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N24_2Fin (pd)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

variable {s₀ : Bool}

/-- The turns of the start are jumps. -/
theorem strt_jump {I : AnnularCut} (j : ℤ) : strt I s₀ + 2 * π * j ∈ jumps I := by
  cases s₀
  · exact ⟨j, .inl rfl⟩
  · exact ⟨j, .inr rfl⟩

/-- The data at an earlier contact. -/
theorem past_data {p : PairParameters} {I : AnnularCut} {x : ℝ} {h : Fld I.window} (hp : p.good) (H : Good s₀ p I x h) {A : Curve} (hA : A.Simple) {u z : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (e : A.run u = pt ((z : ℂ) * Complex.I)) (hj : z ∉ jumps I) (hE : EdgeAtS s₀ p I h A u (mid I x)) :
    Between s₀ p I z := by
  obtain ⟨c', ε', y₁, a', b', e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hE
  obtain ⟨ha', hat', y', rfl⟩ : 0 < a' ∧ a' < u ∧ ∃ x : ℚ, y₁ = x := e5.resolve_left fun h => hu.1.ne' h.1
  have hO' : OkAt s₀ p I (mid I x) c' ε' y' := ⟨e1, e2, e3, e4, e6⟩
  obtain ⟨τ', hτ', r1, -⟩ := N79_1Pos.time_in hA (H.simple _ _ _ hO') ha'.le hat' e7 e8.le e9
  exact line_dataS hp H.lines hO' hτ' (r1.trans e) hj

/-- **What is known at a repeated contact.** -/
theorem given_of {p : PairParameters} {I : AnnularCut} {x : ℝ} {r : Radial} {h : Fld I.window} {A : Curve} {c ε y : ℚ} {a t τ q : ℝ} {g : HField} (hp : p.good)
    (hI : I.marked) (hsep : I.separated) (hx : 0 < x) (hA : RefLineAt I x r s₀ A) (H : Good s₀ p I x h) (hg : Facts s₀ p I c ε g) (hs : bare s₀ p c ε g = I.edgeField p h c ε)
    (hc : Change s₀ p I c ε h) (hm : ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I) (hR : AtRepeatAt s₀ p I x h A c ε y a t τ)
    (hd : Between s₀ p I (hgtA A t)) (hv : value (A.run t) = q * Complex.I) :
    Given s₀ p I c ε g A x (strt I s₀) q t ∧ q ≠ strt I s₀ := by
  have gr := line_graphS hx hA
  have ht0 : 0 < t := hR.pos.trans hR.lt
  have it : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, hR.lt1.le⟩
  have hgt : hgtA A t = q := by unfold hgtA; rw [hv]; simp
  have hj : q ∉ jumps I := by rw [← hgt]; exact hm t ⟨ht0, hR.lt1⟩ hR.base
  rw [hgt] at hd
  have hq0 : ∀ {z : ℝ}, z ∉ jumps I → z ≠ strt I s₀ := fun hz e => hz (by have := strt_jump (I := I) (s₀ := s₀) 0; rw [e]; simpa using this)
  have hqc : |q - c| < ε := by
    obtain ⟨w, hw, e⟩ := hR.near
    have h1 : value (A.run t) = w := by rw [← e]; rfl
    rw [mem_ball_iff_norm, ← h1, hv, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw
    exact hw
  have ext_u : ∀ {u : ℝ}, u ∈ Icc (0:ℝ) 1 → ∀ {j : ℤ}, Meet A q j u → ext A u = ((q + fullTurn * j : ℝ) : ℂ) * Complex.I := fun hu j hm => by
    rw [Graph.ext_mid hu, show A.run _ = _ from hm, lift_pt, value_pt]
  have hpos : ∀ u ∈ Icc 0 t, u < t → ∀ j : ℤ, Meet A q j u → 0 < u := fun u hu hut j hm => by
    refine lt_of_le_of_ne hu.1 fun e => hj ?_
    have h1 := gr.ext_zero
    rw [e, ext_u ⟨hu.1, hut.le.trans hR.lt1.le⟩ hm] at h1
    have h2 := congrArg Complex.im h1
    simp at h2
    have h3 := strt_jump (I := I) (s₀ := s₀) (-j)
    unfold fullTurn at h2; push_cast at h3
    rwa [show strt I s₀ + 2 * π * -(j:ℝ) = q by linarith] at h3
  have hbase : ∀ {u : ℝ} {j : ℤ}, Meet A q j u → A.run u ∈ I.base := fun hm => by
    rw [show A.run _ = _ from hm, lift_pt]; exact ⟨_, by simp, rfl⟩
  have hjmp : ∀ {u : ℝ} {j : ℤ}, u ∈ Ioo 0 t → Meet A q j u → q + fullTurn * j ∉ jumps I := fun {u j} hu hm' => by
    have h1 := hm u ⟨hu.1, hu.2.trans hR.lt1⟩ (hbase hm')
    rwa [show hgtA A u = q + fullTurn * j by unfold hgtA; rw [show A.run _ = _ from hm', lift_pt, value_pt]; simp] at h1
  have extt : ext A t = (q : ℂ) * Complex.I := by rw [Graph.ext_mid it, hv]
  have hft : (0:ℝ) < fullTurn := Real.two_pi_pos
  have ord : ∀ u ∈ Ioo 0 t, ∀ j : ℤ, Meet A q j u → (strt I s₀ < q → q + fullTurn * j < q) ∧ (q < strt I s₀ → q < q + fullTurn * j) := fun u hu j hm' => by
    have hu1 := ext_u ⟨hu.1.le, (hu.2.trans hR.lt1).le⟩ hm'
    have h1 := contact_order gr hu.1 hu.2 (by rw [hu1]; simp) (by rw [extt]; simp)
    rw [hu1, extt] at h1
    simpa using h1
  have dat : ∀ u ∈ Ioo 0 t, ∀ j : ℤ, Meet A q j u → Between s₀ p I (q + fullTurn * j) := fun u hu j hm' =>
    past_data hp H hA.1 ⟨hu.1, hu.2.trans hR.lt1⟩ (by rw [show A.run _ = _ from hm', lift_pt]) (hjmp hu hm') (hR.past u ⟨hu.1.le, hu.2⟩ (hbase hm'))
  refine ⟨⟨gr, hA.1, hR.lt1, hg, fun u hu j hm' r hr => ?_, ?_, hpos, fun h1 u hu j hm' => ?_, fun h1 u hu j hm' => ?_⟩, hq0 hj⟩
  · exact exists_root hI H gr hA.1 hR.ok.pos hR.ok.small hg hs hc ⟨hu.1, hu.2.trans hR.lt1⟩ hqc (by rw [show A.run _ = _ from hm', lift_pt])
      (hR.past u ⟨hu.1.le, hu.2⟩ (hbase hm')) hr
  · have h1 := hR.rep
    unfold Fresh at h1
    push Not at h1
    obtain ⟨u, hu, j, e⟩ := h1
    have hm' : Meet A q j u := by
      show A.run u = _
      rw [e, hv, lift_pt]; unfold fullTurn
      refine congrArg pt ?_
      push_cast; ring
    exact ⟨j, u, ⟨hpos u ⟨hu.1, hu.2.le⟩ hu.2 j hm', hu.2⟩, hm'⟩
  · have h2 := (ord u hu j hm').1 h1
    refine ⟨by have : (j:ℝ) < 0 := by nlinarith
               exact_mod_cast this, ?_⟩
    rcases lt_or_gt_of_ne (hq0 (hjmp hu hm')) with h3 | h3
    · refine (one_sideS hp hsep (Y := q + fullTurn * j) (-j) (dat u hu j hm') ?_ h3 ?_).elim <;>
        rw [show q + fullTurn * (j:ℝ) + fullTurn * ((-j : ℤ) : ℝ) = q by push_cast; ring]
      · exact hd
      · exact h1
    · exact h3
  · have h2 := (ord u hu j hm').2 h1
    refine ⟨by have : (0:ℝ) < j := by nlinarith
               exact_mod_cast this, ?_⟩
    rcases lt_or_gt_of_ne (hq0 (hjmp hu hm')) with h3 | h3
    · exact h3
    · exact (one_sideS hp hsep j hd (dat u hu j hm') h1 h3).elim

/-- **`CopyRootAt`** from the absolute heights, the missed jumps and the data at a contact. -/
theorem copyRootAt_of (g1 : TurnAt s₀) (g2 : MissAt s₀) (g3 : WeightAt s₀) : CopyRootAt s₀ := by
  intro p I hp hI hs ht x hx L hL c ε P hP
  have hcs := cset_aeS (s₀ := s₀) hp hI hs ht hL
  have fst_ae : ∀ {Q : DiskPair → Prop}, (∀ᵐ w ∂L (refWordAt p I s₀), Q w) → ∀ᵐ ω ∂P, Q (pd ω.1) := fun {Q} h => by
    have h1 := ae_code hcs h
    rw [← hP.fst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  filter_upwards [hP.same, ae_of_ae_map measurable_snd.aemeasurable (hP.snd.ae_le (ae_facts s₀ hp c ε)), fst_ae (refs_Good (s₀ := s₀) hp hI hs ht hx hL),
    fst_ae (refs_ChangeS (s₀ := s₀) hp hI hs ht hx hL c ε), fst_ae (g2 p I hp hI hs ht x hx L hL), fst_ae (contact_dataS g1 g2 g3 p I hp hI hs ht x hx L hL)] with ω w1 w2 w3 w4 w5 w6
  intro A hA h hh y a t τ hR q hv δ hδ
  have e1 : bare s₀ p c ε ω.2 = I.edgeField p h c ε := by
    unfold bare
    rw [w1, edge_is_read hp hI hs ht (mid_mem hx) hR.ok.small hR.ok.lt hh]
    exact N79_1FedSnf.shift_neg _ _
  obtain ⟨G, hne⟩ := given_of hp hI hs hx.1 hA (w3 h hh) w2 e1 (w4 hR.ok.pos hR.ok.small hR.ok.lt h hh) (w5 A hA h hh).1 hR (w6 A hA h hh c ε y a t τ hR) hv
  have e0 : ∀ y' : ℚ, (stepsAt s₀ p I c ε).line p.q (-(y' : ℝ)) 0 ω.2 = ln s₀ p I c ε y' 0 ω.2 := fun y' => by unfold ln; rw [low_zero]
  have e2 : ∀ y' : ℚ, ((stepsAt s₀ p I c ε).word p.q (-(y' : ℝ)) 0).ready ↔ Rdy s₀ p I c ε y' 0 := fun y' => by unfold Rdy; rw [low_zero]
  simp only [e0, e2]
  rcases lt_or_gt_of_ne hne with h1 | h1
  · obtain ⟨y', k, k1, k2, k3, k4, k5, t', ht', k6, γ, b, σ, ν, m1, m2, m3, m4, m5, m6, m7⟩ := G.below h1 hδ
    exact ⟨y', k, k1, .inr ⟨h1, k2⟩, k4, k5, t', ht', k6, γ, b, σ, _, ν, m1, m2, m3, m4, .inr ⟨h1, k3, rfl⟩, m5, m6, m7⟩
  · obtain ⟨y', k, k1, k2, k3, k4, k5, t', ht', k6, γ, b, σ, ν, m1, m2, m3, m4, m5, m6, m7⟩ := G.above h1 hδ
    exact ⟨y', k, k1, .inl ⟨h1, k2⟩, k4, k5, t', ht', k6, γ, b, σ, _, ν, m1, m2, m3, m4, .inl ⟨h1, k3, rfl⟩, m5, m6, m7⟩

/-- **`CopyRootAt true`**, from the followed line in the disk for the word of the reference. -/
theorem copyRootAt_true (hD : DiskRefAt true) : CopyRootAt true :=
  copyRootAt_of (turnAt_ref true hD) missAt_proved (weightAt_ref hD)

end IGBlueprint.Lib.N79_1Crw
