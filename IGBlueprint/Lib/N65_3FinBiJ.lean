import IGBlueprint.Lib.N65_3FinBiI
import IGBlueprint.Lib.N65_3FinBiS
import IGBlueprint.Lib.N62_6FinQRf

/-!
# Node 65.3: `MatchStep`

`match_late` (deterministic): `d'` is a fusion in the chart of a cut of `d` at the time `t`, between the birth of the lap and the fusion. Then near the joint the opposite bank of `d` is
the image of the bank of `d'` of the same colour; at the joint this bank is at a real point, behind its own joint, on the side of the turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Stp Is Ph ph wp lc liftC wp_ne wc_wp wp_wc wp_inj half_free real_of wp_closure out_front later Str)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N63_7Fin (Fo ta)
open IGBlueprint.Lib.N65_4Fin (Facts Two Split pic_trk joined_bank bank_ne)
open IGBlueprint.Fusion (parentArm)

variable {d d' : Fusion} {t : ℝ≥0}

/-- The lifted chart and the whole turns. -/
theorem ph_turn {W : Angle} (hA : AllGen W) (t : ℝ≥0) (w : ℂ) (j : ℤ) : ph W t (w + 2 * π * j) = ph W t w + 2 * π * j := by
  unfold ph
  rw [show w + 2 * π * j + (W t : ℂ) = w + W t + 2 * π * j by ring, (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.2]
  ring

/-- **Near the joint the opposite bank is the image of the later bank**, in the cover. -/
theorem cover_match (h : Lvl d) {r' : Radial} {v' : ℂ} {Z' : BankPair} (S : Stp (Fusion.r d) t r' v' Z') (ht : t < Fusion.time d) {s : Side}
    (hs : (Fusion.side d).orient s = .left) : ∃ a b a' b' ζ x, Trk (Ph (Fusion.r d).W t) (Z' s) a b (joined d s) a' b' ζ ∧ x ∈ Ioo a b ∧
      (joined d s).run (ζ x) = rPlus d ∧ (Z' s).run x = wp (lc r' (Fusion.time d - t)) := by
  obtain ⟨p, hp, b, hb, χ, ψ, k, -, hsp, hb1⟩ := low_trk h.two s
  obtain rfl := hb1 hs
  have hG := h.two.base.good
  have hlo := h.two.next
  obtain ⟨-, -, hfin, hcl, -⟩ := joined_bank hlo.pos hlo.glue hlo.rooted s
  obtain ⟨m, -, eP, -, -⟩ := h.birth
  have hrp : (joined d s).run p = rPlus d := by rw [hsp, hs]; rfl
  obtain ⟨a, b, a', b', ζ, x, h1, h2, h3, h4⟩ := bank_match hG.run.whole hG.run.gen S h.is s ht h.first h.pre hp (hrp.trans eP) k hcl hfin (h.dense s)
  exact ⟨a, b, a', b', ζ, x, h1, h2, by rw [h3, hrp], h4⟩

theorem opc_sign (d : Fusion) : (opc d).sign = -(Fusion.side d).sign := by
  show (Fusion.side d).opp.sign = _
  cases Fusion.side d <;> simp [Side.sign, Side.opp]

/-- **`MatchStep`**, for two fusions with their facts. -/
theorem match_late (h : Lvl d) (h' : Lvl d') {m : ℝ≥0} (hmt : m ≤ t)
    (eT : radialCoverTip (Fusion.r d).W (Fusion.time d) = radialCoverTip (Fusion.r d).W m + (Fusion.side d).sign * (2 * π)) {c : OneCut} {O : Set ℂ}
    (hC : Cutting d t d' c O) {p q : ℝ} {χ κ ψ : ℝ → ℝ} (hS : Split d (opc d) p q χ κ ψ) : ∃ x y, Touch d d' c p x y ∧ Behind d' (opc d) x (opc d) := by
  have hA := h.two.base.good.run.gen
  have hB' := h'.two.base
  have hA' := hB'.good.run.gen
  have hs : (Fusion.side d).orient (opc d) = .left := by show (Fusion.side d).orient (Fusion.side d).opp = _; cases Fusion.side d <;> rfl
  obtain ⟨a, b, a', b', ζ, x₀, hζ, hx₀, hz, hx⟩ := cover_match h hC.stp hC.lt hs
  set s := opc d with hsd
  have hT : t + (Fusion.time d - t) = Fusion.time d := add_tsub_cancel_of_le hC.lt.le
  set τ₀ := Fusion.time d - t with hτ₀
  set w₀ := lc (Fusion.r d') τ₀ with hw₀
  have hL : ∀ u, lc (Fusion.r d) (t + u) = ph (Fusion.r d).W t (lc (Fusion.r d') u) := later hA hA' hC.stp.later
  have e0 : ph (Fusion.r d).W t w₀ = lc (Fusion.r d) (Fusion.time d) := by rw [hw₀, ← hL, hT]
  have hx₀1 : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨hζ.hu.1.trans_lt hx₀.1, hx₀.2.trans_le hζ.hv.2⟩
  have hx₀I := Ioo_subset_Icc_self hx₀1
  obtain ⟨hJ', -, -, hcl', -⟩ := joined_bank hB'.pos hB'.glue hB'.rooted s
  have hcw : wp w₀ ∈ closure half := by rw [← hx]; exact hcl' ⟨x₀, hx₀I, rfl⟩
  -- the point is real
  have hnh : wp w₀ ∉ half := fun hh => by
    refine half_free hA (T := t) hh ?_
    obtain ⟨j, hj⟩ := sign_int (Fusion.side d)
    refine ⟨m, hmt, j, ?_⟩
    rw [wc_wp, e0]
    show radialCoverTip (Fusion.r d).W (Fusion.time d) - _ = _
    rw [eT, hj]; ring
  have him : w₀.im = 0 := by have := real_of hcw hnh (wp_ne _); rwa [wc_wp] at this
  have hre : ((w₀.re : ℝ) : ℂ) = w₀ := Complex.ext (by simp) (by simpa using him.symm)
  have hfr : coverOut d'.u (wp w₀) ∈ frontier half := by rw [← hre]; exact out_front hB'.pos
  have hfn : coverOut d'.u (wp w₀) ∉ half := by rw [N17_2Far.isOpen_half.frontier_eq] at hfr; exact hfr.2
  have hin := interiorStep d' hB'.pos hB'.glue hB'.inner
  -- the time is before the fusion of `d'`
  have htau : τ₀ < Fusion.time d' := by
    by_contra hn
    obtain ⟨m', hm', eP', eT', -⟩ := h'.birth
    rcases (not_lt.1 hn).eq_or_lt with h1 | h1
    · refine hfn ?_
      have h2 := hin .left
      rw [show spotOf d' .left = rPlus d' from rfl, eP', h1] at h2
      exact h2
    · obtain ⟨j, hj⟩ := sign_int (Fusion.side d')
      have h2 : lc (Fusion.r d') (Fusion.time d') = lc (Fusion.r d') m' + 2 * π * j := by
        show radialCoverTip (Fusion.r d').W (Fusion.time d') - _ = radialCoverTip (Fusion.r d').W m' - _ + _
        rw [eT', hj]; ring
      have h3 : lc (Fusion.r d) (t + Fusion.time d') = lc (Fusion.r d) (t + m') + 2 * π * j := by rw [hL, hL, h2, ph_turn hA]
      have h4 : t + Fusion.time d' < Fusion.time d := by rw [← hT]; gcongr
      have h5 := h.pre _ h4 _ ((add_le_add_right hm'.le t).trans_lt h4) j h3
      rw [h5] at h3
      exact sign_ne (Fusion.side d') (by rw [hj]; linear_combination -h3)
  -- it is behind the joint of `d'`
  obtain ⟨p₁, hp₁, b₁, hb₁, χ₁, ψ₁, k₁, k₂, hsp', -⟩ := low_trk h'.two s
  have hold : p₁ < x₀ := by
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h1 | h1
    · refine hfn ?_
      rw [← hx, h1, hsp']; exact hin _
    · obtain ⟨y₀, hy₀, e1⟩ := k₁.surjO (r := x₀) ⟨hx₀1.1, h1⟩
      obtain ⟨τ, hτ, hh⟩ := h'.dense s y₀ b₁ hy₀.1.le hy₀.2 hb₁.2
      have hτI : τ ∈ Icc 0 b₁ := ⟨hy₀.1.le.trans hτ.1.le, hτ.2.le⟩
      have h2 : x₀ ≤ χ₁ τ := by rw [← e1]; exact (k₁.le_iff (Ioo_subset_Icc_self hy₀) hτI).2 hτ.1.le
      obtain ⟨u, hu, h3⟩ := visited hB'.good.run.whole hA' h'.is s hx₀I (k₁.mem hτI) h2 hx
      rw [k₁.run τ hτI] at h3
      refine half_free hA' (T := Fusion.time d') hh ⟨u, hu.trans htau.le, 0, ?_⟩
      unfold Ph at h3
      rw [ite_eq_right (N57_2Fin.half_ne hh)] at h3
      rw [wp_inj h3]; show _ = radialCoverTip _ _ - _ + _; simp [lc]
  obtain ⟨v, hv, e1⟩ := k₂.surjO (r := x₀) ⟨hold, hx₀1.2⟩
  have hrest : (rest d' ((Fusion.side d').orient s)).run v = wp w₀ := by
    have := k₂.run v (Ioo_subset_Icc_self hv)
    rw [e1, hx] at this; exact this.symm
  -- the lap number
  obtain ⟨hpole, c₁, -, -, hnat, -⟩ := N65_4Fin.old_walk hB' (Facts.sheets hB') h'.fronts ((Fusion.side d').orient s) hv
  rw [hrest] at hpole hnat
  obtain ⟨y, hy⟩ := N62_6Fin.front_pt hfr hpole
  have hlap : lapOf (wp w₀) = w₀.re / (2 * π) := by rw [← N65_2Fin.lapOf_wp, hre]
  have hpi := Real.two_pi_pos
  have hab : |w₀.re| < 2 * π ∧ w₀.re ≠ 0 := by
    have h1 := (hnat ⟨y, hy.symm⟩).2
    rw [hlap] at h1
    have h2 : w₀.re / (2 * π) ∈ Ioo (0 : ℝ) 1 ∨ w₀.re / (2 * π) ∈ Ioo (-1 : ℝ) 0 := by
      revert h1; cases c₁.direction (coverOut d'.u (wp w₀)) <;> intro h1 <;> simp only [Side.select] at h1 <;> first | exact Or.inl h1 | exact Or.inr h1
    have e2 : w₀.re = w₀.re / (2 * π) * (2 * π) := by field_simp
    rcases h2 with h2 | h2
    · have h3 : 0 < w₀.re := by rw [e2]; exact mul_pos h2.1 hpi
      have h4 : w₀.re < 2 * π := (div_lt_one hpi).1 h2.2
      exact ⟨by rw [abs_of_pos h3]; exact h4, h3.ne'⟩
    · have h3 : w₀.re < 0 := by rw [e2]; exact mul_neg_of_neg_of_pos h2.2 hpi
      have h4 : -1 * (2 * π) < w₀.re := (lt_div_iff₀ hpi).1 h2.1
      exact ⟨by rw [abs_of_neg h3]; linarith, h3.ne⟩
  obtain ⟨α, ξ, hα, hξ, h1, h2⟩ := h.free hC.lt
  have hsign := sign_real hA hmt hα hξ h1 h2 (σ := Fusion.side d) hab.1 hab.2 (by rw [hre, e0]; show radialCoverTip _ _ - _ = _; rw [eT])
  have hneg : s.sign * lapOf (wp w₀) < 0 := by
    have h3 : 0 < (Fusion.side d).sign * w₀.re / (2 * π) := div_pos hsign hpi
    have h4 : s.sign = -(Fusion.side d).sign := opc_sign d
    rw [hlap, h4]
    calc -(Fusion.side d).sign * (w₀.re / (2 * π)) = -((Fusion.side d).sign * w₀.re / (2 * π)) := by ring
      _ < 0 := neg_lt_zero.2 h3
  -- the clocks of the covers
  obtain ⟨p', q', χ', κ', ψ', hS'⟩ := h'.two.split s
  obtain ⟨φ, t₀, hφ, hφs, ht₀, hφp, hspt⟩ := id hS.mark
  obtain ⟨φ', t₀', hφ', hφs', ht₀', hφp', hspt'⟩ := id hS'.mark
  have hB := h.two.base
  have hJ := (joined_bank hB.pos hB.glue hB.rooted s).1
  have e2 : ζ x₀ = t₀ := hJ (hζ.mem (Ioo_subset_Icc_self hx₀)) (Ioo_subset_Icc_self ht₀) (hz.trans (by rw [hspt, hs]; rfl))
  have e3 : t₀' = p₁ := hJ' (Ioo_subset_Icc_self ht₀') (Ioo_subset_Icc_self hp₁) (hspt'.trans hsp'.symm)
  set a₁ := (a + x₀) / 2 with ha₁
  have h3 : a < a₁ := by rw [ha₁]; linarith [hx₀.1]
  have h4 : a₁ < x₀ := by rw [ha₁]; linarith [hx₀.1]
  have h5 : 0 < a₁ := hζ.hu.1.trans_lt h3
  have hζ₁ := hζ.sub (x := a₁) (y := b) ⟨h3.le, (h4.trans hx₀.2).le⟩ hζ.mR (h4.trans hx₀.2)
  have k3 := hζ₁.comp (pic_trk hφ hφs hζ₁.hu'.1 hζ₁.lt' hζ₁.hv'.2)
  have k4 := pic_trk hφ' hφs' hζ₁.hu.1 hζ₁.lt hζ₁.hv.2
  obtain ⟨ρ, hρ, hρ'⟩ := trk_div' (Φ := Fo c) k3 k4 fun x hx1 => by
    have hxI := hζ₁.inI hx1
    exact hC.cov _ (hcl' ⟨x, hxI, rfl⟩) (bank_ne hB'.pos hB'.glue hB'.rooted s x ⟨h5.trans_le hx1.1, hxI.2⟩)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx1 : x₀ ∈ Ioo a₁ b := ⟨h4, hx₀.2⟩
  refine ⟨φ' x₀, y, ⟨?_, _, _, _, _, ρ, hρ, k4.mapsO hx1, ?_⟩, ⟨p', q', χ', κ', ψ', hS', ?_, ?_⟩, x₀, hx₀1, ?_, by rw [hx]; exact hneg⟩
  · exact (hφ'.run x₀ hx₀I).trans (by rw [hx]; exact hy)
  · rw [hρ' x₀ (Ioo_subset_Icc_self hx1)]; show φ (ζ x₀) = p; rw [e2, hφp]
  · rw [← hφp', e3]; exact hφs' (Ioo_subset_Icc_self hp₁) hx₀I hold
  · rw [← hφ'.one]; exact hφs' hx₀I m1 hx₀1.2
  · have := hφ'.part 0 x₀ le_rfl hx₀1.1.le hx₀1.2.le
    rwa [hφ'.zero] at this

end IGBlueprint.Lib.N65_3Fin
