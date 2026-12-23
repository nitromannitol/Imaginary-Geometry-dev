import IGBlueprint.Lib.N63_1FinOwk
import IGBlueprint.Lib.N63_1FinClk
import IGBlueprint.Lib.N63_1FinSit
import IGBlueprint.Lib.N63_1FinRys
import IGBlueprint.Lib.N50_2FinLdf
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 63.1: the actual arm follows the arm of the second label

`bank_split`: a bank of the explicit band is the lifted wall up to the entry of the lower disk, then the image of the bank of the closing chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open Function (invFunOn invFunOn_mem invFunOn_eq)
open IGBlueprint.Lib.N28_4Fin (Nice pathX crv pathX_zero pathX_one)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_one lineArc_mid)
open IGBlueprint.Lib.N50_2Fin (Lft BandEq Fra wallTo bnk)

local notation "I" => unitInterval

variable {d : Host} {s : Side} {E : Side → PlaneRay}

/-- The arm does not come back to its label. -/
theorem path_ne (hE : Ry d E) (s : Side) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    pathX (N28_4Fin.pos (E s) d.u) d.u y ≠ pt d.u ∧ pathX (N28_4Fin.pos (E s) d.u) d.u y ≠ pole := by
  unfold pathX
  rw [ite_eq_right (not_le.2 hy.1), ite_eq_left hy.2]
  exact ⟨fun e => (hE s).1.ne_seed _ (OnePoint.coe_injective e), OnePoint.coe_ne_infty _⟩

/-- The wall up to the entry. -/
theorem wallTo_eq (hE : Ry d E) (s : Side) {y₁ : ℝ} (hy : y₁ ∈ I) (h : Lam d s y₁ = d.V.entry) : wallTo d s = Lam d s '' Icc 0 y₁ := by
  ext p
  constructor
  · rintro ⟨y, y', h0, h1, h2, rfl, h4⟩
    have e : y' = y₁ := lam_inj hE s ⟨h0.trans h1, h2⟩ hy ((show Lam d s y' = _ from h4).trans h.symm)
    exact ⟨y, ⟨h0, e ▸ h1⟩, rfl⟩
  · rintro ⟨y, hy', rfl⟩
    exact ⟨y, y₁, hy'.1, hy'.2, hy.2, rfl, h⟩

/-- On short intervals the projection of the wall has no double points. -/
theorem wall_short (hE : Ry d E) (s : Side) {ε y₁ : ℝ} (hε : 0 < ε) (h1 : y₁ < 1) :
    ∃ δ > 0, ∀ y ∈ Icc ε y₁, ∀ y' ∈ Icc ε y₁, |y - y'| < δ →
      pathX (N28_4Fin.pos (E s) d.u) d.u y = pathX (N28_4Fin.pos (E s) d.u) d.u y' → y = y' := by
  have hl := N29_11Fin.properLine (hE s).1 0
  have hs : Icc ε y₁ ⊆ Ioo 0 1 := fun y hy => ⟨hε.trans_le hy.1, hy.2.trans_lt h1⟩
  have hc : ContinuousOn (fun y => N29_11Fin.line (E s) 0 (N29_5Fin.lt y)) (Icc ε y₁) := hl.cont.comp_continuousOn (N29_5Fin.continuousOn_lt.mono hs)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc) 1 one_pos
  refine ⟨δ, hδ, fun y hy y' hy' hd e => ?_⟩
  have h2 := h y hy y' hy' (by rwa [Real.dist_eq])
  unfold pathX at e
  rw [ite_eq_right (not_le.2 (hs hy).1), ite_eq_left (hs hy).2, ite_eq_right (not_le.2 (hs hy').1), ite_eq_left (hs hy').2] at e
  have e1 : N28_4Fin.pos (E s) d.u (N29_5Fin.lt y) = N28_4Fin.pos (E s) d.u (N29_5Fin.lt y') := OnePoint.coe_injective e
  rw [← N31_6Fin.exp_line (hE s).1 0, ← N31_6Fin.exp_line (hE s).1 0] at e1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (add_right_cancel e1)
  have h3 : n = 0 := by
    by_contra hne
    have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hn, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_mul] at h2
    simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h2
    nlinarith [Real.pi_gt_three]
  rw [h3, Int.cast_zero, zero_mul, add_zero] at hn
  exact N29_5Fin.lt_strictMono.injOn (hs hy) (hs hy') (hl.inj hn)

/-- **A bank of the explicit band.** -/
theorem bank_split (S : N50_2Fin.Site d) (R : resolved d) (hE : Ry d E) (hA : Arcs d.K (depth d) (field d)) {F : SphereMap} {C : Chamber}
    (hF : Fra d F C) {Z : BankPair} (hZ : BandEq d F C Z) (s : Side) {y₁ : ℝ} (hy : y₁ ∈ Ioo (0 : ℝ) 1) (hen : Lam d s y₁ = d.V.entry) :
    ∃ β : ℝ → Sph, ContinuousOn β (Icc 0 y₁) ∧ (∀ y ∈ Icc 0 y₁, (d.inC ∘ coverIn d.q) (β y) = pathX (N28_4Fin.pos (E s) d.u) d.u y) ∧
      ∃ τ ∈ I, (Z s).part 0 τ = Curve.ofFun (fun r => β (y₁ * r)) ∧ (Z s).part τ 1 = (bnk d s).map (F ∘ exchange) := by
  have hyI : y₁ ∈ I := ⟨hy.1.le, hy.2.le⟩
  have m0 : (0 : ℝ) ∈ Icc 0 y₁ := ⟨le_rfl, hy.1.le⟩
  obtain ⟨Φ, hΦ, htr⟩ := hZ.tr
  have hw := wallTo_eq hE s hyI hen
  have hsh := hZ.bnd.shape
  have hord := hsh.2.2.2.2.1.1
  obtain ⟨c1, c2, c3⟩ := hord.1 s
  have hX0 : (fullLift d.K .bare d.q d.g).start = pole := hsh.1.2.1
  rw [hsh.2.1] at c2
  rw [hX0] at c3
  have hEq : ∀ y ∈ Icc 0 y₁, (d.inC ∘ coverIn d.q) (Φ (Lam d s y)) = pathX (N28_4Fin.pos (E s) d.u) d.u y := fun y hy' => by
    rw [hΦ.eq s _ (hw ▸ ⟨y, hy', rfl⟩)]
    exact lam_proj hE s ⟨hy'.1, hy'.2.trans hy.2.le⟩
  have hβ : ContinuousOn (fun y => Φ (Lam d s y)) (Icc 0 y₁) := (hw ▸ hΦ.cont s).comp ((lam_cont hE s).mono (Icc_subset_Icc_right hy.2.le)) fun y hy' => ⟨y, hy', rfl⟩
  -- the bank of the closing chord
  have hG := N15_7Fin.chart_exchange hF.strip
  have hb : (bnk d s).Simple ∧ (bnk d s).start = pt 0 ∧ (bnk d s).finish = pole ∧ (bnk d s).trace ⊆ closure half := by
    have hB := hA.band
    cases s
    · exact ⟨hB.1, hB.2.2.1.1, hB.2.2.1.2.1, hB.2.2.1.2.2⟩
    · exact ⟨hB.2.1, hB.2.2.2.1.1, hB.2.2.2.1.2.1, hB.2.2.2.1.2.2⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb
  set m := (bnk d s).map (F ∘ exchange) with hm
  have m1 : m.Simple := N6_4Fin.simple_map_on b1 b4 hG.1.1.2 hG.2
  have m2 : m.start = C.leave := by rw [hm, N6_4Fin.start_map_on b4 hG.1.1.2, b2]; exact hG.1.2.1
  have m3 : m.finish = pole := by rw [hm, N6_4Fin.finish_map_on b4 hG.1.1.2, b3]; exact hG.1.2.2.trans hF.enter
  have m4 : m.trace = (F ∘ exchange) '' (bnk d s).trace := N6_4Fin.trace_map_on isClosed_closure.isCompact b4 hG.1.1.2
  have ht : (Z s).trace = m.trace ∪ (fun y => Φ (Lam d s y)) '' Icc 0 y₁ := by
    rw [htr s, hw, image_image]
  -- the points over the label
  have hz : (d.inC ∘ coverIn d.q) (pt 0) = pt d.u := by
    show d.inC (coverIn d.q (pt 0)) = _
    rw [show coverIn d.q (pt 0) = pt d.q by
      show diskToHalf d.q (coverDisk d.q (pt 0)) = _
      rw [show coverDisk d.q (pt 0) = pt 0 from ite_eq_left rfl]
      show (if (0 : ℂ) = 1 then pole else pt ((d.q - 0 * star d.q) / (1 - 0))) = _
      rw [ite_eq_right zero_ne_one, zero_mul, sub_zero, sub_zero, div_one]]
    exact S.q_eq
  have hmz : pt 0 ∉ m.trace := fun h => by
    rw [m4] at h
    obtain ⟨x, hx, e⟩ := h
    have h1 : (d.inC ∘ coverIn d.q ∘ F) (exchange x) = inD d (exchange x) := hF.eq (exch_cl (b4 hx))
    have h2 : (d.inC ∘ coverIn d.q ∘ F) (exchange x) = pt d.u := by
      show d.inC (coverIn d.q ((F ∘ exchange) x)) = _
      rw [e]; exact hz
    have h3 : inD d (exchange x) = d.V.chartAt d.u (Phi d x) := rfl
    rw [h2, h3, N50_2Fin.chart_cl S.walls.1.1 S.cpt _ ((phi_inc S R).maps (b4 hx))] at h1
    exact Complex.exp_ne_zero _ (add_eq_right.1 (OnePoint.coe_injective h1).symm)
  have h0 : Φ (Lam d s 0) = pt 0 := by
    have h1 : pt 0 ∈ (Z s).trace := by rw [← c2]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [ht] at h1
    obtain ⟨y, hy', e⟩ := h1.resolve_left hmz
    have e : Φ (Lam d s y) = pt 0 := e
    rcases hy'.1.eq_or_lt with h2 | h2
    · rw [h2]; exact e
    · have h3 := hEq y hy'
      rw [e, hz] at h3
      exact absurd h3.symm (path_ne hE s ⟨h2, hy'.2.trans_lt hy.2⟩).1
  refine ⟨fun y => Φ (Lam d s y), hβ, hEq, ?_⟩
  refine split_arc c1 m1 hy.1 hβ (h0.trans c2.symm) ?_ (m3.trans c3.symm) ht (fun y hy' e => ?_) fun ε hε => ?_
  · show Φ (Lam d s y₁) = _
    rw [hen, hΦ.entry, m2]
  · have h1 := hEq y ⟨hy'.1.le, hy'.2⟩
    rw [e, hEq 0 m0, pathX_zero] at h1
    exact (path_ne hE s ⟨hy'.1, hy'.2.trans_lt hy.2⟩).1 h1.symm
  · obtain ⟨δ, hδ, h1⟩ := wall_short hE s hε hy.2
    refine ⟨δ, hδ, fun y hy1 y' hy2 hd e => h1 y hy1 y' hy2 hd ?_⟩
    rw [← hEq y ⟨hε.le.trans hy1.1, hy1.2⟩, ← hEq y' ⟨hε.le.trans hy2.1, hy2.2⟩, e]

end IGBlueprint.Lib.N63_1Fin
