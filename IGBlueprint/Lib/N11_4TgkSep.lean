import IGBlueprint.Lib.N11_4TgkLog

/-!
# Node 11.4, `LaneOrder`: a crosscut with a connected set separates

`f` is a chart of `U ⊆ half`, `C` a closed connected set off `U`, which contains the values `f x`, `f x'` at two real points `x < x'`; `M` is a compact connected
set in `H ∪ {x, x'}` which contains `x` and `x'`.
Here: `pull_log` (the logarithm of the quotient of the linear factors), `cell` (the component under `M`). The theorem is `N11_4TgkThe.theta`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Tgk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open QuantumZipper.CA.Topo

variable {f : SphereMap} {U : Region}

/-- The closed half plane. -/
def Hc : Set ℂ := {z | 0 ≤ z.im}

theorem Hc_cl {z : ℂ} (hz : z ∈ Hc) : pt z ∈ closure half := by
  rcases (show (0 : ℝ) ≤ z.im from hz).lt_or_eq with k | k
  · exact subset_closure ⟨z, k, rfl⟩
  · rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [← k])]; exact N7_3Fin.realPt_mem _

theorem H_sub : H ⊆ Hc := fun z hz => le_of_lt (show (0 : ℝ) < z.im from hz)

theorem chart_cont (hf : Extended f half U) : ContinuousOn (fun z : ℂ => f (pt z)) Hc :=
  hf.2.comp (OnePoint.continuous_coe : Continuous pt).continuousOn fun _ hz => Hc_cl hz

theorem mem_reg (hf : Extended f half U) {z : ℂ} (hz : z ∈ H) : f (pt z) ∈ U := hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩

theorem line_off (hf : Extended f half U) {z : ℂ} (hz : z ∈ Hc) (h : z ∉ H) : f (pt z) ∉ U := fun k => by
  have h1 := N77_3Fin.Sup.ext_front hf (Hc_cl hz) fun ⟨w, hw, e⟩ => h (OnePoint.coe_injective e ▸ hw)
  rw [hf.1.2.1.1.frontier_eq] at h1
  exact h1.2 k

/-- The chart in coordinates. -/
theorem coord (hf : Extended f half U) (hU : U ⊆ half) :
    (∀ z ∈ H, f (pt z) = pt (localCoord f z)) ∧ DifferentiableOn ℂ (localCoord f) H ∧ InjOn (localCoord f) H := by
  have h1 : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz => by
    obtain ⟨w, -, e⟩ := hU (mem_reg hf hz)
    show f (pt z) = pt (value (f (pt z)))
    rw [← e]; rfl
  refine ⟨h1, fun z hz => (hf.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => N11_4Aco.half_ne (hU (mem_reg hf hz)) e).differentiableWithinAt, fun z hz w hw e => ?_⟩
  have h2 : f (pt z) = f (pt w) := by rw [h1 z hz, h1 w hw, e]
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h2)

/-- The quotient of the two linear factors, with its values at the two points. -/
theorem quot_ext {S : Set ℂ} {F g : ℂ → ℂ} {P Q : ℂ} (hne : P ≠ Q) (aP : DifferentiableAt ℂ F P) (aQ : DifferentiableAt ℂ F Q) (dP : deriv F P ≠ 0)
    (dQ : deriv F Q ≠ 0) (hPQ : F P ≠ F Q) (nP : ∀ᶠ z in 𝓝 P, g z = (F z - F P) / (F z - F Q))
    (nQ : ∀ᶠ z in 𝓝 Q, z ≠ Q → F z ≠ F Q ∧ g z = (F z - F P) / (F z - F Q)) (hc : ∀ z ∈ S, z ≠ P → z ≠ Q → ContinuousWithinAt g S z ∧ g z ≠ 0) :
    ∃ E : ℂ → ℂ, ContinuousOn E S ∧ (∀ z ∈ S, E z ≠ 0) ∧ ∀ z, z ≠ P → z ≠ Q → E z = g z * ((z - Q) / (z - P)) := by
  classical
  let G₁ : ℂ → ℂ := fun z => dslope F P z * (z - Q) / (F z - F Q)
  let G₂ : ℂ → ℂ := fun z => (F z - F P) / (z - P) / dslope F Q z
  let E : ℂ → ℂ := fun z => if z = P then G₁ P else if z = Q then G₂ Q else g z * ((z - Q) / (z - P))
  have EP : E P = G₁ P := ite_eq_left rfl
  have EQ : E Q = G₂ Q := (ite_eq_right hne.symm).trans (ite_eq_left rfl)
  have Eo : ∀ z, z ≠ P → z ≠ Q → E z = g z * ((z - Q) / (z - P)) := fun z h h' => (ite_eq_right h).trans (ite_eq_right h')
  refine ⟨E, fun z hz => ?_, fun z hz => ?_, Eo⟩
  · by_cases e1 : z = P
    · subst e1
      have c1 : ContinuousAt G₁ z := ((continuousAt_dslope_same.2 aP).mul (continuousAt_id.sub continuousAt_const)).div (aP.continuousAt.sub continuousAt_const)
        (sub_ne_zero.2 hPQ)
      refine (c1.congr ?_).continuousWithinAt
      filter_upwards [nP, isOpen_ne.mem_nhds hne] with w hw hwQ
      by_cases e2 : w = z
      · rw [e2, EP]
      · rw [Eo w e2 hwQ, hw]
        show dslope F z w * (w - Q) / (F w - F Q) = _
        rw [dslope_of_ne _ e2, slope_def_field]; ring
    by_cases e2 : z = Q
    · subst e2
      have c1 : ContinuousAt G₂ z := ((aQ.continuousAt.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 e1)).div
        (continuousAt_dslope_same.2 aQ) (by rwa [dslope_same])
      refine (c1.congr ?_).continuousWithinAt
      filter_upwards [nQ, isOpen_ne.mem_nhds e1] with w hw hwP
      by_cases e2 : w = z
      · rw [e2, EQ]
      · obtain ⟨h4, h5⟩ := hw e2
        rw [Eo w hwP e2, h5]
        show (F w - F P) / (w - P) / dslope F z w = _
        rw [dslope_of_ne _ e2, slope_def_field]
        have h5 := sub_ne_zero.2 h4
        have h6 := sub_ne_zero.2 e2
        have h7 := sub_ne_zero.2 (show w ≠ P from hwP)
        field_simp
    · have c1 : ContinuousWithinAt (fun w => g w * ((w - Q) / (w - P))) S z := (hc z hz e1 e2).1.mul
          (((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 e1)).continuousWithinAt (s := S))
      refine c1.congr_of_eventuallyEq ?_ (Eo z e1 e2)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds e1), nhdsWithin_le_nhds (isOpen_ne.mem_nhds e2)] with w hw hw'
      exact Eo w hw hw'
  · by_cases e1 : z = P
    · rw [e1, EP]
      show dslope F P P * (P - Q) / (F P - F Q) ≠ 0
      rw [dslope_same]
      exact div_ne_zero (mul_ne_zero dP (sub_ne_zero.2 hne)) (sub_ne_zero.2 hPQ)
    by_cases e2 : z = Q
    · rw [e2, EQ]
      show (F Q - F P) / (Q - P) / dslope F Q Q ≠ 0
      rw [dslope_same]
      exact div_ne_zero (div_ne_zero (sub_ne_zero.2 hPQ.symm) (sub_ne_zero.2 hne.symm)) dQ
    · rw [Eo z e1 e2]
      exact mul_ne_zero (hc z hz e1 e2).2 (div_ne_zero (sub_ne_zero.2 e2) (sub_ne_zero.2 e1))

/-- **The quotient of the two linear factors.** -/
theorem pull_log (hf : Extended f half U) (hU : U ⊆ half) {P₀ Q₀ : ℂ} (hP : P₀ ∈ H) (hQ : Q₀ ∈ H) (hne : P₀ ≠ Q₀) :
    ∃ e : ℂ → ℂ, ContinuousOn e Hc ∧ ∀ z ∈ Hc, z ≠ P₀ → z ≠ Q₀ →
      rat (localCoord f P₀) (localCoord f Q₀) (f (pt z)) = Complex.exp (e z) * ((z - P₀) / (z - Q₀)) := by
  obtain ⟨h1, h2, h3⟩ := coord hf hU
  generalize localCoord f = F at h1 h2 h3 ⊢
  have oH : IsOpen H := N1_1.isOpen_H
  have back : ∀ z ∈ Hc, ∀ w ∈ H, f (pt z) = pt (F w) → z = w := fun z hz w hw e => by
    have hz' : z ∈ H := by_contra fun k => line_off hf hz k (by rw [e, ← h1 _ hw]; exact mem_reg hf hw)
    rw [h1 z hz'] at e; exact h3 hz' hw (OnePoint.coe_injective e)
  obtain ⟨E, Ec, E0, Eo⟩ := quot_ext (S := Hc) (F := F) (g := fun z => rat (F P₀) (F Q₀) (f (pt z))) hne (h2.differentiableAt (oH.mem_nhds hP))
    (h2.differentiableAt (oH.mem_nhds hQ)) (N79_1Ring.deriv_ne_zero_of_injOn oH h2 h3 hP) (N79_1Ring.deriv_ne_zero_of_injOn oH h2 h3 hQ)
    (fun e => hne (h3 hP hQ e))
    (by
      filter_upwards [oH.mem_nhds hP, isOpen_ne.mem_nhds hne] with w hw hwQ
      rw [h1 w hw, rat_pt _ fun k => hwQ (h3 hw hQ k)])
    (by
      filter_upwards [oH.mem_nhds hQ] with w hw hwQ
      have h4 : F w ≠ F Q₀ := fun k => hwQ (h3 hw hQ k)
      exact ⟨h4, by rw [h1 w hw, rat_pt _ h4]⟩)
    (fun z hz e1 e2 => ⟨(rat_cont (F P₀) fun k => e2 (back z hz _ hQ k)).comp_continuousWithinAt (f := fun z : ℂ => f (pt z)) (chart_cont hf z hz),
      rat_ne (fun k => e1 (back z hz _ hP k)) fun k => e2 (back z hz _ hQ k)⟩)
  have h0 : (0 : ℂ) ∈ Hc := show (0 : ℝ) ≤ (0 : ℂ).im by simp
  obtain ⟨e, ec, ee⟩ := star_log h0 ((convex_halfSpace_im_ge 0).starConvex h0) Ec E0
  refine ⟨e, ec, fun z hz e1 e2 => ?_⟩
  rw [ee z hz, Eo z e1 e2]
  have h5 := sub_ne_zero.2 e1
  have h6 := sub_ne_zero.2 e2
  field_simp

/-- Two logarithms of one function on a connected set of the sphere. -/
theorem log_const' {C : Set Sph} (hC : IsPreconnected C) {l l' : Sph → ℂ} (h : ContinuousOn l C) (h' : ContinuousOn l' C)
    (e : ∀ w ∈ C, Complex.exp (l w) = Complex.exp (l' w)) {p q : Sph} (hp : p ∈ C) (hq : q ∈ C) : l p - l' p = l q - l' q :=
  N51_3Fin.log_const (M := (fun w => l w - l' w) '' C) (hC.image _ (h.sub h')) (F := id) continuousOn_id
    (by rintro _ ⟨w, hw, rfl⟩; show Complex.exp (l w - l' w) = 1; rw [Complex.exp_sub, e w hw, div_self (Complex.exp_ne_zero _)])
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)

/-- **The component under `M`** of the complement of `M` and of the segment of the line. -/
theorem cell {x z₀ x' : ℝ} (h1 : x < z₀) (h2 : z₀ < x') {M : Set ℂ} (Mc : IsCompact M) (Mp : IsPreconnected M)
    (MH : ∀ w ∈ M, w = x ∨ w = x' ∨ w ∈ H) (xM : (x : ℂ) ∈ M) (xM' : (x' : ℂ) ∈ M) :
    ∃ ρ > 0, ∃ R : ℝ, ∀ P ∈ ball (z₀ : ℂ) ρ, P ∈ H → P ∉ M ∧ ∀ w ∈ closure (connectedComponentIn (M ∪ Complex.ofReal '' Icc x x')ᶜ P), ‖w‖ ≤ R := by
  have M0 : ∀ w ∈ M, 0 ≤ w.im := fun w hw => by
    rcases MH w hw with rfl | rfl | k
    · simp
    · simp
    · exact H_sub k
  have Mr : ∀ t : ℝ, (t : ℂ) ∈ M → t = x ∨ t = x' := fun t ht => by
    rcases MH _ ht with k | k | k
    · exact Or.inl (Complex.ofReal_injective k)
    · exact Or.inr (Complex.ofReal_injective k)
    · exact absurd (show (0 : ℝ) < (t : ℂ).im from k) (by simp)
  have zM : (z₀ : ℂ) ∉ M := fun k => (Mr z₀ k).elim h1.ne' h2.ne
  obtain ⟨R, hR⟩ : ∃ R, ∀ z ∈ M, ‖z‖ < R := by
    obtain ⟨C, hC⟩ := Mc.isBounded.exists_norm_le
    exact ⟨C + 1, fun z hz => (hC z hz).trans_lt (by linarith)⟩
  obtain ⟨ρ, hρ, ρM⟩ := Metric.isOpen_iff.1 Mc.isClosed.isOpen_compl (z₀ : ℂ) zM
  refine ⟨ρ, hρ, R, fun q hq hqH => ⟨ρM hq, ?_⟩⟩
  have qM : q ∈ H \ M := ⟨hqH, ρM hq⟩
  have oHM : IsOpen (H \ M) := N1_1.isOpen_H.sdiff Mc.isClosed
  set D := connectedComponentIn (H \ M) q with hD
  have Dsub : D ⊆ H \ M := connectedComponentIn_subset _ _
  have qD : q ∈ D := mem_connectedComponentIn qM
  set S₀ := D ∪ segment ℝ (z₀ : ℂ) q with hS₀
  have S₀p : IsPreconnected S₀ := isPreconnected_connectedComponentIn.union q qD (right_mem_segment _ _ _) (convex_segment _ _).isPreconnected
  have S₀z : (z₀ : ℂ) ∈ S₀ := Or.inr (left_mem_segment _ _ _)
  have S₀d : Disjoint S₀ M := disjoint_left.2 fun w hw => hw.elim (fun k => (Dsub k).2) fun k => ρM ((convex_ball _ _).segment_subset (mem_ball_self hρ) hq k)
  have S₀0 : ∀ w ∈ S₀, 0 ≤ w.im := fun w hw => by
    rcases hw with k | k
    · exact H_sub (Dsub k).1
    · have hc : Convex ℝ {w : ℂ | 0 ≤ w.im} := convex_halfSpace_im_ge 0
      exact hc.segment_subset (show (0 : ℝ) ≤ (z₀ : ℂ).im by simp) (H_sub hqH) k
  have DR : ∀ w ∈ D, ‖w‖ < R := fun w hw => N51_3Fin.cross Mc Mp M0 xM xM' h1 h2 S₀p S₀0 S₀z S₀d hR (Or.inl hw)
  have Dline : ∀ t : ℝ, (t : ℂ) ∈ closure D → t ∈ Icc x x' := fun t ht => by
    by_contra hn
    have tM : (t : ℂ) ∉ M := fun k => hn (by rcases Mr t k with rfl | rfl; exacts [⟨le_rfl, (h1.trans h2).le⟩, ⟨(h1.trans h2).le, le_rfl⟩])
    obtain ⟨T, T1, T2, T3, t', T4, T5⟩ : ∃ T : Set ℝ, IsPreconnected T ∧ t ∈ T ∧ (∀ s ∈ T, s ≠ x ∧ s ≠ x') ∧ ∃ t' ∈ T, R ≤ |t'| := by
      rcases not_and_or.1 hn with k | k
      · have k := not_le.1 k
        exact ⟨Iic t, isPreconnected_Iic, self_mem_Iic, fun s hs => ⟨((show s ≤ t from hs).trans_lt k).ne, ((show s ≤ t from hs).trans_lt (k.trans (h1.trans h2))).ne⟩,
          min t (-|R|), mem_Iic.2 (min_le_left _ _), by
            have h3 : min t (-|R|) ≤ -|R| := min_le_right _ _
            rw [abs_of_nonpos (h3.trans (by linarith [abs_nonneg R]))]; linarith [le_abs_self R]⟩
      · have k := not_le.1 k
        exact ⟨Ici t, isPreconnected_Ici, self_mem_Ici, fun s hs => ⟨((h1.trans h2).trans (k.trans_le hs)).ne', (k.trans_le hs).ne'⟩,
          max t |R|, mem_Ici.2 (le_max_left _ _), by
            have h3 : |R| ≤ max t |R| := le_max_right _ _
            rw [abs_of_nonneg ((abs_nonneg R).trans h3)]; linarith [le_abs_self R]⟩
    have h3 : IsPreconnected (insert (t : ℂ) D ∪ segment ℝ (z₀ : ℂ) q ∪ Complex.ofReal '' T) := by
      refine ((isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset ht subset_closure)).union q (Or.inr qD) (right_mem_segment _ _ _)
        (convex_segment _ _).isPreconnected).union (t : ℂ) (Or.inl (Or.inl rfl)) ⟨t, T2, rfl⟩ (T1.image _ Complex.continuous_ofReal.continuousOn)
    have h4 := N51_3Fin.cross Mc Mp M0 xM xM' h1 h2 h3 ?_ (Or.inl (Or.inr (left_mem_segment _ _ _))) ?_ hR (w := (t' : ℂ)) (Or.inr ⟨t', T4, rfl⟩)
    · rw [Complex.norm_real, Real.norm_eq_abs] at h4; linarith
    · rintro w (((rfl | k) | k) | k)
      · simp
      · exact S₀0 w (Or.inl k)
      · exact S₀0 w (Or.inr k)
      · obtain ⟨s, -, rfl⟩ := k; simp
    · rw [disjoint_left]
      rintro w (((rfl | k) | k) | k)
      · exact tM
      · exact disjoint_left.1 S₀d (Or.inl k)
      · exact disjoint_left.1 S₀d (Or.inr k)
      · obtain ⟨s, hs, rfl⟩ := k; exact fun k => (Mr s k).elim (T3 s hs).1 (T3 s hs).2
  have hVD : connectedComponentIn (M ∪ Complex.ofReal '' Icc x x')ᶜ q ⊆ D := by
    by_cases hq' : q ∈ (M ∪ Complex.ofReal '' Icc x x')ᶜ
    swap
    · rw [connectedComponentIn_eq_empty hq']; exact empty_subset _
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset oHM.connectedComponentIn ⟨q, mem_connectedComponentIn hq', qD⟩ ?_
    rintro w ⟨hw, hwV⟩
    have hwK := connectedComponentIn_subset _ _ hwV
    have w0 : (0 : ℝ) ≤ w.im := closure_minimal (fun w hw => H_sub (Dsub hw).1) (isClosed_le continuous_const Complex.continuous_im) hw
    rcases w0.lt_or_eq with k | k
    · have h3 : w ∈ H \ M := ⟨k, fun k' => hwK (Or.inl k')⟩
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 hw _ ((oHM.connectedComponentIn (x := w)).mem_nhds (mem_connectedComponentIn h3))
      have h4 : connectedComponentIn (H \ M) w = D := (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hv').symm
      exact h4 ▸ mem_connectedComponentIn h3
    · have e1 : w = (w.re : ℂ) := Complex.ext rfl (by simp [← k])
      exact absurd (Or.inr ⟨w.re, Dline _ (e1 ▸ hw), e1.symm⟩) hwK
  exact fun w hw => mem_closedBall_zero_iff.1 (closure_minimal (fun v hv => mem_closedBall_zero_iff.2 (DR v (hVD hv)).le) isClosed_closedBall hw)

end IGBlueprint.Lib.N11_4Tgk
