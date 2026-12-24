import IGBlueprint.Lib.N78_BaxSmp
import IGBlueprint.Lib.N37_4FinTipVwC
import IGBlueprint.Lib.N24_3FinHull
import IGBlueprint.Lib.ArcNonconstancy

/-!
# 78.1, `AuxReads`: the two banks of a cut ray

`bank_read`: near an angle of the exterior chart which is not the angle of the tip, each side is read along the ray with strictly monotone time;
at a point which is not the seed and is visited once, a whole neighbourhood is read.
-/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Bax
open IGBlueprint
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N28_2Fin (Fine)
open IGBlueprint.Lib.N37_4Fin
open IGBlueprint.Lib.N24_3Fin (F Hull)

/-- The cut ray, with its seed at 0. -/
def Kt (γ : Ray) (T : ℝ) : Set ℂ := insert 0 (posAt Wd γ '' Iic T)

/-- The angles in `S` are read along the ray, before `T`, with strictly monotone time. -/
def RdOn (γ : Ray) (T : ℝ) (S : Set ℝ) : Prop :=
  ∃ τ : ℝ → ℝ, ContinuousOn τ S ∧ (StrictMonoOn τ S ∨ StrictAntiOn τ S) ∧ ∀ y ∈ S, τ y < T ∧ posAt Wd γ (τ y) = F (Kt γ T) (cis y)

theorem RdOn.mono {γ : Ray} {T : ℝ} {S S' : Set ℝ} (h : RdOn γ T S) (hs : S' ⊆ S) : RdOn γ T S' := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  exact ⟨τ, h1.mono hs, h2.imp (fun q => q.mono hs) fun q => q.mono hs, fun y hy => h3 y (hs hy)⟩

theorem cis_turn (y : ℝ) (n : ℤ) : cis (y + n * (2 * π)) = cis y := by
  unfold cis
  rw [show (((y + n * (2 * π) : ℝ) : ℂ) * Complex.I) = (y : ℂ) * Complex.I + n * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_periodic.int_mul n _

theorem RdOn.turn {γ : Ray} {T a b : ℝ} (n : ℤ) (h : RdOn γ T (Ioo (a + n * (2 * π)) (b + n * (2 * π)))) : RdOn γ T (Ioo a b) := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  have hm : MapsTo (fun y : ℝ => y + n * (2 * π)) (Ioo a b) (Ioo (a + n * (2 * π)) (b + n * (2 * π))) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨fun y => τ (y + n * (2 * π)), h1.comp (by fun_prop) hm, h2.imp (fun q x hx y hy hxy => q (hm hx) (hm hy) (by linarith)) fun q x hx y hy hxy =>
    q (hm hx) (hm hy) (by linarith), fun y hy => ?_⟩
  obtain ⟨g1, g2⟩ := h3 _ (hm hy)
  exact ⟨g1, by rw [g2, cis_turn]⟩

/-- A bank given by a function `Bk` of the ray. -/
theorem bank_arc {γ : Ray} {T v L : ℝ} {I : ℝ → Sph} (hIF : ∀ y, I y = pt (F (Kt γ T) (cis y))) (hIc : Continuous I)
    (hIn : ∀ a b : ℝ, a < b → ∀ p, ¬ ∀ t ∈ Ioo a b, I t = p) (hL : L ≠ 0) {Bk : ℝ → Sph} {σ : ℝ → ℝ} (hBc : ContinuousOn Bk (Icc 0 1)) (hBm : Moves Bk)
    (hσc : ContinuousOn σ (Ioo 0 1)) (hσm : StrictMonoOn σ (Ioo 0 1)) (hσ : ∀ x ∈ Ioo (0:ℝ) 1, σ x < T ∧ Bk x = pt (posAt Wd γ (σ x)))
    (he : Curve.ofFun (fun x => I (v + x * L)) = Curve.ofFun Bk) :
    I v = Bk 0 ∧ RdOn γ T ((fun x => v + x * L) '' Ioo 0 1) := by
  have hGc : ContinuousOn (fun x => I (v + x * L)) (Icc 0 1) := (hIc.comp (by fun_prop)).continuousOn
  have hGm : Moves (fun x => I (v + x * L)) := by
    intro a b _ hab _
    by_contra! hc
    rcases lt_or_gt_of_ne hL with h | h
    · refine hIn (v + b * L) (v + a * L) (by nlinarith) (I (v + a * L)) fun t ht => ?_
      have h1 : t = v + ((t - v) / L) * L := by field_simp; ring
      rw [h1]
      exact hc _ ⟨by rw [le_div_iff_of_neg h]; linarith [ht.2], by rw [div_le_iff_of_neg h]; linarith [ht.1]⟩
    · refine hIn (v + a * L) (v + b * L) (by nlinarith) (I (v + a * L)) fun t ht => ?_
      have h1 : t = v + ((t - v) / L) * L := by field_simp; ring
      rw [h1]
      exact hc _ ⟨by rw [le_div_iff₀ h]; linarith [ht.1], by rw [div_le_iff₀ h]; linarith [ht.2]⟩
  obtain ⟨χ, c1, c2, c3⟩ := clock_of_eq hGc hBc hGm hBm he
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hχ : N62_7Fin.Clk χ := ⟨c1.monotoneOn, fun x hx => c2 ▸ mem_image_of_mem _ hx, fun x hx => by rw [← c2] at hx; exact hx⟩
  have hI : ∀ x ∈ Ioo (0:ℝ) 1, x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hχI : ∀ x ∈ Ioo (0:ℝ) 1, χ x ∈ Ioo (0:ℝ) 1 := fun x hx => by
    have a1 := c1 z (hI x hx) hx.1
    have a2 := c1 (hI x hx) o hx.2
    rw [hχ.zero] at a1; rw [hχ.one] at a2; exact ⟨a1, a2⟩
  constructor
  · have := c3 0 z
    rw [hχ.zero] at this
    simpa using this.symm
  · set S := (fun x => v + x * L) '' Ioo 0 1 with hS
    have hinv : ∀ y ∈ S, (y - v) / L ∈ Ioo (0:ℝ) 1 ∧ v + ((y - v) / L) * L = y := by
      rintro _ ⟨x, hx, rfl⟩
      have : (v + x * L - v) / L = x := by field_simp; ring
      simp only [this]; exact ⟨hx, trivial⟩
    have hτm : StrictMonoOn (fun x => σ (χ x)) (Ioo 0 1) := fun a ha b hb hab => hσm (hχI a ha) (hχI b hb) (c1 (hI a ha) (hI b hb) hab)
    have hτc : ContinuousOn (fun x => σ (χ x)) (Ioo 0 1) := hσc.comp (hχ.cont.mono hI) hχI
    refine ⟨fun y => σ (χ ((y - v) / L)), hτc.comp (by fun_prop) fun y hy => (hinv y hy).1, ?_, fun y hy => ?_⟩
    · rcases lt_or_gt_of_ne hL with h | h
      · exact Or.inr fun a ha b hb hab => hτm (hinv b hb).1 (hinv a ha).1 (div_lt_div_of_neg_of_lt h (by linarith))
      · exact Or.inl fun a ha b hb hab => hτm (hinv a ha).1 (hinv b hb).1 (div_lt_div_of_pos_right (by linarith) h)
    · obtain ⟨h1, h2⟩ := hinv y hy
      obtain ⟨g1, g2⟩ := hσ _ (hχI _ h1)
      refine ⟨g1, OnePoint.coe_injective ?_⟩
      show pt _ = pt _
      rw [← g2, c3 _ (hI _ h1), h2, hIF]

/-- **The banks of a cut ray.** -/
theorem bank_read {γ : Ray} (hr : RayOk γ) {T : ℝ} (hT : T ∈ Alive Wd γ) (hf : ∀ u < T, posAt Wd γ u ≠ posAt Wd γ T) (hK : Hull (Kt γ T)) {ϑ : ℝ}
    (hk : F (Kt γ T) (cis ϑ) ≠ posAt Wd γ T) :
    ∃ ε > 0, RdOn γ T (Ioo (ϑ - ε) ϑ) ∧ RdOn γ T (Ioo ϑ (ϑ + ε)) ∧ (RdOn γ T (Ioo (ϑ - ε) (ϑ + ε)) ∨ F (Kt γ T) (cis ϑ) = 0 ∨
      ∃ s t, s < t ∧ t < T ∧ posAt Wd γ s = F (Kt γ T) (cis ϑ) ∧ posAt Wd γ t = F (Kt γ T) (cis ϑ)) := by
  obtain ⟨n, hn, -, hpos⟩ := hr.fine.at_live hT
  obtain ⟨hat, hbk⟩ := hr.banks n T hn
  have htr : (γ n).trace T = Kt γ T := by
    unfold PlaneRay.trace Kt
    congr 1
    exact image_congr fun t ht => (hpos t ht).symm
  have hfr : (γ n).freshTip T := by
    refine ⟨by rw [← hpos T le_rfl]; exact hr.fine.ne_zero hT, ?_⟩
    rintro ⟨s, hs, he⟩
    exact hf s hs (by rw [hpos s (le_of_lt hs), hpos T le_rfl, he])
  obtain ⟨hX, hbank⟩ := hbk hfr
  set I : ℝ → Sph := fun y => (γ n).inv T (cpt y) with hIdef
  have hcap : N24_3Fin.capOf (Kt γ T) = T := hK.capOf_eq (htr ▸ hat.1)
  have hinv : (γ n).inv T = N24_3Fin.mapOf (Kt γ T) := by
    have := (N24_3Fin.Hull.ray_eq (K := Kt γ T) (e := γ n) (by rw [hcap]; exact htr)).1
    rwa [hcap] at this
  have hn1 : ∀ y, ‖cis y‖ = 1 := fun y => by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
  have hIF : ∀ y, I y = pt (F (Kt γ T) (cis y)) := fun y => by
    show (γ n).inv T (pt (cis y)) = _
    rw [hinv]
    exact hK.mapOf_eq (hn1 y).le fun h => by have := hn1 y; rw [h, norm_zero] at this; exact zero_ne_one this
  have hIc : Continuous I := by
    have h1 := N37_4Fin.tb_cont hat
    have h2 : I = fun y => N37_4Fin.tb (γ n) T (y + (γ n).U T) := by
      funext y; unfold N37_4Fin.tb; rw [show -(γ n).U T + (y + (γ n).U T) = y by ring]
    rw [h2]; exact h1.comp (by fun_prop)
  have hIn : ∀ a b : ℝ, a < b → ∀ p, ¬ ∀ t ∈ Ioo a b, I t = p := fun a b hab p => ArcNonconstancy.not_const_on_arc hat.1.1 hab p
  set v := (γ n).v T with hv
  set X := (γ n).X T with hXdef
  have hX0 : 0 < X := hX.1
  have hX1 : X < 2 * π := hX.2
  have hw : I (v + X) = pt (posAt Wd γ T) := by
    show (γ n).inv T (cpt ((γ n).w T - (γ n).X T + (γ n).X T)) = _
    rw [sub_add_cancel, hat.2, hpos T le_rfl]
  -- the two kinds of banks
  have full : ∀ L : ℝ, L ≠ 0 → Curve.ofFun (fun x => I (v + x * L)) = (γ n).prefixTo T → I v = pt 0 ∧ RdOn γ T ((fun x => v + x * L) '' Ioo 0 1) := by
    intro L hL he
    have hc := head_cont hr.fine hT
    have e1 : (γ n).prefixTo T = Curve.ofFun (headF Wd γ T) := by
      unfold PlaneRay.prefixTo
      refine N62_7Fin.ofFun_congr hc fun x hx => ?_
      unfold headF
      split_ifs with h
      · rfl
      · rw [hpos _ (by linarith [Real.log_nonpos hx.1 hx.2])]
    have h := bank_arc hIF hIc hIn hL (σ := fun x => T + Real.log x) hc (head_moves hr.fine hT)
      (continuousOn_const.add (Real.continuousOn_log.mono fun x hx => hx.1.ne')) (fun a ha b _ hab => by
        have := Real.log_lt_log ha.1 hab; show T + Real.log a < T + Real.log b; linarith)
      (fun x hx => ⟨by have := Real.log_neg hx.1 hx.2; linarith, by unfold headF; rw [ite_eq_right (not_le.2 hx.1)]⟩) (he.trans e1)
    rwa [head_start] at h
  have part : ∀ L : ℝ, L ≠ 0 → ∀ r < T, Curve.ofFun (fun x => I (v + x * L)) = (γ n).portion r T → RdOn γ T ((fun x => v + x * L) '' Ioo 0 1) := by
    intro L hL r hrT he
    have hc := mid_cont hr.fine hT hrT.le
    have e1 : (γ n).portion r T = Curve.ofFun (midF Wd γ r T) := by
      unfold PlaneRay.portion
      refine N62_7Fin.ofFun_congr hc fun x hx => ?_
      unfold midF
      rw [hpos _ (mid_mem hrT.le hx).2]
    refine (bank_arc hIF hIc hIn hL (σ := fun x => r + (T - r) * x) hc (mid_moves hr.fine hT hrT) (by fun_prop) (fun a _ b _ hab => ?_)
      (fun x hx => ⟨by nlinarith [hx.2], rfl⟩) (he.trans e1)).2
    show r + (T - r) * a < r + (T - r) * b
    nlinarith
  have hup : (fun x => v + x * X) '' Ioo 0 1 = Ioo v (v + X) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · intro hy
      exact ⟨(y - v) / X, ⟨div_pos (by linarith [hy.1]) hX0, by rw [div_lt_one hX0]; linarith [hy.2]⟩, by field_simp; ring⟩
  have hlo : (fun x => v + x * (X - 2 * π)) '' Ioo 0 1 = Ioo (v + X - 2 * π) v := by
    have hN : X - 2 * π < 0 := by linarith
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
    · intro hy
      refine ⟨(y - v) / (X - 2 * π), ⟨div_pos_of_neg_of_neg (by linarith [hy.2]) hN, by rw [div_lt_one_of_neg hN]; linarith [hy.1]⟩, ?_⟩
      have := hN.ne
      field_simp; ring
  have hLl : X ≠ 0 := hX0.ne'
  have hLr : X - 2 * π ≠ 0 := by intro h; linarith
  have harc : ∀ s : Side, (γ n).outerArc T s = Curve.ofFun (fun x => I (v + x * (X - s.select 0 (2 * π)))) := fun s => rfl
  have hall : RdOn γ T (Ioo v (v + X)) ∧ RdOn γ T (Ioo (v + X - 2 * π) v) ∧ (F (Kt γ T) (cis v) = 0 ∨
      ∃ s t, s < t ∧ t < T ∧ posAt Wd γ s = F (Kt γ T) (cis v) ∧ posAt Wd γ t = F (Kt γ T) (cis v)) := by
    have el : (γ n).outerArc T .left = Curve.ofFun (fun x => I (v + x * X)) := by
      rw [harc]; simp only [Side.select, ite_true, sub_zero]
    have er : (γ n).outerArc T .right = Curve.ofFun (fun x => I (v + x * (X - 2 * π))) := by
      rw [harc]; simp only [Side.select, reduceCtorEq, ite_false]
    rw [← hup, ← hlo]
    rcases hbank with ⟨-, hfull⟩ | ⟨v', u', s, hv', hu', hsv, hs1, hs2⟩
    · obtain ⟨a1, a2⟩ := full X hLl (el ▸ hfull .left)
      obtain ⟨-, b2⟩ := full (X - 2 * π) hLr (er ▸ hfull .right)
      refine ⟨a2, b2, Or.inl ?_⟩
      rw [hIF] at a1
      exact OnePoint.coe_injective a1
    · have hvT : v' < T := hv'.1.1
      have huv : u' < v' := hu'.1.1
      have huT := huv.trans hvT
      have h0 : F (Kt γ T) (cis v) = (γ n).η u' := OnePoint.coe_injective ((hIF v).symm.trans hsv)
      refine ⟨?_, ?_, Or.inr ⟨u', v', huv, hvT, by rw [h0, hpos u' huT.le], by rw [h0, hpos v' hvT.le]; exact hu'.1.2.symm⟩⟩
      · cases s
        · exact part X hLl u' huT (el ▸ hs1)
        · exact part X hLl v' hvT (el ▸ hs2)
      · cases s
        · exact part _ hLr v' hvT (er ▸ hs2)
        · exact part _ hLr u' huT (er ▸ hs1)
  obtain ⟨hA, hB, hC⟩ := hall
  -- the angle in the basic interval
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℤ, v + X - 2 * π < ϑ + N * (2 * π) ∧ ϑ + N * (2 * π) ≤ v + X := by
    have hp := Real.two_pi_pos
    refine ⟨⌊(v + X - ϑ) / (2 * π)⌋, ?_, ?_⟩
    · have := Int.lt_floor_add_one ((v + X - ϑ) / (2 * π))
      rw [div_lt_iff₀ hp] at this; nlinarith
    · have := Int.floor_le ((v + X - ϑ) / (2 * π))
      rw [le_div_iff₀ hp] at this; nlinarith
  set ϑ' := ϑ + N * (2 * π) with hϑ'
  have hcis : cis ϑ' = cis ϑ := cis_turn _ _
  have hne : ϑ' ≠ v + X := fun h => hk (by
    rw [← hcis, h]; exact OnePoint.coe_injective ((hIF _).symm.trans hw))
  have hN3 : ϑ' < v + X := lt_of_le_of_ne hN2 hne
  rw [← hcis]
  have back : ∀ a b, RdOn γ T (Ioo (a + N * (2 * π)) (b + N * (2 * π))) → RdOn γ T (Ioo a b) := fun a b h => h.turn N
  have m1 : ∀ ε, ϑ - ε + N * (2 * π) = ϑ' - ε := fun ε => by rw [hϑ']; ring
  have m2 : ∀ ε, ϑ + ε + N * (2 * π) = ϑ' + ε := fun ε => by rw [hϑ']; ring
  have two : ∀ a b, RdOn γ T (Ioo a b) → ϑ' ∈ Ioo a b → ∃ ε > 0, RdOn γ T (Ioo (ϑ - ε) (ϑ + ε)) := fun a b h hm => by
    refine ⟨min (ϑ' - a) (b - ϑ'), lt_min (by linarith [hm.1]) (by linarith [hm.2]), back _ _ (h.mono ?_)⟩
    rw [m1, m2]
    exact Ioo_subset_Ioo (by linarith [min_le_left (ϑ' - a) (b - ϑ')]) (by linarith [min_le_right (ϑ' - a) (b - ϑ')])
  rcases lt_trichotomy ϑ' v with h | h | h
  · obtain ⟨ε, hε, h1⟩ := two _ _ hB ⟨hN1, h⟩
    exact ⟨ε, hε, h1.mono (Ioo_subset_Ioo le_rfl (by linarith)), h1.mono (Ioo_subset_Ioo (by linarith) le_rfl), Or.inl h1⟩
  · refine ⟨min X (2 * π - X), lt_min hX0 (by linarith), back _ _ (hB.mono ?_), back _ _ (hA.mono ?_), Or.inr (h ▸ hC)⟩
    · rw [m1]; exact Ioo_subset_Ioo (by linarith [min_le_right X (2 * π - X)]) h.le
    · rw [m2]; exact Ioo_subset_Ioo h.ge (by linarith [min_le_left X (2 * π - X)])
  · obtain ⟨ε, hε, h1⟩ := two _ _ hA ⟨h, hN3⟩
    exact ⟨ε, hε, h1.mono (Ioo_subset_Ioo le_rfl (by linarith)), h1.mono (Ioo_subset_Ioo (by linarith) le_rfl), Or.inl h1⟩

end IGBlueprint.Lib.N78_Bax
