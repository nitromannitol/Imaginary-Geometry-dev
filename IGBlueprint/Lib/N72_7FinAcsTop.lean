import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N72_2FinLegFol
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N62_4CorLau
import IGBlueprint.Lib.N64_4FinCrv
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N61_1U

/-!
# Node 72.7, `SwStep`: the curves

No probability. `N` is the chord after the change of target and scale, `C` the old chord. `HS a`: the half-line from `-a` to infinity, with infinity. `stop_pre`: if the parts of
`N` before the half-line are, after the change, beginnings of `C`, then also the part up to the half-line. `turn_of`: then each part of `C` which does not meet `[x, ∞)`
before its end is such a part. `rel_iff`: the relation with a fixed half-line and a fixed change, for the measurability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Acs

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_3Fin.Sup (map_clock through_map)

variable {A B C N : Curve} {F : SphereMap} {x c a k : ℝ}

/-- The half-line. -/
def HS (a : ℝ) : Set Sph := insert pole (realPt '' Iic (-a))

theorem pole_HS (a : ℝ) : pole ∈ HS a := mem_insert _ _

theorem pt_HS {z : ℂ} : pt z ∈ HS a ↔ z.im = 0 ∧ z.re ≤ -a := by
  constructor
  · rintro (h | ⟨y, hy, e⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have e1 : (y : ℂ) = z := OnePoint.coe_injective e
      rw [← e1]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hy⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨z.re, h2, congrArg pt (Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h1]))⟩

theorem HS_closed (a : ℝ) : IsClosed (HS a) := by
  refine (OnePoint.isClosed_iff_of_mem (pole_HS a)).2 ?_
  have e : (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' HS a = {z : ℂ | z.im = 0} ∩ {z | z.re ≤ -a} := by ext z; exact pt_HS
  rw [e]
  exact (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le Complex.continuous_re continuous_const)

theorem HS_dil (hk : 0 < k) (q : Sph) : q ∈ HS a ↔ dilation k q ∈ HS (k * a) := by
  cases q using OnePoint.rec with
  | infty => exact ⟨fun _ => pole_HS _, fun _ => pole_HS _⟩
  | coe z =>
    show pt z ∈ _ ↔ pt ((k : ℂ) * z) ∈ _
    rw [pt_HS, pt_HS, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
    refine and_congr ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left hk.ne'⟩ ?_
    rw [← mul_neg, mul_le_mul_iff_right₀ hk]

theorem through_dil (hk : 0 < k) (Y : Curve) (a : ℝ) : (Y.map (dilation k)).through (HS (k * a)) = (Y.through (HS a)).map (dilation k) :=
  through_map (K := univ) (E := univ) (N61_1.continuous_dilation hk.ne').continuousOn (subset_univ _) (HS_closed _) (HS_closed _) (fun q _ => HS_dil hk q) (subset_univ _)

/-! ### Beginnings -/

theorem pre_map (hF : Continuous F) (h : A.Prefix B) : (A.map F).Prefix (B.map F) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨φ, -, h2, -, -, -, h6⟩ := map_clock (c := B) hF.continuousOn
  exact ⟨φ t, h2 ht, (h6 t ht).symm⟩

theorem part_map (hF : Continuous F) (Y : Curve) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∃ s' ∈ Icc (0 : ℝ) 1, (Y.map F).part 0 s = (Y.part 0 s').map F := by
  obtain ⟨φ, -, -, -, h4, -, h6⟩ := map_clock (c := Y) hF.continuousOn
  obtain ⟨s', hs', rfl⟩ := h4 s hs
  exact ⟨s', hs', (h6 s' hs').symm⟩

theorem map_end (hF : Continuous F) (Y : Curve) : (Y.map F).run 1 = F (Y.run 1) := by
  obtain ⟨φ, -, -, h3, -, h5, -⟩ := map_clock (c := Y) hF.continuousOn
  have := h5 1 ⟨zero_le_one, le_rfl⟩
  rwa [h3] at this

/-- The change of target and scale. -/
def S (x c : ℝ) : SphereMap := targetMap x ∘ dilation c

theorem S_cont (hx : 0 < x) (hc : 0 < c) : Continuous (S x c) := (N33_1Fin.continuous_targetMap hx.ne').comp (N61_1.continuous_dilation hc.ne')

/-- **Up to the half-line.** -/
theorem stop_pre (hx : 0 < x) (h0 : N.run 0 = pt 0)
    (h : ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, N.run t ≠ pole ∧ ∀ y : ℝ, N.run t = realPt y → 0 < x * (y + x)) → ((N.part 0 T).map (targetMap x)).Prefix C) :
    ((N.through (HS x)).map (targetMap x)).Prefix C := by
  set T := N.firstTime (HS x) with hT
  have hTI := N64_4Fin.firstTime_mem N (HS x)
  have hpos : 0 < T := N62_4Cor.firstTime_pos (HS_closed x) (by rw [h0, pt_HS]; rintro ⟨-, h2⟩; simp at h2; linarith)
  have hcl : IsClosed {t : ℝ | ((N.part 0 t).map (targetMap x)).Prefix C} :=
    (N72_2Fin.Leg.isClosed_prefix C).preimage ((N17_2Chart.continuous_mapCurve (N33_1Fin.continuous_targetMap hx.ne')).comp (N5_4.continuous_prefix N))
  have hsub : Ico 0 T ⊆ {t : ℝ | ((N.part 0 t).map (targetMap x)).Prefix C} := fun t ht => by
    refine h t ⟨ht.1, ht.2.le.trans hTI.2⟩ fun u hu => ?_
    have h1 : N.run u ∉ HS x := fun h2 => absurd (N64_4Fin.firstTime_le ⟨hu.1, hu.2.trans (ht.2.le.trans hTI.2)⟩ h2) (not_le.2 (hu.2.trans_lt ht.2))
    refine ⟨fun e => h1 (e ▸ pole_HS x), fun y e => mul_pos hx ?_⟩
    by_contra h2
    exact h1 (Or.inr ⟨y, by show y ≤ -x; linarith, e.symm⟩)
  have h1 := closure_minimal hsub hcl
  rw [closure_Ico hpos.ne] at h1
  exact h1 ⟨hpos.le, le_rfl⟩

/-- The image of the half-line. -/
theorem S_HS (hx : 0 < x) (hc : 0 < c) {q : Sph} (hq : q ∈ HS (x / c)) : S x c q = pole ∨ ∃ y : ℝ, x ≤ y ∧ S x c q = realPt y := by
  rcases hq with rfl | ⟨r, hr, rfl⟩
  · exact Or.inr ⟨x, le_rfl, rfl⟩
  · have h1 : c * r ≤ -x := by
      have h2 : r ≤ -(x / c) := hr
      have := mul_le_mul_of_nonneg_left h2 hc.le
      rwa [mul_neg, mul_div_cancel₀ _ hc.ne'] at this
    have e : S x c (realPt r) = if ((c : ℂ) * r) = -x then pole else pt (x * (c * r) / (x + c * r)) := rfl
    rw [e]
    split_ifs with h2
    · exact Or.inl rfl
    · have h3 : c * r ≠ -x := fun h => h2 (by exact_mod_cast h)
      have h4 : x + c * r < 0 := by have := lt_of_le_of_ne h1 h3; linarith
      refine Or.inr ⟨x * (c * r) / (x + c * r), ?_, by unfold realPt; push_cast; rfl⟩
      rw [le_div_iff_of_neg h4]; nlinarith

/-- **The parts of the old chord.** -/
theorem turn_of (hx : 0 < x) (hc : 0 < c) (h1 : N.run 1 = pole) (h : ((N.through (HS (x / c))).map (S x c)).Prefix C) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hC : ∀ t ∈ Ico 0 σ, C.run t ≠ pole ∧ ∀ u : ℝ, C.run t = realPt u → u < x) : ∃ σ' ∈ Icc (0 : ℝ) 1, C.part 0 σ = (N.part 0 σ').map (S x c) := by
  have hS := S_cont hx hc
  obtain ⟨u, hu, e⟩ := h
  set T := N.firstTime (HS (x / c)) with hT
  have hTI := N64_4Fin.firstTime_mem N (HS (x / c))
  have hhit : N.run T ∈ HS (x / c) := N64_4Fin.firstTime_run (HS_closed _) ⟨zero_le_one, le_rfl⟩ (h1 ▸ pole_HS _)
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 : C.run u = S x c (N.run T) := by
    have h2 := congrArg (fun Y : Curve => Y.run 1) e
    have h3 : (C.part 0 u).run 1 = ((N.part 0 T).map (S x c)).run 1 := h2
    rwa [N48_3Fin.part_run _ hu one, map_end hS, N48_3Fin.part_run _ hTI one, mul_one, mul_one] at h3
  have hle : σ ≤ u := by
    by_contra h2
    obtain ⟨a1, a2⟩ := hC u ⟨hu.1, not_le.1 h2⟩
    rw [e1] at a1 a2
    rcases S_HS hx hc hhit with h3 | ⟨y, hy, h3⟩
    · exact a1 h3
    · exact absurd (a2 y h3) (not_lt.2 hy)
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨T, hTI, e⟩
  · have hu0 : 0 < u := hσ.1.trans_lt hlt
    have hs : σ / u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hσ.1 hu0.le, (div_le_one hu0).2 hle⟩
    have e2 : C.part 0 σ = ((N.part 0 T).map (S x c)).part 0 (σ / u) := by
      have e' : C.part 0 u = (N.part 0 T).map (S x c) := e
      rw [← e', N1_1.part_part C hu hs, mul_div_cancel₀ _ hu0.ne']
    obtain ⟨s', hs', e3⟩ := part_map hS (N.part 0 T) hs
    refine ⟨T * s', unitInterval.mul_mem hTI hs', ?_⟩
    rw [e2, e3, N1_1.part_part N hTI hs']

/-! ### The fixed half-line -/

theorem S_one (hx : 0 < x) (q : Sph) : targetMap 1 (dilation (c / x) q) = dilation x⁻¹ (S x c q) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  cases q using OnePoint.rec with
  | infty =>
    show realPt 1 = pt (((x⁻¹ : ℝ) : ℂ) * (x : ℂ))
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hx.ne']; rfl
  | coe z =>
    show (if ((c / x : ℝ) : ℂ) * z = -((1 : ℝ) : ℂ) then pole else pt (((1 : ℝ) : ℂ) * (((c / x : ℝ) : ℂ) * z) / (((1 : ℝ) : ℂ) + ((c / x : ℝ) : ℂ) * z))) =
      dilation x⁻¹ (if (c : ℂ) * z = -x then pole else pt (x * (c * z) / (x + c * z)))
    have hiff : ((c / x : ℝ) : ℂ) * z = -((1 : ℝ) : ℂ) ↔ (c : ℂ) * z = -x := by
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hx']
      constructor <;> intro h <;> linear_combination h
    by_cases h : (c : ℂ) * z = -x
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; rfl
    · rw [ite_eq_right fun h' => h (hiff.1 h'), ite_eq_right h]
      show _ = pt (((x⁻¹ : ℝ) : ℂ) * _)
      have h2 : (x : ℂ) + c * z ≠ 0 := fun h' => h (by linear_combination h')
      have h3 : (1 : ℂ) + c / x * z ≠ 0 := fun h' => h2 (by field_simp at h'; linear_combination h')
      congr 1
      push_cast
      field_simp

theorem dil_back (hk : 0 < k) (Y : Curve) : (Y.map (dilation k⁻¹)).map (dilation k) = Y := by
  have h1 := N61_1.continuous_dilation (inv_ne_zero hk.ne')
  have h2 := N61_1.continuous_dilation hk.ne'
  rw [N67_1Fin.map_map' h1.continuousOn h2.continuousOn]
  have e : dilation k ∘ dilation k⁻¹ = id := funext fun q => by
    cases q using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((k : ℂ) * (((k⁻¹ : ℝ) : ℂ) * z)) = pt z
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hk.ne', Complex.ofReal_one, one_mul]
  rw [e]; exact N62_7Fin.ofFun_run Y

/-- **The relation with a fixed half-line and a fixed change.** -/
theorem rel_iff (hx : 0 < x) (hc : 0 < c) : (((N.map (dilation (c / x))).through (HS 1)).map (targetMap 1)).Prefix (C.map (dilation x⁻¹)) ↔
    ((N.through (HS (x / c))).map (S x c)).Prefix C := by
  have hk : 0 < c / x := div_pos hc hx
  have d1 := N61_1.continuous_dilation hk.ne'
  have d2 := N61_1.continuous_dilation (inv_ne_zero hx.ne')
  have hS := S_cont hx hc
  have e1 : (N.map (dilation (c / x))).through (HS 1) = (N.through (HS (x / c))).map (dilation (c / x)) := by
    rw [← through_dil hk, show c / x * (x / c) = 1 by field_simp]
  have e2 : ((N.map (dilation (c / x))).through (HS 1)).map (targetMap 1) = ((N.through (HS (x / c))).map (S x c)).map (dilation x⁻¹) := by
    rw [e1, N67_1Fin.map_map' d1.continuousOn (N33_1Fin.continuous_targetMap one_ne_zero).continuousOn, N67_1Fin.map_map' hS.continuousOn d2.continuousOn]
    congr 1; funext q; exact S_one hx q
  rw [e2]
  refine ⟨fun h => ?_, fun h => pre_map d2 h⟩
  have h1 := pre_map (N61_1.continuous_dilation hx.ne') h
  rwa [dil_back hx, dil_back hx] at h1

/-- **After the scale.** -/
theorem scl (hx : 0 < x) (hc : 0 < c) (h : ((N.through (HS x)).map (targetMap x)).Prefix C) :
    (((N.map (dilation c⁻¹)).through (HS (x / c))).map (S x c)).Prefix C := by
  have hk := inv_pos.2 hc
  have d1 := N61_1.continuous_dilation hk.ne'
  rw [show x / c = c⁻¹ * x by rw [div_eq_inv_mul], through_dil hk]
  have e : ((N.through (HS x)).map (dilation c⁻¹)).map (S x c) = (N.through (HS x)).map (targetMap x) := by
    have h1 := dil_back hc (N.through (HS x))
    have h2 := N67_1Fin.map_map' (c := (N.through (HS x)).map (dilation c⁻¹)) (N61_1.continuous_dilation hc.ne').continuousOn
      (N33_1Fin.continuous_targetMap hx.ne').continuousOn
    rw [h1] at h2; exact h2.symm
  rw [e]; exact h

end IGBlueprint.Lib.N72_7Fin.Acs
