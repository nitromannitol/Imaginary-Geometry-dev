import IGBlueprint.Lib.N36_2FinGapB
import IGBlueprint.Lib.N36_2FinAsmA
import IGBlueprint.Lib.N33_1FinIChr
import IGBlueprint.Lib.N20_1Rotate

/-!
# Node 36.2, step `RuleStep`

`lvl_dom`: the later levels of the chain are the domains of the radial flow of its driver. `Match.dom`: the same for the radial target,
in the coordinates of the disk. `ruleStep : RuleStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N33_1Fin (dh hd)

variable {K k : ℝ} {u z y : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {e : Inward} {i m n : ℕ} {t s σ : ℝ} {l : Lens} {g : HField}

theorem dom_zero {W : Angle} (hW : Continuous W) {ζ : ℂ} (hζ : ζ ∈ D) : ζ ∈ radialDomain W 0 := by
  obtain ⟨τ, hτ, h⟩ := survive_short (norm_nonneg ζ) (mem_ball_zero_iff.1 hζ)
  exact h W hW ζ le_rfl 0 hτ.le

/-- **The later levels are the domains of the radial flow.** -/
theorem Lev.lvl_dom (H : Lev c u e) (s : ℝ) (t : ℝ≥0) {ζ : ℂ} (hζ : ζ ∈ D) :
    localCoord (e.f s) ζ ∈ points (e.U (s+t)) ↔ ζ ∈ radialDomain (e.future s 0).W t := by
  set W : Angle := (e.future s 0).W with hW
  have hWc : Continuous W := by
    have h1 : Continuous e.w := continuousOn_univ.1 H.ode.1
    show Continuous fun t : ℝ≥0 => e.w (s + (t : ℝ)) + ((0:ℤ):ℝ)*fullTurn
    fun_prop
  rcases eq_zero_or_pos t with rfl | ht
  · refine ⟨fun _ => dom_zero hWc hζ, fun _ => ?_⟩
    rw [NNReal.coe_zero, add_zero]
    exact (chart_val (H.disk s) hζ).1
  have hst : s < s + t := lt_add_of_pos_right _ ht
  have h0 : (s + t - s).toNNReal = t := by rw [add_sub_cancel_left, Real.toNNReal_coe]
  have hfl := H.flow s (s+t) hst
  rw [h0] at hfl
  constructor
  · intro h
    obtain ⟨_, ⟨x, hx, rfl⟩, e1⟩ := (H.disk (s+t)).1.2.2.1.surjOn (show pt _ ∈ onSphere (e.U (s+t)) from ⟨_, h, rfl⟩)
    have e2 : localCoord (e.f (s+t)) x = localCoord (e.f s) ζ := by
      have := (chart_val (H.disk (s+t)) hx).2
      exact OnePoint.coe_injective (this.symm.trans e1)
    have h2 := (radialInv_spec (W := W) (T := t) (hWc.comp continuous_real_toNNReal).continuousOn hx).1
    rw [hfl x hx] at e2
    have h3 : radialInv W t x ∈ D := RadSew.radialDomain_subset_D h2
    rw [← chart_inj (H.disk s) h3 hζ e2]
    exact h2
  · intro h
    have h4 := radialMap_mem h
    have h5 := hfl _ h4
    have h6 : (e.future s 0).inv t (radialMap W t ζ) = ζ := radialInv_radialMap h
    rw [h6] at h5
    rw [← h5]
    exact (chart_val (H.disk (s+t)) h4).1

/-- **The domains of the radial target** in the coordinates of the disk. -/
theorem Match.dom (H : Lev c u e) (M : Match K e s z u y l g) (t : ℝ≥0) {ζ w : ℂ} (hζ : ζ ∈ D)
    (hw : l.chartAt z (diskToHalf y (pt ζ)) = pt w) :
    w - u ∈ points (e.U (s+t)) ↔ ζ ∈ (radialTarget K .bare y g).dom t := by
  obtain ⟨κ, h1, h2⟩ := M
  have hζ' : ζ * cis (-κ) ∈ D := by
    refine mem_ball_zero_iff.2 ?_
    rw [norm_mul, norm_cis, mul_one]; exact mem_ball_zero_iff.1 hζ
  have e1 : w - u = localCoord (e.f s) (ζ * cis (-κ)) := by
    have := OnePoint.coe_injective (hw.symm.trans (h2 ζ hζ))
    rw [this, add_sub_cancel_left]
  have e2 : (radialTarget K .bare y g).W = fun r => κ + (e.future s 0).W r := funext fun r => by
    rw [(h1 r).1]
    show _ = κ + (e.w (s + r) + ((0:ℤ):ℝ)*fullTurn)
    push_cast; ring
  rw [e1, H.lvl_dom s t hζ']
  show _ ↔ ζ ∈ radialDomain (radialTarget K .bare y g).W t
  rw [e2, N20_1.radialDomain_rotate]
  have h3 : cis κ * cis (-κ) = 1 := by rw [cis_mul_cis, add_neg_cancel]; simp [cis]
  constructor
  · intro h
    exact ⟨_, h, by show cis κ * (ζ * cis (-κ)) = ζ; linear_combination ζ * h3⟩
  · rintro ⟨ζ', h, rfl⟩
    show cis κ * ζ' * cis (-κ) ∈ _
    rwa [show cis κ * ζ' * cis (-κ) = ζ' by linear_combination ζ' * h3]

/-- The coordinate in the disk of a point of the half-plane. -/
theorem exists_hd {y' : ℂ} (hy : y ∈ H) (hy' : y' ∈ H) : ∃ ζ ∈ D, diskToHalf y (pt ζ) = pt y' ∧
    ∀ ζ' ∈ D, diskToHalf y (pt ζ') = pt y' → ζ' = ζ := by
  have hne := N33_1Fin.sub_star_ne' hy (subset_closure hy')
  refine ⟨hd y y', N33_1Fin.hd_mem hy hy', ?_, fun ζ' hζ' h => ?_⟩
  · have h1 := N33_1Fin.one_sub_ne (N33_1Fin.hd_mem hy hy')
    rw [N33_1Fin.diskToHalf_pt (fun h => h1 (by rw [h, sub_self])), N33_1Fin.dh_hd hy hne]
  · have h1 := N33_1Fin.one_sub_ne hζ'
    rw [N33_1Fin.diskToHalf_pt (fun h => h1 (by rw [h, sub_self]))] at h
    rw [← OnePoint.coe_injective h, N33_1Fin.hd_dh hy h1]

theorem Match.cont (H : Lev c u e) (M : Match K e s z u y l g) : Continuous (radialTarget K .bare y g).W := by
  obtain ⟨κ, h1, -⟩ := M
  have e2 : (radialTarget K .bare y g).W = fun r : ℝ≥0 => e.w (s + r) + κ := funext fun r => (h1 r).1
  rw [e2]
  have h1 : Continuous e.w := continuousOn_univ.1 H.ode.1
  fun_prop

/-- **The order rule at a pair of marks.** -/
theorem ruleStep : RuleStep := by
  intro K k u q L R c e X hK hk hS G C i m l y y' g hi hl hy hy' hmu M
  have H := C.lev hS G
  have hfl : flowing k := hk ▸ flw hK
  refine (gapStep k u q L R c e X hfl hS G C m hmu).trans ?_
  show (Sep e u (q m)).Nonempty ∧ e.w (sInf (Sep e u (q m))) - e.v (sInf (Sep e u (q m))) ∈ Ioo 0 fullTurn ↔ _
  set s := e.A (c.through (q i)) with hs
  set r := radialTarget K .bare y g with hr
  obtain ⟨ζ, hζ, hζy, hζu⟩ := exists_hd hy.1 hy'.1
  have hd := fun t => M.dom H t hζ (hζy ▸ hy'.2)
  -- the levels of separation
  have hSe : Sep e u (q m) = (fun t : ℝ≥0 => s + t) '' {t | ζ ∉ r.dom t} := by
    ext σ
    constructor
    · intro hσ
      have h1 : s ≤ σ := by
        by_contra hn
        have h2 := H.sep_up hσ (not_le.1 hn).le
        have h3 := (hd 0).2 (dom_zero (M.cont H) hζ)
        rw [NNReal.coe_zero, add_zero] at h3
        exact h2 h3
      refine ⟨⟨σ - s, sub_nonneg.2 h1⟩, fun h => ?_, by show s + (σ - s) = σ; ring⟩
      have h2 := (hd _).2 h
      have h3 : s + ((⟨σ - s, sub_nonneg.2 h1⟩ : ℝ≥0) : ℝ) = σ := by show s + (σ - s) = σ; ring
      exact hσ (h3 ▸ h2)
    · rintro ⟨t, ht, rfl⟩
      exact fun h => ht ((hd t).1 h)
  have hsw : (Sep e u (q m)).Nonempty → sInf (Sep e u (q m)) = s + (swl r ζ : ℝ) := fun hn => by
    obtain ⟨h1, h2⟩ := H.sep hn
    obtain ⟨t₀, h3, h4⟩ : sInf (Sep e u (q m)) ∈ (fun t : ℝ≥0 => s + t) '' {t | ζ ∉ r.dom t} := by rw [← hSe]; exact h1
    have h4 : s + (t₀ : ℝ) = sInf (Sep e u (q m)) := h4
    have h5 : IsLeast {t | ζ ∉ r.dom t} t₀ := ⟨h3, fun t ht => by
      by_contra hlt
      refine h2 (s + t) ?_ (by rw [hSe]; exact ⟨t, ht, rfl⟩)
      rw [← h4]
      exact add_lt_add_right (NNReal.coe_lt_coe.2 (not_le.1 hlt)) s⟩
    rw [← h4]
    show _ = s + ((sInf {t | ζ ∉ r.dom t} : ℝ≥0) : ℝ)
    rw [h5.csInf_eq]
  have hgap : ∀ t : ℝ≥0, r.V 1 t - r.W t = 2*π - (e.w (s+t) - e.v (s+t)) := fun t => by
    obtain ⟨κ, h1, -⟩ := M
    rw [(h1 t).1, (h1 t).2]; ring
  have hio : ∀ x : ℝ, x ∈ Ioo 0 fullTurn ↔ 2*π - x ∈ Ioo 0 (2*π) := fun x => by
    unfold fullTurn
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨hn, h1⟩
    have hn' := hn
    rw [hSe] at hn'
    obtain ⟨-, t, ht, -⟩ := hn'
    refine ⟨ζ, hζ, hζy, ⟨t, ht⟩, ?_⟩
    show r.V 1 (swl r ζ) - r.W (swl r ζ) ∈ _
    rw [hgap, ← hsw hn, ← hio]; exact h1
  · rintro ⟨ζ', hζ', h1, ⟨t, ht⟩, h2⟩
    have h3 := hζu ζ' hζ' h1
    subst h3
    have hn : (Sep e u (q m)).Nonempty := by rw [hSe]; exact ⟨_, t, ht, rfl⟩
    refine ⟨hn, ?_⟩
    rw [hio, hsw hn, ← hgap]; exact h2

end IGBlueprint.Lib.N36_2Fin
