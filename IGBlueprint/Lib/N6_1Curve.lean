import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N61_1U

/-!
# Node 6.1: the stopped path only sees the trace up to the first entry

* `ofRaw_compRaw`: a raw curve composed with a continuous nondecreasing surjection of `[0, 1]` is
  the same curve (the reparametrizations `(1 − ε) ψ + ε id` are increasing homeomorphisms).
* `through_ofRaw`: if a raw curve `p` avoids `U` before `τ` and is in `U` at `τ` (or `τ = 1`), the
  curve stopped on first reaching `U` is `p` run up to `τ` (with the constant-clock representative
  `q p` of `p`, `q ∘ Φ = p`, the first time of the representative is `Φ τ`).
* `path_through_eq`: two stages whose traces agree up to the first visit of `U` by the first one
  have the same stopped path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.PathMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Reparametrization by a nondecreasing surjection -/

/-- The raw curve `u ↦ f (ψ u)`. -/
def compRaw (f : RawCurve) {ψ : I → I} (hψ : Continuous ψ) : RawCurve :=
  ⟨fun u => f (ψ u), f.continuous.comp hψ⟩

/-- The increasing reparametrization `(1 − ε) ψ + ε id`. -/
def mixψ (ψ : I → I) (ε : ℝ) (u : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - ε) * (ψ u : ℝ) + ε * u)

theorem mixψ_coe {ψ : I → I} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u : I) :
    (mixψ ψ ε u : ℝ) = (1 - ε) * (ψ u : ℝ) + ε * u := by
  unfold mixψ
  rw [Set.projIcc_of_mem]
  have a0 := (ψ u).2.1
  have a1 := (ψ u).2.2
  have b0 := u.2.1
  have b1 := u.2.2
  constructor <;> nlinarith

theorem ofRaw_compRaw {f : RawCurve} {ψ : I → I} (hψ : Continuous ψ) (hm : Monotone ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) : Curve.ofRaw (compRaw f hψ) = Curve.ofRaw f := by
  apply Quot.sound
  show matchCost (compRaw f hψ) f = 0
  refine le_antisymm (le_of_forall_pos_le_add fun r hr => ?_) (matchCost_nonneg _ _)
  obtain ⟨η, hη, h⟩ := unif f hr
  set ε := min (η / 2) 1 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hsm : StrictMono (mixψ ψ ε) := by
    intro a b hab
    rw [I_lt, mixψ_coe hε0.le hε1, mixψ_coe hε0.le hε1]
    have h2 : (ψ a : ℝ) ≤ ψ b := hm hab.le
    have h3 : (a : ℝ) < b := hab
    nlinarith
  have hsurj : Function.Surjective (mixψ ψ ε) := by
    refine surj_of (continuous_projIcc.comp ?_) ?_ ?_
    · exact (continuous_const.mul (continuous_subtype_val.comp hψ)).add
        (continuous_const.mul continuous_subtype_val)
    · apply Subtype.ext
      rw [mixψ_coe hε0.le hε1, h0]
      simp
    · apply Subtype.ext
      rw [mixψ_coe hε0.le hε1, h1]
      simp
  let e : I ≃o I := StrictMono.orderIsoOfSurjective (mixψ ψ ε) hsm hsurj
  have he : ∀ u, e u = mixψ ψ ε u := fun u =>
    congrFun (StrictMono.coe_orderIsoOfSurjective (mixψ ψ ε) hsm hsurj) u
  refine (matchCost_le_mc _ _ e).trans ((mc_le _ _ _ fun u => ?_).trans
    (le_of_eq (zero_add r).symm))
  show sdist (f (ψ u)) (f (e u)) ≤ r
  rw [he]
  refine (h _ _ ?_).le
  rw [mixψ_coe hε0.le hε1]
  have a0 := (ψ u).2.1
  have a1 := (ψ u).2.2
  have b0 := u.2.1
  have b1 := u.2.2
  have hεη : ε ≤ η / 2 := min_le_left _ _
  rw [abs_lt]
  constructor <;> nlinarith

/-! ### The first time and the stopped curve -/

theorem firstTime_eq_of {c : Curve} {U : Set Sph} {τ : I} (h1 : ∀ w : I, w < τ → c.rep w ∉ U)
    (h2 : c.rep τ ∈ U ∨ τ = 1) : c.firstTime U = τ := by
  unfold Curve.firstTime
  apply le_antisymm
  · rcases h2 with h2 | h2
    · exact csInf_le (N6_1C.bdd_first c U)
        (mem_insert_of_mem _ ⟨τ.2, by rw [N1_2.run_eq_rep]; exact h2⟩)
    · rw [h2]; exact csInf_le (N6_1C.bdd_first c U) (mem_insert _ _)
  · refine le_csInf ⟨1, mem_insert _ _⟩ fun t ht => ?_
    rcases ht with rfl | ⟨htI, hrun⟩
    · exact τ.2.2
    · by_contra hlt
      push Not at hlt
      rw [N61_1.run_of_mem htI] at hrun
      exact h1 ⟨t, htI⟩ hlt hrun

theorem tmul_le (τ s : I) : N6_1C.tmul τ s ≤ τ := by
  show (τ : ℝ) * s ≤ τ
  exact mul_le_of_le_one_right τ.2.1 s.2.2

/-- **The stopped curve of a raw curve** run up to its first visit `τ`. -/
theorem through_ofRaw (p : RawCurve) {U : Set Sph} {τ : I} (h1 : ∀ u : I, u < τ → p u ∉ U)
    (h2 : p τ ∈ U ∨ τ = 1) :
    (Curve.ofRaw p).through U = Curve.ofRaw (N6_1C.cut.curry (p, τ)) := by
  set c := Curve.ofRaw p with hc
  rw [N6_1C.through_eq]
  rcases (clock_nonneg p 1).lt_or_eq with hL | hL
  · have hrep : c.rep = q p hL := N1_1.rep_ofRaw hL
    have hτc : c.firstTime U = Phi p τ := by
      apply firstTime_eq_of
      · intro w hw
        obtain ⟨u, rfl⟩ := Phi_surj p hL w
        have hu : u < τ := by
          by_contra hu
          push Not at hu
          exact not_le.2 hw (Phi_mono p hu)
        rw [hrep, q_Phi]
        exact h1 u hu
      · rcases h2 with h2 | h2
        · left; rw [hrep, q_Phi]; exact h2
        · right; rw [h2, Phi_one p hL]
    have htau : N6_1C.tau c U = Phi p τ := Subtype.ext hτc
    rw [htau, hrep]
    have hle : ∀ s : I, Phi p (N6_1C.tmul τ s) ≤ Phi p τ := fun s => Phi_mono p (tmul_le τ s)
    rcases eq_or_lt_of_le (Phi p τ).2.1 with h0 | hpos
    · congr 1
      ext s
      show q p hL (N6_1C.tmul (Phi p τ) s) = p (N6_1C.tmul τ s)
      have e1 : N6_1C.tmul (Phi p τ) s = Phi p (N6_1C.tmul τ s) := by
        apply Subtype.ext
        show (Phi p τ : ℝ) * s = Phi p (N6_1C.tmul τ s)
        have a := hle s
        have b := (Phi p (N6_1C.tmul τ s)).2.1
        rw [← h0, zero_mul]
        exact le_antisymm b (by rw [h0]; exact a)
      rw [e1, q_Phi]
    · set ψ : I → I := fun s => ⟨(Phi p (N6_1C.tmul τ s) : ℝ) / Phi p τ,
        div_nonneg (Phi p _).2.1 hpos.le, (div_le_one hpos).2 (hle s)⟩ with hψdef
      have hψc : Continuous ψ := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.div_const ?_ _
        exact continuous_subtype_val.comp ((Phi_continuous p).comp
          ((continuous_const.mul continuous_subtype_val).subtype_mk _))
      have hψm : Monotone ψ := by
        intro s s' hss
        show (Phi p (N6_1C.tmul τ s) : ℝ) / Phi p τ ≤ (Phi p (N6_1C.tmul τ s') : ℝ) / Phi p τ
        refine div_le_div_of_nonneg_right ?_ hpos.le
        exact Phi_mono p (show (τ : ℝ) * s ≤ τ * s' from
          mul_le_mul_of_nonneg_left hss τ.2.1)
      have hψ0 : ψ 0 = 0 := by
        apply Subtype.ext
        show (Phi p (N6_1C.tmul τ 0) : ℝ) / Phi p τ = 0
        have : N6_1C.tmul τ 0 = 0 := Subtype.ext (by show (τ : ℝ) * 0 = 0; ring)
        rw [this, Phi_zero p hL]
        simp
      have hψ1 : ψ 1 = 1 := by
        apply Subtype.ext
        show (Phi p (N6_1C.tmul τ 1) : ℝ) / Phi p τ = 1
        have : N6_1C.tmul τ 1 = τ := Subtype.ext (by show (τ : ℝ) * 1 = τ; ring)
        rw [this, div_self hpos.ne']
      have hcomp : compRaw (N6_1C.cut.curry (q p hL, Phi p τ)) hψc = N6_1C.cut.curry (p, τ) := by
        ext s
        show q p hL (N6_1C.tmul (Phi p τ) (ψ s)) = p (N6_1C.tmul τ s)
        have e1 : N6_1C.tmul (Phi p τ) (ψ s) = Phi p (N6_1C.tmul τ s) := by
          apply Subtype.ext
          show (Phi p τ : ℝ) * ((Phi p (N6_1C.tmul τ s) : ℝ) / Phi p τ) = Phi p (N6_1C.tmul τ s)
          field_simp
        rw [e1, q_Phi]
      rw [← hcomp, ofRaw_compRaw hψc hψm hψ0 hψ1]
  · have hc0 : ∀ t : I, Curve.clock p t = 0 := fun t =>
      le_antisymm (hL ▸ clock_mono p (I_le.2 t.2.2)) (clock_nonneg p t)
    have hpc : ∀ t : I, p t = p 0 := fun t =>
      (eq_of_clock_eq p (I_le.2 t.2.1) (by rw [hc0, hc0])).symm
    have hm : matchCost c.rep p = 0 := by
      have h := N1_2.ofRaw_rep (hasRep c)
      exact matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h)
    have hrc : ∀ t : I, c.rep t = p 0 := fun t => by
      have hr := N61_1.range_rep_eq hm
      obtain ⟨u, hu⟩ : c.rep t ∈ range (p : I → Sph) := hr ▸ mem_range_self t
      rw [← hu, hpc]
    congr 1
    ext s
    show c.rep _ = p _
    rw [hrc]
    exact (hpc _).symm

/-! ### Stages -/

theorem fromTime_lt (a : Stage) {u : ℝ} (hu : u < 1) :
    a.fromTime u = pt (a.η (u / (1 - u)).toNNReal) := by
  simp [Stage.fromTime, hu]

/-- **Two stages whose traces agree up to the first visit of `U` have the same stopped path.** -/
theorem path_through_eq {a a' : Stage} (ha : a ∈ good) (ha' : a' ∈ good) {U : Set Sph}
    {s : ℝ≥0} (hsU : pt (a.η s) ∈ U) (hbefore : ∀ r < s, pt (a.η r) ∉ U)
    (heq : ∀ r ≤ s, a'.η r = a.η r) : a.path.through U = a'.path.through U := by
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h1s : (0 : ℝ) < 1 + s := by linarith
  set τ : I := ⟨(s : ℝ) / (1 + s), div_nonneg hs0 h1s.le,
    (div_le_one h1s).2 (by linarith)⟩ with hτdef
  have hτ1 : (τ : ℝ) < 1 := by
    show (s : ℝ) / (1 + s) < 1
    rw [div_lt_one h1s]; linarith
  have htime : ∀ u : I, (u : ℝ) ≤ τ → (u : ℝ) < 1 ∧
      ((u : ℝ) / (1 - u)).toNNReal ≤ s := by
    intro u hu
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu hτ1
    refine ⟨hu1, ?_⟩
    rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by linarith)]
    have : (u : ℝ) ≤ s / (1 + s) := hu
    rw [le_div_iff₀ h1s] at this
    linarith
  have hτs : ((τ : ℝ) / (1 - τ)).toNNReal = s := by
    have e : (τ : ℝ) / (1 - τ) = s := by
      show (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s
      field_simp
      ring
    rw [e, Real.toNNReal_coe]
  have hraw : ∀ u : I, (u : ℝ) ≤ τ → raw a' u = raw a u := by
    intro u hu
    obtain ⟨hu1, hus⟩ := htime u hu
    rw [raw_apply, raw_apply, if_pos ha, if_pos ha', fromTime_lt a hu1, fromTime_lt a' hu1,
      heq _ hus]
  have hA : ∀ u : I, u < τ → raw a u ∉ U := by
    intro u hu
    obtain ⟨hu1, hus⟩ := htime u hu.le
    rw [raw_apply, if_pos ha, fromTime_lt a hu1]
    refine hbefore _ (lt_of_le_of_ne hus fun he => ?_)
    have : (u : ℝ) / (1 - u) = s := by
      rw [← he, Real.coe_toNNReal _ (div_nonneg u.2.1 (by linarith))]
    have hne : (1 : ℝ) - u ≠ 0 := by linarith
    rw [div_eq_iff hne] at this
    have hu' : (u : ℝ) = s / (1 + s) := by
      rw [eq_div_iff h1s.ne']
      linarith
    exact (ne_of_lt hu) (Subtype.ext hu')
  have hB : raw a τ ∈ U := by
    rw [raw_apply, if_pos ha, fromTime_lt a hτ1, hτs]
    exact hsU
  have hA' : ∀ u : I, u < τ → raw a' u ∉ U := fun u hu => by
    rw [hraw u hu.le]; exact hA u hu
  have hB' : raw a' τ ∈ U := by rw [hraw τ le_rfl]; exact hB
  rw [path_eq_raw ha, path_eq_raw ha', through_ofRaw _ hA (Or.inl hB),
    through_ofRaw _ hA' (Or.inl hB')]
  congr 1
  ext v
  show raw a (N6_1C.tmul τ v) = raw a' (N6_1C.tmul τ v)
  exact (hraw _ (tmul_le τ v)).symm

end IGBlueprint.Lib.N6_1
