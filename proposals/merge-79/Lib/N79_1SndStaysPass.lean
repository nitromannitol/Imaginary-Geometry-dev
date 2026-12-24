import IGBlueprint.Lib.N79_1SndXCover
import IGBlueprint.Lib.N79_1SndTailDeep
import InteractingSLE.Foundations.Topology.Schoenflies.Disc

/-!
# Line 2 passes through the point of the force mark before it enters the region of the grown cut

The point `x` of the force mark is on both arms of the inner edge of the old cut, seen from the grown piece.  So the two
boundaries of the set in which line 2 runs (the closed strip, between the ordering line 1 and its translate) touch at `x`.

A simple path from `-i∞` to `+i∞` meets that set only at `x`: each half is either a path in an outer side of one of the
two lines, or a path in the left half plane.  Line 2 starts on the left of this path and ends on its right, so it goes
through `x`.  Before that it is on the left.  The set of points of the strip which are read in the new region is
connected, it cannot cross from left to right inside the set between the two lines, and it has points near the landing
point of line 2.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Pass

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open InteractingSLE.Foundations.Schoenflies InteractingSLE.Foundations.ThetaCurve
open scoped Real Classical

/-! ### A point of a proper line is reached from each side by a simple path -/

theorem access {f : ℝ → ℂ} (hf : ProperLine f) {U W : Set ℂ} (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W)
    (hcov : U ∪ W = (range f)ᶜ) {w₀ z₀ x : ℂ} (hw₀ : w₀ ∈ W) (hz₀ : z₀ ∈ U)
    (hx : x ∈ range f) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = z₀ ∧ γ 1 = x ∧
      ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ U := by
  have hw₀L : ∀ t, f t ≠ w₀ := fun t h =>
    (show w₀ ∈ (range f)ᶜ from hcov ▸ Or.inr hw₀) ⟨t, h⟩
  have hz₀L : z₀ ∈ (range f)ᶜ := hcov ▸ Or.inl hz₀
  set g₁ : ℝ → ℂ := fun t => f (-t) with hg₁
  set g₂ : ℝ → ℂ := fun t => f t with hg₂
  have hg₁c : Continuous g₁ := hf.cont.comp continuous_neg
  have hg₁i : Tendsto (fun t => ‖g₁ t‖) atTop atTop := hf.tendsto_norm_atBot.comp tendsto_neg_atTop_atBot
  have hg₁j : InjOn g₁ (Ici 0) := fun a _ b _ h => neg_injective (hf.inj h)
  have hu := isArcFrom_arcOf (w₀ := w₀) hg₁c hg₁i hg₁j (fun t _ => hw₀L _)
  have hv := isArcFrom_arcOf (w₀ := w₀) (g := g₂) hf.cont hf.tendsto_norm_atTop (hf.inj.injOn) (fun t _ => hw₀L _)
  have e₁ : g₁ 0 = f 0 := by simp [hg₁]
  rw [e₁] at hu
  set u := arcOf w₀ g₁
  set v := arcOf w₀ g₂
  have huv : arc u ∩ arc v ⊆ {0, chart w₀ (f 0)} := by
    rintro ζ ⟨h1, h2⟩
    rcases mem_arc_arcOf h1 with h | ⟨a, ha, rfl⟩
    · exact Or.inl h
    rcases mem_arc_arcOf h2 with h | ⟨b, hb, hab⟩
    · exact Or.inl h
    rw [chart_inj] at hab
    have := hf.inj hab
    have ha0 : a = 0 := by linarith
    right
    simp [hg₁, ha0]
  set Γ := arc u ∪ arc v with hΓ
  have hJ := isJordanCurve_arc_union hu hv huv
  have hchart0 : ∀ z, chart w₀ z = 0 → z = w₀ := fun z h => chart_eq_zero_iff.1 h
  have hmemΓ : ∀ z, chart w₀ z ∈ Γ ↔ z = w₀ ∨ z ∈ range f := by
    intro z
    constructor
    · rintro (h | h)
      · rcases mem_arc_arcOf h with h0 | ⟨a, -, ha⟩
        · exact Or.inl (hchart0 _ h0)
        · exact Or.inr ⟨_, (chart_inj.1 ha).symm⟩
      · rcases mem_arc_arcOf h with h0 | ⟨a, -, ha⟩
        · exact Or.inl (hchart0 _ h0)
        · exact Or.inr ⟨_, (chart_inj.1 ha).symm⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · rw [show chart z z = 0 from chart_eq_zero_iff.2 rfl]
        exact Or.inl zero_mem_arc
      · rcases le_total t 0 with h | h
        · left
          have := chart_mem_arc (w₀ := w₀) (g := g₁) (t := -t) (by linarith)
          simpa [hg₁] using this
        · right
          exact chart_mem_arc (w₀ := w₀) (g := g₂) (t := t) h
  have h0Γ : (0 : ℂ) ∈ Γ := Or.inl zero_mem_arc
  have zw : z₀ ≠ w₀ := fun h => Set.disjoint_left.1 hd hz₀ (h ▸ hw₀)
  set p := chart w₀ z₀ with hp
  have hpΓ : p ∈ Γᶜ := fun h => by
    rcases (hmemΓ _).1 h with h | h
    · exact zw h
    · exact hz₀L h
  set C := connectedComponentIn Γᶜ p with hC
  have C0 : ∀ ζ ∈ C, ζ ≠ 0 := fun ζ hζ h => connectedComponentIn_subset _ _ hζ (h ▸ h0Γ)
  have hback : ∀ ζ : ℂ, chart w₀ (ζ⁻¹ + w₀) = ζ := fun ζ => chart_inv
  have CU : ∀ ζ ∈ C, ζ⁻¹ + w₀ ∈ U := by
    set E := (fun ζ : ℂ => ζ⁻¹ + w₀) '' C with hE
    have Ec : IsPreconnected E := isPreconnected_connectedComponentIn.image _ fun ζ hζ =>
      ((continuousAt_inv₀ (C0 ζ hζ)).add continuousAt_const).continuousWithinAt
    have Es : E ⊆ U ∪ W := by
      rw [hcov]
      rintro _ ⟨ζ, hζ, rfl⟩ h
      exact connectedComponentIn_subset _ _ hζ (hback ζ ▸ (hmemΓ _).2 (Or.inr h))
    have z₀E : z₀ ∈ E := by
      refine ⟨p, mem_connectedComponentIn hpΓ, ?_⟩
      show (z₀ - w₀)⁻¹⁻¹ + w₀ = z₀
      rw [inv_inv, sub_add_cancel]
    have : E ⊆ U := Ec.subset_left_of_subset_union hU hW hd Es ⟨z₀, z₀E, hz₀⟩
    exact fun ζ hζ => this ⟨ζ, hζ, rfl⟩
  have Cb : Bornology.IsBounded C := by
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hW w₀ hw₀
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := r⁻¹)).subset fun ζ hζ => ?_
    have h1 : ζ⁻¹ + w₀ ∉ ball w₀ r := fun h => Set.disjoint_left.1 hd (CU ζ hζ) (hr h)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_inv, not_lt] at h1
    rw [mem_closedBall, dist_zero_right]
    have pos : 0 < ‖ζ‖ := norm_pos_iff.2 (C0 ζ hζ)
    exact (le_inv_comm₀ r0 pos).1 h1
  obtain ⟨φ, φc, φi, -, φ0, φball, φsph⟩ := schoenflies_disc hJ hpΓ Cb
  have xΓ : chart w₀ x ∈ Γ := (hmemΓ x).2 (Or.inr hx)
  have xw : x ≠ w₀ := by
    obtain ⟨t, rfl⟩ := hx
    exact hw₀L t
  have xc : chart w₀ x ≠ 0 := fun h => xw (hchart0 _ h)
  obtain ⟨ξ, hξ, eξ⟩ : chart w₀ x ∈ φ '' sphere 0 1 := by
    rw [φsph]; exact xΓ
  have nξ : ‖ξ‖ = 1 := by simpa using hξ
  have ξ0 : ξ ≠ 0 := by
    intro h; rw [h, norm_zero] at nξ; exact zero_ne_one nξ
  set k : ℝ → ℂ := fun t => (t : ℂ) * ξ with hk
  have kn : ∀ t : ℝ, 0 ≤ t → ‖k t‖ = t := fun t ht => by
    rw [hk]; simp [nξ, abs_of_nonneg ht]
  have km : MapsTo k (Icc 0 1) (closedBall 0 1) := fun t ht => by
    rw [mem_closedBall, dist_zero_right, kn t ht.1]; exact ht.2
  have inC : ∀ t ∈ Ico (0 : ℝ) 1, φ (k t) ∈ C := fun t ht => by
    rw [hC, ← φball]
    refine mem_image_of_mem _ ?_
    rw [mem_ball, dist_zero_right, kn t ht.1]; exact ht.2
  have k1 : k 1 = ξ := by simp [hk]
  have ne0 : ∀ t ∈ Icc (0 : ℝ) 1, φ (k t) ≠ 0 := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    · exact C0 _ (inC t ⟨ht.1, h⟩)
    · rw [h, k1, eξ]; exact xc
  refine ⟨fun t => (φ (k t))⁻¹ + w₀, ?_, ?_, ?_, ?_, fun t ht => CU _ (inC t ht)⟩
  · have : ContinuousOn (fun t => φ (k t)) (Icc 0 1) :=
      φc.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn km
    exact (this.inv₀ ne0).add continuousOn_const
  · intro a ha b hb e
    have e1 : φ (k a) = φ (k b) := inv_injective (add_right_cancel e)
    have e2 : (a : ℂ) * ξ = (b : ℂ) * ξ := φi (km ha) (km hb) e1
    exact_mod_cast mul_right_cancel₀ ξ0 e2
  · show (φ (k 0))⁻¹ + w₀ = z₀
    have : k 0 = 0 := by simp [hk]
    rw [this, φ0, hp]
    show (z₀ - w₀)⁻¹⁻¹ + w₀ = z₀
    rw [inv_inv, sub_add_cancel]
  · show (φ (k 1))⁻¹ + w₀ = x
    rw [k1, eξ]
    show (x - w₀)⁻¹⁻¹ + w₀ = x
    rw [inv_inv, sub_add_cancel]

/-! ### The two halves of the path -/

/-- A simple path from `x` which stays in `D` after time `0` (run backwards) and goes to `σ Im = -∞` with bounded real
part. -/
def Exit (σ : ℝ) (D : Set ℂ) (x : ℂ) : Prop :=
  ∃ h : ℝ → ℂ, Continuous h ∧ InjOn h (Iic 0) ∧ h 0 = x ∧ (∀ t < 0, h t ∈ D) ∧
    (∃ C : ℝ, ∀ t ≤ 0, |(h t).re| ≤ C) ∧ Tendsto (fun t => σ * (h t).im) atBot atBot

theorem sign_sq {σ : ℝ} (h : σ = 1 ∨ σ = -1) : σ * σ = 1 := by rcases h with h | h <;> simp [h]

/-- Through the left half plane. -/
theorem exit_left {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {D : Set ℂ} {x : ℂ} (hx : x.re = 0)
    (hD : ∀ z : ℂ, z.re < 0 → σ * z.im ≤ σ * x.im → z ∈ D) : Exit σ D x := by
  have ss := sign_sq hσ
  set h : ℝ → ℂ := fun t => if t ≤ -1 then x - 1 + ((σ * (t + 1) : ℝ) : ℂ) * I else x + (t : ℂ) with hh
  have h1 : ∀ t ≤ (-1 : ℝ), (h t).re = -1 ∧ (h t).im = x.im + σ * (t + 1) := by
    intro t ht
    rw [hh]; simp only [if_pos ht]
    simp [hx]
  have h2 : ∀ t, ¬ t ≤ (-1 : ℝ) → (h t).re = t ∧ (h t).im = x.im := by
    intro t ht
    rw [hh]; simp only [if_neg ht]
    simp [hx]
  refine ⟨h, ?_, ?_, ?_, ?_, ⟨1, ?_⟩, ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => ?_
    subst ht
    norm_num [sub_eq_add_neg]
  · intro a _ b _ e
    have er : (h a).re = (h b).re := by rw [e]
    have ei : (h a).im = (h b).im := by rw [e]
    by_cases ha : a ≤ -1 <;> by_cases hb : b ≤ -1
    · rw [(h1 a ha).2, (h1 b hb).2] at ei
      have : σ * (a + 1) = σ * (b + 1) := by linarith
      have := congrArg (σ * ·) this
      simp only [← mul_assoc, ss, one_mul] at this
      linarith
    · rw [(h1 a ha).1, (h2 b hb).1] at er
      exact absurd (er ▸ le_refl (-1 : ℝ) : b ≤ -1) hb
    · rw [(h2 a ha).1, (h1 b hb).1] at er
      exact absurd (er.le : a ≤ -1) ha
    · rwa [(h2 a ha).1, (h2 b hb).1] at er
  · have : ¬ (0 : ℝ) ≤ -1 := by norm_num
    rw [hh]; simp only [if_neg this]; simp
  · intro t t0
    by_cases ht : t ≤ -1
    · refine hD _ (by rw [(h1 t ht).1]; norm_num) ?_
      rw [(h1 t ht).2, mul_add, ← mul_assoc, ss, one_mul]
      linarith
    · exact hD _ (by rw [(h2 t ht).1]; exact t0) (by rw [(h2 t ht).2])
  · intro t t0
    by_cases ht : t ≤ -1
    · rw [(h1 t ht).1]; norm_num
    · rw [(h2 t ht).1, abs_le]
      exact ⟨by linarith [not_le.1 ht], by linarith⟩
  · have : Tendsto (fun t : ℝ => σ * x.im + (t + 1)) atBot atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_atBot_add_const_right _ 1 tendsto_id)
    refine this.congr' ((eventually_le_atBot (-1 : ℝ)).mono fun t ht => ?_)
    show σ * x.im + (t + 1) = σ * (h t).im
    rw [(h1 t ht).2, mul_add, ← mul_assoc, ss, one_mul]

/-- Along a simple path in `D` to a vertical ray of `D`. -/
theorem exit_path {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {D : Set ℂ} {x z₀ : ℂ} {γ : ℝ → ℂ} (γc : ContinuousOn γ (Icc 0 1))
    (γi : InjOn γ (Icc 0 1)) (γ0 : γ 0 = z₀) (γ1 : γ 1 = x) (γD : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ D) (hx : x ∉ D)
    (ray : ∀ z : ℂ, z.re = z₀.re → σ * z.im ≤ σ * z₀.im → z ∈ D) : Exit σ D x := by
  have ss := sign_sq hσ
  set R : Set ℂ := {z | z.re = z₀.re ∧ σ * z.im ≤ σ * z₀.im} with hR
  have Rc : IsClosed R := (isClosed_eq continuous_re continuous_const).inter
    (isClosed_le (continuous_const.mul continuous_im) continuous_const)
  set S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' R with hS
  have Sc : IsClosed S := γc.preimage_isClosed_of_isClosed isClosed_Icc Rc
  have S0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by
    show γ 0 ∈ R
    rw [γ0]; exact ⟨rfl, le_rfl⟩⟩
  have Sb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set t₀ := sSup S with ht₀
  have t₀S : t₀ ∈ S := Sc.csSup_mem ⟨0, S0⟩ Sb
  have t₀1 : t₀ < 1 := by
    refine lt_of_le_of_ne t₀S.1.2 fun h => hx ?_
    have h2 : γ t₀ ∈ R := t₀S.2
    rw [h, γ1] at h2
    exact ray x h2.1 h2.2
  have t₀0 : 0 ≤ t₀ := t₀S.1.1
  set q := γ t₀ with hq
  have qR : q ∈ R := t₀S.2
  set g : ℝ → ℂ := fun t => γ (projIcc 0 1 zero_le_one t) with hg
  have gc : Continuous g := (γc.comp_continuous continuous_subtype_val fun y => y.2).comp continuous_projIcc
  have gI : ∀ t ∈ Icc (0 : ℝ) 1, g t = γ t := fun t ht => by
    show γ (projIcc 0 1 zero_le_one t) = γ t
    rw [projIcc_of_mem zero_le_one ht]
  set h : ℝ → ℂ := fun t => if t ≤ t₀ - 1 then q + ((σ * (t - (t₀ - 1)) : ℝ) : ℂ) * I else g (t + 1) with hh
  have h1 : ∀ t ≤ t₀ - 1, (h t).re = z₀.re ∧ (h t).im = q.im + σ * (t - (t₀ - 1)) := by
    intro t ht
    have qre : q.re = z₀.re := qR.1
    rw [hh]; simp only [if_pos ht]
    simp [qre]
  have h1R : ∀ t ≤ t₀ - 1, h t ∈ R := by
    intro t ht
    refine ⟨(h1 t ht).1, ?_⟩
    rw [(h1 t ht).2, mul_add, ← mul_assoc, ss, one_mul]
    have := qR.2
    linarith
  have h2 : ∀ t, ¬ t ≤ t₀ - 1 → t ≤ 0 → h t = γ (t + 1) ∧ t + 1 ∈ Ioc t₀ 1 := by
    intro t ht t0
    have m : t + 1 ∈ Ioc t₀ 1 := ⟨by linarith [not_le.1 ht], by linarith⟩
    refine ⟨?_, m⟩
    rw [hh]; simp only [if_neg ht]
    exact gI _ ⟨t₀0.trans m.1.le, m.2⟩
  have off : ∀ s ∈ Ioc t₀ 1, γ s ∉ R := fun s hs hr =>
    absurd (le_csSup Sb (show s ∈ S from ⟨⟨t₀0.trans hs.1.le, hs.2⟩, hr⟩)) (not_le.2 hs.1)
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (by fun_prop) (gc.comp (continuous_id.add continuous_const))
      continuous_id continuous_const fun t ht => ?_
    subst ht
    show q + _ = g (t₀ - 1 + 1)
    rw [show t₀ - 1 + 1 = t₀ by ring, gI t₀ t₀S.1]
    simp [hq]
  · intro a ha b hb e
    by_cases hA : a ≤ t₀ - 1 <;> by_cases hB : b ≤ t₀ - 1
    · have ei : (h a).im = (h b).im := by rw [e]
      rw [(h1 a hA).2, (h1 b hB).2] at ei
      have : σ * (a - (t₀ - 1)) = σ * (b - (t₀ - 1)) := by linarith
      have := congrArg (σ * ·) this
      simp only [← mul_assoc, ss, one_mul] at this
      linarith
    · obtain ⟨eb, mb⟩ := h2 b hB hb
      exact (off _ mb (eb ▸ e ▸ h1R a hA)).elim
    · obtain ⟨ea, ma⟩ := h2 a hA ha
      exact (off _ ma (ea ▸ e.symm ▸ h1R b hB)).elim
    · obtain ⟨ea, ma⟩ := h2 a hA ha
      obtain ⟨eb, mb⟩ := h2 b hB hb
      have := γi ⟨t₀0.trans ma.1.le, ma.2⟩ ⟨t₀0.trans mb.1.le, mb.2⟩ (ea.symm.trans (e.trans eb))
      linarith
  · have : ¬ (0 : ℝ) ≤ t₀ - 1 := by linarith
    rw [(h2 0 this le_rfl).1, zero_add, γ1]
  · intro t t0
    by_cases hA : t ≤ t₀ - 1
    · exact ray _ (h1R t hA).1 (h1R t hA).2
    · obtain ⟨et, mt⟩ := h2 t hA t0.le
      rw [et]
      exact γD _ ⟨t₀0.trans mt.1.le, by linarith⟩
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_re.comp_continuousOn γc)
    refine ⟨max C |z₀.re|, fun t t0 => ?_⟩
    by_cases hA : t ≤ t₀ - 1
    · rw [(h1 t hA).1]; exact le_max_right _ _
    · obtain ⟨et, mt⟩ := h2 t hA t0
      rw [et]
      exact le_trans (hC _ ⟨t₀0.trans mt.1.le, mt.2⟩) (le_max_left _ _)
  · have : Tendsto (fun t : ℝ => σ * q.im + (t - (t₀ - 1))) atBot atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_atBot_add_const_right _ (-(t₀ - 1)) tendsto_id)
    refine this.congr' ((eventually_le_atBot (t₀ - 1)).mono fun t ht => ?_)
    show σ * q.im + (t - (t₀ - 1)) = σ * (h t).im
    rw [(h1 t ht).2, mul_add, ← mul_assoc, ss, one_mul]

/-! ### The two sides of the whole path -/

theorem gate {x : ℂ} {Dm Dp : Set ℂ} (hm : Exit 1 Dm x) (hp : Exit (-1) Dp x) (hd : Disjoint Dm Dp)
    (xm : x ∉ Dm) (xp : x ∉ Dp) :
    ∃ Lf Rt : Set ℂ, IsOpen Lf ∧ IsOpen Rt ∧ Disjoint Lf Rt ∧ (∀ z, z ∉ Dm → z ∉ Dp → z ≠ x → z ∈ Lf ∨ z ∈ Rt) ∧
      ∃ C : ℝ, (∀ z : ℂ, z.re < -C → z ∈ Lf) ∧ (∀ z : ℂ, C < z.re → z ∈ Rt) := by
  obtain ⟨hm, mc, mi, m0, mD, ⟨C1, mC⟩, mt⟩ := hm
  obtain ⟨hp, pc, pi, p0, pD, ⟨C2, pC⟩, pt'⟩ := hp
  set L : ℝ → ℂ := fun t => if t ≤ 0 then hm t else hp (-t) with hL
  have L1 : ∀ t ≤ (0 : ℝ), L t = hm t := fun t ht => if_pos ht
  have L2 : ∀ t : ℝ, ¬ t ≤ 0 → L t = hp (-t) := fun t ht => if_neg ht
  have Lc : Continuous L := by
    refine Continuous.if_le mc (pc.comp continuous_neg) continuous_id continuous_const fun t ht => ?_
    subst ht
    rw [neg_zero, m0, p0]
  have mne : ∀ t < (0 : ℝ), hm t ≠ x := fun t ht h => xm (h ▸ mD t ht)
  have pne : ∀ t < (0 : ℝ), hp t ≠ x := fun t ht h => xp (h ▸ pD t ht)
  have cross : ∀ a ≤ (0 : ℝ), ∀ b < (0 : ℝ), hm a ≠ hp b := by
    intro a ha b hb e
    rcases ha.lt_or_eq with h | h
    · exact Set.disjoint_left.1 hd (mD a h) (e ▸ pD b hb)
    · rw [h, m0] at e
      exact pne b hb e.symm
  have Li : Function.Injective L := by
    intro a b e
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
    · rw [L1 a ha, L1 b hb] at e
      exact mi ha hb e
    · rw [L1 a ha, L2 b hb] at e
      exact (cross a ha (-b) (by linarith [not_le.1 hb]) e).elim
    · rw [L2 a ha, L1 b hb] at e
      exact (cross b hb (-a) (by linarith [not_le.1 ha]) e.symm).elim
    · rw [L2 a ha, L2 b hb] at e
      exact neg_injective (pi (show -a ≤ 0 by linarith [not_le.1 ha]) (show -b ≤ 0 by linarith [not_le.1 hb]) e)
  set C : ℝ := max C1 C2 with hC
  have Lre : ∀ t, |(L t).re| ≤ C := by
    intro t
    by_cases ht : t ≤ 0
    · rw [L1 t ht]; exact (mC t ht).trans (le_max_left _ _)
    · rw [L2 t ht]; exact (pC (-t) (by linarith [not_le.1 ht])).trans (le_max_right _ _)
  set F : ℝ → ℂ := fun t => -I * L t with hF
  have Fre : ∀ t, (F t).re = (L t).im := fun t => by simp [hF]
  have Fim : ∀ t, (F t).im = -(L t).re := fun t => by simp [hF]
  have pF : ProperLine F := by
    refine ⟨continuous_const.mul Lc, fun a b e => Li (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e), ?_, ?_⟩
    · refine mt.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht => ?_)
      show 1 * (hm t).im = (F t).re
      rw [one_mul, Fre, L1 t ht]
    · have := pt'.comp tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun t : ℝ => (hp (-t)).im) atTop atTop := by
        refine (tendsto_neg_atBot_atTop.comp this).congr fun t => ?_
        show -(-1 * (hp (-t)).im) = (hp (-t)).im
        ring
      refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
      show (hp (-t)).im = (F t).re
      rw [Fre, L2 t (not_le.2 ht)]
  obtain ⟨hU, hD, hdisj, hcov, -, -, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩⟩ := pF.sides
  set k : ℂ → ℂ := fun z => -I * z with hk
  have kc : Continuous k := continuous_const.mul continuous_id
  have kre : ∀ z, (k z).re = z.im := fun z => by simp [hk]
  have kim : ∀ z, (k z).im = -z.re := fun z => by simp [hk]
  have far : ∀ w : ℂ, C < |w.im| → w ∈ (range F)ᶜ := by
    rintro w hw ⟨t, rfl⟩
    rw [Fim, abs_neg] at hw
    exact absurd (Lre t) (not_le.2 hw)
  have C0 : 0 ≤ C := (abs_nonneg _).trans (Lre 0)
  have upper : {w : ℂ | C < w.im} ⊆ upSet F := by
    have pc' : IsPreconnected {w : ℂ | C < w.im} := ((convex_Ioi C).linear_preimage imLm).isPreconnected
    have sub : {w : ℂ | C < w.im} ⊆ upSet F ∪ downSet F := by
      rw [hcov]
      exact fun w hw => far w (lt_of_lt_of_le hw (le_abs_self _))
    refine pc'.subset_left_of_subset_union hU hD hdisj sub ?_
    set y : ℝ := max Y₁ (C + 1) with hy
    have y1 : C < ((y : ℂ) * I).im := by
      simp; exact lt_of_lt_of_le (by linarith) (le_max_right Y₁ (C + 1))
    exact ⟨_, y1, hY₁ y (le_max_left _ _)⟩
  have lower : {w : ℂ | w.im < -C} ⊆ downSet F := by
    have pc' : IsPreconnected {w : ℂ | w.im < -C} := ((convex_Iio (-C)).linear_preimage imLm).isPreconnected
    have sub : {w : ℂ | w.im < -C} ⊆ downSet F ∪ upSet F := by
      rw [union_comm, hcov]
      intro w hw
      have hw' : w.im < -C := hw
      exact far w (lt_of_lt_of_le (by linarith) (neg_le_abs _))
    refine pc'.subset_left_of_subset_union hD hU hdisj.symm sub ?_
    set y : ℝ := min Y₂ (-C - 1) with hy
    have y1 : ((y : ℂ) * I).im < -C := by
      simp; exact lt_of_le_of_lt (min_le_right Y₂ (-C - 1)) (by linarith)
    exact ⟨_, y1, hY₂ y (min_le_left _ _)⟩
  refine ⟨k ⁻¹' upSet F, k ⁻¹' downSet F, hU.preimage kc, hD.preimage kc, hdisj.preimage k, ?_, C, ?_, ?_⟩
  · intro z zm zp zx
    have : k z ∈ (range F)ᶜ := by
      rintro ⟨t, e⟩
      have e' : L t = z := mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e
      by_cases ht : t ≤ 0
      · rw [L1 t ht] at e'
        rcases ht.lt_or_eq with h | h
        · exact zm (e' ▸ mD t h)
        · rw [h, m0] at e'
          exact zx e'.symm
      · rw [L2 t ht] at e'
        exact zp (e' ▸ pD (-t) (by linarith [not_le.1 ht]))
    rw [← hcov] at this
    exact this
  · intro z hz
    refine upper ?_
    show C < (k z).im
    rw [kim]; linarith
  · intro z hz
    refine lower ?_
    show (k z).im < -C
    rw [kim]; linarith

/-! ### The point of the force mark is on both arms -/

theorem on_arms {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) :
    ((∃ s ∈ Icc I.driver I.force, Φc (J.force * Complex.I) = s * Complex.I) ∨
        ∃ u ∈ Icc (0 : ℝ) 1, Φc (J.force * Complex.I) = value ((A.part 0 T).run u)) ∧
      ((∃ s ∈ Icc I.force (I.driver + 2 * Real.pi), Φc (J.force * Complex.I) = s * Complex.I) ∨
        ∃ u ∈ Icc (0 : ℝ) 1, Φc (J.force * Complex.I) = value ((A.part 0 T).run u) + τ) := by
  have hI := g.markI
  have hJ := g.markJ
  obtain ⟨-, -, hpt, -, -, -, hBstart, -, -, -⟩ := line_facts I J A T hI g.line g.time g.stub
  set B := A.part 0 T with hB
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hdf : I.driver ≤ I.force := by
    have := hI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + fullTurn := by
    have := hI.2.2.2.2.2.2.1.2
    linarith
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  have hval : ∀ z : ℂ, pt z ∈ B.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    show z = value (B.run u)
    rw [e]; rfl
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces B true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
      rw [hfl, hBstart]
    have e : (I.pieces B true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ B.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge hdf] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces B true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * Real.pi), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) B.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift B 1).start := by
      rw [hfl]
      show _ = (B.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces B true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift B 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le hfd] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map' B _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  set x : ℂ := (J.force : ℂ) * Complex.I with hx
  have xm : x ∈ closedStrip J.modulus := by
    show x.re ∈ Icc 0 J.modulus
    have : x.re = 0 := by simp [hx]
    rw [this]; exact ⟨le_rfl, mJ.le⟩
  have ne : (𝓝[J.openStrip] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε ε0 => ?_)
    set e : ℝ := min (ε / 2) (J.modulus / 2) with he
    have e0 : 0 < e := lt_min (by linarith) (by linarith)
    have e1 : e ≤ ε / 2 := min_le_left _ _
    have e2 : e ≤ J.modulus / 2 := min_le_right _ _
    refine ⟨x + (e : ℂ), ?_, ?_⟩
    · show (x + (e : ℂ)).re ∈ Ioo 0 J.modulus
      have : (x + (e : ℂ)).re = e := by simp [hx]
      rw [this]; exact ⟨e0, by linarith⟩
    · rw [dist_self_add_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos e0]
      linarith
  have lim := closes_lim hc xm
  have j0 : J.driver ≤ J.force := by
    have := hJ.2.2.2.2.2.2.1.1
    linarith
  have j1 : J.force ≤ J.driver + fullTurn := by
    have := hJ.2.2.2.2.2.2.1.2
    linarith
  obtain ⟨-, -, -, -, h1, h2⟩ := g.reads
  obtain ⟨z1, m1, t1⟩ := h1 J.force ⟨j0, le_rfl⟩
  obtain ⟨z2, m2, t2⟩ := h2 J.force ⟨le_rfl, j1⟩
  have q1 : z1 = Φc x := tendsto_nhds_unique t1 lim
  have q2 : z2 = Φc x := tendsto_nhds_unique t2 lim
  rw [q1] at m1
  rw [q2] at m2
  exact ⟨arm1 _ m1, arm2 _ m2⟩

/-! ### The points of the strip which are read in the new region -/

theorem shift_one {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) :
    ∀ w ∈ strip J.modulus, ∀ n : ℤ, Φ (w + n * τ) = Φ w + n * τ := by
  have hr := g.reads
  have h := read_facts I J Φ g.markI g.markJ g.outer hr.1 hr.2.1
  have mJ : 0 < J.modulus := h.posJ
  have sub : strip J.modulus ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  obtain ⟨k0, hk0, hs⟩ := h.shift
  have k1 : k0 = 1 := by
    obtain ⟨M, hM⟩ := hc.near
    by_contra hk
    have w0 : ((J.modulus / 2 : ℝ) : ℂ) ∈ strip J.modulus := by
      show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
    set w : ℂ := ((J.modulus / 2 : ℝ) : ℂ) with hw
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
    have wn := add_int_mem w0 (n : ℤ)
    have a1 := hM w (sub w0)
    have a2 := hM _ (sub wn)
    rw [hc.eq w0] at a1
    rw [hc.eq wn, hs w w0, add_int_im] at a2
    have e : (Φ w + ((n : ℤ) : ℂ) * (k0 : ℂ) * τ).im = (Φ w).im + (n : ℝ) * (k0 : ℝ) * (2 * π) := by
      have : ((n : ℤ) : ℂ) * (k0 : ℂ) * τ = (((n : ℤ) * k0 : ℤ) : ℂ) * τ := by push_cast; ring
      rw [this, add_int_im]; push_cast; ring
    rw [e] at a2
    have hk' : (1 : ℝ) ≤ |(k0 : ℝ) - 1| := by
      have : (1 : ℤ) ≤ |k0 - 1| := Int.one_le_abs (sub_ne_zero.2 hk)
      exact_mod_cast this
    have d : |(n : ℝ) * ((k0 : ℝ) - 1) * (2 * π)| ≤ 2 * M := by
      have e2 : (n : ℝ) * ((k0 : ℝ) - 1) * (2 * π) =
          ((Φ w).im + (n : ℝ) * (k0 : ℝ) * (2 * π) - (w.im + ((n : ℤ) : ℝ) * (2 * π))) - ((Φ w).im - w.im) := by
        push_cast; ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      linarith
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at d
    have : (n : ℝ) ≤ (n : ℝ) * |(k0 : ℝ) - 1| * (2 * π) := by
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (n : ℝ) * 1 * 1 ≤ (n : ℝ) * |(k0 : ℝ) - 1| * (2 * π) := by
        gcongr
        linarith [Real.pi_gt_three]
      linarith
    linarith
  intro w hw n
  rw [hs w hw, k1]; push_cast; ring

theorem read_set {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) :
    IsPreconnected {z : ℂ | z.re ∈ Ioo 0 I.modulus ∧ I.logPoint z ∈ J.region} := by
  have sI := strip_facts I g.markI
  have sJ := strip_facts J g.markJ
  have hr := g.reads
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus ∧ I.logPoint z ∈ J.region} = Φ '' strip J.modulus := by
    ext z
    constructor
    · rintro ⟨zo, zr⟩
      obtain ⟨w, hw, e⟩ := sJ.surj _ zr
      have m := hr.2.1 w hw
      have v : value (I.logPoint (Φ w)) = value (I.logPoint z) := by rw [m.2, e]
      obtain ⟨n, hn⟩ := (sI.inj (Φ w) m.1 z zo).1 v
      exact ⟨w + n * τ, add_int_mem hw n, by rw [shift_one g hc w hw, hn]⟩
    · rintro ⟨w, hw, rfl⟩
      have m := hr.2.1 w hw
      exact ⟨m.1, by rw [m.2]; exact sJ.mem w hw⟩
  rw [e]
  exact (convex_strip J.modulus).isPreconnected.image _ hr.1

/-! ### `PassForce` -/

theorem re_of_closure {I : AnnularCut} {z : ℂ} (h : pt z ∈ closure I.strip) : z.re ∈ Icc 0 I.modulus := by
  have h3 : z ∈ closure I.openStrip := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image (X := ℂ) I.openStrip]
    exact h
  exact closure_minimal (t := {z : ℂ | z.re ∈ Icc 0 I.modulus}) (fun z hz => Ioo_subset_Icc_self hz)
    (isClosed_Icc.preimage Complex.continuous_re) h3

theorem passForceOnPiece : PassForceOnPiece := by
  intro I J A B G T Φ Φc hg hc h2 hB ho hfin _
  set x : ℂ := Φc (J.force * Complex.I) with hx
  have mI : 0 < I.modulus := hg.markI.2.2.2.1
  have mJ : 0 < J.modulus := hg.markJ.2.2.2.1
  by_cases xf : x = (I.force : ℂ) * Complex.I
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_, fun t ht => absurd ht.1 (not_le.2 ht.2)⟩
    rw [xf]
    exact h2.start
  have sI := strip_facts I hg.markI
  obtain ⟨-, -, hpt, -, hre, -, -, htr, -, -⟩ := line_facts I J A T hg.markI hg.line hg.time hg.stub
  have hdf : I.driver ≤ I.force := by
    have := hg.markI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + 2 * π := by
    have := hg.markI.2.2.2.2.2.2.1.2
    show I.force ≤ I.driver + fullTurn
    linarith
  have fre : ((J.force : ℂ) * Complex.I).re = 0 := by simp
  have fm : (J.force : ℂ) * Complex.I ∈ closedStrip J.modulus := by
    show ((J.force : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
    rw [fre]; exact ⟨le_rfl, mJ.le⟩
  have xlt : x.re < I.modulus :=
    lt_of_le_of_ne (hc.maps _ fm).2 fun h' => mJ.ne (fre.symm.trans ((hc.edge _ fm).2 h'))
  have x0 : 0 ≤ x.re := (hc.maps _ fm).1
  -- the grown piece is a first part of line 1
  set BT := A.part 0 T with hBT
  set α : ℝ → ℂ := fun u => value (BT.run u) with hα
  have bb := ho.1 false
  simp only [Bool.false_eq_true, if_false] at bb
  obtain ⟨Bsimple, Bstart, Bfinish, Btrace, -, -⟩ := bb
  set β : ℝ → ℂ := fun t => value (B.run t) with hβ
  have pref : ∃ S ∈ Ico (0 : ℝ) 1, α '' Icc 0 1 = β '' Icc 0 S := by
    have p1 : BT.Prefix B := IGBlueprint.Lib.StrongMarkov.prefix_trans
      (show BT.Prefix A from ⟨T, ⟨hg.time.1.le, hg.time.2.le⟩, rfl⟩) hB
    obtain ⟨S, hS, eS⟩ := p1
    have t1 : BT.trace = B.run '' Icc 0 S := by
      rw [← eS]
      exact IGBlueprint.Lib.N15_1.trace_part B le_rfl hS.1 hS.2
    have img : α '' Icc 0 1 = β '' Icc 0 S := by
      have := congrArg (fun s => value '' s) t1
      simp only [Curve.trace, image_image] at this
      exact this
    refine ⟨S, ⟨hS.1, lt_of_le_of_ne hS.2 fun h => ?_⟩, img⟩
    have vB : (β 1).re = I.modulus := by
      obtain ⟨z, hz, e⟩ := Bfinish
      have : value B.finish = z := by rw [← e]; rfl
      show (value B.finish).re = I.modulus
      rw [this]; exact hz
    have : β 1 ∈ α '' Icc 0 1 := by
      rw [img, h]; exact mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
    obtain ⟨u, hu, e⟩ := this
    have := (hre u hu).2
    change (α u).re < I.modulus at this
    rw [e, vB] at this
    exact lt_irrefl _ this
  obtain ⟨S, hS, img⟩ := pref
  -- the two lines
  have pa : ProperLine (I.extendedLine B).pos := properLine_ext hg.markI Bsimple Bstart Bfinish Btrace hfin
  set a : ℝ → ℂ := (I.extendedLine B).pos with ha
  set b : ℝ → ℂ := (I.extendedLine G).pos with hb
  have pc : ProperLine ((I.extendedLine B).translate 1).pos := IGBlueprint.Lib.N29_2.properLine_deck pa 1
  set c : ℝ → ℂ := ((I.extendedLine B).translate 1).pos with hcd
  have ca : ∀ t, c t = a t + τ := fun t => by
    show deck 1 (a t) = a t + τ
    simp [deck, fullTurn, τ]
  have ord := ho.2.2 0
  simp only [zero_add] at ord
  obtain ⟨low0, low1, -, -⟩ := ord
  have e0 : ((I.extendedLine B).translate 0).pos = a := by
    funext t
    show deck 0 (a t) = a t
    simp [deck]
  have e0' : ((I.extendedLine G).translate 0).pos = b := by
    funext t
    show deck 0 (b t) = b t
    simp [deck]
  have dn0 : ((I.extendedLine B).translate 0).below = downSet a := by
    show downSet ((I.extendedLine B).translate 0).pos = downSet a
    rw [e0]
  have up0 : ((I.extendedLine B).translate 0).above = upSet a := by
    show upSet ((I.extendedLine B).translate 0).pos = upSet a
    rw [e0]
  have dnb : ((I.extendedLine G).translate 0).below = downSet b := by
    show downSet ((I.extendedLine G).translate 0).pos = downSet b
    rw [e0']
  have upb : ((I.extendedLine G).translate 0).above = upSet b := by
    show upSet ((I.extendedLine G).translate 0).pos = upSet b
    rw [e0']
  have dn1 : ((I.extendedLine B).translate 1).below = downSet c := rfl
  obtain ⟨l1, l2, l3, l4⟩ := low0
  obtain ⟨m1, -, m3, m4⟩ := low1
  rw [dn0, dnb] at l1
  rw [upb, up0] at l2
  rw [e0, dnb] at l3
  rw [e0', up0] at l4
  rw [dnb, dn1] at m1
  rw [e0', dn1] at m3
  rw [upb] at m4
  have dac : downSet a ⊆ downSet c := l1.trans m1
  have a_dc : range a ⊆ closure (downSet c) := l3.trans (closure_mono m1)
  have c_ua : range c ⊆ closure (upSet a) := m4.trans (closure_mono l2)
  have b_ua : range b ⊆ closure (upSet a) := l4
  have b_dc : range b ⊆ closure (downSet c) := m3
  obtain ⟨aU, aD, aUD, acov, aUc, aDc, ⟨Ya, hYa⟩, ⟨Yd, hYd⟩, afr⟩ := pa.sides'
  obtain ⟨cU, cD, cUD, ccov, cUc, cDc, ⟨Za, hZa⟩, ⟨Zd, hZd⟩, cfr⟩ := pc.sides'
  have DmDp : Disjoint (downSet a) (upSet c) := cUD.symm.mono_left dac
  have a_ua : range a ⊆ closure (upSet a) := afr.trans inter_subset_left
  have c_dc : range c ⊆ closure (downSet c) := cfr.trans inter_subset_right
  have notDn : ∀ z ∈ closure (upSet a), z ∉ downSet a := fun z hz h => by
    obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 hz _ aD h
    exact Set.disjoint_left.1 aUD q2 q1
  have notUp : ∀ z ∈ closure (downSet c), z ∉ upSet c := fun z hz h => by
    obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 hz _ cU h
    exact Set.disjoint_left.1 cUD q1 q2
  -- the pieces of line 1
  have v0 : β 0 = (I.driver : ℂ) * Complex.I := by
    show value B.start = _
    rw [Bstart]; rfl
  have a1 : ∀ t < 0, a t = β 0 + t := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_pos ht]; rfl
  have a2 : ∀ t ∈ Icc (0 : ℝ) 1, a t = β t := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have a3 : ∀ t, 1 < t → a t = β 1 + ((t - 1 : ℝ) : ℂ) := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_neg (by linarith), if_neg (not_le.2 ht)]; rfl
  have βre : ∀ t ∈ Icc (0 : ℝ) 1, (β t).re ∈ Icc 0 I.modulus := fun t m => by
    refine re_of_closure ?_
    have h5 := Btrace ⟨t, m, rfl⟩
    rw [hfin t m] at h5
    exact h5
  have vf : (β 1).re = I.modulus := by
    obtain ⟨z, hz, e⟩ := Bfinish
    have : value B.finish = z := by rw [← e]; rfl
    show (value B.finish).re = I.modulus
    rw [this]; exact hz
  have are1 : ∀ t < 0, (a t).re = t := fun t ht => by rw [a1 t ht, v0]; simp
  have are3 : ∀ t, 1 < t → (a t).re = I.modulus + (t - 1) := fun t ht => by rw [a3 t ht]; simp [vf]
  -- an interior point of the strip on line 1 is after time `0`
  have ain : ∀ t, (a t).re ∈ Ioo 0 I.modulus → t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor
    · by_contra h
      rw [are1 t (not_le.1 h)] at ht
      exact h ht.1.le
    · by_contra h
      rw [are3 t (not_le.1 h)] at ht
      linarith [ht.2, not_le.1 h]
  have old : ∀ t ∈ Icc (0 : ℝ) S, ∃ u ∈ Icc (0 : ℝ) 1, α u = a t := by
    intro t ht
    have : β t ∈ α '' Icc 0 1 := by rw [img]; exact mem_image_of_mem _ ht
    obtain ⟨u, hu, e⟩ := this
    exact ⟨u, hu, e.trans (a2 t ⟨ht.1, ht.2.trans hS.2.le⟩).symm⟩
  have new : ∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) S, a t = α u := by
    intro u hu
    have : α u ∈ β '' Icc 0 S := by rw [← img]; exact mem_image_of_mem _ hu
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, (a2 t ⟨ht.1, ht.2.trans hS.2.le⟩).trans e⟩
  -- the pieces are on the inner edge of the new cut
  have stubα : ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, I.logPoint (α u + n * τ) ∈ J.stub.trace := by
    intro u hu n
    rw [sI.per, htr]
    exact Or.inr ⟨u, hu, rfl⟩
  have notreg : ∀ z, I.logPoint z ∈ J.stub.trace → I.logPoint z ∉ J.region := fun z hz h =>
    h.2 fun h3 => connectedComponentIn_subset _ _ h3 hz
  have xnot : I.logPoint x ∉ J.region := by
    refine notreg x ?_
    have : I.logPoint x = J.logPoint (J.force * Complex.I) := hc.comm _ fm
    rw [this]
    exact (strip_facts J hg.markJ).edge _ fre
  -- the disjointness of line 1 from the segment below the force mark
  have seg : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc (I.force - 2 * π) I.force, β t ≠ (y : ℂ) * Complex.I := by
    intro t ht y hy e
    have m : t ∈ unitInterval := ⟨ht.1.le, ht.2⟩
    have h1 : B.run t ∈ B.trace \ {B.start} := by
      refine ⟨mem_image_of_mem _ m, fun h => ?_⟩
      have : t = 0 := Bsimple m ⟨le_rfl, zero_le_one⟩ h
      exact ht.1.ne' this
    have h2' : B.run t ∈ pt '' (fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (I.force - fullTurn) I.force := by
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hfin t m]
      exact congrArg pt e.symm
    exact Set.disjoint_left.1 ho.2.1 h1 h2'
  -- the point is not later on line 1 or on its translate
  have arms := on_arms hg hc
  rw [← hx] at arms
  have segf : ∀ s : ℝ, x = (s : ℂ) * Complex.I → s ≠ I.force := fun s e h => xf (by rw [e, h])
  have cases : (x ∈ α '' Icc 0 1 ∧ ∃ u ∈ Icc (0 : ℝ) 1, x = α u + τ) ∨
      (x ∈ α '' Icc 0 1 ∧ ∃ s ∈ Ioc I.force (I.driver + 2 * π), x = s * Complex.I) ∨
      ((∃ s ∈ Ico I.driver I.force, x = s * Complex.I) ∧ ∃ u ∈ Icc (0 : ℝ) 1, x = α u + τ) := by
    obtain ⟨h1, h3⟩ := arms
    rcases h1 with ⟨s, hs, es⟩ | ⟨u, hu, eu⟩
    · rcases h3 with ⟨s', hs', es'⟩ | ⟨u', hu', eu'⟩
      · have : s = s' := by
          have := congrArg Complex.im (es.symm.trans es')
          simpa using this
        have : s = I.force := le_antisymm hs.2 (this ▸ hs'.1)
        exact absurd this (segf s es)
      · exact Or.inr (Or.inr ⟨⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 (segf s es)⟩, es⟩, u', hu', eu'⟩)
    · rcases h3 with ⟨s', hs', es'⟩ | ⟨u', hu', eu'⟩
      · exact Or.inr (Or.inl ⟨⟨u, hu, eu.symm⟩, s', ⟨lt_of_le_of_ne hs'.1 (segf s' es').symm, hs'.2⟩, es'⟩)
      · exact Or.inl ⟨⟨u, hu, eu.symm⟩, u', hu', eu'⟩
  have xa : x ∈ α '' Icc 0 1 → ∃ t ∈ Icc (0 : ℝ) S, a t = x := by
    rintro ⟨u, hu, e⟩
    obtain ⟨t, ht, e'⟩ := new u hu
    exact ⟨t, ht, e'.trans e⟩
  have tail_a : ∀ t, S < t → a t ≠ x := by
    intro t ht e
    have t0 : 0 < t := lt_of_le_of_lt hS.1 ht
    have main : x ∈ α '' Icc 0 1 → False := fun h => by
      obtain ⟨s, hs, es⟩ := xa h
      have := pa.inj (e.trans es.symm)
      linarith [hs.2]
    rcases cases with ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨s, hs, es⟩, -⟩
    · exact main h
    · exact main h
    have xre : x.re = 0 := by rw [es]; simp
    have t1 : t ≤ 1 := by
      by_contra h
      have := are3 t (not_le.1 h)
      rw [e, xre] at this
      linarith [not_le.1 h]
    have : β t = (s : ℂ) * Complex.I := by rw [← a2 t ⟨t0.le, t1⟩, e, es]
    exact seg t ⟨t0, t1⟩ s ⟨by linarith [hs.1], hs.2.le⟩ this
  have tail_c : ∀ t, S < t → c t ≠ x := by
    intro t ht e
    have t0 : 0 < t := lt_of_le_of_lt hS.1 ht
    rw [ca] at e
    have main : ∀ u ∈ Icc (0 : ℝ) 1, x = α u + τ → False := fun u hu eu => by
      obtain ⟨s, hs, es⟩ := new u hu
      have : a t = a s := by rw [es]; exact add_right_cancel (e.trans eu)
      have := pa.inj this
      linarith [hs.2]
    rcases cases with ⟨-, u, hu, eu⟩ | ⟨-, s, hs, es⟩ | ⟨-, u, hu, eu⟩
    · exact main u hu eu
    swap
    · exact main u hu eu
    have ea : a t = ((s - 2 * π : ℝ) : ℂ) * Complex.I := by
      have : a t = x - τ := by rw [← e]; ring
      rw [this, es]
      simp [τ]; ring
    have are : (a t).re = 0 := by rw [ea]; simp
    have t1 : t ≤ 1 := by
      by_contra h
      have := are3 t (not_le.1 h)
      rw [are] at this
      linarith [not_le.1 h]
    have : β t = ((s - 2 * π : ℝ) : ℂ) * Complex.I := by rw [← a2 t ⟨t0.le, t1⟩, ea]
    exact seg t ⟨t0, t1⟩ (s - 2 * π) ⟨by linarith [hs.1], by linarith [hs.2]⟩ this
  -- the path through the point
  have ha_exit : x ∈ range a → Exit 1 (downSet a) x := by
    intro hxa
    have z₀D : (Yd : ℂ) * Complex.I ∈ downSet a := hYd Yd le_rfl
    obtain ⟨γ, γc, γi, γ0, γ1, γD⟩ := access pa aD aU aUD.symm (by rw [union_comm]; exact acov)
      (hYa Ya le_rfl) z₀D hxa
    have xD : x ∉ downSet a := fun h => by
      have : x ∈ (range a)ᶜ := acov ▸ Or.inr h
      exact this hxa
    refine exit_path (Or.inl rfl) γc γi γ0 γ1 γD xD fun z zr zi => ?_
    have zr' : z.re = 0 := by simpa using zr
    have zi' : z.im ≤ Yd := by simpa using zi
    have : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [zr']
    rw [this]; exact hYd _ zi'
  have hc_exit : x ∈ range c → Exit (-1) (upSet c) x := by
    intro hxc
    have z₀U : (Za : ℂ) * Complex.I ∈ upSet c := hZa Za le_rfl
    obtain ⟨γ, γc, γi, γ0, γ1, γD⟩ := access pc cU cD cUD ccov (hZd Zd le_rfl) z₀U hxc
    have xU : x ∉ upSet c := fun h => by
      have : x ∈ (range c)ᶜ := ccov ▸ Or.inl h
      exact this hxc
    refine exit_path (Or.inr rfl) γc γi γ0 γ1 γD xU fun z zr zi => ?_
    have zr' : z.re = 0 := by simpa using zr
    have zi' : Za ≤ z.im := by
      have : -z.im ≤ -Za := by simpa using zi
      linarith
    have : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [zr']
    rw [this]; exact hZa _ zi'
  have path : ∃ Dm Dp : Set ℂ, Exit 1 Dm x ∧ Exit (-1) Dp x ∧ Disjoint Dm Dp ∧ x ∉ Dm ∧ x ∉ Dp ∧
      (∀ z ∈ Dm, z ∈ downSet a ∨ (z.re < 0 ∧ z.im ≤ x.im ∧ x.im < I.force)) ∧
      (∀ z ∈ Dp, z ∈ upSet c ∨ (z.re < 0 ∧ x.im ≤ z.im ∧ I.force < x.im)) := by
    have xdn : x ∈ range a → x ∉ downSet a := fun h h' => (acov ▸ Or.inr h' : x ∈ (range a)ᶜ) h
    have xup : x ∈ range c → x ∉ upSet c := fun h h' => (ccov ▸ Or.inl h' : x ∈ (range c)ᶜ) h
    have inA : x ∈ α '' Icc 0 1 → x ∈ range a := fun h => by
      obtain ⟨t, -, e⟩ := xa h
      exact ⟨t, e⟩
    have inC : ∀ u ∈ Icc (0 : ℝ) 1, x = α u + τ → x ∈ range c := fun u hu eu => by
      obtain ⟨t, -, e⟩ := new u hu
      exact ⟨t, by rw [ca, e, ← eu]⟩
    rcases cases with ⟨h, u, hu, eu⟩ | ⟨h, s, hs, es⟩ | ⟨⟨s, hs, es⟩, u, hu, eu⟩
    · exact ⟨downSet a, upSet c, ha_exit (inA h), hc_exit (inC u hu eu), DmDp, xdn (inA h), xup (inC u hu eu),
        fun z hz => Or.inl hz, fun z hz => Or.inl hz⟩
    · have xre : x.re = 0 := by rw [es]; simp
      have xim : x.im = s := by rw [es]; simp
      set D : Set ℂ := {z | z.re < 0 ∧ x.im ≤ z.im} with hD
      have Du : D ⊆ upSet a := by
        intro z hz
        refine pa.mem_upSet_of_ray fun t ht ⟨r, er⟩ => ?_
        have rre : (a r).re = z.re := by rw [er]; simp
        have r0 : r < 0 := by
          by_contra h0
          rw [not_lt] at h0
          by_cases h1 : r ≤ 1
          · have m : r ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
            have h4 := βre r m
            rw [a2 r m] at rre
            rw [rre] at h4
            exact absurd h4.1 (not_le.2 hz.1)
          · have := are3 r (not_le.1 h1)
            rw [rre] at this
            linarith [hz.1, not_le.1 h1]
        have him : (a r).im = I.driver := by rw [a1 r r0, v0]; simp
        rw [er] at him
        have : z.im + t = I.driver := by simpa using him
        have := hz.2
        rw [xim] at this
        linarith [hs.1]
      have xD : x ∉ D := fun h' => absurd h'.1 (by rw [xre]; exact lt_irrefl _)
      refine ⟨downSet a, D, ha_exit (inA h), ?_, (aUD.symm.mono_right Du), xdn (inA h), xD, fun z hz => Or.inl hz,
        fun z hz => Or.inr ⟨hz.1, hz.2, by rw [xim]; exact hs.1⟩⟩
      refine exit_left (Or.inr rfl) xre fun z zr zi => ⟨zr, ?_⟩
      have : -z.im ≤ -x.im := by simpa using zi
      linarith
    · have xre : x.re = 0 := by rw [es]; simp
      have xim : x.im = s := by rw [es]; simp
      set D : Set ℂ := {z | z.re < 0 ∧ z.im ≤ x.im} with hD
      have Dd : D ⊆ downSet c := by
        intro z hz
        have key : ∀ t : ℝ, 0 ≤ t → z - (t : ℂ) * Complex.I ∈ (range c)ᶜ := by
          intro t ht ⟨r, er⟩
          have rre : (c r).re = z.re := by rw [er]; simp
          rw [ca] at rre
          have rre' : (a r).re = z.re := by simpa [τ] using rre
          have r0 : r < 0 := by
            by_contra h0
            rw [not_lt] at h0
            by_cases h1 : r ≤ 1
            · have m : r ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
              have h4 := βre r m
              rw [a2 r m] at rre'
              rw [rre'] at h4
              exact absurd h4.1 (not_le.2 hz.1)
            · have := are3 r (not_le.1 h1)
              rw [rre'] at this
              linarith [hz.1, not_le.1 h1]
          have him : (c r).im = I.driver + 2 * π := by
            rw [ca, a1 r r0, v0]; simp [τ]
          rw [er] at him
          have : z.im - t = I.driver + 2 * π := by simpa using him
          have := hz.2
          rw [xim] at this
          linarith [hs.2]
        set ray := (fun t : ℝ => z - (t : ℂ) * Complex.I) '' Ici 0 with hray
        have rp : IsPreconnected ray := isPreconnected_Ici.image _
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        have rs : ray ⊆ downSet c ∪ upSet c := by
          rw [union_comm, ccov]
          rintro _ ⟨t, ht, rfl⟩
          exact key t ht
        have zray : z ∈ ray := ⟨0, self_mem_Ici, by simp⟩
        refine rp.subset_left_of_subset_union cD cU cUD.symm rs ?_ zray
        -- far down the ray is in the left half plane below the lower line
        obtain ⟨H, hH⟩ := pc.exists_im_bound (min z.re 0) (max z.re 0)
        set h := -(max (max (-Zd) H) (max (-z.im) 0) + 1) with hh
        have q1 : h ≤ Zd := by
          have := le_max_left (-Zd) H; have := le_max_left (max (-Zd) H) (max (-z.im) 0); linarith
        have q2 : H ≤ |h| := by
          have := le_max_right (-Zd) H; have := le_max_left (max (-Zd) H) (max (-z.im) 0)
          have := le_max_right (-z.im) 0; have := le_max_right (max (-Zd) H) (max (-z.im) 0)
          rw [abs_of_neg (by linarith)]; linarith
        have q3 : h ≤ z.im := by
          have := le_max_left (-z.im) 0; have := le_max_right (max (-Zd) H) (max (-z.im) 0); linarith
        have sg := pc.segment_side hH q2
        rw [← ccov] at sg
        have sD : segment ℝ ((z.re : ℂ) + (h : ℂ) * Complex.I) ((h : ℂ) * Complex.I) ⊆ downSet c := by
          rcases (convex_segment _ _).isPreconnected.subset_or_subset cU cD cUD sg with hs' | hs'
          · exact absurd (hZd h q1) (Set.disjoint_left.1 cUD (hs' (right_mem_segment _ _ _)))
          · exact hs'
        refine ⟨(z.re : ℂ) + (h : ℂ) * Complex.I, ⟨z.im - h, mem_Ici.2 (by linarith), ?_⟩,
          sD (left_mem_segment _ _ _)⟩
        apply Complex.ext <;> simp
      have xD : x ∉ D := fun h' => absurd h'.1 (by rw [xre]; exact lt_irrefl _)
      refine ⟨D, upSet c, ?_, hc_exit (inC u hu eu), (cUD.symm.mono_left Dd), xD, xup (inC u hu eu),
        fun z hz => Or.inr ⟨hz.1, hz.2, by rw [xim]; exact hs.2⟩, fun z hz => Or.inl hz⟩
      refine exit_left (Or.inl rfl) xre fun z zr zi => ⟨zr, ?_⟩
      simpa using zi
  obtain ⟨Dm, Dp, em, ep, dmp, xm, xp, hDm, hDp⟩ := path
  obtain ⟨Lf, Rt, Lo, Ro, LR, cov, C, farL, farR⟩ := gate em ep dmp xm xp
  -- line 2
  set v : ℝ → ℂ := fun t => value (G.run t) with hv
  have gfin : ∀ t ∈ Icc (0 : ℝ) 1, G.run t = pt (v t) := by
    intro t ht
    exact IGBlueprint.Root79TailDeep.lineFinite_of h2.trace t ht
  have vc : ContinuousOn v (Icc 0 1) := by
    intro t ht
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt : Tendsto G.run (𝓝[Icc 0 1] t) (𝓝 (G.run t)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run G).tendsto t).mono_left nhdsWithin_le_nhds
    rw [gfin t ht] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => gfin s hs)
  have gv0 : v 0 = (I.force : ℂ) * Complex.I := by
    show value G.start = _
    rw [h2.start]; rfl
  have gv1 : (v 1).re = I.modulus := by
    obtain ⟨z, hz, e⟩ := h2.finish
    have : value G.finish = z := by rw [← e]; rfl
    show (value G.finish).re = I.modulus
    rw [this]; exact hz
  have gre : ∀ t ∈ Icc (0 : ℝ) 1, (v t).re ∈ Icc 0 I.modulus ∧ (t < 1 → (v t).re < I.modulus) := by
    intro t ht
    have mem : G.run t ∈ G.trace := mem_image_of_mem _ ht
    rcases h2.trace mem with (⟨z, hz, ez⟩ | ⟨z, hz, ez⟩) | h1
    · have : v t = z := by show value (G.run t) = z; rw [← ez]; rfl
      rw [this]; exact ⟨⟨hz.1.le, hz.2.le⟩, fun _ => hz.2⟩
    · have : v t = z := by show value (G.run t) = z; rw [← ez]; rfl
      have hz' : z.re = 0 := hz
      rw [this, hz']; exact ⟨⟨le_rfl, mI.le⟩, fun _ => mI⟩
    · obtain ⟨z, hz, ez⟩ := h1
      have : v t = z := by show value (G.run t) = z; rw [← ez]; rfl
      have hz' : z.re = I.modulus := hz
      rw [this, hz']
      refine ⟨⟨mI.le, le_rfl⟩, fun t1 => ?_⟩
      have le : G.firstTime I.oneEdge ≤ t :=
        csInf_le ⟨0, fun y hy => by
          rcases hy with rfl | hy
          · exact zero_le_one
          · exact hy.1.1⟩ (mem_insert_of_mem _ ⟨ht, ez ▸ ⟨z, hz, rfl⟩⟩)
      rw [h2.first] at le
      exact absurd le (not_le.2 t1)
  have bv : ∀ t ∈ Icc (0 : ℝ) 1, b t = v t := fun t ht => by
    show (if t < 0 then value G.start + t else if t ≤ 1 then value (G.run t) else value G.finish + (t - 1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have bneg : ∀ t < 0, b t = v 0 + t := fun t ht => by
    show (if t < 0 then value G.start + t else if t ≤ 1 then value (G.run t) else value G.finish + (t - 1 : ℝ)) = _
    rw [if_pos ht]; rfl
  have bbig : ∀ t, 1 < t → b t = v 1 + ((t - 1 : ℝ) : ℂ) := fun t ht => by
    show (if t < 0 then value G.start + t else if t ≤ 1 then value (G.run t) else value G.finish + (t - 1 : ℝ)) = _
    rw [if_neg (by linarith), if_neg (not_le.2 ht)]; rfl
  -- a point between the two lines which is in the closed strip is not on the two half paths
  have offD : ∀ z ∈ closure (upSet a), z ∈ closure (downSet c) → 0 ≤ z.re → z ∉ Dm ∧ z ∉ Dp := by
    intro z zu zd z0
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hDm z h with h | h
      · exact notDn z zu h
      · exact absurd h.1 (not_lt.2 z0)
    · rcases hDp z h with h | h
      · exact notUp z zd h
      · exact absurd h.1 (not_lt.2 z0)
  -- the two ends of line 2
  have left0 : ∀ r : ℝ, 0 ≤ r → v 0 - r ∉ Dm ∧ v 0 - r ∉ Dp ∧ v 0 - r ≠ x := by
    intro r r0
    have bm : v 0 - r ∈ range b := by
      rcases r0.lt_or_eq with h | h
      · exact ⟨-r, by rw [bneg _ (by linarith)]; push_cast; ring⟩
      · exact ⟨0, by rw [bv 0 (left_mem_Icc.2 zero_le_one), ← h]; simp⟩
    have him : (v 0 - r).im = I.force := by rw [gv0]; simp
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases hDm _ h with h | h
      · exact notDn _ (b_ua bm) h
      · rw [him] at h
        linarith [h.2.1, h.2.2]
    · rcases hDp _ h with h | h
      · exact notUp _ (b_dc bm) h
      · rw [him] at h
        linarith [h.2.1, h.2.2]
    · have hr : (v 0 - r).re = -r := by rw [gv0]; simp
      rw [h] at hr
      have r00 : r = 0 := by linarith
      apply xf
      rw [← h, r00, gv0]; simp
  have right1 : ∀ r : ℝ, 0 ≤ r → v 1 + r ∉ Dm ∧ v 1 + r ∉ Dp ∧ v 1 + r ≠ x := by
    intro r r0
    have bm : v 1 + r ∈ range b := by
      rcases r0.lt_or_eq with h | h
      · exact ⟨r + 1, by rw [bbig _ (by linarith)]; push_cast; ring⟩
      · exact ⟨1, by rw [bv 1 (right_mem_Icc.2 zero_le_one), ← h]; simp⟩
    have hr : (v 1 + r).re = I.modulus + r := by simp [gv1]
    obtain ⟨o1, o2⟩ := offD _ (b_ua bm) (b_dc bm) (by rw [hr]; linarith)
    refine ⟨o1, o2, fun h => ?_⟩
    rw [h] at hr
    linarith
  have v0L : v 0 ∈ Lf := by
    set ray := (fun r : ℝ => v 0 - r) '' Ici 0 with hray
    have rp : IsPreconnected ray :=
      isPreconnected_Ici.image _ (continuous_const.sub Complex.continuous_ofReal).continuousOn
    have rs : ray ⊆ Lf ∪ Rt := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨o1, o2, o3⟩ := left0 r hr
      exact cov _ o1 o2 o3
    refine rp.subset_left_of_subset_union Lo Ro LR rs ?_ ⟨0, self_mem_Ici, by simp⟩
    set r : ℝ := max (C + 1 + (v 0).re) 0 with hr
    refine ⟨v 0 - r, ⟨r, mem_Ici.2 (le_max_right _ _), rfl⟩, farL _ ?_⟩
    have := le_max_left (C + 1 + (v 0).re) 0
    simp
    linarith
  have v1R : v 1 ∈ Rt := by
    set ray := (fun r : ℝ => v 1 + r) '' Ici 0 with hray
    have rp : IsPreconnected ray :=
      isPreconnected_Ici.image _ (continuous_const.add Complex.continuous_ofReal).continuousOn
    have rs : ray ⊆ Rt ∪ Lf := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨o1, o2, o3⟩ := right1 r hr
      exact (cov _ o1 o2 o3).symm
    refine rp.subset_left_of_subset_union Ro Lo LR.symm rs ?_ ⟨0, self_mem_Ici, by simp⟩
    set r : ℝ := max (C + 1 - (v 1).re) 0 with hr
    refine ⟨v 1 + r, ⟨r, mem_Ici.2 (le_max_right _ _), rfl⟩, farR _ ?_⟩
    have := le_max_left (C + 1 - (v 1).re) 0
    simp
    linarith
  have gin : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ closure (upSet a) ∧ v t ∈ closure (downSet c) := fun t ht =>
    ⟨b_ua ⟨t, bv t ht⟩, b_dc ⟨t, bv t ht⟩⟩
  have goff : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ x → v t ∈ Lf ∨ v t ∈ Rt := fun t ht ne => by
    obtain ⟨o1, o2⟩ := offD _ (gin t ht).1 (gin t ht).2 (gre t ht).1.1
    exact cov _ o1 o2 ne
  have stays : ∀ s ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) s, v t ≠ x) → v s ∈ Lf := by
    intro s hs ne
    have sub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs.2
    have pc' : IsPreconnected (v '' Icc 0 s) := isPreconnected_Icc.image _ (vc.mono sub)
    have us : v '' Icc 0 s ⊆ Lf ∪ Rt := by
      rintro _ ⟨t, ht, rfl⟩
      exact goff t (sub ht) (ne t ht)
    exact pc'.subset_left_of_subset_union Lo Ro LR us
      ⟨v 0, mem_image_of_mem _ ⟨le_rfl, hs.1⟩, v0L⟩ (mem_image_of_mem _ ⟨hs.1, le_rfl⟩)
  -- line 2 goes through the point
  have hits : ∃ T₁ ∈ Icc (0 : ℝ) 1, v T₁ = x := by
    by_contra h
    push Not at h
    have := stays 1 (right_mem_Icc.2 zero_le_one) h
    exact Set.disjoint_left.1 LR this v1R
  obtain ⟨T₁, hT₁, eT⟩ := hits
  have T1 : T₁ < 1 := by
    refine lt_of_le_of_ne hT₁.2 fun h => ?_
    rw [h] at eT
    rw [eT] at gv1
    linarith
  refine ⟨T₁, ⟨hT₁.1, T1⟩, ?_, fun t ht hreg => ?_⟩
  · rw [gfin T₁ hT₁, eT]
  have tI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hT₁.2⟩
  have vL : v t ∈ Lf := by
    refine stays t tI fun s hs e => ?_
    have sI : s ∈ unitInterval := ⟨hs.1, hs.2.trans tI.2⟩
    have : s = T₁ := h2.simple sI hT₁ (by rw [gfin s sI, gfin T₁ hT₁, e, eT])
    linarith [hs.2, ht.2]
  change I.logPoint (v t) ∈ J.region at hreg
  have vre : (v t).re ∈ Ioo 0 I.modulus := by
    refine ⟨lt_of_le_of_ne (gre t tI).1.1 fun h => ?_, (gre t tI).2 (lt_of_lt_of_le ht.2 hT₁.2)⟩
    refine notreg _ ?_ hreg
    rw [htr]
    exact Or.inl (sI.edge _ h.symm)
  -- the set of points read in the new region cannot leave the left side between the two lines
  set V : Set ℂ := {z | z.re ∈ Ioo 0 I.modulus ∧ I.logPoint z ∈ J.region} with hV
  have Vc : IsPreconnected V := read_set hg hc
  have Va : ∀ z ∈ V, z ∈ range a → z ∈ Rt := by
    rintro z ⟨zo, zr⟩ ⟨r, er⟩
    have rI : r ∈ Icc (0 : ℝ) 1 := ain r (by rw [er]; exact zo)
    have rS : S < r := by
      by_contra h
      obtain ⟨u, hu, eu⟩ := old r ⟨rI.1, not_lt.1 h⟩
      refine notreg z ?_ zr
      have := stubα u hu 0
      rw [eu, er] at this
      simpa using this
    have tp : IsPreconnected (a '' Ioi S) := isPreconnected_Ioi.image _ pa.cont.continuousOn
    have off : ∀ s, S < s → a s ∉ Dm ∧ a s ∉ Dp ∧ a s ≠ x := by
      intro s hs
      have s0 : 0 ≤ s := hS.1.trans hs.le
      have are : 0 ≤ (a s).re := by
        by_cases h1 : s ≤ 1
        · have m : s ∈ Icc (0 : ℝ) 1 := ⟨s0, h1⟩
          rw [a2 s m]; exact (βre s m).1
        · rw [are3 s (not_le.1 h1)]
          linarith [not_le.1 h1]
      obtain ⟨o1, o2⟩ := offD _ (a_ua ⟨s, rfl⟩) (a_dc ⟨s, rfl⟩) are
      exact ⟨o1, o2, tail_a s hs⟩
    have us : a '' Ioi S ⊆ Rt ∪ Lf := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨o1, o2, o3⟩ := off s hs
      exact (cov _ o1 o2 o3).symm
    have far : (a '' Ioi S ∩ Rt).Nonempty := by
      set s : ℝ := max (max 1 S) (C - I.modulus + 1) + 1 with hs
      have s1 : 1 < s := by
        have := le_max_left (1 : ℝ) S; have := le_max_left (max 1 S) (C - I.modulus + 1); linarith
      have sS : S < s := by
        have := le_max_right (1 : ℝ) S; have := le_max_left (max 1 S) (C - I.modulus + 1); linarith
      refine ⟨a s, mem_image_of_mem _ sS, farR _ ?_⟩
      rw [are3 s s1]
      have := le_max_right (max 1 S) (C - I.modulus + 1)
      linarith
    rw [← er]
    exact tp.subset_left_of_subset_union Ro Lo LR.symm us far (mem_image_of_mem _ rS)
  have Vcc : ∀ z ∈ V, z ∈ range c → z ∈ Rt := by
    rintro z ⟨zo, zr⟩ ⟨r, er⟩
    rw [ca] at er
    have are : (a r).re = z.re := by rw [← er]; simp [τ]
    have rI : r ∈ Icc (0 : ℝ) 1 := ain r (by rw [are]; exact zo)
    have rS : S < r := by
      by_contra h
      obtain ⟨u, hu, eu⟩ := old r ⟨rI.1, not_lt.1 h⟩
      refine notreg z ?_ zr
      have := stubα u hu 1
      rw [eu] at this
      simpa [er] using this
    have tp : IsPreconnected (c '' Ioi S) := isPreconnected_Ioi.image _ pc.cont.continuousOn
    have off : ∀ s, S < s → c s ∉ Dm ∧ c s ∉ Dp ∧ c s ≠ x := by
      intro s hs
      have s0 : 0 ≤ s := hS.1.trans hs.le
      have cre : (c s).re = (a s).re := by rw [ca]; simp [τ]
      have are : 0 ≤ (a s).re := by
        by_cases h1 : s ≤ 1
        · have m : s ∈ Icc (0 : ℝ) 1 := ⟨s0, h1⟩
          rw [a2 s m]; exact (βre s m).1
        · rw [are3 s (not_le.1 h1)]
          linarith [not_le.1 h1]
      obtain ⟨o1, o2⟩ := offD _ (c_ua ⟨s, rfl⟩) (c_dc ⟨s, rfl⟩) (cre ▸ are)
      exact ⟨o1, o2, tail_c s hs⟩
    have us : c '' Ioi S ⊆ Rt ∪ Lf := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨o1, o2, o3⟩ := off s hs
      exact (cov _ o1 o2 o3).symm
    have far : (c '' Ioi S ∩ Rt).Nonempty := by
      set s : ℝ := max (max 1 S) (C - I.modulus + 1) + 1 with hs
      have s1 : 1 < s := by
        have := le_max_left (1 : ℝ) S; have := le_max_left (max 1 S) (C - I.modulus + 1); linarith
      have sS : S < s := by
        have := le_max_right (1 : ℝ) S; have := le_max_left (max 1 S) (C - I.modulus + 1); linarith
      refine ⟨c s, mem_image_of_mem _ sS, farR _ ?_⟩
      have cre : (c s).re = (a s).re := by rw [ca]; simp [τ]
      rw [cre, are3 s s1]
      have := le_max_right (max 1 S) (C - I.modulus + 1)
      linarith
    have : z = c r := by rw [ca, er]
    rw [this]
    exact tp.subset_left_of_subset_union Ro Lo LR.symm us far (mem_image_of_mem _ rS)
  set W : Set ℂ := Lf ∩ upSet a ∩ downSet c with hW
  have Wo : IsOpen W := (Lo.inter aU).inter cD
  have inW : ∀ z ∈ V, z ∈ Lf → z ∈ closure (upSet a) → z ∈ closure (downSet c) → z ∈ W := by
    intro z zV zL zu zd
    refine ⟨⟨zL, mem_up pa zu fun h => ?_⟩, mem_down pc zd fun h => ?_⟩
    · exact Set.disjoint_left.1 LR zL (Va z zV h)
    · exact Set.disjoint_left.1 LR zL (Vcc z zV h)
  have vtV : v t ∈ V := ⟨vre, hreg⟩
  have vtW : v t ∈ W := inW _ vtV vL (gin t tI).1 (gin t tI).2
  have VW : V ⊆ W := by
    refine Vc.subset_of_closure_inter_subset Wo ⟨v t, vtV, vtW⟩ fun z ⟨zc, zV⟩ => ?_
    have zu : z ∈ closure (upSet a) := closure_mono (fun y hy => hy.1.2) zc
    have zd : z ∈ closure (downSet c) := closure_mono (fun y hy => hy.2) zc
    obtain ⟨o1, o2⟩ := offD _ zu zd zV.1.1.le
    have zx : z ≠ x := fun h => xnot (h ▸ zV.2)
    refine inW z zV ?_ zu zd
    rcases cov z o1 o2 zx with h | h
    · exact h
    · obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 zc _ Ro h
      exact (Set.disjoint_left.1 LR y2.1.1 y1).elim
  -- but it has points near the landing point of line 2
  obtain ⟨um, hum, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (Complex.continuous_re.comp_continuousOn
      (line_facts I J A T hg.markI hg.line hg.time hg.stub).1)
  set R : ℝ := (α um).re with hR
  have hmaxR : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re ≤ R := fun u hu => hmax hu
  have R0 : 0 ≤ R := (hre um hum).1
  have Rm : R < I.modulus := (hre um hum).2
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 Ro (v 1) v1R
  set e : ℝ := min (δ / 2) ((I.modulus - R) / 2) with he
  have ee : 0 < e := lt_min (by linarith) (by linarith)
  set z : ℂ := v 1 - (e : ℂ) with hz
  have zre : z.re = I.modulus - e := by rw [hz]; simp [gv1]
  have zR : z.re ∈ Ioo R I.modulus := by
    rw [zre]
    have := min_le_right (δ / 2) ((I.modulus - R) / 2)
    exact ⟨by linarith, by linarith⟩
  have zV : z ∈ V := ⟨⟨lt_of_le_of_lt R0 zR.1, zR.2⟩,
    IGBlueprint.Root79TailDeep.high_region hg hc R0 Rm hmaxR zR⟩
  have zRt : z ∈ Rt := by
    refine hδ ?_
    rw [mem_ball, dist_eq_norm, hz, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg ee.le]
    have := min_le_left (δ / 2) ((I.modulus - R) / 2)
    linarith
  exact Set.disjoint_left.1 LR (VW zV).1.1 zRt

/-- `PassForce` of the root of the force mark. -/
theorem passForce : PassForce := passForce_of passForceOnPiece

end IGBlueprint.Root79Pass

#check (IGBlueprint.Root79Pass.passForceOnPiece : IGBlueprint.Root79XCover.PassForceOnPiece)
