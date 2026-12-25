import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.S08DA

/-!
# Piece 8g, part B: a Jordan domain from a line below its translate

`L` is a proper line without contacts with its translate `L + 2πi`. The region between them is mapped by `z ↦ exp (z/2)` to a domain `W`
which is one of the two sides of the curve `{0, ∞} ∪ ± exp (L/2)` of the sphere; `1 / (ζ - p)`, with `p` on the other side, makes it a
bounded Jordan domain (`exists_jordan`). On `W` the square is the inverse of the double cover onto the slit plane.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc isJordanCurve_arc_union)
open LQGMetric.JordanMap (IsJordanCurve)
open scoped Real

namespace MoT.S08G
open MoT.S08C MoT.S08D
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- An arc from `T 0 = -1/p` to `T ∞ = 0`: the image of the path `E` under `1 / (ζ - p)`. -/
def tArc (E : ℝ → ℂ) (p : ℂ) (u : ℝ) : ℂ := if u ≤ 0 then (0 - p)⁻¹ else if 1 ≤ u then 0 else (E (lt u) - p)⁻¹

section Arc
variable {E : ℝ → ℂ} {p : ℂ} (hc : Continuous E) (hi : Function.Injective E) (h0 : ∀ t, E t ≠ 0) (hp : ∀ t, E t ≠ p) (hp0 : p ≠ 0)
  (hlo : Tendsto E atBot (𝓝 0)) (hhi : Tendsto E atTop (Bornology.cobounded ℂ))

theorem tArc_zero : tArc E p 0 = (0 - p)⁻¹ := by simp [tArc]
theorem tArc_one : tArc E p 1 = 0 := by simp [tArc]
theorem tArc_mid {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : tArc E p u = (E (lt u) - p)⁻¹ := by
  rw [tArc, ite_eq_right (not_le.2 hu.1), ite_eq_right (not_le.2 hu.2)]

include hc hi h0 hp hp0 hlo hhi

theorem isArc_tArc : IsArcFrom (tArc E p) (0 - p)⁻¹ 0 := by
  refine ⟨fun t ht => ?_, ?_, tArc_zero, tArc_one⟩
  · rcases Icc_cases ht with rfl | rfl | ht'
    · have h1 : Tendsto (tArc E p) (𝓝[>] 0) (𝓝 (0 - p)⁻¹) := by
        refine (((hlo.comp tendsto_lt_zero).sub_const p).inv₀ (by simpa using hp0)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht using (tArc_mid ht).symm
      have h2 : ContinuousWithinAt (tArc E p) (insert 0 (Ioi 0)) 0 :=
        continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, tArc_zero]; exact h1)
      exact h2.mono fun x hx => hx.1.eq_or_lt.imp Eq.symm id
    · have h1 : Tendsto (tArc E p) (𝓝[<] 1) (𝓝 0) := by
        refine (tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded p).comp (hhi.comp tendsto_lt_one))).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht using (tArc_mid ht).symm
      have h2 : ContinuousWithinAt (tArc E p) (insert 1 (Iio 1)) 1 :=
        continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, tArc_one]; exact h1)
      exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id
    · have h1 : ContinuousAt (fun u => (E (lt u) - p)⁻¹) t :=
        ((hc.continuousAt.comp (continuousOn_lt.continuousAt (Ioo_mem_nhds ht'.1 ht'.2))).sub continuousAt_const).inv₀
          (sub_ne_zero.2 (hp _))
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu using (tArc_mid hu).symm
  · have a0 : ∀ u ∈ Ioo (0 : ℝ) 1, tArc E p u ≠ (0 - p)⁻¹ := fun u hu h => by
      rw [tArc_mid hu, inv_inj, sub_left_inj] at h; exact h0 _ h
    have a1 : ∀ u ∈ Ioo (0 : ℝ) 1, tArc E p u ≠ 0 := fun u hu => by
      rw [tArc_mid hu]; exact inv_ne_zero (sub_ne_zero.2 (hp _))
    have a2 : (0 - p)⁻¹ ≠ 0 := inv_ne_zero (by simpa using hp0)
    intro u hu v hv h
    rcases Icc_cases hu with rfl | rfl | hu' <;> rcases Icc_cases hv with rfl | rfl | hv'
    · rfl
    · rw [tArc_zero, tArc_one] at h; exact absurd h a2
    · rw [tArc_zero] at h; exact absurd h.symm (a0 v hv')
    · rw [tArc_zero, tArc_one] at h; exact absurd h.symm a2
    · rfl
    · rw [tArc_one] at h; exact absurd h.symm (a1 v hv')
    · rw [tArc_zero] at h; exact absurd h (a0 u hu')
    · rw [tArc_one] at h; exact absurd h (a1 u hu')
    · rw [tArc_mid hu', tArc_mid hv', inv_inj, sub_left_inj] at h
      exact lt_strictMono.injOn hu' hv' (hi h)

omit hc hi h0 hp hp0 hlo hhi in
theorem arc_tArc : arc (tArc E p) = {(0 - p)⁻¹, 0} ∪ range fun t => (E t - p)⁻¹ := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases Icc_cases hu with rfl | rfl | hu'
    · exact Or.inl (Or.inl tArc_zero)
    · exact Or.inl (Or.inr tArc_one)
    · exact Or.inr ⟨lt u, (tArc_mid hu').symm⟩
  · rintro ((rfl | rfl) | ⟨t, rfl⟩)
    · exact ⟨0, by simp, tArc_zero⟩
    · exact ⟨1, by simp, tArc_one⟩
    · obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt t
      exact ⟨u, Ioo_subset_Icc_self hu, tArc_mid hu⟩

end Arc

variable {L : ℝ → ℂ}

/-- The path `exp (L/2)`. -/
def hf (L : ℝ → ℂ) (t : ℝ) : ℂ := Complex.exp (L t / 2)

/-- The image of the region between the line and its translate. -/
def Wd (L : ℝ → ℂ) : Set ℂ := (fun z => Complex.exp (z / 2)) '' Gap L (IGBlueprint.deck 1 ∘ L)

theorem hf_sq (t : ℝ) : hf L t ^ 2 = Complex.exp (L t) := by rw [hf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

section Line
variable (hL : ProperLine L) (hB : Below L (IGBlueprint.deck 1 ∘ L)) (hN : contactPairs L = ∅)
  (hinj : Function.Injective fun t => Complex.exp (L t))
include hL hB

theorem isPreconnected_gap (h : contactPairs L = ∅) : IsPreconnected (Gap L (IGBlueprint.deck 1 ∘ L)) := by
  have hS := connected_of_empty hL hB h
  have hb := bijOn_gap hL hB
  obtain ⟨w, hw⟩ := hS.nonempty
  obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
  have h1 := image_component Complex.continuous_exp Complex.isOpenMap_exp (isOpen_Gap hL (N29_2.properLine_deck hL 1)) hb hz
  rw [hS.isPreconnected.connectedComponentIn hw] at h1
  have h2 : connectedComponentIn (Gap L (IGBlueprint.deck 1 ∘ L)) z = Gap L (IGBlueprint.deck 1 ∘ L) := by
    refine Subset.antisymm (connectedComponentIn_subset _ _) fun v hv => ?_
    obtain ⟨v', h3, h4⟩ := h1.symm ▸ hb.mapsTo hv
    rwa [← hb.injOn (connectedComponentIn_subset _ _ h3) hv h4]
  rw [← h2]; exact isPreconnected_connectedComponentIn

/-- The square maps `W` bijectively onto the slit plane. -/
theorem sq_bijOn : BijOn (fun ζ : ℂ => ζ ^ 2) (Wd L) (Slit L) := by
  have hb := bijOn_gap hL hB
  have e : ∀ z : ℂ, Complex.exp (z / 2) ^ 2 = Complex.exp z := fun z => by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; simp only [e]; exact hb.mapsTo hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
    simp only [e] at h
    rw [hb.injOn hz hz' h]
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
    exact ⟨_, ⟨z, hz, rfl⟩, e z⟩

theorem isOpen_Wd : IsOpen (Wd L) := by
  have h1 : (fun z : ℂ => Complex.exp (z / 2)) = Complex.exp ∘ fun z => (2 : ℂ)⁻¹ * z := by funext z; simp [div_eq_inv_mul]
  rw [Wd, h1, image_comp]
  exact Complex.isOpenMap_exp _ ((Homeomorph.mulLeft₀ (2 : ℂ)⁻¹ (by norm_num)).isOpenMap _ (isOpen_Gap hL (N29_2.properLine_deck hL 1)))

theorem Wd_ne {ζ : ℂ} (h : ζ ∈ Wd L) : ζ ≠ 0 := by obtain ⟨z, -, rfl⟩ := h; exact Complex.exp_ne_zero _

theorem Wd_neg {ζ : ℂ} (h : ζ ∈ Wd L) : -ζ ∉ Wd L := fun h' => by
  have h1 := (sq_bijOn hL hB).injOn h h' (by simp)
  exact Wd_ne hL hB h (self_eq_neg.1 h1)

/-- The two sides of the curve. -/
theorem Wd_cover {ζ : ℂ} : ζ ∈ Wd L ∨ -ζ ∈ Wd L ↔ ζ ≠ 0 ∧ ∀ t, ζ ≠ hf L t ∧ ζ ≠ -hf L t := by
  have hb := sq_bijOn hL hB
  have e : ζ ^ 2 ∈ Slit L ↔ ζ ≠ 0 ∧ ∀ t, ζ ≠ hf L t ∧ ζ ≠ -hf L t := by
    simp only [Slit, mem_compl_iff, mem_insert_iff, not_or, mem_image, mem_range, exists_exists_eq_and, not_exists, ← hf_sq,
      pow_eq_zero_iff two_ne_zero, sq_eq_sq_iff_eq_or_eq_neg]
    refine and_congr_right fun _ => forall_congr' fun t => ?_
    exact and_congr (not_congr eq_comm) (not_congr ⟨fun h1 => by rw [h1, neg_neg], fun h1 => by rw [h1, neg_neg]⟩)
  rw [← e]
  constructor
  · rintro (h | h)
    · exact hb.mapsTo h
    · have := hb.mapsTo h; simpa using this
  · intro h
    obtain ⟨ζ', h1, h2⟩ := hb.surjOn h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inr (h3 ▸ h1)

include hN hinj

/-- The point of `W` over a point of the slit plane tends to `∞` or `0` with it; the region is one side of a Jordan curve. -/
theorem exists_jordan : ∃ (p : ℂ) (φ : ℂ → ℂ), p ≠ 0 ∧ p ∉ Wd L ∧ (∀ t, hf L t ≠ p ∧ -hf L t ≠ p) ∧ ContinuousOn φ (closedBall 0 1) ∧
    InjOn φ (closedBall 0 1) ∧ DifferentiableOn ℂ φ (ball 0 1) ∧ φ '' ball 0 1 = (fun ζ => (ζ - p)⁻¹) '' Wd L ∧
    φ '' sphere 0 1 = {(0 - p)⁻¹, 0} ∪ ((range fun t => (hf L t - p)⁻¹) ∪ range fun t => (-hf L t - p)⁻¹) := by
  have hWo := isOpen_Wd hL hB
  have hWc : IsPreconnected (Wd L) := (isPreconnected_gap hL hB hN).image _ (by fun_prop)
  obtain ⟨w, hw⟩ := (connected_of_empty hL hB hN).nonempty
  obtain ⟨q, hq, -⟩ := (sq_bijOn hL hB).surjOn hw
  set p := -q with hpq
  have hp0 : p ≠ 0 := neg_ne_zero.2 (Wd_ne hL hB hq)
  have hpW : p ∉ Wd L := Wd_neg hL hB hq
  have hpE := ((Wd_cover hL hB (ζ := p)).1 (Or.inr (by rwa [hpq, neg_neg]))).2
  have hne : ∀ ζ ∈ Wd L, ζ - p ≠ 0 := fun ζ hζ h => hpW (sub_eq_zero.1 h ▸ hζ)
  set T : ℂ → ℂ := fun ζ => (ζ - p)⁻¹ with hT
  have hTi : ∀ x y, T x = T y → x = y := fun x y h => sub_left_injective (inv_injective h)
  have ec : Continuous (hf L) := by unfold hf; exact (hL.cont.div_const 2).cexp
  have ei : Function.Injective (hf L) := fun s t h => hinj (by simp only [← hf_sq, h])
  have e0 : ∀ t, hf L t ≠ 0 := fun t => Complex.exp_ne_zero _
  have en : ∀ t, ‖hf L t‖ = Real.exp ((L t).re / 2) := fun t => by rw [hf, Complex.norm_exp]; simp
  have elo : Tendsto (hf L) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [en]
    exact Real.tendsto_exp_atBot.comp (hL.lo.atBot_div_const two_pos)
  have ehi : Tendsto (hf L) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]; simp only [en]
    exact Real.tendsto_exp_atTop.comp (hL.hi.atTop_div_const two_pos)
  have a1 := isArc_tArc ec ei e0 (fun t => (hpE t).1.symm) hp0 elo ehi
  have a2 := isArc_tArc (E := fun t => -hf L t) ec.neg (neg_injective.comp ei) (fun t => neg_ne_zero.2 (e0 t))
    (fun t => (hpE t).2.symm) hp0 (by simpa using elo.neg) (tendsto_neg_cobounded.comp ehi)
  have hcross : ∀ s t, hf L s ≠ -hf L t := fun s t h => by
    have h1 : s = t := hinj (by simp only [← hf_sq, h, neg_sq])
    rw [h1] at h; exact e0 t (self_eq_neg.1 h)
  have hJ := isJordanCurve_arc_union a1 a2 (by
    rw [arc_tArc, arc_tArc]
    rintro w ⟨h1 | ⟨s, rfl⟩, h2 | ⟨t, h2⟩⟩
    · exact h1
    · exact h1
    · exact h2
    · exact absurd (hTi _ _ h2).symm (hcross s t))
  set Γ := arc (tArc (hf L) p) ∪ arc (tArc (fun t => -hf L t) p) with hΓ
  have hΓe : Γ = {(0 - p)⁻¹, 0} ∪ ((range fun t => (hf L t - p)⁻¹) ∪ range fun t => (-hf L t - p)⁻¹) := by
    rw [hΓ, arc_tArc, arc_tArc]; ext w; simp only [mem_union]; tauto
  -- the image of a set off `p` under `T` is open
  have hTo : ∀ V : Set ℂ, IsOpen V → p ∉ V → IsOpen (T '' V) := fun V hV hpV => by
    have h1 : T '' V = {y | y ≠ 0} ∩ (fun y => p + y⁻¹) ⁻¹' V := by
      ext y
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        refine ⟨inv_ne_zero fun h => hpV (sub_eq_zero.1 h ▸ hζ), ?_⟩
        show p + (ζ - p)⁻¹⁻¹ ∈ V
        rwa [inv_inv, add_sub_cancel]
      · rintro ⟨hy, h⟩
        exact ⟨_, h, by simp [hT]⟩
    rw [h1]
    exact ContinuousOn.isOpen_inter_preimage (continuousOn_const.add (continuousOn_id.inv₀ fun y hy => hy)) isOpen_ne hV
  set U := T '' Wd L with hU
  set U' := T '' ((-Wd L) \ {p}) with hU'
  have hUo : IsOpen U := hTo _ hWo hpW
  have hoff : ∀ y, y ∈ Γᶜ ↔ y ∈ U ∨ y ∈ U' := by
    intro y
    have hy : y = 0 ∨ ∃ ζ, ζ ≠ p ∧ T ζ = y := by
      by_cases h : y = 0
      · exact Or.inl h
      · exact Or.inr ⟨p + y⁻¹, by simpa using h, by simp [hT]⟩
    rcases hy with rfl | ⟨ζ, hζ, rfl⟩
    · refine iff_of_false (fun h => h (by rw [hΓe]; exact Or.inl (Or.inr rfl))) ?_
      rintro (⟨ζ, hζ, h⟩ | ⟨ζ, hζ, h⟩)
      · exact hne ζ hζ (inv_eq_zero.1 h)
      · exact hζ.2 (sub_eq_zero.1 (inv_eq_zero.1 h))
    · have h1 : T ζ ∈ U ↔ ζ ∈ Wd L := ⟨fun ⟨x, hx, h⟩ => hTi _ _ h ▸ hx, fun h => ⟨ζ, h, rfl⟩⟩
      have h2 : T ζ ∈ U' ↔ -ζ ∈ Wd L := ⟨fun ⟨x, hx, h⟩ => hTi _ _ h ▸ hx.1, fun h => ⟨ζ, ⟨h, hζ⟩, rfl⟩⟩
      rw [h1, h2, Wd_cover hL hB, hΓe]
      simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, mem_range, not_or, not_exists]
      have h3 : T ζ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hζ)
      constructor
      · rintro ⟨⟨h4, -⟩, h5, h6⟩
        exact ⟨fun h => h4 (by rw [h]), fun t => ⟨fun h => h5 t (by rw [← h]), fun h => h6 t (by rw [← h])⟩⟩
      · rintro ⟨h4, h5⟩
        exact ⟨⟨fun h => h4 (hTi _ _ h), h3⟩, fun t h => (h5 t).1 (hTi _ _ h).symm, fun t h => (h5 t).2 (hTi _ _ h).symm⟩
  have hdis : ∀ y ∈ U, y ∉ U' := by
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨x, hx, h⟩
    rw [hTi _ _ h] at hx; exact Wd_neg hL hB hζ hx.1
  have hUc : IsPreconnected U := hWc.image _ ((continuousOn_id.sub continuousOn_const).inv₀ hne)
  have hTq : T q ∈ U := ⟨q, hq, rfl⟩
  have hcomp : connectedComponentIn Γᶜ (T q) = U := by
    refine Subset.antisymm ?_ (hUc.subset_connectedComponentIn hTq fun y hy => (hoff y).2 (Or.inl hy))
    have hoU' : IsOpen U' := hTo _ (hWo.neg.sdiff isClosed_singleton) (by simp)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo hoU' (disjoint_left.2 hdis)
      (fun y hy => (hoff y).1 (connectedComponentIn_subset _ _ hy)) ⟨T q, mem_connectedComponentIn ((hoff _).2 (Or.inl hTq)), hTq⟩
  have hUb : Bornology.IsBounded U := by
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hWo.neg p (by show -p ∈ Wd L; rwa [hpq, neg_neg])
    refine (isBounded_iff_forall_norm_le.2 ⟨r⁻¹, ?_⟩)
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [hT, norm_inv]
    refine inv_anti₀ hr ?_
    by_contra! h
    exact Wd_neg hL hB hζ (hrs (mem_ball_iff_norm.2 h))
  obtain ⟨φ, h1, h2, h3, -, h4, h5⟩ := InteractingSLE.Foundations.Schoenflies.schoenflies_disc hJ ((hoff _).2 (Or.inl hTq))
    (by rw [hcomp]; exact hUb)
  exact ⟨p, φ, hp0, hpW, fun t => ⟨(hpE t).1.symm, (hpE t).2.symm⟩, h1, h2, h3, h4.trans hcomp, h5.trans hΓe⟩

end Line

end MoT.S08G
