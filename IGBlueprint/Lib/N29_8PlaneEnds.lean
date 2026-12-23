import IGBlueprint.Lib.N29_8PlaneImg
import IGBlueprint.Lib.N29_8GeoClock

/-!
# Node 29.8, from the plane to the fibres: the clock of a code

`mob_dil`: a real Möbius map which fixes `0` and `∞` along two sequences is a dilation. `ends`: the clock of a code has
the ends of the stretch of the second ray in the lens. `exists_reclock`: the change of clock. `reads`: a code reads the
position of the second ray in the lens.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo

open QuantumZipper.CA (realMobius) in
/-- **A real Möbius map which fixes `0` and `∞` along two sequences is a dilation.** -/
theorem mob_dil {a b c d : ℝ} (hdet : 0 < a * d - b * c) {ι : Type*} {F F' : Filter ι} [NeBot F] [NeBot F'] {z : ι → ℂ}
    (hH : ∀ᶠ i in F, z i ∈ H) (h0 : Tendsto z F (𝓝 0)) (h1 : Tendsto (fun i => realMobius a b c d (z i)) F (𝓝 0))
    (hH' : ∀ᶠ i in F', z i ∈ H) (h2 : Tendsto (fun i => ‖z i‖) F' atTop)
    (h3 : Tendsto (fun i => ‖realMobius a b c d (z i)‖) F' atTop) :
    ∃ s : ℝ, 0 < s ∧ ∀ z ∈ H, realMobius a b c d z = s * z := by
  have key : ∀ z ∈ H, realMobius a b c d z * (c * z + d) = a * z + b := fun z hz => by
    have := QuantumZipper.CA.realMobius_denom_ne_zero hdet hz
    unfold realMobius; exact div_mul_cancel₀ _ this
  have hb : (b : ℂ) = 0 := by
    have e1 : Tendsto (fun i => realMobius a b c d (z i) * (c * z i + d)) F (𝓝 (0 * (c * 0 + d))) :=
      h1.mul ((h0.const_mul _).add_const _)
    have e2 : Tendsto (fun i => a * z i + b) F (𝓝 ((a : ℂ) * 0 + b)) := (h0.const_mul _).add_const _
    have := tendsto_nhds_unique e1 (e2.congr' (hH.mono fun i hi => (key _ hi).symm))
    simpa using this.symm
  have hc : (c : ℂ) = 0 := by
    have i1 : Tendsto (fun i => (z i)⁻¹) F' (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h2)
    have i2 : Tendsto (fun i => (realMobius a b c d (z i))⁻¹) F' (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h3)
    have e1 : Tendsto (fun i => c + d * (z i)⁻¹) F' (𝓝 ((c : ℂ) + d * 0)) := (i1.const_mul _).const_add _
    have e2 : Tendsto (fun i => a * (realMobius a b c d (z i))⁻¹ + b * ((realMobius a b c d (z i))⁻¹ * (z i)⁻¹)) F'
        (𝓝 ((a : ℂ) * 0 + b * (0 * 0))) := (i2.const_mul _).add ((i2.mul i1).const_mul _)
    have := tendsto_nhds_unique e1 (e2.congr' (by
      filter_upwards [hH', h2.eventually_gt_atTop 0, h3.eventually_gt_atTop 0] with i hi hz hm
      have hz' := norm_pos_iff.1 hz
      have hm' := norm_pos_iff.1 hm
      have := key _ hi
      field_simp
      linear_combination -this))
    simpa using this
  have hb' : b = 0 := by exact_mod_cast hb
  have hc' : c = 0 := by exact_mod_cast hc
  subst hb'; subst hc'
  have had : 0 < a * d := by linarith
  have hd : d ≠ 0 := fun h => by rw [h, mul_zero] at had; exact lt_irrefl _ had
  refine ⟨a / d, ?_, fun z hz => ?_⟩
  · have h4 : a / d = a * d / (d * d) := by field_simp
    rw [h4]; exact div_pos had (mul_self_pos.2 hd)
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  unfold realMobius
  rw [Complex.ofReal_zero, zero_mul, zero_add, add_zero, Complex.ofReal_div]
  ring

/-- The good times of a code. -/
def onSet (M : ℝ → ℂ) (F : C(Hs, ℂ)) (r : RawCurve) (χ : C(unitInterval, ℝ)) : Set unitInterval :=
  {u | r u ∈ half ∧ χ u ∈ Ioo (0 : ℝ) 1 ∧ ext0 F (value (r u)) = M (lt (χ u))}

variable {e : PlaneRay} {l : Lens} {b : Passage} {t₀ t₁ : ℝ} {χ' : ℝ → ℝ} {ρ : ℝ → ℂ} {F : C(Hs, ℂ)} {r : RawCurve}
  {χ : C(unitInterval, ℝ)}

theorem PathOK.dense' (h : PathOK e.tipLog F r χ) : Dense (onSet e.tipLog F r χ) := by
  refine (isBasis_countableBasis unitInterval).dense_iff.2 fun B hB _ => ?_
  obtain ⟨i, hi, hr⟩ := h.dense B hB
  exact ⟨_, hi, hr, (h.on i hr).1, (h.on i hr).2⟩

theorem value_mem {x : Sph} (h : x ∈ half) : value x ∈ H ∧ pt (value x) = x := by
  obtain ⟨z, hz, rfl⟩ := h; exact ⟨hz, rfl⟩

section
variable (hT : Trip e l b t₀ t₁ χ' ρ) (hV : range F = points l.dom) (h : PathOK e.tipLog F r χ)
include hT hV h

omit h in
/-- **A code reads the position of the ray in the lens.** -/
theorem reads {u : unitInterval} (hu : u ∈ onSet e.tipLog F r χ) :
    χ u ∈ Ioo t₀ t₁ ∧ l.liftMap (posIn l e (lt (χ u))) = ext0 F (value (r u)) := by
  obtain ⟨h1, h2, h3⟩ := hu
  have h4 : ext0 F (value (r u)) ∈ points l.dom := by
    rw [← hV, ← ext0_image]; exact mem_image_of_mem _ (value_mem h1).1
  obtain ⟨w, hw, h5⟩ := hT.ok.surj h4
  have h6 : lt (χ u) ∈ timesIn l e := ⟨w, H_sub hw, h5.trans h3⟩
  have h7 := hT.mem_iff.1 h6
  rw [il_lt h2] at h7
  exact ⟨h7, (Trip.pos_spec h6).2.trans h3.symm⟩

/-- **The clock of a code has the ends of the stretch.** -/
theorem ends (hd : ∀ s t : ℝ, s < t → Icc s t ⊆ timesIn l e → ∃ r ∈ Ioo s t, posIn l e r ∈ H) :
    χ 0 = t₀ ∧ χ 1 = t₁ ∧ ∀ u, χ u ∈ Icc t₀ t₁ := by
  have hall : ∀ u, χ u ∈ Icc t₀ t₁ := fun u => by
    have h1 : closure (onSet e.tipLog F r χ) ⊆ χ ⁻¹' Icc t₀ t₁ :=
      closure_minimal (fun u hu => Ioo_subset_Icc_self (reads hT hV hu).1) (isClosed_Icc.preimage χ.continuous)
    rw [h.dense'.closure_eq] at h1
    exact h1 (mem_univ u)
  have hsome : ∀ x y : ℝ, t₀ ≤ x → x < y → y ≤ t₁ → ∃ v ∈ Ioo x y, v ∈ Ioo (χ 0) (χ 1) := by
    intro x y hx hxy hy
    obtain ⟨x', h1, h2⟩ := exists_between hxy
    obtain ⟨y', h3, h4⟩ := exists_between h2
    have hx' : x' ∈ Ioo t₀ t₁ := ⟨hx.trans_lt h1, h2.trans_le hy⟩
    have hy' : y' ∈ Ioo t₀ t₁ := ⟨hx'.1.trans h3, h4.trans_le hy⟩
    have hlt := lt_strictMono (hT.sub hx') (hT.sub hy') h3
    obtain ⟨s, hs, hsH⟩ := hd _ _ hlt fun s hs => by
      rw [hT.mem_iff]
      refine ⟨hx'.1.trans_le ?_, lt_of_le_of_lt ?_ hy'.2⟩
      · rw [← il_lt (hT.sub hx')]; exact il_mono.monotone hs.1
      · rw [← il_lt (hT.sub hy')]; exact il_mono.monotone hs.2
    have hsI : il s ∈ Ioo x' y' := by
      constructor
      · rw [← il_lt (hT.sub hx')]; exact il_mono hs.1
      · rw [← il_lt (hT.sub hy')]; exact il_mono hs.2
    have hst : s ∈ timesIn l e := by rw [hT.mem_iff]; exact ⟨hx'.1.trans hsI.1, hsI.2.trans hy'.2⟩
    have h5 : l.liftMap (posIn l e s) ∈ range F := by rw [hV]; exact hT.ok.maps hsH
    obtain ⟨z, hz⟩ := h5
    exact ⟨il s, ⟨h1.trans hsI.1, hsI.2.trans h4⟩, h.cover s z (hz.trans (Trip.pos_spec hst).2)⟩
  refine ⟨le_antisymm ?_ (hall 0).1, le_antisymm (hall 1).2 ?_, hall⟩
  · by_contra hcon
    obtain ⟨v, hv, hv'⟩ := hsome _ _ le_rfl (not_le.1 hcon) (hall 0).2
    exact lt_asymm hv.2 hv'.1
  · by_contra hcon
    obtain ⟨v, hv, hv'⟩ := hsome _ _ (hall 1).1 (not_le.1 hcon) le_rfl
    exact lt_asymm hv.1 hv'.2

/-- **The change of clock.** -/
theorem exists_reclock (hd : ∀ s t : ℝ, s < t → Icc s t ⊆ timesIn l e → ∃ r ∈ Ioo s t, posIn l e r ∈ H) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MonotoneOn φ (Icc 0 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc (0 : ℝ) 1) ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ u : unitInterval, χ' (φ u) = χ u := by
  obtain ⟨h0, h1, hall⟩ := ends hT hV h hd
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmap : ∀ u ∈ Icc (0 : ℝ) 1, χ' u ∈ Icc t₀ t₁ := fun u hu =>
    ⟨hT.trav.zero ▸ hT.trav.mono.monotoneOn m0 hu hu.1, hT.trav.one ▸ hT.trav.mono.monotoneOn hu m1 hu.2⟩
  let g : Icc (0 : ℝ) 1 → Icc t₀ t₁ := fun u => ⟨χ' u, hmap u u.2⟩
  have hg : StrictMono g := fun u v huv => hT.trav.mono u.2 v.2 huv
  have hgs : Function.Surjective g := fun t => by
    have h2 := intermediate_value_Icc zero_le_one hT.trav.cont
    rw [hT.trav.zero, hT.trav.one] at h2
    obtain ⟨w, hw, h3⟩ := h2 t.2
    exact ⟨⟨w, hw⟩, Subtype.ext h3⟩
  set E := hg.orderIsoOfSurjective g hgs with hE
  have hEc : Continuous E.symm := E.symm.continuous
  let ψ : unitInterval → unitInterval := fun u => E.symm ⟨χ u, hall u⟩
  have hψc : Continuous ψ := hEc.comp (χ.continuous.subtype_mk _)
  have hψ : ∀ u : unitInterval, χ' (ψ u) = χ u := fun u => congrArg Subtype.val (E.apply_symm_apply ⟨χ u, hall u⟩)
  have hψm : Monotone ψ := fun u v huv => E.symm.monotone (show (⟨χ u, hall u⟩ : Icc t₀ t₁) ≤ ⟨χ v, hall v⟩ from h.mono (u, v) huv)
  have hφ : ∀ u : unitInterval, IccExtend zero_le_one (fun u => (ψ u : ℝ)) (u : ℝ) = ψ u := fun u => IccExtend_val _ _ u
  have hinj := hT.trav.mono.injOn
  refine ⟨IccExtend zero_le_one fun u => (ψ u : ℝ), ?_, ?_, fun u hu => ?_, ?_, ?_, fun u => ?_⟩
  · exact (continuous_subtype_val.comp hψc).Icc_extend'.continuousOn
  · exact ((show Monotone fun u => (ψ u : ℝ) from fun u v huv => hψm huv).IccExtend _).monotoneOn _
  · exact (ψ (projIcc 0 1 zero_le_one u)).2
  · have := hφ 0
    refine (show IccExtend zero_le_one (fun u => (ψ u : ℝ)) (0 : ℝ) = _ from this).trans ?_
    exact hinj (ψ 0).2 m0 (by rw [hψ, h0, hT.trav.zero])
  · have := hφ 1
    refine (show IccExtend zero_le_one (fun u => (ψ u : ℝ)) (1 : ℝ) = _ from this).trans ?_
    exact hinj (ψ 1).2 m1 (by rw [hψ, h1, hT.trav.one])
  · rw [hφ, hψ]

end

end IGBlueprint.Lib.N29_8Plane
