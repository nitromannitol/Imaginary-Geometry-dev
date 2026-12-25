import MoT.S03J2B
import MoT.S03J2C
import MoT.S03A11A
import MoT.S03A4
import MoT.S05M6

/-!
# 3.J3, part D: from almost every automorphism to every one

`k = h ∘ ψ' + Q log |ψ'|` is one of the readings of `h`. From its area `m` the area in the further chart `ψ_g` is the image of `m` under
`ψ_g⁻¹`; for almost every `g` the rule `R` gives the field in this chart, and the chart `ψ_g⁻¹` leads back to `k`. So the law of
the result under a finite measure equivalent to Haar measure is carried by the point `k`, and `S03A11.exists_pick` reads it.
Used from 3.A4a: `S03A4.area_chart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03J2

open MoT.S03S1 MoT.Sk03 MoT.S03A11

variable {U : Window} {Φ : ℂ → ℂ} {γ : ℝ}

theorem act_inv (hΦ : ConfOnto Φ U hWin) (g : Grp) : EqOn (act Φ U g ∘ act Φ U g⁻¹) id (points U) := by
  intro z hz
  rw [← act_mul hΦ g g⁻¹ hz, mul_inv_cancel, act_one hΦ hz]

theorem act_inv' (hΦ : ConfOnto Φ U hWin) (g : Grp) : EqOn (act Φ U g⁻¹ ∘ act Φ U g) id (points U) := by
  intro z hz
  rw [← act_mul hΦ g⁻¹ g hz, inv_mul_cancel, act_one hΦ hz]

theorem measurable_act_one (hΦ : ConfOnto Φ U hWin) {z : ℂ} (hz : z ∈ points U) : Measurable fun g : Grp => act Φ U g z := by
  have h := (measurable_act hΦ).comp (measurable_prodMk_right (y := z) (α := Grp))
  convert h using 1
  funext g
  exact (indicator_of_mem hz _).symm

/-- The area `m` seen in the chart `ψ_g`. -/
def moved (Φ : ℂ → ℂ) (U : Window) (κ : Kernel (Measure ℂ) ℂ) (q : Measure ℂ × Grp) : Measure ℂ :=
  (κ q.1).map ((points U).indicator (act Φ U q.2⁻¹))

theorem measurable_ind (hΦ : ConfOnto Φ U hWin) (g : Grp) : Measurable ((points U).indicator (act Φ U g)) :=
  (measurable_act hΦ).comp (measurable_prodMk_left (x := g))

theorem measurable_moved (hΦ : ConfOnto Φ U hWin) (κ : Kernel (Measure ℂ) ℂ) [IsSFiniteKernel κ] : Measurable (moved Φ U κ) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hS : MeasurableSet {p : (Measure ℂ × Grp) × ℂ | (points U).indicator (act Φ U p.1.2⁻¹) p.2 ∈ B} :=
    ((measurable_act hΦ).comp ((measurable_fst.snd.inv).prodMk measurable_snd)) hB
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst (measurable_fst (β := Grp))) hS
  convert h using 1
  funext q
  rw [Kernel.comap_apply]
  exact Measure.map_apply (measurable_ind hΦ _) hB

/-- The area in the chart `ψ_g` is the moved area. -/
theorem moved_eq (hγ : γ ∈ Ioo 0 2) (hΦ : ConfOnto Φ U hWin) {κ : Kernel (Measure ℂ) ℂ}
    (hκ : ∀ m : Measure ℂ, (∀ K, IsCompact K → K ⊆ points U → m K < ⊤) → ∀ B, MeasurableSet B → κ m B = m (B ∩ points U))
    {k : Fld U} (hk : AreaGood γ k) (g : Grp) : moved Φ U κ (qArea γ k, g) = qArea γ (chg γ U (act Φ U g) k) := by
  obtain ⟨h1, h2⟩ := S03A4.area_chart hγ hk (act_onto hΦ g).conf
  have hUm : MeasurableSet (points U) := U.isOpen.measurableSet
  ext B hB
  have hBm := measurable_ind hΦ g⁻¹ hB
  have e1 : moved Φ U κ (qArea γ k, g) B = qArea γ k (((points U).indicator (act Φ U g⁻¹)) ⁻¹' B ∩ points U) := by
    unfold moved
    rw [Measure.map_apply (measurable_ind hΦ _) hB]
    exact hκ _ hk.lim.2.1 _ hBm
  have e2 : qArea γ (chg γ U (act Φ U g) k) B = qArea γ (chg γ U (act Φ U g) k) (B ∩ points U) :=
    (measure_inter_conull h1.lim.1).symm
  rw [e1, e2, h2 _ inter_subset_right (hB.inter hUm)]
  congr 1
  ext z
  constructor
  · rintro ⟨a, hz⟩
    have a' : act Φ U g⁻¹ z ∈ B := by rwa [mem_preimage, indicator_of_mem hz] at a
    exact ⟨act Φ U g⁻¹ z, ⟨a', (act_onto hΦ _).2.mapsTo hz⟩, act_inv hΦ g hz⟩
  · rintro ⟨w, ⟨hw, hwU⟩, rfl⟩
    have h3 := (act_onto hΦ g).2.mapsTo hwU
    refine ⟨?_, h3⟩
    rw [mem_preimage, indicator_of_mem h3]
    have h4 : act Φ U g⁻¹ (act Φ U g w) = w := act_inv' hΦ g hwU
    rwa [h4]

/-- **Reading the common value.** If `V(m, g) = k` for almost every `g`, then `k` is a measurable function of `m`. -/
theorem exists_read {M G F : Type} [MeasurableSpace M] [MeasurableSpace G] [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    (μ : Measure G) [SFinite μ] [NeZero μ] {V : M × G → F} (hV : Measurable V) :
    ∃ R' : M → F, Measurable R' ∧ ∀ m k, (∀ᵐ g ∂μ, V (m, g) = k) → R' m = k := by
  obtain ⟨pick, hpick, hpick'⟩ := exists_pick F
  refine ⟨fun m => pick (μ.toFinite.map fun g => V (m, g)), ?_, fun m k hk => ?_⟩
  · refine hpick.comp ?_
    have h1 : (fun m => μ.toFinite.map fun g => V (m, g)) = fun m => (μ.toFinite.map (Prod.mk m)).map V := by
      funext m
      rw [Measure.map_map hV measurable_prodMk_left]
      rfl
    rw [h1]
    exact (Measure.measurable_map _ hV).comp Measurable.map_prodMk_left
  · have hm : Measurable fun g => V (m, g) := hV.comp measurable_prodMk_left
    have : IsProbabilityMeasure (μ.toFinite.map fun g => V (m, g)) :=
      ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    refine hpick' _ _ ((ae_map_iff hm.aemeasurable (measurableSet_singleton k)).2 ?_)
    rw [ae_toFinite]
    exact hk

/-- The field read in the chart `ψ_g`, carried back by `ψ_g⁻¹`. -/
def reading (γ : ℝ) (Φ : ℂ → ℂ) (U : Window) (κ : Kernel (Measure ℂ) ℂ) (R : Measure ℂ → Fld U) (q : Measure ℂ × Grp) : Fld U :=
  chg γ U (act Φ U q.2⁻¹) (R (moved Φ U κ q))

/-- A measurable field in a measurable family of charts. -/
theorem comp_family {X G : Type} [MeasurableSpace X] [MeasurableSpace G] (γ : ℝ) {V : Window} {F : G → ℂ → ℂ}
    (hc : ∀ g, Conf (F g) V U) (hF : ∀ z ∈ points V, Measurable fun g => F g z) {f : X → Fld U} (hf : Measurable f) {s : X → G}
    (hs : Measurable s) : Measurable fun x => chg γ V (F (s x)) (f x) := by
  have h1 := S05M6.measurable_chg_family γ hc hF
  have h2 : Measurable fun x => (f x, s x) := hf.prodMk hs
  exact h1.comp h2

theorem measurable_reading (γ : ℝ) (hΦ : ConfOnto Φ U hWin) (κ : Kernel (Measure ℂ) ℂ) [IsSFiniteKernel κ] {R : Measure ℂ → Fld U}
    (hR : Measurable R) : Measurable (reading γ Φ U κ R) := by
  have hf : Measurable fun q => R (moved Φ U κ q) := hR.comp (measurable_moved hΦ κ)
  have hs : Measurable fun q : Measure ℂ × Grp => q.2⁻¹ := measurable_snd.inv
  unfold reading
  exact comp_family γ (fun g => (act_onto hΦ g).conf) (fun z hz => measurable_act_one hΦ hz) hf hs

theorem reading_eq (hγ : γ ∈ Ioo 0 2) (hΦ : ConfOnto Φ U hWin) {κ : Kernel (Measure ℂ) ℂ}
    (hκ : ∀ m : Measure ℂ, (∀ K, IsCompact K → K ⊆ points U → m K < ⊤) → ∀ B, MeasurableSet B → κ m B = m (B ∩ points U))
    {R : Measure ℂ → Fld U} {k : Fld U} (hk : AreaGood γ k) {g : Grp}
    (hg : R (qArea γ (chg γ U (act Φ U g) k)) = chg γ U (act Φ U g) k) : reading γ Φ U κ R (qArea γ k, g) = k := by
  unfold reading
  rw [moved_eq hγ hΦ hκ hk g, hg, chg_comp γ (act_onto hΦ g).conf (act_onto hΦ g⁻¹).conf, chg_congr γ (act_inv hΦ g), chg_id]

theorem ae_shift (g₀ : Grp) {p : Grp → Prop} (h : ∀ᵐ g ∂haarG, p g) : ∀ᵐ g ∂haarG, p (g₀ * g) :=
  (measurePreserving_mul_left haarG g₀).quasiMeasurePreserving.ae h

instance : NeZero haarG := inferInstance

theorem auto_aux (hγ : γ ∈ Ioo 0 2) (hΦ : ConfOnto Φ U hWin) (R : Measure ℂ → Fld U) (hR : Measurable R) :
    ∃ R' : Measure ℂ → Fld U, Measurable R' ∧
      ∀ h : Fld U, AreaGood γ h → (∀ᵐ g ∂haarG, R (qArea γ (chg γ U (act Φ U g) h)) = chg γ U (act Φ U g) h) →
        ∀ ψ' : ℂ → ℂ, ConfOnto ψ' U U → R' (qArea γ (chg γ U ψ' h)) = chg γ U ψ' h := by
  obtain ⟨κ, _, hκ⟩ := exists_kernel U
  have : Nonempty (Fld U) := ⟨0⟩
  obtain ⟨R', hR', hread⟩ := exists_read haarG (measurable_reading γ hΦ κ hR)
  refine ⟨R', hR', fun h hh hrec ψ' hψ' => ?_⟩
  obtain ⟨g₀, hg₀⟩ := onto_eq hΦ hψ'
  rw [chg_congr γ hg₀ h]
  have hkg : AreaGood γ (chg γ U (act Φ U g₀) h) := (S03A4.area_chart hγ hh (act_onto hΦ g₀).conf).1
  refine hread _ _ ?_
  filter_upwards [ae_shift g₀ hrec] with g hg
  refine reading_eq hγ hΦ hκ hkg ?_
  rw [chg_congr γ (act_mul hΦ g₀ g) h, ← chg_comp γ (act_onto hΦ g₀).conf (act_onto hΦ g).conf] at hg
  exact hg

end MoT.S03J2
