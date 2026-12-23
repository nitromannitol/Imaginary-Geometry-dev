import IGBlueprint.Lib.N50_2FinSbr
import IGBlueprint.Lib.N50_2FinBst
import IGBlueprint.Lib.N50_2FinChd
import IGBlueprint.Lib.N50_2FinRes
import IGBlueprint.Lib.N63_1FinSit
import IGBlueprint.Lib.N63_1FinUms

/-!
# Node 50.2: the banks begin with the rays from the target

`StemStep` (N50_2FinStp) evaluates the ray of the half-plane at the target of the host and at the field of the same sample. The ray `halfRay k θ b z` is
chosen separately for each start point `z`, up to a null set of fields which depends on `z`, and the target of a host is random. So that statement
depends on the choices. `StemTyp` is the form with the target held fixed: for almost every sample, for each clean host, for almost every
field at its target. This form is what the first clause of 50.2 uses. `stemTyp` proves it.

The proof: `bdgStep` (one host: the bank and the codes of the plane field), `bdgTyp` (the same at the target of a host, for almost every field), then
the rays of the half-plane in the fixed disk (`lens_codes`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp)
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (Wp ang flw J inR)
open IGBlueprint.Lib.N57_2Fin (Sm)

/-- **The banks begin with the rays from the target**, for almost every field at the target of each clean host. -/
def StemTyp : Prop := Inp → Every fun d => ∀ᵐ g ∂Word.bare.field d.K, ∀ Z, properShape d.K .bare d.q g Z → Stems d.K d.q g

/-- The property of the bridge holds for each clean host. -/
theorem bdgStep (I : Inp) : Every fun d => Bdg d.K d.z d.u (d.b.walls d.i) d.g := by
  intro K z L R hK hR
  have hk := flw hK.1
  have hA : ∀ j : ℕ, ∀ e : Side, Smp (dual K) (z j) (ang e) fun h => e.select (L j h) (R j h) := fun j e => by
    cases e with
    | left => exact (hR.two j).1
    | right => exact (hR.two j).2
  filter_upwards [siteStep I K z L R hK hR, resStep I K z L R hK hR, pathStep I K z L R hK hR, bandStep I K z L R hK hR, N63_1Fin.sitStep I K z L R hK hR,
    N63_1Fin.arcsStep I K z L R hK hR, N63_1Fin.folStep_of bandForm I K z L R hK hR, ae_all_iff.2 fun j => code_end hk (hA j)]
    with h a b c e f a' f' g i j hc
  obtain ⟨F, C, hF⟩ := covStep _ hK hc (a i j hc) (b i j hc)
  obtain ⟨Z, hZ⟩ := e i j hc F C hF (c i j hc F C hF)
  have hC : ∀ i' : Wp, z j ∈ points (N43_1Fin.ratW _ i').1 → ∀ s : Side,
      (cde (dual K) (z j) s i' ((lst z L R h).actual (dual K) i)).Prefix ((lst z L R h).arm j s) ∧
      (cde (dual K) (z j) s i' ((lst z L R h).actual (dual K) i)).finish ∉ pt '' points (N43_1Fin.ratW (univ : Set ℂ) i').1 := fun i' hi' s => by
    obtain ⟨g1, g2⟩ := g j i' hi' s _ (N36_2Fin.field_congr (dual K) (L i) h)
    refine ⟨?_, g2⟩
    cases s with
    | left => exact g1
    | right => exact g1
  have hS := hZ.shape
  have hf' := f' i j hc
  exact bdg_det (d := hst K z L R h i j) hc (a i j hc) (b i j hc) (f i j hc) (a' i j hc) hS hf' hC

/-- **The target held fixed**: the property holds for almost every field at the target of each clean host. -/
theorem bdgTyp (I : Inp) : Every fun d => ∀ᵐ g ∂Word.bare.field d.K, Bdg d.K d.z d.u (d.b.walls d.i) g := by
  intro K z L R hK hR
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hij]; exact lt_irrefl _
  have h1 := spl_ae I hK (hR.two i) (z j) (p := fun W g => (diskAt (dual K) W .right (z j - z i)).cleanUpper (dual K) (z i) W →
      Bdg K (z i) (z j) W g) (by
    filter_upwards [bdgStep I K z L R hK hR, lk_ae I hK hR hij] with h h2 h3 hin hu
    exact h2 i j ⟨h3.iff.1 hin, hu⟩)
  filter_upwards [h1, lk_ae I hK hR hij] with h h2 h3 hc
  exact (h2 (h3.iff.2 hc.1)).mono fun g h4 => h4 hc.2

/-- **One target and one field.** -/
theorem stems_of {d : Host} (hc : d.clean) (S : Site d) (X : N63_1Fin.Sit d) {g : HField} (hB : Bdg d.K d.z d.u (d.b.walls d.i) g)
    (hG : ∀ s : Side, N64_3Fin.Good (dual d.K) (s.θ + π - π) (Word.bare.outerSteps d.K) (-d.q⁻¹) (centeredOut (dual d.K) g))
    (hl : ∀ h : PlaneField, -d.C.unsigned (dual d.K) d.z h = g → ∀ (s : Side) (i : Wp), d.u ∈ points (N43_1Fin.ratW _ i).1 →
      closure (points (N43_1Fin.ratW _ i).2) ⊆ points (d.C.window d.z) → ∃ c : Curve, c.Prefix (Sm d.K .bare d.q s g) ∧ c.trace ⊆ half ∧
        c.map (d.C.chartAt d.z ∘ exchange) = cde (dual d.K) d.u s i h) : Stems d.K d.q g := by
  obtain ⟨h, hh, hs⟩ := hB
  intro s
  obtain ⟨A, eA, h0, h1, h2⟩ := hs s
  rw [show tgt (dual d.K) d.z d.u (d.b.walls d.i) = d.q from (q_tgt hc S).symm] at eA
  have hv' : -d.q⁻¹ ∈ H := N7_1F.mapsTo_J S.q_mem
  show ((geometricBanks d.K .bare d.q g s).map (coverOut d.q)).through (frontier half) = Sm d.K .bare d.q s g
  rw [← eA]
  have hst : (Sm d.K .bare d.q s g).start ∈ half := by
    obtain ⟨⟨hf, -⟩, q, hq, hl⟩ := hG s
    have h4 : (Sm d.K .bare d.q s g).start = pt (-d.q⁻¹) := (N43_2Fin.closeStep (-d.q⁻¹) _ q hv' hf hq hl).1.2.2.1
    rw [h4]; exact ⟨_, hv', rfl⟩
  refine stem_eq (f := d.outC) (N63_1Fin.outC_cont X) (N63_1Fin.outC_inj hc) (N64_3Fin.stem_open hv' (hG s)) hst h0 h1 fun y hy => ?_
  obtain ⟨h3, i, h4, h5, h6⟩ := h2 y hy
  obtain ⟨c, c1, c2, c3⟩ := hl h hh s i h4 h5
  exact ⟨h3, c, c1, c2, by rw [show c.map d.outC = _ from c3]; exact h6⟩

/-- **The step `StemTyp`.** -/
theorem stemTyp : StemTyp := by
  intro I K z L R hK hR
  filter_upwards [bdgTyp I K z L R hK hR, siteStep I K z L R hK hR, N63_1Fin.sitStep I K z L R hK hR] with h a b c i j hc
  have S := b i j hc
  have X := c i j hc
  have hB := a i j hc
  set d := hst K z L R h i j with hd
  have hv : d.C.valid := hc.2.1.1.1
  have hi : InjOn d.C.project H := fun x hx y hy e => by
    refine OnePoint.coe_injective (hc.2.2.2.1 (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) ?_)
    show d.C.chartAt d.z (pt x) = d.C.chartAt d.z (pt y)
    rw [N34_5FinPrj.chartAt_pt hv _ hx, N34_5FinPrj.chartAt_pt hv _ hy, e]
  have hqu : N36_2Fin.prj d.C d.z d.q = d.u := by
    have h1 : d.C.chartAt d.z (pt d.q) = pt d.u := S.q_eq
    rw [N34_5FinPrj.chartAt_pt hv _ S.q_mem] at h1
    exact OnePoint.coe_injective h1
  have hG : ∀ᵐ g ∂Word.bare.field d.K, ∀ s : Side,
      N64_3Fin.Good (dual d.K) (s.θ + π - π) (Word.bare.outerSteps d.K) (-d.q⁻¹) (centeredOut (dual d.K) g) :=
    ae_all_iff.2 fun s => N64_3Fin.parent_ae .bare (s.θ + π) hK S.q_mem
  filter_upwards [hB, hG, lens_codes hK hv hi d.z S.q_mem hqu] with g g1 g2 g3 _ _
  exact stems_of hc S X g1 g2 g3

end IGBlueprint.Lib.N50_2Fin
