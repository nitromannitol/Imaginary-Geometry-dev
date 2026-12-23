import IGBlueprint.Lib.N66_1FinCelFlt
import IGBlueprint.Lib.N66_1FinCelCar
import IGBlueprint.Lib.N66_1FinDefs
import IGBlueprint.Lib.N50_2FinGbb
import IGBlueprint.Lib.N65_3FinRoo
import IGBlueprint.Lib.N65_4FinMat

/-!
# Node 66.1, the cells: the step

`cellStep_of`: from the lap rule of 65.4 (`N67_1Fin.LapRule'`) every disk of the banks has a valid cell. The chart, its marked point and its angles come from the
geometry of the banks (`N50_2Fin.Gst`), the data from the pieces of the two sides on the real line (`flat_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N50_2Fin (Gst wk)
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H cl_iff)

/-- **A normalised chart of a cell with its angles.** -/
theorem exists_cell {Z : BankPair} {X : Curve} {C : Chamber} {u : ℂ} (hu : u ∈ H) (hord : Z.ordered X) (harc : ∀ s, Arc0 (Z s)) (hfin : ∀ s, (Z s).run 1 = pole)
    (hC : C ∈ Z.disks) (hsub : C.U ⊆ half) : ∃ (f : SphereMap) (τ : ℂ → ℂ → ℝ), Gst Z X C f ∧
      (∃ z ∈ H, ‖z‖ = 1 ∧ f (pt z) = pt (planeList (sInf {i | pt (planeList i) ∈ C.U}))) ∧
      ∀ b : Steps, (⟨f, τ, b⟩ : RoundCell).grounded Z ∧
        Lift H (localCoord (((⟨f, τ, b⟩ : RoundCell).projected u).chart u)) ((⟨f, τ, b⟩ : RoundCell).projected u).arg := by
  obtain ⟨f₀, hf, hb⟩ := hC.2.2.2
  have hp : pole ∉ C.U := fun h => N17_2Comp.pole_not_mem_half (hsub h)
  have h1 := N47_2FinLaw.first_mem hf.1.1.1.2.1.1 hf.1.1.1.2.1.2.1 hp
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hf.1.1.1.2.2.1.surjOn h1
  have h0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz
  have hρ : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hfit : Z.fits C (f₀ ∘ dilation ‖z‖) := ⟨N47_2FinLaw.strip_dil hf hρ, fun s => (N57_2Fin.bank_dil_eq hρ s).trans (hb s)⟩
  have G : Gst Z X C (f₀ ∘ dilation ‖z‖) := ⟨hord, harc, hfin, hC, hsub, hfit⟩
  obtain ⟨τ, hτ⟩ := G.ground
  refine ⟨_, τ, G, ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, N47_2FinLaw.dil_memH (inv_pos.2 hρ) hz, ?_, ?_⟩, fun b => ⟨G.grounded hτ b, ?_⟩⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hρ).le, inv_mul_cancel₀ hρ.ne']
  · show f₀ (dilation ‖z‖ (pt _)) = _
    rw [N57_2Fin.dil_pt, ← e]
    congr 2
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]
  · set f := f₀ ∘ dilation ‖z‖ with hf'
    set d : RoundCell := ⟨f, τ, b⟩ with hd
    have hdi : InjOn (localCoord d.f) H := G.inj.mono subset_closure
    have hpa := N57_2Fin.proj_arg (d := d) G.diff hdi hτ.pair u
    have hL1 := (N57_2Fin.turn_arg (F := localCoord d.f) G.diff hdi (N27_3Fin.pairLift_mono hτ.pair subset_closure)).1
    have hL2 := N59_2Fin.lift_cover hu
    have hm : MapsTo (localCoord d.f) H H := fun x hx => G.mapsH hx
    refine ⟨(hL1.1.add (hL2.1.comp (G.cont.mono subset_closure) hm)).congr hpa, fun x hx => ?_⟩
    have e2 : localCoord ((d.projected u).chart u) =ᶠ[𝓝 x] localCoord (coverOut u) ∘ localCoord d.f := by
      filter_upwards [isOpen_H.mem_nhds hx] with y hy
      show value (coverOut u (d.f (pt y))) = value (coverOut u (pt (localCoord d.f y)))
      rw [G.val (subset_closure hy)]
    have h3 := hL2.2 _ (hm hx)
    have dd : DifferentiableAt ℂ (localCoord (coverOut u)) (localCoord d.f x) := by
      by_contra hn
      exact h3.1 (deriv_zero_of_not_differentiableAt hn)
    rw [hpa x hx, e2.deriv_eq, deriv_comp x dd (G.diff.differentiableAt (isOpen_H.mem_nhds hx)), add_comm]
    exact N49_1Fin.ArgOf.mul' h3 (hL1.2 x hx)

/-- **One side of a cell of the banks.** -/
theorem edg_of {K : ℝ} {w : Word} {u : ℂ} {g : HField} {S : Set N62_8Fin.Sample} {Z : BankPair} {X : Curve} {C : Chamber} {f : SphereMap} (hu : u ∈ H) (hS : Leaves S)
    (G : Gst Z X C f) (s : Side) (hc : ContinuousOn (coverOut u) (Z s).trace)
    (hl : ∀ t ∈ Ioo (0 : ℝ) 1, coverOut u ((Z s).run t) ≠ pole ∧ ∀ t' ∈ Ioo (0 : ℝ) 1,
      ((Z s).map (coverOut u)).part 0 t' = ((Z s).part 0 t).map (coverOut u) → ∀ y : ℝ, coverOut u ((Z s).run t) = realPt y → ∃ (m : ℕ) (σ : Side),
        N67_1Fin.RealTurn S K (N59_1Fin.clean (w.outerSteps K)) s g ((Z s).map (coverOut u)) t' y m σ ∧ σ.sign * lapOf ((Z s).run t) ∈ Ioo (-(m + 1 : ℝ)) (-m)) :
    ∃ ρ, Edg K w u g S s ((Z s).map (coverOut u)) (fun v => f (realPt (s.sign * v))) ρ := by
  have hA := G.arc s
  have h0 : ∀ r ∈ Ioc (0 : ℝ) 1, (Z s).run r ≠ pt 0 := fun r hr e =>
    hr.1.ne' (hA.simple ⟨hr.1.le, hr.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans hA.zero.symm))
  obtain ⟨ψ, hψ, hψm⟩ := N65_4Fin.cover_pic hu hA.simple h0 hc
  obtain ⟨φ, l, e, h1, h2, h3, h4, -, h5, h6, h7, h8⟩ := G.clock s
  have hφ : ∀ v > 0, φ v ∈ Ioo (0 : ℝ) 1 := fun v hv =>
    ⟨(h4 ▸ h1 : 0 ≤ φ 0).trans_lt (h6 self_mem_Ici (show (0:ℝ) ≤ v from le_of_lt hv) hv), (h7 v (show (0:ℝ) ≤ v from le_of_lt hv)).2.trans_le h3⟩
  have hφ' : ∀ v > 0, φ v ∈ Icc (0 : ℝ) 1 := fun v hv => Ioo_subset_Icc_self (hφ v hv)
  have hrun : ∀ v > 0, (Z s).run (φ v) = f (realPt (s.sign * v)) := fun v hv => by
    rw [← G.pt_wk s (Ioo_subset_Ico_self (hφ v hv)), h8 v (show (0:ℝ) ≤ v from le_of_lt hv), G.val (cl_iff.2 (by simp))]; rfl
  have hψI : ∀ v > 0, ψ (φ v) ∈ Ioo (0 : ℝ) 1 := fun v hv =>
    ⟨by have := hψm N47_2Fin.mem0 (hφ' v hv) (hφ v hv).1; rwa [hψ.zero] at this,
      by have := hψm (hφ' v hv) ⟨zero_le_one, le_rfl⟩ (hφ v hv).2; rwa [hψ.one] at this⟩
  have hφc : ContinuousOn φ (Ioi 0) := h5.mono Ioi_subset_Ici_self
  refine ⟨fun v => ψ (φ v), hS, hψ.len, hψ.cts.comp hφc fun v hv => hφ' v hv, fun a ha b hb hab =>
    hψm (hφ' a ha) (hφ' b hb) (h6 (Ioi_subset_Ici_self ha) (Ioi_subset_Ici_self hb) hab), hψI, fun v hv => ?_, fun v hv => ?_, fun v hv y hy => ?_, ?_, ?_, fun v hv => ?_⟩
  · rw [hψ.run _ (hφ' v hv), hrun v hv]
  · rw [← hrun v hv]; exact (hl _ (hφ v hv)).1
  · have h9 := (hl _ (hφ v hv)).2 _ (hψI v hv) (by have := hψ.part 0 (φ v) le_rfl (hφ v hv).1.le (hφ v hv).2.le; rwa [hψ.zero] at this) y (by rw [hrun v hv]; exact hy)
    rwa [hrun v hv] at h9
  · exact ((N17_2Window.continuous_run (Z s)).comp_continuousOn hφc).congr fun v hv => (hrun v hv).symm
  · intro a ha b hb hab
    have h9 : (Z s).run (φ a) = (Z s).run (φ b) := by rw [hrun a ha, hrun b hb]; exact hab
    exact h6.injOn (Ioi_subset_Ici_self ha) (Ioi_subset_Ici_self hb) (hA.simple (hφ' a ha) (hφ' b hb) h9)
  · show f (realPt (s.sign * v)) ∈ _ ∧ f (realPt (s.sign * v)) ≠ _ ∧ f (realPt (s.sign * v)) ≠ _
    rw [← hrun v hv]
    exact ⟨hA.half ⟨_, hφ' v hv, rfl⟩, h0 _ ⟨(hφ v hv).1, (hφ v hv).2.le⟩, hA.fin _ (Ioo_subset_Ico_self (hφ v hv))⟩

/-- **Every disk has a valid cell.** -/
theorem cellStep_of (h : N67_1Fin.LapRule') : CellStep := by
  intro hi K w u hK hw hu
  obtain ⟨S, hS, hSl⟩ := exists_leave (N47_2Fin.dual_flowing hK.1)
  filter_upwards [h K hK S hS w hw u hu, hi.h645 K w u hK hw hu, N65_3Fin.rootStep hi.h35 hi.h57 K w u hK hw hu] with g hl hg hR hp C hC
  obtain ⟨-, -, -, -, ⟨hord, -, -, hhalf⟩, -⟩ := hp
  have hbank := N65_4Fin.joined_bank (d := fusedAt K w g u) hu hg hR
  have harc : ∀ s, Arc0 (joined (fusedAt K w g u) s) := fun s => by
    obtain ⟨b1, b2, b3, b4, -⟩ := hbank s
    exact ⟨b1, b2, b4, fun t ht e => ht.2.ne (b1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans b3.symm))⟩
  obtain ⟨f, τ, G, hz, hval⟩ := exists_cell hu hord harc (fun s => (hbank s).2.2.1) hC (hhalf C hC)
  choose ρ hρ using fun s => edg_of (g := g) (K := K) (w := w) hu (S := S) hSl G s (N65_4Fin.out_joined (d := fusedAt K w g u) hu hg hR s) (hl s)
  obtain ⟨b, hb⟩ := (flat_of (d := (⟨f, τ, ⟨fun _ => 0, ∅⟩⟩ : RoundCell).projected u) hu hK.1 hw hρ fun s v _ => rfl).inherits hK.1
  exact ⟨⟨f, τ, b⟩, G.fit, hz, (hval b).1, hb, (hval b).2⟩

end IGBlueprint.Lib.N66_1Fin
