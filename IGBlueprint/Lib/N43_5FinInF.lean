import IGBlueprint.Lib.N43_5FinInE
import IGBlueprint.Lib.N43_5FinArS
import IGBlueprint.Lib.N43_3FinVerB

/-!
# Node 43.5: transport by a conformal chart, and the lift of the unzip map

`comp_image`, `bank_image`, `ext_chart`: components, bank charts and extended charts under a conformal map of the half-plane into itself.
`lift_unzip`: the lift of the unzip map. `card_reword`: the number of changes of a carried word is that of the word at the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real NNReal ENNReal
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

/-- **The lift of the unzip map.** -/
theorem lift_unzip {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    Lift IGBlueprint.H (fwdMapInv W t) fun z => -N37_3.logTerm W t z := by
  refine ⟨(N37_3.continuousOn_logTerm hW hW0 ht).neg, fun z hz => ?_⟩
  have hd := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hz
  set L := logDerivFwd W t (fwdMapInv W t z) with hL
  have h1 : HasDerivAt (fwdMap W t) (Complex.exp L) (fwdMapInv W t z) := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW ht hd
  have h2 : DifferentiableAt ℂ (fwdMapInv W t) z :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
  have h3 := h1.comp z h2.hasDerivAt
  have h4 : HasDerivAt (fwdMap W t ∘ fwdMapInv W t) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hw
  have h6 : deriv (fwdMapInv W t) z = Complex.exp (-L) := by
    rw [Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_right (h3.unique h4)
  rw [h6]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  have h7 : N37_3.logTerm W t z = L.im := rfl
  show Complex.exp (-L) = ‖Complex.exp (-L)‖ * cis (-N37_3.logTerm W t z)
  rw [h7, Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

section Chart

variable {U : ℂ → ℂ} {B V : Set ℂ}

/-- The inverse of a conformal map is continuous. -/
theorem cont_inv (hU : Conf U) (hB : IsOpen B) (hBH : B ⊆ IGBlueprint.H) : ContinuousOn (invFunOn U B) (U '' B) := by
  intro y hy
  have hinj : InjOn U B := hU.inj.mono hBH
  obtain ⟨v, hv, rfl⟩ := hy
  have e : invFunOn U B (U v) = v := hinj.leftInvOn_invFunOn hv
  show Tendsto _ _ (𝓝 (invFunOn U B (U v)))
  rw [e]
  intro s hs
  obtain ⟨O, hOs, hO, hvO⟩ := _root_.mem_nhds_iff.1 hs
  have h1 : IsOpen (U '' (O ∩ B)) := hU.isOpen (hO.inter hB) (inter_subset_right.trans hBH)
  refine mem_nhdsWithin_of_mem_nhds (mem_of_superset (h1.mem_nhds ⟨v, ⟨hvO, hv⟩, rfl⟩) ?_)
  rintro _ ⟨x, hx, rfl⟩
  show invFunOn U B (U x) ∈ s
  rw [hinj.leftInvOn_invFunOn hx.2]; exact hOs hx.1

theorem comp_image (hU : Conf U) (hB : IsOpen B) (hBH : B ⊆ IGBlueprint.H) (hV : IsComp (U '' B) V) :
    ∃ V', IsComp B V' ∧ V = U '' V' ∧ V' ⊆ B := by
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hV
  have hsub := connectedComponentIn_subset B v
  refine ⟨connectedComponentIn B v, ⟨v, hv, rfl⟩, Subset.antisymm ?_ ?_, hsub⟩
  · have hinj : InjOn U B := hU.inj.mono hBH
    set C := connectedComponentIn (U '' B) (U v) with hC
    have hCs : C ⊆ U '' B := connectedComponentIn_subset _ _
    have h1 : IsPreconnected (invFunOn U B '' C) := isPreconnected_connectedComponentIn.image _ ((cont_inv hU hB hBH).mono hCs)
    have h2 : invFunOn U B '' C ⊆ connectedComponentIn B v := by
      refine h1.subset_connectedComponentIn ⟨U v, mem_connectedComponentIn ⟨v, hv, rfl⟩, hinj.leftInvOn_invFunOn hv⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact invFunOn_mem (hCs hy)
    exact fun y hy => ⟨_, h2 ⟨y, hy, rfl⟩, invFunOn_eq (hCs hy)⟩
  · exact (isPreconnected_connectedComponentIn.image _ (hU.hol.continuousOn.mono (hsub.trans hBH))).subset_connectedComponentIn
      ⟨v, mem_connectedComponentIn hv, rfl⟩ (image_mono hsub)

theorem bank_image (hU : Conf U) (hB : IsOpen B) (hBH : B ⊆ IGBlueprint.H) {g F : ℂ → ℂ} {x : ℝ} (hb : Bank B g x)
    (hF : EqOn F (U ∘ g) IGBlueprint.H) : Bank (U '' B) F x := by
  obtain ⟨r, hr, -, h1, h2, h3, h4⟩ := hb
  have e : EqOn (fun w => F (w + x)) (U ∘ fun w => g (w + x)) (halfDisk r) := fun w hw => hF (shift_mem hw.1 x)
  have hinj : InjOn U B := hU.inj.mono hBH
  refine ⟨r, hr, hr, ((hU.hol.mono hBH).comp h1 h3).congr e, (hinj.comp h2 h3).congr e.symm, fun w hw => ?_, fun y hy L hL hc => ?_⟩
  · rw [e hw]; exact ⟨_, h3 hw, rfl⟩
  · have hc' : IsCompact (invFunOn U B '' L) := hc.image_of_continuousOn ((cont_inv hU hB hBH).mono hL)
    have hs : invFunOn U B '' L ⊆ B := by rintro _ ⟨y, hy, rfl⟩; exact invFunOn_mem (hL hy)
    filter_upwards [h4 y hy _ hs hc', self_mem_nhdsWithin] with w hw hwr hin
    refine hw ⟨_, hin, ?_⟩
    have := e hwr
    simp only [comp_apply] at this
    rw [this]; exact hinj.leftInvOn_invFunOn (h3 hwr)

theorem coord_comp {g f : SphereMap} (hg : ∀ v ∈ IGBlueprint.H, g (pt v) = pt (U v)) (hf : Extended f half (pt '' V)) (hVH : V ⊆ IGBlueprint.H) :
    EqOn (localCoord (g ∘ f)) (U ∘ localCoord f) IGBlueprint.H := fun z hz => by
  obtain ⟨y, hy, he⟩ := hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have h1 : localCoord f z = y := by show value (f (pt z)) = y; rw [← he]; rfl
  show value (g (f (pt z))) = U (localCoord f z)
  rw [h1, ← he, hg y (hVH hy)]; rfl

/-- **The composed chart.** -/
theorem ext_chart {g f : SphereMap} (hU : Conf U) (hg : ∀ v ∈ IGBlueprint.H, g (pt v) = pt (U v)) (hc : ContinuousOn g (closure half))
    (hf : Extended f half (pt '' V)) (hVH : V ⊆ IGBlueprint.H) (hV : IsOpen V) : Extended (g ∘ f) half (pt '' (U '' V)) := by
  have e : g '' (pt '' V) = pt '' (U '' V) := by
    rw [image_image, image_image]; exact image_congr fun v hv => hg v (hVH hv)
  have hVh : pt '' V ⊆ half := image_mono hVH
  have hcl : MapsTo f (closure half) (closure half) := fun p hp => by
    have h1 : f p ∈ closure (pt '' V) := by rw [N77_3Fin.closure_eq hf]; exact mem_image_of_mem _ hp
    exact closure_mono hVh h1
  have hgc : ContinuousOn g (pt '' V) := hc.mono (hVh.trans subset_closure)
  have hinj : InjOn g (pt '' V) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    rw [hg v (hVH hv), hg v' (hVH hv')] at h
    exact congrArg pt (hU.inj (hVH hv) (hVH hv') (OnePoint.coe_injective h))
  have hcf := conf_of_ext hf
  refine ⟨⟨hf.1.1, ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (hU.isOpen hV hVH), e ▸ hf.1.2.1.2.image _ hgc⟩, ?_,
    hgc.comp hf.1.2.2.2.1 fun p hp => hf.1.2.2.1.mapsTo hp, fun z hz _ => ?_⟩, hc.comp hf.2 hcl⟩
  · rw [← e]; exact hinj.bijOn_image.comp hf.1.2.2.1
  · have hz' : z ∈ IGBlueprint.H := N6_6.mem_of_pt_mem_half hz
    have hn := QuantumZipper.isOpen_H.mem_nhds hz'
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (eventuallyEq_of_mem hn (coord_comp hg hf hVH))
    exact (hU.hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hVH (hcf.2.mapsTo hz')))).comp z (hcf.1.differentiableAt hn)

end Chart

/-- The number of changes of a carried word. -/
theorem card_reword (k : ℝ) (a : Stage) (v : Word) (t : ℝ≥0) :
    (N7_1H.stepsOf k (a.reword v t)).changes.card ≤ v.left.length + v.right.length + 1 := by
  show (insert 0 _ : Finset ℝ).card ≤ _
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) 1)
  refine Nat.add_le_add ((List.toFinset_card_le _).trans ?_) ((List.toFinset_card_le _).trans ?_) <;>
    simp [Stage.reword]

end IGBlueprint.Lib.N43_5Fin
