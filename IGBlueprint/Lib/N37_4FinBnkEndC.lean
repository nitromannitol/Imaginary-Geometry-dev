import IGBlueprint.Lib.N37_4FinBnkEndA

/-!
# Node 37.4, `EndStep`: the opening curve in the lens

`end_along`: if the points of a simple curve in the inner cap of an index are on the second line, then the curve runs along this line, from the
entry of the lens which contains the outer cap.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)

/-- A point of the half-plane in the closed inner cap is in the outer cap. -/
theorem end_cap {i : Cix} (hi : i.Ok) {z : ℂ} (hz : z ∈ H) (h : pt z ∈ closure (onSphere i.N.inner.inside)) : z ∈ points i.N.outer.inside := by
  have hR := N27_1Fin.kcap_region hi.hh hi.h₁
  have h1 : closure (onSphere i.N.inner.inside) = pt '' closure (N27_1Fin.kcap i.h i.a₁) := by
    show closure (onSphere (N27_1Fin.capW _ _ _ _).inside) = _
    rw [hR.onS, hR.closure_pt]
  rw [h1] at h
  obtain ⟨y, hy, he⟩ := h
  obtain rfl := OnePoint.coe_injective he
  rw [hi.outer]
  rcases N27_1Fin.kcap_mono hi.hh le_rfl hi.h₁ (hi.h₂.trans hi.h₃) hy with h2 | ⟨x, -, rfl⟩
  · exact h2
  · have h3 : (0 : ℝ) < ((x : ℝ) : ℂ).im := hz
    simp at h3

variable {U C V : Window} {a q B : Ray} {e : PlaneRay} {p : Seed} {θ φ : ℝ} {M : ℤ} {h : Fld U} {g : PlaneField} {i : Cix}

/-- **The opening curve runs along the second line.** -/
theorem end_along (w : Twin p θ φ h a q V e B g M) (hA : Apart p θ φ e.sequence B) (hi : i.Ok) (hv : (i.view e).valid C) {l : Lens} {N' : Nest}
    {χ : SphereMap} {β : ℂ → ℝ} {w₁ w₂ : ℝ} (hb : l.based p θ e.sequence) (hI : InLens i e l N' χ β w₁ w₂) {γ : Curve}
    (h0 : γ.start = pt 0) (hs : γ.trace ⊆ closure (onSphere i.N.inner.inside)) (hj : InjOn γ.run (Icc 0 1))
    (hd : Icc (0 : ℝ) 1 ⊆ closure {s | s ∈ Icc (0 : ℝ) 1 ∧ (∃ x : ℚ, (x : ℝ) = s) ∧ γ.run s ∈ half})
    (hM : ∀ s : ℚ, (s : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ z ∈ H, γ.run s = pt z → i.phi e z ∈ closure (range fun u => cexp ((sheets p φ B 0).pos u))) :
    ContinuousOn (fun s => (i.view e).f (γ.run s)) (Icc 0 1) ∧
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 1) ∧ StrictMonoOn ρ (Icc 0 1) ∧ 0 ≤ ρ 0 ∧ ρ 1 < 1 ∧
      l.entry = pt (lineArc (sheets p φ B 0).pos (ρ 0)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (i.view e).f (γ.run s) = expPacked (pt (lineArc (sheets p φ B 0).pos (ρ s))) := by
  obtain ⟨hN', hL, -, hm, hpr⟩ := hI
  have hN := hi.valid
  have hg := w.fine.gen
  set b := sheets p φ B 0 with hbd
  have hline : ProperLine b.pos := w.line
  have hlv := hb.1.1
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ.run s ∈ closure (onSphere i.N.inner.inside) := fun s hs' => hs (mem_image_of_mem _ hs')
  have hout : ∀ s ∈ Icc (0 : ℝ) 1, γ.run s ∈ closure (onSphere i.N.outer.inside) := fun s hs' => N4_1.closure_inner_subset hN (hmem s hs')
  have hrc : ContinuousOn γ.run (Icc 0 1) := N5_2Fin.continuousOn_run γ
  have hin : onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r ⊆ closure half := by
    rintro z (hz | ⟨t, -, rfl⟩)
    · exact subset_closure (image_mono (N37_3.inside_le_hWin hN'.1) hz)
    · exact N4_5.pt_mem_closure_half (by simp)
  have hχ : ∀ s ∈ Icc (0 : ℝ) 1, χ (γ.run s) ∈ closure half := fun s hs' => hin (hm (hout s hs'))
  have hrun0 : γ.run 0 = pt 0 := h0
  set E : ℝ → Sph := fun s => l.chart (χ (γ.run s)) with hE
  have hEc : ContinuousOn E (Icc 0 1) := hlv.2.2.1.comp (hL.2.2.1.comp hrc hout) hχ
  have hEi : InjOn E (Icc 0 1) := fun x hx y hy he =>
    hj hx hy (hL.2.2.2.1 (hout x hx) (hout y hy) (hlv.2.2.2.1.injOn (hχ x hx) (hχ y hy) he))
  have hEr : ∀ s ∈ Icc (0 : ℝ) 1, E s ∈ closure l.room := fun s hs' => hlv.2.2.2.1.mapsTo (hχ s hs')
  have hE0 : E 0 = l.entry := by
    show l.chart (χ (γ.run 0)) = l.chart (pt 0)
    rw [hrun0, show χ (pt 0) = pt 0 from hL.2.1]
  have hEx : ∀ s ∈ Icc (0 : ℝ) 1, E s ≠ l.exit := fun s hs' he =>
    hL.2.2.2.2.2.1 ⟨_, hout s hs', hlv.2.2.2.1.injOn (hχ s hs') N4_5.pole_mem_closure_half he⟩
  -- the points in the half-plane
  set D := {s | s ∈ Icc (0 : ℝ) 1 ∧ (∃ x : ℚ, (x : ℝ) = s) ∧ γ.run s ∈ half} with hD
  have hDI : D ⊆ Icc 0 1 := fun s hs' => hs'.1
  have hsub : points l.dom ⊆ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
    obtain ⟨z, -, hz⟩ := hb.1.2.1
    rw [gap_sheets w.fine] at hz
    rw [hz]; exact connectedComponentIn_subset _ _
  have key : ∀ s ∈ D, E s ∈ b.packedLine.trace ∧ (i.view e).f (γ.run s) = expPacked (E s) := by
    rintro _ ⟨hs', ⟨x, rfl⟩, z, hz, hze⟩
    have hzo : z ∈ points i.N.outer.inside := end_cap hi hz (hze ▸ hmem _ hs')
    have e1 : χ (pt z) = pt (localCoord χ z) := N4_1.embed_eq_pt_value hL (subset_closure (mem_image_of_mem _ hzo))
    have hz' : localCoord χ z ∈ H := by
      have h1 : χ (pt z) ∈ half := hL.2.2.2.2.1 (mem_image_of_mem _ hzo)
      rw [e1] at h1
      obtain ⟨y, hy, he⟩ := h1
      rwa [OnePoint.coe_injective he] at hy
    obtain ⟨c1, c2⟩ := lift_open hlv hz'
    have e2 : cexp (l.liftMap (localCoord χ z)) = i.phi e z := hpr z hzo
    have e3 : E x = pt (pk (l.liftMap (localCoord χ z))) := by
      show l.chart (χ (γ.run x)) = _
      rw [← hze, e1, c2]
    obtain ⟨u, hu⟩ := end_line_mem hline (hM x hs' z hz hze.symm) (by rw [← e2]; exact Complex.exp_ne_zero _)
    have c3 : b.pos u ∈ points l.dom := lift_room w hA hb (by
      show cexp (b.pos u) ∈ _
      rw [hu, ← e2]; exact mem_image_of_mem _ c1)
    have c4 : b.pos u = l.liftMap (localCoord χ z) :=
      (bijOn_gap w.fine.line w.below).injOn (hsub c3) (hsub c1) (hu.trans e2.symm)
    constructor
    · obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt u
      rw [e3, ← c4, packed_trace hline, ← lineArc_mid ht]
      exact mem_image_of_mem _ (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
    · rw [e3, exp_pk, e2, ← hze]; exact hi.view_val hg hz
  have hEt : ∀ s ∈ Icc (0 : ℝ) 1, E s ∈ b.packedLine.trace := fun s hs' => by
    have h1 := ((hEc s hs').mono hDI).mem_closure (hd hs') (fun x hx => (key x hx).1 : MapsTo E D b.packedLine.trace)
    rwa [(N37_3.isCompact_trace _).isClosed.closure_eq] at h1
  obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := end_param hlv hline (w.part.2.2.2.2.2.1 _ hb.1) hEc hEi hEr hEt hE0 hEx
  have hfc : ContinuousOn (fun s => (i.view e).f (γ.run s)) (Icc 0 1) := by
    refine hv.2.2.2.2.2.1.comp hrc fun s hs' => ?_
    refine ((closure_cap hN.1).trans (union_subset_union_right _ (image_mono fun x hx => ?_))) (hmem s hs')
    have h1 : (i.a₁ : ℝ) < 1 := (hi.h₂.trans hi.h₃).trans hi.h₄
    have h2 : x ∈ Icc (-(i.a₁ : ℝ)) i.a₁ := hx
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hρI : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun s hs' =>
    ⟨r3.trans (r2.monotoneOn ⟨le_rfl, zero_le_one⟩ hs' hs'.1), (r2.monotoneOn hs' ⟨zero_le_one, le_rfl⟩ hs'.2).trans r4.le⟩
  have hgc : ContinuousOn (fun s => expPacked (pt (lineArc b.pos (ρ s)))) (Icc 0 1) := (end_arc_cont hline).comp r1 hρI
  refine ⟨hfc, ρ, r1, r2, r3, r4, hE0.symm.trans (r5 0 ⟨le_rfl, zero_le_one⟩), ?_⟩
  exact EqOn.of_subset_closure (s := D) (fun s hs' => by rw [(key s hs').2, r5 s (hDI hs')]) hfc hgc hDI hd

end IGBlueprint.Lib.N37_4Fin
