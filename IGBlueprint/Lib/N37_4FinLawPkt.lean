import IGBlueprint.Lib.N37_4FinLawCrs
import IGBlueprint.Lib.N37_4FinGrpLoc

/-!
# Node 37.4, SealStep: the pocket of a closed face with holes

`based_turn`: a lens of a turned ray is, on another sheet, a lens of the ray. `pkt`: the lens of a closed face maps the half-plane off a
compact set into any given window around the past of the first ray; the same is true for the points of the boundary.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N36_2Fin (dl incident_dl agrees_dl)
open InteractingSLE.WangWu (jordanIn)

variable {l : Lens} {e : PlaneRay} {U : Window} {a : Ray}

/-- **A lens of a turned ray is a lens of the ray on another sheet.** -/
theorem based_turn (hf : Fine e) {p : Seed} {θ : ℝ} {M : ℤ}
    (h : l.based p θ (e.addIndex M).sequence) : (dl l (-M)).based p θ e.sequence := by
  have hf' := hf.addIndex M
  have hpos : ∀ j, (sheets p θ e.sequence j).pos = deck (-M) ∘ (sheets p θ (e.addIndex M).sequence j).pos := fun j => by
    rw [(sheet_line hf p θ j).2.1, (sheet_line hf' p θ j).2.1, tipLog_turn]
    funext t; simp only [Function.comp_apply, deck]; push_cast; ring
  have hI : ∀ j, (sheets p θ e.sequence j).I = (sheets p θ (e.addIndex M).sequence j).I := fun j => by
    rw [(sheet_line hf p θ j).1, (sheet_line hf' p θ j).1]
  have harg : ∀ j, (sheets p θ e.sequence j).arg = (sheets p θ (e.addIndex M).sequence j).arg := fun j => by
    rw [(sheet_line hf p θ j).2.2, (sheet_line hf' p θ j).2.2]
    unfold N29_7Fin.arc
    rw [tipLog_turn, N29_7Fin.logSecants_deck]
  have l0 : ∀ {e : PlaneRay}, Fine e → ProperLine (sheets p θ e.sequence 0).pos := fun h => by rw [sheet_zero h]; exact h.line
  have l1 : ∀ {e : PlaneRay}, Fine e → ProperLine (sheets p θ e.sequence 1).pos := fun h => by
    rw [(sheet_line h p θ 1).2.1]; exact N29_7Fin.properLine_deck h
  obtain ⟨h1, h2⟩ := incident_dl (l0 hf') (l0 hf) (l1 hf') (l1 hf) (hpos 0) (hpos 1) h.1
  exact ⟨h2, agrees_dl h1 (hpos 0) (hI 0) (harg 0) h.2.1, agrees_dl h1 (hpos 1) (hI 1) (harg 1) h.2.2⟩

/-- **The lens of a closed face, near the boundary.** -/
theorem pkt (r : Rays U a) {p : Seed} {d : SlitFace} (hd : d.valid p U a) {v : ℝ × ℝ} (hv : d.closes = some v) {T : ℝ} (hT : T ∈ Alive U a)
    (h1 : v.1 ≤ T) (h2 : v.2 ≤ T) (hs : d.sealed p U a v l) :
    LiftOK l ∧ l.exit ≠ pt 1 ∧ ∃ L₀ ⊆ points U, IsCompact L₀ ∧ (∀ u ≤ T, cexp (Ray.logPath U a u) ∈ L₀) ∧
      ∀ V : Set ℂ, IsOpen V → L₀ ⊆ V → ∃ F ⊆ H, IsCompact F ∧ (∀ z ∈ H, z ∉ F → l.project z ∈ V) ∧
        ∀ x ∈ closure half, x ∉ pt '' F → ∀ w, l.chart x = pt (pk w) → cexp w ∈ V := by
  obtain ⟨e, m⟩ := r.mate T hT
  obtain ⟨s₀, s₁, t₀, t₁, P, -, -, hen, hex, hbr, hbl, hbas⟩ := r.sealed_based hd hv m h1 h2 hs
  obtain ⟨hlv, -, -, -, -, -, -, hj, hbf, -⟩ := hs
  have hL : LiftOK l := (exists_cellmap m.ln.fine p 0 (hbas 0).1).1
  have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
  have hdom := lens_dom m.ln P hlv hen hex hbr hbl (Disjoint.mono_right (r.trace_range m) hbf)
  have hphys : l.physical = reg e s₀ s₁ t₀ t₁ := by unfold Lens.physical reg; rw [hdom]
  obtain ⟨L₁, hL₁U, hL₁, hpast⟩ := past_cpt r.fine r.zero hT
  have hexp : ∀ u ≤ T, cexp (Ray.logPath U a u) = posAt U a u := fun u hu => by
    have h3 := N28_2Fin.low_alive hT hu
    exact r.fine.walks.exp_logPath h3 (r.fine.ne_zero h3)
  have htr : e.trace T ⊆ insert 0 L₁ := by
    rw [m.trace r.fine]
    exact insert_subset_insert (image_subset_iff.2 fun u hu => hpast u hu)
  refine ⟨hL, ?_, insert 0 L₁, insert_subset r.zero hL₁U, hL₁.insert 0, fun u hu => Or.inr (by rw [hexp u hu]; exact hpast u hu), ?_⟩
  · rw [hex, lineArc_mid hs1]
    exact fun h => one_notMem_Diam (OnePoint.coe_injective h ▸ pk_mem _)
  intro V hV hLV
  have hTV : e.trace T ⊆ V := htr.trans hLV
  obtain ⟨K₀, hK₀, hK1, hK2⟩ := P.reg_closure m.ln
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hdP := proj_diff hlv
  have hiP := proj_inj hL hj
  have himg : l.project '' H = l.physical := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, hL.maps hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hL.surj hx
      exact ⟨z, hz, rfl⟩
  have hinv : ∀ z ∈ H, Function.invFunOn l.project H (l.project z) = z := fun z hz => hiP.leftInvOn_invFunOn hz
  have hci : ContinuousOn (Function.invFunOn l.project H) (l.project '' H) :=
    (SmallGammaGeodesics.CC.differentiableOn_leftInv hHo hdP hiP hinv).continuousOn
  have hsub : K₀ \ V ⊆ l.project '' H := fun w hw => by
    rw [himg, hphys]; exact (hK2 hw.1).resolve_right fun h => hw.2 (hTV h)
  have hKV : IsCompact (K₀ \ V) := hK₀.diff hV
  have hF : ∀ z ∈ H, z ∉ Function.invFunOn l.project H '' (K₀ \ V) → l.project z ∈ V := fun z hz hzF => by
    by_contra h
    refine hzF ⟨l.project z, ⟨hK1 (subset_closure ?_), h⟩, hinv z hz⟩
    rw [← hphys, ← himg]; exact mem_image_of_mem _ hz
  refine ⟨Function.invFunOn l.project H '' (K₀ \ V), ?_, hKV.image_of_continuousOn (hci.mono hsub), hF, fun x hx hxF w hxw => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub hw
    rw [hinv z hz]; exact hz
  have hloop : pk w ∈ loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁ → cexp w ∈ V := fun h => hTV (P.loop_trace m.ln h)
  rcases x with _ | x
  · have h3 : l.exit = pt (pk w) := hxw
    rw [hex] at h3
    exact hloop (Or.inl ⟨s₁, right_mem_Icc.2 P.cell.slt.le, OnePoint.coe_injective h3⟩)
  · have hx' : 0 ≤ x.im := N1_1.mem_closure_half hx
    have hxw' : l.chart (pt x) = pt (pk w) := hxw
    rcases hx'.eq_or_lt with h0 | h0
    · have hre : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
      rcases lt_trichotomy x.re 0 with h3 | h3 | h3
      · have h4 : pt (pk w) ∈ bank l.chart .left := ⟨_, ⟨x.re, mem_ray.2.2 h3, rfl⟩, by
          show l.chart (pt _) = _; rw [← hre]; exact hxw'⟩
        rw [hbl] at h4
        obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := h4
        exact hloop (Or.inr ⟨s, Ioo_subset_Icc_self hs, OnePoint.coe_injective he⟩)
      · have h4 : l.entry = pt (pk w) := by
          show l.chart (pt 0) = _
          rw [← hxw', hre, h3, Complex.ofReal_zero]
        rw [hen] at h4
        exact hloop (Or.inl ⟨s₀, left_mem_Icc.2 P.cell.slt.le, OnePoint.coe_injective h4⟩)
      · have h4 : pt (pk w) ∈ bank l.chart .right := ⟨_, ⟨x.re, mem_ray.1.2 h3, rfl⟩, by
          show l.chart (pt _) = _; rw [← hre]; exact hxw'⟩
        rw [hbr] at h4
        obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := h4
        exact hloop (Or.inl ⟨s, Ioo_subset_Icc_self hs, OnePoint.coe_injective he⟩)
    · have hxH : x ∈ H := h0
      have h3 := hL.chart x (N36_2Fin.H_sub hxH)
      have h4 : w = l.liftMap x := pk_injective (OnePoint.coe_injective (hxw'.symm.trans h3))
      rw [h4]
      exact hF x hxH fun h => hxF ⟨x, h, rfl⟩

end IGBlueprint.Lib.N37_4Fin
