import IGBlueprint.Lib.N79_1Standard
import MoT.S13P2

/-!
# 13.G, part L: one thick bead with independent rays; the field of every piece is given back by its area

`one_bead`: a chain of a thick wedge with independent curves is one bead, and has every property which almost every pair (field, curves) has. No measurability.
`pieces_rule`: a rule which gives back almost every field of the class `LocGFF` from its area gives back the fields of ALL pieces of a sector (`S13P2` has
this for the laws `P_w`; here the law of the sector is not known). The pieces are listed by `S13C2.Sel`, whose fields are Borel functions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace MoT.S13G

open MoT.Anc MoT.S13C0 MoT.S13P2

variable {γ : ℝ}

theorem meas_someSet {X : Type} [MeasurableSpace X] {B : Set X} (hB : MeasurableSet B) : MeasurableSet (some '' B : Set (Option X)) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hB, rfl⟩)

/-- **One bead.** -/
theorem one_bead {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) {n : ℕ} {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ] {Q : HField × (Fin n → Curve) → Prop}
    (hQ : ∀ᵐ q ∂(thickField γ W).prod μ, Q q) :
    ∀ᵐ r ∂decorate (rawWedge γ W) μ, ∃ h c, r = RawChain.single (h, c) ∧ Q (h, c) := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null hQ
  let one : HField × (ℕ → Fin n → Curve) → RawChain (Dec hWin n) := fun p => attach (RawChain.single p.1, p.2)
  have hat : Measurable (attach (U := hWin) (n := n)) := S15O1.measurable_attach
  have h1 : decorate (rawWedge γ W) μ = ((thickField γ W).prod (Measure.infinitePi fun _ : ℕ => asProb μ)).map one := by
    unfold decorate rawWedge
    rw [ite_eq_left hW]
    have h1 := Measure.map_prod_map (thickField γ W) (Measure.infinitePi fun _ : ℕ => asProb μ) (RawChain.measurable_single (X := HField)) measurable_id
    rw [Measure.map_id] at h1
    rw [h1, Measure.map_map hat (RawChain.measurable_single.prodMap measurable_id)]
    rfl
  have hone : Measurable one := hat.comp (RawChain.measurable_single.prodMap measurable_id)
  have e1 : ∀ p, one p = RawChain.single (p.1, p.2 0) := fun p => by
    funext i
    by_cases hi : i = 0
    · subst hi; rfl
    · simp [one, attach, RawChain.single, hi]
  let D : Set (RawChain (Dec hWin n)) := (⋂ i, ⋂ _ : i ≠ 0, (fun r : RawChain (Dec hWin n) => r i) ⁻¹' {none}) ∩
    (fun r : RawChain (Dec hWin n) => r 0) ⁻¹' (some '' {q : ℝ × Dec hWin n | q.1 = 0 ∧ q.2 ∈ Nᶜ})
  have hD : MeasurableSet D := by
    refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (measurable_pi_apply i) ?_).inter ((measurable_pi_apply 0) (meas_someSet ?_))
    · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · exact (measurable_fst (measurableSet_singleton 0)).inter (measurable_snd hNm.compl)
  have hsub : ∀ r ∈ D, ∃ h c, r = RawChain.single (h, c) ∧ Q (h, c) := by
    rintro r ⟨h2, ⟨⟨l, h, c⟩, ⟨hl, hq⟩, e⟩⟩
    refine ⟨h, c, funext fun i => ?_, by by_contra hcon; exact hq (hN hcon)⟩
    by_cases hi : i = 0
    · subst hi
      have hl' : l = 0 := hl
      have e' : some (l, h, c) = r 0 := e
      rw [← e', hl']; rfl
    · have h3 : r i = none := mem_iInter₂.1 h2 i hi
      rw [h3]; simp [RawChain.single, hi]
  have hae : ∀ᵐ r ∂decorate (rawWedge γ W) μ, r ∈ D := by
    rw [h1]
    refine (ae_map_iff hone.aemeasurable hD).2 ?_
    have hN' : ∀ᵐ q ∂(thickField γ W).prod μ, q ∈ Nᶜ := by rw [ae_iff]; simpa using h0
    have h4 := (Measure.ae_prod_iff_ae_ae (μ := thickField γ W) (ν := μ) (p := fun q => q ∈ Nᶜ) hNm.compl).1 hN'
    have m1 : MeasurableSet {q : HField × (ℕ → Fin n → Curve) | (q.1, q.2 0) ∈ Nᶜ} :=
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)) hNm.compl
    have h5 : ∀ᵐ q ∂(thickField γ W).prod (Measure.infinitePi fun _ : ℕ => asProb μ), (q.1, q.2 0) ∈ Nᶜ := by
      refine (Measure.ae_prod_iff_ae_ae m1).2 ?_
      filter_upwards [h4] with h hh
      have h6 : (Measure.infinitePi fun _ : ℕ => asProb μ).map (fun c => c 0) = μ := by rw [Measure.infinitePi_map_eval, asProb_eq]
      rw [← h6] at hh
      exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hh
    filter_upwards [h5] with q hq
    rw [e1]
    refine ⟨mem_iInter₂.2 fun i hi => ?_, ⟨(0, q.1, q.2 0), ⟨rfl, hq⟩, rfl⟩⟩
    show RawChain.single _ i = none
    simp [RawChain.single, hi]
  exact hae.mono hsub

/-- **The rule gives back the fields of all pieces of a sector.** -/
theorem pieces_rule {R : Measure ℂ → HField} (hR : Measurable R)
    (h1 : ∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h)
    (W : ℝ) {n : ℕ} {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ] (i : Fin (n + 1)) (hg : ∀ᵐ c ∂μ, GoodWalls (walls i c)) :
    ∀ᵐ q ∂(thickField γ W).prod μ, ∀ p, IsPiece half (walls i q.2) p → ∀ a : ℝ, 0 < a →
      R (qArea γ (chg γ hWin (mulChart a) (chg γ hWin (localCoord p.F) q.1))) = chg γ hWin (mulChart a) (chg γ hWin (localCoord p.F) q.1) := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null hg
  have hG : ∀ c ∈ Nᶜ, GoodWalls (walls i c) := fun c hc => by by_contra hn; exact hc (hN hn)
  have hG0 : ∀ᵐ c ∂μ, c ∈ Nᶜ := by rw [ae_iff]; simpa using h0
  have hne : ∀ c ∈ Nᶜ, points (S13C2.gap hWin (walls i c)) ≠ univ := fun c _ h => by
    have h2 : (0 : ℂ) ∈ points (S13C2.gap hWin (walls i c)) := h ▸ mem_univ _
    have h3 : 0 < (0 : ℂ).im := h2.1
    simp at h3
  obtain ⟨S⟩ := S13C2.exists_Sel (V := hWin) γ (S13C2.measurable_walls i) hNm.compl hG
  let F : HField × (Fin n → Curve) → RawChain HField := fun q => S.out (RawChain.single q)
  have hF : Measurable F := (S.meas_out (S13C2.measurable_walls i)).comp RawChain.measurable_single
  have hdata : ∀ q : HField × (Fin n → Curve), q.2 ∈ Nᶜ → (S.data (RawChain.single q)).Of γ half (walls i) (RawChain.single q) := fun q hq =>
    S.data_of (labelled_single q) (fun j l h c e => by obtain ⟨-, rfl⟩ := single_eq e; exact hq) hne
  -- no entry of the list has its field in the bad set
  have h3 : ∀ m, ∀ᵐ q ∂(thickField γ W).prod μ, ∀ l g, F q m = some (l, g) → g ∉ Bad γ R := fun m => by
    obtain ⟨Z, hZB, hZm, hZ, hZe⟩ := inner_kernel (inv_bad R) (umeas_bad (γ := γ) hR) (((thickField γ W).prod μ).map fun q => fieldAt (F q) m)
    have h4 : ∀ᵐ q ∂(thickField γ W).prod μ, plainBeads γ (F q) ∈ Free γ Z := by
      have hm : MeasurableSet {q | plainBeads γ (F q) ∈ Free γ Z} := ((measurable_plainBeads γ).comp hF) (measurableSet_free hZ hZm)
      refine (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 ?_)
      filter_upwards [hG0] with c hc
      -- a fixed curve: countably many pieces
      set B := walls i c
      have hO : IsOpen (half \ ((B .left).trace ∪ (B .right).trace)) := isOpen_half.sdiff ((isClosed_trace _).union (isClosed_trace _))
      let J : Set Region := {U | ∃ p, IsPiece half B p ∧ p.U = U}
      have hJ : J.Countable := (countable_comps hO).mono fun U ⟨p, hp, e⟩ => e ▸ hp.1
      have h5 : ∀ᵐ h ∂thickField γ W, ∀ U : Region, ∀ hU : U ∈ J, chg γ hWin (localCoord hU.choose.F) h ∉ Z := by
        refine (ae_ball_iff hJ).2 fun U hU => ?_
        have hc' := conf_piece hU.choose_spec.1
        exact ae_of_ae_map (measurable_chg γ hc').aemeasurable
          ((h1 _ ((S03S2.closed γ).2.1 _ hc' (S03S2.thick γ W).1)).mono fun h hh hz => hZB hz hh)
      filter_upwards [h5] with h hh
      refine (mem_free hZ _).2 ?_
      intro m' l g e hgZ
      obtain ⟨l', h', c', e1, hp, rfl⟩ := (hdata (h, c) hc).1 m' l g e
      obtain ⟨-, e2⟩ := single_eq e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
      have hU : ((S.data (RawChain.single (h, c))).piece m').U ∈ J := ⟨_, hp, rfl⟩
      exact hh _ hU ((hZ.of_eq (same_surface (γ := γ) (V := hWin) (hG c hc) Subset.rfl hp hU.choose_spec.1 hU.choose_spec.2.symm h)).1 hgZ)
    have hfm : Measurable fun q => fieldAt (F q) m := (S04C2E.measurable_fieldAt m).comp hF
    filter_upwards [h4, ae_of_ae_map hfm.aemeasurable hZe] with q h5 h6 l g e hb
    have h7 : fieldAt (F q) m = g := by simp [fieldAt, e]
    exact (mem_free hZ (F q)).1 h5 m l g e (h7 ▸ h6 (h7.symm ▸ hb))
  have h8 : ∀ᵐ q ∂(thickField γ W).prod μ, q.2 ∈ Nᶜ := by
    have := Measure.quasiMeasurePreserving_snd (μ := thickField γ W) (ν := μ) |>.ae hG0
    exact this
  filter_upwards [ae_all_iff.2 h3, h8] with q hq hc p hp
  obtain ⟨m, hm, -, hU⟩ := (hdata q hc).2.2.1 0 0 q.1 q.2 rfl p hp
  obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l', h', c', e1, hp', rfl⟩ := (hdata q hc).1 m l g e
  obtain ⟨-, e2⟩ := single_eq e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e2 : (q.1, q.2) = (h', c'))
  have h9 := hq m l _ e
  rw [(inv_bad R).of_eq (same_surface (γ := γ) (V := hWin) (hG _ hc) Subset.rfl hp' hp hU q.1)] at h9
  exact not_not.1 h9

end MoT.S13G
