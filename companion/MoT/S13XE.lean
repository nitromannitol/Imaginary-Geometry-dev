import MoT.S13XB
import MoT.SRO3
import MoT.S04J1
import MoT.S15O1C
import MoT.S12G

/-!
# 13.X, part E: laws in the mirror

`rawWedge_flip`: the wedges are symmetric. `cutAux_mir`: the mirror carries the chain of law `ρ` cut by `SLE_k(x-2; y-2)` to the mirrored chain cut
by `SLE_k(y-2; x-2)`. `cF`: the mirror on ordered chains of surfaces. `ae_goodC`: the curves of almost every chain are simple chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13X

open MoT.Anc MoT.SRO3
open IGBlueprint.Lib.N5_3Fin (Good)

variable {γ : ℝ}

theorem measurable_mapFlip : Measurable (RawChain.map flip) := RawChain.measurable_map measurable_flip

/-! ## The wedges -/

theorem thick_flip (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : (thickField γ W).map flip = thickField γ W := by
  have hm := SRO3.aemeasurable_thick hγ hW
  have hm2 : Measurable (Prod.map id flip : TwoSided × HField → TwoSided × HField) := measurable_id.prodMap measurable_flip
  have e : (fieldSample hWin latH).map (Prod.map id flip) = fieldSample hWin latH := by
    unfold fieldSample
    rw [← Measure.map_prod_map _ _ measurable_id measurable_flip, Measure.map_id]
    exact congrArg _ S03F3.symm_half.2.1.2
  unfold thickField
  rw [AEMeasurable.map_map_of_aemeasurable measurable_flip.aemeasurable hm]
  conv_rhs => rw [← e]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [e]; exact hm) hm2.aemeasurable]
  refine Measure.map_congr ((ae_good_sample latH).mono fun p hp => ?_)
  exact S04C1.flip_rad (firstHit_good zero_le_two _ hp) p.2

theorem bead_flip (γ c : ℝ) : (beadMeasure γ c).map flip = beadMeasure γ c := (S04C1.symm_bead γ c).2.1.2

/-- The point measure of a mapped list. -/
theorem pointMeasure_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) (r : ℕ → Option X) :
    pointMeasure (fun n => (r n).map f) = (pointMeasure r).map f := by
  unfold pointMeasure
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext n
  show ((r n).map f).elim 0 Measure.dirac = ((r n).elim 0 Measure.dirac).map f
  cases r n with
  | none => exact (Measure.map_zero f).symm
  | some x => exact (Measure.map_dirac' hf x).symm

theorem sameChain_map {X Y : Type} (f : X → Y) {r s : RawChain X} (h : SameChain r s) : SameChain (r.map f) (s.map f) := by
  obtain ⟨e, h1, h2⟩ := h
  have i : ∀ (t : RawChain X) n, ((t.map f) n).isSome ↔ (t n).isSome := fun t n => by simp [RawChain.map]
  have g : ∀ (t : RawChain X) n (h : ((t.map f) n).isSome) (h' : (t n).isSome), ((t.map f) n).get h = (((t n).get h').1, f ((t n).get h').2) :=
    fun t n h h' => by simp [RawChain.map]
  refine ⟨⟨fun n => ⟨(e ⟨n.1, (i r _).1 n.2⟩).1, (i s _).2 (e ⟨n.1, (i r _).1 n.2⟩).2⟩,
    fun n => ⟨(e.symm ⟨n.1, (i s _).1 n.2⟩).1, (i r _).2 (e.symm ⟨n.1, (i s _).1 n.2⟩).2⟩, fun n => by simp, fun n => by simp⟩,
    fun n => ?_, fun n m => ?_⟩
  · exact (congrArg Prod.snd (g r n.1 n.2 _)).trans ((congrArg f (h1 ⟨n.1, (i r _).1 n.2⟩)).trans (congrArg Prod.snd (g s _ _ _)).symm)
  · have a1 := congrArg Prod.fst (g r n.1 n.2 ((i r _).1 n.2))
    have a2 := congrArg Prod.fst (g r m.1 m.2 ((i r _).1 m.2))
    have b1 := congrArg Prod.fst (g s _ ((i s _).2 (e ⟨n.1, (i r _).1 n.2⟩).2) (e ⟨n.1, (i r _).1 n.2⟩).2)
    have b2 := congrArg Prod.fst (g s _ ((i s _).2 (e ⟨m.1, (i r _).1 m.2⟩).2) (e ⟨m.1, (i r _).1 m.2⟩).2)
    exact (iff_of_eq (congrArg₂ (· < ·) a1 a2)).trans
      ((h2 ⟨n.1, (i r _).1 n.2⟩ ⟨m.1, (i r _).1 m.2⟩).trans (iff_of_eq (congrArg₂ (· < ·) b1 b2)).symm)

theorem plainBeads_inv (γ : ℝ) (r s : RawChain HField) (h : Sk04.SamePoints r s) : plainBeads γ r = plainBeads γ s := by
  obtain ⟨e, he⟩ := h
  exact Quotient.sound (sameChain_map _ ⟨e, fun n => by rw [he], fun n m => by rw [he, he]⟩)

theorem thin_flip (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : W < γ ^ 2 / 2) :
    HasLawOn (thinRaw γ W) (fun r => plainBeads γ (r.map flip)) ((thinRaw γ W).map (plainBeads γ)) := by
  have hc : 0 < -wedgeDrift γ W := by have := hγ.1; unfold wedgeDrift; rw [← neg_div]; exact div_pos (by linarith) this
  have := SRO3.sigmaFinite_beadMeasure hγ hc
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W)) with hμ
  have hf : Measurable (Prod.map id flip : ℝ × HField → ℝ × HField) := measurable_id.prodMap measurable_flip
  have e : μ.map (Prod.map id flip) = μ := by
    rw [hμ, ← Measure.map_prod_map _ _ measurable_id measurable_flip, Measure.map_id, bead_flip]
  have h1 := POIA.image (S04J0.isPoisson_poissonSeq μ) hf
  rw [e] at h1
  have h2 : Lev.IsPoisson (fun r : RawChain HField => pointMeasure (r.map flip)) μ (thinRaw γ W) := by
    refine cast ?_ h1
    congr 1
    funext r
    exact (pointMeasure_map hf r).symm
  exact S04J1.law_of_samePoints measurable_mapFlip.aemeasurable h2 (measurable_plainBeads γ) (plainBeads_inv γ)

/-- **The wedges are symmetric.** -/
theorem rawWedge_flip (hγ : γ ∈ Ioo 0 2) (W : ℝ) : HasLawOn (rawWedge γ W) (fun r => plainBeads γ (r.map flip)) (wedge γ W) := by
  unfold wedge rawWedge
  split_ifs with h
  · have hq : Measurable fun r : RawChain HField => plainBeads γ (r.map flip) := (measurable_plainBeads γ).comp measurable_mapFlip
    refine ⟨hq.aemeasurable, ?_⟩
    have e : (fun r : RawChain HField => plainBeads γ (r.map flip)) ∘ RawChain.single = (plainBeads γ ∘ RawChain.single) ∘ flip := by
      funext g
      show plainBeads γ _ = plainBeads γ _
      congr 1; funext n; unfold RawChain.map RawChain.single; split_ifs <;> rfl
    rw [Measure.map_map hq RawChain.measurable_single, e,
      ← Measure.map_map ((measurable_plainBeads γ).comp RawChain.measurable_single) measurable_flip, thick_flip hγ h,
      Measure.map_map (measurable_plainBeads γ) RawChain.measurable_single]
  · exact thin_flip hγ (not_le.1 h)

/-! ## The curves -/

theorem measurable_mir : Measurable fun c : Curve => c.map mirror := by
  rw [Lib.N1_1.map_eq_cmap' Lib.N1_1.iso_mirror]; exact Lib.N1_1.measurable_cmap _

theorem measurable_mF (n : ℕ) : Measurable (mF (n := n)) := measurable_pi_iff.2 fun i => measurable_mir.comp (measurable_pi_apply i)

theorem measurable_mR : Measurable mR :=
  RawChain.measurable_map ((measurable_flip.comp measurable_fst).prodMk ((measurable_mF 1).comp measurable_snd))

theorem k_pos (hγ : γ ∈ Ioo 0 2) : 0 < γ ^ 2 := by have := hγ.1; positivity

/-- The law of the curve in one bead. -/
def one (γ x y : ℝ) : Measure (Fin 1 → Curve) := oneCurve (adjLaw (γ ^ 2) (x - 2) (y - 2))

theorem one_prob (hγ : γ ∈ Ioo 0 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : IsProbabilityMeasure (one γ x y) := by
  have h1 : IsProbabilityMeasure (adjLaw (γ ^ 2) (x - 2) (y - 2)) :=
    Lib.StageLaw.isProbabilityMeasure_chordal (k_pos hγ) (Lib.N7_1.legal_adj (by linarith) (by linarith)).1
  unfold one oneCurve; infer_instance

theorem one_mir (hγ : γ ∈ Ioo 0 2) (x y : ℝ) : (one γ x y).map mF = one γ y x := by
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h := Lib.N3_2.adj_mirror (γ ^ 2) (y - 2) (x - 2) (k_pos hγ)
  unfold one oneCurve
  rw [Measure.map_map (measurable_mF 1) hc, ← h]
  unfold inChart
  rw [Measure.map_map hc measurable_mir]
  rfl

/-- **The mirror of a cut chain.** -/
theorem cutAux_mir (hγ : γ ∈ Ioo 0 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (cutAux γ x y ρ).map mR = cutAux γ y x (ρ.map (RawChain.map flip)) := by
  have p1 := one_prob hγ hx hy
  have p2 := one_prob hγ hy hx
  have hg : Measurable fun (c : ℕ → Fin 1 → Curve) i => mF (c i) := measurable_pi_iff.2 fun i => (measurable_mF 1).comp (measurable_pi_apply i)
  have e2 : (Measure.infinitePi fun _ : ℕ => one γ x y).map (fun c i => mF (c i)) = Measure.infinitePi fun _ : ℕ => one γ y x := by
    have := Measure.infinitePi_map_pi (fun _ : ℕ => one γ x y) (fun _ => measurable_mF 1)
    simp only [one_mir hγ] at this
    exact this
  show (decorate ρ (one γ x y)).map mR = decorate _ (one γ y x)
  unfold decorate
  rw [asProb_eq, asProb_eq, ← e2, Measure.map_prod_map _ _ measurable_mapFlip hg, Measure.map_map measurable_mR S15O1.measurable_attach,
    Measure.map_map S15O1.measurable_attach (measurable_mapFlip.prodMap hg)]
  congr 1
  funext p i
  show ((p.1 i).map _).map _ = ((p.1 i).map _).map _
  cases p.1 i <;> rfl

/-- Almost surely all curves are simple chords. -/
theorem ae_goodC (hγ : γ ∈ Ioo 0 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    ∀ᵐ r ∂cutAux γ x y ρ, GoodC r := by
  have hk : flowing (γ ^ 2) := ⟨k_pos hγ, by have := hγ.1; have := hγ.2; nlinarith⟩
  have p1 := one_prob hγ hx hy
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h1 : ∀ᵐ c ∂one γ x y, Good (c 0) := by
    obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull
      (S12G.chord_geometry hk (l := x - 2) (r := y - 2) (by linarith) (by linarith)).1
    have h2 : ∀ᵐ c ∂one γ x y, c 0 ∈ G := (ae_map_iff hc.aemeasurable ((measurable_pi_apply (0 : Fin 1)) hGm)).2 hG0
    exact h2.mono fun c h => ⟨(hG _ h).simple, (hG _ h).chord⟩
  obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull h1
  have h3 : ∀ i : ℕ, ∀ᵐ p ∂ρ.prod (Measure.infinitePi fun _ : ℕ => one γ x y), p.2 i ∈ G := fun i => by
    have h4 : ∀ᵐ c ∂Measure.infinitePi (fun _ : ℕ => one γ x y), c i ∈ G := by
      have h5 := Measure.infinitePi_map_eval (fun _ : ℕ => one γ x y) i
      rw [← h5] at hG0
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hG0
    exact Measure.quasiMeasurePreserving_snd.ae h4
  have hm : ∀ i : ℕ, MeasurableSet {r : RawChain (Dec hWin 1) | ∀ q, r i = some q → q ∈ {q : ℝ × Dec hWin 1 | q.2.2 ∈ G}} := fun i => by
    have h7 : MeasurableSet {q : ℝ × Dec hWin 1 | q.2.2 ∈ G} := (measurable_snd.comp measurable_snd) hGm
    exact (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × Dec hWin 1)) i) (S15O1.measurableSet_all h7)
  have h6 : ∀ᵐ r ∂cutAux γ x y ρ, ∀ i, ∀ q, r i = some q → q ∈ {q : ℝ × Dec hWin 1 | q.2.2 ∈ G} := by
    refine ae_all_iff.2 fun i => ?_
    show ∀ᵐ r ∂decorate ρ (one γ x y), _
    unfold decorate
    rw [asProb_eq]
    refine (ae_map_iff S15O1.measurable_attach.aemeasurable (hm i)).2 ?_
    filter_upwards [h3 i] with p hp q hq
    simp only [attach, Option.map_eq_some_iff] at hq
    obtain ⟨a, -, rfl⟩ := hq
    exact hp
  filter_upwards [h6] with r hr i l h c e
  exact hG _ (hr i _ e)

/-- What almost every ambient chain has. -/
theorem ae_labelled {x y : ℝ} (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ]
    (h : ∀ᵐ r ∂ρ, S13C0.Labelled r) : ∀ᵐ r ∂cutAux γ x y ρ, S13C0.Labelled r := by
  have hm : Measurable (forget (U := hWin) (n := 1)) := RawChain.measurable_map measurable_fst
  have h1 : (cutAux γ x y ρ).map forget = ρ := by
    unfold cutAux decorate
    rw [Measure.map_map hm S15O1.measurable_attach]
    have h2 : (forget ∘ attach : RawChain HField × (ℕ → Fin 1 → Curve) → RawChain HField) = Prod.fst := by
      funext x i
      show ((x.1 i).map _).map _ = x.1 i
      cases x.1 i <;> rfl
    rw [h2, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h1] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with r hr i j hi hj e
  unfold forget at hr
  exact hr i j (by rwa [map_isSome]) (by rwa [map_isSome]) (by rwa [map_lab, map_lab])

/-! ## The mirror on ordered chains of surfaces -/

theorem flip_same {p q : Dec hWin 0} (h : SameDisk γ p q) : Bead.of γ (flip p.1) = Bead.of γ (flip q.1) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine (DBead.mk_eq_iff γ _ _).2 ⟨a, ha, Prod.ext ?_ (funext fun i => i.elim0)⟩
  show flip (chg γ hWin (mulChart a) p.1) = chg γ hWin (mulChart a) (flip p.1)
  refine Mir.ext mi_half (mir_flip _) ?_
  have h1 := Mir.chg (γ := γ) mi_half mi_half (mir_flip p.1) (conf_mul_half ha)
  have e : mC (mulChart (a : ℂ)) = mulChart (a : ℂ) := by
    funext z; unfold mC mulChart; rw [sg_smul, sg_sg]
  rwa [e] at h1

/-- The mirrored bead. -/
def bF (γ : ℝ) : Bead γ → Bead γ := Quot.lift (fun p => Bead.of γ (flip p.1)) fun _ _ h => flip_same h

theorem bF_of (h : HField) : bF γ (Bead.of γ h) = Bead.of γ (flip h) := rfl

theorem measurable_bF : Measurable (bF γ) :=
  measurable_iff_le_map.2 fun _ hs => ((Bead.measurable_of γ).comp (measurable_flip.comp measurable_fst)) hs

/-- The mirrored ordered chain. -/
def cF (γ : ℝ) : Chain (Bead γ) → Chain (Bead γ) := Quotient.lift (fun r => Chain.mk (r.map (bF γ))) fun _ _ h => Quotient.sound (sameChain_map _ h)

theorem measurable_cF : Measurable (cF γ) := by
  have h : Measurable fun r : RawChain (Bead γ) => Chain.mk (r.map (bF γ)) := Chain.measurable_mk.comp (RawChain.measurable_map measurable_bF)
  exact measurable_iff_le_map.2 fun _ hs => h hs

theorem cF_plain (r : RawChain HField) : cF γ (plainBeads γ r) = plainBeads γ (r.map flip) := by
  show Chain.mk ((r.map (Bead.of γ)).map (bF γ)) = Chain.mk ((r.map flip).map (Bead.of γ))
  congr 1
  funext i
  show ((r i).map _).map _ = ((r i).map _).map _
  cases r i <;> rfl

end MoT.S13X
