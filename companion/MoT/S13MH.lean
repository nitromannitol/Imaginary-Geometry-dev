import IGBlueprint.Lib.N79_1Standard
import MoT.S13S2K
import MoT.S05M5B

/-!
# 13.M, part H: the chain of the pieces of one side, with the other ray in them, is a chain cut by independent chords

`inner_law`: the strong form of 13.S2. There is a regular law `ρ'` of fields with the law of the given side, such that almost sure properties of `cutAux γ a b ρ'`
are almost sure properties of the inner chains `Sk13.inner e r j'`, in both directions. No measurability is asked of the properties.
`reg_of_law`: a random chain of surfaces with the law of a regular chain is almost surely the chain of a regular one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.Sk13 MoT.S13F MoT.S13S2
open MoT.S15O1 (measurable_attach)

/-- Almost surely, a point of the image law is the image of a point with an almost sure property (as in `S16C3BA`). -/
theorem ae_map_exists {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ y ∂μ.map f, ∃ x, p x ∧ f x = y := by
  obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull h
  let _ := upgradeStandardBorel Y
  have hA : NullMeasurableSet (f '' G) (μ.map f) := InteractingSLE.analyticSet_nullMeasurableSet (hGm.analyticSet_image hf) _
  have h1 : ∀ᵐ y ∂μ.map f, y ∈ f '' G := by
    rw [ae_iff]
    have e : {y | y ∉ f '' G} = (f '' G)ᶜ := rfl
    rw [e, Measure.map_apply₀ hf.aemeasurable hA.compl]
    exact measure_mono_null (fun x hx hxG => hx ⟨x, hxG, rfl⟩) hG0
  filter_upwards [h1] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hG x hx, rfl⟩

theorem std_raw (n : ℕ) : StandardBorelSpace (RawChain (Dec hWin n)) := by
  have := S05M5.std_dec (n := n)
  have : StandardBorelSpace (Option (ℝ × Dec hWin n)) := Lib.N79_1Std.option_standard
  exact inferInstanceAs (StandardBorelSpace (ℕ → Option (ℝ × Dec hWin n)))

theorem std_fields : StandardBorelSpace (RawChain HField) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  exact inferInstanceAs (StandardBorelSpace (ℕ → Option (ℝ × HField)))

variable {γ : ℝ}

/-- Every chain of beads is the chain of some fields. -/
theorem exists_raw (c : Chain (Bead γ)) : ∃ r : RawChain HField, plainBeads γ r = c := by
  induction c using Quotient.inductionOn with
  | _ s =>
    have h : ∀ b : Bead γ, ∃ h : HField, Bead.of γ h = b := fun b => by
      induction b using Quot.inductionOn with
      | _ p => exact ⟨p.1, congrArg (DBead.mk γ) (Prod.ext rfl (funext fun i => i.elim0))⟩
    choose f hf using h
    refine ⟨s.map f, congrArg Chain.mk ?_⟩
    funext i
    show ((s i).map _).map _ = s i
    cases s i <;> simp [hf]

/-- **A chain of surfaces with the law of a regular chain is almost surely regular.** -/
theorem reg_of_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Chain (Bead γ)} {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hreg : ∀ᵐ r ∂ρ, RegChain γ r) (h : HasLawOn P F (ρ.map (plainBeads γ))) : ∀ᵐ ω ∂P, ∃ r, RegChain γ r ∧ plainBeads γ r = F ω := by
  have := std_fields
  have hN := S13R1.measurable_nf γ
  have hO := S13R1.measurable_ofChain γ
  have hS : MeasurableSet {p : RawChain HField × Prop | p.2} := measurableSet_setOfPred.2 measurable_snd
  have hc : ∀ c : Chain (Bead γ), (S13R1.ofChain γ c).2 → ∀ r, S13R1.IsGood γ r → S13R1.NF γ r = (S13R1.ofChain γ c).1 → plainBeads γ r = c := by
    intro c h1 r hr e
    obtain ⟨r₀, rfl⟩ := exists_raw c
    rw [S13R1.ofChain_eq] at h1 e
    rw [← S13R1.nf_same hr, e, S13R1.nf_same h1]
  have e1 : (ρ.map (plainBeads γ)).map (S13R1.ofChain γ) = ρ.map fun r => (S13R1.NF γ r, S13R1.IsGood γ r) := by
    rw [Measure.map_map hO (measurable_plainBeads γ)]
    congr 1; funext r; exact S13R1.ofChain_eq r
  have hF : AEMeasurable (fun ω => S13R1.ofChain γ (F ω)) P := hO.comp_aemeasurable h.1
  have e2 : P.map (fun ω => S13R1.ofChain γ (F ω)) = ρ.map fun r => (S13R1.NF γ r, S13R1.IsGood γ r) := by
    rw [← e1, ← h.2, AEMeasurable.map_map_of_aemeasurable hO.aemeasurable h.1]; rfl
  have g1 : ∀ᵐ ω ∂P, (S13R1.ofChain γ (F ω)).2 := by
    refine (ae_map_iff hF hS).1 ?_
    rw [e2]
    exact (ae_map_iff (S13R1.measurable_nfgood γ).aemeasurable hS).2 (hreg.mono fun _ => S13R1.good_of_reg)
  have e3 : P.map (fun ω => (S13R1.ofChain γ (F ω)).1) = ρ.map (S13R1.NF γ) := by
    have := congrArg (Measure.map Prod.fst) e2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF, Measure.map_map measurable_fst (S13R1.measurable_nfgood γ)] at this
  have g2 := ae_map_exists hN hreg
  rw [← e3] at g2
  filter_upwards [g1, ae_of_ae_map (measurable_fst.comp_aemeasurable hF) g2] with ω h1 ⟨r, hr, e⟩
  exact ⟨r, hr, hc _ h1 r (S13R1.good_of_reg hr) e⟩

variable {s : Side} {n : ℕ} {j j' : Fin n}

/-- **The inner chain of one side is a chain cut by independent chords.** -/
theorem inner_law {w : Fin (n + 1) → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (hs : Beyond s (pos w j) (pos w j')) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : subPos s (pos w j) (pos w j') = a) (h2 : width s (∑ i, w i) (pos w j) = a + b) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, S13C0.Labelled r) {ρV : Measure (RawChain HField)} [IsProbabilityMeasure ρV] (hreg : ∀ᵐ r ∂ρV, RegChain γ r)
    (hV : HasLawOn (decorate ρ (fanLaw γ w)) (fun r => sector γ (sideOf s) (keep j r)) (ρV.map (plainBeads γ))) :
    ∃ ρ' : Measure (RawChain HField), IsProbabilityMeasure ρ' ∧ (∀ᵐ r ∂ρ', RegChain γ r) ∧ ρ'.map (plainBeads γ) = ρV.map (plainBeads γ) ∧
      (∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ q ∂cutAux γ a b ρ', Φ q) →
        ∀ᵐ r ∂decorate ρ (fanLaw γ w), ∃ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) ∧ Φ (Sk13.inner e r j')) ∧
      ∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ r ∂decorate ρ (fanLaw γ w), ∀ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) →
        Φ (Sk13.inner e r j')) → ∀ᵐ q ∂cutAux γ a b ρ', Φ q := by
  have hpβ : IsProbabilityMeasure (fanLaw γ w) := (SRO4.fanLaw_spec hγ w hw).2.1
  have hpD := S13S2.prob_decorate ρ (fanLaw γ w)
  have hpl := prob_adj hγ (pos_mem hw j)
  have hpν : IsProbabilityMeasure (adjLaw (γ ^ 2) (a - 2) (b - 2)) := by
    have := prob_adj hγ (T := a + b) (x := a) ⟨ha, by linarith⟩
    rwa [add_sub_cancel_left] at this
  have hpo := prob_oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))
  have hpo' := prob_oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2))
  obtain ⟨q, hq, -, hL⟩ := fan_listed hγ hw s j
  obtain ⟨G, hG, hGe, hGl⟩ := fan_bead hγ hw hs h1 h2 hq
  obtain ⟨hθm, hθ⟩ := theta_law (ρ := ρ) hG hGl
  set ξ : Measure (ℕ → ℕ → Curve) := Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (a - 2) (b - 2) with hξ
  set M := decorate ρ (oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2))) with hM
  set Pc := Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2)) with hPc
  have hpM : IsProbabilityMeasure M := S13S2.prob_decorate _ _
  have hE := measurable_listOut (s := s) hq γ
  have hat : Measurable fun p : (RawChain HField × (ℕ → Fin n → Curve)) × (ℕ → ℕ → Curve) => (attach p.1, p.2) :=
    (measurable_attach.comp measurable_fst).prodMk measurable_snd
  have hN : (decorate ρ (fanLaw γ w)).prod ξ =
      ((ρ.prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)).prod ξ).map (fun p => (attach p.1, p.2)) := by
    have := Measure.map_prod_map (ρ.prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)) ξ measurable_attach measurable_id
    rw [Measure.map_id] at this
    unfold decorate
    rw [asProb_eq, this]; rfl
  have hI := measurable_innerList (γ := γ) (s := s) (j := j) (j' := j') hq hG
  have hKI : Measurable fun p : RawChain (Dec hWin n) × (ℕ → ℕ → Curve) => (keep j p.1, innerList γ s q G j j' p) :=
    ((measurable_keep j).comp measurable_fst).prodMk hI
  have hm2 : Measurable fun p : RawChain (Dec hWin 1) × (ℕ → Fin 1 → Curve) => (p.1, attach (listOut γ s q p.1, p.2)) :=
    measurable_fst.prodMk (measurable_attach.comp ((hE.comp measurable_fst).prodMk measurable_snd))
  have hlaw : ((decorate ρ (fanLaw γ w)).prod ξ).map (fun p => (keep j p.1, innerList γ s q G j j' p)) =
      (M.prod Pc).map (fun p => (p.1, attach (listOut γ s q p.1, p.2))) := by
    rw [hN, Measure.map_map hKI hat, ← hθ, Measure.map_map hm2 hθm]
    congr 1
    funext p
    obtain ⟨⟨h, c⟩, η⟩ := p
    exact Prod.ext (keep_attach h c) (innerList_attach h c η)
  have hkeep : (decorate ρ (fanLaw γ w)).map (keep j) = M := by
    have h3 := congrArg (Measure.map Prod.fst) hlaw
    rw [Measure.map_map measurable_fst hKI, Measure.map_map measurable_fst hm2] at h3
    have h4 : ((decorate ρ (fanLaw γ w)).prod ξ).map (keep j ∘ Prod.fst) = (M.prod Pc).map Prod.fst := h3
    rwa [← Measure.map_map (measurable_keep j) measurable_fst, Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, measure_univ, one_smul,
      one_smul] at h4
  have hinner : ((decorate ρ (fanLaw γ w)).prod ξ).map (innerList γ s q G j j') = cutAux γ a b (M.map (listOut γ s q)) := by
    have h3 := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_snd hKI, Measure.map_map measurable_snd hm2] at h3
    rw [← cutAux_eq a b hE]
    exact h3
  have hpE : IsProbabilityMeasure (M.map (listOut γ s q)) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  -- the list for one chain
  have hlist : ∀ᵐ r ∂decorate ρ (fanLaw γ w), sector γ (sideOf s) (keep j r) = plainBeads γ (listOut γ s q (keep j r)) ∧
      ∀ η, ∃ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) ∧ Sk13.inner e r j' = innerList γ s q G j j' (r, η) := by
    filter_upwards [S13S2.ae_forget hρ, S13S2.ae_decorate hL, S13S2.ae_decorate (S13C1.walls_geometry hγ w hw),
      S13S2.ae_decorate (fan_follows hγ hw hs)] with r h3 h4 h5 h6
    have hkr : S13C0.Labelled (keep j r) := by refine S13S2.labelled_forget ?_; rw [forget_keep]; exact h3
    have hkL : ∀ i l h c, keep j r i = some (l, h, c) → Listed s q (c 0) := by
      intro i l h c e
      simp only [keep, RawChain.map, Option.map_eq_some_iff] at e
      obtain ⟨⟨l', h', c'⟩, e1, e2⟩ := e
      simp only [Prod.mk.injEq] at e2
      rw [← e2.2.2]; exact h4 i l' h' c' e1
    obtain ⟨-, e, he, heo, hei, heF⟩ := list_of (γ := γ) hkr hkL
    refine ⟨sector_list hkr hkL fun i l h c e => ?_, fun η => ⟨e, he, inner_eq (G := G) (η := η) hGe h6 heo hei heF⟩⟩
    have hc := (hkL i l h c e).1
    exact S13C0.goodWalls_chord hc.1 (S13C1.outwards hc) _
  have hsec : (M.map (listOut γ s q)).map (plainBeads γ) = ρV.map (plainBeads γ) := by
    rw [← hkeep, Measure.map_map hE (measurable_keep j), Measure.map_map (measurable_plainBeads γ) (hE.comp (measurable_keep j)), ← hV.2]
    exact Measure.map_congr (hlist.mono fun r h => h.1.symm)
  refine ⟨M.map (listOut γ s q), hpE, (S13R1.same_law hγ hsec hreg).1.1, hsec, fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [← hinner] at hΦ
    have h3 : ∀ᵐ p ∂(decorate ρ (fanLaw γ w)).prod ξ, ∃ e : CutData, e.Of γ half (walls (sideOf s)) (keep j p.1) ∧ Φ (Sk13.inner e p.1 j') := by
      filter_upwards [ae_of_ae_map hI.aemeasurable hΦ, Measure.quasiMeasurePreserving_fst.ae hlist] with p h4 h5
      obtain ⟨e, he, h6⟩ := h5.2 p.2
      exact ⟨e, he, by rw [h6]; exact h4⟩
    filter_upwards [Measure.ae_ae_of_ae_prod h3] with r hr
    exact hr.exists.choose_spec
  · have := std_raw n
    have := std_raw 1
    have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
    rw [← hinner]
    have h3 : ∀ᵐ p ∂(decorate ρ (fanLaw γ w)).prod ξ, Φ (innerList γ s q G j j' p) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hΦ, Measure.quasiMeasurePreserving_fst.ae hlist] with p h4 h5
      obtain ⟨e, he, h6⟩ := h5.2 p.2
      rw [show p = (p.1, p.2) from rfl, ← h6]; exact h4 e he
    filter_upwards [ae_map_exists hI h3] with q' ⟨p, hp, e⟩
    exact e ▸ hp

end MoT.S13M
