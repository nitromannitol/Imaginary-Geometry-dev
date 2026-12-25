import MoT.S13MJ
import MoT.S13MH
import MoT.S13S2

/-!
# 13.M, part K: what almost every chain with two rays has

`Base`: the chain is regular, the rays are good, and both single cuts read the outer lengths. `cfgV`, `cfgU`: the hypotheses `Cfg` of part J for the ray `0` (with the
side `V`) and for the ray `1` (with the side `U`). `clause2`: the second clause of 13.M for both rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.Sk13 MoT.S13C0 MoT.S13F
open MoT.S13S2 (pos_zero pos_one sum3 pos3 measurable_keep forget_keep)
open MoT.S15O1 (measurable_attach)

variable {γ x y z : ℝ}

theorem reads (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ r ∂ρ, RegChain γ r) :
    ∀ᵐ r ∂cutAux γ x y ρ, (∃ d, IsCut γ r d) ∧ ∀ d, IsCut γ r d → S13O.OuterReads γ r d := by
  have hp : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (x - 2) (y - 2))) := by
    rw [← SRO4.fanLaw_one hγ hx hy]; exact (SRO4.fanLaw_spec hγ _ (S13S2.pos2 hx hy)).2.1
  filter_upwards [S13S2.ae_forget (μ := oneCurve (adjLaw (γ ^ 2) (x - 2) (y - 2))) hρ,
    S12N.chain_null γ (flowing_sq hγ) (l := x - 2) (r := y - 2) (by linarith) (by linarith) ρ] with r hr h0
  refine ⟨?_, fun d hd => S13O.outerReads hr h0 hd⟩
  choose d hd using fun s => S13C0.exists_list (γ := γ) (A := walls (sideOf s)) S13C0.isOpen_half (S13O.labelled_of_forget hr.labels)
  exact ⟨d, hd⟩

/-! ## One ray of the fan -/

theorem keep_decorate {n : ℕ} (j : _root_.Fin n) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] (μ : Measure (_root_.Fin n → Curve))
    [IsProbabilityMeasure μ] : (decorate ρ μ).map (keep j) = decorate ρ (oneCurve (μ.map fun c => c j)) := by
  have hc : Measurable fun (c : _root_.Fin n → Curve) (_ : _root_.Fin 1) => c j := measurable_pi_iff.2 fun _ => measurable_pi_apply j
  have hc' : Measurable fun (c : Curve) (_ : _root_.Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have e : oneCurve (μ.map fun c => c j) = μ.map fun c (_ : _root_.Fin 1) => c j := by
    unfold oneCurve; rw [Measure.map_map hc' (measurable_pi_apply j)]; rfl
  have : IsProbabilityMeasure (μ.map fun c (_ : _root_.Fin 1) => c j) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hg : Measurable fun (x : ℕ → _root_.Fin n → Curve) i (_ : _root_.Fin 1) => x i j := measurable_pi_iff.2 fun i => hc.comp (measurable_pi_apply i)
  have e2 : (Measure.infinitePi fun _ : ℕ => μ.map fun c (_ : _root_.Fin 1) => c j) =
      (Measure.infinitePi fun _ : ℕ => μ).map fun x i (_ : _root_.Fin 1) => x i j :=
    (Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => hc)).symm
  have hg' : Measurable fun p : RawChain HField × (ℕ → _root_.Fin n → Curve) => (p.1, fun i (_ : _root_.Fin 1) => p.2 i j) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  unfold decorate
  rw [e, asProb_eq, asProb_eq, e2, ← S13S2.prod_map_snd hg, Measure.map_map (measurable_keep j) measurable_attach, Measure.map_map measurable_attach hg']
  congr 1
  funext x i
  show ((x.1 i).map _).map _ = (x.1 i).map _
  cases x.1 i <;> rfl

theorem prob_fan3 (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : IsProbabilityMeasure (fanLaw γ ![x, y, z]) :=
  (SRO4.fanLaw_spec hγ _ (pos3 hx hy hz)).2.1

theorem keep0 (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (fan3 γ x y z ρ).map (keep 0) = cutAux γ x (y + z) ρ := by
  have := prob_fan3 hγ hx hy hz
  have h : (fanLaw γ ![x, y, z]).map (fun c => c 0) = adjLaw (γ ^ 2) (pos ![x, y, z] 0 - 2) (∑ i, ![x, y, z] i - pos ![x, y, z] 0 - 2) :=
    SRO4.fanLaw_marginal hγ _ (pos3 hx hy hz) 0
  rw [pos_zero, sum3, show x + y + z - x - 2 = y + z - 2 by ring] at h
  unfold fan3 cutAux
  rw [keep_decorate, h]

theorem keep1 (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (fan3 γ x y z ρ).map (keep 1) = cutAux γ (x + y) z ρ := by
  have := prob_fan3 hγ hx hy hz
  have h : (fanLaw γ ![x, y, z]).map (fun c => c 1) = adjLaw (γ ^ 2) (pos ![x, y, z] 1 - 2) (∑ i, ![x, y, z] i - pos ![x, y, z] 1 - 2) :=
    SRO4.fanLaw_marginal hγ _ (pos3 hx hy hz) 1
  rw [pos_one, sum3, show x + y + z - (x + y) - 2 = z - 2 by ring] at h
  unfold fan3 cutAux
  rw [keep_decorate, h]

/-- The strong 13.S2 as it is used: a regular law `ρ'` for the side, and the transfer of almost sure properties of the inner chain. -/
def Transfer (γ a b : ℝ) (P : Measure (RawChain (Dec hWin 2))) (s : Side) (j j' : _root_.Fin 2) (ρ' : Measure (RawChain HField)) : Prop :=
  (∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ q ∂cutAux γ a b ρ', Φ q) →
    ∀ᵐ r ∂P, ∃ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) ∧ Φ (Sk13.inner e r j')) ∧
  ∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ r ∂P, ∀ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) → Φ (Sk13.inner e r j')) →
    ∀ᵐ q ∂cutAux γ a b ρ', Φ q

section Fan

variable (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
  (hρ : ∀ᵐ r ∂ρ, RegChain γ r)
include hγ hx hy hz hρ

theorem lawV {ρV : Measure (RawChain HField)} [IsProbabilityMeasure ρV] (hreg : ∀ᵐ r ∂ρV, RegChain γ r)
    (hV : HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ))) :
    ∃ ρ' : Measure (RawChain HField), IsProbabilityMeasure ρ' ∧ (∀ᵐ r ∂ρ', RegChain γ r) ∧ ρ'.map (plainBeads γ) = ρV.map (plainBeads γ) ∧
      Transfer γ y z (fan3 γ x y z ρ) .right 0 1 ρ' := by
  rw [← keep0 hγ hx hy hz] at hV
  refine inner_law (s := .right) (w := ![x, y, z]) (j := 0) (j' := 1) hγ (pos3 hx hy hz) ?_ hy hz ?_ ?_ (hρ.mono fun _ h => h.labels) hreg
    (S13S2.law_map (measurable_keep 0) hV)
  · show pos _ 0 < pos _ 1
    rw [pos_zero, pos_one]; linarith
  · show pos _ 1 - pos _ 0 = y
    rw [pos_zero, pos_one]; ring
  · show ∑ i, _ - pos _ 0 = y + z
    rw [pos_zero, sum3]; ring

theorem lawU {ρU : Measure (RawChain HField)} [IsProbabilityMeasure ρU] (hreg : ∀ᵐ r ∂ρU, RegChain γ r)
    (hU : HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ))) :
    ∃ ρ' : Measure (RawChain HField), IsProbabilityMeasure ρ' ∧ (∀ᵐ r ∂ρ', RegChain γ r) ∧ ρ'.map (plainBeads γ) = ρU.map (plainBeads γ) ∧
      Transfer γ x y (fan3 γ x y z ρ) .left 1 0 ρ' := by
  rw [← keep1 hγ hx hy hz] at hU
  refine inner_law (s := .left) (w := ![x, y, z]) (j := 1) (j' := 0) hγ (pos3 hx hy hz) ?_ hx hy ?_ ?_ (hρ.mono fun _ h => h.labels) hreg
    (S13S2.law_map (measurable_keep 1) hU)
  · show pos _ 0 < pos _ 1
    rw [pos_zero, pos_one]; linarith
  · exact pos_zero
  · exact pos_one

/-! ## Almost every chain -/

/-- See the head of the file. -/
structure Base (γ : ℝ) (r : RawChain (Dec hWin 2)) : Prop where
  reg : RegChain γ (forget r)
  rays : ∀ i l h c, r i = some (l, h, c) → S13S1.TwoRays c
  good : ∀ i l h c, r i = some (l, h, c) → ∀ i, GoodWalls (walls i c)
  cut : ∀ j, ∃ d, IsCut γ (keep j r) d
  reads : ∀ j d, IsCut γ (keep j r) d → S13O.OuterReads γ (keep j r) d

theorem ae_base : ∀ᵐ r ∂fan3 γ x y z ρ, Base γ r := by
  have := prob_fan3 hγ hx hy hz
  have h0 := reads hγ hx (add_pos hy hz) hρ
  have h1 := reads hγ (add_pos hx hy) hz hρ
  rw [← keep0 hγ hx hy hz] at h0
  rw [← keep1 hγ hx hy hz] at h1
  filter_upwards [S13S2.ae_forget (μ := fanLaw γ ![x, y, z]) hρ, S13S2.ae_decorate (ρ := ρ) (S13S1.ae_twoRays hγ _ (pos3 hx hy hz)),
    S13S2.ae_decorate (ρ := ρ) (S13C1.walls_geometry hγ _ (pos3 hx hy hz)), ae_of_ae_map (measurable_keep 0).aemeasurable h0,
    ae_of_ae_map (measurable_keep 1).aemeasurable h1] with r a b c d e
  refine ⟨a, b, fun i l h k hk => (c i l h k hk).1, fun j => ?_, fun j => ?_⟩
  · fin_cases j
    exacts [d.1, e.1]
  · fin_cases j
    exacts [d.2, e.2]

end Fan

variable {r : RawChain (Dec hWin 2)}

theorem Base.labels (B : Base γ r) : Labelled r := S13S2.labelled_forget B.reg.labels

theorem Base.keep_labels (B : Base γ r) (j : _root_.Fin 2) : Labelled (keep j r) := S13S2.labelled_forget (by rw [forget_keep]; exact B.reg.labels)

theorem Base.chords (B : Base γ r) (j : _root_.Fin 2) : Chords (keep j r) := fun i l h c e => by
  simp only [keep, RawChain.map, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at e
  obtain ⟨l', h', c', e1, -, -, rfl⟩ := e
  have := B.rays i l' h' c' e1
  fin_cases j
  exacts [this.1, this.2.1]

theorem Base.simple (B : Base γ r) (j : _root_.Fin 2) (i : ℕ) (hi : (r i).isSome) : (curveAt r i j).Simple := by
  obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
  have := B.rays i l h c e
  rw [show curveAt r i j = c j by simp [curveAt, e]]
  fin_cases j
  exacts [this.1.1, this.2.1.1]

theorem Base.lists (B : Base γ r) (i : _root_.Fin 3) : ∃ d : CutData, d.Of γ half (walls i) r :=
  (sector_chain (γ := γ) B.labels i fun k l h c e => B.good k l h c e i).1

theorem Base.sector_eq (B : Base γ r) {i : _root_.Fin 3} {d : CutData} (hd : d.Of γ half (walls i) r) : sector γ i r = plainBeads γ d.out :=
  (sector_chain (γ := γ) B.labels i fun k l h c e => B.good k l h c e i).2 d hd

theorem Base.thin (B : Base γ r) (j : _root_.Fin 2) : Thin (keep j r) := by
  obtain ⟨F, hF⟩ := B.cut j
  exact thin_of (by rw [forget_keep]; exact B.reg) (B.reads j F hF)

theorem three {a b c : CutData} (ha : a.Of γ half (walls 0) r) (hb : b.Of γ half (walls 1) r) (hc : c.Of γ half (walls 2) r) :
    ∀ i, ((![a, b, c] : _root_.Fin 3 → CutData) i).Of γ half (walls i) r := by
  intro i; fin_cases i
  exacts [ha, hb, hc]

theorem Base.nestsV (B : Base γ r) {e : CutData} (he : e.Of γ half (walls 1) (keep 0 r)) : Nests γ r e (Sk13.inner e r 1) 1 2 := fun d₀ d₁ h0 h1 => by
  obtain ⟨b, hb⟩ := B.lists 0
  obtain ⟨F, hF⟩ := (S13S1.sectors_det (γ := γ) B.rays (three hb h0 h1)).1 e he
  exact ⟨F, hF.cut, ⟨hF.out .left, hF.idx .left, hF.chart .left⟩, ⟨hF.out .right, hF.idx .right, hF.chart .right⟩⟩

theorem Base.nestsU (B : Base γ r) {e : CutData} (he : e.Of γ half (walls 0) (keep 1 r)) : Nests γ r e (Sk13.inner e r 0) 0 1 := fun d₀ d₁ h0 h1 => by
  obtain ⟨b, hb⟩ := B.lists 2
  obtain ⟨F, hF⟩ := (S13S1.sectors_det (γ := γ) B.rays (three h0 h1 hb)).2 e he
  exact ⟨F, hF.cut, ⟨hF.out .left, hF.idx .left, hF.chart .left⟩, ⟨hF.out .right, hF.idx .right, hF.chart .right⟩⟩

/-- A regular law cut by independent chords. -/
theorem ae_inner {a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) {ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ']
    (hr : ∀ᵐ r ∂ρ', RegChain γ r) : ∀ᵐ q ∂cutAux γ a b ρ', Inner γ q ∧ ∃ d, IsCut γ q d := by
  have hg := S13S2.pos2 ha hb
  have := (SRO4.fanLaw_spec hγ _ hg).2.1
  have h1 : ∀ᵐ q ∂cutAux γ a b ρ', ∀ i l h c, q i = some (l, h, c) → ∀ j, N5_3Fin.Good (c j) := by
    rw [S13S2.fan_one hγ ha hb]
    exact S13S2.ae_decorate ((S13C1.fan_good hγ _ hg).mono fun c h => h.1)
  filter_upwards [h1, reads hγ ha hb hr] with q h2 h3
  exact ⟨⟨fun i l h c e => h2 i l h c e 0, h3.2⟩, h3.1⟩

/-! ## The hypotheses of part J -/

/-- The lists of the side `s` of the ray `j` are regular. -/
theorem ae_reg_lists {j : _root_.Fin 2} {s : Side} {P : Measure (RawChain (Dec hWin 2))} (hB : ∀ᵐ r ∂P, Base γ r) {ρV : Measure (RawChain HField)}
    [IsProbabilityMeasure ρV] (hreg : ∀ᵐ r ∂ρV, RegChain γ r) (hV : HasLawOn P (fun r => sector γ (sideOf s) (keep j r)) (ρV.map (plainBeads γ))) :
    ∀ᵐ r ∂P, ∀ e, Lists γ (keep j r) s e → RegChain γ e.out := by
  filter_upwards [hB, reg_of_law hreg hV] with r B ⟨r', h1, h2⟩ e he
  refine S13R1.reg_congr ?_ h1
  rw [h2]
  refine ((sector_chain (γ := γ) (B.keep_labels j) (sideOf s) fun i l h c e => ?_).2 e he).symm
  have hc := B.chords j i l h c e
  exact goodWalls_chord hc.1 (S13C1.outwards hc) _

/-- The lists of the middle sector are regular. -/
theorem ae_reg_mid {P : Measure (RawChain (Dec hWin 2))} (hB : ∀ᵐ r ∂P, Base γ r) {ρB : Measure (RawChain HField)} [IsProbabilityMeasure ρB]
    (hreg : ∀ᵐ r ∂ρB, RegChain γ r) (h : HasLawOn P (sector γ 1) (ρB.map (plainBeads γ))) :
    ∀ᵐ r ∂P, ∀ d : CutData, d.Of γ half (walls 1) r → RegChain γ d.out := by
  filter_upwards [hB, reg_of_law hreg h] with r B ⟨r', h1, h2⟩ d hd
  exact S13R1.reg_congr (by rw [h2]; exact (B.sector_eq hd).symm) h1

theorem ae_cfg {a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) {j j' : _root_.Fin 2} {τ : Side} {P : Measure (RawChain (Dec hWin 2))}
    (hB : ∀ᵐ r ∂P, Base γ r) {ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ'] (hr : ∀ᵐ r ∂ρ', RegChain γ r)
    (hT : Transfer γ a b P τ.opp j j' ρ') (hL : ∀ᵐ r ∂P, ∀ e, Lists γ (keep j r) τ.opp e → RegChain γ e.out)
    (hN : ∀ r, Base γ r → ∀ e, Lists γ (keep j r) τ.opp e → ∀ d : CutData, d.Of γ half (walls 1) r →
      ∃ F, IsCut γ (Sk13.inner e r j') F ∧ Nest e d (F τ)) : ∀ᵐ r ∂P, Cfg γ r j j' τ := by
  filter_upwards [hB, hT.1 _ (ae_inner hγ ha hb hr), hL] with r B ⟨e, he, hi⟩ hl
  exact ⟨B.keep_labels j, B.chords j, B.thin j, hN r B, ⟨e, he, hl e he, hi.1⟩, B.lists 1⟩

/-- **Clause 2**: the cut of the side at the ray `j'` matches if and only if the two sectors at this ray do. -/
theorem clause2 {a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) {j j' : _root_.Fin 2} {s : Side} {i₀ i₁ : _root_.Fin 3}
    {P : Measure (RawChain (Dec hWin 2))} (hB : ∀ᵐ r ∂P, Base γ r) {ρ' ρV : Measure (RawChain HField)} [IsProbabilityMeasure ρ'] [IsProbabilityMeasure ρV]
    (hr : ∀ᵐ r ∂ρ', RegChain γ r) (hr' : ∀ᵐ r ∂ρV, RegChain γ r) (he : ρ'.map (plainBeads γ) = ρV.map (plainBeads γ))
    (hT : Transfer γ a b P s j j' ρ') (h0 : ∀ c, walls i₀ c .right = c j') (h1 : ∀ c, walls i₁ c .left = c j')
    (hN : ∀ r, Base γ r → ∀ e, Lists γ (keep j r) s e → Nests γ r e (Sk13.inner e r j') i₀ i₁) :
    CutMatches γ (cutAux γ a b ρV) ↔
      ∀ᵐ r ∂P, ∀ d₀ d₁ : CutData, d₀.Of γ half (walls i₀) r → d₁.Of γ half (walls i₁) r → SeamOK γ d₀ d₁ := by
  have hI := ae_inner hγ ha hb hr
  have e1 : CutMatches γ (cutAux γ a b ρV) ↔ CutMatches γ (cutAux γ a b ρ') :=
    ⟨S13R1.same_matching hγ ha hb he hr', S13R1.same_matching hγ ha hb he.symm hr⟩
  rw [e1]
  constructor
  · intro H
    have h2 : ∀ᵐ q ∂cutAux γ a b ρ', Inner γ q ∧ ∀ F, IsCut γ q F → SeamOK γ (F .left) (F .right) := by
      filter_upwards [hI, H] with q h3 h4
      exact ⟨h3.1, fun F hF => Sk13.Matches.seamOK (h4.2 F hF)⟩
    filter_upwards [hB, hT.1 _ h2] with r B ⟨e, he, h3, h4⟩ d₀ d₁ hd₀ hd₁
    exact inner_forth (B.chords j) he (hN r B e he) h3.chords (B.simple j') h0 h1 h4 hd₀ hd₁
  · intro H
    have h2 := hT.2 (fun q => Chords q → ∀ F, IsCut γ q F → SeamOK γ (F .left) (F .right)) (by
      filter_upwards [hB, H] with r B h3 e he hq F hF
      exact inner_back (B.chords j) he (hN r B e he) hq (B.simple j') h0 h1 B.lists h3 hF)
    filter_upwards [hI, h2] with q h3 h4
    exact ⟨h3.2, fun F hF => (h3.1.reads F hF).matches (h4 h3.1.chords F hF)⟩

end MoT.S13M
