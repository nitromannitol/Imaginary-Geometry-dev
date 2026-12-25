import MoT.S13T2G
import MoT.S13P1
import MoT.S13R3

/-!
# 13.T2, part H: the almost sure inputs

The ambient chain and the chain of the pieces on the left are thin (13.P1, 13.R3 and `transport`: laws `P_{a+b}`, `P_a`); every bead has a piece on
the left (12.G, weight `a - 2 < k/2 - 2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13T2

open MoT.Anc MoT.Sk13 MoT.S15O1

variable {γ : ℝ}

theorem prob_chord (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))) := by
  rw [← SRO4.fanLaw_one hγ ha hb]
  exact (SRO4.fanLaw_spec hγ _ fun i => by fin_cases i <;> simpa).2.1

/-- What almost every chord has, the chords in all beads have. -/
theorem ae_chords {n : ℕ} {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ]
    {p : (Fin n → Curve) → Prop} (hp : ∀ᵐ c ∂μ, p c) : ∀ᵐ r ∂decorate ρ μ, ∀ i l h c, r i = some (l, h, c) → p c := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hC : ∀ i : ℕ, ∀ᵐ x ∂ρ.prod (Measure.infinitePi fun _ : ℕ => asProb μ), x.2 i ∈ Nᶜ := fun i => by
    have h1 : (ρ.prod (Measure.infinitePi fun _ : ℕ => asProb μ)).map (fun x => x.2 i) = μ := by
      have h2 : (fun x : RawChain HField × (ℕ → Fin n → Curve) => x.2 i) = (fun c => c i) ∘ Prod.snd := rfl
      rw [h2, ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        Measure.infinitePi_map_eval, asProb_eq]
    have h3 : ∀ᵐ c ∂μ, c ∈ Nᶜ := by rw [ae_iff]; simpa using h0
    rw [← h1] at h3
    exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_snd).aemeasurable h3
  have hA : MeasurableSet {x : ℝ × Dec hWin n | x.2.2 ∈ Nᶜ} := (measurable_snd.comp measurable_snd) hNm.compl
  have h2 : ∀ᵐ r ∂decorate ρ μ, ∀ i, ∀ x, r i = some x → x ∈ {x : ℝ × Dec hWin n | x.2.2 ∈ Nᶜ} := by
    refine ae_all_iff.2 fun i => ?_
    unfold decorate
    refine (ae_map_iff measurable_attach.aemeasurable ((measurable_pi_apply i) (measurableSet_all hA))).2 ?_
    filter_upwards [hC i] with x hx q hq
    simp only [attach, Option.map_eq_some_iff] at hq
    obtain ⟨a, -, rfl⟩ := hq
    exact hx
  filter_upwards [h2] with r hr i l h c e
  by_contra hc
  exact hr i _ e (hN hc)

/-- What almost every ambient chain has. -/
theorem ae_ambient {n : ℕ} {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] {μ : Measure (Fin n → Curve)}
    {p : RawChain HField → Prop} (hp : ∀ᵐ r ∂ρ, p r) : ∀ᵐ r ∂decorate ρ μ, p (forget r) := by
  have hf : Measurable (forget (U := hWin) (n := n)) := RawChain.measurable_map measurable_fst
  have h1 : (decorate ρ μ).map forget = ρ := by
    unfold decorate
    rw [Measure.map_map hf measurable_attach]
    have h2 : (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → RawChain HField) = Prod.fst := by
      funext x i
      show ((x.1 i).map _).map _ = x.1 i
      cases x.1 i <;> rfl
    rw [h2, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h1] at hp
  exact ae_of_ae_map hf.aemeasurable hp

/-- A chain of law `P_w`, `w < k/2`, is thin, whatever its labels and charts are. -/
theorem ae_thin_chain {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {F : Ω → Chain (Bead γ)} (hF : HasLawOn P F (auxLaw γ w)) : ∀ᵐ ω ∂P, ∀ q, plainBeads γ q = F ω → ThinChain γ q := by
  obtain ⟨ρ', hp, hr, h1, h2⟩ := MoT.S13P1.middle_regular hγ hw hw'.le
  rw [← hr.2] at hF
  filter_upwards [transport hF (h1.mono fun _ h => h.1) (h2 hw')] with ω ⟨r', h3, h4, h5⟩ q hq
  exact (MoT.S13R3.same_beads hγ (hq.trans h5.symm) h3).1 h4

theorem prob_auxLaw (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hw' : w ≤ γ ^ 2 / 2) : IsProbabilityMeasure (auxLaw γ w) := by
  obtain ⟨ρ', hp, hr, -⟩ := MoT.S13P1.middle_regular hγ hw hw'
  rw [← hr.2]
  exact (Measure.isProbabilityMeasure_map_iff hr.1).2 hp

/-- A chord with weight less than `k/2 - 2` on the left has a piece on the left. -/
theorem left_piece {k : ℝ} {w : Side → ℝ} {c : Fin 1 → Curve} (hc : S12G.ChordGeom k w (c 0)) (hw : w .left < avoid k) :
    ∃ p, IsPiece half (walls (sideOf .left) c) p := by
  obtain ⟨A, q, hq, hs, -⟩ := (hc.many .left hw).1.nonempty
  obtain ⟨p, hp, -⟩ := S13C1.pocket_piece_times (W := c 0) ⟨hc.simple, hc.chord⟩ hq
  rw [hs, show (fun _ : Fin 1 => c 0) = c from funext fun i => by rw [Subsingleton.elim i 0]] at hp
  exact ⟨p, hp⟩

/-- **13.T2.** -/
theorem thin_seam_aux {a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hab : a + b < γ ^ 2 / 2) (hT : Cut γ a b)
    {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ) : ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d → ThinSeam γ r d := by
  have p1 := prob_auxLaw hγ (add_pos ha hb) hab.le
  have p2 := prob_auxLaw hγ hb (by linarith)
  have pρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hρ.1).1 (by rw [hρ.2]; exact p1)
  have pc := prob_chord hγ ha hb
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by have := hγ.1; have := hγ.2; nlinarith⟩
  -- the law of the left side
  have hL : HasLawOn (cutAux γ a b ρ) (sector γ 0) (auxLaw γ a) := by
    obtain ⟨h1, h2⟩ := (hT ρ hρ).1
    refine ⟨measurable_fst.comp_aemeasurable h1, ?_⟩
    have h3 := AEMeasurable.map_map_of_aemeasurable (g := Prod.fst) measurable_fst.aemeasurable h1
    rw [h2, Measure.map_fst_prod, measure_univ, one_smul] at h3
    exact h3.symm
  have h1 : ∀ᵐ r ∂cutAux γ a b ρ, ThinChain γ (forget r) :=
    ae_ambient ((ae_thin_chain hγ (add_pos ha hb) hab hρ).mono fun r h => h r rfl)
  have h2 := ae_thin_chain hγ ha (by linarith) hL
  have h3 : ∀ᵐ r ∂cutAux γ a b ρ, ∀ i l h c, r i = some (l, h, c) → S12G.ChordGeom (γ ^ 2) (fun s => s.select (a - 2) (b - 2)) (c 0) := by
    refine ae_chords (p := fun c => S12G.ChordGeom (γ ^ 2) (fun s => s.select (a - 2) (b - 2)) (c 0)) ?_
    have hm : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
    have h4 : ((oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))).map fun c => c 0) = adjLaw (γ ^ 2) (a - 2) (b - 2) := by
      unfold oneCurve
      rw [Measure.map_map (measurable_pi_apply 0) hm]
      exact Measure.map_id
    have h5 := (S12G.chord_geometry hk (l := a - 2) (r := b - 2) (by linarith) (by linarith)).1
    rw [← h4] at h5
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h5
  filter_upwards [h1, h2, h3] with r t1 t2 t3 d hd
  have hlab : S13C0.Labelled r := fun i j hi hj hij =>
    t1.labels i j (by rwa [forget_some]) (by rwa [forget_some]) (by rwa [forget_lab, forget_lab])
  have hs := (S13C0.sector_chain (γ := γ) hlab 0 fun j l h c e =>
    S13C0.goodWalls_chord (t3 j l h c e).simple (fun s => (t3 j l h c e).order s) 0).2 (d .left) (hd .left)
  refine thinSeam_of (hd .left) t1 (t2 _ hs.symm) fun i hi => ?_
  obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨p, hp⟩ := left_piece (t3 i l h c e) (by show a - 2 < γ ^ 2 / 2 - 2; linarith)
  obtain ⟨m, h6, h7, -⟩ := (hd .left).2.2.1 i l h c e p hp
  exact ⟨m, h6, h7⟩

end MoT.S13T2
