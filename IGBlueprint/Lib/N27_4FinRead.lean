import IGBlueprint.Lib.N27_4FinSite
import IGBlueprint.Lib.N42_1FinMPiece

/-!
# Node 27.4: the readings at the seed and at the landings

`Site.seed`: the pocket at its seed. `Site.land`: the pocket at the first return to the real line
after a rational time, when this return is a landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar)

variable {Ω : Type} [MeasurableSpace Ω]

theorem eval_H {μ : Measure Ω} {X : Ω → ℂ → ℂ} (hX : ∀ z ∈ QuantumZipper.H, AEMeasurable (fun ω => X ω z) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (X ω) QuantumZipper.H) {p : Ω → ℂ} (hp : AEMeasurable p μ)
    (hpH : ∀ᵐ ω ∂μ, p ω ∈ QuantumZipper.H) : AEMeasurable (fun ω => X ω (p ω)) μ := by
  classical
  have hO : MeasurableSet QuantumZipper.H := QuantumZipper.isOpen_H.measurableSet
  have hI : Complex.I ∈ QuantumZipper.H := by show 0 < Complex.I.im; simp
  let P : ℂ → QuantumZipper.H := fun z => if h : z ∈ QuantumZipper.H then ⟨z, h⟩ else ⟨Complex.I, hI⟩
  have hP : Measurable P := Measurable.dite measurable_id measurable_const hO
  have h1 : AEMeasurable (fun ω => X ω (P (p ω) : ℂ)) μ :=
    eval_meas (X := fun ω (i : QuantumZipper.H) => X ω (i : ℂ)) (fun i => hX i i.2)
      (hc.mono fun ω h => h.comp_continuous continuous_subtype_val fun i => i.2) (hP.comp_aemeasurable hp)
  refine h1.congr ?_
  filter_upwards [hpH] with ω h
  show X ω (P (p ω) : ℂ) = _
  rw [show P (p ω) = ⟨p ω, h⟩ from dite_eq_left h]

section

variable {μ : Measure Ω} {k : ℝ} {e : Side} {m θ xb : ℝ} {V : Set ℂ} {T : HField} {h : Ω → HField}
    {f g : Ω → Passage} {Γ Δ Γ' Δ' : Ω → ℝ≥0 → ℂ} {τ σ : Ω → ℝ → ℝ≥0} {W : Ω → ℂ → ℂ} {α : Ω → ℂ → ℝ}
    {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage} {ρ : Ω → ℝ≥0 → ℝ≥0}

/-- The field of the pocket. -/
def pfield (k θ : ℝ) (T : HField) (h : Ω → HField) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (ω : Ω) : HField :=
  coordField hWin (W ω) (α ω) (chi k) (shift (h ω + T) (θ * chi k))

theorem Site.strand (H : Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ) (hk : flowing k)
    (hm : -2 < m) : ∀ᵐ ω ∂μ, StrandOK k (Word.one e.opp 0 m) (a ω) ∧ (a ω).life = ⊤ := by
  have hl := one_legal (s := e.opp) hm
  have hr := N5_2.ready_of_legal hl
  have h1 : ∀ᵐ b ∂stageLaw k (Word.one e.opp 0 m), StrandOK k (Word.one e.opp 0 m) b ∧ b.life = ⊤ :=
    (ae_strand hk hr fun s x hx => by
      have := hl.2 s _ (abs_nonneg x)
      unfold crit; linarith [hk.2]).and
      ((N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hr).mono fun b h => h.2.2.2.2.2 hl)
  rw [← N15_6.coupled_fst hk.1 hr.1] at h1
  exact H.full _ (ae_of_ae_map measurable_fst.aemeasurable h1)

theorem Site.seed (H : Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ) (hk : flowing k)
    (hm : -2 < m) : Reading μ k e m θ xb T h Γ Δ s₀ t₀ univ W α (fun ω => ((a ω).path, pfield k θ T h W α ω)) a ρ where
  mG := .univ
  mW := H.coord
  mX := by
    have h1 := measurable_snd.comp_aemeasurable H.pair
    exact h1
  plate := H.plate.mono fun _ h _ => h
  avoid := fun c hc S hS => by
    have h1 := (landing_read hk.1 hm e.opp hS hc).1
    have h2 := ae_of_ae_map (N4_5K.aem_pair hk.1 (N4_6.ready_one e.opp hm).1) h1
    exact (H.full _ h2).mono fun _ h _ => h
  field := Eventually.of_forall fun _ _ => rfl
  view := H.scene.mono fun ω h1 _ h2 h3 => ⟨(h1 h2 h3).reg.gen, rfl, _, _, (h1 h2 h3).view₀⟩

/-- A real value that passes all the real values before a given time. -/
def Passes (s : Side) : Set (ℂ × ℂ) := {p | p.1.im ≠ 0 ∨ s.sign * p.1.re < s.sign * p.2.re}

theorem passes_open (s : Side) : IsOpen (Passes s) := by
  show IsOpen ({p : ℂ × ℂ | p.1.im ≠ 0} ∪ {p | s.sign * p.1.re < s.sign * p.2.re})
  refine (isOpen_ne_fun (Complex.continuous_im.comp continuous_fst) continuous_const).union (isOpen_lt ?_ ?_)
  · exact continuous_const.mul (Complex.continuous_re.comp continuous_fst)
  · exact continuous_const.mul (Complex.continuous_re.comp continuous_snd)

/-- The first return after `q` is a landing. -/
def Lands (s : Side) (q : ℝ≥0) (y : ℝ≥0 → ℂ) : Prop :=
  q < nextReal y q ∧ (y (nextReal y q)).re ∈ s.ray ∧ ∀ u ∈ Icc 0 q, (y u, y (nextReal y q)) ∈ Passes s

theorem lands_record {b : Stage} (hb : Continuous b.η) {s : Side} {q : ℝ≥0} (h : Lands s q b.η) :
    NewRecord b s (nextReal b.η q) ∧ ∃ u < nextReal b.η q, ∀ r ∈ Ioo u (nextReal b.η q), (b.η r).im ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hex : ∃ u ≥ q, (b.η u).im = 0 := by
    by_contra h4
    have h5 : {u | q ≤ u ∧ (b.η u).im = 0} = ∅ := eq_empty_of_forall_notMem fun u hu => h4 ⟨u, hu.1, hu.2⟩
    have h6 : nextReal b.η q = 0 := by unfold nextReal; rw [h5, NNReal.sInf_empty]
    rw [h6] at h1
    exact not_lt_bot h1
  refine ⟨⟨(nextReal_mem hb hex).2, h2, fun u hu h0 => ?_⟩, q, h1, fun r hr => nextReal_lt hr.1.le hr.2⟩
  rcases le_or_gt u q with h4 | h4
  · exact (h3 u ⟨bot_le, h4⟩).resolve_left fun h5 => h5 h0
  · exact absurd h0 (nextReal_lt h4.le hu)

theorem lands_end {b : Stage} (hb : Continuous b.η) (hl : b.life = ⊤) {s : Side} {m : ℝ} {q : ℝ≥0}
    (h : Lands s q b.η) : b.landingEnd (Word.one s 0 m) s m (nextReal b.η q) := by
  obtain ⟨h1, h2⟩ := lands_record hb h
  refine ⟨by rw [hl]; exact ENNReal.coe_lt_top, h1, fun h3 => ?_, one_cum_self (abs_nonneg _), h2⟩
  have h4 : (b.η (nextReal b.η q)).re = 0 := by
    have h5 := (N7_1H.mem_marks _ _).1 h3
    have h6 : (b.η (nextReal b.η q)).re = 0 ∨ 0 = (b.η (nextReal b.η q)).re := by
      cases s <;> simpa [Word.one, Side.select] using h5
    exact h6.elim id Eq.symm
  exact ray_ne h1.2.1 h4

theorem lands_index {b : Stage} {s : Side} {r : ℝ≥0} (hn : NewRecord b s r) {u : ℝ≥0} (hu : u < r)
    (hv : ∀ v ∈ Ioo u r, (b.η v).im ≠ 0) :
    ∃ q : ℚ, nextReal b.η (q : ℝ).toNNReal = r ∧ Lands s (q : ℝ).toNNReal b.η := by
  obtain ⟨q, -, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn u r).1 hu
  have h3 : nextReal b.η (q : ℝ).toNNReal = r :=
    nextReal_eq h2.le hn.1 fun v hv1 hv2 => hv v ⟨h1.trans_le hv1, hv2⟩
  refine ⟨q, h3, ?_⟩
  unfold Lands
  rw [h3]
  refine ⟨h2, hn.2.1, fun v hv1 => ?_⟩
  by_cases h4 : (b.η v).im = 0
  · exact Or.inr (hn.2.2 v (hv1.2.trans_lt h2) h4)
  · exact Or.inl h4

theorem null_lands {μ : Measure Ω} {Y : Ω → ℝ≥0 → ℂ} (hY : ∀ t, AEMeasurable (fun ω => Y ω t) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (Y ω)) (s : Side) (q : ℝ≥0) : NullMeasurableSet {ω | Lands s q (Y ω)} μ := by
  have hr := meas_nextReal hY hc q
  have he := eval_meas hY hc hr
  have hray : MeasurableSet {z : ℂ | z.re ∈ s.ray} := by
    have : MeasurableSet s.ray := by
      have h1 : s.ray = {x : ℝ | 0 < s.sign * x} := by
        ext x; cases s <;> simp [Side.ray]
      rw [h1]
      exact measurableSet_lt measurable_const (measurable_const.mul measurable_id)
    exact Complex.measurable_re this
  refine (hr.nullMeasurableSet_preimage measurableSet_Ioi).inter ((he.nullMeasurableSet_preimage hray).inter ?_)
  exact null_all (X := fun ω u => (Y ω u, Y ω (nextReal (Y ω) q))) (fun t => (hY t).prodMk he)
    (hc.mono fun ω h => h.prodMk continuous_const) (passes_open s) _ _

end

end IGBlueprint.Lib.N27_4Fin
