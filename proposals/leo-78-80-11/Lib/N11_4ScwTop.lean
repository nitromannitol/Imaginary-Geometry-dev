import IGBlueprint.Lib.N11_4ScwPar
import IGBlueprint.Lib.N11_4ScwLft
import IGBlueprint.Lib.N11_4SqhTxt
import IGBlueprint.Lib.N11_3FinMix
import IGBlueprint.Lib.S2_N11_4FrameRoot

/-! # Node 11.4, the middle of a walk, `CapWish`: the assembly

`capWishN_of`: `CapWishN` from the six steps on one gate (`N11_4ScwDef`) and the four parts which know the walk (`N11_4ScwPar`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_3Fin (sameReading_symm sameReading_trans)
open IGBlueprint.Lib.N11_4Rgd (ChordFam)
open IGBlueprint.Lib.N11_4F (comparison_validW_mono bounded_mono)
open Strand (Based)

variable {A : Scheme}

section one
variable {far : Bool} {δ : ℝ} {g : ℂ → Sph} {E : Comparison 1}

theorem Shut.center (h : Shut far δ g E) : g rCenter ∈ E.alt.d.region := by
  rw [h.region]
  exact Or.inr (mem_image_of_mem _ rCenter_rect)

theorem Shut.other (h : Shut far δ g E) {g' : ℂ → Sph} (a : Apart E.before.d g g') : g' rCenter ∈ E.alt.d.region := by
  rw [h.region]
  exact Or.inl a.snd

theorem Shut.lift {N : ℕ} {B : ℝ} (h : Shut far δ g E) (hv : Comparison.validW E N B δ) (t : Bool) : LiftOf (E.A t).d g ((E.A t).gate 0) :=
  ⟨((hv.2.2.2.1 t).2.2.1 0).1, ((hv.2.2.2.1 t).2.2.1 0).2.2.1, h.place t⟩

/-- A gate which is cut has a lift. -/
theorem exists_lift (hS : ShutStep) {far : Bool} {N : ℕ} {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) {d : ChordData} (hd : d.good) (hb : d.bounded N B) {g : ℂ → Sph}
    (hc : Cuts far δ d g) : ∃ G, LiftOf d g G := by
  obtain ⟨N', B', -, -, s⟩ := hS N B δ hB hδ
  obtain ⟨E, rfl, v, h, -⟩ := s far d g hd hb hc
  exact ⟨_, h.lift v false⟩

end one

/-! ### The chain at one state -/

/-- `E` is the chain of the shut gates `g` at the state `z`. -/
structure Row3 (N : ℕ) (B δ : ℝ) (z : Pt) (g : Fin 3 → ℂ → Sph) (E : Fin 3 → Comparison 1) : Prop where
  valid : ∀ j, Act j z → Comparison.validW (E j) N B δ
  dom : (if z.μ = .fresh then E 0 else E 1).before.d = z.d
  next₀ : z.μ = .fresh → (E 0).alt.d = (E 1).before.d
  next₁ : (E 1).alt.d = (E 2).before.d
  shut : ∀ j, Act j z → Shut (farOf j) δ (g j) (E j)

/-- The gates are cut in the domain of the state. -/
structure Cut3 (δ : ℝ) (z : Pt) (g : Fin 3 → ℂ → Sph) : Prop where
  cuts : ∀ j, Act j z → Cuts (farOf j) δ z.d (g j)
  apart : ∀ j j', Act j z → Act j' z → j ≠ j' → Apart z.d (g j) (g j')

theorem act_one (z : Pt) : Act 1 z := fun h => absurd h (by decide)
theorem act_two (z : Pt) : Act 2 z := fun h => absurd h (by decide)

theorem exists_row (hS : ShutStep) (hN : NextStep) (N₀ : ℕ) {B₀ δ : ℝ} (hB : 0 < B₀) (hδ : 0 < δ) : ∃ (N : ℕ) (B : ℝ), 0 < B ∧
    ∀ (z : Pt) (g : Fin 3 → ℂ → Sph), z.d.good → z.d.bounded N₀ B₀ → Cut3 δ z g →
      ∃ E, Row3 N B δ z g E ∧ ∀ j, Act j z → Canon (farOf j) (g j) (E j) := by
  obtain ⟨N₁, B₁, n₁, b₁, s₁⟩ := hS N₀ B₀ δ hB hδ
  have hB₁ : 0 < B₁ := hB.trans_le b₁
  obtain ⟨N₂, B₂, n₂, b₂, s₂⟩ := hS N₁ B₁ δ hB₁ hδ
  have hB₂ : 0 < B₂ := hB₁.trans_le b₂
  obtain ⟨N₃, B₃, n₃, b₃, s₃⟩ := hS N₂ B₂ δ hB₂ hδ
  refine ⟨N₃, B₃, hB₂.trans_le b₃, fun z g hg hb c => ?_⟩
  have c1 := c.cuts 1 (act_one z)
  have c2 := c.cuts 2 (act_two z)
  have a12 := c.apart 1 2 (act_one z) (act_two z) (by decide)
  -- the gates `1` and `2` from a chord in which they are cut
  have two : ∀ d : ChordData, d.good → d.bounded N₁ B₁ → Cuts (farOf 1) δ d (g 1) → Cuts (farOf 2) δ d (g 2) → Apart d (g 1) (g 2) →
      ∃ F₁ F₂ : Comparison 1, F₁.before.d = d ∧ F₁.alt.d = F₂.before.d ∧ Comparison.validW F₁ N₃ B₃ δ ∧ Comparison.validW F₂ N₃ B₃ δ ∧
        Shut (farOf 1) δ (g 1) F₁ ∧ Shut (farOf 2) δ (g 2) F₂ ∧ Canon (farOf 1) (g 1) F₁ ∧ Canon (farOf 2) (g 2) F₂ := by
    intro d hd hbd k1 k2 k3
    obtain ⟨F₁, e₁, v₁, h₁, o₁⟩ := s₂ _ d (g 1) hd hbd k1
    subst e₁
    have q := (hN N₂ B₂ δ (g 1) F₁ hδ v₁ h₁ _ (g 2) k2 k3).1
    have vt := v₁.2.2.2.1 true
    obtain ⟨F₂, e₂, v₂, h₂, o₂⟩ := s₃ _ F₁.alt.d (g 2) vt.1 vt.2.1 q
    exact ⟨F₁, F₂, rfl, e₂.symm, comparison_validW_mono v₁ n₃ b₃, v₂, h₁, h₂, o₁, o₂⟩
  by_cases hf : z.μ = .fresh
  · have a0 : Act 0 z := fun _ => hf
    obtain ⟨F₀, e₀, v₀, h₀, o₀⟩ := s₁ _ z.d (g 0) hg hb (c.cuts 0 a0)
    have q1 := hN N₁ B₁ δ (g 0) F₀ hδ v₀ h₀ _ (g 1) (e₀ ▸ c1) (e₀ ▸ c.apart 0 1 a0 (act_one z) (by decide))
    have q2 := hN N₁ B₁ δ (g 0) F₀ hδ v₀ h₀ _ (g 2) (e₀ ▸ c2) (e₀ ▸ c.apart 0 2 a0 (act_two z) (by decide))
    have q3 := q1.2.2 _ (g 2) (e₀ ▸ c2) (e₀ ▸ c.apart 0 2 a0 (act_two z) (by decide)) (e₀ ▸ a12)
    have vt := v₀.2.2.2.1 true
    obtain ⟨F₁, F₂, k1, k2, k3, k4, k5, k6, k7, k8⟩ := two F₀.alt.d vt.1 vt.2.1 q1.1 q2.1 q3
    refine ⟨![F₀, F₁, F₂], ⟨fun j hj => ?_, ?_, fun _ => k1.symm, k2, fun j hj => ?_⟩, fun j hj => ?_⟩
    · fin_cases j
      · exact comparison_validW_mono v₀ (n₂.trans n₃) (b₂.trans b₃)
      · exact k3
      · exact k4
    · rw [ite_eq_left hf]
      exact e₀
    · fin_cases j
      · exact h₀
      · exact k5
      · exact k6
    · fin_cases j
      · exact o₀
      · exact k7
      · exact k8
  · obtain ⟨F₁, F₂, k1, k2, k3, k4, k5, k6, k7, k8⟩ := two z.d hg (bounded_mono hb n₁ b₁) c1 c2 a12
    refine ⟨![F₁, F₁, F₂], ⟨fun j hj => ?_, ?_, fun h => absurd h hf, k2, fun j hj => ?_⟩, fun j hj => ?_⟩
    · fin_cases j
      · exact absurd (hj rfl) hf
      · exact k3
      · exact k4
    · rw [ite_eq_right hf]
      exact k1
    · fin_cases j
      · exact absurd (hj rfl) hf
      · exact k5
      · exact k6
    · fin_cases j
      · exact absurd (hj rfl) hf
      · exact k7
      · exact k8

namespace Row3
variable {N : ℕ} {B δ : ℝ} {z z' : Pt} {g g' : Fin 3 → ℂ → Sph} {E E' : Fin 3 → Comparison 1}

theorem dom_fresh (h : Row3 N B δ z g E) (hf : z.μ = .fresh) : (E 0).before.d = z.d := by
  have := h.dom
  rwa [ite_eq_left hf] at this

theorem dom_else (h : Row3 N B δ z g E) (hf : z.μ ≠ .fresh) : (E 1).before.d = z.d := by
  have := h.dom
  rwa [ite_eq_right hf] at this

/-- In the domain of the gate `1` the gates `1`, `2` are cut, and lie before each other. -/
theorem mid (h : Row3 N B δ z g E) (hδ : 0 < δ) (hN : NextStep) (c : Cut3 δ z g) :
    Cuts (farOf 2) δ (E 1).before.d (g 2) ∧ Apart (E 1).before.d (g 1) (g 2) := by
  have c1 := c.cuts 1 (act_one z)
  have c2 := c.cuts 2 (act_two z)
  have a12 := c.apart 1 2 (act_one z) (act_two z) (by decide)
  by_cases hf : z.μ = .fresh
  · have a0 : Act 0 z := fun _ => hf
    have e := h.dom_fresh hf
    have e2 : Cuts (farOf 2) δ (E 0).before.d (g 2) := e.symm ▸ c2
    have e02 : Apart (E 0).before.d (g 0) (g 2) := e.symm ▸ c.apart 0 2 a0 (act_two z) (by decide)
    have q1 := hN N B δ (g 0) (E 0) hδ (h.valid 0 a0) (h.shut 0 a0) _ (g 1) (e.symm ▸ c1) (e.symm ▸ c.apart 0 1 a0 (act_one z) (by decide))
    have q2 := hN N B δ (g 0) (E 0) hδ (h.valid 0 a0) (h.shut 0 a0) _ (g 2) e2 e02
    rw [← h.next₀ hf]
    exact ⟨q2.1, q1.2.2 _ (g 2) e2 e02 (e.symm ▸ a12)⟩
  · rw [h.dom_else hf]
    exact ⟨c2, a12⟩

/-- The gate `j` read in the domain of the state and in the domain before it is shut. -/
theorem reads (h : Row3 N B δ z g E) (hB : 0 < B) (hδ : 0 < δ) (hS : ShutStep) (hN : NextStep) (hd : z.d.good) (c : Cut3 δ z g) {j : Fin 3} (hj : Act j z)
    {G : Gate} (hG : LiftOf z.d (g j) G) : ∀ q ∈ withRails \ rect, z.d.sameReading (E j).before.d (G q) ((E j).before.gate 0 q) := by
  have L : LiftOf (E j).before.d (g j) ((E j).before.gate 0) := (h.shut j hj).lift (h.valid j hj) false
  -- from the domain of the state to that of the gate `1`
  have one : ∀ j, j ≠ 0 → Act j z → ∀ G G', LiftOf z.d (g j) G → LiftOf (E 1).before.d (g j) G' →
      ∀ q ∈ withRails \ rect, z.d.sameReading (E 1).before.d (G q) (G' q) := by
    intro j j0 hj G G' hG hG' q hq
    by_cases hf : z.μ = .fresh
    · have a0 : Act 0 z := fun _ => hf
      have e := h.dom_fresh hf
      rw [← e] at hG ⊢
      rw [← h.next₀ hf] at hG' ⊢
      exact (hN N B δ (g 0) (E 0) hδ (h.valid 0 a0) (h.shut 0 a0) _ (g j) (e.symm ▸ c.cuts j hj)
        (e.symm ▸ c.apart 0 j a0 hj j0.symm)).2.1 G G' hG hG' q hq
    · have e := h.dom_else hf
      rw [e] at hG' ⊢
      exact hG.read hd (c.cuts j hj) hG' q hq
  fin_cases j
  · have e := h.dom_fresh (hj rfl)
    intro q hq
    have L' : LiftOf z.d (g 0) ((E 0).before.gate 0) := e ▸ L
    show z.d.sameReading (E 0).before.d (G q) ((E 0).before.gate 0 q)
    rw [e]
    exact hG.read hd (c.cuts 0 hj) L' q hq
  · exact one 1 (by decide) hj G _ hG L
  · intro q hq
    obtain ⟨k1, k2⟩ := h.mid hδ hN c
    have v1 := (h.valid 1 (act_one z)).2.2.2.1 false
    obtain ⟨G₁, hG₁⟩ := exists_lift hS hB hδ v1.1 v1.2.1 k1
    have a := one 2 (by decide) hj G G₁ hG hG₁ q hq
    have L' : LiftOf (E 1).alt.d (g 2) ((E 2).before.gate 0) := h.next₁.symm ▸ L
    have b := (hN N B δ (g 1) (E 1) hδ (h.valid 1 (act_one z)) (h.shut 1 (act_one z)) _ (g 2) k1 k2).2.1 G₁ _ hG₁ L' q hq
    show z.d.sameReading (E 2).before.d (G q) ((E 2).before.gate 0 q)
    rw [← h.next₁]
    exact sameReading_trans a b

/-- In the domains after a shut gate no mark is idle. -/
theorem firm_alt (h : Row3 N B δ z g E) (cn : ∀ j, Act j z → Tight (E j).alt.d.w) {j : Fin 3} (hj : Act j z) (σ : Curve) : N11_4Sdm.Firm (E j).alt.d σ :=
  N11_4Sqh.firm_of_tight ((h.valid j hj).2.2.2.1 true).1.1.1 (cn j hj) σ

theorem firm_bef (h : Row3 N B δ z g E) (cn : ∀ j, Act j z → Tight (E j).alt.d.w) {σ : Curve} (f : N11_4Sdm.Firm z.d σ) {j : Fin 3} (hj : Act j z) :
    N11_4Sdm.Firm (E j).before.d σ := by
  fin_cases j
  · exact (h.dom_fresh (hj rfl)).symm ▸ f
  · by_cases hf : z.μ = .fresh
    · exact h.next₀ hf ▸ h.firm_alt cn (j := 0) (fun _ => hf) σ
    · exact (h.dom_else hf).symm ▸ f
  · exact h.next₁ ▸ h.firm_alt cn (act_one z) σ

/-- **Seen twins in the domains of the chain.** -/
theorem twins (h : Row3 N B δ z g E) (h' : Row3 N B δ z' g E') (hδ : 0 < δ) (hN : NextStep) (hR : RunStep) (hL : N11_4Sqh.LocStepF) (hA : N11_4Sqh.SealStepF) {k : ℝ}
    (hk : ordinary k) (hd : z.d.good) (hd' : z'.d.good) (c : Cut3 δ z g) (c' : Cut3 δ z' g)
    (sr : ∀ j, Act j z → Act j z' → SameRails (E j) (E' j))
    (cn : ∀ j, Act j z → Tight (E j).alt.d.w) (cn' : ∀ j, Act j z' → Tight (E' j).alt.d.w)
    (sl : z.μ = .fresh → z'.μ ≠ .fresh → Disjoint z'.d.region (g 0 '' long)) (sl' : z'.μ = .fresh → z.μ ≠ .fresh → Disjoint z.d.region (g 0 '' long))
    {σ σ' : Curve} (r1 : Run z.d σ) (r2 : Run z'.d σ') (f1 : N11_4Sdm.Firm z.d σ) (f2 : N11_4Sdm.Firm z'.d σ') (o1 : ∀ j, Act j z → Disjoint σ.trace (g j '' long)) (o2 : ∀ j, Act j z' → Disjoint σ'.trace (g j '' long))
    {j : Fin 3} (hj : Act j z) (hj' : Act j z') {r : ℝ} (hr : 0 < r) (hw : ∀ i, Act i z → N11_4Sqc.Whole (g i) (g j rCenter) r) (tw : Twn k (g j rCenter) r z.d σ z'.d σ') :
    ∀ t, Twn k (g j rCenter) r ((E j).A t).d σ ((E' j).A t).d σ' := by
  have a1 := act_one z
  have a1' := act_one z'
  have a2 := act_two z
  have a2' := act_two z'
  -- the domain of the gate `1`
  have lv1 : ∀ i, i ≠ 0 → (∀ l, Act l z → N11_4Sqc.Whole (g l) (g i rCenter) r) → Twn k (g i rCenter) r z.d σ z'.d σ' →
      Run (E 1).before.d σ ∧ Run (E' 1).before.d σ' ∧ Twn k (g i rCenter) r (E 1).before.d σ (E' 1).before.d σ' := by
    intro i hi hw tw
    have ai : ∀ z, Act i z := fun z e => absurd e hi
    by_cases hf : z.μ = .fresh
    · have a0 : Act 0 z := fun _ => hf
      have e := h.dom_fresh hf
      have v := h.valid 0 a0
      have s := h.shut 0 a0
      have m : g i rCenter ∈ (E 0).alt.d.region := s.other (e.symm ▸ c.apart 0 i a0 (ai z) hi.symm)
      have q1 : Run (E 0).alt.d σ := hR k N B δ _ _ _ hk hδ v s σ (e.symm ▸ r1) (o1 0 a0)
      rw [← h.next₀ hf]
      by_cases hf' : z'.μ = .fresh
      · have a0' : Act 0 z' := fun _ => hf'
        have e' := h'.dom_fresh hf'
        have v' := h'.valid 0 a0'
        have s' := h'.shut 0 a0'
        have m' : g i rCenter ∈ (E' 0).alt.d.region := s'.other (e'.symm ▸ c'.apart 0 i a0' (ai z') hi.symm)
        have q2 : Run (E' 0).alt.d σ' := hR k N B δ _ _ _ hk hδ v' s' σ' (e'.symm ▸ r2) (o2 0 a0')
        rw [← h'.next₀ hf']
        exact ⟨q1, q2, hL k N B δ _ _ _ _ hk hδ v v' s s' (sr 0 a0 a0') σ σ' (e.symm ▸ r1) (e'.symm ▸ r2) (o1 0 a0) (o2 0 a0')
            (h.firm_bef cn f1 a0) (h'.firm_bef cn' f2 a0') _ m m' r hr (hw 0 a0)
          (by rw [e, e']; exact tw)⟩
      · have e' := h'.dom_else hf'
        rw [e']
        exact ⟨q1, r2, (hA k N B δ _ _ _ z'.d hk hδ v hd' s (sl hf hf') σ σ' (e.symm ▸ r1) r2 (o1 0 a0) (h.firm_bef cn f1 a0) _ m r hr).1 (by rw [e]; exact tw)⟩
    · have e := h.dom_else hf
      rw [e]
      by_cases hf' : z'.μ = .fresh
      · have a0' : Act 0 z' := fun _ => hf'
        have e' := h'.dom_fresh hf'
        have v' := h'.valid 0 a0'
        have s' := h'.shut 0 a0'
        have m' : g i rCenter ∈ (E' 0).alt.d.region := s'.other (e'.symm ▸ c'.apart 0 i a0' (ai z') hi.symm)
        have q2 : Run (E' 0).alt.d σ' := hR k N B δ _ _ _ hk hδ v' s' σ' (e'.symm ▸ r2) (o2 0 a0')
        rw [← h'.next₀ hf']
        exact ⟨r1, q2, (hA k N B δ _ _ _ z.d hk hδ v' hd s' (sl' hf' hf) σ' σ (e'.symm ▸ r2) r1 (o2 0 a0') (h'.firm_bef cn' f2 a0') _ m' r hr).2 (by rw [e']; exact tw)⟩
      · rw [h'.dom_else hf']
        exact ⟨r1, r2, tw⟩
  -- one more gate
  have up : ∀ i, Act i z → Act i z' → Run (E i).before.d σ → Run (E' i).before.d σ' → ∀ c, c ∈ (E i).alt.d.region → c ∈ (E' i).alt.d.region →
      N11_4Sqc.Whole (g i) c r → Twn k c r (E i).before.d σ (E' i).before.d σ' → Twn k c r (E i).alt.d σ (E' i).alt.d σ' := fun i hi hi' q q' c hc hc' w tw =>
    hL k N B δ _ _ _ _ hk hδ (h.valid i hi) (h'.valid i hi') (h.shut i hi) (h'.shut i hi') (sr i hi hi') σ σ' q q' (o1 i hi) (o2 i hi') (h.firm_bef cn f1 hi) (h'.firm_bef cn' f2 hi') c hc hc' r hr w tw
  have two : ∀ i, Act i z → Act i z' → Run (E i).before.d σ → Run (E' i).before.d σ' → N11_4Sqc.Whole (g i) (g i rCenter) r →
      Twn k (g i rCenter) r (E i).before.d σ (E' i).before.d σ' → ∀ t, Twn k (g i rCenter) r ((E i).A t).d σ ((E' i).A t).d σ' := fun i hi hi' q q' w tw t => by
    cases t
    · exact tw
    · exact up i hi hi' q q' _ (h.shut i hi).center (h'.shut i hi').center w tw
  fin_cases j
  · have e := h.dom_fresh (hj rfl)
    have e' := h'.dom_fresh (hj' rfl)
    exact two 0 hj hj' (e.symm ▸ r1) (e'.symm ▸ r2) (hw 0 hj) (by rw [e, e']; exact tw)
  · obtain ⟨p1, p2, p3⟩ := lv1 1 (by decide) hw tw
    exact two 1 a1 a1' p1 p2 (hw 1 a1) p3
  · obtain ⟨p1, p2, p3⟩ := lv1 2 (by decide) hw tw
    obtain ⟨-, k2⟩ := h.mid hδ hN c
    obtain ⟨-, k2'⟩ := h'.mid hδ hN c'
    have p := up 1 a1 a1' p1 p2 _ ((h.shut 1 a1).other k2) ((h'.shut 1 a1').other k2') (hw 1 a1) p3
    have q1 := hR k N B δ _ _ _ hk hδ (h.valid 1 a1) (h.shut 1 a1) σ p1 (o1 1 a1)
    have q2 := hR k N B δ _ _ _ hk hδ (h'.valid 1 a1') (h'.shut 1 a1') σ' p2 (o2 1 a1')
    rw [h.next₁] at p q1
    rw [h'.next₁] at p q2
    exact two 2 a2 a2' q1 q2 (hw 2 a2) p

end Row3

end IGBlueprint.Lib.N11_4Scw
