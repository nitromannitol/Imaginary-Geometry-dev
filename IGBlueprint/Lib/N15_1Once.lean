import IGBlueprint.Lib.N15_1Cover
import IGBlueprint.Lib.N15_1Frontier

/-!
# Node 15.1 (E): no return beyond an exit, and one visit at a contact

* `cutSet`, `pocket_disjoint`: the walls up to a contact `γR s = γL t`; a pocket before the cut misses
  every component of the complement of the cut that contains a wall point.
* `no_return_beyond`, `no_return_R`, `no_return_L`: after the exit time of a pocket the trace avoids
  those components, in particular the walls beyond the exit (IG.tex 7148-7155: "after a nonterminal
  exit the whole perimeter screens the disk").
* `EntryOnce`: the trace does not revisit the entry of a pocket during its traversal (IG.tex 7152,
  "the traversal never repeats its ends"); here a hypothesis.
* `contact_once`, `chord_once`: under `EntryOnce`, a common point of the walks has one visit.
* `exists_pocket`, `pocket_unique`, `own_times`, `chord_own`: the `own` clause.
* `walks_frontier`: in the setting of `FrontierCase K`, under `EntryOnce` almost surely, the walks
  and the counterflow satisfy `FrontierCore`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint InteractingSLE InteractingSLE.Theorem14

section NoReturn

variable {γR γL : ℝ≥0 → ℂ}

/-- The walls up to the parameters `s`, `t`. -/
def cutSet (γR γL : ℝ≥0 → ℂ) (s t : ℝ≥0) : Set ℂ := γR '' Icc 0 s ∪ γL '' Icc 0 t

theorem cutSet_closed (hfR : GB11.IsCompleteSimpleFlow γR) (hfL : GB11.IsCompleteSimpleFlow γL)
    (s t : ℝ≥0) : IsClosed (cutSet γR γL s t) :=
  ((isCompact_Icc.image hfR.1).union (isCompact_Icc.image hfL.1)).isClosed

theorem notMem_cutSet_R (hfR : GB11.IsCompleteSimpleFlow γR)
    (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))
    {s t a : ℝ≥0} (hst : γR s = γL t) (ha : s < a) : γR a ∉ cutSet γR γL s t := by
  rintro (⟨r, hr, he⟩ | ⟨q, hq, he⟩)
  · exact absurd (hfR.2.1 he ▸ hr.2) (not_le.2 ha)
  · exact absurd hq.2 (not_le.2 ((hco s a t q hst he.symm).1 ha))

theorem notMem_cutSet_L (hfL : GB11.IsCompleteSimpleFlow γL)
    (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))
    {s t b : ℝ≥0} (hst : γR s = γL t) (hb : t < b) : γL b ∉ cutSet γR γL s t := by
  rintro (⟨r, hr, he⟩ | ⟨q, hq, he⟩)
  · rcases hr.2.lt_or_eq with h | h
    · exact absurd ((hco r s b t he hst).1 h) (not_lt.2 hb.le)
    · rw [h, hst] at he; exact hb.ne (hfL.2.1 he)
  · exact absurd (hfL.2.1 he ▸ hq.2) (not_le.2 hb)

/-- A pocket before the cut misses every component of the complement of the cut through a wall point. -/
theorem pocket_disjoint (hfR : GB11.IsCompleteSimpleFlow γR) (hfL : GB11.IsCompleteSimpleFlow γL)
    (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))
    {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL)) {s' t' : ℝ≥0} {u' v' : ℝ≥0∞}
    (hs' : GW4Reg.IsPocketShape γR γL V s' t' u' v') {s t : ℝ≥0} (hst : γR s = γL t)
    (hle : u' ≤ s) {w : ℂ} (hw : w ∈ range γR ∪ range γL) (hwA : w ∉ cutSet γR γL s t) :
    Disjoint V (connectedComponentIn (cutSet γR γL s t)ᶜ w) := by
  have hVo := GW4Reg.isOpen_of_mem_betweenComponents
    (GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfR)
    (GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfL) hV
  have hu' : u' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hv' : v' ≠ ⊤ := fun h => hu' (hs'.top_iff.2 h)
  have hent := (hs'.entry hu').1
  have hle' : u'.toNNReal ≤ s := by
    have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
    simpa using this
  have hvle : v'.toNNReal ≤ t := (le_iff_of_contact hco hent hst).1 hle'
  have hfr : frontier V ⊆ cutSet γR γL s t := by
    intro x hx
    rcases hs'.frontier_subset hx with ⟨r, hr, rfl⟩ | ⟨q, hq, rfl⟩
    · refine Or.inl ⟨r, ⟨zero_le', ?_⟩, rfl⟩
      have : (r : ℝ≥0∞) ≤ s := hr.2.trans hle
      exact_mod_cast this
    · exact Or.inr ⟨q, ⟨zero_le', (GW4Reg.le_toNNReal_of_coe_le hv' hq.2).trans hvle⟩, rfl⟩
  rw [Set.disjoint_left]
  intro x hxV hxU
  have hUsub : connectedComponentIn (cutSet γR γL s t)ᶜ w ⊆ V ∪ (closure V)ᶜ := by
    intro y hy
    by_cases hyc : y ∈ closure V
    · left
      by_contra hyV
      have hyf : y ∈ frontier V := by rw [frontier, hVo.interior_eq]; exact ⟨hyc, hyV⟩
      exact (connectedComponentIn_subset _ _ hy) (hfr hyf)
    · exact Or.inr hyc
  have hUV := isPreconnected_connectedComponentIn.subset_left_of_subset_union hVo
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hUsub ⟨x, hxU, hxV⟩
  exact Set.disjoint_left.1 (GW4Fix.CLoc.disjoint_of_mem_betweenComponents hV) hw
    (hUV (mem_connectedComponentIn hwA))

variable {W' : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ}

/-- **No return beyond an exit**: after the exit time of a pocket the trace avoids every component
of the complement of the cut at the exit that contains a wall point. -/
theorem no_return_beyond (hW' : Continuous W') (hW'0 : W' 0 = 0) (hγ : IsGeneratingTrace W' ⊤ γ)
    (hno : GB10.NoSimpleArcInterval γ ⊤) (hB : GB11.IsGB11Barrier γR γL γ)
    (hshape : GW4Reg.WalkPocketShape γR γL) {V : Set ℂ}
    (hV : V ∈ betweenComponents (range γR) (range γL)) {s t : ℝ≥0} {u v : ℝ≥0∞}
    (hs : GW4Reg.IsPocketShape γR γL V s t u v) (hs0 : 0 < s)
    {w : ℂ} (hw : w ∈ range γR ∪ range γL) (hwA : w ∉ cutSet γR γL s t)
    {r : ℝ≥0} (hr : GB11.firstVisit γ (γR s) < r) (hr0 : γ r ≠ 0) :
    -(γ r)⁻¹ ∉ connectedComponentIn (cutSet γR γL s t)ᶜ w := by
  obtain ⟨hfR, hfL, hco, -, hBB, hrevR, hrevL⟩ := hB
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  have hRc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfR
  have hLc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfL
  have hUo : IsOpen (connectedComponentIn (cutSet γR γL s t)ᶜ w) :=
    (cutSet_closed hfR hfL s t).isOpen_compl.connectedComponentIn
  have hexit : ∀ V' ∈ betweenComponents (range γR) (range γL), ∀ (s' t' : ℝ≥0) (u' v' : ℝ≥0∞),
      GW4Reg.IsPocketShape γR γL V' s' t' u' v' → ∀ x : ℝ≥0, GB11.firstVisit γ (γR s') < x →
        -(γ x)⁻¹ ∉ V' := fun V' hV' s' t' u' v' hs' x hx hmem =>
    GW4Reg.notMem_relDom_of_exit_lt hW' hW'0 hγ hfR hfL hrevR hrevL
      (GW4Reg.isOpen_of_mem_betweenComponents hRc hLc hV')
      (GW4Fix.CLoc.subset_H_of_mem_betweenComponents hV') hs' hx hmem
  intro hin
  have hcont : ContinuousAt (fun x => -(γ x)⁻¹) r := (hγc.continuousAt.inv₀ hr0).neg
  have hev : ∀ᶠ x in 𝓝 r, γ x ≠ 0 ∧ -(γ x)⁻¹ ∈ connectedComponentIn (cutSet γR γL s t)ᶜ w :=
    (hγc.continuousAt.eventually_ne hr0).and (hcont.eventually (hUo.mem_nhds hin))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hrr : r < r + (δ / 2).toNNReal := lt_add_of_pos_right r (Real.toNNReal_pos.2 (half_pos hδ))
  have hnot := GW4Reg.not_forall_walls hγc hno hfR hfL hrr
  simp only [not_forall, not_or, exists_prop] at hnot
  obtain ⟨x, hx, hx0, hxw⟩ := hnot
  have hxU := (hball (y := x) (by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hx.1))]
    have h1 : (x : ℝ) ≤ r + δ / 2 := by
      have := NNReal.coe_le_coe.2 hx.2
      rwa [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ).le] at this
    linarith)).2
  have hrx : GB11.firstVisit γ (γR s) < x := hr.trans_le (ENNReal.coe_le_coe.2 hx.1)
  obtain ⟨V', hV', hxV'⟩ := (hBB x hx0).resolve_left hxw
  obtain ⟨s', t', u', v', hs'⟩ := hshape.1 V' hV'
  by_cases hVV : V' = V
  · subst hVV; exact hexit _ hV' s t u v hs x hrx hxV'
  rcases hshape.2.2 V' hV' V hV hVV s' t' u' v' s t u v hs' hs with h | h
  · have hss' : s < s' := by
      have := hs.lt.trans_le h
      exact_mod_cast this
    exact hexit _ hV' s' t' u' v' hs' x ((hrevR s s' hs0 hss').trans hrx) hxV'
  · exact Set.disjoint_left.1 (pocket_disjoint hfR hfL hco hV' hs' hs.contact h hw hwA) hxV' hxU

theorem no_return_R (hW' : Continuous W') (hW'0 : W' 0 = 0) (hγ : IsGeneratingTrace W' ⊤ γ)
    (hno : GB10.NoSimpleArcInterval γ ⊤) (hB : GB11.IsGB11Barrier γR γL γ)
    (hshape : GW4Reg.WalkPocketShape γR γL) {V : Set ℂ}
    (hV : V ∈ betweenComponents (range γR) (range γL)) {s t : ℝ≥0} {u v : ℝ≥0∞}
    (hs : GW4Reg.IsPocketShape γR γL V s t u v) (hs0 : 0 < s) {a : ℝ≥0} (ha : s < a)
    {r : ℝ≥0} (hr : GB11.firstVisit γ (γR s) < r) (hr0 : γ r ≠ 0) : -(γ r)⁻¹ ≠ γR a := by
  have hA := notMem_cutSet_R hB.1 hB.2.2.1 hs.contact ha
  intro h
  have hm := mem_connectedComponentIn (F := (cutSet γR γL s t)ᶜ) hA
  exact no_return_beyond hW' hW'0 hγ hno hB hshape hV hs hs0 (Or.inl ⟨a, rfl⟩) hA hr hr0 (h ▸ hm)

theorem no_return_L (hW' : Continuous W') (hW'0 : W' 0 = 0) (hγ : IsGeneratingTrace W' ⊤ γ)
    (hno : GB10.NoSimpleArcInterval γ ⊤) (hB : GB11.IsGB11Barrier γR γL γ)
    (hshape : GW4Reg.WalkPocketShape γR γL) {V : Set ℂ}
    (hV : V ∈ betweenComponents (range γR) (range γL)) {s t : ℝ≥0} {u v : ℝ≥0∞}
    (hs : GW4Reg.IsPocketShape γR γL V s t u v) (hs0 : 0 < s) {b : ℝ≥0} (hb : t < b)
    {r : ℝ≥0} (hr : GB11.firstVisit γ (γR s) < r) (hr0 : γ r ≠ 0) : -(γ r)⁻¹ ≠ γL b := by
  have hA := notMem_cutSet_L hB.2.1 hB.2.2.1 hs.contact hb
  intro h
  have hm := mem_connectedComponentIn (F := (cutSet γR γL s t)ᶜ) hA
  exact no_return_beyond hW' hW'0 hγ hno hB hshape hV hs hs0 (Or.inr ⟨b, rfl⟩) hA hr hr0 (h ▸ hm)


/-! ### One visit at a contact -/

/-- **The entry of a pocket is not revisited during its traversal** (IG.tex 7152). This is the
"opening argument" (the opening of an unforced chord is never revisited) applied in the relative
chart of the pocket; Leo's library has it only behind the GW4 traversal law. -/
def EntryOnce (γR γL γ : ℝ≥0 → ℂ) : Prop :=
  ∀ V ∈ betweenComponents (range γR) (range γL), ∀ (s t : ℝ≥0) (u v : ℝ≥0∞),
    GW4Reg.IsPocketShape γR γL V s t u v → ∀ r : ℝ≥0, GW4Reg.entryTime γ γR u < r →
      (r : ℝ≥0∞) < GB11.firstVisit γ (γR s) → γ r ≠ 0 → -(γ r)⁻¹ ≠ γR u.toNNReal

/-- **A common point has one visit** (trace form). -/
theorem contact_once (hW' : Continuous W') (hW'0 : W' 0 = 0) (hγ : IsGeneratingTrace W' ⊤ γ)
    (hno : GB10.NoSimpleArcInterval γ ⊤) (hB : GB11.IsGB11Barrier γR γL γ)
    (hshape : GW4Reg.WalkPocketShape γR γL) (hE : EntryOnce γR γL γ) {a b : ℝ≥0} (ha : 0 < a)
    (hab : γR a = γL b) {t₁ r : ℝ≥0} (ht₁ : (t₁ : ℝ≥0∞) = GB11.firstVisit γ (γR a))
    (hz₁ : -(γ t₁)⁻¹ = γR a) (hr0 : γ r ≠ 0) (hr : -(γ r)⁻¹ = γR a) : ¬ t₁ < r := by
  intro hlt
  have hB' := hB
  obtain ⟨hfR, hfL, hco, -, hBB, hrevR, hrevL⟩ := hB'
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  have hRc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfR
  have hLc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfL
  have hnot := GW4Reg.not_forall_walls hγc hno hfR hfL hlt
  simp only [not_forall, not_or, exists_prop] at hnot
  obtain ⟨x, hx, hx0, hxw⟩ := hnot
  obtain ⟨V, hV, hxV⟩ := (hBB x hx0).resolve_left hxw
  obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV
  have hτ : GW4Reg.entryTime γ γR u ≤ x := by
    by_contra h
    exact GW4Reg.notMem_closure_before_entry hγ hB hV hs x (not_le.1 h) hx0 (subset_closure hxV)
  have hσx : ¬ GB11.firstVisit γ (γR s) < x := fun h =>
    GW4Reg.notMem_relDom_of_exit_lt hW' hW'0 hγ hfR hfL hrevR hrevL
      (GW4Reg.isOpen_of_mem_betweenComponents hRc hLc hV)
      (GW4Fix.CLoc.subset_H_of_mem_betweenComponents hV) hs h hxV
  have hxr : x < r := lt_of_le_of_ne hx.2 fun h => hxw (Or.inl ⟨a, by rw [h, hr]⟩)
  have h1x : t₁ < x := lt_of_le_of_ne hx.1 fun h => hxw (Or.inl ⟨a, by rw [← h, hz₁]⟩)
  rcases le_or_gt a s with has | has
  · rcases has.lt_or_eq with has | rfl
    · exact hσx ((hrevR a s ha has).trans_le (by rw [← ht₁]; exact_mod_cast hx.1))
    · exact hσx (by rw [← ht₁]; exact_mod_cast h1x)
  have hrσ : (r : ℝ≥0∞) < GB11.firstVisit γ (γR s) := by
    rcases eq_zero_or_pos s with rfl | hs0
    · rw [hfR.2.2.1, GW4Reg.firstVisit_zero_eq_top]; exact ENNReal.coe_lt_top
    rcases lt_trichotomy (r : ℝ≥0∞) (GB11.firstVisit γ (γR s)) with h | h | h
    · exact h
    · exfalso
      obtain ⟨σ, hσ, -, hσz⟩ := GW4Reg.exists_eq_firstVisit hγc (hB.firstVisit_lt_top_R hs0)
      have hσr : σ = r := by exact_mod_cast hσ.trans h.symm
      rw [hσr] at hσz
      exact has.ne (hfR.2.1 (hσz.symm.trans hr))
    · exact absurd hr (no_return_R hW' hW'0 hγ hno hB hshape hV hs hs0 has h hr0)
  have hzcl := GW4Reg.mem_closure_of_traversal hW' hW'0 hγ hno hB hshape hV hs r
    (hτ.trans hxr.le) hrσ hr0
  rw [hr] at hzcl
  have hzfr : γR a ∈ frontier V := by
    rw [frontier, (GW4Reg.isOpen_of_mem_betweenComponents hRc hLc hV).interior_eq]
    exact ⟨hzcl, fun h => Set.disjoint_left.1 (GW4Fix.CLoc.disjoint_of_mem_betweenComponents hV)
      (Or.inl ⟨a, rfl⟩) h⟩
  have hau : (a : ℝ≥0∞) ≤ u := by
    rcases hs.frontier_subset hzfr with ⟨a', ha', he⟩ | ⟨b', hb', he⟩
    · rw [← hfR.2.1 he]; exact ha'.2
    · have hb'b : b' = b := hfL.2.1 (he.trans hab)
      subst hb'b
      rcases eq_or_ne u ⊤ with hu | hu
      · rw [hu]; exact le_top
      have hv : v ≠ ⊤ := fun h => hu (hs.top_iff.2 h)
      have hent := (hs.entry hu).1
      have := (le_iff_of_contact hco hab hent).2 (GW4Reg.le_toNNReal_of_coe_le hv hb'.2)
      exact (ENNReal.coe_le_coe.2 this).trans ENNReal.coe_toNNReal_le_self
  rcases PocketShapeDet.contact_eq_endpoint hfR hfL hco hV hs has.le hau hab with h | h
  · exact has.ne' h
  have hu : u ≠ ⊤ := by rw [← h]; exact ENNReal.coe_ne_top
  have hua : u.toNNReal = a := by rw [← h, ENNReal.toNNReal_coe]
  have he1 := (GW4Reg.entryTime_spec hγc hB hs hu).1
  rw [hua, ← ht₁] at he1
  have hτ1 : GW4Reg.entryTime γ γR u = t₁ := by exact_mod_cast he1
  exact hE V hV s t u v hs r (by rw [hτ1]; exact hlt) hrσ hr0 (by rw [hua]; exact hr)

end NoReturn

/-! ### The own gap of a point off the common set -/

section Own

variable {γR γL : ℝ≥0 → ℂ}

theorem pocket_eq_of_mem {V V' : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL))
    (hV' : V' ∈ betweenComponents (range γR) (range γL)) {z : ℂ} (hz : z ∈ V) (hz' : z ∈ V') :
    V = V' := by
  obtain ⟨z₁, -, -, -, rfl⟩ := hV
  obtain ⟨z₂, -, -, -, rfl⟩ := hV'
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

/-- A frontier point shared with a pocket before is a common point. -/
theorem common_of_frontier_before (hfR : GB11.IsCompleteSimpleFlow γR)
    (hfL : GB11.IsCompleteSimpleFlow γL)
    (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))
    {V V' : Set ℂ} {s t s' t' : ℝ≥0} {u v u' v' : ℝ≥0∞}
    (hs : GW4Reg.IsPocketShape γR γL V s t u v) (hs' : GW4Reg.IsPocketShape γR γL V' s' t' u' v')
    (hle : u' ≤ s) {p : ℂ} (hp : p ∈ frontier V) (hp' : p ∈ frontier V') :
    p ∈ range γR ∩ range γL := by
  have hu' : u' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hv' : v' ≠ ⊤ := fun h => hu' (hs'.top_iff.2 h)
  have hent := (hs'.entry hu').1
  have hle' : u'.toNNReal ≤ s := by
    have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
    simpa using this
  have hvle : v'.toNNReal ≤ t := (le_iff_of_contact hco hent hs.contact).1 hle'
  rcases hs.frontier_subset hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;>
    rcases hs'.frontier_subset hp' with ⟨a', ha', he⟩ | ⟨b', hb', he⟩
  · have haa : a' = a := hfR.2.1 he
    subst haa
    have h1 : a' ≤ s := (GW4Reg.le_toNNReal_of_coe_le hu' ha'.2).trans hle'
    have : a' = s := le_antisymm h1 ha.1
    rw [this, hs.contact]
    exact ⟨⟨s, hs.contact⟩, ⟨t, rfl⟩⟩
  · exact ⟨⟨a, rfl⟩, ⟨b', he⟩⟩
  · exact ⟨⟨a', he⟩, ⟨b, rfl⟩⟩
  · have hbb : b' = b := hfL.2.1 he
    subst hbb
    have h1 : b' ≤ t := (GW4Reg.le_toNNReal_of_coe_le hv' hb'.2).trans hvle
    have : b' = t := le_antisymm h1 hb.1
    rw [this, ← hs.contact]
    exact ⟨⟨s, rfl⟩, ⟨t, hs.contact.symm⟩⟩

/-- **The pocket of a point off the common set is unique.** -/
theorem pocket_unique (hfR : GB11.IsCompleteSimpleFlow γR) (hfL : GB11.IsCompleteSimpleFlow γL)
    (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))
    (hshape : GW4Reg.WalkPocketShape γR γL) {V V' : Set ℂ}
    (hV : V ∈ betweenComponents (range γR) (range γL))
    (hV' : V' ∈ betweenComponents (range γR) (range γL)) {p : ℂ}
    (hpc : p ∉ range γR ∩ range γL) (hp : p ∈ closure V) (hp' : p ∈ closure V') : V = V' := by
  have hRc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfR
  have hLc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfL
  have hVo := GW4Reg.isOpen_of_mem_betweenComponents hRc hLc hV
  have hV'o := GW4Reg.isOpen_of_mem_betweenComponents hRc hLc hV'
  by_cases hpV : p ∈ V
  · obtain ⟨z, hzV, hzV'⟩ := mem_closure_iff.1 hp' V hVo hpV
    exact pocket_eq_of_mem hV hV' hzV hzV'
  by_cases hpV' : p ∈ V'
  · obtain ⟨z, hzV', hzV⟩ := mem_closure_iff.1 hp V' hV'o hpV'
    exact pocket_eq_of_mem hV hV' hzV hzV'
  have hf : p ∈ frontier V := by rw [frontier, hVo.interior_eq]; exact ⟨hp, hpV⟩
  have hf' : p ∈ frontier V' := by rw [frontier, hV'o.interior_eq]; exact ⟨hp', hpV'⟩
  by_contra hne
  obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV
  obtain ⟨s', t', u', v', hs'⟩ := hshape.1 V' hV'
  rcases hshape.2.2 V hV V' hV' hne s t u v s' t' u' v' hs hs' with h | h
  · exact hpc (common_of_frontier_before hfR hfL hco hs hs' h hf hf')
  · exact hpc (common_of_frontier_before hfR hfL hco hs' hs h hf' hf)

variable {W' : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ}

/-- **Every visit of a point off the common set lies in the closed traversal of its pocket.** -/
theorem own_times (hW' : Continuous W') (hW'0 : W' 0 = 0) (hγ : IsGeneratingTrace W' ⊤ γ)
    (hno : GB10.NoSimpleArcInterval γ ⊤) (hB : GB11.IsGB11Barrier γR γL γ)
    (hshape : GW4Reg.WalkPocketShape γR γL) {V : Set ℂ}
    (hV : V ∈ betweenComponents (range γR) (range γL)) {s t : ℝ≥0} {u v : ℝ≥0∞}
    (hs : GW4Reg.IsPocketShape γR γL V s t u v) {p : ℂ} (hpc : p ∉ range γR ∩ range γL)
    (hp : p ∈ closure V) {r : ℝ≥0} (hr0 : γ r ≠ 0) (hr : -(γ r)⁻¹ = p) :
    GW4Reg.entryTime γ γR u ≤ r ∧ (r : ℝ≥0∞) ≤ GB11.firstVisit γ (γR s) := by
  have hB' := hB
  obtain ⟨hfR, hfL, hco, -, -, hrevR, hrevL⟩ := hB'
  have hRc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfR
  have hLc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfL
  have hVo := GW4Reg.isOpen_of_mem_betweenComponents hRc hLc hV
  refine ⟨?_, ?_⟩
  · by_contra h
    exact GW4Reg.notMem_closure_before_entry hγ hB hV hs r (not_le.1 h) hr0 (hr ▸ hp)
  · by_contra h
    have h := not_le.1 h
    have hs0 : 0 < s := by
      rcases eq_zero_or_pos s with rfl | h0
      · rw [hfR.2.2.1, GW4Reg.firstVisit_zero_eq_top] at h; exact absurd h (not_lt.2 le_top)
      · exact h0
    by_cases hpV : p ∈ V
    · exact GW4Reg.notMem_relDom_of_exit_lt hW' hW'0 hγ hfR hfL hrevR hrevL hVo
        (GW4Fix.CLoc.subset_H_of_mem_betweenComponents hV) hs h (show -(γ r)⁻¹ ∈ V from hr ▸ hpV)
    have hf : p ∈ frontier V := by rw [frontier, hVo.interior_eq]; exact ⟨hp, hpV⟩
    rcases hs.frontier_subset hf with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases ha.1.lt_or_eq with has | has
      · exact no_return_R hW' hW'0 hγ hno hB hshape hV hs hs0 has h hr0 hr
      · subst has
        exact hpc ⟨⟨s, rfl⟩, ⟨t, hs.contact.symm⟩⟩
    · rcases hb.1.lt_or_eq with hbt | hbt
      · exact no_return_L hW' hW'0 hγ hno hB hshape hV hs hs0 hbt h hr0 hr
      · subst hbt
        exact hpc ⟨⟨s, hs.contact⟩, ⟨t, rfl⟩⟩

/-- **A visited point off the common set lies in the closure of a pocket.** Otherwise the entry or
the exit contact of the pocket of a nearby open visit is visited arbitrarily close in time, so
contacts accumulate at the point, which is then common (the walls are closed). -/
theorem exists_pocket (hW' : Continuous W') (hW'0 : W' 0 = 0) (hγ : IsGeneratingTrace W' ⊤ γ)
    (hno : GB10.NoSimpleArcInterval γ ⊤) (hB : GB11.IsGB11Barrier γR γL γ)
    (hshape : GW4Reg.WalkPocketShape γR γL) {r₀ : ℝ≥0} (hr₀ : γ r₀ ≠ 0)
    (hpc : -(γ r₀)⁻¹ ∉ range γR ∩ range γL) :
    ∃ V ∈ betweenComponents (range γR) (range γL), -(γ r₀)⁻¹ ∈ closure V := by
  have hB' := hB
  obtain ⟨hfR, hfL, hco, -, hBB, hrevR, hrevL⟩ := hB'
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  have hRc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfR
  have hLc := GW4Reg.isClosed_range_of_isCompleteSimpleFlow hfL
  set p := -(γ r₀)⁻¹ with hpdef
  by_contra hnone
  push Not at hnone
  have hcl : p ∈ closure (range γR ∩ range γL) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont : ContinuousAt (fun x => -(γ x)⁻¹) r₀ := (hγc.continuousAt.inv₀ hr₀).neg
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
    have hrr : r₀ < r₀ + (δ / 2).toNNReal :=
      lt_add_of_pos_right r₀ (Real.toNNReal_pos.2 (half_pos hδ))
    have hclose : ∀ x : ℝ≥0, r₀ ≤ x → (x : ℝ) ≤ r₀ + δ / 2 → dist p (-(γ x)⁻¹) < ε := by
      intro x h1 h2
      rw [dist_comm]
      refine hball ?_
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h1))]
      linarith
    have hnot := GW4Reg.not_forall_walls hγc hno hfR hfL hrr
    simp only [not_forall, not_or, exists_prop] at hnot
    obtain ⟨x, hx, hx0, hxw⟩ := hnot
    have hx2 : (x : ℝ) ≤ r₀ + δ / 2 := by
      have := NNReal.coe_le_coe.2 hx.2
      rwa [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ).le] at this
    obtain ⟨V, hV, hxV⟩ := (hBB x hx0).resolve_left hxw
    obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV
    have hVo := GW4Reg.isOpen_of_mem_betweenComponents hRc hLc hV
    have hτx : GW4Reg.entryTime γ γR u ≤ x := by
      by_contra h
      exact GW4Reg.notMem_closure_before_entry hγ hB hV hs x (not_le.1 h) hx0 (subset_closure hxV)
    have hσx : (x : ℝ≥0∞) ≤ GB11.firstVisit γ (γR s) := by
      by_contra h
      exact GW4Reg.notMem_relDom_of_exit_lt hW' hW'0 hγ hfR hfL hrevR hrevL hVo
        (GW4Fix.CLoc.subset_H_of_mem_betweenComponents hV) hs (not_le.1 h) hxV
    by_cases hexit : GB11.firstVisit γ (γR s) ≤ ((r₀ : ℝ) + δ / 2).toNNReal
    · -- the exit contact is visited close to `r₀`
      have hs0 : 0 < s := by
        rcases eq_zero_or_pos s with rfl | h0
        · rw [hfR.2.2.1, GW4Reg.firstVisit_zero_eq_top] at hexit
          exact absurd hexit (not_le.2 ENNReal.coe_lt_top)
        · exact h0
      obtain ⟨σ, hσ, hσ0, hσz⟩ := GW4Reg.exists_eq_firstVisit hγc (hB.firstVisit_lt_top_R hs0)
      have h1 : r₀ ≤ σ := by
        have : (x : ℝ≥0∞) ≤ σ := hσ ▸ hσx
        exact hx.1.trans (by exact_mod_cast this)
      have h2 : (σ : ℝ) ≤ r₀ + δ / 2 := by
        have : (σ : ℝ≥0∞) ≤ ((r₀ : ℝ) + δ / 2).toNNReal := hσ ▸ hexit
        have := NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 this)
        rwa [Real.coe_toNNReal _ (by positivity)] at this
      refine ⟨γR s, ⟨⟨s, rfl⟩, ⟨t, hs.contact.symm⟩⟩, ?_⟩
      rw [← hσz]
      exact hclose σ h1 h2
    · push Not at hexit
      by_cases hτr : GW4Reg.entryTime γ γR u ≤ r₀
      · -- the traversal of `V` covers `r₀`
        have hσr : (r₀ : ℝ≥0∞) < GB11.firstVisit γ (γR s) := by
          refine lt_of_le_of_lt ?_ hexit
          have : r₀ ≤ ((r₀ : ℝ) + δ / 2).toNNReal := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
          exact_mod_cast this
        exact (hnone V hV (GW4Reg.mem_closure_of_traversal hW' hW'0 hγ hno hB hshape hV hs r₀
          hτr hσr hr₀)).elim
      · -- the entry contact is visited close to `r₀`
        push Not at hτr
        have hu : u ≠ ⊤ := by
          intro hu
          rw [GW4Reg.entryTime, if_pos hu] at hτr
          exact absurd hτr (not_lt.2 zero_le')
        obtain ⟨he1, he2, he3⟩ := GW4Reg.entryTime_spec hγc hB hs hu
        refine ⟨γR u.toNNReal, ⟨⟨_, rfl⟩, ⟨_, (hs.entry hu).1.symm⟩⟩, ?_⟩
        rw [← he3]
        exact hclose _ hτr.le ((NNReal.coe_le_coe.2 hτx).trans hx2)
  have hR : p ∈ range γR := closure_minimal inter_subset_left hRc hcl
  have hL : p ∈ range γL := closure_minimal inter_subset_right hLc hcl
  exact hpc ⟨hR, hL⟩

end Own

section Curve

variable {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {γL γR : ℝ≥0 → ℂ}

include hg hl in
/-- **The `once` clause of `FrontierCore`**, under `EntryOnce`. -/
theorem chord_once (hL : Supp9B.IsProperCurve γL) (hR : Supp9B.IsProperCurve γR)
    (hR0 : γR 0 = 0) (hWc : Continuous a.W) (hW0 : a.W 0 = 0)
    (hno : GB10.NoSimpleArcInterval a.η ⊤) (hB : GB11.IsGB11Barrier γR γL a.η)
    (hshape : GW4Reg.WalkPocketShape γR γL) (hE : EntryOnce γR γL a.η)
    (hnr : ∀ t : ℝ≥0, 0 < t → a.η t ≠ 0) (hbR : BackwardsOn (a.path.map exchange) (chordOf hR)) :
    ∀ x ∈ (chordOf hL).trace ∩ (chordOf hR).trace, (a.path.map exchange).visits x = 1 := by
  have hγ : IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  rintro x ⟨hxL, hxR⟩
  rcases chord_cases hR hxR with rfl | ⟨q, rfl⟩
  · exact cf_visits_pole hg hl hnr
  rcases eq_zero_or_pos q with rfl | hq
  · rw [hR0]; exact cf_visits_zero hg hl
  obtain ⟨b, hab⟩ : ∃ b, γR q = γL b := by
    rcases chord_cases hL hxL with h | ⟨b, h⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact ⟨b, OnePoint.coe_injective h⟩
  obtain ⟨t₁, ht₁, h0₁, hz₁⟩ := GW4Reg.exists_eq_firstVisit hγc (hB.firstVisit_lt_top_R hq)
  have hft := cf_ft_visit hg hl h0₁ hz₁ ht₁.symm
  have hspec := N17_2Step.firstTime_spec (hbR.1 hxR)
  have htimes : (a.path.map exchange).times (pt (γR q)) =
      {(a.path.map exchange).firstTime {pt (γR q)}} := by
    ext y
    simp only [Curve.times, Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hy, hrun⟩
      rcases cf_time hg hl hy with rfl | ⟨r, rfl⟩
      · rw [cf_run_one hg hl] at hrun
        have h0 : γR q = γR 0 := by rw [hR0]; exact (OnePoint.coe_injective hrun).symm
        exact absurd (hR.2.1 h0) hq.ne'
      rw [cf_run hg hl] at hrun
      have hr0 : a.η r ≠ 0 := by
        intro h
        rw [h, N6_3.exchange_zero] at hrun
        exact OnePoint.coe_ne_infty _ hrun.symm
      rw [N6_3.exchange_pt hr0] at hrun
      have hr := OnePoint.coe_injective hrun
      have hle : t₁ ≤ r := by
        have h := GB11.firstVisit_le (γ := a.η) hr0
        rw [hr, ← ht₁] at h
        exact_mod_cast h
      rcases hle.lt_or_eq with hlt | heq
      · exact (contact_once hWc hW0 hγ hno hB hshape hE hq hab ht₁ hz₁ hr0 hr hlt).elim
      · rw [hft, heq]
    · rintro rfl
      exact hspec
  rw [Curve.visits, htimes, encard_singleton]

include hg hl in
/-- **The `own` clause of `FrontierCore`**: a range point off the common set lies in the closure of
exactly one gap, and is visited only during its closed traversal. -/
theorem chord_own (hL : Supp9B.IsProperCurve γL) (hR : Supp9B.IsProperCurve γR)
    (hL0 : γL 0 = 0) (hR0 : γR 0 = 0) (hWc : Continuous a.W) (hW0 : a.W 0 = 0)
    (hno : GB10.NoSimpleArcInterval a.η ⊤) (hB : GB11.IsGB11Barrier γR γL a.η)
    (hshape : GW4Reg.WalkPocketShape γR γL) :
    ∀ x ∈ (a.path.map exchange).trace \ ((chordOf hL).trace ∩ (chordOf hR).trace),
      ∃! C ∈ {C : Chamber | C.gap (chordOf hL) (chordOf hR)},
        x ∈ closure C.U ∧ (a.path.map exchange).times x ⊆ C.interval (a.path.map exchange) := by
  have hγ : IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hco := hB.2.2.1
  rintro x ⟨⟨y₀, hy₀, rfl⟩, hxn⟩
  rcases cf_time hg hl hy₀ with rfl | ⟨r₀, rfl⟩
  · refine absurd ⟨?_, ?_⟩ hxn <;> rw [cf_run_one hg hl]
    · have := pt_mem_chord hL 0; rwa [hL0] at this
    · have := pt_mem_chord hR 0; rwa [hR0] at this
  rw [cf_run hg hl] at hxn ⊢
  have hr₀ : a.η r₀ ≠ 0 := by
    intro h
    rw [h, N6_3.exchange_zero] at hxn
    exact hxn ⟨pole_mem_chord hL, pole_mem_chord hR⟩
  rw [N6_3.exchange_pt hr₀] at hxn ⊢
  set p := -(a.η r₀)⁻¹ with hpdef
  have hpc : p ∉ range γR ∩ range γL := by
    rintro ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩
    refine hxn ⟨?_, ?_⟩
    · rw [← hq']; exact pt_mem_chord hL q'
    · rw [← hq]; exact pt_mem_chord hR q
  obtain ⟨V, hV, hpV⟩ := exists_pocket hWc hW0 hγ hno hB hshape hr₀ hpc
  obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV
  have hgap := chord_gap_of hL hR hL0 hR0 hco hV hs
  refine ⟨chamberOf γR V s u, ⟨hgap.1, ?_, ?_⟩, ?_⟩
  · exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨p, hpV, rfl⟩
  · rintro y ⟨hy, hyr⟩
    rcases cf_time hg hl hy with rfl | ⟨r, rfl⟩
    · rw [cf_run_one hg hl] at hyr
      exact absurd (OnePoint.coe_injective hyr).symm (neg_ne_zero.2 (inv_ne_zero hr₀))
    rw [cf_run hg hl] at hyr
    have hr0 : a.η r ≠ 0 := by
      intro h
      rw [h, N6_3.exchange_zero] at hyr
      exact OnePoint.coe_ne_infty _ hyr.symm
    rw [N6_3.exchange_pt hr0] at hyr
    obtain ⟨h1, h2⟩ := own_times hWc hW0 hγ hno hB hshape hV hs hpc hpV hr0
      (OnePoint.coe_injective hyr)
    refine ⟨?_, cf_le_exit hg hl hB hR0 h2⟩
    show (a.path.map exchange).firstTime {entryOf γR u} ≤ _
    rw [cf_ft_enter hg hl hB hs]
    exact Phi_tau_mono hg hl h1
  · rintro C' ⟨hC', hcl', -⟩
    obtain ⟨V', hV', s', t', u', v', hs', rfl⟩ := gap_form hL hR hL0 hR0 hco hshape C' hC'
    have hpV' : p ∈ closure V' := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image V']
      exact hcl'
    have hVV := pocket_unique hB.1 hB.2.1 hco hshape hV' hV hpc hpV' hpV
    subst hVV
    exact hgap.2 _ hC' rfl

end Curve

section Walks

/-- **The frontier core of the walks**, in the setting of `FrontierCase K`, given that the counterflow
almost surely does not revisit the entry of a pocket during its traversal (`EntryOnce`), in the setting of `FrontierCase K`. -/
theorem walks_frontier {K : ℝ} (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E)
    (hentry : ∀ᵐ ω ∂P, ∀ γR γL : ℝ≥0 → ℂ,
      range γR = boundaryWalkSet (dual K) b E .right ω →
      range γL = boundaryWalkSet (dual K) b E .left ω →
      GB11.IsCompleteSimpleFlow γR → GB11.IsCompleteSimpleFlow γL → EntryOnce γR γL (X ω).η) :
    ∀ᵐ ω ∂P, ∃ L R : Curve,
      L.finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
      R.finiteTrace = boundaryWalkSet (dual K) b E .right ω ∧
      FrontierCore L R ((X ω).path.map exchange) := by
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by filter_upwards [hlife] with ω h using h.1
  have hcf' := hcf
  obtain ⟨_, _, _, _, _, hfl⟩ := hcf'
  have h12 : InteractingSLE.Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : InteractingSLE.Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13
  have hPP := InteractingSLE.Wire.walkProperRegStatements_of_thm12_thm13 h12 h13 h12 h13
  have hNR := InteractingSLE.Theorem14.WalkPiece.rightWalkNegRealRegStatement_of_theorem13 hPP.1 h13
  filter_upwards [InteractingSLE.AuditFix.frontierBridge_holds (dual K) (dual_pos hK)
      (dual_lt_four hK) b.value b.changes hb P h hgff _ _ hcf hζ E
      (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    contactOrder_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    noContinuum_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    hNR (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    wallOrder_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    ae_noArc (dual_pos hK) (dual_lt_four hK) hcf hζ,
    InteractingSLE.Wire.counterflowNoReturnStatement_of_theorem13 h13 (dual K) (dual_pos hK)
      (dual_lt_four hK) b.value b.changes hb P h hgff _ _ hcf hζ,
    walks_in_range hK P b h X E hb hgff hcf hlife hE, hlife, hentry,
    InteractingSLE.Theorem14.SB.Lv.ae_continuousOn_of_isFlowLineDriver hfl]
    with ω hω hco hnc hneg hVO hGB hNRt hin hl hent hW
  obtain ⟨⟨⟨γR, hR1, hR2, hR3, hR4, hR0, hRr⟩, ⟨γL, hL1, hL2, hL3, hL4, hL0, hLr⟩⟩, -⟩ := hω
  have hγR : InteractingSLE.Supp9B.IsProperCurve γR := ⟨hR1, hR2, hR3, hR4⟩
  have hγL : InteractingSLE.Supp9B.IsProperCurve γL := ⟨hL1, hL2, hL3, hL4⟩
  have hfR := flowR hγR hR0
  have hfL := flowR hγL hL0
  have hco' := hco γR γL hRr hLr hfR hfL
  have hVO := hVO γR γL hRr hLr hfR hfL (X ω).η (hl.1 ▸ hl.2.1)
  have hWc : Continuous fun t => (X ω).W t := by
    have := hW.1
    rw [hl.1] at this
    simp only [ENNReal.coe_lt_top, setOf_true] at this
    exact continuousOn_univ.1 this
  have hc := finiteTrace_counterflow hl.2 hl.1 hWc hW.2
  have eR : boundaryWalkSet (dual K) b E .right ω = range γR := (walk_right _ _ _ _).trans hRr.symm
  have eL : boundaryWalkSet (dual K) b E .left ω = range γL := (walk_left _ _ _ _).trans hLr.symm
  obtain ⟨⟨hRK, hRside⟩, ⟨hLK, hLside⟩⟩ := hin
  rw [eR] at hRK hRside
  rw [eL] at hLK hLside
  have hnoSeg : ∀ a b : ℝ≥0, a < b → ¬ γR '' Icc a b ⊆ range γL := by
    intro a b' hab hsub
    have hS : γR '' Icc a b' ⊆ range γR ∩ range γL := fun z hz =>
      ⟨image_subset_range _ _ hz, hsub hz⟩
    rw [hRr, hLr] at hS
    have hsing := hnc _ hS (isPreconnected_Icc.image _ hR1.continuousOn)
    exact hab.ne (hR2 (hsing ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩ ⟨b', ⟨hab.le, le_rfl⟩, rfl⟩))
  have hdL : Disjoint (range γL) (InteractingSLE.rightSideOf (range γR)) := by
    rw [Set.disjoint_left]
    intro z hzL hzR
    exact (Set.eq_empty_iff_forall_notMem.1 hRside) z ⟨hLK hzL, hzR⟩
  have hdR : Disjoint (range γR) (InteractingSLE.leftSideOf (range γL)) := by
    rw [Set.disjoint_left]
    intro z hzR hzL
    exact (Set.eq_empty_iff_forall_notMem.1 hLside) z ⟨hRK hzR, hzL⟩
  have hneg' : ∀ x : ℝ, x < 0 → (x : ℂ) ∈ range γR → (x : ℂ) ∈ range γL :=
    InteractingSLE.Theorem14.GW3SidedProof.neg_real_mem_of_frontier hγR
      (InteractingSLE.Theorem14.GW3SidedProof.isClosed_range_of_isProperCurve hγL hL0) hRK hLside
      (by rw [hRr]; exact hneg)
  have hshape : InteractingSLE.Theorem14.GW4Reg.WalkPocketShape γR γL :=
    InteractingSLE.Theorem14.PocketMirror.pocketShapeDetStatement γR γL hfR hfL hco' hnoSeg hdL hdR
      fun C hC => Or.inr (InteractingSLE.Theorem14.GW3SidedProof.hasOrientedUniformizer_of_touching
        hγR hR0 hγL hL0 hdR hneg' hC)
  have eL' : (chordOf hγL).finiteTrace = boundaryWalkSet (dual K) b E .left ω := by
    rw [chordOf_finiteTrace, eL]
  have eR' : (chordOf hγR).finiteTrace = boundaryWalkSet (dual K) b E .right ω := by
    rw [chordOf_finiteTrace, eR]
  have hγ : InteractingSLE.IsGeneratingTrace (fun t => (X ω).W t) ⊤ (X ω).η := hl.1 ▸ hl.2.1
  have hno := hGB (X ω).η hγ
  have hnr := hNRt (X ω).η hγ
  have hB : InteractingSLE.Theorem14.GB11.IsGB11Barrier γR γL (X ω).η :=
    ⟨hfR, hfL, hco', hnoSeg, fun t ht =>
      InteractingSLE.Theorem14.GW4BarrierSelf.mem_barrierRegion_of_frontier hWc hW.2 hγ
        (InteractingSLE.Theorem14.GW3SidedProof.isClosed_range_of_isProperCurve hγR hR0)
        (InteractingSLE.Theorem14.GW3SidedProof.isClosed_range_of_isProperCurve hγL hL0)
        hRside hLside t ht, hVO.1, hVO.2⟩
  have hbL := chord_backwards hl.2 hl.1 hγL hL0 (by rw [hc]; exact hLK) (hVO.2)
  have hbR := chord_backwards hl.2 hl.1 hγR hR0 (by rw [hc]; exact hRK) (hVO.1)
  have hEO := hent γR γL eR.symm eL.symm hfR hfL
  refine ⟨chordOf hγL, chordOf hγR, eL', eR',
    { simpleL := chordOf_simple hγL
      simpleR := chordOf_simple hγR
      chordL := chordOf_halfChord hγL hL0
      chordR := chordOf_halfChord hγR hR0
      same := chord_same hγL hγR hco'
      noArc := chord_noArc hγL hγR (by rw [hRr, hLr]; exact hnc)
      gaps := chord_gaps hγL hγR hL0 hR0 hco' hshape
      covered := chord_covered hl.2 hl.1 hγL hγR hL0 hR0 hco' hshape hB hWc hW.2 hno hnr hbL hbR
      linear := chord_linear hγL hγR hL0 hR0 hco' hshape
      dense := chord_dense hl.2 hl.1 hγL hγR hL0 hR0 hco' hshape hB hWc hW.2 hno hbL
      backL := hbL
      backR := hbR
      once := chord_once hl.2 hl.1 hγL hγR hR0 hWc hW.2 hno hB hshape hEO hnr hbR
      own := chord_own hl.2 hl.1 hγL hγR hL0 hR0 hWc hW.2 hno hB hshape }⟩

end Walks

end IGBlueprint.Lib.N15_1
