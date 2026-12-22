import IGBlueprint.Lib.N27_1CommonGraph

/-! Node 27.1 (board draft, igc-c2): **the cap chain with the force point allowed at the tip.**

The only place where the cover needed the force angle `X(s)` in the open interval `(0, 2π)` was
the decoder: at `X(s) ∈ {0, 2π}` the single mark of the template word sits at the tip (location
`0`), inside the outer flat, so the bare 4.6 graph does not decode it. Validity, unforcedness and
readiness of the template opening hold on the closed interval `[0, 2π]` (`words_of_memC`; a mark
at `0` with weight `ρ > −2` is ordered and below the threshold).

At such a stop the word is the fixed one-mark word `(0, ρ)` on the right (`X = 2π`) or on the
left (`X = 0`) (`word_deg_right`, `word_deg_left`), and its own 4.6 opening graph decodes it
(`ae_decode_word`). So the step decoder is the force-angle selector
`OpeningWord.selGraph G₀ G₁ G₂ (angle x)` of three fixed graphs of the nest (`ae_cap_chain_deg`),
with word sets `wordSetD = wordSetC ∩ (farSet ∪ degSet)`.

The three graphs can be taken common with the chordal side: `G₀` with the interior restart clause
`RestartInt`, and `G₁`, `G₂` with the boundary restart clauses `RestartBd` of 4.6
(`exists_common_graphs`). No angle condition at the stops remains. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CoverDeg

open CapChainBare CoverWords

/-- Injectivity of `cis (w + ·)` between `[0, 2π]` and `(0, 2π)`. -/
theorem cis_add_inj' {w a b : ℝ} (ha : a ∈ Icc 0 fullTurn) (hb : b ∈ Ioo 0 fullTurn)
    (h : cis (w + a) = cis (w + b)) : a = b := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h3 : (((a - b - n * (2 * π) : ℝ)) : ℂ) * Complex.I = 0 := by
    push_cast at hn ⊢
    linear_combination hn
  have h4 : a - b - n * (2 * π) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact_mod_cast h
    · exact absurd h Complex.I_ne_zero
  unfold fullTurn at ha hb
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hn1 : (n : ℝ) < 1 := by
    by_contra h'
    push_neg at h'
    have := mul_le_mul_of_nonneg_right h' h2π
    linarith [ha.1, ha.2, hb.1, hb.2]
  have hn2 : (-1 : ℝ) < n := by
    by_contra h'
    push_neg at h'
    have := mul_le_mul_of_nonneg_right h' h2π
    linarith [ha.1, ha.2, hb.1, hb.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn1
    have h2 : -1 < n := by exact_mod_cast hn2
    omega
  rw [hn0, Int.cast_zero, zero_mul, sub_zero, sub_eq_zero] at h4
  exact h4

/-- **The word set of a template, with the closed angle interval.** -/
def wordSetC (T : CapOpening.Template) : Set (ℝ × PlaneRay) :=
  {x | x.2 ∈ N20_0.planeCont ∧ angle x ∈ Icc 0 (2 * π) ∧ angle x ≠ 2 * Complex.arg T.z ∧
    (2 * Complex.arg T.z < angle x → T.x < 0) ∧ (angle x < 2 * Complex.arg T.z → 0 < T.x) ∧
    loc T.z (2 * π - angle x) ≠ T.x ∧ |T.x| ∈ Ioo (3 * T.R / 2) (2 * T.R)}

theorem measurableSet_wordSetC (T : CapOpening.Template) : MeasurableSet (wordSetC T) := by
  have hA := measurable_angle
  have himp : ∀ (P : ℝ × PlaneRay → Prop) (C : Prop), MeasurableSet {x | P x} →
      MeasurableSet {x | P x → C} := by
    intro P C hP
    by_cases hC : C
    · have h : {x : ℝ × PlaneRay | P x → C} = univ := eq_univ_of_forall fun x _ => hC
      rw [h]
      exact MeasurableSet.univ
    · have h : {x : ℝ × PlaneRay | P x → C} = {x | P x}ᶜ := by
        ext x
        simp only [mem_setOf_eq, mem_compl_iff]
        exact ⟨fun h hp => hC (h hp), fun h hp => absurd hp h⟩
      rw [h]
      exact hP.compl
  have hloc : Measurable fun x => loc T.z (2 * π - angle x) := measurable_loc T.z
  have h1 : MeasurableSet (Prod.snd ⁻¹' N20_0.planeCont : Set (ℝ × PlaneRay)) :=
    N20_0.measurableSet_planeCont.preimage measurable_snd
  have h2 : MeasurableSet (angle ⁻¹' Icc 0 (2 * π)) := hA measurableSet_Icc
  have h3 : MeasurableSet (angle ⁻¹' {2 * Complex.arg T.z}ᶜ) :=
    hA (measurableSet_singleton _).compl
  have h4 : MeasurableSet {x | 2 * Complex.arg T.z < angle x → T.x < 0} :=
    himp (fun x => 2 * Complex.arg T.z < angle x) (T.x < 0)
      (measurableSet_lt measurable_const hA)
  have h5 : MeasurableSet {x | angle x < 2 * Complex.arg T.z → 0 < T.x} :=
    himp (fun x => angle x < 2 * Complex.arg T.z) (0 < T.x)
      (measurableSet_lt hA measurable_const)
  have h6 : MeasurableSet ((fun x => loc T.z (2 * π - angle x)) ⁻¹' {T.x}ᶜ) :=
    hloc (measurableSet_singleton _).compl
  have h7 : MeasurableSet {_x : ℝ × PlaneRay | |T.x| ∈ Ioo (3 * T.R / 2) (2 * T.R)} :=
    MeasurableSet.const _
  have e : wordSetC T = (Prod.snd ⁻¹' N20_0.planeCont) ∩ ((angle ⁻¹' Icc 0 (2 * π)) ∩
      ((angle ⁻¹' {2 * Complex.arg T.z}ᶜ) ∩ ({x | 2 * Complex.arg T.z < angle x → T.x < 0} ∩
      ({x | angle x < 2 * Complex.arg T.z → 0 < T.x} ∩
      (((fun x => loc T.z (2 * π - angle x)) ⁻¹' {T.x}ᶜ) ∩
      {_x | |T.x| ∈ Ioo (3 * T.R / 2) (2 * T.R)}))))) := by
    ext x
    simp only [wordSetC, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_singleton_iff, ne_eq]
  rw [e]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))

theorem wordSet_subset (T : CapOpening.Template) : wordSet T ⊆ wordSetC T :=
  fun _ hx => ⟨hx.1, Ioo_subset_Icc_self hx.2.1, hx.2.2⟩

/-- **On the closed word set, the template opening is valid, unforced and ready.** -/
theorem words_of_memC {ρ : ℝ} (hρ : -2 < ρ) {N : Nest} {T : CapOpening.Template}
    (hs : CapOpening.Small N T) {x : ℝ × PlaneRay} (hx : x ∈ wordSetC T) :
    (CapOpening.opening ρ T x).valid ∧ (CapOpening.opening ρ T x).unforced ∧
      (CapOpening.opening ρ T x).word.ready := by
  obtain ⟨hpc, hXI, hXne, hneg, hpos, hloc, hanc⟩ := hx
  set o := CapOpening.opening ρ T x with ho_def
  have ho : o.a = x.2.lifted ρ x.1 := CapOpening.opening_a hpc
  have hz : 0 < o.z.im := CapSelect.z_pos_of_small hs
  have hX : angle x = x.2.X x.1 := angle_eq hpc
  have hgap : ∀ j, o.a.gap j = fullTurn - angle x := fun j => by
    rw [OpeningWord.gap_lifted' o ho j, hX]
  have hft : fullTurn = 2 * π := rfl
  have hpiv : o.pivot = 2 * π - 2 * Complex.arg T.z := OpeningWord.pivot_eq o hz
  have hgapI : ∀ j, o.a.gap j ∈ Icc 0 fullTurn := fun j => by
    rw [hgap j, hft]
    constructor <;> linarith [hXI.1, hXI.2]
  have hlen : o.a.data.length = 1 := OpeningWord.lifted_length_eq o ho
  have hsub : ∀ a b : Fin o.a.data.length, a = b := fun a b =>
    Fin.ext (by have := a.isLt; have := b.isLt; omega)
  have hρj : ∀ j, o.a.ρ j = ρ := OpeningWord.lifted_ρ_eq o ho
  have hord : o.a.ordered := ⟨fun i j _ => ((hgap i).trans (hgap j).symm).le, hgapI⟩
  have hsum : ∀ y ∈ Icc (0 : ℝ) fullTurn,
      -2 < (∑ i : o.a.Idx, if o.a.gap i ≤ y then o.a.ρ i else 0) ∧
      -2 < (∑ i : o.a.Idx, if y ≤ o.a.gap i then o.a.ρ i else 0) := fun y _ =>
    ⟨OpeningWord.sum_gt_of_subsingleton hsub _ _ fun i =>
        neg_two_lt_ite (by rw [hρj i]; exact hρ),
      OpeningWord.sum_gt_of_subsingleton hsub _ _ fun i =>
        neg_two_lt_ite (by rw [hρj i]; exact hρ)⟩
  have hne : ∀ i, cis (o.a.v i) ≠ o.poleImage := by
    intro i h
    rw [OpeningWord.cis_v] at h
    have hα := OpeningWord.arg_mem hz
    have hmem : 2 * π - 2 * Complex.arg o.z ∈ Ioo 0 fullTurn := by
      rw [hft]
      constructor <;> linarith [hα.1, hα.2]
    have hcis : cis (o.a.w + (2 * π - 2 * Complex.arg o.z)) = o.poleImage := by
      rw [OpeningWord.poleImage_eq o hz]
      unfold cis
      rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
      push_cast
      ring
    have hgp := cis_add_inj' (hgapI i) hmem (h.trans hcis.symm)
    rw [hgap i, hft] at hgp
    have he : angle x = 2 * Complex.arg o.z := by linarith
    exact hXne he
  have hx0 : T.x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hanc
    linarith [hanc.1, hs.1]
  have hmark : ∀ j, T.x ≠ o.location j := by
    intro j h
    rw [OpeningWord.location_eq o hz j, hgap j, hft] at h
    exact hloc h.symm
  have hnm : o.x ∉ o.word.marks := by
    intro h
    unfold Word.marks InteractingSLE.forceJumpSet at h
    rcases h with h | h | h
    · exact hx0 h
    · obtain ⟨i, hi⟩ := h
      obtain ⟨j, -, hm⟩ := OpeningWord.mem_left (List.get_mem o.word.left i)
      exact hmark j (hi.symm.trans (by
        show (o.word.left.get i).1 = o.location j
        rw [hm]))
    · obtain ⟨i, hi⟩ := h
      obtain ⟨j, -, hm⟩ := OpeningWord.mem_right (List.get_mem o.word.right i)
      exact hmark j (hi.symm.trans (by
        show (o.word.right.get i).1 = o.location j
        rw [hm]))
  have hv : o.valid := ⟨⟨hord, hsum⟩, hs.1, hs.2.1, hne, hanc, hnm⟩
  have hunf : o.unforced := by
    intro i
    rw [hgap i, hpiv, hft]
    constructor
    · intro h
      exact hneg (by linarith)
    · intro h
      exact hpos (by linarith)
  exact ⟨hv, hunf, OpeningWord.word_ready_lifted o hv hz hρ ho⟩

/-- **The word conditions of a cover** whose word sets lie in the closed word sets. -/
theorem words_of_subsetC {ρ : ℝ} (hρ : -2 < ρ) {c : CapSelect.Cover} {N : Nest} {V U : Window}
    (hc : c.Valid N V U) (hG : ∀ i, c.G i ⊆ wordSetC (c.T i)) : c.Words ρ :=
  fun i _ hx _ => words_of_memC hρ (hc.small i) (hG i hx)

/-! ### The degenerate angles -/

/-- Stop data whose force point is at the tip. -/
def degSet : Set (ℝ × PlaneRay) := {x | angle x = 0 ∨ angle x = 2 * π}

theorem measurableSet_degSet : MeasurableSet degSet :=
  (measurableSet_eq_fun measurable_angle measurable_const).union
    (measurableSet_eq_fun measurable_angle measurable_const)

/-- **The word set with the force point allowed at the tip**: off the outer flat, or at the tip. -/
def wordSetD (N : Nest) (T : CapOpening.Template) : Set (ℝ × PlaneRay) :=
  wordSetC T ∩ (farSet N T ∪ degSet)

theorem measurableSet_wordSetD (N : Nest) (T : CapOpening.Template) :
    MeasurableSet (wordSetD N T) :=
  (measurableSet_wordSetC T).inter ((measurableSet_farSet N T).union measurableSet_degSet)

theorem wordSet_far_subset (N : Nest) (T : CapOpening.Template) :
    wordSet T ∩ farSet N T ⊆ wordSetD N T :=
  fun _ hx => ⟨wordSet_subset T hx.1, Or.inl hx.2⟩

/-- The mark location at a degenerate angle is the tip. -/
theorem loc_deg (z : ℂ) {X : ℝ} (h : X = 0 ∨ X = 2 * π) : loc z (2 * π - X) = 0 := by
  unfold loc
  rcases h with h | h
  · rw [h, sub_zero, show 2 * π / 2 = π by ring, Real.sin_pi, mul_zero, zero_div]
  · rw [h, sub_self, zero_div, Real.sin_zero, mul_zero, zero_div]

/-- **At `X = 2π` the template word is the one-mark word `(0, ρ)` on the right.** -/
theorem word_deg_right {ρ : ℝ} {N : Nest} {T : CapOpening.Template}
    (hs : CapOpening.Small N T) {x : ℝ × PlaneRay} (hpc : x.2 ∈ N20_0.planeCont)
    (hX : angle x = fullTurn) :
    (CapOpening.opening ρ T x).word = ⟨[], [(0, ρ)]⟩ := by
  set o := CapOpening.opening ρ T x with ho_def
  have ho : o.a = x.2.lifted ρ x.1 := CapOpening.opening_a hpc
  have hz : 0 < o.z.im := CapSelect.z_pos_of_small hs
  have hlen := OpeningWord.lifted_length_eq o ho
  let i0 : o.a.Idx := ⟨0, by rw [hlen]; exact Nat.one_pos⟩
  have hg : o.a.gap i0 = 0 := by
    rw [OpeningWord.gap_lifted' o ho i0, ← angle_eq hpc, hX, sub_self]
  have hlt : o.a.gap i0 < o.pivot := by
    rw [hg, OpeningWord.pivot_eq o hz]
    linarith [(OpeningWord.arg_mem hz).2]
  rw [OpeningWord.word_of_lt_pivot o hlen i0 hlt,
    OpeningWord.location_zero_of_gap o hz i0 (Or.inl hg), OpeningWord.lifted_ρ_eq o ho i0]

/-- **At `X = 0` the template word is the one-mark word `(0, ρ)` on the left.** -/
theorem word_deg_left {ρ : ℝ} {N : Nest} {T : CapOpening.Template}
    (hs : CapOpening.Small N T) {x : ℝ × PlaneRay} (hpc : x.2 ∈ N20_0.planeCont)
    (hX : angle x = 0) :
    (CapOpening.opening ρ T x).word = ⟨[(0, ρ)], []⟩ := by
  set o := CapOpening.opening ρ T x with ho_def
  have ho : o.a = x.2.lifted ρ x.1 := CapOpening.opening_a hpc
  have hz : 0 < o.z.im := CapSelect.z_pos_of_small hs
  have hlen := OpeningWord.lifted_length_eq o ho
  let i0 : o.a.Idx := ⟨0, by rw [hlen]; exact Nat.one_pos⟩
  have hg : o.a.gap i0 = 2 * π := by
    rw [OpeningWord.gap_lifted' o ho i0, ← angle_eq hpc, hX, sub_zero]
    rfl
  have hlt : o.pivot < o.a.gap i0 := by
    rw [hg, OpeningWord.pivot_eq o hz]
    linarith [(OpeningWord.arg_mem hz).1]
  rw [OpeningWord.word_of_pivot_lt o hlen i0 hlt,
    OpeningWord.location_zero_of_gap o hz i0 (Or.inr hg), OpeningWord.lifted_ρ_eq o ho i0]

/-- **A 4.6 opening graph of a ready word decodes its identity launch.** -/
theorem ae_decode_word {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k w G) :
    ∀ᵐ c ∂paired k w,
      G ((N4_6.idLaunch w).localField N k c.2) = (N4_6.idLaunch w).segment N c.1 := by
  filter_upwards [hG.2, N4_1.ae_paired_geom hk hw.1] with c hc hg
  rw [N4_6.localField_id hN k w, N4_6.segment_id hN hw hg.1 hg.2]
  exact hc

/-- The step decoder at a stop datum: the force-angle selector of three fixed graphs. -/
def stopGraph {N : Nest} (G₀ G₁ G₂ : Fld N.middle.inside → Curve) (x : ℝ × PlaneRay) :
    Fld N.middle.inside → Curve :=
  OpeningWord.selGraph G₀ G₁ G₂ (angle x)

theorem measurable_stopGraph {N : Nest} {G₀ G₁ G₂ : Fld N.middle.inside → Curve}
    (h₀ : Measurable G₀) (h₁ : Measurable G₁) (h₂ : Measurable G₂) :
    Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => stopGraph G₀ G₁ G₂ z.1 z.2 :=
  (OpeningWord.measurable_selGraph h₀ h₁ h₂).comp
    ((measurable_angle.comp measurable_fst).prodMk measurable_snd)

/-- **The selected graph decodes the model of the template word on the word set.** -/
theorem hDmod_deg {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {N : Nest} (hN : N.valid)
    {ρ : ℝ} (hρ : -2 < ρ) {T : CapOpening.Template} (hs : CapOpening.Small N T)
    {x : ℝ × PlaneRay} (hx : x ∈ wordSetD N T)
    {G₀ G₁ G₂ : Fld N.middle.inside → Curve} (h₀ : atOpening N k .bare G₀)
    (h₁ : atOpening N k ⟨[], [(0, ρ)]⟩ G₁) (h₂ : atOpening N k ⟨[(0, ρ)], []⟩ G₂) :
    ∀ᵐ c ∂paired k (CapOpening.opening ρ T x).word,
      stopGraph G₀ G₁ G₂ x
          ((N4_6.idLaunch (CapOpening.opening ρ T x).word).localField N k c.2) =
        (N4_6.idLaunch (CapOpening.opening ρ T x).word).segment N c.1 := by
  have hpc : x.2 ∈ N20_0.planeCont := hx.1.1
  by_cases e1 : angle x = fullTurn
  · rw [word_deg_right hs hpc e1]
    have hsel : stopGraph G₀ G₁ G₂ x = G₁ := by
      funext h
      simp only [stopGraph, OpeningWord.selGraph, if_pos e1]
    rw [hsel]
    exact ae_decode_word hk hN (OpeningWord.ready_right0 hρ) h₁
  by_cases e2 : angle x = 0
  · rw [word_deg_left hs hpc e2]
    have hsel : stopGraph G₀ G₁ G₂ x = G₂ := by
      funext h
      simp only [stopGraph, OpeningWord.selGraph, if_neg e1, if_pos e2]
    rw [hsel]
    exact ae_decode_word hk hN (OpeningWord.ready_left0 hρ) h₂
  have hsel : stopGraph G₀ G₁ G₂ x = G₀ := by
    funext h
    simp only [stopGraph, OpeningWord.selGraph, if_neg e1, if_neg e2]
  rw [hsel]
  have hfar : x ∈ farSet N T := by
    rcases hx.2 with h | h
    · exact h
    · exfalso
      rcases h with h | h
      · exact e2 h
      · exact e1 h
  obtain ⟨-, -, hrdy⟩ := words_of_memC hρ hs hx.1
  refine hDmod_bare hk h41 hN hrdy (OpeningWord.word_locations_outside fun j => ?_) h₀
  rw [location_opening hs hpc j]
  exact hfar

/-- **The cap chain of a countable cap cover, with the force point allowed at the tip.** The
step decoder at each stop is the force-angle selector of three fixed graphs. -/
theorem ae_cap_chain_deg (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {N : Nest} (hN : N.valid) {cv : CapSelect.Cover} (hc : cv.Valid N V U)
    (hG : ∀ i, cv.G i ⊆ wordSetD N (cv.T i))
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (hGc : FieldRead.PrefixChartRead Gc)
    {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι)
    (hsel : ∀ x ∈ cv.event Gc p.ρ, x ∈ cv.sel Gc p.ρ (ι x))
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V)
    {G₀ G₁ G₂ : Fld N.middle.inside → Curve} (h₀ : atOpening N k .bare G₀)
    (h₁ : atOpening N k ⟨[], [(0, p.ρ)]⟩ G₁) (h₂ : atOpening N k ⟨[(0, p.ρ)], []⟩ G₂) :
    ∃ Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
        C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph),
      (∀ i, Measurable (Fi i)) ∧
      (∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
          Fi i (θ, c) w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T i) θ).f (value (w : Sph))))) ∧
      ∀ (n : ℕ) (c0 : Curve × Fld N.middle.inside), ∀ᵐ y ∂exitJoint p m V U,
        stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
          (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y ∈ cv.event Gc p.ρ →
        CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) (n + 1) =
          capStepDecoder (U := U)
            (CapRead.capChart Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
            (CapRead.capTerm Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)) N p)
            (stopGraph G₀ G₁ G₂ (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
            (fun c => Fi (ι (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y, c))
            (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) n) := by
  have h41 := launch41_of hk
  have hex : ∀ i : ℕ, ∃ F : (ℝ × PlaneRay) × Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph), Measurable F ∧
      ∀ (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
          F (θ, c) w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T i) θ).f (value (w : Sph)))) :=
    fun i => CodeJoint.exists_capBox_code_param (fun θ => CapOpening.opening p.ρ (cv.T i) θ)
      (fun _ => CapSelect.z_pos_of_small (hc.small i))
      (fun w => by
        have h := CapOpening.measurable_f (ρ := p.ρ) (T := cv.T) (ι := fun _ => i)
          measurable_const w
        exact h)
      (by linarith [(hc.small i).1])
  choose Fi hFim hFie using hex
  refine ⟨Fi, hFim, hFie, fun n c0 => ?_⟩
  have hw := words_of_subsetC hp.2 hc fun i _ hx => (hG i hx).1
  exact CapChainCover.ae_cap_chain_cover h22 hk hIT hU hV hp hpk hrep hV0 hb hN hc hw hGcm hGc
    hι hsel (Dc := stopGraph G₀ G₁ G₂) (measurable_stopGraph h₀.1 h₁.1 h₂.1)
    (F := fun x c => Fi (ι x) (x, c))
    (fun x hx => hDmod_deg hk h41 hN hp.2 (hc.small (ι x)) (hG (ι x) (hsel x hx).2) h₀ h₁ h₂)
    (fun x _ => hFie (ι x) x) hσ0 h0 n c0

/-- **Three fixed graphs common with the chordal side.** The bare graph is the chordal interior
restart graph, and the two one-mark graphs are the chordal boundary restart graphs of 4.6. -/
theorem exists_common_graphs {k : ℝ} (hk : 0 < k) {ρ : ℝ} (hρ : -2 < ρ) {N : Nest}
    (hN : N.valid) :
    ∃ G₀ G₁ G₂ : Fld N.middle.inside → Curve,
      (atOpening N k .bare G₀ ∧ N4_6.RestartInt N k G₀) ∧
      (atOpening N k ⟨[], [(0, ρ)]⟩ G₁ ∧ N4_6.RestartBd N k ρ Side.right G₁) ∧
      (atOpening N k ⟨[(0, ρ)], []⟩ G₂ ∧ N4_6.RestartBd N k ρ Side.left G₂) := by
  have h41 := launch41_of hk
  obtain ⟨G₀, h₀, hR₀⟩ := CommonGraph.exists_common_bare_graph hk hN
  obtain ⟨G₁, h₁⟩ := N4_6.exists_atOpening hk h41 (OpeningWord.ready_right0 hρ) hN
  obtain ⟨G₂, h₂⟩ := N4_6.exists_atOpening hk h41 (OpeningWord.ready_left0 hρ) hN
  have hM : ∀ s : Side, N4_6.MarkovBd N k ρ s := fun s =>
    N4_6.markovBd_of_restart hk fun _ hw => N4_6RestartFamily.bd_restartHyp hk hw
  exact ⟨G₀, G₁, G₂, ⟨h₀, hR₀⟩,
    ⟨h₁, N4_6.restartBd_of hk h41 hN hρ (hM Side.right) h₁⟩,
    ⟨h₂, N4_6.restartBd_of hk h41 hN hρ (hM Side.left) h₂⟩⟩

end CoverDeg

end IGBlueprint.Lib.N27_1
